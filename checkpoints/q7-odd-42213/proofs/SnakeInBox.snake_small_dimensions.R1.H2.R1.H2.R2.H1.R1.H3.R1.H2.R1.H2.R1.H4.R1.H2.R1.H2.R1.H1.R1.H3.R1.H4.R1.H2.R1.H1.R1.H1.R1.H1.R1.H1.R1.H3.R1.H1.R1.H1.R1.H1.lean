import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2693003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1572928) (lf 57349) (lf 57349)) (lf 123708011454609) (lf 7315496973) (lf 17181884632)) (node (lf 918828891648401540) (lf 4094042157) (lf 972894631594852500) (lf 3211535)) (node (lf 99516339626117) (lf 12550856883) (lf 123710025195735) (lf 3211591)) (node (lf 981886983818403986) (lf 35738356146207) (lf 132507057823917) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 7449731143) (lf 1711436586065690716)) (node (lf 97317584773257) (lf 7449600047) (lf 9076798001593970114710) (lf 3277083)) (node (lf 47832446984211) (lf 12148048020) (lf 123709890961569) (lf 3359063)) (node (lf 88521357615255) (lf 35738356260897) (lf 7449927727) (lf 126454038577176))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 10847144912193109417990) (lf 123709085573265) (lf 25636585534)) (node (lf 7748434236364146507923) (lf 62126769446957) (lf 9224371956933029675162) (lf 3195179)) (node (lf 100615985488007) (lf 4228358203) (lf 125909249589412) (lf 3211631)) (node (lf 53328528793629) (lf 55531042086981) (lf 13577312605488510795824) (lf 100066161770526))) (node (node (lf 84122371432583) (lf 26940786647049) (lf 14295916691) (lf 3227907)) (node (lf 46732801187861) (lf 106114751733905) (lf 123709890978005) (lf 3522871)) (node (lf 119307817394325) (lf 68723839311925) (lf 1108016365720617126) (lf 3441021)) (node (lf 88521357631641) (lf 117661570228358) (lf 2023651) (lf 100067638165556)))) (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 14027432077) (lf 2097368)) (node (lf 9961593105864873607183) (lf 7315234829) (lf 188022327492678) (lf 3277077)) (node (lf 6641530511650192507012) (lf 1482805) (lf 123710025097375) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 4228309039) (lf 139104127590573) (lf 131951059927056))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 14027448463) (lf 14020088513050138345532)) (node (lf 7674638256168252850316) (lf 16040468655) (lf 15101272277) (lf 3359007)) (node (lf 84022336846697872777953286) (lf 1396149973036711958) (lf 9445746397715736690848) (lf 3539287)) (node (lf 87421577519247) (lf 1441187619047604256) (lf 131407143362735) (lf 98966515908636))) (node (node (lf 13355786375) (lf 127005875314855) (lf 132506252353681) (lf 17249050849)) (node (lf 46730922074131) (lf 62126769446929) (lf 53332555816989) (lf 3326251)) (node (lf 7896026205551422750854) (lf 12819325107) (lf 7449927719) (lf 3457393)) (node (lf 53328528793617) (lf 125907840311429) (lf 141303419363505) (lf 117658348077086))) (node (node (lf 92918464454789) (lf 92919873962120) (lf 981902380739747986) (lf 3318163)) (node (lf 86321931657363) (lf 8855301943827497320616) (lf 139103053766813) (lf 3350935)) (node (lf 972865490711134344) (lf 68723570810925) (lf 7584145449) (lf 3383707)) (node (lf 88521357598865) (lf 181425459019852) (lf 2056403) (lf 117659824472116)))) (node (node (node (node (lf 872488965) (lf 1736788) (lf 872488965) (lf 872488965)) (lf 55528894341157) (lf 15906611405) (lf 8389615675)) (node (lf 96217938911367) (lf 11611185293) (lf 119311441748167) (lf 3326231)) (node (lf 30238247673875) (lf 1387141674136125460) (lf 1843297) (lf 3342667)) (node (lf 990879889489084564) (lf 106115691372719) (lf 1080994217999302828) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 131955757547606) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 16040845519) (lf 141304224653533)) (node (lf 5570224147) (lf 16040583343) (lf 1008925627905638552) (lf 3309861)) (node (lf 87421443301511) (lf 100617327796375) (lf 1876069) (lf 3375457)) (node (lf 8191075032088930599054) (lf 141300197630113) (lf 7584211053) (lf 116558702215196))) (node (node (lf 13355901063) (lf 819750800968704134) (lf 1728595) (lf 17248952545)) (node (lf 15944596496389) (lf 132504104607919) (lf 53332555767837) (lf 3391797)) (node (lf 18143619768329) (lf 16845856923) (lf 131407143526599) (lf 3506547)) (node (lf 53328528777241) (lf 125358017388676) (lf 1085498367919390896) (lf 131951999451166))) (node (node (lf 756688309476966532) (lf 483375) (lf 1531274456545771540) (lf 3449251)) (node (lf 117108525670547) (lf 3959857203) (lf 139103053717709) (lf 3473729)) (node (lf 10404369013426366930962) (lf 95509714816837451367415836) (lf 68727060930637) (lf 3506559)) (node (lf 123705863954577) (lf 14631420108) (lf 1728691) (lf 105565330604086)))) (node (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 1695823) (lf 16980599003)) (node (lf 88520417992841) (lf 4228259887) (lf 119311441649815) (lf 3490073)) (node (lf 47830836387863) (lf 12148162724) (lf 1585320401323032608) (lf 3391829)) (node (lf 1302559) (lf 105015642808479) (lf 7584211047) (lf 116558433779736))) (node (node (node (lf 4764803079) (lf 131956428636256) (lf 4764803079) (lf 4764803079)) (lf 30239724199943) (lf 62128917192783) (lf 139105000063196)) (node (lf 14161191059) (lf 35737416622097) (lf 16846151899) (lf 3408169)) (node (lf 118209782161559) (lf 1107986125593821334) (lf 59930162274341) (lf 3490145)) (node (lf 8191210140077751713934) (lf 1153027620231053472) (lf 62129856716849) (lf 126454307012636))) (node (node (lf 22541666164743) (lf 26940786663461) (lf 6107619411) (lf 1157563658807279808)) (node (lf 46730922074117) (lf 132503030833321) (lf 68725718556749) (lf 3359031)) (node (lf 1261025489527685128) (lf 68723839311931) (lf 1108016365720846534) (lf 3219847)) (node (lf 35736342700049) (lf 56630687883271) (lf 1007667) (lf 117659019165736))) (node (node (lf 95118293082253) (lf 1532079) (lf 121510599237781) (lf 3408135)) (node (lf 117108525703317) (lf 11289668611578937106450) (lf 9298167940976811344076) (lf 3178821)) (node (lf 120407194837147) (lf 4362592315) (lf 13429734148748914294828) (lf 86871082516496)) (node (lf 123705863938201) (lf 6241755205) (lf 2023607) (lf 125356540198966))))) (node (node (node (node (node (lf 155653) (lf 116561118134336) (lf 155653) (lf 155653)) (lf 8265006124671624773784) (lf 14027432133) (lf 2097398)) (node (lf 918828892453707908) (lf 7315267629) (lf 990909030104334484) (lf 3293455)) (node (lf 117108525670533) (lf 12282388627) (lf 123710025195679) (lf 3227975)) (node (lf 981886983952621714) (lf 4362592303) (lf 139104396091597) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 14027448519) (lf 1711436586065690684)) (node (lf 6493974569610265067656) (lf 91277957943850287122137102) (lf 14564384981) (lf 3326235)) (node (lf 47830836371463) (lf 1499191) (lf 141302345441441) (lf 3408215)) (node (lf 105014166282391) (lf 11806208975238779502624) (lf 13503521126143398363182) (lf 131951596797976))) (node (node (node (lf 79187223900077411688054791) (lf 131956831289446) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 100617059377319) (lf 132505178595473) (lf 25636487230)) (node (lf 1220629) (lf 35737416572945) (lf 1810525) (lf 3244331)) (node (lf 118209782210711) (lf 4228341811) (lf 129757741613220) (lf 3285391)) (node (lf 35736342749209) (lf 55531042021381) (lf 141303419363565) (lf 105563719991326))) (node (node (lf 92918464454791) (lf 10920688686960707141640) (lf 14698602707) (lf 3252619)) (node (lf 46732801122309) (lf 132504104607913) (lf 123709890977949) (lf 3178813)) (node (lf 119307280490633) (lf 35738221912093) (lf 9076870067985174806694) (lf 3506557)) (node (lf 88521357631633) (lf 126457663250566) (lf 2023635) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 14832738501) (lf 2056315)) (node (lf 87420906365063) (lf 11879686309) (lf 188022327492630) (lf 3211543)) (node (lf 7822122132367603810436) (lf 33538661834773) (lf 122610245099679) (lf 3244363)) (node (lf 85837127663781805736230924) (lf 4228309023) (lf 130307497500845) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 810742502202318980) (lf 14966972615) (lf 1711436585126035516)) (node (lf 7674638256168252850312) (lf 12819226791) (lf 123709622493337) (lf 3522847)) (node (lf 84023517546408279781031942) (lf 1396146124410372118) (lf 9445746396616225063072) (lf 3178845)) (node (lf 105014032031895) (lf 1441187618913386528) (lf 131957436039342) (lf 100066027552796))) (node (node (lf 11208351879) (lf 127004935774343) (lf 1080987069898670284) (lf 17249050817)) (node (lf 29139004465171) (lf 106114751783081) (lf 68725718605909) (lf 3457327)) (node (lf 1253401) (lf 12819325083) (lf 6912794663) (lf 3482023)) (node (lf 53330676293663) (lf 125908377182341) (lf 141303419347121) (lf 123155906297886))) (node (node (lf 92919001325701) (lf 96768366002312) (lf 1744981) (lf 3326211)) (node (lf 99516071190675) (lf 8855301943827497320592) (lf 123709890928845) (lf 3375425)) (node (lf 972865490711117960) (lf 68723570810909) (lf 7584129065) (lf 3408255)) (node (lf 106113677910169) (lf 1695949) (lf 2056371) (lf 123157382692916)))) (node (node (node (node (lf 1409359877) (lf 1753174) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 14832738445) (lf 1007707)) (node (lf 113811198828687) (lf 15906218149) (lf 119311441748119) (lf 3375385)) (node (lf 47830433718291) (lf 1387137825643986964) (lf 193520556802128) (lf 3178833)) (node (lf 990879889489084556) (lf 106115691372703) (lf 1135039063399170220) (lf 100065759117336))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 16040714383) (lf 1153060609606910172)) (node (lf 82814444134824463330082835) (lf 16040452239) (lf 1794139) (lf 3211559)) (node (lf 100615985504407) (lf 855784546461073558) (lf 7315693637) (lf 3408225)) (node (lf 8191210140627843104918) (lf 106115624206496) (lf 62129856946257) (lf 117658213859356))) (node (node (lf 13356032135) (lf 1035923583082487942) (lf 5839167571) (lf 17248952513)) (node (lf 29139004497941) (lf 132503030849681) (lf 68725987057741) (lf 3424565)) (node (lf 18143619751945) (lf 1126004372998078618) (lf 131407143526567) (lf 3252619)) (node (lf 35736342732817) (lf 1630279) (lf 1153054011731607728) (lf 100066832859176))) (node (node (lf 9887797121270329483268) (lf 163831125229612) (lf 1531270608053633044) (lf 3514795)) (node (lf 117110136283283) (lf 3557187603) (lf 121510330736797) (lf 3506497)) (node (lf 10404369013426501148690) (lf 1564735) (lf 68727060930605) (lf 3539327)) (node (lf 123708011454623) (lf 1679437) (lf 1126035161941164210) (lf 1490998)))) (node (node (node (node (lf 4630683653) (lf 1966192) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 5436465223) (lf 16980598971)) (node (lf 97317584773263) (lf 4228243495) (lf 9076798002144061571270) (lf 3522841)) (node (lf 30238247673863) (lf 12148162708) (lf 193520556703776) (lf 3424597)) (node (lf 10551816850933027127318) (lf 864796144299327662) (lf 7584211023) (lf 117657945423896))) (node (node (node (lf 1543626759) (lf 138553498501216) (lf 1543626759) (lf 1543626759)) (lf 56628540203047) (lf 62128917192781) (lf 140754468831452)) (node (lf 10403111059) (lf 62126769446959) (lf 14967070875) (lf 3424553)) (node (lf 100615985488019) (lf 1107989974220062870) (lf 130307497435301) (lf 3514795)) (node (lf 1318945) (lf 1153027620231053472) (lf 7584194641) (lf 131951865233436))) (node (node (lf 22541666164741) (lf 22542605918217) (lf 5839151123) (lf 3162371)) (node (lf 46732801155093) (lf 106114751766673) (lf 68725718556701) (lf 3408183)) (node (lf 1261025489527668744) (lf 68723570860085) (lf 1108016365720846502) (lf 3375485)) (node (lf 53328528744465) (lf 1468229558850871302) (lf 679987) (lf 123156577386536))) (node (node (lf 112710479126669) (lf 12483674284) (lf 119311307415701) (lf 3178761)) (node (lf 99516071190661) (lf 12282405043) (lf 8265136760400524181660) (lf 3195205)) (node (lf 102814874558611) (lf 35738356211759) (lf 13429788191944442740780) (lf 92368640737296)) (node (lf 106113677893777) (lf 7315497029) (lf 16577781975) (lf 126456051843126))))) (node (node (node (node (node (lf 141838207991812) (lf 117660629778496) (lf 141838207991812) (lf 141838207991812)) (lf 8265006124671490523280) (lf 14832771277) (lf 17181884632)) (node (lf 1171471) (lf 4094009381) (lf 990910679573102740) (lf 3391763)) (node (lf 117110136348821) (lf 12550824083) (lf 123710025162959) (lf 3342663)) (node (lf 1286173) (lf 4362592287) (lf 139104396091565) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 14966989007) (lf 1711436586065559612)) (node (lf 7674566190327676371080) (lf 11879702695) (lf 15101272279) (lf 3391773)) (node (lf 47832447049751) (lf 34638307680295) (lf 9445746397716005191840) (lf 3424599)) (node (lf 105014166282383) (lf 1441187619047702576) (lf 132507192058063) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 138553901154406) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 123709085556881) (lf 210014909087806)) (node (lf 15944596496403) (lf 62126769446953) (lf 53332555817045) (lf 3260715)) (node (lf 118209782145159) (lf 4228341787) (lf 1892455) (lf 3309935)) (node (lf 53328528793625) (lf 1459221259950268420) (lf 132507192107217) (lf 1294366))) (node (node (lf 92919001325703) (lf 96768366002340) (lf 14430134419) (lf 3260675)) (node (lf 83417800140907063963435012) (lf 132503030800529) (lf 139103053766869) (lf 3277117)) (node (lf 720660063086346376) (lf 68723839311917) (lf 7584145509) (lf 3539325)) (node (lf 106113677910173) (lf 647245) (lf 2023603) (lf 1474612)))) (node (node (node (node (lf 9798992004) (lf 131954281152576) (lf 9798992004) (lf 9798992004)) (lf 55528894308389) (lf 15906480325) (lf 1024123)) (node (lf 96217938927759) (lf 11879686285) (lf 1540278906820018198) (lf 3277079)) (node (lf 1237015) (lf 33538661720085) (lf 122609976598687) (lf 3260747)) (node (lf 720662262378037388) (lf 106115691405495) (lf 139104127393965) (lf 86871619387416))) (node (node (node (lf 11074183301) (lf 125358687682646) (lf 11074183301) (lf 11074183301)) (lf 1026915284316102788) (lf 16040714439) (lf 141304224768237)) (node (lf 7674638256168252833928) (lf 11745419407) (lf 14564368537) (lf 3178789)) (node (lf 87421443301523) (lf 1396149973036613654) (lf 6913040483) (lf 3277149)) (node (lf 122608365592719) (lf 141300197744817) (lf 131407076245678) (lf 105563585773596))) (node (node (lf 13355835527) (lf 127005875364007) (lf 1080987069898670224) (lf 141304224686273)) (node (lf 46731190509587) (lf 97318524493969) (lf 53332555767885) (lf 3227955)) (node (lf 18143619768341) (lf 16845889723) (lf 61029808365639) (lf 3359091)) (node (lf 18143888220177) (lf 125358554316997) (lf 1153054011731837136) (lf 125354929586206))) (node (node (lf 92919001391241) (lf 96768365985928) (lf 51132995510293) (lf 3350935)) (node (lf 117108257235091) (lf 1466419) (lf 123709890928797) (lf 3408193)) (node (lf 1269787) (lf 68723570745373) (lf 1941613) (lf 3441023)) (node (lf 123705863954585) (lf 1794253) (lf 1859795) (lf 125356405981236)))) (node (node (node (node (lf 2483101701) (lf 1835104) (lf 2483101701) (lf 2483101701)) (lf 10773348923201055662084) (lf 15906480269) (lf 1007675)) (node (lf 927837190414786694) (lf 1062946280693858444) (lf 122610110881991) (lf 3408153)) (node (lf 17044108140551) (lf 11363464594523139899412) (lf 1585320401323032608) (lf 3244369)) (node (lf 990878240020267148) (lf 106115691307167) (lf 1135037413527748780) (lf 105563317338136))) (node (node (node (lf 1543577607) (lf 125359358771296) (lf 1543577607) (lf 1543577607)) (lf 30239321546759) (lf 8781650092566125265038) (lf 140754468946156)) (node (lf 10134659219) (lf 1450033) (lf 8255135771) (lf 3309863)) (node (lf 118208171548823) (lf 1107989974220161190) (lf 7315693605) (lf 3440993)) (node (lf 8191210140627843104910) (lf 140750441922736) (lf 62129856946225) (lf 123155772080156))) (node (node (lf 7305658333200028598407) (lf 1035927981531652230) (lf 6107603027) (lf 17248821441)) (node (lf 46731190542357) (lf 106114751766697) (lf 53332555702301) (lf 3506485)) (node (lf 1261025489527685140) (lf 35738222026805) (lf 127008828350631) (lf 3449251)) (node (lf 53328528777233) (lf 56630687948871) (lf 1153054011597390000) (lf 1376296))) (node (node (lf 86321394720901) (lf 1433773) (lf 1531274456545656852) (lf 3547567)) (node (lf 86321931657349) (lf 3959873587) (lf 139103053717661) (lf 3522881)) (node (lf 87421711769747) (lf 35738356244535) (lf 68726792429645) (lf 83572547584016)) (node (lf 88521223381137) (lf 6241787981) (lf 2023655) (lf 116560447045686)))) (node (node (node (node (lf 4630814725) (lf 2064508) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 7449747535) (lf 138555311210682)) (node (lf 114910844559503) (lf 7449468967) (lf 9076798002144061571222) (lf 3162395)) (node (lf 47830433718279) (lf 99517749035156) (lf 1585320401323032608) (lf 3490133)) (node (lf 10551816850933027127310) (lf 864796144299262110) (lf 7584210991) (lf 123155503644696))) (node (node (node (lf 2617368583) (lf 126459138850916) (lf 2617368583) (lf 2617368583)) (lf 56628540137479) (lf 62128917192721) (lf 25636585582)) (node (lf 12013756563) (lf 35737416605737) (lf 14698569883) (lf 3506473)) (node (lf 118208171532435) (lf 9076653868811560468630) (lf 129757741859012) (lf 3539297)) (node (lf 18144022470681) (lf 140750441808032) (lf 7584194609) (lf 138548935098396))) (node (node (lf 22541666230281) (lf 26940786663433) (lf 14430150867) (lf 3187075)) (node (lf 29139004465157) (lf 132504104607917) (lf 105181121531399715726917660) (lf 3424567)) (node (lf 119307817394327) (lf 35738221977645) (lf 1071983720075411622) (lf 3391869)) (node (lf 53330676293657) (lf 127008023109831) (lf 1666398938913718322) (lf 125355600674856))) (node (node (lf 112711552868493) (lf 1417261) (lf 990910679573217476) (lf 3293449)) (node (lf 117108257235077) (lf 12550840499) (lf 9298167940976811344028) (lf 3227973)) (node (lf 120407060603027) (lf 35738356211743) (lf 139104396091621) (lf 105562780467216)) (node (lf 123708011454621) (lf 5167947789) (lf 16577781943) (lf 131953610063926))))) (node (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 15906513101) (lf 2015448)) (node (lf 9961593105863934074886) (lf 7315365933) (lf 1761367) (lf 3178773)) (node (lf 117110136283269) (lf 837769598330101906) (lf 123710025162911) (lf 3162443)) (node (lf 51129237069845) (lf 4228341815) (lf 139104127590605) (lf 126453501706256))) (node (node (node (lf 10000375941) (lf 131955623329876) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 16040730831) (lf 14020088513050138345532)) (node (lf 7674638247921714299016) (lf 12819243183) (lf 14564384921) (lf 3490077)) (node (lf 47832446984199) (lf 1396149973036711974) (lf 9445746397716005126304) (lf 3490135)) (node (lf 122608365609119) (lf 1441187619047702560) (lf 132507192058031) (lf 86871887822876))) (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 132505178579089) (lf 17249050865)) (node (lf 29138736029715) (lf 62125695639569) (lf 68725987057755) (lf 3309867)) (node (lf 7895918115861830975622) (lf 8254873627) (lf 7449927751) (lf 3342703)) (node (lf 35736342749201) (lf 125908377247941) (lf 141303419363537) (lf 116558836432926))) (node (node (lf 84122371432581) (lf 792726454291169416) (lf 14698569875) (lf 3293443)) (node (lf 83418980840616371454885892) (lf 132504104607889) (lf 121510733455517) (lf 3309885)) (node (lf 972865490711134356) (lf 68723839311901) (lf 6913040425) (lf 3359103)) (node (lf 123705863954589) (lf 745549) (lf 2056419) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 13758931085) (lf 8389615707)) (node (lf 113810124972175) (lf 15906250925) (lf 188022327394326) (lf 3293463)) (node (lf 17044108140563) (lf 1387141674136125476) (lf 1008928926708973774) (lf 3293515)) (node (lf 8117288054694580748428) (lf 106115691405471) (lf 1135039063399366860) (lf 92369177608216))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 1026919682631049348) (lf 13893165199) (lf 141304224768221)) (node (lf 1543675923) (lf 16040452263) (lf 15101272217) (lf 3227941)) (node (lf 100615582834835) (lf 105015642841255) (lf 15504023779) (lf 3318163)) (node (lf 7010483411371519295630) (lf 141300197744801) (lf 1974385) (lf 1277980))) (node (node (lf 11208417415) (lf 127005875298439) (lf 1080987069898653840) (lf 141304224555201)) (node (lf 46732801122323) (lf 106114751783057) (lf 68725987057749) (lf 3375413)) (node (lf 13745439023113) (lf 12550824091) (lf 61029808136231) (lf 3391859)) (node (lf 35736342732825) (lf 116561924366468) (lf 1153054011731837104) (lf 126454441230366))) (node (node (lf 684626317392527492) (lf 385069) (lf 1531274456545771588) (lf 3416479)) (node (lf 99516339626131) (lf 3691421747) (lf 139103322218653) (lf 3440961)) (node (lf 10404369013426501156891) (lf 95507501207548606221221916) (lf 68727060930661) (lf 3473791)) (node (lf 106113677910161) (lf 1794255) (lf 1859763) (lf 131953475846196)))) (node (node (node (node (lf 4630585349) (lf 1867876) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 8707854109071898083468) (lf 8255135803)) (node (lf 927837191354310790) (lf 3288719399) (lf 122610110881943) (lf 3424537)) (node (lf 30238650343447) (lf 1387141674136010772) (lf 193520556802080) (lf 3375445)) (node (lf 990879889489035404) (lf 105015911309471) (lf 1957999) (lf 1245208))) (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 56628540153895) (lf 1712209) (lf 140754468946140)) (node (lf 10403094675) (lf 35737416622121) (lf 14832853147) (lf 3375401)) (node (lf 100615582834823) (lf 1107989974220161174) (lf 6778560549) (lf 3473761)) (node (lf 8191210140627843072142) (lf 140750441922720) (lf 7584211025) (lf 125354795368476))) (node (node (lf 1122313) (lf 1384489) (lf 5704933395) (lf 141303419248833)) (node (lf 29138736029701) (lf 97318390276241) (lf 68725987057693) (lf 3522869)) (node (lf 1261021641035644936) (lf 35738222026781) (lf 131407143297191) (lf 3187075)) (node (lf 53330676293661) (lf 47834057990151) (lf 1007699) (lf 116559507521576))) (node (node (lf 95117487743109) (lf 1532077) (lf 121510599237829) (lf 3383707)) (node (lf 99516339658901) (lf 3691405331) (lf 139103053652125) (lf 3547567)) (node (lf 102815008792731) (lf 35738356244511) (lf 68726792429613) (lf 85771570872336)) (node (lf 106113677893785) (lf 7315529805) (lf 2023639) (lf 123157516910646)))) (node (node (node (node (lf 9463472261) (lf 117661971955796) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 5436465167) (lf 2072701)) (node (lf 97316510998665) (lf 4228243471) (lf 9076770979996205891734) (lf 3244315)) (node (lf 47832447000599) (lf 99517749035156) (lf 141302345474265) (lf 3539285)) (node (lf 10551816850933027094542) (lf 1581121) (lf 7449927759) (lf 125354526933016))) (node (node (node (lf 2617434119) (lf 131956697071716) (lf 2617434119) (lf 2617434119)) (lf 10847144907794660253702) (lf 12396716465226540220432) (lf 210014909087806)) (node (lf 14161240211) (lf 35737416605713) (lf 16846119067) (lf 3162411)) (node (lf 118209782145171) (lf 1531963) (lf 129757741858980) (lf 3178861)) (node (lf 35736342749213) (lf 1613893) (lf 7583965233) (lf 92369580261406))) (node (node (lf 9740061023700435124228) (lf 3288670247) (lf 14698586323) (lf 3195139)) (node (lf 46731190509573) (lf 132503030833297) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 119307280507017) (lf 35738221977629) (lf 1108012517094375590) (lf 3416479)) (node (lf 53330676293649) (lf 127008023044231) (lf 2056439) (lf 131952670539816))) (node (node (lf 95118293049477) (lf 3288703013) (lf 990910679573217428) (lf 3244301)) (node (lf 117110136316053) (lf 12148170899) (lf 9298167940976811278492) (lf 3342661)) (node (lf 102815008776339) (lf 4362592311) (lf 132507057823949) (lf 1179664)) (node (lf 123708011454617) (lf 7315628109) (lf 16577650871) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcea424c3d50911 0xc82199c3330bca 0xcda19dc1010446 0x874190484b85f6) (w 0x1834320484d8202 0x122a428c38b109f 0x175c320485388a6 0x19dc390848e90ab)) (q (w 0x20242bc1590d26 0x36c1884859881e 0x1c8242ec2ef10b7 0x1da436c485f8ed2) (w 0xca4431c69310c3 0x219606d82ef02aa 0x1ccc433c75f0eb9 0x21ae28b862110d3))) (q (q (w 0x12436c57509a6 0xc9a437c05900b6 0x85413983890466 0x197433186ad0d86) (w 0x21c6002865b0cc2 0x21ce2f285ef0ab5 0x18fa43ac11f02a9 0x217c34948778b32)) (q (w 0xca243dc48b10f3 0x1b7c43ec6410bb2 0x1c9c33886730eda 0x176c245487f8e4a) (w 0x220e078800c9103 0x221623e847f005e 0x32443c45308e1 0x1d9a444c0eb01f6)))) (q (q (q (w 0x22363ad888b8ed2 0x223e30686250c82 0x224609681310019 0x114c092887f0915) (w 0x225606983109127 0x190a44bc119091d 0x201a44cc6770ece 0x203a44dc64b0c92)) (q (w 0x20ee44d883b0caa 0x9ea44dc1ed02d1 0x20421cac38f072a 0x227e3cb889d895a) (w 0x1e5c450c4af1029 0x1a963af86a49147 0xe8e1d188990dd5 0x229639087690e2d))) (q (q (w 0x1cc2453c75f0dd9 0x22ae3b388a98ed2 0x1d342ee48ad8a36 0x1d9c320474d8cee) (w 0x1b4a457c6eb0cee 0x1d7c38c48b18eaa 0x1c8245ac7331167 0x22de24488a99152)) (q (w 0x1bcc45cc73b0e71 0x1b4245ec51b1177 0xd1c0b948bf914e 0x183431e4347896a) (w 0x23063aa871a896b 0x1c7433986d50625 0x2316283849c9187 0x1dc2463c5d70c79))))) (q (q (q (q (w 0x22b432048c98ce6 0x233637683aa9197 0x1834467c37f0c81 0x234e3b486ea91a3) (w 0x1d9c33b86eb0751 0x4a246bc63f11ab 0x2184375468b8d16 0xea446dc32711b3)) (q (w 0x237e10b827a91bb 0x23863d480ff0f61 0x9ea471c5e50635 0xdfc1d448e585aa) (w 0x23a617183bc91cf 0xc4a475c1e10361 0x3fc3f248ed85de 0x181a478c81111df))) (q (q (w 0x15f431d48f38bf2 0x19a6334868e91eb 0xc62347c6730d4d 0x1cbc38746a7843e) (w 0x23de13983e90d8e 0x204c47cc5f70c09 0x23f62fc860491f7 0x3247fc2ff0635)) (q (w 0x85c190490181e6 0x241632586089207 0x1b26139866d0d91 0x152483c8550911) (w 0x186c13d4055848e 0x3dc07c87e69213 0x166432148e191c2 0x243627a847e9217)))) (q (q (q (w 0x1a42487c2fb0635 0xa2c13d46918cda 0x244e3af86d09223 0x245627b85830c75) (w 0x245e38e873b0da9 0x246617788c308e5 0x158248dc4a71025 0x1d9a48ec2490bfa)) (q (w 0x235432148d391a6 0x248645f83aa923f 0x248e16a821704d9 0x9b2492c73b0e39) (w 0x1924304492785c6 0x24ae30986409253 0x24b62f185f10671 0xfc2497c5d90c81))) (q (q (w 0x176c239493189d2 0x1b1e36382729267 0x18da49ac24b04d5 0x5f4260493789de) (w 0x165c321417d88ce 0x19042ec831288cf 0x19dc33787670da2 0x122a49cc6eb0dda)) (q (w 0xb2c135493b90aa 0x24fe26b818a927b 0x324a0c5ff0671 0xef24a1c137025e) (w 0xf74409494583ee 0x22c64588760928f 0x135c1b586250622 0x41c480494981a6)))))) (q (q (q (q (q (w 0xb1449083169203 0xdfc1d3494b841a 0x1b4433786ed129b 0x25461778311129f) (w 0xc424a9c4d70c49 0x18343124955917e 0x253e4a7830e92af 0x12e613c84b90c39)) (q (w 0x233a2cac5950ba1 0x1d9c19389598bb2 0x1bac4adc6770db2 0xc9a4aec37f0752) (w 0x19dc36c895f86fe 0xeca4b1c6cf12c3 0x324b2c2ab054a 0x1d724b3c0f501d2))) (q (q (w 0x25a61d388a7914e 0x143a4b5c40d0b25 0x6bc21584bb8976 0x2584375496d836e) (w 0xeaa4b7c8e712c3 0x19d43b2495592aa 0x19dc390848892e3 0x25d605a800c92e7)) (q (w 0x241a4bbc1cb0f19 0x19c4339876d0e4e 0xdfc19386dd0dbe 0x25e63aa8724920f) (w 0x25f6244897b8eda 0x241c2ec85db119e 0x25fe2fa8606920f 0x26060e583850751)))) (q (q (q (w 0x25c637089710c45 0x1b763b687550db9 0x19824c1c641064e 0xa4c2c949858ea6) (w 0x9b24c3c53d0a82 0x26262c9828f0526 0xfa400289850e15 0x18f41c185a2930b)) (q (w 0x18724c5c60d109e 0xc0c2f98337069a 0x19bc3ae8624931b 0x21a64348624931f) (w 0xf2c4c349918a3a 0x2656177830e9327 0xc724cbc7530e15 0x25cc38b499985f6))) (q (q (w 0x5e427484c092e7 0x26762c3853e9337 0xc144cfc61b0be5 0xf2410d800d04f6) (w 0x26862c3853d0a7e 0x6da4d1c2ef064d 0x13dc49849a583c6 0x163401784169263)) (q (w 0x2dc1f8827b001a 0x65c0c9817902ee 0x18640be49a79262 0x1ec03a83f1001a) (w 0xa520bec931134e 0x2dc13d800d005a 0x18e40cb81930c36 0x112c2038409013a))))) (q (q (q (q (w 0xab404a809702fa 0x22ac320409d9262 0x10261c288ca82fb 0x6dc0d8834b0735) (w 0x19ae336866a8363 0x150414785cb12d5 0x172e10f853f04da 0xc9a336c2fd0631)) (q (w 0x17ca465c46f0bb6 0xe7c32c49318602 0x1264303496b8a22 0x1dc445c8512934f) (w 0x26ae1df853c9353 0x144c31085b30c79 0x19c4398875b0eda 0x122439087250cee))) (q (q (w 0x26be39d8726935b 0x3bc47f49b18dbe 0x21344d9c00d11ff 0x26de2b5879e936b) (w 0x243a4dcc30104f5 0xe8442749bb8202 0x1d6c3b685170c4a 0x1c9433b86710e62)) (q (w 0x183422984890e42 0x183431049bd899e 0x27061bf89a2937f 0x270e26880e108e1) (w 0x2716306838b1305 0xeda4e3c5f50c05 0x22ec1d349c9871a 0x22dc28b48bb8a2e)))) (q (q (q (w 0x1fe42b787fc916f 0x25a64b486249397 0xc444e6c8bf074d 0x19dc36c89a2939f) (w 0x21a428b49d18eb6 0x225c454851693a7 0x128c30049d5838a 0x276616283a893af)) (q (w 0xcaa4edc8a70c45 0xbbc24789dd9362 0x15cc31149df823e 0x215e08c885693c3) (w 0x278e3f889df0fc5 0xef234dc6750d35 0x10f428d49e583ca 0x1ea606a87a893cf))) (q (q (w 0x11d44f4c8c10ec1 0x15042b683bf0c42 0x175c23849eb8a7e 0x19cc3b0871d0c4a) (w 0x1c7636986d50ce2 0x198c4f6c6c304e5 0x46c4f7c0050cc2 0x1fcc4e8832b0712)) (q (w 0xc4c1b4835b003a 0x11c42ed84570622 0x1b64369871b08ea 0x1d6c3b086770ce2) (w 0x198400249d181b6 0x1c6c23849f18cc6 0xc443b085db0ce2 0x11c24f9c71d0c4a))))))) (q (q (q (q (q (q (w 0x11c24b9c45312e6 0x1b4438c83130bb6 0x27de2b5881693eb 0x18824fcc1770365) (w 0x206a299c46f0a66 0x27624fdc8170ade 0x1fcc40d81dd06fe 0x5624ecc7d51002)) (q (w 0x1c6c46549fd80ba 0x1d8433b86710db2 0xd844f948cb8eb6 0x1b243a349ff81b6) (w 0x10dc2b685d08e8f 0x280628e86210ba3 0x280e26787310eb6 0x280c33b8767119d))) (q (q (w 0xc6a502c1dd0c1a 0x1f942388a078186 0xea4376866f0e32 0xbb42ed8a05056a) (w 0x19640ee8231064e 0x27fc288861f073e 0xea2502c60d099e 0x280e3758a03056a)) (q (w 0x1bcc33987390a2d 0x282e26783a91413 0x19cc3ae87391401 0x133c37686f30cde) (w 0x3407787ae8ce7 0xbec18d8319005a 0xe9c1b387e50fe6 0x281450582b50ce6)))) (q (q (q (w 0x77450186770db2 0x144430f839f0cb2 0x19ce30684cf13fe 0x93439cc9b9066d) (w 0x1fcc4d3884a9403 0x19cc1b9837f0fca 0x155c02985f513fe 0x1f52339c4cf0c1a)) (q (w 0x26324d3c7f30492 0xc400683cf07da 0x1f924c6c53d0a7e 0xbec18c4a03921e) (w 0x282e06d87e4940b 0x2804180834d0be5 0x1b82506c24d04f6 0xbfc00646e18cea))) (q (q (w 0x2846122827a941f 0x19ce4e386730f2d 0x19c438d8a0b08e9 0x2002509c6210ec2) (w 0x15bc40d8a158ca6 0x27aa509ca13102e 0x263450682931416 0x114450986070932)) (q (w 0x187c2aa80530bea 0x263250bc46b0c1a 0x263630384990922 0x1d84310856d1426) (w 0x285c237871b0ce2 0x187c2aa80530bea 0x205a509c46b0c1a 0x11c42ed8313041a))))) (q (q (q (q (w 0x1d8433886d30e36 0x200432989fb0c42 0x18343f289a701b6 0x12445064a17899e) (w 0x150430382930932 0x284c1df8a170a7a 0x133c2aa85f50646 0x23b606d88ec9427)) (q (w 0x19c436987f30fca 0x15b410386210ec2 0x133c306853d0a82 0x19d633a86d68da7) (w 0x11d4103871f11da 0x18343f280db13d6 0x1fcc36983bf099e 0x15bc4e886208da7))) (q (q (w 0x183411888171036 0x1f9440084cf0ca6 0x1e5c2aa8a130da6 0x2812369c673138e) (w 0x10341e746d7844a 0x14fc2a0802513a3 0x9422e5c21f0b96 0x17cc30e8279131a)) (q (w 0xf3c23282ff07da 0x14f429f8031001a 0x4f40dc498d80a6 0x194c3f888510f86) (w 0x18741f684bf130e 0x9e415682ab0972 0x283225cc61f04a2 0xbfc2f984b9027e)))) (q (q (q (w 0x894114800d08ca 0x164a25cc5f50a82 0x26641288275142a 0x14ec20684750186) (w 0x1d9c38d84b9077e 0x1d6c3b086770ce2 0x14c2b685cb0c42 0x133c30f846b0aaa)) (q (w 0x1b4c339860d138e 0x14fc10f898c8973 0x15542fa86d30972 0x27d225cc61f08d6) (w 0xefc2a044bf81b6 0x1c6425f8475040e 0x1c7418844bf81b6 0x36c38dc5d90b97))) (q (q (w 0x11c238ec9ff06c2 0x18824c6c62113d2 0x1c5c3ad84710bae 0x27fe4fd862093eb) (w 0x206a509c70b07d1 0x1f5450bc8170ad6 0x286e1b983b29433 0x21aa50ec7330a2d)) (q (w 0x133c3d789fb03a2 0x285450c89b50c1a 0x1e5c02986730da6 0x1f1225cc4b9138e) (w 0x283a339c7f3138a 0x1b4e190831b043a 0x18924e2c8a70c55 0x1c643ae846f0bae)))))) (q (q (q (q (q (w 0x1d2c3a44a0f8cde 0x1b443af86948e93 0x1fcc162895c943f 0x29a4aec7d51036) (w 0xc4201840f00e2 0x288606a87ae80e3 0x25863f9896113b1 0xa4c2f98a0d05da)) (q (w 0x288e40082310c5a 0x28624b0c9611001 0x2834181800d044e 0x289611882ed12c2) (w 0x100c03881a50159 0x15ac3bf88170a7a 0x1aec131805700ba 0xe741d486ef0ce2))) (q (q (w 0xcdc145829106e6 0x8c42fa824d141a 0x20043ea82c5040e 0x11cc4d5822c80e3) (w 0x1c6418d80c3005a 0x176c177866f0fca 0x27644b082750dda 0xfc403882510fe6)) (q (w 0x28942f986190c36 0x17d440081dd1446 0x1c6323864b0462 0x1c20d2c02d0635) (w 0x17d430384990922 0x15543cb83dd138e 0x271c323881b00a6 0xbfc4cf827a80e3)))) (q (q (q (w 0x258c4764671842e 0x20043f987e505de 0x3433886bb8462 0x81c2aa80530bea) (w 0x1aea338c2450492 0x1c41248671043a 0x271c32586070922 0x1c63cb85f5040e)) (q (w 0x180a338c0db0625 0x192c30146bb8c8e 0x180c323881a92c7 0x25bc3f9499f8bea) (w 0x9b24ecc2311357 0x276436982b50042 0x9ea4ecc0531002 0x7740e887ad0676))) (q (q (w 0xbfc17e800d13b2 0xcee029831905da 0x1f0c4ecc09d0361 0x7740e881c50f5a) (w 0x2762511c5110376 0x26413649d983c6 0x27043f240998136 0x1a4c33b86d90fe6)) (q (w 0x1ea606d87a88137 0x26e3d4809b02b5 0x17cc1a783490365 0x9b416b827b0c36) (w 0x276404c809b00ae 0x20041188511012a 0x26602985af1446 0x17cc1a783490371))))) (q (q (q (q (w 0x2f418343498c36 0xb5c03e8294817b 0x18b430c83f10efe 0x9ec0dc80bd0be6) (w 0xcec04c83490736 0x26c03c829480fb 0x26616b826d00ae 0x9b41bf82b511b9)) (q (w 0xc1400680690fe6 0x9ec30d85f305da 0xad44d540998132 0x10542038069014e) (w 0x9dc1828591001a 0xbb42d782490462 0x163426083f08137 0x17cc04d827b017a))) (q (q (w 0x8c404c86310c5a 0x91404b82490aaa 0xd3c13d409780a6 0x18b42c484c10be6) (w 0x268429f83f10c62 0x26404b877e8133 0x16bc511880100fa 0x924122833b00a6)) (q (w 0xbbc3f2407d8aaa 0x1f416487f312de 0x124419d8a231002 0x8c430384950932) (w 0x91412483dd00a6 0x1f62d785f512c6 0x1b643b3895912bd 0x1cc404cc677012f)))) (q (q (q (w 0x1dfa04dc1dd0a36 0x1c403e40bd887a 0x17d43018797133e 0xc1637783a880fb) (w 0xcee1f8899d1431 0x27da1cdc5af08c6 0x17cc30c83f1133a 0x1f542d7896105da)) (q (w 0x23762c4853e8983 0x9344b0c27b1432 0x8c42fa83490982 0xf742aa839b0b5e) (w 0x1e5c03e896300e2 0x78c04e43498bea 0x12fa04ec2ad012a 0xeac40b86ed0ebe))) (q (q (w 0x1ebc268835f1296 0x212c3f280db013a 0x14441a482ad04a2 0x16bc1ee855500a6) (w 0x258c40082c503ba 0x1f43ea85f50f2e 0x8c40a1895c813b 0x9441cb89608693)) (q (w 0xcea1cdc0530556 0xd241cd809d0a16 0x16bc03883dd0aaa 0x1e5c4b1880103ba) (w 0x11ca04ec07d0bea 0x286406d8541077e 0x45c196433b8fca 0xd2450287f28693)))))))) (q (q (q (q (q (q (q (w 0x1d9c38c88550676 0x1bb433b866f0db2 0x1f141c283a90dd6 0x20040ee82c5013a) (w 0x17d42d787d512c6 0x1c43cb85550462 0x7443d6407180fa 0x218c0ac407d83ba)) (q (w 0x1c44cf409d865a 0xcee459869480e3 0xe6e32e865b0009 0xeca1a4c38b0691) (w 0x1c440e44bf8726 0x13444b940718972 0x13064b282508973 0x47c43a88790919))) (q (q (w 0x232431e465b88a6 0x114c244465d8e4e 0x17d425886068e33 0x11ac464c5110e4f) (w 0x134428b407180e2 0x25760e885169297 0x123a4b0c9dd0919 0x1d744ab4963821a)) (q (w 0x253437689a18cde 0x276608d81589357 0x1bbc34bc7550d2d 0x22da512c1551447) (w 0xde43a34a278986 0x18f432082a10b46 0x1f144d287ae9453 0xea41d5838506be)))) (q (q (q (w 0x10ac3ea877f058a 0x287c1894a2b885e 0x21bc06b820b02b6 0x1b0c3318661000a) (w 0x1b0e0ee87e504e6 0x11fa038c0711021 0xfc2516c0c30986 0x120423f840b09ca)) (q (w 0x28c62518812945f 0x176c1bc83830d85 0x1c843b3848910aa 0x28aa519c11d0226) (w 0xea428d8373087a 0x2832515c6eb0e62 0x123c2288a3304fa 0x28ac33b87210912))) (q (q (w 0x1f940ee855507a6 0x28ae12487d5058a 0xde41c1835d0d85 0xeac02c80c70616) (w 0x1bac0ac81550752 0x123c39086770d26 0x1f541628a2b021a 0x9241e981dd0fca)) (q (w 0x24c2361c05307c2 0x2002515c27b0c5a 0x1b0c40d4a338c96 0x17d425188131466) (w 0x1e5c4e380710c8e 0x146a361c5f50c0e 0xd7c3f245b98b72 0x25c33b86eb074e))))) (q (q (q (q (w 0x1ebc03e87f306fe 0x192c40082310c96 0x221422e8812812f 0x25e029809709ea) (w 0x278c442c9070fe5 0x1c411883d3012e 0x1e5c4e3864b0d86 0x1fcc4838812812f)) (q (w 0x277c402490787a6 0x128c48387f10fc6 0x8c41e986c3012e 0x1c44e3864b0f2e) (w 0x128c22e8a2e812f 0x243c12846c387c2 0x934442880093c7 0x1b0c1ee881313c6))) (q (q (w 0x2404325823107a6 0x271c038809700a6 0x1b4c3ea46c384ae 0x1c404b89010d86) (w 0x94006409780a6 0x28be230800c8d87 0x28d602989010da5 0x223a51bc3cb0a81)) (q (w 0x128c3034a398716 0x165251ec5f51477 0xbfc00686590452 0x1656301831b0642) (w 0x25c48085570bea 0xfac15282750a22 0x14c51e83e10846 0x13fc0f28672947f)))) (q (q (q (w 0x207400680310906 0xc8417685f105fe 0xfbc51f83b30636 0x93451e83e107d6) (w 0x240411882ab054a 0x278c288809700a6 0x1c40298901146a 0x188c15a85d089ff)) (q (w 0x1cc43ad83ab0a36 0x1b6419545d18dd6 0x28f403846738cee 0x240602983e08db3) (w 0x240251ac1750321 0x1e5c36c89df128e 0x1b663f983d30462 0x1892480c0790151))) (q (q (w 0x1d7418889df8bb2 0x1a72337c66f0da2 0xb6c054469d8eae 0x5dc006827b00fe) (w 0xe4c4b681b50276 0x10bc3d787c50efe 0x14c1f0842b0846 0x1d761c9896c8da3)) (q (w 0x7440e281db0da1 0x146a51fc5110376 0x10f4454c48f1152 0x9341e989470da2) (w 0x10bc3ae810d0332 0x666288805307c2 0x5540c486a50d29 0x66406984d706d6)))))) (q (q (q (q (q (w 0x1d740b6810d1036 0x10bc2888393036a 0x66602983e10856 0xf4c4a389d50f89) (w 0x21bc06381548d4b 0x198c33b86610d26 0x225c42b870b0e42 0x1f544a387c507d2)) (q (w 0xf4c35284d3098e 0x4643e246618832 0x1eba330c661128e 0x183445b85db1292) (w 0x198c26b87ae8cc7 0x19840cc81e5128e 0x181c25183e1147e 0x14c2fa83d30ca6))) (q (q (w 0x93412480710f2e 0x25c40e88010db2 0x198604b881c8333 0x2872331c1950f4d) (w 0xd844d0879703ba 0xc0c2f946778cc2 0x1d9c4c546a588c2 0x17443ac87690e82)) (q (w 0x15141f4860d0e12 0x131c4b585af0832 0x19841b0867709a6 0x1e5c0ee80970aae) (w 0x17460ba80c0812f 0x25c3f2466181e2 0x6643f2409789fe 0x17d430184ff012e)))) (q (q (q (w 0x25c51d83e0812f 0x1c62fa805300e2 0x189a04bc7310a2d 0x12b430341998c1a) (w 0x246a313c5f509ff 0x278c1268801110a 0xf4c118864b0da6 0x14c44485f50c0e)) (q (w 0x180c3f2881d00e2 0x38425c46778bea 0x13e40c887bd0973 0x186c1a888291066) (w 0x129c30346d18a22 0x1c4385c5f50db3 0x1d7603380a48e83 0x14fc46e84691455))) (q (q (w 0xf341e780310012 0x2423485f2879b 0x162413d822b0602 0x1d9e29e85410c5a) (w 0x65225cc4b90f5d 0x12e40f08183144e 0x246c22981610376 0x246a3dec2770012)) (q (w 0x1ef403fc07f0972 0xf4c303815d141a 0xf841f7800908d2 0x155403886770e82) (w 0x9ea3dec0530bea 0xcc42f986d100fe 0x9e00f802702ca 0xcbc198896d0305))))) (q (q (q (q (w 0x65c31785f30602 0x12e40298967031a 0x11a43de80271236 0x181c21785110012) (w 0xfbc1e9881d07d6 0x1c43a0805307c2 0x17d42aa8677049a 0x5d40bd839c804f)) (q (w 0x1f140e588b680ff 0x164431c84c31466 0x3041ce85e904ee 0x12e44b3807f11d6) (w 0xc0c19b891b08a6 0x1d9c0138943001a 0x2074323864b079a 0xfbc1f5824d0612))) (q (q (w 0xf84303842f0856 0x9242aa874100a6 0x1c42fa83d30cee 0x17d40388607113a) (w 0x17d427f85f50c06 0x1da435b402780e2 0x9c118890680ff 0xe2c44940278e82)) (q (w 0xf36519860282f7 0x9e40e85f5004e 0x12e61b580e10b95 0x18822aac9cd061d) (w 0x1d1c2d145cb8ade 0xd6c20e82a10c5f 0x18f442782870b66 0x1db431086250a26)))) (q (q (q (w 0x1da43aa875b0e62 0x183438c87210e4a 0xd3c2f94677899e 0xda4311434f86a2) (w 0x19dc40843518ae6 0x13fc01383d30a8a 0x1b6440980710bea 0xeaa33bc0710bea)) (q (w 0x26c424646b78586 0x1c962eb84888da3 0x1f9c01383d31379 0x1fa42fa807109fe) (w 0x26b23a3c6770e82 0x1f8c32987ef0c1a 0x1f9c26784530e8e 0x19dc01383d30fd2))) (q (q (w 0x17d403884ff0e82 0xbec26088008cef 0x22dc0dd86d30636 0x14c44483d308a6) (w 0x19dc1f08947099e 0x9c029874100e2 0x1c42fa84ff1022 0x88c15285948983)) (q (w 0xbfc17d800d04a2 0xe7c36983210636 0xf841f584230982 0x17d43a086771112) (w 0x1c4288855700a6 0x9e4e380270c3e 0xcb2038c4ad0c01 0x14fa111c3a911b2))))))) (q (q (q (q (q (q (w 0x28941d544c1881a 0xd9c0e783aa8b2b 0x12e626d84b88cef 0xcda369c3850c81) (w 0x136c4f947418266 0x27a4312474786d6 0x1d9e1ee84b08eab 0x221a3dec0d50f55)) (q (w 0x23e23f7c0d509b6 0x1d542384857894a 0x21be306875589b6 0x11c2442c5990c79) (w 0x12a4302489389b6 0x17d43288602912f 0x9d413b839c91b3 0x17d4297855e91f3))) (q (q (w 0x240038146920f 0x25ae32a885692cf 0x28124c5c5050935 0x320d2c2fb034a) (w 0x1fc39049a1827e 0x214c452847080ff 0x229602e877e8e43 0xc6237dc7590df5)) (q (w 0x26b613b82fd045a 0x26c602880530671 0x23da4e6c42d0b55 0x156a4eac59f0b42) (w 0x11c0b44a0d8a5e 0xb444e4827a943b 0xe524e4c3bd05ba 0x289e1db83bd05ba)))) (q (q (q (w 0x188a515c5070a51 0x19443044a3f8ade 0x290e07b83209483 0xedc1de82db0729) (w 0x291e2f5831a948b 0x214a524c17706a5 0x8c1904a4b92f6 0x15f431a4a4d8042)) (q (w 0x24461538910949f 0x292e0928a4b10a1 0x2442528c0490abd 0xef418d832105fa) (w 0x295607f848094a7 0x295e23789e90c41 0x1252cc5ef0631 0x93c19c466b8cd6))) (q (q (w 0x223e1c2888e94b7 0xcd252ec2290639 0xaac19c4a5f855e 0xe8a530c2fb1096) (w 0x17f442543a38b32 0xb14161878894c7 0xd9c26d888e94cb 0x1bd637b86f4911f)) (q (w 0x1b4c4bdc97b0915 0xba2534c60d14cf 0xb1c3d14a6b8516 0x195447e42c78eea) (w 0x11c02580a294db 0x354229886e94df 0x7cc1ca83ba94e3 0x29d6027833494e7))))) (q (q (q (q (w 0x1c82449c0e11125 0x94240472188a6 0x29de2f180fd02d6 0x1b4a355c6f70d55) (w 0xd9c3d746d38c1a 0x265c37e46f7903a 0x235237ec3c507d2 0xef246ac6d3070a)) (q (w 0x294c1db499785ba 0xbec17f814894a7 0xa4148822c8293 0x2166015885894f3) (w 0x275a425c5f91095 0x17e430149d78bee 0x28ee2fb8a3a94f7 0x1d0253ec0f70635))) (q (q (w 0x17f450047418bf2 0x1d1e07087469403 0x12522c1ef1489 0x197c00246678cce) (w 0x1633280048cbf 0x2ca021c6790085 0x1afc13940b38d0a 0x19e636082728ccb)) (q (w 0xa8a139c6c504e5 0x1b3417c42a38d96 0x1a1638383e885f3 0xfa235fc70907d1) (w 0x1c3c1f446c18e1a 0xfa638883e88d8b 0x1772365c74f0bb9 0x1da435445dd8ea2)))) (q (q (q (w 0x2ce3af80b28d53 0xa8a365c75f0d95 0x1cec34c42a38e96 0x19963ab86648d33) (w 0x197a342c7570d09 0x1d6433c465f8eb2 0x1afe3ac86be8cf3 0x1c0a357c7530d5d)) (q (w 0x1d4c17c46cd8ea6 0x163a1800485f3 0x1b02139c74304e5 0x1cbc33e46c18e86) (w 0x1a0e39786828cfb 0x1b12333c72f0ccd 0x1ba435146c58e5e 0x1ba650083328d47))) (q (q (w 0x27ba204c1cb0811 0xc4410582f305e2 0x4941944703862e 0x17f42af470786fa) (w 0xca2386c2490e13 0x1c463b9870f8dc2 0xc72175c2a705d5 0x1fca397c2fb043a)) (q (w 0x214a39dc7c506fa 0x9242ad474390fe 0x1d3e27a863a8e97 0x17fc0a28a6f0671) (w 0x1d4e01683188ea3 0x65a3abc9ad05fa 0x26123acc32114f2 0x11d23afc45708aa)))))) (q (q (q (q (q (w 0x35419dc15b0676 0xa4c2c8476989a2 0x18dc18c8411135b 0x10462ef85e50c6a) (w 0x244c45989330621 0x18dc14789089267 0x1c6c4f949098c76 0xb4149822c8e37)) (q (w 0x18dc2f583190636 0x1d5c18d49f38c76 0xb3c13d475785fa 0x4444f842cf85b6) (w 0x10e421d83e885b7 0x29fe12e832c9403 0xeaa540c0d102b5 0x118c4cd4a83858a))) (q (q (w 0x3024cdc6190a16 0x5d417f8465027a 0x1434640c181de 0x46c335468d8256) (w 0x56c0ac80d90192 0x4440648154950b 0x16c02c866a950f 0x145a542ca87150a)) (q (w 0x13144958a879156 0xbde17b83289513 0xe4c19b4a8b8222 0x13142374a8d8286) (w 0x2a462628516951f 0x43e064810f02a9 0x22cc445885508e1 0x2a4e28b87330e62)))) (q (q (q (w 0x9cc3724a958986 0x14344427386e2 0x1a261c5864286e3 0x28a372c0c50ccd) (w 0x10ec28e4a9780f2 0x16408a81589533 0xb6e08d82da822b 0x2a6e0fd81e50ef1)) (q (w 0x21f254ec1170651 0x1cf439886e11116 0x2a7e3068a3e90fb 0x1892371c6e306dd) (w 0x15bc4df46118c22 0x26860a289a09543 0x2a8e21f86850e25 0xbe61a182f913d9))) (q (q (w 0x1842140c2810c55 0xdc4073434386b2 0x16c06c815a81cf 0x32406284de86e3) (w 0x284c36089f10e5a 0xc7c2f586368c23 0x2a9e30a8640954b 0x107431e4aa986f2)) (q (w 0xde41d34aab8a36 0x107e20f851a955b 0xe9a557c0310019 0x8b21bbc35906ee) (w 0x1644ec4ab18b0a 0x324058847093b3 0xa0614182808163 0x1902141c69902a9))))) (q (q (q (q (w 0x1c5421f4ab386e6 0x14e629c86208e2b 0x9ea55ac6150c7d 0xf7421a4ab78eae) (w 0x143404784430b4a 0x45408789ee9573 0x1bd434d837706e2 0x145a55dc2bd056e)) (q (w 0x133c55d8abd8e7a 0xe041b289ee9577 0xddc1b88115021e 0x1bd434d83a90756) (w 0xdde26785170e7a 0x188428e83f711ed 0x183426783651556 0xd6455643819522))) (q (q (w 0xadc15e86c686b3 0x169c126855a955b 0x12842f68558957f 0xd0c45383589583) (w 0x2b1637a83a69587 0x23da457c8af074d 0x1bbc1d34aa99552 0x186c31c4ac78d2e)) (q (w 0x2b2e3338aac9593 0x218444589590651 0x2b361d486eb12b3 0x168a567c105121d) (w 0x21c32286830e8a 0xf411b82330bb2 0x222c0cf83490652 0x56434986a910c2)))) (q (q (q (w 0x18f201ec38b022e 0x218c1a440878b2e 0xabc13d45a382b2 0x179c30d855f0ab2) (w 0x1a0e31d86370b0a 0x21422d1c1170b45 0x2b461a487458dba 0x105a1bbcabb06ed)) (q (w 0x1dc2b685c709fa 0x1564080802f07e2 0x1194231800d131a 0x9ec25084510bda) (w 0xe5c0618027049e 0x212c530890f0672 0xddc3e281431572 0x204440e860d099e))) (q (q (w 0x144453d8a3b0c8e 0x1de17d88a50bee 0x51409f81a50019 0x17dc22e84a3093a) (w 0x30c54a863a882f 0x69418d822d0526 0x191c1c282fb140a 0x13f63e28377103a)) (q (w 0x1d422e3c80104ae 0xb7c08581e300f2 0x94c13d800b000e 0x29844878339072e) (w 0x20442e381431096 0x95c0a58077082e 0xbec40088a50bee 0x298447c8ab680ef))))))))) (q (q (q (q (q (q (q (q (w 0x191c30284971096 0x17dc3e28377103a 0x1dc51d88111002 0x1e43d7441784ae) (w 0x2a4c16f84d10146 0x69c0d680c304f6 0x29844878373072e 0x204420b81431096)) (q (w 0x15c2fb80771476 0x102c1e84077914a 0x18d20d3c47f0902 0x191c4eb41ad8c36) (w 0xf741f842df903a 0x18dc34185830c32 0x9741a444178c76 0x97637a86e10752))) (q (q (w 0x2a2a1a4ca87109d 0x27c4542849790c6 0xfc22e3ca1307d2 0x159c40c46839336) (w 0x18ec2c186828ea3 0x13343d785c70832 0x16402d84c309a2 0x1b8453f83a894c3)) (q (w 0x145c0a7873d0dea 0x29865448a611526 0xb7c428825d0ee5 0x2a16261863694ff) (w 0x1dcc28b88cf0c16 0x2074323825d0e7a 0x1cec53f881106ee 0x2b2a12ec7f30f8a)))) (q (q (q (w 0x1b841ac83a91516 0xdfc42787730dea 0x16c02c82df06ef 0xb7c530881085bf) (w 0xdfc1bb881d0c8e 0x16c03b87f304ba 0x200203bc80100b2 0x95c51d881109fa)) (q (w 0x306060800c84bb 0x2064323824f0dee 0xe9c0d2856714f6 0x30c0ad86970dde) (w 0x212c487833906e6 0x97417d85f70286 0x97640b88010fe6 0xb7e50281a50459))) (q (q (w 0x454087837113e1 0x45630689d2821f 0x11fc240840b07e1 0x97603b825c89fb) (w 0xdfc196825f0751 0x1a5c377869310c2 0x128c24e810d02b2 0x25a239dc45d0bee)) (q (w 0xe9a4b4c4d706ce 0x125c0ac49db93b6 0x204224bc2db13e2 0x97403b88010e76) (w 0x185417a89828e77 0x46c1e1849713da 0xf042e34497813a 0x15d42e34a618786))))) (q (q (q (q (w 0xcec465862101b2 0x46c53084cf0c1a 0xcea465ca89013a 0xcee06c84170986) (w 0x105e2d289471581 0x1a0c19d83f30b8d 0x1da440e87af0c8e 0x2a242fb8a611196)) (q (w 0x27408d85a30f8a 0xbd41bb82728677 0xe9c19383710ed2 0x1bd4370869b092e) (w 0x247c3b982b7057a 0xcec04d841d0c86 0x46c2b38819082e 0x17dc184809d021a))) (q (q (w 0x251c2b0409b86fe 0x3641bb409d8b4a 0x107c0cf42739526 0x1a4c34b86a90e6a) (w 0x1a0a0cfc11702b2 0x35454942f5922a 0xb0c182433b89a2 0x67c0ac803d0d2e)) (q (w 0xbd43e2803d822e 0x16bc323833b0f5e 0xe04312419f86fe 0x1bcc44588671172) (w 0x97c1d486eb0dda 0x2074267860d1586 0x8cc40c809d033e 0xdfc04d8231046e)))) (q (q (q (w 0x1154547409b8bee 0x67e2f684a0813b 0x1cec400809b102d 0x11fa04dc25d00ee) (w 0x25a212fc45d0946 0x41440e87af0c1a 0x14344eb84fd0c8e 0x128c22e87c50a16)) (q (w 0xdde3b98642860b 0xdfc01e83051021 0x97403b88010b5e 0x191c17a43058136) (w 0x1f1440e87af0a1a 0x145c06a84cf05eb 0x256c349873102b6 0xe062d7837f007a))) (q (q (w 0xcec17a84cf04e5 0x16bc1bf803d06fe 0xc144008381046a 0x285c03b825d0136) (w 0x1de2678516807b 0x26e16e82d104f5 0xf412ec6530c05 0x133c43542738bee)) (q (w 0x204440e860d13f6 0x12842f6855e85a3 0xbd626787fe85bb 0xf43258a3b05a1) (w 0xf62fb860304e6 0x285a139c1dd1001 0xf601e82730ca6 0x9ce3e28a450efd)))))) (q (q (q (q (q (w 0xf62fb803d0c05 0xb4637588610651 0xd942b989c50755 0xcee45383aa860b) (w 0x9421c0c37f12b1 0xfce2af8559055e 0x2b3220bc5670ff5 0x159c405441f86fe)) (q (w 0xe1448f44979012 0x168e45a847089fb 0x1d4c18d45c78a2e 0x1cd614986388d07) (w 0x1cee28b88ab0c79 0x2a23a9c60d0b32 0xc6a3b4c2d3011a 0xf440948cb820a))) (q (q (w 0x1a0c5588318807b 0x1a0e2ef85e50c6a 0xf424a3c4270b55 0x8ec1934959881a) (w 0x8f4195495b86f6 0x27161b0862292d3 0x138627584e107e1 0x29862fb84a70c09)) (q (w 0x29fe0e884d710d5 0x252a543c6530c11 0x1924300494b83ae 0x2a5625785f9151f) (w 0x190a319c57d0c65 0x17f452d4ab18ee2 0x26bc3b8863e94b7 0x29460238a50956f)))) (q (q (q (w 0x1cc4560c85f0915 0x2b362eb848a9587 0x1daa561cac30a2d 0x94a4c7c60d131e) (w 0x94e02982af0aae 0xf8a302c6470c09 0x5a21f1c49d0856 0x2b4e03081e90262)) (q (w 0x5aa341c6830821 0x2b0a56ac167008a 0x1be41e24ad78bae 0x185447b4ad98736) (w 0x190c32084210b3a 0x2b6e42f888b0912 0x2b762c082250a7d 0x2b7e2ac80270ab5))) (q (q (w 0x146a570c9af1561 0x14bc29f4ae38396 0x2b9e297853c95cb 0xac452f4ae98ada) (w 0x4ec0a0800c94bf 0x127e22e849e95d7 0x212a576c24f120d 0x29d617d85f914ea)) (q (w 0x102439885d71581 0x5f428b44098a36 0x17d42978ade82fb 0x2bbe22c8ac29583) (w 0xa041d54af1898e 0x47c246428186ca 0x2bd629785f295e7 0xca257bc2ef0621))))) (q (q (q (q (w 0xa0c36a4af986fe 0x11f4017847e8507 0x1aac1c5819a95f7 0x2aba355c8510ee6) (w 0x2bf6190831b05fe 0x55257fc0d302a9 0x2bf42414b0183ba 0x2c0e1bf887e95fb)) (q (w 0xc42582c64b0c6d 0x7045614b07922e 0x75c4a64b09824a 0xd9c4ab494d86be) (w 0x2c3610f83209617 0x2512587c0e10621 0x14ec241494585c6 0x2c4e1e584829623))) (q (q (w 0x24da387c70f0e51 0x177c30149378c92 0x14a62208528962b 0x127258bc4ad0c11) (w 0x231258cc5f70946 0xbbc54e48c5894a 0x2c762fa86009637 0x120623f840b0901)) (q (w 0x181a58fc5e309fd 0xb441d34b218bc6 0xb0e16183a89647 0x12bc592c6550c11) (w 0x2c6e1c58b1a964f 0x1272594c6750625 0x180a595c49b00a2 0x128c5954b2d8bee)))) (q (q (q (w 0x1802595c5f708ba 0x18062fb84a50ca2 0x9aa597c57d0a7d 0x76c4f34b3180ca) (w 0x243607c890c9667 0x145a59ac3950765 0x70c1d34b37838a 0x6b62be81ac9673)) (q (w 0x11ca59dc52f0a81 0x1ec0c94b3d960e 0x27861b289e0967f 0x47c57cc2ef15f1) (w 0x1d1e30687469683 0xdda5a1c7490b81 0x22b432143778dc2 0x111c03d80ac968b))) (q (q (w 0x2d261038542968f 0x6425a5c1d7074d 0x12725a6c1f701ee 0x924134446388c6) (w 0x2d3e1248338893b 0x13fa5a8c0ff0639 0x3ac18e4b538bf2 0xa441154b55843e)) (q (w 0x5fe0bf835296af 0xe9a5acc47b0a81 0x22041954b5b86c2 0x2d7e2ff86d896bb) (w 0x2d861bf860d1305 0x19b25b1c2a90b55 0xf5438c466d843e 0x239616588e496cb))))))) (q (q (q (q (q (q (w 0x24c25b3c5fd0669 0xe2447b49318bfa 0x18344354b69870e 0xc41154b6b899e) (w 0x2dbe32388f496db 0x1cea5b8c52f0e19 0x2dd62678b738c1a 0x2dde0ef81cb0ef1)) (q (w 0x9ea4bbc1dd12ed 0x38c3354ac99592 0x133c5074b79819e 0x47c440832896f7) (w 0x2bfa5bec85f10c2 0xdac4a94b7f837a 0x106c1ed49538c1a 0x2e0e1bf893a9703))) (q (q (w 0x2e1636f89af10a5 0x2e1e26b836713a5 0x29a25c4c0fb14b9 0x2b1c0aa4b8b88a6) (w 0x29562568a54958f 0x2e3610e802104d1 0x122a506c24d1419 0x1740ad48c7918e)) (q (w 0x27764ee848a971f 0xeda5c8c22511b9 0x10cc2d54b9383d6 0xdfc36e863e972b) (w 0x2e662528606972f 0x18225cdc0c313d5 0x18344424b9d8952 0x13fc2f28b50973f)))) (q (q (q (w 0x221e267888696a3 0x56a59ac1eb1669 0x10b41f041cd839a 0x2e725d1c55b1743) (w 0xc0419a4b9d8caa 0x2e9e2578608974b 0x23ca54cc4cd1531 0x11dc5734ba98962)) (q (w 0x2eb61fa84de9757 0x1c96555841b0e49 0x2922506c5fd1419 0x133c38d4baf8602) (w 0x2ece01883ce9763 0x2b7a58cc45d1631 0x17dc4624adf8bea 0x2bd62fa8af4918b))) (q (q (w 0xc1227ec1cb09f9 0xfac22643058582 0x17842b0444d889e 0xbfc5aa444f8aba) (w 0x158625489288abb 0x24a626284cd07d1 0x2c42068c0d10dc9 0x18dc31d8aa50bd2)) (q (w 0x2562372c10509ea 0x18ec2f484830062 0x13d40828637154a 0x2c4645287968bd3) (w 0xc5a5aac2130625 0x79c0c14bb5922e 0x8b40ca81970012 0x13a431b422d94f2))))) (q (q (q (q (w 0x103431d44e98c32 0x218442f8b5c976f 0x2ee62fb86ba96bb 0x14fc5d9c40b1765) (w 0x2eee2be8b6f0a7a 0x21e60aa887910a5 0x122a5dec0650019 0x91c1344bbf8226)) (q (w 0x7840c04bc180ca 0x11ba0c0c1b70372 0x19ac56c83e90996 0xe6c34380e49787) (w 0x2594598800c81cb 0x2f16096800c8d0f 0x2f1e3bc81d50f4d 0x2f1c0e081c90eed))) (q (q (w 0x2f2621e881a978f 0x3925b0c2ef16c1 0x39608f8121024e 0xe92456c8ad1109) (w 0xb461bf82ef05a2 0x2f2e1c581250659 0xf6a5e6c6130c79 0xbc442d4bcf8e0a)) (q (w 0x111422083f090b7 0x146c1fa8516888b 0x18162fb860487eb 0x8ba59cc3851671) (w 0x191c4134bd191f2 0x167c42148299052 0x12b44134bd38b36 0x72c4e74bd58f46)))) (q (q (q (w 0x8fa5ebc385125e 0x1cb25ecc6670d6a 0xec3354bdb8d82 0x61c065819b033a) (w 0xec0ce40cb81ba 0x33c5bc81710336 0x1a8c39580cb175a 0xfd420e83e90d0a)) (q (w 0x1bac35485170a36 0x72c1d386f31172 0x1854495884f0c86 0xee5eb83850c82) (w 0x32e55182bf11ed 0x1e9406ec5f90d75 0x48c24541718f26 0x66e4398338830f))) (q (q (w 0x1d2a0cec0db139d 0x2b143b942bf8a5e 0x72c1c2803b083b 0x17c1cd867a8077) (w 0xe6e1898b55041a 0x185610a86670d61 0x19c41cd8261002a 0x13142e3426181b6)) (q (w 0x19ee08f88788737 0xc4a205c40b176d 0x8c1324685841a 0x34c3d846a384d6) (w 0xc4400c86148d53 0x197c3454019861e 0x70c08c88788c2b 0x92c1ef855e8d17)))))) (q (q (q (q (q (w 0x90c4dc46b18bf6 0x1cae2fc8333066e 0x2d3a3a5c35f161d 0x17bc1a9492b8bfa) (w 0x47c19443538bce 0x17f415f49b985de 0x12602483e0958b 0x1b3650986cd07b5)) (q (w 0x21da587c2371345 0x2d3e44588778c1a 0x23da5aac69b02ad 0x1a645bf4bad8ae6) (w 0x2ede08f848e96ff 0x258a5e7c66b179d 0xf3a4b1c33d07a6 0x176c5794bd7805e))) (q (q (w 0x2db429e4bdd8656 0x3d40b24b6d8a7e 0x2f7e090848a81eb 0x2c028804d0301) (w 0x28760278a1c8303 0x2f86237801b01c9 0x107e0ee811f083d 0xf825f1cb03091d)) (q (w 0x70c1d44be5894a 0x22fc1d24be7870a 0x2fa6267871c917f 0xea25f5c66b0e09) (w 0x132c3104bed83ba 0x24b42504bef8c1e 0x179418c492d8286 0x2204388864297e3)))) (q (q (q (w 0x2fce08f837f1606 0x625fac23716c1 0x2c3c1888329015e 0x278451f823d05de) (w 0x1b8430683611382 0x1dac43387730cea 0x260a00cc37f10ee 0x2c0c5f188810a9e)) (q (w 0x278608f837f17e6 0xeaa51fc0f902cd 0x22043884a099412 0x23445fbc87f0e23) (w 0x22125fcc37f023e 0x8341874bfb92fa 0x2ffe36e887697fb 0x21de43b88d30749))) (q (q (w 0x18f2600c2f1061d 0x199439f4c038b3e 0xc0c09d8660980b 0x2c4346446188c2) (w 0x1a363648a008cc3 0x301e4f6823513e1 0x145c28d84c71401 0x44c08e866a9813)) (q (w 0x303621c88f69817 0x2d6a607ca010a35 0x135c4ae4b5b83ba 0xe401b8bdc92bb) (w 0x19e43594bdd823e 0xde43634c11847e 0x1ac07a4c138706 0x305609389f081eb))))) (q (q (q (q (w 0xe944d18259061d 0x96637a86e10cea 0x28fa60bc025079d 0x77c1614a3f83ee) (w 0x306607189f08587 0x306e02c811d02ad 0x2e0260ec6671825 0xf642464beb97d6)) (q (w 0x12d2246cc0b0cd6 0x137260fc4890842 0x122226ec6c10e5a 0x15dc31146c19702) (w 0x1cb61bf863e8aef 0xc5a5c0c177035d 0x24ba610c35d0422 0xd942bb4c238742))) (q (q (w 0x1d6607b87588aef 0x4a2612c0f7121d 0x24a437e86910006 0x1d62094c4c507f2) (w 0x93c2af469183ee 0x182c55983368eb3 0xe4413d4ab38bbe 0xd7418b4391871a)) (q (w 0x184c1f44c278412 0x108632186410842 0x21c2553c387154d 0x21c610682ef0412) (w 0x15ea614c41b0a35 0x132c50943ff87fe 0x13bc3d7457b89b2 0xd6c6004c2b902a)))) (q (q (q (w 0x27b430b874c9803 0x11cc1fc8ad88c2f 0x1764310474d88e2 0x2d5e0148b56985b) (w 0x8aa17bc12105ed 0x2bc30a4c2f8b12 0x7dc0ff87b4815f 0x30ce0a083329863)) (q (w 0x1b8a61ac37b0d8d 0x7f447446e38cca 0xb8c4cb8a72986f 0x160429f4a738cae) (w 0x4340b345818436 0x30ee47283b29873 0xd843154c3d872a 0x30fe2ec830e8c57))) (q (q (w 0x1b1a620c06d0efd 0x1892621c35506ba 0x7643bb4c3f987e 0x311e2c48634988b) (w 0x1ea43c580e10f21 0x7840f487769893 0x1e9c0fa87789897 0x87c59d4c4b9896)) (q (w 0x313e0bb827a989b 0x31460cb819100f2 0x9ea629c21f1409 0x30ea62ac399072e) (w 0x38c0574c3b82ee 0x1ef63de879298af 0x316607781010019 0x743a64c5b8f16)))))))) (q (q (q (q (q (q (q (w 0xd74108830e98bb 0x317e181892a8423 0xfd4605841b07d1 0x53406c851b1522) (w 0x30f60bb8c3c98c3 0xb840404c638322 0x318c0c683b30826 0x30da61ecc3d072a)) (q (w 0x4c40b24c378cae 0xb541ca4c6380ca 0x2e4e5c983bd18cb 0x3214ec29d047d) (w 0x318c0064c6780d6 0x221430984dc98d3 0x273415f44dd87aa 0x9ea15fc5fd16e2))) (q (q (w 0x992309cc5513f2 0x25124fcc6a3045e 0x207440d87af0c9a 0xa1410a49459002) (w 0x268c14e864298d7 0x4cc0f68166853b 0x2e8e5d1855e98db 0x1222637c9cd0ab5)) (q (w 0x26bc45c885318c2 0xa1c3714c6188a6 0x1b8e08c8a68850f 0x114c4a584d10b45) (w 0x18341b387548b47 0x29a63288a7a8eab 0x2d400381370215 0xb64024826a8217)))) (q (q (q (w 0xac44e6842d04f6 0x17bc19988730e1a 0xb662fc83390602 0x30f2638c21b11b9) (w 0x2b0a481c84d1206 0x214a61ec1250396 0x31d608f8c739606 0x19b452c88dd04f5)) (q (w 0x19b6134826d054a 0x226a63bc1fb0765 0x2ef244dc0650262 0xbf453e4bbd80d6) (w 0x274429f4c7984f6 0x31f62578a8e98f7 0x156c5d182a91661 0x31e453e82450bde))) (q (q (w 0x87c3364a7d842e 0x2cc60ec877e8cdb 0x18225aacb550e51 0x291c49b4c798c8e) (w 0x30c06a87af148f 0x14fc01789d098ff 0x179418e89d18a82 0xbf446f4c818bc2)) (q (w 0x22a246fc31b0642 0x2b0a641c43907aa 0x2c545824c85838a 0x15c45d64b058c96) (w 0x2062208080962b 0x29025d6c3cf130d 0x4643904c87895e 0x87c64086029913))))) (q (q (q (q (w 0x15745de866c9917 0x23a40b088e28abb 0x2ef663c86bb1002 0x2462646c4b118f1) (w 0x165c2274c8f8426 0xb6612482d89923 0x324e08f8b851371 0x3256367885f10a5)) (q (w 0x1caa5d1c2491745 0x26c4006472b98aa 0x326607085a2992f 0xbbc4e189170e95) (w 0x245e0f080f48e97 0x95264dcc950621 0x166c47b42a5854a 0x15e66028578993b))) (q (q (w 0x2632602cc4102c9 0x114c30684b50b66 0x222c3998513099e 0x114c23887171166) (w 0xefc57445b3899e 0x31061c5890a95d3 0x14760ed843d0a39 0x2e9647283ad1749)) (q (w 0x255e4ab888d11a1 0x144a360c6c10a25 0x2e8a45ac471116a 0x5e40c74ba38bf2) (w 0x70c1be8864831f 0x327e08f872086fb 0x1822650c6a3045d 0xf544c24ca39146)))) (q (q (q (w 0xf4c648498587b2 0x1d3400e84729923 0x329648988b30626 0xea2383cb850e0d) (w 0x1c1a653c1df0592 0x1a743564707824a 0xd5410a84c502de 0xc09080b306ba)) (q (w 0x3294188831308e2 0x1d2c17789131166 0xf0c647421588a6 0xb5c166827a8787) (w 0x1c3e38788528d5b 0x323e0ef88bd194d 0x1b04296823b0c2d 0x217c39983270422))) (q (q (w 0x1c5c45986e10cea 0x323a11dc2ef0e3e 0x153c14e4327887a 0x217c44587190c86) (w 0x1b8432f89c10d66 0x246438f87170426 0x49c1bf845308e6 0x11c214ecc730242)) (q (w 0xe6c607423b8476 0x114c1ae83a10d92 0x8f41ec8960887b 0x158e1f08562847b) (w 0x2e4a30bc3751869 0xb241d146c183d6 0x24cc62e83168747 0x1bb448cc9131166)))))) (q (q (q (q (q (w 0x19d442e49618756 0x214c38783a10e52 0x47c17780db0cf6 0x279e0ef89e68cf7) (w 0x1b1c2ce82bb09f9 0x48c1ae83550cce 0x1dac23341238076 0x119e3cf8ca51582)) (q (w 0x1c04494823b07d1 0x197c33589f10782 0xdfc22983c3053a 0x8ee6398121024e) (w 0x1dc44e18c411289 0x122c39189af1166 0x200436087c5024a 0x1a2232fc61f08a6))) (q (q (w 0xeda360c12512f6 0x1e340f28945872a 0x293c3d185990d82 0x25ee63283b68d83) (w 0xef2043c08715bd 0x1f144bdc1f312f6 0x21c610588709727 0x180c2ef8c470d81)) (q (w 0x49c11e46c18f3e 0xa9e1538908847b 0x11c2484c9c7106d 0x10cc0d848c39186) (w 0x241a0d8c5a90862 0xabc15882b312da 0x17e43f94c358b56 0x238c3014c418c06)))) (q (q (q (w 0x6c461a47918f22 0x2e865d083f2986b 0x162446e8aaf0a79 0x10c4475861302ea) (w 0x4cc29785a90866 0xf84157890682eb 0x27320bac1750b56 0x93c57683330732)) (q (w 0x27f20bac13302ea 0x76c5c7461383b6 0x1a6c12d815691d7 0x32544ee872911da) (w 0x114c08f82ef10a6 0x2d54429425b81b6 0x1a0e325868293fb 0x5ba387c38b0e1d))) (q (q (w 0x10e4308416f8d3a 0x146c54c8a9100b2 0x36422981591586 0x217c39887290d36) (w 0x5bc37c469d90a6 0x1be6438831282df 0x22cc476853708e5 0x214c39487230cea)) (q (w 0x2d5606d8453023e 0x2062623c5670fa9 0x197c2584c5d8bea 0x1fcc288848708d6) (w 0x31742b386090faa 0x31961e685f90c96 0x1042647cc8d0f45 0x319464787e5177a))))) (q (q (q (q (w 0x31742b385650faa 0xf34243846b0a22 0x192c65185310c96 0x206c5dd8816977b) (w 0x1dd25ddc5e10ad2 0x6ec0ea83bb05c2 0x270c061879083ab 0x145c39988b30b8e)) (q (w 0x2c243c6839503aa 0x31c4360878b09a2 0x178422987930f3e 0x1f920eac64b0bf2) (w 0x205c64587f30cbe 0x31745dd87d503aa 0x192c1e685f908d6 0x7563258ca3177a))) (q (q (w 0xf3232fcc8d0821 0x192c32f46c198ba 0x2c1420888e90a42 0x1fcc5aa87e50823) (w 0x14c43608609188e 0xf342fc848708d6 0x14860ea814b0c96 0x96c3fc8a4f0ff9)) (q (w 0x293c40d465f8c96 0x192c2ef87e50d06 0x177c2b4865f04ae 0x196a32fcc5d0bf2) (w 0xdcc2a583b70376 0xbbc5c289b90656 0x17e43f980db023e 0xf340ea864b18ba)))) (q (q (q (w 0x182420887ec8cb7 0x1a9c3f244118c96 0x121c23587d50822 0x197c32d814b0bca) (w 0x20041e681d50a42 0xf36092870e83ab 0x14fc018840b079d 0x8d44ee440b8a7a)) (q (w 0xbbc1e64411824e 0x14f461785408a43 0x197e027855e8cb7 0x9aa353c30116cd) (w 0x30c48746c191ca 0x1e46637855e8e1f 0x2aca3f6c5910c71 0x31ac42e49c38bd6))) (q (q (w 0x287c18b4ab391da 0x6b60d6809a9613 0x12222c1c5830ba9 0x161413d44218842) (w 0x66e2fe819a8b0b 0x1b3c42f888b0841 0x114c1e183130cd6 0xdfc3a1812105de)) (q (w 0x108632389c68787 0x171a5aacbaf04f5 0x1e7a5d7c0db03ba 0x20da5ddc7a10ace) (w 0x205a5dec8350ace 0x30be21087518ea2 0x293a62ec8d3125d 0x1ed2632c6470bbe))))))) (q (q (q (q (q (q (w 0x319435d4c6b839e 0xa2c29f4c2f985e 0x8c46484c6596da 0x30be61787d4991b) (w 0x190431e837913a9 0x293c2f3840a93ab 0x1c0a205c57d0c8e 0x308c2e34c8f984e)) (q (w 0x114c23887171116 0x1c7c33a83171186 0x285a461c45308e2 0xdc43a64c23985e) (w 0x1dcc3b5869b1166 0x179c30580869923 0x10433a8702810f 0x25cc390871f0412))) (q (q (w 0x1c0e22984711186 0x1ba2611cc230fa9 0x2b6c3754c9598aa 0xec4c0838506ba) (w 0x328e09981689303 0xf0a64ec59d1939 0x25821e1c3e50a6e 0x114c2ca811d0226)) (q (w 0x162462a8b5487cb 0xdec21e45378c72 0xd5437687330752 0x2cc0b783c48b2b) (w 0x329423980030242 0x1d2c1aa85951166 0x13341cd82ef0e0e 0xbbc4aa84530b8e)))) (q (q (q (w 0x21c4ea88428167 0x5be1ae86370c16 0x1ccc5548c290911 0x246415b82bd0e46) (w 0xe6c648816f07ca 0x114c5d784cd0986 0x77443c8113023a 0x1b14609416f83aa)) (q (w 0x21c31e864117a6 0x18dc30581dd1922 0x44c16283e506ba 0xe6c26184cd023a) (w 0x7745d7887902de 0x18520b7c1d508a6 0x1040e586e110e2 0x171c390871f0416))) (q (q (w 0x130c23888c312e6 0x75422983550c6e 0x5be298816e8b2b 0xe94467860b0b29) (w 0x48465286ed0ed6 0xbbc1bf8c73024e 0x5bc62081d508a6 0x7543ea881b058a)) (q (w 0xdc460e416f8a62 0x1a6c37a82c50752 0x47402c89fc8b2b 0xbcc0898c9a8c83) (w 0x43458889fc8e43 0x24c29381b70882 0xfc413d8c550a12 0x186430d85870b12))))) (q (q (q (q (w 0x30ac0f389370c76 0x52c0ea835f0f5e 0x14bc40c474b902a 0xfe400784dd0cb6) (w 0x11c4239874d077e 0xe0c64786d5124a 0x1c8c3b583a50912 0x187c22989190dda)) (q (w 0x1c840ea82c50a62 0x19043a583e5039e 0x1fcc162868b0f8a 0x206c0ea853104b6) (w 0x24dc3d743f982de 0xe94467835f0c16 0x48465286ed0ed6 0xbbc22987430822))) (q (q (w 0x2a543f981d506fe 0x206c40a8797058a 0x5bc29881d507f2 0x5be3ea8c2f1846) (w 0x199c2458c1315c1 0x33c071845318ae 0x1fc13143f981b6 0x10401f80350912)) (q (w 0x1fe27e83f8807f 0x1224321859b07b5 0x218442f888b161e 0xe945bc86eb0e0a) (w 0xfe6177837f0822 0x8cc32186dd1381 0x10443338c430b3a 0xc2c53d87f306fe)))) (q (q (q (w 0xc2e06780e308a6 0xc2c53d83f90fe5 0x754229881b058a 0x1b74485430b8faa) (w 0x15a440c43f9961e 0x1f54345c81b09bb 0x30bc185816e8dbb 0x10e42b486cc82df)) (q (w 0x1ca439e84890a36 0x1334089835d0b2a 0x19041cd887907ca 0xb1422981dd175e) (w 0x1cdc1ff8b428617 0xe6c2e3873f1402 0xe8433286c9087a 0xd7430f84530706))) (q (q (w 0x2b021f2c1d506aa 0x24a42e343ff986a 0xf941d086c90b36 0xf963648c0e8743) (w 0x165c0ba84fd0f89 0x1dfc40c81f51582 0xb1424383270ad2 0xe8221ec1d51036)) (q (w 0xe0c1bc845306ba 0x5d456043a183aa 0x1040948b651032 0x1b3c42f848910a6) (w 0xe8459e83110e06 0x1f140f0874105da 0x10f41b983850706 0x1ebc22984870646)))))) (q (q (q (q (q (w 0xc2c3cb82c51932 0x4a60ea85311036 0x4340dd83ff1031 0x104405987c507f2) (w 0xbbc383837f18e6 0x206c16281290fe6 0xe7c22984870faa 0x2054324853103aa)) (q (w 0x167403f40b38c92 0x33c07186671886 0x165c558407f86ba 0x20642458ac1135e) (w 0xc3403f8569007e 0x2ba01fc2c508a6 0x217c24488530082 0xfc01d83a50dd6))) (q (q (w 0xb1407180db08a6 0x940118540807f 0x17bc1818047001a 0x7843a081650666) (w 0xdcc1c287c50266 0xc8c3d78797007e 0x38406d80c303aa 0x20640f083fe807f)) (q (w 0x31cc1fc87c5021a 0x1fcc177870706fe 0x121c01f87af0f2e 0x36c32481d5073e) (w 0x2cc40d87d501c2 0x308c0b78649102a 0x1640ac403f985e 0x98c2b4824080ff)))) (q (q (q (w 0xe0c35a8c13050a 0x53c1d483ab0cce 0x1a7437986bd023a 0x318420f80c901b2) (w 0x754162861f03ba 0xfe01f87e4815f 0x196a059c0071741 0xaec6214129879e)) (q (w 0x72c0918408829f 0x5be62e89ce8247 0x2fe05f84bd08d1 0x222c489892f0621) (w 0x5d61d286eb0dda 0xbbc1bf88bf0621 0xc2e030800c8483 0x24c04882b30ac5))) (q (q (w 0x24e17d8b888123 0xb72186c5fd157d 0x17fc49642dd8bf6 0xdf608b837c8743) (w 0xe6a048c2ad0121 0x79461d42ad88b2 0xfe63af8bc28737 0x14ec57e800712b1)) (q (w 0x17ac31c85f10906 0x41419084f50636 0x104637285e88813 0x240a21ec1f314e5) (w 0x464642448383ca 0x14ee1b98bec897b 0x146a2b1c0f711c5 0x22e41b8871917d6))))) (q (q (q (q (w 0x1db43b8869b12f2 0x1cd416f45958ee6 0x165c2e38ac10986 0x28142ca86431386) (w 0x4340898a6306e6 0x114c0ee864110f2 0x23e22cac1d50a8a 0x93c53a83390282)) (q (w 0x168c48782df18b6 0xb7e17d85f9073e 0x30942d1c5a30f5d 0x3216fc2df0bd3) (w 0x69430d89310172 0x2bb448389e304f6 0x2b045c88a5f139a 0x7542ca82df0a5e))) (q (q (w 0x69621082fb0bf2 0x29ec16fc6491029 0x1a2a0d2c03f034a 0x29ea2cac5f90d76) (w 0x228c47946418c92 0x6960d285948d3b 0x7522cac2a904f5 0x1af63f986b598ea)) (q (w 0x11ac210840b0ea1 0x594033830a8d9b 0x3dc47f81e10efe 0x31cc2d18327021a) (w 0xdfc2fa8c7d102a 0x13740ea817b0f8a 0x1b3440d86bd0f2e 0x1f5401f81a50fe6)))) (q (q (q (w 0x18ec30d8584834b 0x2ea43f9430b8c6e 0x52c2c2c48708d6 0x186c638827a8d7b) (w 0x3102372c5370bce 0x1af635e87038c92 0x162427b83cf0a85 0x159440b86e50436)) (q (w 0xb64395881904ea 0x37440d8133122e 0x21402a800c8a87 0x59407a82a301d2) (w 0xf4c1ed810d0a96 0x25e4244848b030e 0x7d4380876d0ede 0x1afc47b864300da))) (q (q (w 0x10e42db85bf0efe 0x2b6c3988ae313ce 0xd5415685c7099a 0xec0e5838506ba) (w 0x1ebc40d85430f8a 0x121c23580dd0f2e 0x75464c86bd08a6 0x1a743fb40558fe6)) (q (w 0x21402a87e4810b 0x1560d287030d7a 0x61e0ea867b0fc9 0x49c11d83c30539) (w 0x152c3d0423b98e6 0x1c8c23389a30912 0x114c11d82150db6 0xbbc1e6837f04ae)))))))))) (q (w 0xa766398121024e 0x1dac40d890b1031 0x205c10a840b07fe 0x1ebc3e281e10476) (w 0x32640868127053a 0x121c235851118e6 0xc8c1bf8257073e 0x8560ea82ef079a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(12,4612194981814492127285),(19,127006949040225),(29,436884902009806879),(30,8412530502476195242009),(31,1139509673046237269),(33,125730867955240634914242567),(36,117661570228361),(42,9334863197064420311060),(56,140753998880921),(59,1585335794821406752),(62,864776896871931929),(63,10330361346455935041543),(64,68009789024702986265403524),(66,123151745204248),(67,210023567122529),(72,74357461319992923332534415),(73,1031424932129742981),(75,226505905635360),(76,227053513662502),(77,132504104681649),(78,1531277205727518788),(87,626431815611866742572372402197),(88,12544200348019135275027),(89,609138741169542762573115752581),(94,79172421296209),(95,117661972979867),(96,7932915190649372852356),(101,2271852729299684337512623165022254),(104,1823973793681547270),(110,16980517047),(114,26296165952668867930267652),(115,25389360799403214108672004),(122,6235720159176139391109),(133,7822243731756700311687),(135,119996218156261733401092121),(138,563003285909766176),(145,2292152471877348470112462821277700),(148,626466879220458553219195666564),(164,7896021713497137275014),(167,14905478154053432549425),(183,97018695380059739314716692),(184,1085451081401942040),(186,2398355985748044677140),(189,47834460512287),(190,549492487027671072),(191,9224227823600260079763),(192,549711271242537766876087525511),(195,9334863197064420319257),(199,66499000473372251483439244),(204,1711436585126035516),(205,1071983717189468310),(206,210469454010749894714980565017),(207,9076820523440733208726),(210,1139503070540636180),(211,8412688192243149996164),(214,9445872508951535820977),(216,591805161882311353947127013526),(230,10330307299411780313096),(234,139094060081216),(264,11363649248705133297709),(266,5131868082776812317751361881178132),(273,19647332212727234408218646),(278,37887561966790434609303714521077227668),(286,3800421137435417001991),(288,2398346975800010866708),(297,131404995559591),(300,1072075721353374567144484126761),(301,3210116305033915342873),(302,16510755009),(303,120960709206164),(304,419242000169142919526458906160229339176966),(313,140750440611856),(320,114859759342597481028755488),(321,1391629878721429524),(323,32945590042491546430193692),(338,1035927981732978822),(339,1153060607593275569),(351,8855477612800871088297),(353,11806353092076256960529),(355,8855121781692070961176),(359,106115355779217),(360,2398346975800010866710),(364,1040449173949063318),(365,1787959290313760772),(366,8523395679381877997718),(367,17249050720),(373,8855301951524280041616),(378,9297978721614351212598),(379,1396163717401862163),(380,19042574141505591390339090),(386,4612194975767178092576),(389,1153060609002799278),(390,1085494518957400239),(403,508960088569397265),(409,104465886920854),(413,1715907196182986784),(417,1711436584052072507),(419,1270082716897075218),(420,563003285909782560),(423,1108009767241474203),(424,14020088513050473570349),(425,124807321968794),(428,1441220604597854240),(440,10330559509787811454981),(443,20871757886),(446,3136239256746529644569),(448,227053513662486),(456,106115691372716),(458,106115691282591),(461,7121298989300491460763),(464,8191322751510859006111),(465,34155954726160523019419665),(486,391859900516810783),(497,609136020532996765652402487430),(498,871543943390385532958209835040),(500,224306412503116),(505,74357461319984127709347974),(506,193520556679200),(508,6896328780477671077391603794493444),(511,326709458347705675429117816860507527888993),(516,139102516584605),(517,139104396026068),(520,1153060607123431581),(523,1035927976631779369),(526,1724914395572043808),(527,3579060199205053530137),(528,16980517095),(542,1085491218207809695),(546,123709689569425),(550,131956429430928),(551,130857387475110),(560,959367336615452819),(561,9076798003793396162710),(576,972894631594926228),(577,7121258456903845126292),(582,1012738319093439253095324467204),(587,1035953271506206761),(590,1040432130579267720),(591,9076770979996407218326),(602,25636610158),(604,562996686222671901),(605,1008928926440472731),(606,3579082729299630088217),(607,869295345208918175),(608,1031448573240713380),(622,15435964457),(624,123709890928846),(628,140754468692125),(638,495449289687171103),(639,16510525593),(654,12987016787981905371153),(656,391859900516835359),(660,77379554490087314904318097),(665,940937193163791765516623454290),(667,626473226191728011716364329117),(668,114852565098902885035974693),(669,11806776448033617215513),(673,626462345231995540663866466457),(682,19647332235247982129479712),(686,1139536611954204825),(688,16980386005),(689,135801834021017),(699,14020088513049668362285),(700,33853944789819433645621292),(701,1783494178157273166),(704,1085493419445690537),(705,9445872508950126633136),(706,1008889885253869622),(714,131404123218092),(721,5755821047995695636500),(729,4612194978517433884692),(732,12987016795678822506528),(739,3579082728200118468628),(741,14020088513050473963612),(744,63475173286816934754680979),(750,1927607717301207090),(756,453140763916927326136673247252),(768,16175079639),(770,139104395919575),(776,2515249074903823188992562502352900),(777,10330613552982870114321),(778,16321605477540953080250372),(779,1819489987813892140),(787,15503892633),(789,14020088505352482988085),(791,33854018585804027250196524),(793,9445872513900143747292),(800,16980385975),(813,76473007717332334281031812),(814,23019339886),(815,9076838540037124710535),(816,56494056015493838975226503056536420356),(817,66496749943567612698148892),(818,213858904293420),(819,222652312633348),(820,3318039),(821,224851335888900),(822,1139536611954204808),(823,15385147558008749203476),(824,11363577184513824161817),(825,1860016886029533206),(826,3547445),(827,11806479192864883712025),(828,216057927548972),(830,3318025),(833,9335165015762272690344),(834,11363649242107862130708),(835,477898054357341451901316776068),(836,210014103330847),(837,16108011561),(838,34155733477832074415423532),(839,3514653),(840,68916889154720540321357977),(843,3449113),(844,3514649),(845,3547417),(846,12281708568),(849,96768366002309),(850,9224480046622218576019),(851,1040435980078080166),(852,7822122094977765023765),(853,4611933734001159913494),(854,102266461036689),(855,3252517),(856,1040455773166313607),(858,1139458540185247769),(859,11806208974137992675345),(861,16980558065),(862,1139458540185239577),(864,869296994006646920),(865,108311694352518),(866,222657145061452),(867,222105241501740),(868,224854020571180),(869,1878068121400131634),(870,139104394846249),(872,1400667318371532822),(873,210015110045727),(875,125906363785389),(876,16510541977),(878,16108011688),(880,3547447),(881,4612077876679308206105),(884,1040435979809554582),(890,3547457),(891,138548934615101),(892,51513831962441084032216986714621755398),(893,3219781),(894,3689754181594427990020),(897,16980385846),(900,1040455772025577638),(901,15503909017),(902,1040455772025577641),(903,12282404885),(904,14131746239366994255894),(906,14610325754071686414352),(908,188022327517254),(909,4612100396326377136148),(910,4612100396326712680473),(914,945892588104166460805685567520),(915,1040454673587929240),(918,1720442135247331383),(919,824258248953725061),(924,9076653868811292082326),(925,549499634189041696),(929,391859900986613782),(930,170982447177759),(931,68725181423645),(932,3481969),(935,1153060608667197597),(936,15436906537),(937,4612194981816639914016),(938,4612068869480053448724),(939,125356876406952),(940,9076838540037124972679),(942,62870046267194771252543621),(943,3136320334185749331972),(947,69823731201487537983512728),(948,72845455265533977341075596),(968,9076879075184429351078),(980,810733700538114069),(990,6715317487940734992405),(1014,76473782543651419736080556),(1015,12544348967910376710169),(1044,1157541660789178452),(1053,141295566454848),(1060,1540287703248683087),(1061,104465887043734),(1062,99517144998021),(1063,25636610110),(1064,210015109963807),(1065,188022327517206),(1066,25636266046),(1067,17181712599),(1068,108313439240333),(1069,11363577188362718978073),(1070,11363577188362450542617),(1071,3383639),(1072,3383607),(1073,2547993),(1074,25691961310803128658108438),(1075,3416445),(1076,1589839396126556220),(1077,4612235516962065317920),(1078,4612235513113774497824),(1079,4612068869479717904404),(1081,130857387319462),(1082,10330568524683647590420),(1083,37783101291024319976538160),(1085,154487222845462),(1086,194067963502614),(1087,188570405363734),(1088,188022327238678),(1089,959353042293014660),(1090,210014909112423),(1091,12544348973408069525524),(1092,99516071190662),(1093,3383679),(1094,3137917),(1095,562996687027822621),(1096,87421443301508),(1097,12544348966810663952413),(1098,11363464594523139842073),(1099,140753998979285),(1100,27716862014),(1101,8302007703608214364295),(1102,14563876948),(1103,14563311640),(1104,14563876960),(1105,14563409944),(1106,79167588868105),(1107,3121473),(1108,3579060207452397240342),(1109,3137889),(1110,4501514517374382506016),(1111,549474892828344352),(1112,3121461),(1113,3416405),(1114,3579082728200118861844),(1115,3579082729299630407712),(1116,3514721),(1117,3579082717203660242976),(1118,176478126473248),(1120,3449173),(1122,1013428127752511638),(1123,1720563081526566934),(1124,1040449175895081057),(1125,117110136520861),(1126,1873533183140954144),(1128,210015110045751),(1129,3137857),(1130,562985690770702367),(1131,4501500985682430394400),(1132,16175128801),(1133,1445689568937787430),(1134,1139536614974136484),(1135,99517480640660),(1136,689132662241525788),(1137,16577372308),(1138,106115355779241),(1139,1441187618577842208),(1140,1153054008711389344),(1141,10330613552982870097937),(1142,11363577185613537116185),(1143,117108257234996),(1144,84122639433780),(1145,1769655),(1146,1153060609002873052),(1147,3320765255823988736044),(1148,105565935476894),(1149,17181638742),(1150,17181638839),(1151,12147990675),(1152,62870636653085369849487502),(1154,16980312257),(1155,127008962560166),(1156,140752521576544),(1158,9335025395928627650713),(1159,12282405012),(1160,105015844151461),(1161,3416373),(1162,1153060609002676381),(1165,14563876950),(1166,1071983718196240553),(1167,495431697299800096),(1168,1391648023012311072),(1169,869294245496037512),(1170,3514709),(1171,1085473624411111560),(1173,1040432131183288470),(1177,15384967400829514850324),(1178,1040428282288341127),(1179,139104999973021),(1180,1445689568803454996),(1181,1720563079982858262),(1182,869290946692694152),(1183,703187724824897537175839735820),(1184,968374537145335958),(1185,100615582834820),(1186,1153027619022962847),(1187,131957436063918),(1188,37783433305389451108917273),(1189,1585320400853147677),(1190,11806353092075787296797),(1191,19647258425753689154420768),(1192,2398346975800010735636),(1193,1711436584387518493),(1195,563000535318757431),(1197,11437445232199360462895),(1198,1585335794820947993),(1199,1396151622304153638),(1201,846825343151766333608108015703),(1202,106114617499808),(1203,963857191877664901),(1204,11437445226701466550279),(1205,15101255873),(1206,554661822473859659052858130574),(1207,2398324455052759318560),(1208,1400688211777126460),(1210,83023128215684),(1211,711652310518341665),(1212,3449175),(1213,1153045212618367135),(1214,210562315862086),(1215,1892568),(1216,18777313057048995150350802673958518815),(1217,549473243091058726),(1218,31133160660864922755940356),(1219,9298240002969432588484),(1220,9298240007366002417800),(1221,74357239914028594649227462),(1222,37783433354950489835978772),(1223,210564866080828),(1224,37783433305410893599178784),(1225,76171182104325592368906373),(1226,1387141674270367780),(1227,1153054008711422112),(1228,100617461989524),(1229,1139531116677685405),(1230,1139536614974398628),(1231,16980435056),(1232,118209782145156),(1233,1396149973036736550),(1234,67102393467518591308013710),(1235,127004800630824),(1236,210562987032656),(1237,4612100385331260874784),(1238,1080994217999302821),(1239,3514711),(1240,1107994922022486151),(1241,99516339503236),(1242,99517144998022),(1243,1026904285507821592),(1244,11437373172956055117849),(1245,100617461932165),(1246,4612122915425703477313),(1247,208915598770268),(1248,1396151622304178214),(1250,14020088513050138124341),(1251,2097383),(1252,1153054008711504032),(1253,8855464076159572877366),(1254,131957435981998),(1255,19647332235247982129446932),(1256,1031448573710205077),(1257,4612235510914415558688),(1259,17181630677),(1260,10330424401798990340103),(1261,37783433354935644885319712),(1262,3210102794234831880214),(1263,1711436584052031539),(1264,4501469472579868090393),(1266,1153027619291390109),(1267,1585329197751476241),(1268,3121493),(1269,567044848352607465658708041748),(1270,217707194990636),(1271,2140029502323630850052),(1272,218254266122244),(1273,9445872501804106162344),(1274,15200680126069894455316),(1275,15301746729),(1276,8412526042313049579686),(1277,131956697178221),(1279,14020606485282543321180),(1281,12282134580),(1282,12282405028),(1283,12148162581),(1284,3579082717203525926944),(1285,98961750958101),(1286,1071983720276615343),(1287,15385147558010427047996),(1288,1040433780048076967),(1289,217709342736460),(1290,17248952384),(1291,16107995177),(1292,16107995304),(1293,106114684551231),(1294,972869339471618183),(1295,2531609),(1296,85767611424789),(1297,2629913),(1298,1445673074249875476),(1299,1153054008711315615),(1300,115456917283210309908570156),(1301,77379554463065167451390111),(1302,972894631594008597),(1303,117112149426308),(1304,14564368470),(1305,17249050688),(1306,8117288055794293702803),(1307,1031448573777313925),(1308,563000534983172127),(1309,1761493),(1310,15503909077),(1311,7969952812676565639318),(1312,16175079640),(1313,99516809453721),(1314,140750441668753),(1315,1139534412930850964),(1316,9224227823600260079773),(1317,562997787881824287),(1318,12147826821),(1319,1153060609606951141),(1320,1108012517093875847),(1321,1153027619626942612),(1322,959382182505652377),(1323,37783433354950489835978820),(1324,15235195044),(1325,1040432131183132807),(1326,1031423832416747653),(1327,1108016912255041711),(1328,17181630617),(1329,1040435979809628310),(1330,1080943079768596521),(1331,4501397412237050896406),(1332,16175079607),(1333,8855301943827497287845),(1334,123709555220663),(1335,6494006103054195196039),(1336,4612077878328240087065),(1338,104465887043719),(1339,9113664467040757555333),(1340,125355601207437),(1341,2097335),(1342,609136322690511548085257347225),(1343,4612235516962064801817),(1344,10330320812410021150725),(1345,11806425149670160670752),(1346,140754468946013),(1347,16175005889),(1348,436899197338763296),(1349,1396149973036507155),(1350,9076766464300138512543),(1351,139104731537624),(1352,1585320401255964704),(1353,3579082728198776291348),(1355,53199119357155448965939336),(1356,12987016787981436035104),(1357,869283249304879120),(1358,11437260579116744433689),(1359,1711436585461653564),(1360,1711436585461653596),(1361,4132476041012858945552),(1362,9445872497403442266260),(1363,25636069431),(1364,115455736538452910642937900),(1365,14094897806459651350560),(1366,1819489987478298665),(1367,108312969494662),(1369,6247705145133938837241673724141572),(1370,210014103388219),(1371,188574432346174),(1372,8892371093253319286929),(1373,2535541386516152131006112922329113),(1374,237501021913120),(1376,130857387728993),(1377,3579082729299630096406),(1378,1071983720276615337),(1379,19647332235236435579551764),(1380,1139540462862188716),(1381,19647184611749197334495236),(1382,188024743452694),(1383,117110270763165),(1384,562980192541466649),(1385,972864940955279495),(1386,972865490711117959),(1387,4538335941879778246678),(1388,3689691126247949647876),(1390,1085493419445756077),(1391,130857387704417),(1394,129757876101284),(1395,129757876101316),(1396,127008961830981),(1397,100615985488004),(1398,1040457421293019271),(1399,3579082731498988896278),(1400,4612122917624860639254),(1401,12617964804669589348377),(1402,1126026915805282482),(1403,1387141674270367764),(1404,1396151622304178198),(1405,990910679573217413),(1407,10330415389651731947542),(1408,10330613566177009647636),(1409,188570606690326),(1410,16980345025),(1411,1535760461839351828),(1412,1265544484197007380),(1413,1711436584052072477),(1414,125906229469332),(1416,83572547723273),(1417,8449599694789078581381),(1418,37783101318059662709833774),(1419,17181614233),(1420,122060220833942),(1421,1396146124611641369),(1422,17181761752),(1423,14295916697),(1424,1769683),(1425,19647332235249081641074710),(1426,15101264065),(1427,15101075609),(1428,1950087779065298964),(1429,122060220833927),(1430,2097367),(1431,1139543212245663908),(1432,79169199546393),(1433,1585329197751148561),(1434,869291496649777305),(1435,1585320401322631193),(1436,1441187618913247257),(1437,127008962543780),(1439,8117490718327281238161),(1440,11437373174605322559513),(1441,15680241429891399680048),(1442,495449290693918752),(1443,72845344589573134576918664),(1444,129757741613093),(1445,11806353092076257116189),(1446,8117436686676624883865),(1447,1860055373164896318),(1448,117110136406169),(1449,14295687321),(1451,98967322140813),(1452,8449626718586067517589),(1453,96718677692073663508422681),(1454,1860034478551121942),(1455,14429905049),(1456,562985691240636454),(1457,131957436039345),(1459,1040435979809603750),(1460,3320765255824324354092),(1461,563009333559468064),(1462,8707894651362471149736),(1463,139104396026076),(1464,1040457421293019305),(1465,563010433071153184),(1466,563010433071095840),(1467,711647912471830561),(1468,1842018980395655174),(1469,15385147560759206117436),(1470,1860034479021023257),(1471,15827545123067422515222),(1472,57430876234641815261855886),(1473,14094852751219776479254),(1474,170979897286678),(1475,4612235510912603389981),(1477,4612077878328575647766),(1478,815244452427899013),(1479,10330361346455935025169),(1480,1139536614974202029),(1481,1153045212618367006),(1482,131957435777167),(1483,1400686561704026167),(1484,16510623959),(1485,567044848352715553701045698645),(1486,15101239489),(1487,210015110439015),(1488,609138741169542762573115752582),(1489,8523413693229625057414),(1490,77682560577619534850367654),(1491,17181712537),(1492,1008923978503741592),(1493,8707903660213745164501),(1494,76171182104325592301797508),(1496,4612122914324513988628),(1497,121510263562405),(1498,1535760461839237140),(1499,1540278906014588953),(1500,16980517079),(1501,1035953268821663768),(1502,1035953273653952553),(1503,1540278906819649555),(1504,824251651548455047),(1506,716156463525970052),(1507,711654512695975969),(1508,131947905556497),(1509,1396163716931960863),(1510,25636487259),(1511,3763487110841554223108),(1512,68915856128044663374594180),(1514,1080983215097413656),(1515,116561924366485),(1516,30829305680793252013326340),(1517,191870819483724),(1518,103374594950219900188172295),(1519,1540278906819895315),(1520,56494056017969720086927536568496480277),(1521,391851654850732054),(1522,1013429226996031622),(1523,1441187618107940889),(1524,4612122914324849532953),(1526,11806353092076257017881),(1527,1711436585126027349),(1528,16577372324),(1529,495443792129089561),(1530,4612149924926826389545),(1531,1724926490199908374),(1532,562997786539647001),(1533,4501514517373711433798),(1534,11363649245956354228265),(1535,1400688211173105726),(1536,1387177408666705956),(1537,210014909030479),(1538,6235720156976914792464),(1539,143617668984422448746939432964),(1540,15054128499942889365536),(1541,1842020078028251140),(1542,279803768650400363507559546924),(1544,30829748429675369062522886),(1545,222105711403052),(1546,14647106637931078631428),(1547,116561924366473),(1548,14647097629632178044934),(1549,10330568516986596392967),(1551,14094852772111974023247),(1552,11363649248705133256724),(1554,100617461932185),(1555,11363487112520941248532),(1558,1711436585126035507),(1560,869283249036984348),(1561,855784545655709831),(1563,1085491218207809693),(1564,972865490711117847),(1566,29319845718422571964620831),(1567,114859316620739711664037924),(1568,2097206),(1569,1819489987679658030),(1570,5756032705080064180249),(1571,11275133029),(1572,810733705034899477),(1573,725163654659670032),(1574,1040457421158785193),(1575,783720903834050715),(1576,66497340266405617623793809),(1577,125906363785385),(1578,105015642783903),(1580,99516339626118),(1581,6678405983748827086872),(1583,1040432130579153043),(1584,15827743312241110491157),(1585,6235720160275651002503),(1586,8707894651362471190696),(1587,761192459464155270),(1588,51083019552978133012594820),(1589,8264843959344669401113),(1590,8302007711304795758740),(1591,74357793383910846921818278),(1593,391859901187940374),(1594,391859901187940377),(1595,869299193499590801),(1596,16980517080),(1597,8449626715836214706308),(1599,9335065910724698251285),(1600,1112515016270454948),(1601,34155954870289456265691158),(1603,16175079577),(1604,3394592769461463490580),(1605,1153047412916789417),(1606,127001042673703),(1609,3210116308882340356121),(1610,1040432130780553366),(1611,9076694401208206639236),(1614,4169464109700120789036),(1615,3394592769463074103316),(1616,68915413338628502156787877),(1617,7969817686545936883848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693003,get4 s2693003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ee45182df0c11 0x69402a8187042a 0x17a43cb40558fca 0x1c0c35e80850fe6) (w 0x206a042c05503aa 0x61e35d88190aca 0x205c521856314fa 0x1e5c2ae84870b46)) (q (w 0x21435a823b03aa 0x12c202ac1a500aa 0xc8430381630c92 0x19b410f8c8b1902) (w 0x166c2cc8bce810b 0x19b44ce8c1682c7 0x696297821f189a 0x1a4a10ac1cf02a9))) (q (q (w 0x5bc1d3423b8ce6 0x75c0ee878a82df 0x1f4c20b87f8853b 0x35406c80e50547) (w 0x39463982a281cb 0x1f4c05787fc81cb 0x26dc3c740af98ea 0x2c7407242a38f46)) (q (w 0xc2423586470816 0x1e5c0ea80af03aa 0x121c23584b10e1e 0x2be02a803f102a) (w 0x39602a870f007d 0x285c156c6cd0fa9 0xffc26e42df8faa 0x206c193877f03d2)))) (q (q (q (w 0x4341bf839f0f8a 0x1fcc1bf874302f6 0xb7c3ea81d5090e 0x2bc0728815055a) (w 0x186c149822c815f 0x24dc274863b154a 0x2a3a072c64909de 0x1e5a116c4af11c6)) (q (w 0x39411682ad9442 0xfc05780550186 0x291c53d87bc81cb 0x149a116c6490186) (w 0x110429342df83ce 0x65c04085268787 0x5ec3c681e70a12 0x8a42c386b507e2))) (q (q (w 0x13a4552863b044a 0x8b4156864909de 0xfc05780550186 0x2bc3248ba701ca) (w 0x1ebc07087e4807f 0x2be2ce891e8103 0x562072c11914cd 0x218442f869717ba)) (q (w 0x256a0bdc6eb0dde 0x8b61bf85a106ee 0xdde02a8a0b0f2d 0x18521edc6471639) (w 0xc0435643ff87b2 0x3220bc33504d6 0x179407a8c630ba2 0x180c0f0810d0bc6))))) (q (q (q (q (w 0x30c04087c518e6 0xddc02a8c410a42 0x260207ac1d5007e 0x48c54485bf0876) (w 0x150c3e281cb070a 0x205404087f31036 0xfc229846b090e 0x38c06781d506ee)) (q (w 0x48e07a864700aa 0xc9c0f0810d1809 0x20440d87c518e6 0x14841bf80c3102a) (w 0x15407a86470246 0x1f940ea8377007e 0x3d43248ba681eb 0x58c32140f586ee))) (q (q (w 0x2b0c45b888b024e 0x252c0eb84d10e62 0x161463a87968247 0x151c321432783aa) (w 0x75c39888b71116 0x158c54287af1296 0x108435d88190bbe 0xdde0ea84530c8e)) (q (w 0x1ebc06f80cd0245 0x20642fa832114fa 0xdfc1bb881b0aca 0x21438788170fe6) (w 0x114c2358487102a 0x3d402a80c3007e 0x1e5a01fc32703aa 0x3d402a8c7f174e)))) (q (q (q (w 0x1b2201fc03f0c92 0xcda02ac2c10576 0x190a042c5e10bde 0x17bc2cb833d06e6) (w 0xf4c086855f089e 0x217c44584890916 0xac415f40cd8bfa 0x204444b881481bf)) (q (w 0x552091c03f01eb 0x24e45f641d590f6 0x44c1418312857f 0x2aac514428385e6) (w 0x309c18985d9064f 0x1a6c489888b0e7a 0xdde10686950d26 0xd745568c13057d))) (q (q (w 0x2332220c20d06aa 0xc5c1bc8913155a 0x16c333844102de 0xa0c1bb815b1836) (w 0xdde2b581dd041a 0x304c6218921184d 0xa0c15f86670706 0xafe02d805903ba)) (q (w 0x2be60980af0d8d 0x110622d811303a9 0x304c057835502e9 0x16c15f82090cce) (w 0x77422082c500b2 0xd541ae80ae82eb 0xddc40b40af829e 0xafe3f285450faa)))))) (q (q (q (q (q (w 0x20e4233c649112d 0x192407a44e9904e 0x119c41a40f5902a 0x15ac27444ef9046) (w 0x13a601f85fd09de 0x13a43eb84670fb5 0x17f4210803f057e 0x1fda151c4210546)) (q (w 0x1e4c3fa856106ee 0xa8c3e987f90fc2 0xf92151c545007e 0x222c39e8c27179a) (w 0x1a54349869b1226 0x247c0ad83790706 0x2eac258417582ea 0xafe1ed857d16de))) (q (q (w 0x206c16281dd02e9 0x14445608597057e 0x17d401f80f5090e 0x1e5c3f287d50546) (w 0xa8e32589c682eb 0x5d60ba82bf9002 0x12121bbc561104d 0xf2e1e58a37005a)) (q (w 0xea21f2c7250a35 0x53e60983a7029e 0x65a274c03f1021 0x292277c0750206) (w 0x5e60bc81a9088a 0x23c0db84250155 0xedc15383bc884b 0x11162438ba8854f)))) (q (q (q (w 0x149e243810d05b1 0x5542a1c69b1579 0x130c27a807d0a4e 0x2e8c028870c8a4f) (w 0x1a8c149822e8abb 0x2fb4400456384ca 0x16160aa86990de6 0x16144bb81c50f85)) (q (w 0x158c15a828f18aa 0x14bc31c833506e6 0x4342ae85e70bde 0x9242fe848705b2) (w 0x5d60ba84450a4e 0x332222c65d0911 0x17bc19a837310aa 0x17f424382d90aba))) (q (q (w 0x3d2293c88b0492 0x1fcc2fe803f02ea 0x16162fa846682eb 0xfc0ba86410fea) (w 0x168e3258a7a82eb 0x304a0bac2a302e9 0x21cc4b145b78582 0x18f41b98597089e)) (q (w 0x17f406685d710aa 0x1272066c88b10be 0x4ec0068c550432 0x37c56245d18282) (w 0x1d40f3817881bf 0xd5c1b186c682f3 0xe9c2db83aa83cf 0x17a620183d08b6f))))) (q (q (q (q (w 0x53c2db826f1885 0x1e5a137c667029f 0x3234463417582ea 0x16422dbcbb716ba) (w 0x9ec5648177167e 0x28d20bbc2d7059a 0x161440140f181e2 0x14bc637890685af)) (q (w 0x17d413382cd02ee 0x34125826705ca 0xc4c10384ef01e2 0x9fc1d5417789ea) (w 0x3d2133c35d062e 0x2c0407ac03f0bea 0x2be213fc175023e 0x47c13f869310c2))) (q (q (w 0x222c2db427f82ea 0x1f0a166c11f10be 0x76c0e2877d02ee 0x55402b81bb00fa) (w 0xb3434986cf02ae 0x9fc40182d7100e 0x5d4177803f023e 0xb5e62781b482ef)) (q (w 0x5da2dbc2cd0d25 0x16dc58041778546 0xa8c23387e30fd6 0x47c0bb87e70bea) (w 0x20020bbc03f02ea 0x116c37c427f84fe 0xcac11a83870916 0x17d4091446785de)))) (q (q (q (w 0x48e288827f0c96 0x192c4528a450f89 0x47c0ab8155038a 0x217c2338b7c8b6f) (w 0x1a54349891310c2 0x1f5440a811f0b6e 0x48c13f817502ee 0xb0412041238fca)) (q (w 0x48c3cb417586ba 0x5de27a86368247 0x9ba120c3c707e1 0x31c06b815300b2) (w 0x4740a6826e82a7 0xcca137c0c701ae 0x47403f427f80a2 0x119e08f8b8280ff))) (q (q (w 0x16de37087731275 0xf4c2cb89a7089d 0x217c12b848f118e 0xb643f946159116) (w 0x18562438615021a 0x2f4230dc5851029 0x2d9c2e8849d12ce 0x5642f7852f00ae)) (q (w 0x92416c81dd0aba 0x43415184871002 0x1a4c30d87f305b2 0x14ea30ac4870c2a) (w 0x1e041358417056a 0x1cc40ac89e700ae 0x4340ee86eb0d26 0xb644148821019a))))))) (q (q (q (q (q (q (w 0x200c53d86410492 0x187c24386150fea 0x105e15185f5007e 0x286229dc4a91029) (w 0x217c46385971582 0x14dc50b46159116 0x9343d787c509ea 0x222c06980cd010e)) (q (w 0x21e30a87d50232 0x56440d81530fa9 0x200434986eb03ba 0x9d464a40cd810e) (w 0x1f443c481e318a2 0x9bc40041538f76 0x146c2618bc902a6 0x43408c814d0a2e))) (q (q (w 0x21c3758731019a 0x48c3f980d30186 0xa8c21080f5082e 0x2c0c2db408789d2) (w 0x47c15f837f15f2 0x122a043c7e5010e 0x21c3cb40cd88b2 0x48e22d8bde81eb)) (q (w 0x54e16282c90ef5 0xbaa137c12f18bd 0x22c05242eb91f2 0x10864898684882f) (w 0xed222cc0ed0019 0x2204188453785c6 0x1a54349891310be 0x1a6447545b782aa)))) (q (q (q (w 0x16de06985b68c2b 0x4944dc8b7f0dbd 0x6bc25d81b68c37 0x184a046c08d084a) (w 0x85c18c41af823e 0x12ee1c5861a884b 0x56a30dc5db0911 0x11dc29e463b9612)) (q (w 0x31e231ec57d16de 0x18643194641895a 0x2b9c2d284770482 0x18661ed857d1582) (w 0x180a31ac9ad0c69 0x178431e465d8d06 0x2004304865d0d76 0xc842f586348cbb))) (q (q (w 0x27cc27884790636 0x6f40ea46358c12 0x75605a8108837b 0xf3a336c4ad11f9) (w 0xea232dc65b07d6 0x1c4449d4673856e 0x4961c5812510fe 0x1fca339c3830ce5)) (q (w 0x2f243c4467b823e 0xe9c16086168d07 0x2f6c26f42c18756 0x1ab6030816489bf) (w 0xf9235ac05b1501 0x25f21f2c88b10be 0x1af628d8aab0836 0xd8e1b182bd0755))))) (q (q (q (q (w 0x2c4a046c2d30119 0x3f422c42d388a2 0x4860908c1481fb 0x184222cc11f15fd) (w 0xfd4247841b0992 0x1846009851b0a2e 0xe4308845b01cd 0x554245848f0026)) (q (w 0x4943e240e782b2 0x101c201853c8c23 0x1a4c07346bf8896 0xdfc166887d10fe) (w 0x109c1f840e7823e 0x1b041c686a68d9b 0x199c0908968871b 0x1a9e1ba861713da))) (q (q (w 0x205a22dc45b177d 0x1e3a372c819188e 0x47c5f146f9962e 0x27845818acc8e03) (w 0x1c163f98703823e 0x79e33981e7074d 0x27b409181211605 0x79c1d3866706ae)) (q (w 0x4860eb867306c6 0x1be43e981dd01cd 0x1ad409040e78612 0x1bac34981590072) (w 0xdfc166811f0e02 0x1ebc3cb87f303ae 0x104401f861f01ce 0x17d403880f514f6)))) (q (q (q (w 0xe640a86470dca 0x39e0eb81df0eed 0x2f12090c07101e9 0x5ac0b381e780ce) (w 0xd5e0f48ad301fa 0x10460b58ad50d85 0x28cc01cc0391431 0x1b0c31a80f48d87)) (q (w 0x17d436180710dca 0x197409040718dca 0xe403885f50c8e 0x161437240398dca) (w 0xd5418740398072 0x2f6435982130cf2 0xca40938211047e 0x1b8433a89a305ee))) (q (q (w 0x234c31f407185de 0x49e32386188243 0x274a108c0db02a9 0x26aa109c4d706d6) (w 0x8fe1b381d709ae 0x247a119c233180d 0x100403942f78b2e 0x12644d883e080e7)) (q (w 0x156c2af83390b4a 0x156402982508803 0x22c431440538ab6 0xdac07084db0622) (w 0x384583889284a3 0x161601f881281c3 0x204208cc1190379 0x193c42b41bd8ac2)))))) (q (q (q (q (q (w 0x1a8c037826a8c33 0x18d62c281bc8c53 0x193e29f829116d9 0x14a230cc6190c69) (w 0x4c0aa45058a0a 0x1a5c545866b02b2 0x4e37586ef10c2 0x2b543e281e70efd)) (q (w 0x2a8a0f3c16b02ce 0x272215cc2b90576 0xd7c01d45298ca6 0x1ba4158819a8c6b) (w 0xea32ec275049a 0x7dc294466b86c2 0x1ace1b083a48cf3 0x1ada361c1fd076d))) (q (q (w 0x944c446e583b2 0x9a45e08c668df3 0x2c72380c26f0492 0x15f457247078ca2) (w 0xf4624083d08e1f 0x2ad2240c0cf1831 0xdcc5ad4711870e 0x121627684848e43)) (q (w 0x2e3a202c4050a49 0x1b442c452583b2 0x17dc252849a8e4b 0x1cd626586248e57) (w 0x1cfe06480d90ccd 0x157c2ac82af0b55 0x121625584848e83 0x2ff23a1c1c711a9)))) (q (q (q (w 0x1d2e489886713be 0x30fa35bc1df0d6d 0x3823a6c91310ce 0x83414140e186d6) (w 0xf4452a4283818e 0x18c49a43d1895a 0x1dee2e18ae68edf 0x28e05684290145)) (q (w 0x17e412e442983f6 0x1ef62bf853c8efb 0x126a2aac3610aa9 0x126e2fd85590862) (w 0xfc232fc65f07e5 0x10a627984e70852 0x13ce2fd83dd1315 0x17ee05a80bb0319))) (q (q (w 0x118a25bc4b70305 0x3e424244638a02 0x1641fe8ad8890b 0x56c0c584750162) (w 0x1a3c49281550d6a 0x234206ac0d50d32 0xdfc1d386eb1116 0x9451743a786ce)) (q (w 0x121456a816b08fe 0x2fb21fec1f909da 0x2b5c39d42b7856e 0x2d142df891e890b) (w 0x9c024893c89db 0x17d43a086590b56 0x238423f45bf8862 0x1f0e23584c309ae))))) (q (q (q (q (w 0x172a3e9c37f10ed 0x1f6e3068851111a 0x66a2c1c4470b05 0x1f8624c865d139a) (w 0x8ba084c0070211 0x103437c47e385aa 0x886110853f0a82 0x1be626784530b8d)) (q (w 0x1f9e26788690a25 0x8ea05fc0bf069d 0x176c4ec811b046a 0xd3e2fc8a8c8477) (w 0x213a3f5c27513f1 0x20a608f87f997ee 0x6b2421c84911ed 0x6c37e41ad8c9a))) (q (q (w 0x17c419884a090a3 0x23e04783f08be3 0x9a2030c061082d 0xce220bc26b0fc6) (w 0x1f8e2ff8303027e 0x12f626784530979 0x215659589751631 0x63a084c00b0211)) (q (w 0x215412f418f89ce 0x139e22e84a315f6 0x84a161c37f0585 0x7d404142138c1a) (w 0x16aa041c0a70156 0x103c1e748558562 0x3dc3cb48578056 0x12d207bc7e50f5e)))) (q (q (q (w 0x21a636788599116 0x8741248b8d1331 0xb3c1c78b8090e3 0x34c3d942cf83c6) (w 0x2e1a1c7c7e90f36 0x133c29947b383ae 0x22cc306889f08a6 0x24aa299c76b10ce)) (q (w 0xac419e47e98286 0x21e62fe824d141a 0xf8205cc0b9121d 0x2d4531413f827e) (w 0x2e42f9834d121e 0x2e617d852f0bfa 0x89418f80f313a1 0xbec297824d04f6))) (q (q (w 0x2d419c487b8172 0x21f62fe887b05f6 0x21e243fc225063d 0x21f443f827b027e) (w 0x21ec384855b085a 0x14bc2fe800b0172 0x274452e40b985f6 0x223c3d7413f8452)) (q (w 0x1c2243dc8010f8a 0x14bc2fe824f1362 0x2e400682fb10fb 0x4fe17d852f027e) (w 0x117c12087bd07e1 0x14419e834d0be6 0x9ec17d855707c2 0x4fc297830d15ba)))))))) (q (q (q (q (q (q (q (w 0x3219ec5a50bfa 0x1ef6127845f8452 0x1ef443fca370019 0xcf42af87bd849e) (w 0x17f409f852f0172 0x34114887e867b 0x14bc3de855a90ff 0x1ef62fe813f0172)) (q (w 0x1c2402888791399 0xbec297887f049e 0xcf43de813f0172 0xf7c3ac413f8f7a) (w 0x2abc18f433d8bfa 0x150218fc00d005e 0x2e417d831f08be 0x2e6297813f067a))) (q (q (w 0x4fe30e83ef0b55 0x1e6a18fc14514b5 0x1f6222fc799007e 0x14f22a0c7d7007e) (w 0x12e43d747098482 0x38225cc811103a 0x211c3dd883108a6 0x103c5734759904e)) (q (w 0x9e430e440f882a 0xc044884415939a 0xa1e1a082868f7b 0x14123ebc1250f8d) (w 0x34c0e642018402 0xfac1f6850e839b 0x1ad403f89f08a0b 0x2b9c5d9870e8a1f)))) (q (q (q (w 0x227c0f3470f8afa 0x1ab609886ac83cf 0x21e642782a10969 0x7b60f684af1945) (w 0xcb243fcbb508e5 0x1b46229811f0da2 0x1ca440c64b14c1 0x17dc36c40738512)) (q (w 0x1b660f58c628513 0x126a446c64d0615 0x193447a43dd87ba 0x193632b8a268937) (w 0x79a1e8c0ff07a1 0x17f420041e78296 0x32e15c80ca8803 0x18ac3a6856d1691))) (q (q (w 0xd8443383bf08da 0x11b65ab81968573 0x17f6237885108e1 0xb7e271850305bd) (w 0x14bc626821f18f5 0x140e01f881c89c7 0x2ce2428c0b90fc9 0x122a447c6d311a6)) (q (w 0x1cec3b6814d12f2 0x23a20a6c599110a 0xdac44a46578cae 0x3ee07d83209127) (w 0x181c40b821f1901 0x2064328881b0aca 0x225625787e512fe 0x3fc5868565102d))))) (q (q (q (q (w 0x12bc4bf8819112a 0x3fe3f286511036 0x2b540b580230019 0x3dc0fc8321112b) (w 0x52c1b386f711fe 0x195440087e5095e 0x22420fcc649103a 0x205c42587c50126)) (q (w 0x15941b983850fe6 0x25fc40c88770fa6 0x3fc3ea82c503f2 0x1944400881d1036) (w 0x1f9425786550c92 0x271a049c4af0c12 0xca41bf88010caa 0x47c19582371032))) (q (q (w 0x52c243846b0e4e 0x47c19582371032 0x12c44bf881881ff 0x7e6235814b090e) (w 0x20040ee82810d4d 0x36c15687e50906 0x11c406180d90192 0x1c8c37a88b310ce)) (q (w 0xa6c0a584530e52 0x3fc0fc84cf0faa 0x1f1408f83290656 0x205401f881d097a) (w 0x7e608f84530916 0x200432a83cd1725 0x3fc3ea81f906fe 0x46207fc11f0652)))) (q (q (q (w 0x30dc3e287af055a 0x205c2b2881b087a 0x19544e38c8b1032 0x4660a5845308d6) (w 0x152c2a48ab715e5 0xa065fc880083f3 0x1f9401f881d0232 0x1b7207fc0ff05de)) (q (w 0x19540f9864d138e 0x28aa08cc6111002 0x9ea14dc507080a 0xf362f783010b02) (w 0x2bd2202c5f71731 0xf843a0443d8c3a 0x9ac4918a108907 0x152637a82c2897b))) (q (q (w 0x122200c2490801 0x1c34360842d0fc2 0x17bc180887311e6 0x1cf41f2454b8492) (w 0x25b22c0c6930d36 0x24415883e100a2 0x2eb2048c9cd085a 0x1d041f983eb000e)) (q (w 0xf841f9464d8a5e 0x1b060a584b08d4f 0x138e297822109c5 0x1ab2393c4310e81) (w 0xbec4a046ad83d2 0xe36124838c8fa7 0x224601e891b0f35 0x30222e5c5cb0789)))))) (q (q (q (q (q (w 0x8e4009c8b90026 0xaec5f682230de6 0x1bca111c1dd023e 0x5ea009c11f0026) (w 0x1dcc396417b823e 0xcb436886e10a8e 0xdfc08f845303f2 0x8e62fb860683f3)) (q (w 0xaee1c281cb02f9 0x1dca209c4130319 0x183415d45478a92 0x15dc60f8aa88577) (w 0x219c42f888b0ce6 0x1cf439987310dea 0xcec2bb45498c1a 0x21e219dc365057a))) (q (q (w 0xf922bbc67311a6 0xf9637586f31172 0x1b460248a5107e5 0x1cb6267845308dd) (w 0x18922a3c54711a1 0xfdc3104287850e 0xc6a43cc4d30a26 0xeda075c2ff01d6)) (q (w 0x1d5c04d43b78ca6 0x2b7204dc2e3035a 0x2d6419047578a5e 0x11e415348a594b2) (w 0x18340fc48b194a6 0x22fe19087e483f3 0x37e12480df16cd 0x2274061890f0101)))) (q (q (q (w 0x58448740818cf2 0x1f92461c6531392 0x24943b188c312a6 0x19e43d7808108e2) (w 0x2074267881b08a6 0x2274450891b007e 0x1f140f58a268103 0x207440d86531496)) (q (w 0x7ae44e891b007e 0x2a1c0f580810fe5 0x14a440d40819036 0x12c42fb825c83d7) (w 0x204c32b81188a53 0x4661cf852912d6 0x135c3d781050321 0x1aac0be816d0986))) (q (q (w 0x205440e81c50c1a 0xdcc08c84a91162 0xedc1ca87c5022e 0x18243cb8653132e) (w 0x2eda08cc6530fe6 0x46440d416d8a9e 0x46604087e503d6 0x220a0f5c4cf08e1)) (q (w 0x36c5d843b78206 0x36c2678c9e8a9f 0x19e651387c48caf 0x194c40c823715a2) (w 0x1f5440d877d0fe6 0x220e41488128d57 0x206c32989c70d55 0x224c50f81cc8d57))))) (q (q (q (q (w 0xdcc2fb8882839b 0x1aac17183bb0c06 0x206c3be87f30ca6 0x1aae32988e88777) (w 0x13c42e786cd0ba9 0x126c0d6857d09ca 0x194c12d88110072 0x275c20540398faa)) (q (w 0x6b601c88130ca6 0x11c41b985d70c89 0x169c44684c30772 0x134428a43b98b2e) (w 0x266c21b87af03a2 0xee455c83f10ba6 0x23ac3e2877f0b06 0x1a6449288b91636))) (q (q (w 0x1b3c36a88611116 0x205c2b386851032 0x275c40880db035a 0x204c3ea82ef0ca6) (w 0xeec40e86ab0072 0x46440d877d0fe6 0x1dfc30a86d48773 0x205c17380db0d0a)) (q (w 0x275c0d683b91022 0x1aac3ea80391026 0x1fcc17783bb103a 0x206c32981190efa) (w 0x19e2173c0810f2e 0x129440888130a42 0x205452086530952 0x46608c881b05ce)))) (q (q (q (w 0x206c08c877d0fe5 0xdac57b8c408233 0x952173c0d30ca6 0xed402382558556) (w 0xc4c103892704ca 0x37415187f305de 0xb8c32982e7103a 0x116440942ab81a6)) (q (w 0x37435d87f30bee 0x18044a9881485c7 0x19d43b284591026 0x1b5434c82e3103a) (w 0x194c0dd82ab1882 0x17dc0bb84b08557 0x194c30486bb0bbe 0xb8e59684b082ef))) (q (q (w 0x1fe2173c6530c12 0x204c3f9811f0716 0x207417389d714f6 0x7f40f287c502ee) (w 0x5de32982ab0f5e 0x5643d781fb1621 0x1b7c48986991126 0x47c11b832b0db6)) (q (w 0x206462081bb05de 0x194c4eb89c71026 0x20420acc1770faa 0xb8a155c1590e8e) (w 0x56415587af03fa 0x46432986090ca6 0x1d1458d41598102 0x1a4c4308b1a8557))))))) (q (q (q (q (q (q (w 0x1a54210881685c7 0x34c47581ad05cf 0x7bc3d788150efe 0xbbc3ea81e503e6) (w 0x4640bb8159103a 0xb9c10843b98102 0x275c40881ad01b6 0x204c17787d50ca6)) (q (w 0xee43e281170072 0x20408c81770376 0x1fca01cc159103a 0x207401c80dd81ba) (w 0x1044f7403982b2 0x5f41b4835b0542 0x2dd456180cf01c6 0x1be445b860d022a))) (q (q (w 0x1e5a0acc4cf08a6 0x5f201cc0810072 0x2c120bbcac30bae 0xdcc0bb81ad8986) (w 0x26e329809b076a 0x1f52150c1e50c21 0x1a6c13981af0a6e 0x5f439e83730716)) (q (w 0xa843d784d712ba 0x47c04d881d0c1a 0x12a440a86530376 0x322204dc6531882) (w 0x1ebc15687c509b6 0xfc40e81fd03e6 0x2a1c04d88110962 0xe43f284870f2e)))) (q (q (q (w 0x14a201cc0810232 0x204c47d896b13ae 0xe604080390ca6 0x1d1c413409b9036) (w 0x1f943d486a88233 0x11c0228332835f 0x9ce56787e483e7 0xa8626784d70f61)) (q (w 0x164a173c6530b55 0x14bc59d853f078e 0x10cc48043b58456 0xee613a89470b56) (w 0x271206ac0d50de5 0x2dba1ddc6b3114e 0x216438b44218e1e 0x186c1874437910e))) (q (q (w 0x1dcc3b6867512f2 0x17542d5430f896a 0xf3c1f5840305ce 0x31945b6803104ea) (w 0x49c21044718a7a 0x10861aa885a824f 0x14bc18683cd0801 0x93c13f8aec861b)) (q (w 0x1554557837304ff 0x2e43f282ed0606 0x11dc33143cd840e 0x4ec05d87c70f66) (w 0x4845ad40bb816a 0x3405d833706e6 0x183433583cd10fa 0x14f429f864f0062))))) (q (q (q (q (w 0xc342cb85f50b86 0x7745f4852f15be 0x2ee4e380b90fca 0x14f429f847b08d9) (w 0x1dd42b684c303c6 0x1e2c35b89c50c4a 0x1dac3d986f510ce 0x19ac25a878d0ee6)) (q (w 0xd84256878f0c1a 0x12d2090c8110fca 0x14bc56f8597131e 0x133c05c87e506c2) (w 0x165c18680bb0242 0x2e440e852f15be 0x19644e340bb91e6 0xf361cf85110243))) (q (q (w 0x157416c40bb8176 0x17d409f86a48803 0xed413b82750a5e 0x164c5b6446d8172) (w 0x145c3a6873288ef 0x14bc5ca8ade88f7 0x1396213844a8937 0x2b7c272849b014d)) (q (w 0x100224dc5110a5e 0x9244798b710fc2 0x94c3f044f18a5e 0x1d2405e85c084a7) (w 0x25dc1b983a90de2 0x124c0a98c950dd2 0xba40a9caf50936 0x14fc46e856d0c5a)))) (q (q (q (w 0x165c55780250056 0xcf44e3839f15be 0x24288897f0962 0x2ec27880b90252) (w 0x29ac0a9402b8a5e 0x16243168b570046 0xac5738b3b0ada 0xfac21881290be2)) (q (w 0x94c2af8741049a 0x17d44bf89c70962 0x14bc56f85970a22 0x2e427880bb073e) (w 0x196a011c7f31036 0x197446e85ab044e 0x13f43e48133192a 0x150401f8831058a))) (q (q (w 0x23cc253881109e2 0x2b7c2cb80b90046 0x8e3f980bb0a5e 0x18c435283cb0019) (w 0x16ac13a8b6d0c5a 0x275c19e845d07ba 0x14bc05c84f10946 0x3d4409402b8bea)) (q (w 0xac05c80bb02a7 0x14bc56f802316a6 0x2ec09387f30176 0x119457a40238fe6) (w 0x14bc19e8aaf0606 0x2ee18688f28057 0x1df4011c0231001 0x11b400641278fe6)))))) (q (q (q (q (q (w 0x27341f58aed1326 0x271c325852f05ce 0x241c13f83e0844f 0x89c12685a90562) (w 0xf82113c97f0946 0xac4483827f0fc2 0x2b7c4bf824d0b52 0x52c464427f8a5e)) (q (w 0x56c58889a68607 0x2044239871f0d36 0x126c0ca8bc7035e 0x940c18451051e) (w 0xd3c2f9853f0012 0xac5d6885717ae 0xefc09f83030be2 0x11dc4c384f904ee))) (q (q (w 0xfac1f784310abe 0x89c13f82e7139a 0x2b7c28880b90bea 0x271c32581270a5e) (w 0xae0a580230fe6 0x1e5a06fc54b01bd 0x245d6419596be 0x4fc2f9819508d2)) (q (w 0xfac1f7847704ee 0x2e42fa8a5f05ce 0x14bc56f80df044e 0x120a0cac9c70c96) (w 0xa4c11583eb000e 0x17d45738b3b130e 0x6ec5b541af8a5e 0x27342af833102ca)))) (q (q (q (w 0x11dc29f82750ada 0xf24018802f004a 0x14bc56f80b90bea 0xbe06f89c70c96) (w 0x250c1f5865d0b55 0x12c40d7802f175a 0x89c4bf85110172 0x20742978adf01be)) (q (w 0xbe0ca89c70c96 0x157c3a084310be1 0x654408802f04a6 0x25fc06f82270056) (w 0x17d456f81270046 0x2052011c7f30a5e 0x2052015c9c70caa 0x37e4bf802f894a))) (q (q (w 0x3d432c41278046 0x17644e241659056 0x1d8c29f83110ada 0x1c7c49282070cea) (w 0x36c229847310fe 0x1d0c3c6419586c2 0x89e3c78775058e 0x89c0ca888f0f8d)) (q (w 0x65c3a387ad06c2 0x148c28f8811036e 0x29c198832f138e 0x14fc30e828f0be6) (w 0xc4012827708d2 0x2f5c42b84770012 0x10bc21583bf079e 0x6bc1f583ef0846))))) (q (q (q (q (w 0x2e43f284a917ca 0x17d42ad824f0ab2 0x196448440258a5e 0x25fc2a28025032b) (w 0x65c43d40258056 0x148c28f8811036e 0x2bd4198832f138e 0x9dc004813f08d2)) (q (w 0x10cc23b8bad17ae 0x9341f583ef0862 0x14bc2fa855f0e82 0x12a405c81af10ae) (w 0x2db420684768013 0x6bc00489cd04ea 0x940ca80b90a5e 0xac40e897f0a8a))) (q (q (w 0x204c3f98023024e 0x12bc0904009824e 0x8c4bf802b0012 0x204401f882a8013) (w 0x240a984af16a6 0x8c05c812712fe 0x236440a40098fe6 0x13c2004c0230012)) (q (w 0x263f980090176 0x17bc38684990801 0x9242fa83350666 0x28945f6402391e6) (w 0x2e606d8a92804b 0x2e440184fd0f8d 0x6340dd88150f2e 0x130c27d8029005a)))) (q (q (q (w 0xd2c2c88639093a 0xe7447c865900d2 0x1f9415a8ba505d6 0xe844d088710d46) (w 0x17d45af84a30e56 0xdcc53d88f30492 0x10c41f783eb0b2e 0x24ac2f685e710aa)) (q (w 0xac44e6870d0bde 0x1962016c0090046 0xa2c3f640b982a6 0x2e446f831908f2) (w 0x1b8a05cc4b10cb2 0x228c40987c508a6 0xc641458c551002 0x207425485111022))) (q (q (w 0x9245d280b90c92 0x179c2f7802d0bea 0x21541f589cd0e1a 0x29ec47980230562) (w 0x17ec43d40bb8012 0x1274022809f001a 0x259c17588f9045e 0x8c2fa8249174a)) (q (w 0x192440e88f30a46 0x21bc3c5412194f6 0x1d1c6228ac6824f 0x1a40c88c49024e) (w 0x6ac2e8800d0042 0x114c09081410276 0x17bc495810d06e6 0x23cc28f85230046))))))))) (q (q (q (q (q (q (q (q (w 0x192440e87e506c2 0x23cc254881114f6 0x15bc30683ba8243 0x8c1b981211062) (w 0x29ec324881d056a 0x2004090c8170fca 0x17d45d280b90176 0xfac4798a7b0492)) (q (w 0x1c342f785e710aa 0x2401182b1139a 0xebc054402d805a 0x8ba054c8f90522) (w 0x4ec05a80a911be 0x9ac022806f001a 0x92401686a304ca 0x2154219894714f6))) (q (q (w 0x273438685ef1256 0xb600480230562 0x3417580290eb9 0x57c09b838d04d6) (w 0x1c04137813302ba 0x1c342f7892b005a 0x21544e689470866 0x8c47982490562)) (q (w 0xa405282ea805b 0x57c64b838d04d6 0x1c04137813302ba 0xe3c01240298492) (w 0x3d44bb80258f36 0xdcc090865902ca 0x29ec5d282b50046 0x17ec40085f50492)))) (q (q (q (w 0x8bc24e80a1013e 0xbac47c80b5121e 0x2e940868967028e 0x8c2fa824914f6) (w 0x3d40738024808b 0x2004090865902ca 0x1a400f831b031a 0x68c2e88c970042)) (q (w 0x2e94022813b0356 0xdcc53d8249056a 0x108c2178029021a 0x8c028849907c2) (w 0x8ba010c5f511e6 0x4ec05a80a90636 0x1a8c1328629001a 0x9242fa80290042))) (q (q (w 0x10bc211802314f6 0x144479849907c2 0x24742ad819b10e6 0x242fa8249005a) (w 0x13bc078800c8043 0x9632c82e10ede 0x276a010c0210fe5 0x116c28740298c1a)) (q (w 0x1162b587d4805b 0x285c3ee40518042 0x86010800900a2 0x1f42028c4a914d9) (w 0x206a04fc78906ae 0xf43f240218042 0x214c02081628143 0x30ca020c719096a))))) (q (q (q (q (w 0x236401040a58726 0x2d635d881c8153 0x1af2054c0a91029 0x10dc40240b98a92) (w 0xe205dcbe901b6 0x54c40e40e78b5e 0x1ccc3b5832681e3 0x35c1eb866681eb)) (q (w 0x300418b86c711ee 0x21b426380f51226 0xa0c4e9833b0aee 0x834306836103ba) (w 0x176c05c41218fca 0x244c6008bfd0c5e 0xc3c19d886d01ea 0x131c2bb820d0242))) (q (q (w 0x18341b081dd13a6 0x1a8c00640b98fca 0x8456f833d0b92 0x1fcc3f189c70152) (w 0x8450a89c681eb 0x204c5af87f28243 0x4de5f480a0824f 0xbec438831f0019)) (q (w 0x4fe3f982490fc6 0x1e343f485ef01e9 0x4fc3f2866b17d2 0x4843f980a90492) (w 0x1e5c09b87d481eb 0x24093881301ea 0x204207ac1210152 0x3d440981279476)))) (q (q (q (w 0x4de323881c81eb 0x3d409fc021138e 0x8c375872081eb 0x4843f980a90a4e) (w 0x28a2011c13f01ea 0x9f43a5841b0ed6 0x133c4de87e70faa 0x4cc40882d9192a)) (q (w 0x16bc2a287970c4e 0x8407a84870fe6 0x2440b83610c1a 0x4fc090866b0f8a) (w 0x2e43ea41478152 0xc2440b81470046 0x2a42d780090a8a 0x4fc07a81210042))) (q (q (w 0x144456784b08013 0x17d43f986070152 0x4843d987af184a 0x183407a80a9090e) (w 0x243f287f3027e 0x2d6c469884e8013 0x8e2fa825c8043 0x2a601f88871039)) (q (w 0x2e612282cb04c9 0x3d622e84a308f9 0x88a090c1050641 0x77460486c906f6) (w 0x5ec00988b906ea 0x102009c1dd0de6 0x2304091846f0036 0x1d6c3b0885f1116)))))) (q (q (q (q (q (w 0xe9414b80708037 0x17d427f87968083 0x133c00d40719022 0x12d200dc5b308a6) (w 0x16ec2d885131156 0x24306801b0c42 0x20744098071099e 0x2052091c09b0546)) (q (w 0x48e0918797164e 0x255a09fc8a312fd 0x1c400484cf06c2 0x133c4ab8008828f) (w 0x31a20a9c13f00e2 0x1bdc0f0884d11fe 0x54c1b380f70f8a 0x2461e81470fca))) (q (q (w 0x114c09f84cf0c3e 0x246c091880100e2 0xd7464e414792fe 0x207401f891a82a7) (w 0x51e038897f028e 0x22cc6398be1110d 0x23444ab876b06c2 0x6140aec4cf08a6)) (q (w 0x1e6c09187950012 0x11ac0a3845f0f4a 0x255a0afc13f00e2 0x57c3c5816386ce) (w 0x1e5422f87a5099e 0x24091813f028e 0x1e5a038c07108d6 0x1c603881238512)))) (q (q (q (w 0x2704086823105b9 0x155c3f5414795f2 0x1e5a0afc9cd16c6 0x57c3a041658e16) (w 0x283c574819882f7 0xbbc12c419190ce 0x6543b988d0832b 0x1c450c419586c2)) (q (w 0xe2c0e0817c8337 0x2004151881c8347 0x215413c81808357 0x27341f685050f8a) (w 0x19345d68a4b085a 0x14bc5608ba1000e 0x1c400483230bea 0x16bc30f870b0a22))) (q (q (w 0x2a820c0c13f0136 0x60440b84cf0036 0x12b444e809b1236 0x6ac400813f0012) (w 0x18200dc79712fe 0x2e84560406183d2 0x2419185f50a5e 0x18440b813f00e2)) (q (w 0xa3c63241818f2e 0x6be1bf81948357 0xa3417485c9138d 0x294404580ab0552) (w 0x17d42978ac11742 0x4fc03880090646 0x205c0f4801b073e 0x19620c0c7970302))))) (q (q (q (q (w 0x1dec5d642238b86 0x17d44e384ff079e 0x4fc560852f0c3e 0x6cc0b0831a844f) (w 0xbf405f8af5069a 0x196428285a704f6 0x181c4e384ff08d2 0x144403885f50456)) (q (w 0x2b04297801b073e 0x10f205fc3ed027e 0x894183870908d2 0xc8c05f82770b16) (w 0x4c4005852f0012 0x2cea005c3ed07d6 0x89c00580bf8982 0x2419185f51742))) (q (q (w 0x14bc3cb861f00e2 0x2cc005c13f1582 0xc8c2fa852f1582 0x2ce09f80710012) (w 0x1e12098c31b0fc9 0x60405987dd0a8e 0x6c09f80710012 0x14fc018800a8167)) (q (w 0x2b0429785c515ce 0x2b0421386bf027e 0x144405988170a5e 0x81c4ca400b827e) (w 0x187c1e6801a8167 0x2a44704161827e 0xbf43d9831b0186 0x1e5c184875704f6)))) (q (q (q (w 0x22cc3068ac10b4e 0x4fc00d88d10ed6 0x6543df40a98012 0xdfc05487e50cd6) (w 0x4fc038800902c2 0x4943e640a98036 0x204c004800b0152 0x2a626782ba8017)) (q (w 0x2403881950fb1 0xdfc00441618036 0x2b7a0d9c01b0303 0x2419185f51742) (w 0x181a113c13f00e2 0x6cc0b087e51122 0x2c298813f0bea 0x20420b0c0710fb2))) (q (q (w 0x189c306817d099e 0x8be0d98797027e 0x6543b986f50081 0x15141b088d116c2) (w 0x584005801b0012 0x17bc113400b8366 0x23843c086ad0636 0x189c0ae87e50f8e)) (q (w 0x5843cb80090016 0x8bc0ef81cb03ae 0x2e091801b027e 0x1060d881bb123d) (w 0x205c3e2852f0cbe 0xc8c2fa82c509fa 0x241bf8071073e 0x10b42cb813f0036))))))) (q (q (q (q (q (q (w 0x23720b0c0710faa 0x299405380830522 0x1043e840a7856a 0x11c00380a709fa) (w 0x14bc483865f07e6 0x58442387df107e 0x1694219842d084e 0xe7c19185f50b2e)) (q (w 0x241bf800b00e2 0xfac3cb813f0036 0x10456088168083 0xb0c3c04041827e) (w 0x100c3e386f500c2 0x190c57381250ee6 0x207440f85410b0e 0x1e5c00d837f0016))) (q (q (w 0x1a9c09f8ac10b2e 0xc8c02080710a5e 0x13fc20785f50012 0x1e5c2fa812307e2) (w 0x2072020c8170082 0x10400580618b0a 0x2445bb404182ca 0x20c053891f0376)) (q (w 0x1d045b184e5009a 0x4a45738b910afa 0x12b440e8541079e 0x1a9c368800712fe) (w 0x1c428883230bea 0x6c004837f0016 0x1041f683ef0f2e 0x205c56085970a5e)))) (q (q (q (w 0x6e3cb870b027e 0x66a020c00b1039 0x1041ed801b0a62 0x2074274891b0037) (w 0x1e5c005801b095a 0x7741bf81768017 0x10616680968037 0x1364fd8a7f0f5d)) (q (w 0x6a038c3df089d 0x9e4029401b823e 0xfb457a84150c3a 0x14bc0068bad05fe) (w 0x17d400483230c9a 0xb1417b8ac08107 0x206c40a837f03ba 0x2400588010faa))) (q (q (w 0x29e29780be812f 0x2a2c4ec837113dd 0x1b8434d83590ce6 0x2a05fc37f0dea) (w 0x4a606f897f0d82 0x20040048bf90015 0x1924301413f9026 0x4a42fa813f103a)) (q (w 0x4a64bf853b01be 0x14e2ad896500a5 0x4fe2af80910ab5 0x41c079824b0019) (w 0x2e452c88df0f22 0x8a44e8832081e7 0x193424883df0106 0xae01581288107))))) (q (q (q (q (w 0xc8c2fa80830961 0x25fc005814b0012 0x14bc011802b0a22 0x20e3f289c70c96) (w 0xe541d98a4911c9 0x294425e412983ca 0x3413c82cb0bde 0x41447f88df0636)) (q (w 0x17d401180f3043a 0xbf42ca80528047 0xecc18d828b0bde 0x2419185f50242) (w 0x34125807080a7 0x56c44c869280e3 0x15e125826b00ae 0x41462c86b10961))) (q (q (w 0x1241ef89b281e7 0x16a4351855f04d6 0x3cc46f82450552 0x3ce2648aee8093) (w 0x25fc10f88a509c5 0x2fe440941218fca 0x2c00484a3103a 0x17d435d881112fe)) (q (w 0x58604d88011036 0x1f94005803d0fa9 0xdfc1a4403d8056 0x133c005800903ba) (w 0xac0b0899f103a 0x14a0b0c09b1002 0x1f143d781e5020a 0x2c0a584b11002)))) (q (q (q (w 0xac288897f0fca 0xdcc166873112ba 0xac5fc81251052 0x14e004800b090e) (w 0x2c0a580230961 0x1f94015851112fe 0xe242cd8b148047 0x5dc435873b070e)) (q (w 0x1ebc0e880f309ae 0x180c30686590046 0x17d4243811f00a6 0x16bc288800b0012) (w 0x14e01581610c3e 0x1834090804d0015 0x187c0b085af0056 0x4a43ed87c4809b))) (q (q (w 0x133c2f385ef084a 0x3440b88110d62 0x196447f8023109a 0xac2888009009a) (w 0x180c4bf80531462 0x187c09085f50fca 0x19da011c1610b5e 0x200416286f701aa)) (q (w 0x1ebc408808303a2 0x2c0b0861f0faa 0xa84011803d0a62 0xac4bf80531462) (w 0x27641b8875e809b 0x2fb437786970bfa 0x3560ee86c50c2e 0x10ec2b88b430e6d)))))) (q (q (q (q (q (w 0x1bd45f640f39532 0x1b1406a86170e3e 0x774162830501e6 0x5843ea80831002) (w 0x14c4004800b1462 0x8c01e8ac10b2e 0x3564bf80530056 0x1bec2de83c514ad)) (q (w 0x224103868104c6 0x10c1f8829f014e 0xcb40e283d3085a 0x16411a89d907e6) (w 0x17d401980010236 0x14bc29880090646 0x8c3ea803d1582 0x115425983e700a6))) (q (q (w 0x1a5436d80d50c1e 0x2c399851d0d72 0x302021c02b02c2 0x16625887c507be) (w 0x7ac06480d907f1 0xdbc1bd82b68113 0x144a053c6e70d8e 0x1c4400440c18b76)) (q (w 0x3045f740f38b2e 0x10c04489250ec6 0x14c400581610e66 0x14c011802b007a) (w 0x10e06a845507ce 0x219c04e8ae917dd 0xac06a80431166 0x10e0298023007a)))) (q (q (q (w 0x8ec1f981c500b1 0x14440a583230066 0xdbc1bd88da8067 0x1b9c11986c7014e) (w 0x241c54e80588113 0x9ec3b982af0dc2 0x22419f834101e6 0x115c06c80330e7e)) (q (w 0x89423784750bb6 0x2b9c29f83bf0062 0x52c2fa856d0ae6 0x2c51885110fca) (w 0x614560852f0012 0x64445987d5009a 0x5840298023007a 0x219c4df897f0056))) (q (q (w 0x8c39985128047 0xac0b080430872 0xce51888108047 0x14c01984cf0045) (w 0x25a011c02b12fe 0xac288803d0106 0x207401f81610b5e 0x2a4a01ec02308d6)) (q (w 0x52c56f8049055a 0xac0ee85f50a22 0x24151880106fe 0x8c40e800b0fca) (w 0x281c549404392fe 0x7741bf80430bde 0x2401e82a31002 0x207401587e50016))))) (q (q (q (q (w 0x6c15f40438046 0x240218033103a 0x8c015897f0016 0x10e5f988008037) (w 0x77420f87310b71 0x47c02188010702 0x10c01e80328087 0x5844bf800b0012)) (q (w 0x2d8a01ec2a30056 0x15c2c8804987d6 0x296431c8a07042e 0x1ac403885e70bde) (w 0xdfc47f89b5109a 0x12c440087af03ba 0x1444005814b0012 0xa8c0b084c30b5e))) (q (q (w 0x6c015803309a2 0x25fc01e8a31034a 0x165c038404d8fca 0x1ebc02688ff109a) (w 0x28c401984d10962 0x14444bf800b0296 0x1f9401e801b0056 0x2c00482a30086)) (q (w 0x8c40e81610056 0x14340cf8ade8037 0x24541f887670b4a 0x4341af87af1336) (w 0xdf443289cf0f8a 0x191c40081dd0302 0xbbc2fa85af0072 0x21c01980db1462)))) (q (q (q (w 0x6c005814b0612 0x8e25288150012 0x1a64164826102b5 0x1b6c36f896f1226) (w 0xbbc16e81470462 0x44408680db02ea 0xae1bf88650236 0x206c3ea809713ed)) (q (w 0x222c2ce86428073 0x239c4b786eb1822 0x179c31c8563056a 0xc242a2815f15be) (w 0x6741aa80db02ea 0x219408d881b05de 0x2400d81dd06fe 0xf612b80270016))) (q (q (w 0x215415989a50c51 0x14bc560879116c6 0xfc427b8039007a 0xac013876707be) (w 0xd7c08687af1336 0xdf40ce88650f8a 0x17d440081dd06fe 0x21c0198a3105de)) (q (w 0x2c0a5801b0612 0x2054011881b0012 0x2ba013c2a3094a 0x146c4e784390d8a) (w 0x7741bf8a911532 0x2417782a31002 0xc24043803301b6 0x206c00d800b0296)))))))) (q (q (q (q (q (q (w 0xae25288150046 0x239c08d82971821 0x77458080398132 0x2a9c14282a31002) (w 0x222c42e86710d0a 0x1cf439886f50cea 0x2417785450056 0xc24043803301b6)) (q (w 0x205400d800b0296 0xe41c0402b894a 0xa14151880103ba 0x21743388685154e) (w 0x1a64489888b0de6 0xbbc2a286950d26 0x6c00580db0012 0xc2404380330056))) (q (q (w 0x205400d800b0296 0x1c9c560402b894a 0x125401588170a5e 0x129440a8023004e) (w 0xc2430f80f10bea 0x8e005814b0036 0x2c6a013c355139d 0x25fa015c7730dc2)) (q (w 0x73c1d340238046 0x18345cb8af88073 0x10e1bf8b22807b 0x2522026c09b1001) (w 0x4400286a1068e 0x62408b81110236 0x1a3c0ad8155127e 0xdac26b86d50d32)))) (q (q (q (w 0x34c00482ef1126 0x1600581d10036 0x2072008c0231039 0xfc2029c023000a) (w 0x118c32a829b0402 0x207c3e38781094a 0x1f1202bc8031042 0x11444098815118a)) (q (w 0x6ec0e7805701c2 0x55c0ad810d022e 0x1a6406985f5039a 0x14c40e88930daa) (w 0x2400d82ef0046 0x2f644d140578016 0x1cc138834500ba 0x62c33f869f02e6))) (q (q (w 0x46c0a882db0312 0x21841b580d3022e 0x224c36a868f0d9e 0x15bc04d405985de) (w 0x16410a8801102e 0x5c128856d15ce 0x175c22a8457077e 0x151426d80e108ea)) (q (w 0x1b54492869901a6 0x2400d82ef1126 0xe440140598016 0x164410881f12d6) (w 0x8c029881d00ae 0x139a029c00b0012 0x15e22e84f309c2 0x1f441e38a9f0f99))))) (q (q (q (q (w 0xfc42758b1b08fa 0x13cc02b85070a02 0x6c005800908ba 0xe440240578e0e) (w 0x1d9402b8b1d0caa 0x224c36788610cea 0xdac005800905de 0x207440a80530036)) (q (w 0x128c41540398046 0xe602980390952 0xe401180051065 0x55201cc053147a) (w 0x2fa4400405385c6 0x15e008801b0016 0x16602b8a3d1005 0x88c29f8207129d))) (q (q (w 0x14bc004801b05de 0x77428889c70046 0x6c02c83610016 0xa202ecac10022) (w 0x2417785550a6a 0x6c1b0800b03ba 0x26aa014c8230302 0x273c061825f0986)) (q (w 0xd8402e80290302 0xbbc02b805903ba 0x6c008800b0012 0x205c022809a8053) (w 0x133c4fd89f480af 0x7940da405981b6 0x1763d887c70736 0x1dcc31f837300b2)))) (q (q (q (w 0xaac30688610dc2 0x1f1c1cd81b880b3 0xda44f640718f62 0x3c16d80710a9e) (w 0xe1c2508465001a 0x268c08683730712 0x157c11880590656 0x5ec3b384310866)) (q (w 0xbbc184814b0d62 0x1c62cb82ab0a22 0x2acc476853908e9 0x1a5448988b310ce) (w 0x1abc000803702ae 0xda406d89ed1822 0x17430684cf0a9e 0xcac1b98389070e))) (q (q (w 0xb7402c810d0652 0xbbc2a284310866 0x62cb82570556 0x9d401bcca10171) (w 0x154c00082e716c6 0x242fa80710aa2 0x4400d83090016 0xda000c97f147a)) (q (w 0xde13a82450596 0x19c433a876513fd 0x9941038811099e 0x52c20b806f05c2) (w 0x16630682ef0612 0xec404a81b70f89 0x16435182e1075a 0x113c24c849507be)))))) (q (q (q (q (w 0xde18480370556 0x218416a8a1b1345 0x1f144fa81e50252 0x36c26784b913f6) (w 0x17bc2f382ab05de 0xecc1b9898280b3 0x1f1c0f2812905aa 0xdc11880590f62)) (q (w 0x179c155860d05de 0x7c14a40378bde 0xd4a00fc21904da 0x28441ca83b30342) (w 0x128409e800d003e 0x7e12585ed0a1a 0x11341a981a90869 0x128417083ad11ca))) (q (q (w 0x163c227850d003e 0x17b401b83eb0ece 0x52c2fa800115be 0xaac3e2897f0a22) (w 0x2c00880090036 0x39c4e38023147a 0x11c429f400180ae 0x7e297801b0612)) (q (w 0x18841038b290ec9 0x7c306856d13d6 0x2b04297800905de 0x133c00d800b01b6) (w 0xe5402483b2803f 0x88410d81e5175a 0x183415589eb0f8a 0x2b042978023003e)))) (q (w 0x2c00480db0b5e 0x2044267801b0136 0xa451e80010f5e 0x204c06f80390022) (w 0x3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1892438),(2,127001982410781),(4,1892406),(5,1892376),(8,1892476),(9,6510963001937741015468271682813977),(12,4612194981814492127285),(13,1892404),(16,4612122903329531928601),(17,2072807),(18,2865988802518567044488066981625088767645950097),(19,19647332230744382502076436),(21,1724908897409687577),(22,983027764680737506051408240665),(23,14564384864),(25,14563328084),(29,436884902009806879),(30,4612181450124217982998),(31,16979255381),(32,69819045165474132657438745),(33,2398346975799809409046),(34,11275214949),(38,917568),(40,123709353894071),(41,16624685518705196548669460),(42,1842034374364053553),(48,14362312789),(59,1585335794821406752),(62,864776896871931929),(63,10330568516987066195975),(64,12953264240),(66,124807321936022),(70,40047537162667575893057693577821429896),(71,981896879624298639),(72,40878629240496202076125575974898368671),(73,15100747828),(77,1581168),(79,72543519129668433794547728),(80,8412152194057900466201),(81,7637744768020833730696),(82,869295344537821319),(84,563003285440045087),(88,12544200348019135275027),(89,1387199398966386741),(90,16510754940),(93,529896369865665727575628357657),(94,79172421296209),(95,8782592869083066629900508305031193),(101,277325772619590373231521382449),(102,188022595969046),(104,1823973793681547270),(110,16980516918),(114,4501397412237050896409),(115,1974465),(117,12147957907),(122,120960709206212),(123,81917106159640),(125,99516809420933),(126,117108257235078),(127,93700052816123101824081945),(132,810733705035423879),(133,7822243731756700311687),(135,119996218156261733401092121),(138,563003285909766176),(140,8855391987228580683805),(145,1761304),(146,5838921759),(147,1761364),(152,11946590260),(155,17248952444),(159,4990067043540972926813102369144991),(164,7896021713497137275014),(166,2474733777227801225469692737691669),(167,14906410425564845744160),(169,279807999890746490664421638197),(172,4612122915425703338016),(174,37782510923167362550521884),(177,563000535318716445),(182,103367253218153752024113177),(183,2398355985748044546068),(184,1085451081401942040),(186,4169256924874264649748),(187,3579082729298287919126),(188,557121078272726585324201902213),(190,549492487027671072),(191,9224227823600260079763),(195,139104731578469),(199,66196547657539709675143308),(204,1711436585126035516),(206,210469454010749894714980565017),(209,4501442453730211651613),(211,8412688192243149996164),(213,8449626698242686558376),(214,16980123741),(215,562985691240636457),(222,16980385876),(234,6641530511650326749316),(243,5903647235699542048784),(246,1013410532143865992),(249,104465886683271),(252,37782732284096247065141273),(264,10330559516384881221654),(265,563003283292291101),(278,463906499438460975),(284,1769687),(286,3800421137435417001991),(287,563003284097785885),(288,1031444175731146949),(298,1035932929870848134),(301,3210116305033915342873),(303,120960709206164),(307,96725429056282854917668884),(313,117110270566452),(320,864759853770792985),(323,63140865403074276630440289066939695132),(324,1761433),(334,702645111263600673),(338,1035927981732978822),(339,1153060607593291936),(348,1032511208379248949119349596181),(352,122113314206227216806109216),(358,1860113645535944729),(359,58337201659966613343051918),(360,2398346975800010866710),(361,8449599694784917708883),(363,549702807839382181699443204238),(367,9445746396065931976861),(378,9297978721614351212598),(380,19042574141505591390339090),(389,1153060609002799278),(391,37782990538505032326094884),(409,104465886920854),(417,1711436584052072507),(420,563003285909782560),(424,14020088513050473570349),(427,972894628171948177),(433,11806208965891655467037),(443,1139542662220480596),(456,106115691372716),(458,106115691282591),(465,34155954726160523019419665),(467,562985691240464413),(474,5111761501162993580262940938141828),(475,117108525670534),(476,72544367513273636559757457),(481,77379554490089513927573649),(488,8412674679793054326916),(497,609136020532996765652402487430),(498,1445708812538994720),(500,224306412503116),(506,193520556679200),(510,8302007727797335957652),(511,2089303612203383391475212316983300),(514,1843415),(516,139102516584605),(517,139104396026068),(520,7969880736940317376658),(521,8154384206474700341396),(526,1724914395572043808),(528,11363577191111498047513),(532,547233879785268492816664854664),(544,391830761445163027),(546,549499633517871174),(556,84628017354219986402648089),(557,188022327025683),(560,959367336615452819),(563,14094852751219776479257),(573,37782510945671615986565152),(576,1787975784867209222),(578,4058720595963329904662),(582,1012738319093439253095324467204),(587,1035953271506206761),(591,9076770979996407218326),(602,25636610158),(603,995397782834733202),(605,3209981195944106106905),(607,869295345208918175),(622,15435964457),(623,37480131907821365579317276),(627,122060556394709),(630,4169459609948045951008),(631,8117526747124300128389),(639,16510525593),(641,8322211925),(654,12987016787981905371153),(658,10330469437794794242065),(665,115762653678034218692304920),(673,154487894016032),(675,4612122903329062068241),(679,4612122914324513988633),(688,16980386005),(700,33853944789819433645621292),(701,1783494178157273166),(704,1265564827444174880),(721,16980123831),(729,4612194978517433884692),(731,26296350424615404079095830),(735,349852148744962075329329899876076639035489),(739,3579082728200118468628),(741,7708117872316525064986577489928196),(750,1927607717301207090),(756,125358352932996),(765,720662262176702604),(768,16175079639),(770,139104395919575),(776,10603913271),(777,10330613552982870114321),(780,16980385985),(789,14020088505352482988085),(793,9445872513900143747292),(794,436884901539864605),(797,18135842811238431282331656),(798,9335137994716479168725),(800,139104395894937),(811,37782510923167361879416857),(816,56494056015493838975226503056536420356),(818,213858904293420),(819,222652312633348),(820,3318039),(821,563003284097769503),(822,140751784042649),(823,15385147558008749203476),(824,11363577184513824161817),(825,1441187618040913952),(826,3547445),(829,100061396803607),(830,3318025),(833,1080943082923106385),(835,477898054357341451901316776068),(836,210014103330847),(837,16108011561),(838,34155733477832074415423532),(840,68916889154720540321357977),(843,3449113),(844,3514649),(845,3547417),(846,12281708568),(850,9224480046622218576019),(854,716156463324733575),(858,10330361346456203501573),(861,16980558065),(865,1153045212618539165),(866,222657145061452),(867,222105241501740),(869,1878068121400131634),(873,210015110045727),(875,125906363785389),(876,7121204408210355814535),(878,16108011688),(880,3547447),(882,11806208974137992618001),(890,3547457),(891,138548934615101),(892,4612122915425703165972),(894,3689754181594427990020),(897,463918594737496089),(898,819711762869264409),(906,14610325754071686414352),(909,4612100396326377136148),(910,4612100396326712680473),(914,7268791877096472420489),(918,12544348973408069525572),(919,824258248953725061),(922,14020088513048997437500),(924,9076653868811292082326),(925,549499634189041696),(928,9076879075184429613254),(931,68725181423645),(935,1153060608667197597),(936,15436906537),(937,4612194981816639914016),(938,4612068869480053448724),(940,623994323245169848737755209778),(948,72845455265533977341075596),(958,16174817463),(968,9076879075184429351078),(985,563017030140698653),(990,860288146155643045),(993,534854480019500388186961190964),(1001,968374537346662550),(1003,954849988260298807),(1011,4612235510913945960508),(1015,12544348967910376710169),(1020,562997786338320406),(1044,562997786338320409),(1053,141295566454848),(1057,6936839127301005117461525831204908),(1060,1540287703248683087),(1061,104465887043734),(1064,127008962437172),(1065,188022327517206),(1071,3383639),(1072,3383607),(1073,2547993),(1075,3416445),(1076,20737663086),(1078,4612235513113774497824),(1082,10330568524683647590420),(1083,37783101291024319976538160),(1084,14021110831815758454861),(1088,139102650900633),(1090,210014909112423),(1092,99516071190662),(1093,3383679),(1098,7969736621752241520786),(1099,140753998979285),(1101,8302007703608214364295),(1102,14563876948),(1103,14563311640),(1104,14563876960),(1106,1031443625975128228),(1108,3579060207452397240342),(1110,4501514517374382506016),(1111,549474892828344352),(1113,3416405),(1114,3579082728200118861844),(1116,3514721),(1117,3579082717203660242976),(1118,176478126473248),(1119,11007066164),(1123,1720563081526566934),(1125,117110136520861),(1128,210015110045751),(1131,4501500985682430394400),(1135,99517480640660),(1137,16577372308),(1138,106115355779241),(1142,11363577185613537116185),(1143,117108257234996),(1144,84122639433780),(1145,1769655),(1147,3320765255823988736044),(1151,12147990675),(1154,16980312257),(1158,9335025395928627650713),(1160,105015844151461),(1161,3416373),(1167,495431697299800096),(1170,3514709),(1177,15384967400829514850324),(1186,1153027619022962847),(1190,11806353092075787296797),(1192,2398346975800010735636),(1193,1711436584387518493),(1199,1396151622304153638),(1205,15101255873),(1208,1400688211777126460),(1211,711652310518341665),(1212,3449175),(1213,1153045212618367135),(1215,1892568),(1217,549473243091058726),(1218,31133160660864922755940356),(1222,37783433354950489835978772),(1224,37783433305410893599178784),(1229,1139531116677685405),(1236,210562987032656),(1237,4612100385331260874784),(1239,3514711),(1245,100617461932165),(1246,4612122915425703477313),(1251,2097383),(1253,8855464076159572877366),(1255,19647332235247982129446932),(1256,1031448573710205077),(1257,4612235510914415558688),(1262,3210102794234831880214),(1266,1153027619291390109),(1268,3121493),(1270,217707194990636),(1272,218254266122244),(1281,12282134580),(1282,12282405028),(1284,3579082717203525926944),(1289,217709342736460),(1294,972869339471618183),(1297,2629913),(1302,972894631594008597),(1308,563000534983172127),(1309,1761493),(1311,7969952812676565639318),(1312,16175079640),(1318,12147826821),(1319,1153060609606951141),(1320,1108012517093875847),(1324,15235195044),(1326,1031423832416747653),(1332,16175079607),(1335,6494006103054195196039),(1336,4612077878328240087065),(1338,104465887043719),(1339,9113664467040757555333),(1340,125355601207437),(1341,2097335),(1345,11806425149670160670752),(1348,436899197338763296),(1353,3579082728198776291348),(1355,53199119357155448965939336),(1357,869283249304879120),(1360,1711436585461653596),(1373,2535541386516152131006112922329113),(1374,237501021913120),(1376,130857387728993),(1377,3579082729299630096406),(1381,19647184611749197334495236),(1386,972865490711117959),(1397,100615985488004),(1400,4612122917624860639254),(1403,1387141674270367764),(1405,990910679573217413),(1413,1711436584052072477),(1419,17181614233),(1421,1396146124611641369),(1423,14295916697),(1424,1769683),(1425,19647332235249081641074710),(1426,15101264065),(1427,15101075609),(1430,2097367),(1431,1139543212245663908),(1432,79169199546393),(1433,1585329197751148561),(1434,869291496649777305),(1435,1585320401322631193),(1440,11437373174605322559513),(1442,495449290693918752),(1443,72845344589573134576918664),(1445,11806353092076257116189),(1446,8117436686676624883865),(1447,1860055373164896318),(1448,117110136406169),(1449,14295687321),(1453,96718677692073663508422681),(1454,1860034478551121942),(1455,14429905049),(1460,3320765255824324354092),(1465,563010433071153184),(1466,563010433071095840),(1468,1842018980395655174),(1469,15385147560759206117436),(1474,170979897286678),(1477,4612077878328575647766),(1485,567044848352715553701045698645),(1486,15101239489),(1487,210015110439015),(1488,609138741169542762573115752582),(1492,1008923978503741592),(1494,76171182104325592301797508),(1499,1540278906014588953),(1500,16980517079),(1501,1035953268821663768),(1502,1035953273653952553),(1509,1396163716931960863),(1510,25636487259),(1514,1080983215097413656),(1523,1441187618107940889),(1524,4612122914324849532953),(1528,16577372324),(1530,4612149924926826389545),(1532,562997786539647001),(1533,4501514517373711433798),(1535,1400688211173105726),(1537,210014909030479),(1541,1842020078028251140),(1542,279803768650400363507559546924),(1545,222105711403052),(1552,11363649248705133256724),(1554,100617461932185),(1558,1711436585126035507),(1560,869283249036984348),(1564,972865490711117847),(1566,29319845718422571964620831),(1568,2097206),(1571,11275133029),(1573,725163654659670032),(1577,125906363785385),(1578,105015642783903),(1580,99516339626118),(1581,6678405983748827086872),(1584,15827743312241110491157),(1589,8264843959344669401113),(1590,8302007711304795758740),(1595,869299193499590801),(1596,16980517080),(1600,1112515016270454948),(1601,34155954870289456265691158),(1603,16175079577),(1609,3210116308882340356121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c9440083610085 0x47c00d82ef0952 0x7e004800b0002 0x36c43a886301fd) (w 0x2400d801f1022 0x1dfa00fc0010016 0x1f144e38a9b004a 0x20443d781251666)) (q (w 0x16bc0118657000a 0xb343988bf91002 0x2054004801b0002 0x10426180258016) (w 0x2c004801f102a 0x25fa014c0450002 0x4c54140378952 0x9d43c8401386c2))) (q (q (w 0xc240118007076a 0x42438ba10036 0x2419185f50a5e 0x1dfc0fd8a968073) (w 0xcac36f86990c26 0x200401c82310096 0xed413e81ab0026 0x1ebc5d0800714a2)) (q (w 0xdc40a80051582 0x17d412b825b1022 0x6c17783090646 0x408f84870046) (w 0x14bc2d780090016 0x3032002c029102e 0x1cc41fa851b06a2 0x20a41c483870eb6)))) (q (q (q (w 0x2054578860d059a 0x6c00287d5003e 0x240058001023e 0x4e32a8602800b) (w 0x25c200fc65512f5 0xb445a0803d0b6a 0xa6306811f06c2 0x2c00080090036)) (q (w 0xed41678a96807b 0x1c528808b009e 0x1f143bf8ba10072 0x76c56087af1002) (w 0x20540e881dd038a 0x15ac40b852f006e 0x17d412b825b1022 0x2400d83090646))) (q (q (w 0x424380230016 0x1e00281bb0b5e 0xee4122843305ad 0x2443a083730b7e) (w 0x20a430182e1027e 0x1ebc40087c50efe 0x7740e281db1582 0x242fa851103a2)) (q (w 0x424380230016 0x200201bc52f0376 0xdc40a80130052 0x6c00580090bea) (w 0x1f5400285af0002 0x7c3084005800e 0x24000803d1002 0x2a82009c0070faa))))) (q (q (q (q (w 0x9416684c30eb6 0x1f5400288170026 0x40058009000e 0x200404d8023103a) (w 0x2c008800117f2 0x12a440840018012 0x1fca002c6550c12 0xe2c5ff400791e6)) (q (w 0x159441840099636 0x462b287b68017 0x16ca009c1c90a31 0x18342678453029a) (w 0x8b43468b448037 0x11f200fc37f0b32 0x26a45cf40238bd2 0xa60158688804b))) (q (q (w 0x1212015c5d70e75 0x1f9201bc11f03a2 0xa644214039820a 0x2d6c1d585db05e2) (w 0x1bcc1888267098e 0x1a64489866f10be 0x7741b086950d26 0x10615c8b7a807b)) (q (w 0x1f92021c3610e35 0x134c33740459096 0x1f9201ec695007a 0x2c8423f404985fe) (w 0x183c26389d28097 0x15e3288896809f 0x1f9202cc2170fc9 0x4043f2405d863a)))) (q (q (q (w 0x1c607787e480df 0x1f92039c1070fc9 0xbec3f24083843a 0x22617e87e4810f) (w 0x1f92045c21f0fc9 0xc2411540918452 0x25e50287e4812b 0x1f9204cc9bb0fc9)) (q (w 0x29743f2409d949a 0x2be52c87e4814f 0x1f9205cc1490fc9 0x29d43f240c19196) (w 0x37e36b87e481ab 0x1f92070c8890fc9 0x238c3f240ef969a 0x3ce5a887e481e3))) (q (q (w 0x1f9207fcbf10fc9 0x1a443f24101984a 0x41e62d87e4820b 0x1f92088c8ff0fc9) (w 0x32043f2411b98a6 0x49620487e48243 0x752094c8df0fc9 0xf443f2413d8612)) (q (w 0x51e62c87e4827f 0x1f92084c3090211 0x3ec3f241498fa6 0x53639787e481f7) (w 0x1f920a8c8a50fc9 0x176c33840eb81d6 0x5e00b801508e6 0x7a0afc0011049)))))) (q (q (q (q (q (w 0x36c0ce817506aa 0x12ac1fe401f9512 0x217c34b802c82c3 0x304a016c6eb0dde) (w 0x284c0168b4b06c6 0x135426481d70d8a 0x27c40688440805b 0xde460989ed00fe)) (q (w 0x2d2c1b186730d6a 0x75c01683e50b02 0x1fe0628440805b 0x2412062c5d70f65) (w 0x179402e40d1913a 0xbbc1af8b2282cb 0x10c1b0804082e7 0x2bc4e84041899e))) (q (q (w 0x217c44588c682eb 0x222c2cc88c682f7 0x2f3426f418190be 0x1cc44d783f50ee2) (w 0x16640bd848b1586 0xe1420e41899906 0x1b720c5c1bf0da6 0x25420c8c5af0a8a)) (q (w 0x574281419586be 0x66e28483c282bb 0x57a0cec083117d 0x45c029419f8ace) (w 0x18c0064053838a 0x189208bc7d500d2 0x46c3ea41a1945a 0x69630787348237)))) (q (q (q (w 0x18ea0d4c2f50fe9 0x171a02dc0d700b6 0xdfc00f402b8056 0x1f5200fc1dd05de) (w 0x17bc09841ab84da 0x22e04587d48363 0x1f4205ec0bd0d05 0x68e3fe87bb0346)) (q (w 0x1eba048c09101f5 0x206207dc81109a2 0x205c00081b38aca 0x6de1448812836b) (w 0x4c20dcc72d0a05 0x12dc08241c98bd6 0x140c0684105831a 0x68a068c81d036e))) (q (q (w 0x20e43dd860d09ae 0x73600088188347 0x1ebc0e084d70ea5 0x181a0e0c1cd0f8a) (w 0x68c07881c11142 0x1a1a078ca0301a2 0x7dc0ce812911ca 0x4a6098808901d6)) (q (w 0x7dc45f8a790209 0x60c20980ee820b 0x2b542568bad07da 0x4a40828091001a) (w 0x6c409880eb0112 0x1fd2044c0f103ee 0xfc50181250fae 0x2260db80f10112))))) (q (q (q (q (w 0x2b540b380b90261 0x2240ff81b7090e 0x5fa044c089095e 0x2cd400688e50092) (w 0x1640ce86d9072a 0x12604488bf0392 0x1f5402cc0010d15 0x12a024c0e70092)) (q (w 0x23c4024404b895a 0x140c2d988148113 0x22459380490186 0x1f52024c081036e) (w 0x443dc406580ca 0x1bfc2e5872c8023 0x10ec5bc88b310ce 0x221401283d90ed6))) (q (q (w 0x1834267845317f6 0x1240e685b301c6 0x6dc59388150102 0x204c440881c804b) (w 0x9640880250a06 0x1f143bf80bd0025 0x5ac09684c300da 0x28fc07c841108fe)) (q (w 0x254c29e87af03ee 0x219c45c85e10bc6 0x205c3b587710c0e 0x942568049096a) (w 0x15bc2b685990b5e 0x8c295401381a2 0xdac3e68a390986 0x3e400680111136)))) (q (q (q (w 0x178c4e581a701da 0x195444b805114ee 0x124000883503fe 0x15bc2d78025095a) (w 0x222c5cf401181a2 0x189451683148047 0x5ac39285fa8113 0x1ed451f80f9112a)) (q (w 0x1b3c044836b1862 0x81c10d80230eb6 0x1fdc29f853d05de 0x181c32a85e10bc6) (w 0x4c00888f30c12 0x9425680490ada 0x92008c0d10c1a 0x3e43d740138096))) (q (q (w 0x18841b584c30026 0x124068875b0c46 0x18340088023004a 0x68457b401181a2) (w 0x642009c91310ce 0x4604081cd0022 0x1f52011c0f902c1 0x4417402584d2)) (q (w 0x1f2c0e1879c8093 0x31ac3ce404b92ee 0x19c3bc4081853a 0x2263d3800d03a6) (w 0x71c00680670eed 0x5ac0978089037e 0x19e0dd816715aa 0x2874044c5f90671))))))) (q (q (q (q (q (q (w 0x19c47780e10216 0x19e0dd8087095e 0x4cc04380470111 0x22603381ed00ce) (w 0x38463685111141 0x205408080670112 0x75c0a580f680cf 0x632033c0671406)) (q (w 0x22603a809d02f2 0x2463ba81dd0f05 0x2760ec81df0f39 0x3404b891114dd) (w 0xe5c037807100f2 0x114501833918aa 0x12c0dd80870bf2 0x25e033809d0122))) (q (q (w 0x25c575806f0261 0x25e03380870096 0x226575806f0111 0x140a05cc1c30f89) (w 0x41c0a2879b1716 0x2e43c688110262 0x21c060810d030a 0x19c0dd80970112)) (q (w 0x534623879e8113 0x4ec083800d014e 0x71c3d0878d0282 0x19c04387750002) (w 0x2245988089030a 0x3412386dc8113 0x29a4038806f0002 0x21c2fc8a030672)))) (q (q (q (w 0x1eba037c089012e 0x19c3cb806f039e 0x1be2d685cc80cf 0x242038c7ef0a05) (w 0x26f42814089813a 0x25e37c85028123 0x140a04ec1f10335 0x1dc28140a794e2)) (q (w 0x2e603a842880ef 0x5a068c1590a05 0xb543ea401781b2 0x38610c87d481b3) (w 0x1f52075c2cb0fa9 0xb943ea40ed85c2 0x1b603687d481df 0x1f52035c06b0fa9))) (q (q (w 0x18c3ea406980d2 0x20e04187d480c7 0x1f52078c2430fa9 0x91c3ea40f78436) (w 0x41613287d48203 0x252083c26b0fa9 0xd8401e409584ae 0x42e2818188807b)) (q (w 0xc4a094c16302b9 0x5606b8157002a 0x1a94097c1010019 0x4ee2fc80850666) (w 0x43d080111015 0x55e267862a829b 0x56622e83e3093d 0x920b0c37f02e5))))) (q (q (q (q (w 0x41a012c1ab054a 0x41e19983390f7a 0x21a20b1c0f104f5 0x186440141738b32) (w 0xc6018809482f3 0x2562c480f70a7d 0x196032806b0019 0x1ae08380e1025d)) (q (w 0x38608081450291 0x66202ac05507d1 0x15ec0d28a130ae2 0x4be0768c76820f) (w 0x28c14a84070895 0x192051c079015a 0x15e2056c16b025a 0x55c5bd834307f6))) (q (q (w 0x4b61b08867099e 0x2aa0a2c41907e1 0x23e0f18b47011e 0x2d1c047844307e1) (w 0x50c3c6408f81de 0x9e17880268157 0xccc13e830102c5 0x4e40554149866e)) (q (w 0x23dc2c681448157 0x3c413d827d0c72 0xcdc19985eb0602 0x4e61b983790706) (w 0x2d1448f843900a9 0x9e013816f02a6 0x1f140a1899b0271 0x4d40b441398bfe)))) (q (q (q (w 0x4d60f0806d094e 0x9a00ec01d0df9 0x36c013c4cd098a 0x1f120a2c37f03ba) (w 0x4d63cb877f026a 0x72047c1e3011d 0x244c49983171842 0x206c0a28122803b)) (q (w 0xe1409c41458fe6 0x206c3cb80db004e 0x13345dc814516be 0x4d2013c4c3098a) (w 0x9c0ef81dd0396 0x3ee07d8027824e 0x13fc09e810902b1 0x1174251825f15f6))) (q (q (w 0x9c00085f701f6 0x4c3b540278986 0xdcc0a48c128027 0x426267812681f7) (w 0x2072093cc550e71 0x9e01381098212 0x1d4209ac66b0f89 0x3d4286850b0482)) (q (w 0x4d4408800109ce 0x3d62618027099e 0x4d6000868b004d 0x179c59780310a79) (w 0x205c323857d0c66 0x130c323830b04ea 0x73409a8567103a 0x2082013c02701ea)))))) (q (q (q (q (q (w 0x9c40a40318c02 0x149451186e4804f 0x15fc3b4806e81eb 0x1be0f1844700f6) (w 0x49a013c405004d 0x214199809501e2 0x201c267880e80f7 0x192c59640859006)) (q (w 0x3c601380959002 0x4140d5806304a9 0x3b44768207025e 0x64c05b819680c7) (w 0x3dc0518079022e 0x7ec076812f0722 0x3c4084881480f3 0x2de0f284ee8147))) (q (q (w 0xe42078c1e5097d 0x28a07bc3bd01b2 0x9e013880112d6 0x57c41380090fe9) (w 0x28e00888008013 0x50c06c80eb024d 0x1472075c5ff01e2 0x2c402f88b30e66)) (q (w 0x19f4334812b0006 0x5c3304003806a 0x53c37689131166 0x56c10880350006) (w 0xe06d81dd0a86 0x77400183851525 0x3a4032400381b6 0x251200bc16902ce)))) (q (q (q (w 0xd64f281e501b2 0x2042015c1c50055 0x7c001405f8946 0x424387971032) (w 0x2054013805f1036 0x1cea001c095094a 0x1ebc2cc860d03a2 0x9c3cb8819103a)) (q (w 0x1b3a00fc81b0002 0x4bc0318373169e 0x1fcc5b981db0efe 0x166401587c501d6) (w 0x2064400881d01b6 0x425188110f2e 0x7e013801f1036 0x20443cb871d1039))) (q (q (w 0xc2518027003e 0xe02c84a5102a 0x7e0fe80f70d85 0xe14480030471) (w 0xc015c0e71001 0x20445f480b480bf 0x2072031ca3b0bee 0x1812032c81117d2)) (q (w 0xc2017c063005e 0x28ec017881d0e3a 0x9c001879700c6 0x15c40a400380be) (w 0xbe0d78844804f 0x2fea001c2890005 0x1c8c246403187aa 0x21dc609801d041e))))) (q (q (q (q (w 0xc4418b805505e6 0x36c1b081730842 0x761f486c508a6 0x16da01ec03d02a9) (w 0xf202ac1dd06be 0xde4565403d83ba 0x75c45e894c80af 0x18e1cc808c80bf)) (q (w 0xa6415e820d0259 0x22ec504847b0e66 0x140c1b084cf00ee 0x2360e983a680ef) (w 0x2561b584d71321 0x2543dd88ad0f71 0x405e881d0c1a 0x53422c87fa812b))) (q (q (w 0x11643fe40b18002 0x19ec3cb40d98f46 0x2c406c80e78302 0x146c39e87310d36) (w 0x204c40a80bd0f5e 0x8141cf81bb0006 0x6ec2d180948163 0x25610280b1102a)) (q (w 0x1fec3e780d300a5 0x1f42029c001029a 0x1f12058c7fd0976 0x2c42cc87f30052) (w 0x20543d780530f2e 0x1eba014c0031026 0x7bc01440538426 0x1fca014c095073e)))) (q (q (q (w 0x20043cb80d3032a 0xa60dd80290f5e 0x15941b9807b102d 0x206c2cc856909da) (w 0x402a810d1032 0x25640087970bf2 0x6ec3d785a30406 0x205400188130052)) (q (w 0x14e029881c8053 0xa640a80290376 0x17c058cb530fe5 0x1f1440881e9017a) (w 0x1ebc00888010c6a 0xa4409803f102a 0x6ec40a80530006 0x1fcc34984588053))) (q (q (w 0x17e3cb81d101ce 0x440c881b0b46 0x18d404a87c481b3 0x74402f80d91002) (w 0x1ebc40c881b0f2e 0x205400080031026 0x7443cb405f80a6 0x17e40a87af00be)) (q (w 0xdfc06183a303cd 0x18d40eb835f032a 0x206440d88110162 0x1ebc0088801007e) (w 0x14c00080031026 0x20543d7880103ae 0xa6014805f0022 0x16a01fc66d1021)))))))) (q (q (q (q (q (q (q (w 0x47402b40538416 0x200a02bc8bb1412 0x204a02dc7990022 0x15840bc405f8006) (w 0xa440e805f0a06 0x1c40028800812b 0x34c57b86d5124a 0x29c3fa400586d6)) (q (w 0xdac00287f1173a 0x16014805f012a 0x207441d889702f1 0x1c62fc85110a06) (w 0xdac02880a71021 0x1402f80711002 0x443cb40058052 0x582002c801000a))) (q (q (w 0x17c0e787f3023e 0x140c0de4011800a 0x12a44794051903a 0xd7c053881100e3) (w 0x14014801100be 0x1fcc00c80508023 0x1401480011032 0x1a7204ac0031026)) (q (w 0xbb44e740a78a22 0xa4053809481a7 0x140c1bb40958022 0x62c04f40a7903a) (w 0xbbc3ac835f011a 0x1e8c053861f095e 0xc0088813012a 0xce2046c029000a)))) (q (q (q (w 0x7cc023837301a6 0x1e2406180fd03a6 0x7b4099835718da 0x12bc1af818b0fa2) (w 0x2343fe81190bf2 0x204c04a87a3014e 0xa400180050022 0x2f445640058f5e)) (q (w 0x18dc0dd81fb0c16 0x207427a864b054e 0x1440081cd102a 0xc40985031022) (w 0xb4c00640119036 0x4340a0810b076e 0xe143e2846100f6 0x13d40c284ed06e6))) (q (q (w 0x1c0c3f981dd0b32 0x1fcc2fc8565102e 0x440e688150e06 0x20740018813000a) (w 0x1e5c58f890c8023 0x144098503113e 0x5a008c0030022 0x207200bc1e1015a)) (q (w 0x15a40e640118022 0x140c40840118022 0x4400188130053 0x158440e40119036) (w 0x204c28188110022 0x40405240118006 0x2e2023c461001a 0x1ee07680b7022e))))) (q (q (q (q (w 0x2edc00a80cd1309 0x5622d82ef023e 0x11e230807b008d 0x15942618079102d) (w 0x11c3e281c50ea6 0x2ccc3bf80150fe6 0x219c4bc88b910f2 0x1db43b8869b0cea)) (q (w 0x200425a87730ed6 0x73440a85990c1a 0x56008805f000a 0x64023c6591881) (w 0x73403cc39f0c3e 0x16440d80150022 0x5e07c8016802b 0x206203dc0a30f2d))) (q (q (w 0x44000807b00f2 0x1b0a00ac81b002a 0x2e7440040798caa 0x64417408d802a) (w 0x2fe400880010006 0x12a40038011011a 0x643d04007802a 0x1c43c940958002)) (q (w 0x2340038023012a 0x1e00a8011000a 0x1e8a038cb9d1019 0x8e038802317f2) (w 0x12a401188f30ff9 0x5400380031062 0x2042003c011000a 0x17c40c88150036)))) (q (q (q (w 0x5600380110002 0x19440a401b80f6 0x19d405980248047 0x1dfc3b2806d0d5a) (w 0xb0442481df020e 0x120437687230cce 0x1f1406180cf01c6 0x30f411e80430082)) (q (w 0x114c1b0832305de 0x205c3cb8047099e 0x1c30f80011022 0x2054008801b073e) (w 0x73400180151026 0x434581cd0aca 0x122c1ff8488802b 0x5600a881a8037))) (q (q (w 0xd400f80090f8d 0x19540038011000a 0x16c4018569002a 0x260038001104a) (w 0x1fca00fc655003d 0x1e400f83731926 0x1402f807b1002 0x1602c8009002a)) (q (w 0x72003c0071021 0xc438e84cb09b2 0x1c0e684530c1a 0x1e02f8011000a) (w 0x144400c869d0fe5 0x540028007039a 0x23a002c81b0022 0x1e0348075031e)))))) (q (q (q (q (q (w 0x217c0bd816d16b9 0x4601580048013 0x6ac031806b024d 0x119a00ac11701de) (w 0x1b7c37089af0ee6 0x1fcc02f80111682 0x4dc00eca7b0033 0x3c09d401f800a)) (q (w 0x3ec19b86670bd6 0xeac60180ca801f 0x1ca44d786f50ee2 0x31c4c288a9091e) (w 0x13c306803d01ae 0xde41b0811509a6 0x47400740258042 0x16bc012810d0226))) (q (q (w 0x1400c81cd0bf2 0x4400f802106e6 0x7c5f4881100be 0x7432888150022) (w 0x40c003400f800a 0x8c230801515d6 0x6ec040804b0112 0x440a58003001e)) (q (w 0x1400e86510c8e 0x1d3a003c0190bf2 0x3e002857d0c8e 0x1fc016805300ad) (w 0x560ee835f00aa 0x3e40b800f0f5d 0xfa4104859f061d 0x302c33386c7130a)))) (q (q (q (w 0x4741c1837909a6 0x45402780530226 0x20741b080250042 0x159c007401d83ba) (w 0x1c0088015039a 0x142d7801d00be 0x4402f81cd000e 0x642fc8005004e)) (q (w 0xda43328712801f 0x153c1fb843f06b6 0x22d40ed85a10b3e 0x133c05d860d131a) (w 0x140c22980db01a2 0x4001880b1006 0x16bc04d805f001e 0x3c4084015800a))) (q (q (w 0x16bc0ee8077001f 0x17c00a8007000a 0x1bc16f83f0802b 0x205c328809d0892) (w 0x20543d787c50efe 0xf5422240198002 0x159c00c401d8b3e 0x3943aa8015000a)) (q (w 0xd8438d84c301ea 0x440e6800701b6 0x3c22985030c1a 0x18f4304400780be) (w 0x1eaa007c6030bc2 0x18340094015802e 0x2072009c8d106c2 0x4a00bc00518f2))))) (q (q (q (q (w 0x5c00886070bc6 0x52009c007113e 0x18345a987c10f66 0x5c00987970cd6) (w 0x2044003889f0022 0x5600387968027 0x293c31b84f50f6d 0x218430586eb129a)) (q (w 0xbbc1bf895f1306 0x143238013046e 0x4c00881cd0ace 0xfc3f94017903a) (w 0x1400b80150c8e 0x645a987fe8033 0xba00bc015002e 0x187c0088bf50002))) (q (q (w 0x6405880148033 0x4e4088013002e 0x1c40a8c870f2d 0x55a009c013000a) (w 0xf042ba81b913d2 0x1c8c00d40178a06 0x205c020815d0076 0x1d1c0e6836108a6)) (q (w 0x133c02180e3019e 0xc00388130a06 0x1e40a80110026 0x10c0ef84810e29) (w 0x7406883d90fce 0x114c2d7860d0122 0x5c2818361099e 0x1c00288150022)))) (q (q (q (w 0x73400188130026 0x1464380148007 0x227430340038006 0x23bc235808b02ca) (w 0x190402c40058006 0x1e3cb881d000a 0x46a007c647001d 0x6b440040118006)) (q (w 0x16643f98703006e 0x206c40c88150f5e 0x3c09280110002 0x158451d8813000e) (w 0x2062003c003103a 0x3c02c40138e0a 0x1e5a003c81d000e 0x3fc3034005800a))) (q (q (w 0x204a007c0030116 0x400940159476 0x160028015002f 0x2f2c3cb8c4b03cd) (w 0x30e43fc4019846e 0x643d0878703ea 0x423581850072 0x1dcc370854706fe)) (q (w 0x1eba00cc00311a2 0x205200cc019047e 0x1400b80191482 0x227a00bc015000e) (w 0x423580170026 0x1640024015802a 0x3a002c7f3002a 0x1a2c001808b02a2))))))) (q (q (q (q (q (q (w 0x1600280010056 0x112007c00304e5 0x3141b98ac3021a 0x1bdc3d788af09ae) (w 0x19c30f860d001e 0x1c0028a3b1026 0x1a2c2d7804d0006 0x1e00280110002)) (q (w 0x1c00285f9004d 0x16002801100b2 0x1e28184cf0251 0x2e6a008c0051021) (w 0x22fa00ac8bf015e 0xc045800502ea 0xd9405f8abc802f 0x5200dc1dd1356))) (q (q (w 0x1c03d40158006 0xa244098011000f 0x207200ec7970fe6 0x6a00fc0050816) (w 0xa1c616401b899e 0x244ee83890eb6 0xc08f860d1052 0xe0c17c85dc8013)) (q (w 0x32463083650a9a 0x454048834916ea 0x114c0ee860d012e 0x183400a40218006) (w 0xc00884cf0116 0x7c02680110036 0x5640d87f3003a 0x73400a8569002d)))) (q (q (q (w 0x6e001805c802b 0xe200ec0030261 0xc039401f8006 0x9600180868047) (w 0x262013c0030089 0xc050402b8006 0xbe00180c0805b 0x37a018c00301a9)) (q (w 0xc07940358006 0xee00181208073 0x4fa01ec0030221 0xc3e1403f8006) (w 0x10e00188508083 0x23ba022c0030125 0xc0a340478006 0x13e001808a8097))) (q (q (w 0x19a029c0030105 0xc07040558006 0x5464388148007 0xec30140578f2e) (w 0x5440a403b8ca2 0x15e02b881a802b 0xcb202cc6010029 0xea02dc11f170a)) (q (w 0x5600a804f000a 0x2044409823700b5 0x20641bf8057000a 0x13402c80150002) (w 0x56061801c800b 0x163f980051035 0x1201dc0450f2d 0x16000801709ba))))) (q (q (q (q (w 0x1e8a022c4a511e5 0x142ff86bb16be 0x2d7c054879c809f 0x13c40e80050022) (w 0xd601a8c54809f 0x9c5af80050f1a 0x13e002804f0156 0x206c00285ff0169)) (q (w 0x15455d881480af 0x1402b804f0022 0x183446b4059802e 0x133c2bd88370b3e) (w 0x16c59b881480b7 0x1bcc34b88b9021e 0x1641c28be70dde 0x4400280550086))) (q (q (w 0x13e02b8017009e 0x140a18035004d 0x14022804f0f8a 0x14021801709ba) (w 0x5404b40279026 0xd60028015804a 0x2052022c4cf0041 0x1543018651006a)) (q (w 0x9c00880050bf2 0x1400b80430d16 0x9e021868a8023 0x5a008c0111001) (w 0x14008877d004e 0x8c029801a800b 0x5e00288168023 0x3601e802b0019)))) (q (q (q (w 0x6e1bf84cf0691 0x2024411884103ba 0x6c40e4023800a 0x6e2d78033009a) (w 0x16bc00d81dd0099 0x6e09185f70c0e 0x1fca001c0030019 0x72001c0030036)) (q (w 0x5f41b980310096 0x204a006c0250c1a 0x1ecc3d740038006 0x13400ec60d0037) (w 0xe00185af103a 0x2cb4024800b1059 0x205400280030cb2 0x42fb81868007))) (q (q (w 0xe0018813002e 0x6d2005c1b3102d 0xc04d8017800a 0x2e002800a8007) (w 0xc01680011775 0x45de80050512 0xe40980050006 0x31e2007c00f0fe5)) (q (w 0x18440e881b113e 0x2002013c003090e 0xc19180010026 0x2c5c0b84027804e) (w 0x23ca015c81d0c8e 0x204401587fd17aa 0x20042fc80128057 0xc000881d0d76)))))) (q (q (q (q (w 0x184013802b1036 0x69a013c003090e 0x7e0028011003e 0xae26b80410f15) (w 0x219c01f8b0b0f15 0xac00888d10ed6 0x181c2f185e5003e 0x14cc3cf4011800a)) (q (w 0xc4688011095a 0x14c0d34011800a 0x11c27f80390bc6 0x140088795095a) (w 0x167c5b44011804e 0x45401b817706da 0x1eb4578886d09ae 0x202408f860d00fa))) (q (q (w 0x4200fc00517f2 0x4601380030502 0xae00180071021 0x1b2c3fc83250011) (w 0x114c42981850e46 0x200c042852d003e 0x47c5fc80231016 0xac306861f0006)) (q (w 0x2601380010022 0x2004306800f0035 0x6a007c009004e 0x18343f98055001a) (w 0x46408800d899e 0x6a4010401b80f6 0x7e30f87f50ff6 0x1441e80451045)))) (q (q (q (w 0x445d487f08043 0xc243801b0296 0x260138009001e 0x207440d86410f2d) (w 0xc1918012801f 0x207406e881a8023 0x2004000800f0022 0xc44f8018801f)) (q (w 0x2c43cb401188d6 0x4600780090022 0x72009cbf90fe5 0x440098025005e) (w 0x2424b800f0006 0x67a002c0050002 0x77400f8021002a 0x3e000800317f2))) (q (q (w 0x3c40880070019 0x1400480030052 0x205400b809b009a 0x1640986010007) (w 0xc00284051061 0xa003c1f9000b 0x1c40c40098076 0x12a440880010fe6)) (w 0x243288a7b0c12 0x134001800500a2 0x800b1036 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h47 h52 h58 h59 h60 h63 h64 h92 h94 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2693003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4067 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,Z823,(R u37 Z1915 37),(R u124 (R (R Z3099 u116 116) u122 122) 124)⟩,⟨(R Z296 u69 69),(R u21 Z1078 21),(R Z2167 u122 122),Z3384⟩,⟨Z502,(R u121 Z1274 121),Z2409,Z3644⟩,⟨(R Z669 u69 69),Z1561,Z2792,Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4115,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,(R u37 Z1970 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z396,(R u21 Z1144 21),Z2222,Z3446⟩,⟨Z528,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2474,Z3716⟩,⟨Z751,Z1609,(R u63 Z2824 63),Z3933⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z962 u17 17),Z2046,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨Z455,Z1197,Z2325,Z3519⟩,⟨Z555,(R u21 Z1449 21),(R (R Z2591 u116 116) u122 122),Z3820⟩,⟨Z781,Z1729,(R Z2883 u64 64),Z3965⟩⟩,⟨⟨Z172,Z1001,(R u121 Z2100 121),Z3321⟩,⟨Z478,Z1225,Z2356,Z3579⟩,⟨Z604,Z1513,(R Z2645 u116 116),Z3876⟩,⟨Z804,(R (R Z1813 u97 97) u100 100),(R u121 Z2936 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R u101 Z1935 101),(R u124 (R (R (R Z3104 u92 92) u116 116) u122 122) 124)⟩,⟨(R Z324 u5 5),(R u21 Z1086 21),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3417⟩,⟨Z506,Z1288,Z2417,Z3663⟩,⟨Z694,(R u63 Z1571 63),Z2797,Z3914⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z929,(R u101 Z1988 101),(R Z3183 u58 58)⟩,⟨Z403,(R u85 Z1159 85),(R u124 Z2261 124),Z3460⟩,⟨Z533,(R (R Z1364 u28 28) u59 59),Z2486,Z3724⟩,⟨Z761,(R (R Z1631 u28 28) u64 64),Z2851,Z3944⟩⟩,⟨⟨(R u65 Z118 65),Z971,Z2057,(R u124 Z3302 124)⟩,⟨Z463,Z1202,Z2333,Z3525⟩,⟨Z564,(R u85 Z1484 85),(R u52 Z2601 52),Z3829⟩,⟨Z786,Z1757,Z2894,Z3971⟩⟩,⟨⟨Z179,(R (R Z1039 u92 92) u116 116),(R Z2112 u97 97),Z3326⟩,⟨Z486,Z1230,Z2365,Z3613⟩,⟨(R Z616 u92 92),Z1518,(R u52 Z2654 52),Z3881⟩,⟨Z808,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2940 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4103 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z901,(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨Z343,(R u85 Z1108 85),Z2198,Z3430⟩,⟨Z515,(R (R Z1311 u28 28) u58 58),Z2435,Z3670⟩,⟨(R Z720 u94 94),Z1584,(R Z2802 u117 117),Z3923⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R u101 Z1998 101),Z3198⟩,⟨(R u1 Z421 1),(R u85 Z1170 85),(R Z2271 u100 100),Z3495⟩,⟨Z543,Z1381,Z2541,Z3758⟩,⟨Z772,Z1652,(R u52 Z2860 52),Z3950⟩⟩,⟨⟨(R u65 Z129 65),(R Z983 u81 81),Z2064,(R u124 Z3307 124)⟩,⟨Z470,Z1217,Z2342,Z3564⟩,⟨Z570,(R u85 Z1493 85),Z2632,Z3840⟩,⟨Z790,(R (R Z1761 u97 97) u100 100),(R Z2908 u116 116),Z3977⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1050 21),(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨Z492,(R u57 Z1242 57),Z2372,Z3617⟩,⟨(R Z643 u5 5),Z1525,Z2767,Z3885⟩,⟨Z812,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2944 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4107 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,Z1958,(R u121 Z3137 121)⟩,⟨Z384,(R u21 Z1131 21),Z2205,Z3437⟩,⟨Z519,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2459 u47 47) u64 64),Z3708⟩,⟨Z724,Z1596,(R u63 Z2811 63),Z3929⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4137,(R u1 Z92 1),(R u1 Z92 1)⟩,Z953,Z2019,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u65 Z441 65),Z1190,(R u101 Z2316 101),Z3509⟩,⟨Z548,(R Z1391 u92 92),Z2560,Z3762⟩,⟨Z776,(R Z1656 u94 94),Z2869,Z3954⟩⟩,⟨⟨Z149,Z990,(R u57 Z2076 57),(R Z3314 u127 127)⟩,⟨Z474,Z1221,Z2346,Z3572⟩,⟨(R (R Z590 u28 28) u44 44),Z1504,(R Z2641 u116 116),Z3868⟩,⟨Z794,Z1785,(R u57 Z2925 57),Z4024⟩⟩,⟨⟨Z287,(R u85 Z1066 85),Z2156,Z3342⟩,⟨Z498,(R Z1256 u17 17),Z2376,Z3632⟩,⟨Z648,(R u63 Z1557 63),(R Z2776 u53 53),Z3897⟩,⟨Z816,(R u37 Z1910 37),(R u124 (R u121 Z3029 121) 124),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4068,(R u1 Z5 1),(R u1 Z5 1)⟩,Z826,(R u101 Z1932 101),(R u124 (R (R (R Z3100 u92 92) u116 116) u122 122) 124)⟩,⟨(R Z298 u69 69),(R u21 Z1080 21),(R Z2168 u122 122),Z3388⟩,⟨Z503,(R u121 Z1277 121),Z2412,Z3645⟩,⟨(R Z670 u69 69),(R u63 Z1562 63),Z2793,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z400,Z1154,(R u124 Z2252 124),Z3449⟩,⟨Z530,Z1341,Z2480,Z3718⟩,⟨Z756,(R Z1627 u28 28),(R Z2829 u53 53),Z3936⟩⟩,⟨⟨⟨Z113,Z4150,Z113,Z113⟩,Z967,Z2047,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨Z459,Z1199,Z2329,Z3521⟩,⟨Z557,(R u21 Z1458 21),(R (R Z2593 u116 116) u122 122),Z3823⟩,⟨Z783,Z1732,Z2887,Z3966⟩⟩,⟨⟨Z173,(R Z1010 u28 28),(R u121 Z2102 121),Z3322⟩,⟨Z479,Z1226,Z2359,Z3598⟩,⟨Z606,Z1514,Z2646,Z3878⟩,⟨Z805,(R (R Z1814 u97 97) u100 100),(R u121 Z2937 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,(R u101 Z1936 101),Z3105⟩,⟨Z331,(R u85 Z1103 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3424⟩,⟨Z507,Z1294,Z2421,Z3665⟩,⟨Z697,(R u63 Z1572 63),Z2798,Z3918⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z930 u81 81),(R u101 Z1995 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z404,(R u85 Z1166 85),Z2262,Z3467⟩,⟨Z538,(R (R Z1365 u28 28) u59 59),Z2487,Z3742⟩,⟨Z762,(R (R Z1632 u28 28) u64 64),(R (R Z2856 u117 117) u127 127),Z3945⟩⟩,⟨⟨(R u65 Z126 65),Z972,(R Z2058 u100 100),(R u124 Z3303 124)⟩,⟨Z465,Z1213,Z2335,Z3540⟩,⟨Z565,(R u85 Z1487 85),(R u52 Z2604 52),Z3830⟩,⟨Z787,Z1758,Z2900,Z3972⟩⟩,⟨⟨Z181,(R (R Z1040 u92 92) u116 116),Z2117,Z3327⟩,⟨Z488,Z1232,Z2366,Z3614⟩,⟨(R Z617 u92 92),Z1519,(R u52 Z2660 52),Z3882⟩,⟨Z809,(R u101 Z1889 101),(R u121 Z2941 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4104 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z903,(R u101 Z1940 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z346,(R u85 Z1109 85),Z2200,Z3432⟩,⟨Z516,(R (R Z1312 u28 28) u58 58),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3689⟩,⟨(R Z721 u94 94),Z1585,(R Z2803 u117 117),Z3924⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z941,(R u101 Z2000 101),(R Z3205 u122 122)⟩,⟨Z429,(R u85 Z1171 85),Z2276,Z3500⟩,⟨Z544,(R Z1388 u92 92),(R u52 Z2553 52),Z3759⟩,⟨Z773,(R (R Z1653 u92 92) u94 94),Z2862,Z3951⟩⟩,⟨⟨(R u65 Z130 65),(R Z985 u81 81),(R u57 Z2067 57),(R u124 Z3308 124)⟩,⟨Z471,Z1218,Z2343,Z3566⟩,⟨Z576,(R Z1496 u94 94),Z2633,Z3854⟩,⟨Z791,Z1765,(R Z2910 u116 116),Z4018⟩⟩,⟨⟨(R Z270 u5 5),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2141 u44 44) u58 58),Z3337⟩,⟨Z495,(R u57 Z1245 57),Z2373,Z3618⟩,⟨(R Z644 u5 5),Z1553,Z2768,Z3886⟩,⟨Z813,Z1905,(R (R u121 Z2945 121) u122 122),(R (R Z4053 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4110 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R u37 Z1959 37),(R u121 Z3138 121)⟩,⟨Z387,(R u21 Z1140 21),Z2217,Z3439⟩,⟨Z520,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3710⟩,⟨(R Z747 u47 47),(R Z1601 u127 127),(R u63 Z2814 63),Z3930⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4139,(R u1 Z99 1),(R u1 Z99 1)⟩,Z954,Z2025,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u65 Z443 65),Z1191,(R u101 Z2317 101),Z3510⟩,⟨Z550,(R Z1392 u92 92),Z2586,Z3763⟩,⟨Z777,(R Z1657 u92 92),(R u52 Z2871 52),Z3957⟩⟩,⟨⟨Z155,Z992,(R u57 Z2080 57),Z3317⟩,⟨Z475,Z1222,Z2348,Z3574⟩,⟨(R (R Z591 u28 28) u44 44),Z1507,(R Z2642 u116 116),Z3873⟩,⟨Z795,(R (R Z1788 u33 33) u36 36),(R u57 Z2928 57),Z4025⟩⟩,⟨⟨Z288,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2158,Z3351⟩,⟨Z499,(R u121 Z1265 121),Z2377,Z3633⟩,⟨Z650,Z1558,(R Z2778 u53 53),Z3900⟩,⟨Z817,(R u37 Z1911 37),(R u121 Z3039 121),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4069,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z829,(R u101 Z1933 101),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨Z300,(R u21 Z1081 21),(R Z2169 u122 122),Z3403⟩,⟨Z504,(R u121 Z1280 121),Z2413,Z3651⟩,⟨Z671,(R u63 Z1563 63),Z2794,Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4117,(R u65 Z65 65),(R u65 Z65 65)⟩,Z927,(R u101 Z1986 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z401,(R u85 Z1156 85),(R u124 Z2255 124),Z3452⟩,⟨Z531,Z1352,Z2484,Z3719⟩,⟨Z758,(R (R Z1628 u28 28) u64 64),Z2838,Z3938⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,Z969,Z2052,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨Z460,Z1200,Z2330,Z3522⟩,⟨Z558,(R u21 Z1461 21),Z2594,Z3824⟩,⟨Z784,(R (R Z1735 u33 33) u36 36),Z2888,(R (R Z3969 u36 36) u100 100)⟩⟩,⟨⟨Z175,(R (R Z1037 u92 92) u116 116),(R u121 Z2106 121),Z3323⟩,⟨Z480,Z1227,Z2361,Z3602⟩,⟨(R Z612 u92 92),Z1515,(R u52 Z2648 52),Z3879⟩,⟨Z806,(R u37 Z1873 37),(R u121 Z2938 121),(R (R Z4038 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4075,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z898,(R u101 Z1937 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z334,(R u85 Z1105 85),(R (R Z2194 u44 44) u59 59),Z3427⟩,⟨Z512,Z1305,Z2426,Z3666⟩,⟨(R Z718 u94 94),Z1580,Z2799,Z3919⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z932 u81 81),(R u101 Z1996 101),Z3186⟩,⟨Z405,(R u85 Z1167 85),(R u124 Z2265 124),Z3488⟩,⟨Z539,(R (R Z1366 u28 28) u59 59),(R u57 Z2490 57),Z3746⟩,⟨Z770,Z1641,(R (R Z2858 u117 117) u127 127),Z3946⟩⟩,⟨⟨(R u65 Z127 65),Z980,(R Z2062 u100 100),Z3305⟩,⟨Z466,Z1214,Z2340,Z3557⟩,⟨Z566,(R u85 Z1488 85),Z2606,Z3833⟩,⟨Z788,(R (R Z1759 u97 97) u100 100),(R Z2906 u116 116),Z3973⟩⟩,⟨⟨Z184,(R (R Z1041 u92 92) u116 116),Z2135,Z3328⟩,⟨Z489,Z1235,Z2368,Z3615⟩,⟨Z618,Z1520,Z2753,Z3883⟩,⟨Z810,(R u101 Z1891 101),(R u121 Z2942 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4105 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z906 u17 17),(R u101 Z1941 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z349 u69 69),(R Z1128 u94 94),Z2201,Z3433⟩,⟨Z517,(R Z1313 u58 58),(R (R Z2457 u44 44) u47 47),Z3691⟩,⟨(R Z722 u94 94),Z1587,(R Z2804 u117 117),Z3925⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4133,(R u1 Z90 1),(R u1 Z90 1)⟩,Z944,Z2009,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u65 Z434 65),Z1182,(R u37 Z2296 37),Z3505⟩,⟨Z545,(R Z1389 u92 92),(R u52 Z2554 52),Z3760⟩,⟨Z774,(R (R Z1654 u92 92) u94 94),Z2863,Z3952⟩⟩,⟨⟨Z139,(R Z988 u81 81),(R u57 Z2070 57),(R u124 Z3309 124)⟩,⟨Z472,Z1219,Z2344,Z3569⟩,⟨(R (R Z588 u28 28) u44 44),Z1501,Z2636,Z3861⟩,⟨Z792,Z1782,(R Z2911 u116 116),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨Z284,(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),Z3339⟩,⟨Z496,(R u57 Z1248 57),Z2374,Z3619⟩,⟨Z645,Z1554,Z2770,Z3895⟩,⟨Z814,(R u37 Z1907 37),(R u124 (R u121 Z3027 121) 124),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4112 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,(R u37 Z1961 37),(R (R Z3155 u117 117) u127 127)⟩,⟨Z389,(R u21 Z1142 21),Z2219,Z3441⟩,⟨Z521,(R (R Z1338 u92 92) u122 122),(R (R Z2461 u44 44) u64 64),Z3713⟩,⟨(R Z748 u47 47),(R Z1603 u127 127),(R u63 Z2815 63),Z3931⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4141,(R u1 Z100 1),(R u1 Z100 1)⟩,Z956,Z2031,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨(R u65 Z449 65),Z1193,(R u101 Z2320 101),Z3514⟩,⟨Z551,Z1393,(R (R Z2588 u116 116) u122 122),Z3764⟩,⟨Z778,(R (R Z1658 u92 92) u94 94),(R u52 Z2872 52),Z3959⟩⟩,⟨⟨Z158,Z995,(R u121 Z2093 121),Z3318⟩,⟨Z476,Z1223,Z2353,Z3575⟩,⟨Z598,Z1511,(R Z2643 u116 116),Z3874⟩,⟨Z796,Z1808,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4026⟩⟩,⟨⟨Z289,Z1076,(R Z2164 u122 122),Z3357⟩,⟨Z500,(R u121 Z1268 121),Z2378,Z3635⟩,⟨Z651,Z1559,Z2790,Z3903⟩,⟨Z819,(R u37 Z1912 37),(R u121 Z3040 121),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,(R u101 Z1934 101),(R u124 (R (R (R Z3102 u92 92) u116 116) u122 122) 124)⟩,⟨(R Z323 u5 5),(R u21 Z1085 21),Z2170,Z3412⟩,⟨Z505,(R Z1282 u81 81),Z2415,Z3661⟩,⟨Z678,(R u63 Z1566 63),Z2796,Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R u101 Z1987 101),(R Z3182 u64 64)⟩,⟨Z402,(R u85 Z1157 85),(R u124 Z2259 124),Z3456⟩,⟨Z532,(R (R Z1363 u28 28) u59 59),Z2485,Z3722⟩,⟨Z760,(R (R Z1629 u28 28) u64 64),Z2839,Z3940⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,Z2053,(R u124 Z3301 124)⟩,⟨Z462,Z1201,Z2332,Z3524⟩,⟨Z560,(R u21 Z1467 21),(R u52 Z2600 52),Z3825⟩,⟨Z785,Z1755,Z2893,Z3970⟩⟩,⟨⟨Z178,(R Z1038 u116 116),(R u121 Z2109 121),Z3325⟩,⟨Z484,Z1228,Z2362,Z3603⟩,⟨(R Z614 u92 92),Z1516,(R u52 Z2651 52),Z3880⟩,⟨Z807,(R u37 Z1875 37),(R u121 Z2939 121),Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,Z900,(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨Z335,(R u85 Z1106 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3428⟩,⟨Z513,(R (R Z1310 u28 28) u58 58),(R Z2429 u127 127),Z3668⟩,⟨Z719,Z1582,(R Z2800 u117 117),Z3922⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z934 u81 81),(R u101 Z1997 101),Z3187⟩,⟨(R u1 Z408 1),(R u85 Z1168 85),(R u124 Z2268 124),Z3491⟩,⟨Z541,Z1378,(R u121 Z2516 121),Z3756⟩,⟨Z771,Z1642,Z2859,(R (R Z3949 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z128 65),Z982,(R Z2063 u100 100),Z3306⟩,⟨Z469,Z1216,Z2341,Z3563⟩,⟨Z567,(R u85 Z1490 85),Z2613,Z3835⟩,⟨Z789,(R (R Z1760 u97 97) u100 100),(R Z2907 u116 116),Z3974⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨Z491,(R u57 Z1239 57),Z2371,Z3616⟩,⟨(R Z642 u5 5),Z1521,Z2764,Z3884⟩,⟨Z811,(R u101 Z1895 101),(R u121 Z2943 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4106 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z920,Z1957,(R u57 Z3124 57)⟩,⟨(R Z352 u69 69),(R u21 Z1130 21),Z2203,Z3434⟩,⟨Z518,(R (R Z1314 u28 28) u58 58),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3707⟩,⟨(R Z723 u94 94),Z1591,Z2806,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,Z945,Z2011,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u65 Z437 65),Z1187,(R u101 Z2311 101),Z3508⟩,⟨Z546,(R Z1390 u92 92),(R u52 Z2557 52),Z3761⟩,⟨Z775,(R (R Z1655 u92 92) u94 94),(R u52 Z2865 52),Z3953⟩⟩,⟨⟨Z141,Z989,(R u57 Z2074 57),Z3310⟩,⟨Z473,Z1220,Z2345,Z3570⟩,⟨(R (R Z589 u28 28) u44 44),Z1503,Z2639,Z3866⟩,⟨Z793,Z1783,(R u57 Z2924 57),Z4023⟩⟩,⟨⟨Z285,(R u85 Z1062 85),Z2154,Z3341⟩,⟨Z497,(R u57 Z1251 57),Z2375,Z3620⟩,⟨Z647,Z1556,Z2771,Z3896⟩,⟨Z815,(R u37 Z1908 37),(R u124 (R u121 Z3028 121) 124),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,(R u37 Z1962 37),Z3158⟩,⟨Z391,(R u21 Z1143 21),Z2220,Z3445⟩,⟨Z522,(R (R Z1339 u94 94) u122 122),Z2473,Z3715⟩,⟨(R Z749 u47 47),Z1606,(R u63 Z2823 63),Z3932⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z959 u17 17),(R Z2034 u36 36),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u65 Z450 65),Z1196,(R u101 Z2322 101),Z3517⟩,⟨Z554,Z1447,(R (R Z2589 u116 116) u122 122),Z3810⟩,⟨Z780,Z1712,(R u52 Z2878 52),Z3963⟩⟩,⟨⟨(R Z164 u36 36),(R u52 Z996 52),(R u121 Z2096 121),Z3319⟩,⟨Z477,Z1224,Z2354,Z3578⟩,⟨Z600,Z1512,(R Z2644 u116 116),Z3875⟩,⟨Z797,Z1811,(R u121 Z2935 121),Z4030⟩⟩,⟨⟨Z290,(R u21 Z1077 21),(R Z2166 u122 122),Z3375⟩,⟨Z501,(R u121 Z1271 121),Z2379,Z3641⟩,⟨Z656,(R u63 Z1560 63),Z2791,(R (R Z3906 u36 36) u100 100)⟩,⟨Z822,(R u37 Z1913 37),(R u121 Z3041 121),Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
