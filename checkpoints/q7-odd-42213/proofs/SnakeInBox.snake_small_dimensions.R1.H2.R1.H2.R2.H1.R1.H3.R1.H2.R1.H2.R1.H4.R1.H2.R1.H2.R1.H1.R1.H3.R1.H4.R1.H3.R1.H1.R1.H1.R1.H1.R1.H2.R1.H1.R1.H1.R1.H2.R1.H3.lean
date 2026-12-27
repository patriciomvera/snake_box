import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2751260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 57349) (lf 57349)) (node (lf 725166411895472272) (lf 15033417824) (lf 725166411895472272) (lf 725166411895472272)) (lf 125907840344261) (lf 59930162274341)) (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (lf 483375) (lf 14027432133) (lf 130307497500845)) (node (node (lf 46730922074131) (lf 116558836432926) (lf 46730922074131) (lf 46730922074131)) (lf 7583703057) (lf 14698586323) (lf 141304224653501)) (node (node (lf 10404369013426501148690) (lf 15772057652) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16845889723) (lf 123709890977949) (lf 3522847))) (node (node (node (lf 872488965) (lf 3211615) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 16643981419) (lf 29140078338053) (lf 29140078338053)) (lf 56629748359175) (lf 1071983720075411622)) (node (node (lf 7379454317793767399556) (lf 131951059927056) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4094042157) (lf 6375989319) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 1597603) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 117112082825364) (lf 141303889133792)) (node (node (lf 10478164980977407000588) (lf 15436636262) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 68723570810909) (lf 9298167940976811278492) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (lf 8412526037914533249156) (lf 1477224663142154248) (lf 16712081609)) (node (node (lf 87420906365063) (lf 125354526933016) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 53331750412361) (lf 17248952497)) (node (node (lf 7822230218758660702340) (lf 16107044899) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846777897163571348) (lf 1558297154291458074) (lf 3293449)) (node (node (lf 121508719730829) (lf 13422649416) (lf 121508719730829) (lf 121508719730829)) (lf 8523341871) (lf 123710025195735) (lf 3277119))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (lf 26940786663433) (lf 1679555) (lf 68727060930661)) (node (node (lf 7674566190327676371080) (lf 116558702215196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 114912858284177) (lf 3080313)) (node (node (lf 88520954912905) (lf 126455112319016) (lf 88520954912905) (lf 88520954912905)) (lf 16711622809) (lf 53332555767885) (lf 3162391)) (node (node (lf 122608365592719) (lf 123159664394326) (lf 122608365592719) (lf 122608365592719)) (lf 1614019) (lf 193520556802128) (lf 3293511)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 303139) (lf 131956697071716) (lf 303139) (lf 303139)) (lf 125908377247941) (lf 1603340847750348836)) (node (node (lf 84122371432581) (lf 85771570872336) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 14832738501) (lf 1957999)) (node (node (lf 29139004497941) (lf 126454441230366) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 14698569875) (lf 1153060609606779068)) (node (node (lf 102814874558611) (lf 12080627764) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 123709890928845) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 1032299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 127008023060679) (lf 15504023721)) (node (node (lf 86321394720901) (lf 85772107743256) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 7449731087) (lf 1076488969238724782)) (node (node (lf 86321931657349) (lf 14228414548) (lf 86321931657349) (lf 86321931657349)) (lf 169328817643556) (lf 52232641372183) (lf 3227907)) (node (node (lf 121506840682651) (lf 16107724912) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021021) (lf 53332690034719) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 14027399367) (lf 1117024664420122792)) (node (node (lf 113810124972175) (lf 131951596797976) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 53331750412305) (lf 2056371)) (node (node (lf 17044108140551) (lf 16912449571) (lf 17044108140551) (lf 17044108140551)) (lf 12819308711) (lf 14967070931) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819226783) (lf 123710025097375) (lf 3440961))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 1333088032240467976) (lf 1794243) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 123709085556937) (lf 16980598971)) (node (node (lf 87971199090824) (lf 136350717116456) (lf 87971199090824) (lf 87971199090824)) (lf 136901614182553) (lf 53332555702301) (lf 3375385)) (node (node (lf 999903581619609742) (lf 15772336214) (lf 999903581619609742) (lf 999903581619609742)) (lf 1613893) (lf 141302345490593) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 15435915366) (lf 1466531) (lf 1466531)) (lf 7822338331541218279556) (lf 1062975421309026468)) (node (node (lf 110511187370117) (lf 98965710602256) (lf 110511187370117) (lf 110511187370117)) (lf 1433763) (lf 14832738445) (lf 69826572574799)) (node (node (lf 46732801155093) (lf 138549069316126) (lf 46732801155093) (lf 46732801155093)) (lf 797232803100295312) (lf 186923151433796) (lf 1720444884026638398)) (node (node (lf 981886983818403986) (lf 14228676692) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 123709890863261) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 16107159664) (lf 99517145063557) (lf 99517145063557)) (lf 118211393151111) (lf 16711999689)) (node (node (lf 112710479126669) (lf 92369177608216) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 14966972615) (lf 1657386792662171728)) (node (node (lf 117108257235077) (lf 15033720928) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136010772) (lf 14899929298) (lf 3318163)) (node (node (lf 121506572230797) (lf 16913031292) (lf 121506572230797) (lf 121506572230797)) (lf 139100905906333) (lf 69825498701903) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (lf 11342766215) (lf 647245) (lf 1117024664285675688)) (node (node (lf 927837191354310790) (lf 86871887822876) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 53331750395921) (lf 137454121795762)) (node (node (lf 10256777031044682629126) (lf 98967321215016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12349489318) (lf 9224371956933029675162) (lf 3293455)) (node (node (lf 34636696870935) (lf 125358553464916) (lf 34636696870935) (lf 34636696870935)) (lf 175926021685296) (lf 1008928926708908190) (lf 3547567))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 6241787981) (lf 110016824868412175078228012)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (lf 3288719377) (lf 132505178579089) (lf 68726792364093)) (node (node (lf 828750302635262088) (lf 13087703092) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094124059) (lf 68725718556701) (lf 3490073)) (node (node (lf 123705863954589) (lf 14362329174) (lf 123705863954589) (lf 123705863954589)) (lf 46734143692805) (lf 1013431976714698912) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 138553901154406) (lf 55528357437477) (lf 55528357437477)) (lf 1630279) (lf 15504007335)) (node (node (lf 110512261243017) (lf 123154966773776) (lf 110512261243017) (lf 110512261243017)) (lf 1925307) (lf 5436465223) (lf 69826438094895)) (node (node (lf 83418980732527781374738436) (lf 12080021539) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550840499) (lf 1531274456545656852) (lf 141303956250849)) (node (node (lf 51129237069845) (lf 15033983072) (lf 51129237069845) (lf 51129237069845)) (lf 4094009373) (lf 139103053717661) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 8486430125394151096454) (lf 16175112393)) (node (node (lf 918828892453707908) (lf 109961363914776) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 14966972559) (lf 1657386792527724592)) (node (node (lf 117110136348821) (lf 15436374118) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 1794139) (lf 3449251)) (node (node (lf 121506840682637) (lf 117661166649416) (lf 121506840682637) (lf 121506840682637)) (lf 1564735) (lf 69825364418591) (lf 3277117))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 15503581351) (lf 745551) (lf 1958123)) (node (node (lf 10035389090457605734408) (lf 98966515908636) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11879702695) (lf 62128917192721) (lf 1040487)) (node (node (lf 153933305790484) (lf 116559507521576) (lf 153933305790484) (lf 153933305790484)) (lf 12416622745) (lf 53332555816989) (lf 3522833)) (node (node (lf 10551960982613777399822) (lf 131955623329876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 21475328048) (lf 1585320401457348688) (lf 3293509))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 7315497029) (lf 139104396091565)) (node (node (lf 945853788618653843) (lf 10940039198) (lf 945853788618653843) (lf 945853788618653843)) (lf 7583703085) (lf 132506252353681) (lf 1711436585126035516)) (node (node (lf 50029859676187) (lf 123157382692916) (lf 50029859676187) (lf 50029859676187)) (lf 12685107379) (lf 105181121517887267174711324) (lf 3326235)) (node (node (lf 88521223381137) (lf 15772418144) (lf 88521223381137) (lf 88521223381137)) (lf 97926090784102505085681668) (lf 1153045214430625952) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 1008894837821505688) (lf 126459138850916) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 112713432342661) (lf 195720318328900)) (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (lf 876591) (lf 14832771277) (lf 139104127393965)) (node (node (lf 29139004465171) (lf 117658348077086) (lf 29139004465171) (lf 29139004465171)) (lf 97318524493969) (lf 14295916691) (lf 141304224522429)) (node (node (lf 87421711769747) (lf 131953475846196) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 139103053766869) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 16644923512) (lf 55528894341157) (lf 55528894341157)) (lf 98531217821735768159698950) (lf 16175128805)) (node (node (lf 1155085) (lf 136349106503696) (lf 1155085) (lf 1155085)) (lf 3288702989) (lf 7449731143) (lf 131407143362735)) (node (node (lf 99516339626131) (lf 13422362659) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 990909030104334484) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 1925187) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 95509714816837451367415836) (lf 1826911) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 1477224663142137864) (lf 16712081577)) (node (node (lf 96216999387271) (lf 126454038577176) (lf 96216999387271) (lf 96216999387271)) (lf 15906218125) (lf 62127843434569) (lf 9445818464107209818288)) (node (node (lf 7822230220957683957892) (lf 16107462768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 828761849185206420) (lf 14967087323) (lf 3326217)) (node (node (lf 6936696433977169445004) (lf 15772221512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8523341855) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (lf 26940786647049) (lf 1794253) (lf 62129722662989)) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 132506252353743) (lf 17249018041)) (node (node (lf 101715631349909) (lf 11275165736) (lf 101715631349909) (lf 101715631349909)) (lf 101716973658265) (lf 68725987057749) (lf 3227927)) (node (node (lf 855771900802187406) (lf 125358687682646) (lf 855771900802187406) (lf 855771900802187406)) (lf 1630403) (lf 141302345490653) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 136354743648356) (lf 319523) (lf 319523)) (lf 117111747289221) (lf 15906676933)) (node (node (lf 92918464454789) (lf 86871082516496) (lf 92918464454789) (lf 92918464454789)) (lf 1417379) (lf 15906480325) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 10604077086) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 8043744303020015894674) (lf 1139548160517701820)) (node (node (lf 120407060603027) (lf 13422362691) (lf 120407060603027) (lf 120407060603027)) (lf 4094124085) (lf 139103322218709) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 1925246) (lf 99517413531813) (lf 99517413531813)) (lf 118210990497927) (lf 16712081639)) (node (node (lf 95117487743109) (lf 86871619387416) (lf 95117487743109) (lf 95117487743109)) (lf 4094009357) (lf 14027448519) (lf 1974385)) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (lf 169328817643540) (lf 1540282755446259734) (lf 3252619)) (node (node (lf 86322065875085) (lf 16643981379) (lf 86322065875085) (lf 86322065875085)) (lf 103915996946589) (lf 53332690001999) (lf 3391797))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 56627600613383) (lf 13490512009) (lf 1080990369708572840)) (node (node (lf 113810124955783) (lf 136349643374616) (lf 113810124955783) (lf 113810124955783)) (lf 4228259887) (lf 53331750395977) (lf 1859795)) (node (node (lf 47830836387863) (lf 16912769148) (lf 47830836387863) (lf 47830836387863)) (lf 12819259559) (lf 16846151899) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 13422805064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015844126878) (lf 122610245099679) (lf 3473729))) (node (node (node (lf 22541666164743) (lf 3506553) (lf 22541666164743) (lf 22541666164743)) (lf 1333091880732508168) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 1204243) (lf 10469859356) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 114912724066449) (lf 16846119099)) (node (node (lf 101165808427156) (lf 138549740404776) (lf 101165808427156) (lf 101165808427156)) (lf 1116994424494424216) (lf 68725987057693) (lf 3408153)) (node (node (lf 999903581552459918) (lf 131955757547606) (lf 999903581552459918) (lf 999903581552459918)) (lf 46734412161093) (lf 141302345474257) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 15772467302) (lf 1859747) (lf 1859747)) (lf 8412634141899923931268) (lf 1892455)) (node (node (lf 92919001391241) (lf 109960827043856) (lf 92919001391241) (lf 92919001391241)) (lf 1532079) (lf 15906480269) (lf 69826572574767)) (node (node (lf 29139004465157) (lf 10604232734) (lf 29139004465157) (lf 29139004465157)) (lf 1080961229026328744) (lf 186923151433748) (lf 141304224751857)) (node (node (lf 981886983952621714) (lf 14362001475) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094074925) (lf 139103322218653) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 138555109113976) (lf 125906229469349) (lf 125906229469349)) (lf 127007486173319) (lf 16711999657)) (node (node (lf 95118293049477) (lf 98966247473176) (lf 95118293049477) (lf 95118293049477)) (lf 12685025453) (lf 16040714439) (lf 1657386792662171696)) (node (node (lf 117110136316053) (lf 15301640227) (lf 117110136316053) (lf 117110136316053)) (lf 103915996995749) (lf 14430126278) (lf 3326211)) (node (node (lf 103914654638229) (lf 1032259) (lf 103914654638229) (lf 103914654638229)) (lf 851282596235411612) (lf 53332689936415) (lf 3522869))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1543626759) (lf 1543626759)) (lf 15503532199) (lf 630851) (lf 893035)) (node (node (lf 26939175837705) (lf 10469269532) (lf 26939175837705) (lf 26939175837705)) (lf 7449468967) (lf 62128917192777) (lf 1040505)) (node (node (lf 1253401) (lf 11274838056) (lf 1253401) (lf 1253401)) (lf 12752191654) (lf 1810525) (lf 3440913)) (node (node (lf 52231030431767) (lf 126458065109076) (lf 52231030431767) (lf 52231030431767)) (lf 21475344444) (lf 1004422578034032798) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 3391869) (lf 40133852209157) (lf 40133852209157)) (lf 11342766217) (lf 7315529805) (lf 139104396091621)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 132506252353737) (lf 208915598770268)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 4228341787) (lf 68725718491165) (lf 3522841)) (node (node (lf 88521357598865) (lf 125359358771296) (lf 88521357598865) (lf 88521357598865)) (lf 55530236715013) (lf 1153045214564941984) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (node (lf 29139809902597) (lf 15436071014) (lf 29139809902597) (lf 29139809902597)) (lf 47834058006599) (lf 16040911047)) (node (node (lf 7379454313395251101828) (lf 125353990062096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430754) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 83418980840616371454885892) (lf 12080930868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170899) (lf 117112149942421) (lf 141304157634800)) (node (node (lf 33537050976269) (lf 15301640259) (lf 33537050976269) (lf 33537050976269)) (lf 8389107757) (lf 139103053652125) (lf 3506473))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 1646665) (lf 16175112361)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (lf 11611185293) (lf 16040714383) (lf 16175177937)) (node (node (lf 117110136283269) (lf 1925155) (lf 117110136283269) (lf 117110136283269)) (lf 101716973625493) (lf 6376104027) (lf 3514795)) (node (node (lf 103914386137229) (lf 123158724870216) (lf 103914386137229) (lf 103914386137229)) (lf 4228341791) (lf 69825364353055) (lf 3326269))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (lf 15503515783) (lf 876623) (lf 1925347)) (node (node (lf 97316511015053) (lf 10469531676) (lf 97316511015053) (lf 97316511015053)) (lf 12819243183) (lf 101553901283135817486237712) (lf 1040471)) (node (node (lf 1261021641035644936) (lf 117659019165736) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711622837) (lf 68725718605909) (lf 3178773)) (node (node (lf 10551960982613777367054) (lf 136353669906516) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1597507) (lf 193520556818524) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 385069) (lf 5167947789) (lf 132507057627309)) (node (node (lf 1220629) (lf 92369580261406) (lf 1220629) (lf 1220629)) (lf 3288670225) (lf 8855446076609906966728) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 125356405981236) (lf 50031738724379) (lf 50031738724379)) (lf 12685107355) (lf 105181121531399715324264476) (lf 3490077)) (node (node (lf 123705863938201) (lf 131956428636256) (lf 123705863938201) (lf 123705863938201)) (lf 97926681079912863791333380) (lf 15504023779) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 1008894837821505680) (lf 15301697636) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 125908377215173) (lf 195720318328868)) (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (lf 876603) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 46732801122323) (lf 123155906297886) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 14698602707) (lf 1153060609606910172)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 16845856923) (lf 121510733455517) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 16912449643) (lf 55528894275589) (lf 55528894275589)) (lf 118211393167559) (lf 16711999717)) (node (node (lf 9887797121270329483268) (lf 138548129792016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315267629) (lf 5302181903) (lf 1080995317913796782)) (node (node (lf 117108525670547) (lf 13423108168) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 120960574849172) (lf 3187075)) (node (node (lf 10478164998020038557708) (lf 1597547) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 103916399665309) (lf 53332690034775) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 13490512069) (lf 16174882985)) (node (node (lf 113809185431687) (lf 10201423896) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488437388) (lf 44535523123217) (lf 2056419)) (node (node (lf 17044108140563) (lf 16643981347) (lf 17044108140563) (lf 17044108140563)) (lf 846776247694688404) (lf 16846135515) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 131954818023496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11732696719070832476190) (lf 123710025162959) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 1695939) (lf 62129722662957)) (node (node (lf 7674638256168252850316) (lf 123155772080156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 123709085573265) (lf 17181909176)) (node (node (lf 101715094446217) (lf 15771959336) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280873) (lf 53332555767837) (lf 3277079)) (node (node (lf 999887088878043278) (lf 126458199326806) (lf 999887088878043278) (lf 999887088878043278)) (lf 1728707) (lf 123710025212065) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 138553766936676) (lf 1351843) (lf 1351843)) (lf 125907840311429) (lf 15906676901)) (node (node (lf 110510650499205) (lf 9663963152) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 13758931085) (lf 62129856897103)) (node (node (lf 29138736029701) (lf 131951999451166) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 1744981) (lf 1153060608667254972)) (node (node (lf 837756402579759250) (lf 13423370312) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124061) (lf 123709890928797) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552453) (lf 136355548954736) (lf 95119098552453) (lf 95119098552453)) (lf 127007083520135) (lf 16175128777)) (node (node (lf 112709673787525) (lf 10200834072) (lf 112709673787525) (lf 112709673787525)) (lf 7315365933) (lf 14966989007) (lf 62129856946257)) (node (node (lf 117108525703317) (lf 14362632278) (lf 117108525703317) (lf 117108525703317)) (lf 169328347742228) (lf 122609976631495) (lf 3260675)) (node (node (lf 103914386186389) (lf 16644595832) (lf 103914386186389) (lf 103914386186389)) (lf 139100905971885) (lf 69825498701911) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 10847144907794593103878) (lf 13490495625) (lf 1117019166727536808)) (node (node (lf 783713206245908614) (lf 138548666662936) (lf 783713206245908614) (lf 783713206245908614)) (lf 3288719375) (lf 62127843418185) (lf 1859763)) (node (node (lf 47830433718279) (lf 1032227) (lf 47830433718279) (lf 47830433718279)) (lf 104465954128038) (lf 14967070875) (lf 3211535)) (node (node (lf 8117414157133615890572) (lf 117661971955796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228358193) (lf 122609976598687) (lf 3506497))) (node (node (node (lf 40133852209159) (lf 3539321) (lf 40133852209159) (lf 40133852209159)) (lf 1333091880732491784) (lf 1679437) (lf 68726792429613)) (node (node (lf 1543675923) (lf 15771861020) (lf 1543675923) (lf 1543675923)) (lf 3288719401) (lf 132506252353741) (lf 1135045110511911098)) (node (node (lf 101165338624136) (lf 11275321384) (lf 101165338624136) (lf 101165338624136)) (lf 1531963) (lf 68725718556749) (lf 3424537)) (node (node (lf 88521357631641) (lf 136353804124246) (lf 88521357631641) (lf 88521357631641)) (lf 55530505183301) (lf 141302345474209) (lf 3539273)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (lf 8412670170696942895236) (lf 61029808136231)) (node (node (lf 110511187435657) (lf 116557896908816) (lf 110511187435657) (lf 110511187435657)) (lf 1925295) (lf 8707854109071898083468) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 11274616867) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026328720) (lf 186922681532436) (lf 141304224751841)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 4094074909) (lf 139103053717709) (lf 3408169))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 16644030584) (lf 99517413499013) (lf 99517413499013)) (lf 127008023044231) (lf 15503794345)) (node (node (lf 112710479093893) (lf 10201096216) (lf 112710479093893) (lf 112710479093893)) (lf 11879686285) (lf 13893165199) (lf 13577312605488510795824)) (node (node (lf 99516339626117) (lf 15302156388) (lf 99516339626117) (lf 99516339626117)) (lf 99517816152213) (lf 14899929286) (lf 3350935)) (node (node (lf 121506840682645) (lf 1597566) (lf 121506840682645) (lf 121506840682645)) (lf 1135011022429913260) (lf 69825498701855) (lf 3391803))) (node (node (node (lf 2617434119) (lf 3441009) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 745549) (lf 909419)) (node (node (lf 10035244958226898321416) (lf 10940022812) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4228243471) (lf 53331750363153) (lf 991335)) (node (node (lf 13745439023113) (lf 13087604776) (lf 13745439023113) (lf 13745439023113)) (lf 12752142502) (lf 53332555817045) (lf 3457297)) (node (node (lf 10551960965571011592206) (lf 14227955796) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 175926021685296) (lf 1843297) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (lf 12416524453) (lf 5436448781) (lf 132507057823949)) (node (node (lf 12013707411) (lf 10470015004) (lf 12013707411) (lf 12013707411)) (lf 3288703017) (lf 123709085524113) (lf 208915598770236)) (node (node (lf 17044376608787) (lf 116560312827956) (lf 17044376608787) (lf 17044376608787)) (lf 1414164371881811994) (lf 105181121531399715726983196) (lf 3277083)) (node (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 55531042086981) (lf 9445746397716005126304) (lf 3260747)))) (node (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 16107044971) (lf 55528894308389) (lf 55528894308389)) (lf 56630687899719) (lf 16040911015)) (node (node (lf 7379454317793297612932) (lf 126453501706256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1417261) (lf 7449747535) (lf 110621361574202983892762670)) (node (node (lf 86321931657363) (lf 1597475) (lf 86321931657363) (lf 86321931657363)) (lf 1532083) (lf 120960574963908) (lf 141304157634784)) (node (node (lf 51131384569877) (lf 15302418532) (lf 51131384569877) (lf 51131384569877)) (lf 8389107741) (lf 9298167940976811344076) (lf 3522857))) (node (node (node (lf 10000375941) (lf 3408231) (lf 10000375941) (lf 10000375941)) (lf 8412526040113757855906) (lf 1477224663142154308) (lf 16711983305)) (node (node (lf 9961593105863934074886) (lf 117657945423896) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 8781650092566125265038) (lf 141303419347121)) (node (node (lf 6641530511650192507012) (lf 1335403) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 6241869851) (lf 3547567)) (node (node (lf 121506572181645) (lf 125357748158536) (lf 121506572181645) (lf 121506572181645)) (lf 8523341883) (lf 105784551419033653416149022) (lf 3162431))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 114908697043081) (lf 13087506460) (lf 114908697043081) (lf 114908697043081)) (lf 11879702671) (lf 101553901350691461298487312) (lf 843863)) (node (node (lf 153933305790472) (lf 123156577386536) (lf 153933305790472) (lf 153933305790472)) (lf 12416524441) (lf 51133398294557) (lf 3277077)) (node (node (lf 122608365609119) (lf 138552693194836) (lf 122608365609119) (lf 122608365609119)) (lf 565315) (lf 1585320401457348688) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 483373) (lf 7315628109) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 98966650126366) (lf 15944596496403) (lf 15944596496403)) (lf 7583703081) (lf 8855378520966094717072) (lf 141304224768221)) (node (node (lf 10404224882845128286226) (lf 126455917625396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16845873339) (lf 123709890978005) (lf 3522845)) (node (node (lf 123705863938193) (lf 136354475212896) (lf 123705863938193) (lf 123705863938193)) (lf 97926681115943859833552900) (lf 8634112179769926238370) (lf 3211601))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 15772450916) (lf 1335331) (lf 1335331)) (lf 117111478853765) (lf 195719848296484)) (node (node (lf 110511187370119) (lf 83572547584016) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 14027432077) (lf 9298240007368015970476)) (node (node (lf 15944596496389) (lf 125354929586206) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849681) (lf 14430134419) (lf 1153060609606910140)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150620029082) (lf 139103053766813) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 16913358972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 113812943986823) (lf 15504023753)) (node (node (lf 9887797121271134789636) (lf 9664708624) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4094009381) (lf 7449862223) (lf 1080995317913600174)) (node (node (lf 117110136283283) (lf 14227767331) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136010772) (lf 1761367) (lf 3195139)) (node (node (lf 88521223397525) (lf 16107044931) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021045) (lf 69825498701915) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (lf 25841275035655) (lf 110514274869385) (lf 16711753897)) (node (node (lf 96217938927759) (lf 15771828248) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 62128917192783) (lf 2056403)) (node (node (lf 47830433718291) (lf 16644333688) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 14832853147) (lf 3195149)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325087) (lf 123710025162911) (lf 3408193))) (node (node (node (lf 891803995215036551) (lf 3449251) (lf 891803995215036551) (lf 891803995215036551)) (lf 1333091880732508196) (lf 1794255) (lf 68727060930637)) (node (node (lf 7674638256168252850312) (lf 125354795368476) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 132505178595473) (lf 16980599003)) (node (node (lf 828750302635262088) (lf 131952670539816) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614280857) (lf 68725987057741) (lf 3293463)) (node (node (lf 999903581619609754) (lf 14362173526) (lf 999903581619609754) (lf 999903581619609754)) (lf 1859779) (lf 123710025113761) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 15301853284) (lf 1368227) (lf 1368227)) (lf 125908377182341) (lf 15369543845)) (node (node (lf 92919001325701) (lf 92368640737296) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 15906611405) (lf 62129856897071)) (node (node (lf 46730922074117) (lf 136350046027806) (lf 46730922074117) (lf 46730922074117)) (lf 132503030800529) (lf 51132995510293) (lf 69826438225983)) (node (node (lf 981886983952629915) (lf 14227767363) (lf 981886983952629915) (lf 981886983952629915)) (lf 8389107771) (lf 139103322218701) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 125905692598437) (lf 138554572243056) (lf 125905692598437) (lf 125905692598437)) (lf 127008023109831) (lf 16175128745)) (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (lf 7315234829) (lf 14027448463) (lf 62129722499121)) (node (node (lf 99516071190661) (lf 15033172003) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136010772) (lf 122060220809414) (lf 3293443)) (node (node (lf 103914386186381) (lf 16912449603) (lf 103914386186381) (lf 103914386186381)) (lf 139100905971869) (lf 53332690001951) (lf 3473717))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (lf 11745435815) (lf 936859236700815496) (lf 1117024664419893416)) (node (node (lf 927837190414786694) (lf 10201579544) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449485359) (lf 62128917192781) (lf 1728691)) (node (node (lf 10256777027746147745798) (lf 1335422) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12752191666) (lf 16846119067) (lf 3244303)) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (lf 175926021685296) (lf 1008928926708973774) (lf 3522881))) (node (node (node (lf 40134925950983) (lf 3187075) (lf 40134925950983) (lf 40134925950983)) (lf 11342766245) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 123709085556881) (lf 2072701)) (node (node (lf 101165808427144) (lf 12080144436) (lf 101165808427144) (lf 101165808427144)) (lf 4228358203) (lf 51132995575837) (lf 3473689)) (node (node (lf 88521357631633) (lf 138552827412566) (lf 88521357631633) (lf 88521357631633)) (lf 55531042054213) (lf 1153045214564942032) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 136354877866086) (lf 29140078370853) (lf 29140078370853)) (lf 8412670172895966150788) (lf 1612349146650951718)) (node (node (lf 110512261177481) (lf 117657408552976) (lf 110512261177481) (lf 110512261177481)) (lf 1532067) (lf 1695823) (lf 69826438291503)) (node (node (lf 46732801122309) (lf 11275624488) (lf 46732801122309) (lf 46732801122309)) (lf 1482931) (lf 1531274456545656852) (lf 141304224686305)) (node (node (lf 33537051025429) (lf 15033172035) (lf 33537051025429) (lf 33537051025429)) (lf 8389107765) (lf 121510330736797) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 16912466044) (lf 125906229502117) (lf 125906229502117)) (lf 7896134315035445444742) (lf 16712081637)) (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 16040845519) (lf 1657386792661942320)) (node (node (lf 117108525670533) (lf 15435874339) (lf 117108525670533) (lf 117108525670533)) (lf 103916265447589) (lf 122060220809414) (lf 3416479)) (node (node (lf 103914654638221) (lf 116561655005256) (lf 103914654638221) (lf 103914654638221)) (lf 1135011022429847708) (lf 69825364451359) (lf 3178813))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 876621) (lf 1941739)) (node (node (lf 10035389090457605750792) (lf 92369446043676) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7449600047) (lf 62127843385361) (lf 991319)) (node (node (lf 1261021641035644936) (lf 109962437656616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416622761) (lf 68725987057755) (lf 3490065)) (node (node (lf 10551960982613777399830) (lf 15772319828) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 21475344432) (lf 53332690051153) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (lf 11342749833) (lf 6241755205) (lf 139104396091597)) (node (node (lf 14161191059) (lf 10603487262) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 132505178546321) (lf 208915598639164)) (node (node (lf 32437673631771) (lf 117659824472116) (lf 32437673631771) (lf 32437673631771)) (lf 12819341499) (lf 105181121531399715726917660) (lf 3293467)) (node (node (lf 123705863954577) (lf 15033262176) (lf 123705863954577) (lf 123705863954577)) (lf 55531042021381) (lf 1153045214564843680) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 55528088969221) (lf 16108052592) (lf 55528088969221) (lf 55528088969221)) (lf 47833655336967) (lf 15503777959)) (node (node (lf 7379454317793767399558) (lf 15771762704) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3288703013) (lf 5436465167) (lf 132507192058063)) (node (node (lf 99516071190675) (lf 1335363) (lf 99516071190675) (lf 99516071190675)) (lf 1466515) (lf 120960574963860) (lf 141304157569248)) (node (node (lf 10478020865789331144716) (lf 15435874371) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 33538661785629) (lf 8265136760400524181660) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 1477220814650114056) (lf 16711983273)) (node (node (lf 9961593105864873598982) (lf 123155503644696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12684992653) (lf 1712209) (lf 17248952529)) (node (node (lf 7822122132367603810436) (lf 1925283) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846777897163571364) (lf 6376087579) (lf 3383707)) (node (node (lf 121508719730837) (lf 126457259802696) (lf 121508719730837) (lf 121508719730837)) (lf 4228243487) (lf 105785658223678075989245982) (lf 3211583))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 1695949) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 109961632350236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 123709085573321) (lf 2039929)) (node (node (lf 153933305774088) (lf 125355600674856) (lf 153933305774088) (lf 153933305774088)) (lf 16711622825) (lf 68725718605853) (lf 3293461)) (node (node (lf 122606218076303) (lf 14228111444) (lf 122606218076303) (lf 122606218076303)) (lf 581699) (lf 193520556818512) (lf 3227975))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (lf 876589) (lf 7315496973) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 109961766567966) (lf 29138736029715) (lf 29138736029715)) (lf 62125695639569) (lf 14430150867) (lf 139105067180253)) (node (node (lf 10404369013426366930962) (lf 12080472116) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325083) (lf 139103322218715) (lf 3359007)) (node (node (lf 123705863905425) (lf 138553498501216) (lf 123705863905425) (lf 123705863905425)) (lf 117111747322053) (lf 1876069) (lf 3244369))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db451cc8671051 0xd1a51ec5db1477 0x28fe09a82350756 0x1bca520c317069d) (w 0x20d4521c73910ee 0x19841f78609148b 0x20ce43a8832948f 0x20442954a4990a6)) (q (w 0x1cfe0ae87690e7e 0x21ca525c1110655 0x293e4138a4d90ea 0x38a528c5db0de6) (w 0x294e23580b9018a 0x147c33980450825 0x140437387050a3a 0x69c079818c94ab))) (q (q (w 0x7341bd8192831b 0x1b1c28f41a7838a 0x21fa52cc70514af 0x48c0e14a5b9102) (w 0x109429a4a5d8306 0x101c2904a5f8b8a 0x29344294a618276 0x2996084832a94c7)) (q (w 0x21343c74a67872a 0x29a60fa816e8f1f 0x1f1a535c1330a3d 0x21c43f84a6d90ea) (w 0x2fc22e874d14df 0x2092003c0070002 0x177c43f80bf9102 0x1eb643387ac94e3)))) (q (q (q (w 0x209c539c875100d 0x2fe05f881094eb 0x1f34408c82f1059 0x1eaa53bc5df105b) (w 0x29ee1e78a7994da 0x1eac1964327864e 0x14ca53fc73714fb 0x219c4044a818852)) (q (w 0x2a162e385309507 0x1472543c875104d 0x10ac29a4a8987fe 0x2a3644087c49517) (w 0xcc2547c1ed03c5 0x2382548c7c90f5a 0x792549c8d90266 0x197c3854a9583da))) (q (q (w 0x22044284a978aa6 0x1cc639887669533 0x1dea3b3c6c90e0d 0x4cc4ef477b8e76) (w 0x208c3fb4a9b9312 0x2a76143845d0f4e 0xd0254fc25106a1 0x2a8e0938aa18636)) (q (w 0x1ea2552c42b0039 0x147a3d4c2870e6a 0xc7c1a74aa789fe 0x2aae1d787089553) (w 0xa6a556c6db1469 0xee41eb4aaf8dd2 0x1d8e42f87629563 0x2a4c095812d12e9))))) (q (q (q (q (w 0x2ace2cc851e9527 0xd0255ac1ed11f5 0x20b41eb4ab7862e 0xa6a55dc5df1573) (w 0x21d43d54abd8562 0x251c4d6801c957f 0x2b0633b870c935b 0x20bc3d84ac38b36)) (q (w 0xcb4563c80d158b 0x1782565c5151593 0x10ac2994a7594ea 0x2b3e1d78340959b) (w 0x2b4639b88070a29 0xf62546ca8d10fd 0x29d428c4ad394f2 0x2b5e417880c95ab))) (q (q (w 0x1c22552c3e31549 0x7b44824ad98bd2 0x197c3864adb83f6 0x1f24433886495bb) (w 0x2b862e3853495bf 0x1542571c6cf06a1 0x163c2f74ae58dce 0x1e9e3d3828695cf)) (q (w 0xd0243fca9910fd 0x12242354a998272 0x17dc2fc84b10a86 0x14240c5855095d3) (w 0x83c10883508317 0x2b3e18b8ace8a13 0x21da575c4ff0a61 0x2bb619587ad8f5a)))) (q (q (q (w 0x219c43b4aef8dee 0x2bce3d686f695e3 0x2b4c1984af58662 0x2be610e82fd15ef) (w 0xcaa57dc56b0ded 0x2540b44afd94f2 0x2c06579832895ff 0x2c0e1b0835b1165)) (q (w 0x1b42582c3611175 0x29b443946fd8dfa 0x1e52584c3d3160f 0x5b2585c7ab10ea) (w 0x1eb41944b0d81f6 0x2c460948170961f 0x2c4e3cb88670f91 0x12c42e7c54d0b9d))) (q (q (w 0xf6258ac1e903c6 0x15ac5804b1795fa 0x1b6c4674b018742 0x1bdc07d8aec9633) (w 0x154c28e4b1b8a3e 0x2c7e1e183d6963b 0x20a4590c8670fcd 0x177c592c4411647)) (q (w 0x2ca603c8886964f 0x1e8c595c85f0e51 0xeb414d4b2d8012 0x2cc64338796965f) (w 0xe9c5974b3390aa 0x2cd636d88bc965f 0x11740048b2b0fe5 0x2cde40885de9657)))))) (q (q (q (q (q (w 0x2ce639b88730ded 0x293c37b4b3b873a 0xca259fc5e1167b 0x21cc37a4b41872e) (w 0xc5c1a148738e6e 0x2d161cb86f69687 0x2d1e0c385870aa1 0xf5c5a4c70f0bbd)) (q (w 0xea41d8829a9697 0x2d3602182c48753 0x1cca5a7c21d0c0d 0xc6c07c47338e6a) (w 0x1cdc40385108e6b 0xa6a5a9c7e516a3 0xd0c1a083c70572 0x2a825aac3171482))) (q (q (w 0x48c5674aa18246 0x2d6610e826696af 0x2b3a5adc31d0535 0x1b9c3684b5d826a) (w 0x159408a851296bf 0x2a1e54387aa96c3 0x14425b1ca4f0bc1 0x1bdc43b87391012)) (q (w 0x2d961cb8a4a8e73 0x144c406873b0f62 0xcaa5b3c1110ac6 0x1cec3d88b69872e) (w 0x1cee0888513101a 0x1bda543ca870655 0x29e41e94b099612 0x144a5b5c32b14f3)))) (q (q (q (w 0x134c2f04b6d8222 0x2dc659e85da96df 0xbf41eb4b73872e 0x2dde58386f496eb) (w 0x1e6c3f5c82f0fd5 0x1dce39e877296f3 0x13642ef4b7b82be 0x2dfe1f7851096fb)) (q (w 0x21da5c0c10b11b1 0x1bcc541c5191506 0x21ec56b85129707 0x1cac3948008970b) (w 0x1cae1cb8aee8e53 0x10fa51eca3d02bd 0x2e1e03d8b5396a6 0x25da5c4c18503cd))) (q (q (w 0xe2437b4b8b8db6 0x26f433089c4971b 0x2e4603d843e971f 0x2e4e4b983ef12f5) (w 0x2e5646b807b11bd 0x83c12c8b5b069d 0x2e6618b833e972f 0x26023cbca390f2d)) (q (w 0x1cf43ce4a39862e 0x2e6e26984408f3b 0x4441964b9d80f6 0x2e860c2829a973f) (w 0xa1a39ec73d0f65 0x8dc5cc47b3965a 0x2e8e1ad8b42965b 0x29f25d2cb230bc1))))) (q (q (q (q (w 0x201c2894ba78222 0x2ea641388078e6e 0x134c21e4bab8bc2 0x1e8e3d18286975b) (w 0x20225d7c4d31755 0x2e1437948099486 0x1fcc22e4a438ac6 0xeac1d2829a8fe7)) (q (w 0x2ec658386fa970b 0x20ac42bc85910ad 0x2ed62f086b91767 0x17845dbcb230879) (w 0x10f25dcc4d307de 0x1c4c5184bbb87de 0x1b241a24bbd946e 0x15425dfc3af1556))) (q (q (w 0x1a40af4bc1830e 0x2f161f785149787 0x1daa5e3c56515a9 0x1f925e4c7ab10ea) (w 0xbf45ac4bcb9066 0x57c53f876a979b 0x2f464198794979f 0x29f25e9c0430681)) (q (w 0xae41a04a6d94da 0x1fa642c87e894fb 0x4445c04bd58ede 0x2f5e5ea815e9703) (w 0x134c5dd8b230bbd 0x134c26c889297b3 0x2f7605481cc97b7 0xf5a5efc35b1731)))) (q (q (q (w 0x1dc4474be18f92 0x2f5c5cd4be380f6 0x28ec2f04bd780f6 0xd6c5204be582be) (w 0x87453f879497cf 0x2fa6539876a94ff 0x15842884beb8a2a 0x1c94391800897db)) (q (w 0x1c9610e8bce8e47 0x57c5e7c8070ed5 0x2fc62b2851297df 0x27bc5f9c6db146d) (w 0x1e6642c879897eb 0x15942ed4bf78ede 0x2fee1dc8be697f3 0x2ff61ec8b390f8d))) (q (q (w 0x1db25ffc209173d 0x30063e4876d90ce 0x30161eb8c0382b2 0x25dc603c6db1311) (w 0x302e10a82649813 0x30364f586db1461 0x2e9e10e8737174d 0x25b2607c6db1225)) (q (w 0x1b6c4ef4c118db6 0x30562a9851e9827 0x21bc3c14c1781f6 0x1cdc3d5832a9833) (w 0x1eae608895a8e6f 0x2cfa60dcc0102b9 0xe5c37a4c1d89a6 0x3086086815e983f))))))) (q (q (q (q (q (q (w 0x71a611c21d04d1 0x2bc0724c258306 0x30a61dc8b6a984f 0x1dc4562cac50655) (w 0x14ac05f85de9857 0x14ae5ea815c817f 0x1492616c30d01c9 0x1ec47d4c2f881e)) (q (w 0x1b6c4ad4c3191fe 0x30d603d8c229867 0x30de4ad85ad12d9 0x3e261cc6db1395) (w 0x30f60928c3b8306 0x3ec61fcb7b1061 0x2ff617e8bfc9883 0xcaa621c5ad1311))) (q (q (w 0x20b42f04c458f62 0x311e0a98b02905b 0x278a624c4d3017d 0x31365078c4b8db6) (w 0x39c06f848709f5 0x31460c381c6989f 0x1594629ca7516c1 0xe8408a8aee98ab)) (q (w 0x316607d851298af 0x1bca62dca790651 0x2bac4f44c5d8cc2 0xe0c3684c5f93ae) (w 0x2b144064383870a 0x11745378820870b 0xed2410c5bf101b 0xb840674a6f86f6)))) (q (q (q (w 0x31861c28512958b 0x1bd2631c2fb07b1 0x1984088839715da 0x319e2e385f098cb) (w 0xf62634c4ab0be1 0x13fc2904c039806 0x31b61ce83d898d7 0x144262bc57118ad)) (q (w 0x19841f788099012 0x19841f78b8298df 0x1bd25c1c10b0ae2 0x20d43014c718cc2) (w 0x31d643b8c7390ce 0x34263bc361069d 0x2fdc0af4c7985c2 0x9aa63dc07b04d6))) (q (q (w 0x15c42894c7d80f6 0x5dc0bc8a9c98ff 0x21fe43f86b682f3 0x3206144828d0795) (w 0x1bd4578caf11069 0xddc1db4c838c12 0x321e2e2852e990b 0x2f4e18b8bd317bd)) (q (w 0xa1c1148c190f3d 0x14142e0852e9833 0x322e28385329913 0x224a30ec61d0d85) (w 0x1f52646c07b00ea 0x323e3fe87d590e2 0xa3418c823f067d 0x48c09a89ac9923))))) (q (q (q (q (w 0x325603283509927 0x73264bcbcb087d 0x1a5c54e4c998576 0x219c42a46978d2a) (w 0x327616f825c9937 0x327e3678ae3069e 0x3272650c05d02dd 0x14cc1a8834f192a)) (q (w 0x5c401c8342993b 0xe841974ca3825e 0x20d2653c115194b 0x190450f483590ce) (w 0x2e4c28a48679386 0x32ae2e385f69953 0x17da64ec5091939 0x17e2656c4e30b8a))) (q (q (w 0x16042f94caf8b22 0x10643104cb18b82 0x32d612286891967 0x320e1f786611905) (w 0x2bc63048af10df1 0xd42653c7af194d 0x32e62998cb78c3e 0x5aa65dc859106d)) (q (w 0x1f9a65ec16f006e 0x110c35c87e79936 0xba265fc07909ae 0xee41a742e9818e) (w 0x216441b8b4e9983 0x20de10e83ef194e 0x1252653c2590699 0x6141c34cc387d2)))) (q (q (q (w 0x331e3838a26998b 0x33264ec868b13a5 0x148255ec2db1579 0x298c35c4ccb8266) (w 0x135c2214ccd8de6 0x334627f8cca999f 0x22669c4850bf1 0x1e422147338e66)) (q (w 0x335e12d835099ab 0x336651882ff114d 0x39a66dc0c703d1 0xddc1e54cdd8182) (w 0x33862b886f699bf 0xd32671c2390685 0xb7c1a842e385c6 0xf52672c3171482))) (q (q (w 0x339414d43d58f8e 0x1f9c2204ce78dd2 0x33a626b868b0d6e 0x337e5208ce519bd) (w 0x219253eca7d0685 0x17a40b748659936 0xbf417d88a09937 0x33b63308b7699d7)) (q (w 0xd323e7c7d10f9d 0xb840f44cef8772 0x1ae2678c3c906a6 0xfc0e64cf389ae) (w 0xac6158831299eb 0xd046728b5519bd 0x32425e4cf7862e 0x1484202823e99f3)))))) (q (q (q (q (q (w 0xbfc5174cfb8686 0x18406f4cfd914a 0x3dc3684cff80ba 0x4c005813e9a03) (w 0x341626b88869a07 0x17ca683c58b0a3d 0xfa40244d098b46 0x343608a8c7e9a17)) (q (w 0x1c123c0c7d10f01 0x1b5c5564d0f8c16 0x344e56f83d69a23 0x345650c839d11d1) (w 0x345e4e4839d11bd 0x184268cc7cf07ad 0x2abc3844d1b8d8a 0x27241f78a0c9a3b))) (q (q (w 0xfc15d823e9a3f 0x31e60308c789a43 0x3482562c0611589 0x19743764d21841a) (w 0x1aa632c86a88ddb 0x10e2352c6590d49 0xf9c2fe443987c6 0x10de1f184368bfb)) (q (w 0x105a285c3e50a15 0xf84208441787c2 0x104e1f084128823 0x97220ac3e10829) (w 0x1964353425d841e 0x1a1632b86848d4f 0x8fa343c6570d0d 0x83411d423f841a)))) (q (q (q (w 0x90610682408477 0x8f2121c20d0485 0x83455e423d841a 0x19c63298670957b) (w 0x932337c6530cdd 0xf741fe424d8416 0xfee1ee83fa87fb 0xfe2211c3df0845)) (q (w 0x195434e43f987ba 0x1a6e32a869a8d3b 0x8a2113c209044d 0xd6c5e942298412) (w 0x2ba61f08ae897a7 0x2952648c2971921 0xbfc65f4a5588d2 0x1a5e32a8696997f))) (q (q (w 0x294a5aacce516a9 0x1cbc0044a53802e 0x1c9e39380088e5f 0xa1a004c72d0011) (w 0x1e84143472d8f3e 0xa1e3d282868f3f 0x11721bac7b506e9 0x1fc422e47a18fde)) (q (w 0x1ed63fa845c8f4b 0x11723f7c7f708b9 0x204c2a0445d8ff2 0x1dfe440877e8a83) (w 0xdd22a0c8810a81 0x21643aa437590ea 0x1d5e41787568eab 0x1df23b8c82f0ee1))))) (q (q (q (q (w 0x1f443ac477d8fa2 0x1ef643787bc8eb3 0x207a3b0c86f0ec1 0x21bc42447d190de) (w 0x1cb6437872c8fe3 0x1d1a3d0c86f0f41 0x21c4420474790e2 0x1c9e43887268feb)) (q (w 0x1e923cfc8710f3d 0x217c3c247a590e2 0x1e3642f878c8f0b 0x1f7a3ebc85f0fad) (w 0x213440047df90be 0x2642680088fef 0x1ed2143c84d050d 0x208c3a047b5909a))) (q (q (w 0x1d2641187488e83 0x1d7a3a8c8230ea1 0x208c3bb475f9046 0x1f6641187d88eef) (w 0x200a3f0c8230fc1 0x208c40d47f99046 0x1cbe411872e9003 0x1e223f7c8230fdd)) (q (w 0x1f0c3bc47898f86 0x1e4e3e187928ef3 0x1eea3a1c7c30e85 0x1f0c3a547bb8f86) (w 0x1196232801c8e97 0x721f2c3e50039 0x247400e43e187c2 0x200e4d2801c8f87)))) (q (q (q (w 0x721edc3db0039 0xf9c00e43e387c6 0x1186230801c87cf 0x72234c4690039) (w 0x267400e481392aa 0x207e4c6801c9037 0x72411c9910039 0x26d400e482f9362)) (q (w 0x21264d4801c9083 0x72426c9950039 0x22dc00e48599342 0x21be4cc801c90bf) (w 0x72438c9710039 0x6c235401d91ba 0x21d6490846a8037 0x11aa008c01108d5))) (q (q (w 0x24fc43a4017802e 0x17f610985fc88d7 0x200a3e1c2070f85 0x247c1ed4803927a) (w 0xf9e10983e687b7 0x206a409c9171025 0x249440f481b926a 0x208e4948822903f)) (q (w 0x2102417c94b105d 0x250c4244841929e 0x2136496884c9093 0x217a42cc93910b1) (w 0x24c4437485f915e 0x21c648d887090df 0xd4a00ec8d50039 0x118c52a4875972e)))))))) (q (q (q (q (q (q (q (w 0x22de0058a529103 0x184246ac21d0659 0x182246ec6fb0cbe 0x874194491d843a) (w 0xe541cb88f29243 0x29f401c823e927f 0x2afc49049558686 0x5c00d89ac92e3)) (q (w 0x18124c6ca230022 0xe5458b49919066 0x2c3c37a4995822a 0x267610e89998cc2) (w 0x268634282c10e11 0x14944d2c48b0d8e 0x26a62c58a590a3e 0xf4a18ac2db0629))) (q (q (w 0x198467949b195be 0x11e454e49b58602 0x18143038653054a 0x260c345897c88f3) (w 0x283c1f789ca94a7 0xe5c1ce88d894ab 0x26864d08704961f 0x31c258bc4e30bdd)) (q (w 0x33ce4298b97949a 0xca2599cb330d71 0x154c2ed4d2395a6 0x349e1f485229a4b) (w 0x271a67fccff06a1 0x34a620c8429173a 0x37a695c38907b1 0xcfa696c2db05ca)))) (q (q (q (w 0x324418c8d2f8086 0xbf467683d89923 0x34c669081cc99db 0x34ce2b2810b0a25) (w 0x110a69ac10b0a31 0x42c56a4d3789a6 0x34da69dc5651a73 0x238446f8b9507de)) (q (w 0x34fe5f485189a7b 0x350e0858d4182be 0x2e942214d458aca 0x198c2678bb4974b) (w 0x352615e86849a8f 0x1c3438482b7155d 0x92412587b29a97 0x353e36989de9a9b))) (q (q (w 0xd0402182bd047d 0x1c3438486c9067e 0xc6464883409aa3 0x355603480e89aa7) (w 0x97c10a8d2104da 0x35662cd81c89aaf 0x11726adcd4f13b5 0x1c2a6aec4c7099e)) (q (w 0x35863428d5f8d92 0x57a6b1c6c70a65 0x2a5c35c4d65820e 0x16a42ed4a978bc2) (w 0xe8c1e285591acf 0x1e7c6ae87b70f7e 0x35a61b787a90e5a 0x35ae33282190c09))))) (q (q (q (q (w 0xf625a4cb490d6d 0x19543594d6d85fa 0x8241334d6f8ca6 0x1b9c1c34d718416) (w 0x263414d81830636 0x30406480c7135a 0x39c05480b1015e 0xe1e511894701d2)) (q (w 0x1b9c2e58505168d 0x1384275898c968f 0x1a403d8387138e 0x35d63b9885c9ae7) (w 0xc6c6bbc50701f1 0x26b26bcc1230306 0xe1c4e3808d0106 0x206a1c3c4bf09a6))) (q (q (w 0xe1a6bdc0a91af2 0x217435943879af2 0x20c442e8b489afb 0x1d9600487649693) (w 0x360602a8d7f82a2 0x574135810f0202 0x1e746b8877302be 0xa6c06188409b07)) (q (w 0x28ac4a783190636 0x1b9c06280168633 0x6f4091870b1082 0x2bc3428319068a) (w 0x3a407380a90162 0x19c2062ca2b1aae 0x117218cc7ef108a 0x17842ef85610b62)))) (q (q (q (w 0x5243994d579aba 0x5746c1810f0202 0x21a26c2c77302be 0x25146b886e10f32) (w 0x35bc43286e09b0f 0x155428848659442 0x362e2d385da9b13 0x154c56e4d8d8aaa)) (q (w 0x359a6c7c5e10d72 0x5140ac4d918aaa 0x176a6cac1011b27 0x365e2a98ba99752) (w 0x1ca26ccc6d50499 0x3614038806b1b2a 0x1dcc6c887f31aba 0xd126c2c4cf098e))) (q (q (w 0x367607d8d9b842a 0x14543038d9f862e 0x31626d0c3dd1336 0xac46a583450aa6) (w 0x316416c835498b3 0x7bc18b83b9018a 0x229c47a891307ae 0x1a4369894f1456)) (q (w 0x36846998d851b06 0x1c846c784bf09b2 0x29cc419881110ae 0x21ac43487cf0f3a) (w 0x361c432886d10c6 0x1aac12f85d50dc2 0x1ba438440c59ab6 0x9642a98d1c90cb)))))) (q (q (q (q (q (w 0x1a2c3878a170bb6 0x19946be8a23128e 0x36346ab87a9053a 0x26ac51089451062) (w 0x355e6c68d569a3b 0x209c1d18a7317e1 0x1cb46ab80fb0f6e 0x85410c83450f52)) (q (w 0x1f3c3ce83d904ce 0xf041aa82451a3a 0x1bbc19183b9077a 0xc5c4d58a21128a) (w 0xe1c16c8c5897e3 0x1aac12f81ef06aa 0x228c18b8a23128e 0x96c649438789b2))) (q (q (w 0x34a410a8621068a 0x1b643448a170c0a 0x1c2432f86c50d66 0x316618b8d250e1a) (w 0xadc4c680c901c9 0x7bc38487070b36 0x10a450b42b7815e 0x1b1c29b8c938db2)) (q (w 0xf1c1e4829b056e 0x16d44878b47070e 0x34cc4788c590b46 0x134c26c89c71146) (w 0x215c4088d8f097e 0x1f3453988331642 0xf5c3e387c90f96 0x17543908a3517e2)))) (q (q (q (w 0x27b451189470d56 0xe8c14387b8856f 0x2fc62b08d46870f 0x1db40af8d9d04d9) (w 0xadc5054c599662 0x1d72062cd5b018a 0x15646c542b78012 0x176c2d185309a3b)) (q (w 0x204427f851f0aa6 0x41c6c04d2590d6 0x57c0ae826b01fa 0xfe26a3c79d0ee6) (w 0x355e3018605043e 0x67c1b783c10f51 0xf620cfc74b014a 0x564078819f0732))) (q (q (w 0x1c4035873301fa 0x1df43b987cf1a8e 0x21b41e1879d1ae2 0x34746ae84cf09b2) (w 0x215c6b7886b1022 0x1f3c1eb86e110d2 0x11c209419f90da 0x35f609c851e9ab7)) (q (w 0x362e27f8d818b32 0x1b826d1c6d311e9 0xb1c12e419f833e 0xd546b484290856) (w 0xc5c1dc83990a66 0x67c4e583d707b2 0x363c2698d8b1b46 0x97c19185d50e42))))) (q (q (q (q (w 0x20443e786ef0d56 0x21b43ce8d7110d6 0x1b8443488571ade 0xe1a0cfc0c509fe) (w 0x2b341ed4d69855a 0xc5c1a281270276 0x2e744c58607042a 0x67c1ef83dd1336)) (q (w 0x218c41980c509fe 0x67e370886b0fd6 0x67c6d1c6d313e1 0x3696213844e833f) (w 0x2a226d3c4891319 0x1f9c2214da98b2a 0x14c42e6898c9b57 0x1ea44878d5d0a72))) (q (q (w 0xdbc1cc83c10786 0x25143e783d907ae 0x14ca6d6c9ab1442 0x13fc51185fd1a52) (w 0x263421285329a53 0x1fb469486d10dce 0x36046d488f11b5a 0xc5c27f84d3138e)) (q (w 0x17342e5898c9a53 0x2c7a6d7c5311b5b 0x16d42ef88310f9e 0x13fc6d48dae9b63) (w 0x20c442e8d8e9b5f 0x36bc4e3807b1a8e 0x23c46d8890f0e42 0x175451a8d291b16)))) (q (q (q (w 0x27b435589ab128a 0x285a062c19f018a 0x180435c419f8db2 0x134c2218d2984da) (w 0x1f3c1ec4d8f80f6 0x36d6370886d1b67 0x36e60628db78712 0x13fc51a8c930a65)) (q (w 0x363c4e38d3313b6 0x2cc459088571416 0x1f1c3e487cb14e6 0x36e44f688f107b2) (w 0x3160628389075e 0x36e603d83ef0885 0x28ac00880171081 0x2a404680e89b77))) (q (q (w 0x33760418cdc9b7b 0x37a6dfc5530a25 0x17826e0c0c1015e 0x35540af4dc3899e) (w 0x1ac0a4815c9aab 0x82430289329b8b 0x372625386b09b8f 0x23a26e5c07b02b9)) (q (w 0x3126e6c8df0852 0x198430140c585fa 0xf744cd89af1b9f 0x374e2b185e09ba3) (w 0x375632986f51449 0xb124c8c6611321 0x4d40e68235091e 0x206c6bd829b0022))))))) (q (q (q (q (q (q (w 0x3240638187030a 0x24d40f481e70182 0x177a6bdcd79140e 0x357422e86b7094e) (w 0x8d40244dd79ade 0xa6c07d83e90152 0x6142898511105e 0x7a40f380c1018e)) (q (w 0x360c6bc81ef00d2 0x13646c288a51222 0x35c42ed85e10b46 0x3766513894b0f3a) (w 0x375c3dd8d6b0745 0x2fc41918dd90aaa 0xdbc6b78d3311e6 0x28341ec83d70772))) (q (q (w 0x21ac4088a730f9e 0x21b443188331ba2 0x1eee370886910ae 0x37662b18a4d18b9) (w 0xac440d80fb1a15 0xb7406085130a22 0x1a46bd81e901b6 0x241c6c18d7903de)) (q (w 0x168c355825f1b0a 0x239c26c889b0bb6 0x17843ce8d711a66 0xf5c1dc83d90712) (w 0x1eec2b18dd90f9e 0x3744435881114e6 0x35bc43688631066 0x36e370886910ae)))) (q (q (q (w 0x1ea437985571bad 0xe3c1cd84cf05ae 0xf641eb86b90d66 0x36c4ee89d10cc2) (w 0x1f3c17e8d711ade 0x2044526886d0f3a 0x3744434885710d6 0x31437088631066)) (q (w 0x10a436a8a1881b7 0x1eee07d851e8563 0x15ac28f813911cd 0xac42974d0b8aa6) (w 0x4ec566882e8563 0x176c2a9851f024e 0x363c4e482b10b46 0x1fac436879d141a))) (q (q (w 0x21a442b886b1022 0xfe2158c4ff0dc2 0x35ee136860900e2 0x1e846c2c7d31aad) (w 0x131c26786f30aae 0x20cc3308d8f0d72 0x21ac3f58863149a 0x215c6b7886d0f3a)) (q (w 0x14d26ebc6e110d2 0x34943704ddb8b9a 0x218a692c8e70272 0x375c69286e11676) (w 0x36c17e82b10a1a 0x1b8443188331ba2 0xac46eb8d0b018a 0x36c28684ff05fa))))) (q (q (q (q (w 0x1b8443188331ba2 0x37646eb40db818a 0x36c4f189ef05fa 0x1b8443188331ba2) (w 0x33744d640db818a 0x317451942b19b7a 0xf5c3878a349677 0x215c40886b30bb6)) (q (w 0x21f443c887b0f9e 0x2cee51986611676 0x23c266ec5971319 0x2cec5054d0b873a) (w 0x2cee17e80c501b6 0x23c4692c4ff1af9 0x154c2b1856b13b6 0x27b45198b3b1afb))) (q (q (w 0x1442062c0c501b6 0x15439140db87ba 0x18040ae82690416 0x144403a810f0202) (w 0x21143fc84db0a26 0x11cc24d866f107e 0x2cee06d85e10bb6 0x21b43ce8773054a)) (q (w 0x21ac408886314e6 0x57a6dec43b0dc2 0x98c1a28dd781f6 0xa0c23c8317042a) (w 0x1dcc3fe87a5050a 0xa0e431883310da 0xa0c142c2fb09b5 0x377618b83449bb3)))) (q (q (q (w 0x1ac0ae805504d1 0xa126efc79d0ee6 0x8546ef8733100a 0x144c07d81011bba) (w 0x29cc06d886d075e 0xfd44198dc70876 0x218c6de8b5107ee 0x3142f085db0936)) (q (w 0xa16370886b1022 0x23ac052810b0349 0x1ff43a387a504fe 0x1df46ec838909b6) (w 0xbec4318a7301b6 0x34cc47a474790da 0x126c14287471b1a 0x21ac40885e10bb6))) (q (q (w 0x20cc6e3843b14e6 0x36f45a883f707ea 0xa163708863018a 0x1ff43d28d8d146d) (w 0x176c24d82fb09b6 0xfd41428a250bc2 0x2044062843b16a2 0x218c53980db10d6)) (q (w 0x20fc33742858dc2 0xa9423987478f42 0x2dfc59d4dbd8ca6 0x363452a4b3b854a) (w 0xbec26d83af0506 0x126c1fa8d3311be 0x20cc6e385e10bb6 0x2cec5a883ef01b6)))))) (q (q (q (q (q (w 0x1e74539886b1022 0x1b84431886d0ee6 0x3141428b511a3e 0x9a2141c6e110c6) (w 0x194c3a3428580e2 0x2cee01886088e8f 0x136c3fdc7a10ff5 0x1ff43ea8d569bb3)) (q (w 0x10a42974de189b6 0x3796152866e9bc7 0xc41fc87330fb5 0x37946f04de787ba) (w 0x378626d87fd0fea 0x2404174c3c905d1 0x274c14d86a104b2 0x22544ec892913ae))) (q (q (w 0x11cc3014de995d6 0x218c4198de108de 0x126c17d843b0dc2 0x37ae018815e9bc3) (w 0x178414180c51bc1 0x1b8443588110bb6 0xf7c1ee8b908507 0x37b612c8b2e9bc3)) (q (w 0x377c02b86011721 0x20fc2d4876102a2 0x3784152866f0e8e 0x57c076886b0fd6) (w 0x21b43b9807b02ba 0x1d8651488208c03 0xe246ee82150c09 0x1d863b081d307a6)))) (q (q (q (w 0x18240a883f30ec9 0x378443188331bbe 0x57c076886b0fd6 0x21b43b9807b02ba) (w 0x28ac6f68a1a8ecb 0xd5436a8ded841e 0xe241e983b9062e 0x16a43b282151bba)) (q (w 0x3ec3008dc70ec2 0x132c6f0815f02ba 0x1f3c06289cb00f6 0x218c419886d0ee6) (w 0x126c370886b0fd6 0x17842ed82830da6 0xa0e370886b1022 0xa0c300c6d3146d))) (q (q (w 0x1d8632986f28507 0x1d96105820904d1 0x19b4150c2a10df5 0x37c61fa8b509bdf) (w 0x1e9c1f787f909b5 0x1d8437b838f0a22 0xe3c37b4df38936 0x25346f985e09beb)) (q (w 0x29346f78a7305da 0x218c6f8886b1022 0x5426f9c2fb0dc2 0x19ac37940018002) (w 0xe74000811a9bef 0x2a7407685a90dee 0x1ec6f0815f02ba 0x1d7c39887f909b6))))) (q (q (q (q (w 0x1fac43687730f4e 0x17846fb849b0ec2 0x29346fa886b1022 0x136a000c6e110c6) (w 0x1ec1fc875f991e 0x1410487650c0e 0x1e7419182ed0002 0x37dc24d8def10da)) (q (w 0x293443588110bc2 0x637088631066 0x2002c2b70235 0x3143698df305f6) (w 0x8546ee40018506 0x204400085da8507 0x57a000c6e110d6 0x37aa15bc071021e))) (q (q (w 0x3b4399476580e2 0x98c10f815f02ba 0x323e3b9886c8ff3 0x9a26f5c46f07f1) (w 0x87c59d4def80f6 0x1c8c3fc82849677 0x1c9a142c83f108e 0x1fe66e2815d028a)) (q (w 0x37ce22c845509b5 0x181413e847d0e8d 0x11f4304447988f2 0x3f42bc474788ee) (w 0x1ca440c8df98202 0x180a6fdc7f30f6a 0x211a6fecd570a1e 0x143c6f34dff8f52)))) (q (q (q (w 0xb2c16681da9bcf 0x380623e8602859b 0x15e2647cc8f0dc1 0xfe407e87d7102e) (w 0x37f23ebc50f1bce 0x1ff43ea87f51bca 0x37b41aa47d589b6 0xe241e983b9062e)) (q (w 0x13fc29147f59bba 0x1b543fa8a36902f 0xdc40ec47f581f6 0x1ca43d183bb07a6) (w 0x1b4c3fa43719b8a 0x98c0af82150f9e 0x1fd6370886d0ee6 0x177a23cc53b08f1))) (q (q (w 0x21ac40884790faa 0x56443188330e8e 0x21b43b9815d00f6 0x20046fc44798dc2) (w 0x18246f28845050a 0x98423c84590fae 0x5740ac807b00e2 0x21b46ef879d0ee6)) (q (w 0x1b8443188330e8e 0x1c9c3c58d9884c3 0xa16134815f01da 0x28c44e5862d1435) (w 0xdc46bf44798daa 0x11e603d84788fab 0x377c3ce8773050a 0xbb413086e110da))))))))) (q (q (q (q (q (q (q (q (w 0x1d94303426185f6 0x3143fa8261050b 0x21b43b986d30002 0x26cc37088631066) (w 0x1102130c6d3129a 0x194c302476580f6 0x1fd61de83d28faf 0x21164c78d2511b5)) (q (w 0x349e27f81391a4d 0x82449388d30c0e 0x379e26084409bcb 0x37e62df84db0bbd) (w 0x23826f4c3ab1bd1 0x37a46ee4dfd95d6 0x1c7430e4e039bfa 0x12fc1aa8a311436))) (q (q (w 0x18762d185df062e 0x1bd41dc865f1c06 0x1cb41b6838f07a6 0x1bbc2ea8df908b6) (w 0x15ac6f285570ace 0x1f4410a85530ac6 0x1e8440b89d488b7 0x11045c884c107d2)) (q (w 0x15c36a87f708b6 0x143ad875d0292 0x57c07d80ed0236 0x87c17d82ed02ba) (w 0xbac191829f04c6 0x1dcc3e785570ace 0x1b4c4088a4d10da 0x211443188331bca)))) (q (q (q (w 0x15ac370886b0fd6 0x1208dc5530ac6 0x127c2ef426381da 0x35fc22e85b306e2) (w 0x7bc44a445b8e66 0x34840e688171202 0x1d766fe8de91c06 0xf826f4c0650a69)) (q (w 0x380c3ae8df9808e 0xc5c1aa8de9041e 0x4e409a88228ebb 0xee41aa8de90eba) (w 0x37f41b6838f07a6 0x1bc4304436d862e 0x1f4c1e283f907a6 0x1f5c3cf872d0f7e))) (q (q (w 0x175430e836c87f3 0xe3c1e983b90dde 0x1bd432f86d506db 0x3ac0a283f9071e) (w 0x159c062825f08b6 0x1e043b987cf0aae 0x21ac4228811149a 0x154c2b1856b1bca)) (q (w 0x377c43188330fae 0x57a22dc6e110da 0x98c22d861d80f6 0x21143b98323050a) (w 0x15ac43188331bca 0x21b46ef85530ac6 0x197c1b642858dc2 0x159c1fc838f0dea))))) (q (q (q (q (w 0x154c2b1856b1bca 0xe3c1dd83d286db 0x177c24f81d487f3 0x7561fc8a9d0b66) (w 0x3bc0ea86d506d9 0x1ec038800501d6 0xc8c142815d02b2 0x155c2b380c504be)) (q (w 0x29343c087730f9e 0x379443588451022 0x1f5c2a985630ad6 0x21b46ef88631066) (w 0xbec17682f50dc2 0x98408d86d305d6 0x283a000c0c50002 0x3ec1a240058da6))) (q (q (w 0x377c6ce815e81df 0x1208dc77300d6 0x40428940018002 0x6c00b881a800b) (w 0xa9415041d58022 0x16c40e983c484c3 0x177c2608d56850b 0x1e7c3e987bf050a)) (q (w 0x218c4198a9d0e5a 0x1e746b8886b1022 0x1f3c1ec83d706de 0x3772142c6e110da) (w 0x85447a89df0272 0xa861e082d104ce 0xf641c4879d050a 0x1b8443687cf07ae)))) (q (q (q (w 0x20cc3968d84850b 0x99a1b6c6e110c6 0x3ec1b682d10506 0xa140ae815900f6) (w 0xe243ce8d710ee6 0xf641cd83d706de 0xa0e370886d0f9e 0x27544758d270c05)) (q (w 0x155c2b586f10506 0x218c41985530ace 0x1b8443687cf07b2 0x99c6ef8d988507) (w 0x1f043cf878f0432 0xa163ce8d710f7e 0xa141b6c6d30789 0x1f3c1eb83d906de))) (q (q (w 0x1f6a142c6e110da 0x116e6bd824d0f26 0x1d7610f807104d9 0x154c2b588450505) (w 0xe8c07e8d928507 0x1cb43d387b70e5e 0x1b5403d845a81fb 0xab4133826d0e8e)) (q (w 0xa146e280fd0432 0x35c443188330ee6 0x1f3c1ec83d706de 0x1b84436879d0eba) (w 0xa161f4851c81fb 0x194c4ea860309fe 0x1d1e27f8a8088b7 0x1b544ef8a1b1396)))))) (q (q (q (q (q (w 0xf04168826b00f6 0x21b43e783d70f3a 0x37fc337478f8dc2 0x114c42286030732) (w 0x116c3c780fd07ba 0x20cc2a983230506 0xdbc3ce8d7110c6 0x21b43e783d907ae)) (q (w 0xab430240fd8dc2 0x218c41983870432 0x21b43ce836f1ae2 0xa0e2b285630dc2) (w 0x1c8c0ac814506d9 0x1edc287811b0f7a 0x9fc1d18603062e 0x1dcc19182830ca6))) (q (q (w 0xe246b888631066 0x21b43ce875d06de 0x9fe2b285630dc2 0xf041df84791b05) (w 0x20cc5398da104fe 0xf641eb838910c6 0x3f4370886d0f9e 0x98a07ec0c50002)) (q (w 0x9ac0ae815f00aa 0x1dc40ac427f9ae2 0x57c5fb826c8507 0x116e3f5886a86db) (w 0x11e60af8d9f04d9 0x1e3e27f81390a45 0x37e23decd311bb9 0x2b7c37047bf841a)))) (q (q (q (w 0x2b7e3ae827e908b 0x351a693c5a30a69 0x35c46f085db03a6 0x1fac40883d702ba) (w 0x21ac3e787730f3a 0x34c603d86e110da 0x11e63b9879d08f1 0x136c08087290ffd)) (q (w 0x36c03580750a26 0x35ee2378b509aaf 0xadc6ab8db708f1 0x176c24d8d7b0ee6) (w 0x21ac53988110bc2 0x1b846c3886d10c6 0x2d444314d57818a 0x1e7a6c2c3ef0dc2))) (q (q (w 0x37d41c4839b0542 0x35c43e78db507ae 0x29343b0886d0f3a 0x1ff400086e110c6) (w 0x218c5268df709b6 0x20442f085db0936 0x31407e86e110d6 0xa841ce8db48543)) (q (w 0xf5a150c0750002 0x1d8c0a847fd877e 0xf5c6fa82d10f46 0x1543b08d710f9e) (w 0x57c076879d04d6 0x21b43b1c77302ba 0x361e3708863149a 0x8646c381d307ad))))) (q (q (q (q (w 0x1dcc3e7815d04da 0x20442ed886d0f3a 0xa826c3c6e110d6 0x3f40008d8700f6) (w 0x37ac237875e8543 0x18241688d688ebf 0x218c41982670fae 0xdbc436879d1ae2)) (q (w 0x115c1e083868faf 0x1fdc6f984db0b7e 0xe8c3db87b90fa2 0x1e746b887d70432) (w 0x115e1b7849b10da 0x29426d874b1009 0x114c26d45bf88ea 0x6043ba87f70012))) (q (q (w 0x16fc0d080f10a7e 0x8546ee80fb02b2 0x1d7c22b83990c0e 0xdbc23c806b00ea) (w 0xc8c6da83d70712 0x20cc3be87730f9e 0x1e743ae8d7110c6 0x17842ed849b10da)) (q (w 0x114e370886b1022 0x1d7c6ee82150c0d 0x11e40ac807501f6 0x36d41eb838903a6) (w 0x1d7443188330f9e 0x21b43b9849b0f3a 0x406284530dc2 0x21ac40885db0bc2)))) (q (q (q (w 0xa8615080fd0dc2 0x1ec6f08d3104fd 0x1dcc07e83230542 0x1e743ae886b0fd6) (w 0xa8600086e110da 0x1682229c6530c05 0x355a22bc5210912 0xa8407e80011b0a)) (q (w 0x1a7c21784bc81fb 0xa862e680c909ce 0x306226dc01b07c5 0x1c41228267054e) (w 0xf0418b847906aa 0xf5c1dc836f141e 0xe2443687cf0f3a 0x41918db50dc2))) (q (q (w 0x607e8933140a 0x2caa07ec4730de5 0xadc6c88dc51b2a 0x16fe427869a8a7f) (w 0xadc6e28d950f65 0xbb43e7877307f2 0x126c54e475f85ea 0x176c6c88df501fa)) (q (w 0x1d7c418887d0bc2 0x1d7e2b182f505da 0x36541df839b0f65 0xf641fc82b71b8a) (w 0x20c43e7877307ae 0x5723d9c5630bb6 0x347422e47b99476 0x1f4607682630e66))))))) (q (q (q (q (q (q (w 0x1fd23ebc6d513c9 0xbd43d347f5871e 0xf0454e47f785da 0x368a402c3d70736) (w 0x5c42640018002 0x2cae4f4801b0022 0x2c8e2ef8b230885 0x306638886d90d35)) (q (w 0x27b2698c7c514b6 0xac26abc0011afa 0x243c6b4cd7903de 0xc341838ba09afb) (w 0x13dc0f782b103ce 0x1d8c6bc80751146 0x27b45118947121e 0xee41cd8827149a))) (q (q (w 0xf641ce88f107ae 0xf126c2c8310f9e 0xc345d043c58f82 0x251c0f782b103ce) (w 0x451a47c19446 0x361e3fa8a9c9743 0x20c441387cf1be2 0x19ac23788089b27)) (q (w 0x276c6c985e11bb2 0x26ac510894515d6 0xfb43e78d868cd7 0x16c42f08ba51062) (w 0x2c1c3fa48098b4e 0x132c4044d879bea 0xbd43358a9d00f6 0x28844a282fb05da)))) (q (q (q (w 0x16c42d18d871356 0x2c4c13548098b4e 0x91c6ccc3d71b27 0x1ca41cd8a9d0782) (w 0x21f4080810f0dee 0x376403a8d8317de 0x19aa123cd870fe6 0xf641eb839b0782)) (q (w 0x91c2688df10f8e 0x361457585e113b6 0x26ac5108945138e 0x169c2d885a3145a) (w 0x91e4f685b51012 0x1dcc3ce8d4704fd 0x2e9441883f307de 0x316213fc07b0bc2))) (q (q (w 0x1f1c3e48a4d171a 0x19ac40283d88cd7 0x91c03d827f0996 0x16c42d385b51012) (w 0x26ac51089450646 0x91e6c3831713da 0x128c27b8765138d 0x1a2434d86c3093a)) (q (w 0x1ea4388884f0db2 0xbec17683cd1146 0x28b4510894505d6 0x4d40e143cd8736) (w 0x38406081df135a 0x13dc0f78dad0162 0x1d44e388a31b0a 0x1d8c6bc806900f6))))) (q (q (q (q (w 0xf341eb83c3121e 0x2c8447886f30cbe 0xe6c3e78a4d14b6 0x20944148389073a) (w 0x176c5b88831104e 0x2e8438e8d87048e 0x28b44f685d51aae 0x450586ef018a)) (q (w 0x49c53e8cfa83bf 0x369a123ca610636 0x147c290854d084a 0x26b409380f91916) (w 0x298418b8531159a 0x1f3c1e943cd89fe 0x1fb41de838d0cd7 0x10642b48441153a))) (q (q (w 0x13fc6c5853711e2 0x1a6e4d58a21128a 0x29cc28a80fb0f79 0x23c43f283af03de) (w 0x276c2b283ef1b72 0xbb417a88a30d36 0x1ec505825f05f6 0x11e234dc553138e)) (q (w 0x14da23cc7cf1a56 0x36e420c89db09fe 0x1a6c23c87ed0882 0x271c03d8a0b0bae) (w 0x243c2d385b10b46 0x2c942f0469b8b6a 0x2634217819e8e3b 0xfa440b85950b06)))) (q (q (q (w 0x2c840af843f01f6 0xe341e987c90eda 0x2a741de8d8b11e2 0x14dc20c871d0996) (w 0x26ac510894509fe 0x1d8e17a82ed00f6 0xfbc29a841916a5 0x1e9a3dec9c713b6)) (q (w 0xf641de83c10732 0x1543e8480587ae 0x2cc40ae815f04d6 0x23c440287c90eda) (w 0x1fbc21f8d8b07e6 0x106426587ed1062 0x1d8c29b827f08f2 0x1a6c3de850d09fe))) (q (q (w 0x28d42d885a70b6a 0x28844a283230b46 0x282c0ef8a331356 0x44f689c700f6) (w 0xe3469883d284ff 0x212c40a83bd0af2 0x1a6e3d287a1153a 0x1d8e2ac8d8b11e1)) (q (w 0x1a6e23884c10d36 0xfa43b98dd7102d 0x1ef62ef8b231062 0x28844a2850d0d36) (w 0xbd42a98a331356 0x271c03d8a3505da 0x57c15b8dfa8d37 0x180a3e8c7730236)))))) (q (q (q (q (q (w 0x13046de87d11076 0xfbc4788b23075e 0x276c2b085650aaa 0x26ac51089450d36) (w 0x271c03d8a0b1466 0x1546fd469b862e 0x5740af875d04d6 0x20143e4876d1662)) (q (w 0x1e843f788150af2 0x2514286876300f6 0x282c51989ab1442 0x86415686088ec7) (w 0xf5c1ec83bd0746 0xebc3db8c590f92 0x15541f788f10f42 0x13043b189db0aca))) (q (q (w 0x20c441d85df08e2 0x2884191869b08f2 0x1ec5058a331356 0xe8e51a8317138e) (w 0x1f543a684a50179 0x1c741f980570e4e 0x3b43c087cf174a 0x20c43b9815d02be)) (q (w 0x3062252c07b0bb6 0x1e9454e884b077a 0x72c0b985408d37 0xebc2cc83451a42) (w 0x2cbc12c819e8ec7 0xf0c1aa8d7f0236 0x288c4a289470772 0x57c07683171356)))) (q (q (q (w 0x3b603d877302ba 0x3b41e981970a81 0x1dcc0af87cf020e 0x2dfc4ed40ed80f6) (w 0x1a6c07688f10ec6 0x3ec25284c10996 0x57c17d82ed05ea 0x1dcc23c8a7314b6)) (q (w 0x176c4188827104a 0xc5c13f8a350746 0x26ac510894504be 0x77c51980c513da) (w 0x44e3807b1416 0x1f041e3829a81db 0x7bc158830d060e 0x41e511894709ee))) (q (q (w 0xf041558007014d 0xf5c1ec80d901ae 0x302a003c7c90ea6 0x3ec6fd834500aa) (w 0x2cc40ae815f056e 0xbec003811b8eda 0x35e408388a300ea 0x1e844788745075e)) (q (w 0x25142eb85610aca 0x168c18b89ab1442 0x36bc4ed85a70b62 0x1e51985b5121e) (w 0x682083cd79020d 0x35fc6ec80f108ea 0x1df441381590bc2 0x144c4078a730ee6))))) (q (q (q (q (w 0x228c08388f10216 0x2514038806b00ea 0x28b44f689ab1442 0x35a0cbc90f0876) (w 0x14c08388a305f6 0x140858d7f11e2 0x29cc0ae815f056e 0x20c441387730eb2)) (q (w 0x27b44d589450bc2 0x351447841a1921e 0x228c6ec810707ea 0x10ec51689ab1442) (w 0x1dc4029815c84ff 0x9b4155879b01aa 0xef41e08215070e 0xf5c1ec83450e52))) (q (q (w 0x1d4c07d8101021e 0xc8c62c8bef0f92 0x251447883af05f6 0x276c18b89ab1442) (w 0x57a158ca331b5e 0x42c40283a39802 0x13443f987ef0562 0x65c0d0827f05f6)) (q (w 0x243c6d789db000e 0x168c2d885a70b6a 0x27b44d58a21128a 0x1c42003ca33145a) (w 0xf0c6ca83710952 0x20c43c087730f9e 0xbd4176882514b6 0x28844a282eb1afa)))) (q (q (q (w 0x1c2a0cbc8f11356 0x9fe18381a1955e 0xa746d68d730cee 0xe1c0838b4703de) (w 0xf0c1de83c1121e 0x65c1eb83d90772 0x251c19188310f9e 0x276c5118a21128a)) (q (w 0x228c27b8071079a 0x28cc47883af00ea 0x1f3c3c083708563 0x1c46ca8711110a) (w 0x11e61e182f505da 0x1da4252ca5b0e21 0xbac6be83c308f2 0x228c4d58a21128a))) (q (q (w 0x2a34388447980ea 0xc3413f44d187ae 0x7bc6d68d730cee 0xf0c4878107168e) (w 0x228c51189470772 0x134213fc3af00ea 0x177c24e849f08f2 0x1d445184f70562)) (q (w 0x276c2b288f104fe 0x11e65198553079a 0xf5c17682f50d35 0x20c441287cf14b6) (w 0x9fc23c8dd90bbe 0x15542b0856511e2 0x26ac51089450aa6 0x276c21d8a33145a)))))))) (q (q (q (q (q (q (q (w 0x263223cc075079a 0xac43a9c59b0b0e 0xac64788a33092e 0x2f40f78371121d) (w 0xbac17682f501d2 0x1ca43a788a31442 0x41a3a7c9451356 0x9fc487859b1b5a)) (q (w 0x34843a783d70786 0x23c41d783450562 0x2ea407d81010216 0x20c43e787730f02) (w 0x228c27b84790bb6 0x1a4038806b00ea 0x28d400383171466 0x3140ef825f145a))) (q (q (w 0x27b407683cd13b6 0xada083c0011416 0x228c41881970ee6 0x36541b8419785f6) (w 0x1f3c3b98781056e 0x243c1e18711110a 0x177c24e849f1ad2 0xbd445184f7032e)) (q (w 0x251417582fb05da 0x65e47889ab1442 0xe1c122821904c9 0xee41de83c106aa) (w 0x1f3c3ce83d707b2 0x352c35e81a084ff 0x243c6b4830d060e 0x132426888a30786)))) (q (q (q (w 0x20c42ef84bf093a 0x23c41d7819704fe 0x251c19185530aca 0x28cc5118a21128a) (w 0x6861e689db062e 0x57c085819704fd 0x6842ed88310ee6 0xc5c51089450646)) (q (w 0x1a6a0cbc3cd13b6 0xbb417a8dd914e2 0x14c06a41a185f6 0xadc1ec8dfb0556) (w 0x1dc43e5815d02be 0x9943cd87990eae 0xd543d482450432 0x11741dc83bd0782))) (q (q (w 0x376408d87c907ae 0x68413f88310bbe 0x15842b288f1075e 0x28844a283230aaa) (w 0x35618b8a331356 0x1fe41b8874d0179 0x13dc6b4890f1b8a 0xbec17682f51146)) (q (w 0x42c478827f05d6 0x29cc0af82b7000a 0x209c3e787730f02 0x65c06a85db1062) (w 0x1c1e689db020e 0x28844a28323062e 0x77c51a8a0b1356 0x44f680c5145a))))) (q (q (q (q (w 0x14d2000c0ed0876 0x1fa422140079b5a 0x1e6413640c58ede 0x3b627f8de281ab) (w 0x16d4083c75f0f65 0x270449189cb0237 0x1c320cbc07b1316 0x8fc15e80fb1b2e)) (q (w 0xc5c5cc8bd30682 0x77e66f81a186b6 0x272438989cb0b6a 0xd6c12f8c31032e) (w 0x2bc67f419780f6 0x2c186813f03de 0xf1c12e829b0026 0x2f9c6728b5506a2))) (q (q (w 0x18ac57589b7032e 0x2494646825f02a6 0xd6c18b807b1386 0x9fe1be8d52832f) (w 0x1b442a582ab8dda 0x13fc389862b0bfa 0x1c4c37242b18dca 0x30c408389c906e3)) (q (w 0x168c4c589c11246 0xd6c0cb82b1136e 0x1ec12f89c3062e 0x37c0578b94820f) (w 0xa6c5d4830d0aca 0xf1c0ee81e101f6 0x41c5f38ce516aa 0x65c2d182b1136e)))) (q (q (q (w 0x1a412f831706b6 0x1ec4e18925191a 0x14842448412820f 0x3409381978a3e) (w 0x41e083800086fb 0xc5c1ad82b115d5 0x272438981de870f 0x23fc4e585b50236)) (q (w 0xd6c4c589c11246 0x97c4e18387136e 0x2e6410a826883bf 0x1e643e483d30712) (w 0xe1e0af876f0eda 0xd441dc80fb048a 0x270c4928be716aa 0x77e0ef835b062e))) (q (q (w 0xf4c1e6cb510f8d 0x350407d83410712 0x16d451b44798ac6 0x8fc5cc46bd9222) (w 0xf2a3a6cb5d075e 0x339467b8cdf1922 0x1d3e4eb892917ce 0xd6c5cc8bd3047d)) (q (w 0x2f9c6408cdf0ebf 0xd6c3d9c25f0ec7 0x1f061ad86e48f6f 0x283a3e8c3a307ad) (w 0xe245ef47d58db2 0x9a41e987f9842a 0x1dbc3b687990f92 0x275c5aa80fb02be)))))) (q (q (q (q (q (w 0xd441228be70772 0x9a2402c31706b6 0x3ec10a815f17ee 0x289c5c28b551732) (w 0xd441228ce511e6 0x19e43834809862e 0x23b2425c29b165e 0x1b1c425828f0e9a)) (q (w 0x18ac12e8c950a6e 0x351423c88090e26 0xd6c1a88ce507de 0x2f9c1e383b9062e) (w 0x212e12f8aeb100a 0x281c5aa80fb070d 0xd441dc82451096 0xd6c3db8be70a12))) (q (q (w 0xadc3944387862e 0x2bc2425cdc51b2a 0x2a3610c839b0cda 0x36340be85411049) (w 0x1e9c54e87770b4e 0x2a3408084c10996 0x35142b18d41174a 0x360c407851082fb)) (q (w 0x158c6c3817d05da 0x5745f4851082fb 0x41c1c381de8a83 0x196c36843878002) (w 0xc5c27f82b10cba 0xd6c3a742b186b6 0xac449488050562 0xebc47642b184be)))) (q (q (q (w 0x202438981a1165e 0x97c1f784791a8a 0xee418b835b19ca 0x132c34d41a197ce) (w 0x177c6c6849d05da 0x1f24414871107ae 0x57c3b4876d14b6 0x2d5414d80fb053a)) (q (w 0x2814499899b141e 0xee41e381a1140e 0x1edc5f3850919ca 0xac41ad85a30d56) (w 0x5c3df41a183be 0xac62b58b7083bf 0x122423cc0110825 0xe1a3a7c51f0a42))) (q (q (w 0x41e08380010342 0x6862b5839d1611 0x1fba1c3cb7707a5 0x1fca3bbc5b10b4e) (w 0xf3a3dbc5b10b4e 0x6c6dd48059626 0x106429948ed9456 0x2abe3cc8268951b)) (q (w 0x2bc638983af1585 0x34f410a83ab17bd 0x2cc45908d3304ce 0xa6c3e387c914e6) (w 0xee41e3824507ae 0x97c5f38ce506a2 0x2c961ad831705fa 0x1f343b688110a7d))))) (q (q (q (q (w 0x13441eb86910f92 0x30c42da853f8786 0x26dc5f889cb164a 0x270c4c582fd15d6) (w 0x271449189c1124a 0x2d4e12f807b137a 0xd425c6cbf702b9 0xee45cacd99048a)) (q (w 0xc5c1ad8a411743 0x2764605c2fd17ef 0x271262ccaeb1833 0xe246d04c0b9816) (w 0x360c539883307b2 0x36e43f687e50f9e 0xbf42698a0f1923 0x8545574cdf9462))) (q (q (w 0x9140af8b990ede 0x33941a880fb165e 0x2d546a2817d1012 0x24341f7831706b6) (w 0x28744a08a1f1286 0x337c0008a09134e 0xd6c5a48b949013 0x32444cd8d83062e)) (q (w 0x337c40482fd09a6 0x74c0ae48098002 0x1fb43e7877307ae 0xbf41f78db91646) (w 0x2abe5188a0f09a6 0x23bc3a68c8117cd 0x46c1ad8d45145e 0x269c50e894107de)))) (q (q (q (w 0x1d360e7825f1412 0x1d3417e84d31575 0x2abc2da874d8786 0x2d4c62c8c0b1012) (w 0x192a5a9c001020e 0xd6c18b84ff1972 0x272c29f8c3098b3 0x31644db8b2517e2)) (q (w 0x24944e1898b05fa 0x26f44e289231382 0x2e8a29fc25f00f6 0x316460c4b258276) (w 0x2aba5f8c53f04be 0x2fc400088090e9a 0x2d4c2d1853f1816 0x363a083c1070002))) (q (q (w 0x1f2c5988b2110ae 0x12ac27d453f8f92 0x20262b185da8e9b 0x2abe108820d067d) (w 0x177a5a9c4190a6d 0x14ca5f8c15f1476 0x158c5a84c0b886a 0x4e409d801c9833)) (q (w 0x316641986029863 0x136e212842b09b5 0x287c00d80171091 0x33ee09383e299bf) (w 0x298267fcbb30bb9 0x2ec41ec4a6189fe 0x34ae1cd86691763 0x14d2698cb0707b1))))))) (q (q (q (q (q (q (w 0x17342974d338852 0x49c6184d3d884a 0x8445af846a9863 0x2f826a2c3e707c6) (w 0x196c2fe4be18eda 0x196e1ad80008bfb 0x14cc284824707c5 0x13fc32d825f159a)) (q (w 0x33b2123c10714c2 0x1b644ef4d538712 0x23a26b4c9d31aaf 0x35f647a8d738db2) (w 0x2e8c5cc83af027d 0x4fc2cd870a9b07 0xae453e82bd002e 0x17346c1823f051e))) (q (q (w 0x2b3429a86c70a0a 0x97403280130016 0x1c7c3d98ce506a2 0x97c2ea8153062e) (w 0x432d86310c82 0xd02083c247020e 0x13ac227413f9a5e 0x1f02123c08d0806)) (q (w 0x280a083c001020e 0x141c1f2465b8db2 0x34be05881cc8f67 0xc1c6c1c0c701c9) (w 0x361e1ad87629b0b 0xd026c5c3c9194d 0x6826c7c139170a 0x46c0be41a197f6)))) (q (q (q (w 0x363a08dc07b07de 0x238c08d89cd19ca 0x24ac49689e90342 0x278c4dc89e71326) (w 0x41c1ad831713e2 0xdc44f7411b8002 0x41c000835b0236 0x1e746a38ade8237)) (q (w 0xf0c5a48c910ee6 0x134c17e853f07ae 0x1ec4f8811b13d6 0x264c49583231372) (w 0x279208dc10713c6 0x27c4318817d8db2 0x608380010236 0x1b92083c10b11c5))) (q (q (w 0x30406f411b8e3e 0x14fe1e184d08343 0xe2454c4adf8b6a 0x291e2b18a469533) (w 0x177a5fdc7e30845 0x3246260843d0942 0x3ba178c2f10ff9 0x36c4c740ef8712)) (q (w 0x351e24584128ffb 0x262a6cbca4d1bed 0x36761ef83dd087a 0x10e26cfc5b30bbd) (w 0x1bb230dc61b0966 0x20444354da18702 0x36de26a85de9b4f 0x33a6ddc4df0bed))))) (q (q (q (q (w 0x36f60f381e505ca 0x2e26e2c7150dc9 0xad401e8491037a 0x322a0dec0e101ce) (w 0x179456c42b58852 0x2b6638b87048923 0x26826ebc58b0a49 0xfbc39c4dd98c16)) (q (w 0x37764aa81708e73 0x1bea6efc8570d6d 0x36ac4da4a839506 0x2b5c28b4dab89ae) (w 0x33a620e8ce88a2f 0x10e26f0c3ef087d 0x14cc2e28de380be 0x10745934de58a62))) (q (q (w 0xd4402e816c9bd7 0x37ce1cb8c709be3 0xe5c3308c750df5 0x38c35f874c9bef) (w 0xf2c23180b905b6 0x7742e88c81040a 0x194031831d06a6 0x14c45668c950862)) (q (w 0x2dc205cc4ff0a66 0x177a3a6c56b0742 0x29cc6864df99b4e 0x37f604481709a1b) (w 0x14ca6ffc5651751 0x136435c4e0395c6 0x381e04383e49c0b 0x382618084d91769)))) (q (q (q (w 0x382e2998419164d 0x14c4706c4b10871 0x5ba707c5070a66 0x1c42708c07f03e6) (w 0x2ecc2f04e138d16 0x2240b64e158d6e 0x11c307823e9c2f 0x1c8c3e983fa9c33)) (q (w 0x2d8e5b186fa87f7 0xd0c70dca7d047d 0x387e33f870a9c3b 0x37f2067c0cf03d1) (w 0xb9c1714e218252 0x388e27f853285c7 0x389609d81271025 0x147269ac3ef1a69))) (q (q (w 0x101428e4e2789fe 0x38ae03b8cce9c53 0x2cb2716c58b0e19 0x171c3b14b2d8756) (w 0x38be18b8c950a6a 0x1bea718c3ef0a31 0x159c3338b6f149e 0xe6c13083d8949f)) (q (w 0x38ce29d851284c3 0x1ec271ac5fb0da1 0xe5c4ce42838506 0x1474022851e9c6f) (w 0x38ee69f81589c73 0x10e2588c08f1621 0x36a71ec6470c66 0x4240ac4e3f8ac6)))))) (w 0x1c83 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,1531274456545304595),(3,9150553446643297149048),(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(92,42705993156720239372944747642127179908),(95,3579091736498750930966),(98,1265555480655724552),(103,549707644132965457774102315142),(106,1914056232663285768),(109,186923151433795),(118,1040453574143418569),(119,815249400095285269),(126,1711436584052203597),(131,7895909072374262341653),(141,1135044011402985656),(159,846777897163571333),(188,17613853160286055090968586459025743899),(190,126458199531606),(197,9224371956933029240979),(198,837758051981418645),(203,8412674679794329354372),(207,136354877923448),(208,53198639737299335484866695),(211,544759509646406076895413289100),(222,66800826099900788803485832),(234,8634103167071704154212),(239,70730204155725630730969234),(275,10773348923201055662084),(276,10773348927599370608644),(285,810742502202318980),(286,1026919682631073957),(287,1026915284316102788),(288,1026919682362613892),(289,1026919682631049348),(291,923348437818286213),(294,1324114368627269638),(302,1035923583082487942),(304,1711543788650594349),(305,1703885830509216145508482672541700),(319,9261292448533922095272),(321,169876224393236),(322,120960574963781),(323,14794766160564486242338),(336,8892371093253319286929),(341,76171587928187214358814888),(344,563003286043983901),(346,127008023060627),(347,1261054627659587589),(358,10551960975468025602070),(369,131403989008559),(372,8781442908838572581009),(376,175925014814737),(394,1080968925809049744),(396,2515288693821595319438654726225964),(403,2287666510257906286612),(438,1771072098453726330888),(440,139104932995256),(442,1878035133500973082),(446,8412674679794329624723),(449,124258908332187),(450,187470759501844),(451,68726725001276),(465,176473294143496),(468,9335106447525364908189),(482,14757962747159198941214),(486,176477790969924),(490,228702579818544),(493,80273342496835),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,124804368744580),(508,175930249535519),(509,2028429149014349121198275170451460),(510,11953940565911115702276),(520,954875284611965060),(521,1026932878649892996),(522,1026937276696404100),(523,1026937276964839556),(529,12027736550504854511622),(539,963883583378350214),(540,1035941177416278150),(553,195720251220036),(555,623989487800172860193413234836),(557,3088713),(558,15053020595190753755202),(560,923326993851793540),(562,932334193106534532),(564,986377388634980484),(565,119860593524899),(572,70730573144651400432124101),(584,9335178524913900683425),(594,1860056472475123774),(616,572017632124321840),(621,579421832775745762476176982148),(644,1507491),(645,981902380739747986),(651,1932094823381630996),(661,180871340670984),(671,572017632124207135),(672,3394583752915957235720),(735,15053047628335000698926),(743,1008928926440472731),(766,15436906723),(768,16912449657),(781,131405062922374),(782,1261048030589820948),(813,126459139055716),(821,29058646076),(823,13429788193594314162220),(824,13429788191944442740780),(834,1080994217999302828),(835,1135039063399170220),(843,2576140873485644109582156943425570),(845,4259615214973086965939501976721855833262358562),(846,13503584176538181550126),(850,131957436235950),(851,131957436039342),(852,131407076245678),(862,1134993975838253151),(886,138555311210682),(894,9482765988852080984242),(910,3579082725450735730696),(913,14351864145614343290884),(914,3726481016211246317576),(915,14499438098204019703812),(916,14647012050793696116740),(917,68725651185684),(918,14352044302795457003554),(919,14942159955973048942596),(920,3318039),(921,15089733908562725355524),(922,945855437886095507),(923,229252201357332),(924,4612140932572992053308),(925,563000536660877337),(926,3547445),(927,3468379737509561810952),(928,3318025),(929,3350793),(931,127008023158985),(932,3318029),(933,3350797),(934,563003286043926557),(935,579424855201015800836289790100),(936,3318031),(937,9335169515514481582200),(938,3481873),(939,3514641),(940,3547409),(942,10920927381589449711621),(943,9187505472788638302376),(944,208915598762076),(945,9187505470589615014046),(946,12101424440460527869977),(947,1153060608666992819),(950,3449113),(952,3514649),(953,3547417),(955,122408425186410819356295234),(956,3350811),(957,3514653),(958,3547421),(959,3383583),(960,3547423),(962,3252517),(964,3350821),(966,3252519),(967,8117535783463230546077),(969,3350823),(971,2892073),(972,3481897),(974,3547433),(975,14499618255385133416482),(976,14352044320389790793794),(977,14610298719827390726178),(978,14499618272979467206722),(979,14905446625006743552034),(980,15089914065743839068194),(981,14362673192),(982,3121461),(985,968389929234120836),(986,14794766178158820032578),(987,119688342092277903713206338),(988,194065480204296),(989,120960574963733),(990,4462662491399139192998255449546760),(991,108312969494662),(992,17181909173),(993,80273342496803),(999,3547457),(1000,279249566853922824),(1002,15301664868),(1003,126458199482454),(1004,3318085),(1007,3252551),(1008,3318087),(1011,3023177),(1012,3481929),(1013,3514697),(1015,14942340130748496445506),(1016,3187055),(1017,14610298737421724516418),(1018,175930384293947),(1019,14905446625006944854050),(1020,136901344862245),(1021,12433582936723997425730),(1022,186931204554819),(1024,3318109),(1025,80273342496875),(1026,163281637965872),(1027,229254349103124),(1028,1585335794821480533),(1030,12950091770787864870978),(1032,3514721),(1033,756685010740740136),(1035,990910129817288852),(1037,1026900988382969956),(1039,900800198816596040),(1040,2555846082063747991168796903096350),(1041,954843394345042004),(1046,176478126571600),(1047,1134987379439861884),(1049,3416421),(1050,3449189),(1051,37782658488106155097006109),(1056,80273342496894),(1058,2629753),(1060,1080944183911415920),(1061,983009019136208714960434618393),(1062,963850593599782998),(1067,3481969),(1068,1035908187637710950),(1071,684627416702812184),(1074,1153060607593251003),(1075,136904969158728),(1079,1008886589873487968),(1080,810728206269186100),(1081,229256563884092),(1082,1053969319149895852),(1087,1724940787072499760),(1088,77380587593326035388244168),(1115,38884340957047103400135936313234882695),(1130,1387164214124421140),(1134,940903649198873063455611125820),(1142,119860593524862),(1166,13134568224770857803817),(1168,1387164214594281513),(1183,138548934582325),(1194,68915560935102388437680265),(1208,1878056573977665577),(1222,1117012568181407864),(1224,1878069771674361892),(1226,46732801343517),(1228,4612194980714644938788),(1230,4612194980714644938793),(1232,77380587633869427754893516),(1234,633901773527709959895014596805),(1236,77380587588826834210037908),(1238,1116972980930379896),(1240,25300549692),(1242,13577366650332836864017),(1308,15772049460),(1309,2892057),(1310,3579091739243838603272),(1311,828761848849604741),(1312,12752191669),(1313,563009333559468052),(1314,196271215050844),(1315,37783101282034714451451940),(1316,3023205),(1317,1387155418501259289),(1318,3416445),(1319,4612194978516762697788),(1320,563009333559541852),(1321,8855473082259450224692),(1322,1026930674659663941),(1323,138003474981012),(1324,9445872506202152935572),(1325,3383679),(1326,56826191963905616159858828),(1327,123709488226505),(1328,968391031363379333),(1329,3121521),(1330,1387141674135953433),(1331,169328347684889),(1332,1013411081899679880),(1333,990909030104211609),(1334,176475173322772),(1335,1135011022027194523),(1336,210562987049040),(1337,3416405),(1338,187473242849360),(1339,176478126587984),(1340,20737146940),(1341,169878707732528),(1342,828761849185280148),(1343,1337624618223345684),(1344,127008023134409),(1345,37782916774054982498877460),(1346,123709488251039),(1347,194067829268500),(1348,990909030104408265),(1349,122060220735623),(1350,14430126151),(1351,7010478906672380321934),(1352,1445688469291827220),(1353,689132662241525788),(1354,8191070527389791625358),(1355,7464798320405253933127126395519024),(1356,7859141737249454137405),(1357,689132665060360244),(1358,2150158270771006118241827568320546),(1359,101167016517767),(1360,846777897163399315),(1361,959370087072440467),(1362,7933005284632488460420),(1363,120960709206164),(1364,12752191635),(1365,9445872513898734067869),(1366,16643981399),(1367,103366442524835),(1368,21476401200),(1369,1139527817807241364),(1370,6198831174628346757150),(1371,103366442524820),(1372,23689936944),(1373,436900846270660656),(1374,1053947328648847525),(1375,3416373),(1376,9445872508950931939516),(1377,9445872508949925167261),(1378,113260906021007),(1379,2793781),(1380,187470289600532),(1381,382843355278901268),(1382,118211594494087),(1383,1139511872942481556),(1384,229253879201812),(1385,20737130544),(1386,3579082728199984545812),(1387,3514709),(1388,9335178533710866424028),(1389,725165861937872926),(1390,1153060607593250925),(1391,572017632325533727),(1392,123709488152735),(1393,14161477798),(1394,9335052421375286984858),(1395,9445872500154973159629),(1396,77379886544987041975279776),(1397,14899929301),(1398,209460992057364),(1399,563000534983155732),(1400,9335174030109158318237),(1401,169882935853116),(1402,4612100382582011887636),(1403,270245117921886228),(1404,4169419057209629024276),(1405,1711436584387575837),(1406,176475643224084),(1407,905311496300560529),(1408,563003283292323869),(1409,136901613223960),(1410,1121512867863625752),(1411,3121473),(1412,68725651259452),(1413,2531625),(1414,101165338525717),(1415,98966516506685),(1416,6789163015433608175749),(1417,2629929),(1418,67707742001203571661725838),(1419,9445818456959444811983),(1420,10201260056),(1421,66498779337604652276875317),(1422,117112082825309),(1423,175930383663135),(1424,3449161),(1425,3579091732649990455304),(1426,1121513417351659653),(1427,3579091732649990471688),(1428,5608458756888971116553),(1429,981902380337037398),(1430,1031425481885720733),(1431,9335106447525834768546),(1432,3449129),(1433,1337631218984419376),(1434,117657945759768),(1435,235851754487888),(1436,229256563753020),(1437,13134568224769045602309),(1438,194072191664188),(1439,563003285909930044),(1440,169333179719716),(1441,101167217803412),(1442,208915598639157),(1443,1139531116677685405),(1444,130568674500334762670415920),(1445,106397278614312723568787504),(1446,71333560125763488272449669),(1447,1603336997244936233),(1448,229254349103172),(1449,122060220809287),(1450,8633904988344181579924),(1451,1139511872942481555),(1452,10920927384338698674214),(1453,1053940730773733538),(1454,1139511872942481541),(1455,1139534965237235890),(1456,1531277205324603421),(1457,4612172460519632535612),(1458,1387177410411536409),(1459,563003285439946777),(1460,169333179719700),(1461,34088887427092),(1462,1531274456545533977),(1463,1585329197751697481),(1464,563003286044246076),(1465,563003286044246069),(1466,175929444253737),(1467,176480005750844),(1468,2695465),(1469,238045945298952),(1470,1585329197751713809),(1471,1531279404817883209),(1472,810733700538114069),(1473,37783101282028116576018457),(1474,8633927506343123763357),(1475,27808430126430261910773785),(1476,8191210155471317229725),(1477,117659824807988),(1478,163279154626568),(1479,8855464086055177527368),(1480,12101392913613734617113),(1481,8412616116498780954676),(1482,6789203493946868965384),(1483,1878069771674361916),(1484,103366442524836),(1485,12101573072442572193800),(1486,99136086609449551411879961),(1487,1387155418031357977),(1488,7047484996348241321992),(1489,136901345706132),(1490,3579082725450735714312),(1491,15385039467768931754009),(1492,436900847076155412),(1493,436899747094724628),(1494,12101573072442572193860),(1495,4169401060405453332500),(1496,563009333223718960),(1497,3023201),(1498,4169450602750603296816),(1499,1589814653826416708),(1500,34155881083315910609543238),(1501,12101519022650443767878),(1502,1157562001888608368),(1503,77380587498728999045275796),(1504,75566055071195379098968221),(1505,153940822007828),(1506,1531279404348022804),(1507,3579051200253008257044),(1508,2531609),(1509,2924873),(1510,10920981453922841731110),(1511,154487558414356),(1512,2924841),(1513,136901815607429),(1514,2695449),(1515,34155733401264832295149588),(1516,34155881083317010121171014),(1517,900799097895395409),(1518,66497856775238581375606917),(1519,136901815607460),(1520,18858098736),(1521,756683907134595081),(1522,3579082725447514095624),(1523,16711663797),(1524,2793753),(1525,154487088513044),(1526,1531277205324800068),(1527,414377896640151560),(1528,3579091732646768836616),(1529,16912449623),(1530,16913186940),(1531,1121495816239128584),(1532,1585320401457291293),(1533,15053002578593220976646),(1534,563012082002788393),(1535,1387155418031349785),(1536,2629913),(1537,270242367599198228),(1538,279249566853939220),(1539,12080308276),(1540,14362771508),(1541,127008023134343),(1542,16107880560),(1543,10603913246),(1544,11275001896),(1545,14227791956),(1546,117112082432093),(1547,117112081981461),(1548,1878069770600489028),(1549,176473294159880),(1550,4612194978517769330748),(1551,208915598770229),(1552,1261037034399662085),(1553,10920927384338228887560),(1554,66497856775239681491239059),(1555,62870636653085369849487502),(1556,105007387418644),(1557,154485410668564),(1558,72845455256526777146785932),(1559,1031445275242299525),(1560,959366236432547868),(1561,117659019501608),(1562,89464237222577360865640473),(1563,963862685744357416),(1564,13422485576),(1565,7748434239113395339411),(1566,7859258829189223260307),(1567,194065480187912),(1568,194073801728008),(1569,810701265616691252),(1570,235299515310100),(1571,136901614051380),(1572,34155733495849772466618390),(1573,125358687903844),(1574,15302574180),(1575,4868332964281059952614886513688712),(1576,66499000599473590939918484),(1577,3579082728199984422941),(1578,436895898468261917),(1579,68725181423645),(1580,229255422976068),(1581,34088887427108),(1582,1711436585461653596),(1583,129207515136084),(1584,414377898989232148),(1585,175925887311889),(1586,4612194980716322660377),(1587,8302025743298779676831),(1588,8302034753246746697888),(1589,118211795779732),(1590,175930249445405),(1591,4612194980716792684617),(1592,1711436585461653564),(1593,231454446231620),(1594,209464213676100),(1595,136901949800601),(1596,113260906135695),(1597,2693440830086247030804),(1598,10920801280799883444249),(1599,1531292598487195668),(1600,12819210398),(1601,37783101282028116576272420),(1602,1135012122142802076),(1603,1013428127752904902),(1604,123709756727494),(1605,14430027923),(1606,900799093062967305),(1607,2302073),(1608,12987985061900918005828),(1609,9150553444994096554104),(1610,109413756452999),(1611,1607825203843858440),(1612,66497856833789775383339156),(1613,9482639886410763673736),(1614,8486470663287348805800),(1615,8486452634594114289798),(1616,828754151395762311),(1617,6789217068524942598277),(1618,11363757328497979400212),(1619,1040435979876712623),(1620,102767107283359978630840340),(1621,9445746393866908729503),(1622,9445818456958974943392),(1623,9445746390018416705693),(1624,9445746396066401747101),(1625,1071983720075149383),(1626,1040455766186188839),(1627,127006949179570),(1628,1040449725516939442),(1629,3481957),(1630,101165808427141),(1631,4169450589554852831249),(1632,12349489215),(1633,8707854109071897624645),(1634,75564874335441879278280861),(1635,9445858995404277252220),(1636,8855473099851636269140),(1637,959382182505652377),(1638,4612194984565083340848),(1639,12101573059248096681992),(1640,968391031027835033),(1641,9445800442560800989344),(1642,12101424440460393652241),(1643,127005942497415),(1644,1080943083862237225),(1645,8191210148874247463057),(1646,74961555258889419034435704),(1647,8855419053362740494448),(1648,1711436583582269469),(1649,8449437547608159715461),(1650,12349513903),(1651,76473819410093777517641890),(1652,314470925933311835585707646984),(1653,131951059410985),(1654,563012082606768169),(1655,101167016493119),(1656,999900284091367583),(1657,1661896989560578108),(1658,66497856797758229383905413),(1659,1053943480022483092),(1660,71939277558301698171330705),(1661,64382642513860942950875268),(1662,9298239956233342033961),(1663,1661881595122647120),(1664,1126024163603161235),(1665,954848893111279751),(1666,5608458778881888428056),(1667,1139534415078768788),(1668,1153045214430232671),(1669,1116978477884440637),(1670,1878069769794920477),(1671,9445872513899338367173),(1672,2031703),(1673,25300549680),(1674,1135033560404377661),(1675,1135017067729715261),(1676,29058646064),(1677,1130533264211607716),(1678,1585336894333083677),(1679,9298185943824139460677),(1680,125355601207437),(1681,32988905996324),(1682,990910129817165981),(1683,14430027871),(1684,7464659628802952667877398832029704),(1685,563012082002690093),(1686,7047444454062500708488),(1687,66498484090639526938181777),(1688,25568968752),(1689,127008492937417),(1690,102762421323924269040902169),(1691,12101573072442572177416),(1692,29319845709414273399365657),(1693,3579051200253008257049),(1694,968389382498754719),(1695,1265562078530797588),(1696,3394583752915957219336),(1697,3394583752916225695752),(1698,626461136084909589234153734276),(1699,1067478469435760772),(1700,1080994217999302821),(1701,633901773306272447823716139170),(1702,17614360195764927671581866039235985412),(1703,14228070484),(1704,633901773084911518939671339176),(1705,851249056633888809),(1706,693309292636407484270724194324),(1707,14227923028),(1708,76472122102460217629556876),(1709,1026932878649893029),(1710,123314603042287727034376258),(1711,1139540462862303411),(1712,626470203840285498541820240044),(1713,16846086342),(1714,1261023840260128773),(1715,1585320401323122719),(1716,15436775508),(1717,1603343596529229865),(1718,175929444237353),(1719,202317723689008),(1720,162730942472227),(1721,126454307217436),(1722,3023129),(1723,968371786755506323),(1724,968373436358566035),(1725,1878051627853291597),(1726,15436316700),(1727,212945635287622766310694371332),(1728,1139527817807437981),(1729,62870636662092569238446220),(1730,72845455265533977341075596),(1731,1121521663688900766),(1732,1531277205727518788),(1733,1040432680939151519),(1734,1585336894333083733),(1735,579420320474669516182225436829),(1736,1585320401255964703),(1737,1445681871416770568),(1738,1261054626988498963),(1739,1878069770868981837),(1740,279249567927812104),(1741,846776247694557221),(1742,180333329383491),(1743,1585320400517718047),(1744,138555311210687),(1745,14362288214),(1746,7674777890300112208007),(1747,3088737),(1748,1139527817807634633),(1749,37783101282021519170609160),(1750,9150589481488032718968),(1751,76473708644076886600966264),(1752,572010484359102495),(1753,29058629680),(1754,8120664112),(1755,1585320401457192977),(1756,99135643833552435346219033),(1757,9445746397715132653728),(1758,67102983767833649421090950),(1759,186931808477204),(1760,435807185773826451725500874887),(1761,1585329197751697485),(1762,139104932864184),(1763,195728371449891),(1764,13577312604388126752847),(1765,1261048030589820950),(1766,7932996253789706584092),(1767,1603350194404761668),(1768,1603420021110743107),(1769,1585335794821406800),(1770,208924121587772),(1771,1139534415078654100),(1772,633901773896658357115890008261),(1773,118211393142943),(1774,564556275180358766082282168468),(1775,1914091971422060592),(1776,12101519022649973981192),(1777,1035941177416278153),(1778,8486515702034146590857),(1779,12101501004952929615880),(1780,122060220457095),(1781,31133418946813199999639560),(1782,9334903781143616667750),(1783,10920801276951391404057),(1784,828760198239912071),(1785,1711436585461653557),(1786,208915598639163),(1787,4612194980716792545333),(1788,207264452165712),(1789,1382790497486574173689316830798016512346079236),(1790,6789122479188067098757),(1791,436900846605934612),(1792,1603336998922854468),(1793,118210789048486),(1794,13577312604388260708369),(1795,63778253305456582278062212),(1796,508966138031079441),(1797,64987510873698122422886408),(1798,1035950523265114246),(1799,1035946125218177158),(1800,828749752879423623),(1801,14093884491596093440062),(1802,4169459609949858037808),(1803,828746454008995973),(1804,108313439436965),(1805,564556275180358766082617671812),(1806,68915560935102388437680260),(1807,9335178527112722612397),(1808,6789122481387425898629),(1809,14430150854),(1810,7859128219301800099880),(1811,120960709206212),(1812,1031445275242807497),(1813,12101573059248096747537),(1814,9445872506202488479932),(1815,616563056637840619019122835591),(1816,12544240884268099248148),(1817,1531276106215890964),(1818,1126026915805282482),(1819,563012082606710825),(1820,120960574963845),(1821,3394583752915957235732),(1822,1121509570268962950),(1823,1531292599292960835),(1824,1261037034668236822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751260,get4 s2751260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x390e08585650a31 0x26ca28bc5171889 0x15c406d4e458db6 0x391e09783da81b7) (w 0x1492724c4f30bdd 0x2eb2725c137080e 0x17d2726c3dd07be 0x2c22727c71709f2)) (q (w 0x31a2728c39d0ae2 0x2d40d34c698b8a 0x171426f85f09ca7 0x6c00883da9cab) (w 0x396608a832a9caf 0x396e1ee83df087d 0x1b8272ec3dd169d 0x396e72d845b88b6))) (q (q (w 0x10142904e5f80f6 0x398e36a899e9cc3 0xcaa732c5990e15 0x1b6c4c94e678e7a) (w 0x367426989a69cd3 0x266c31e86371316 0x202c3f48cbb1cba 0x5a26cec3dd0a22)) (q (w 0x39ae09481cd006a 0x17da736ce451325 0x1cf441d4e6f89ca 0x14c425885329ce3) (w 0x39d61b383409ce7 0x14c429984b10ba1 0x39e62ca8aa69cef 0x148228bc1150a2d)))) (q (q (q (w 0x147a73dc51f0912 0x39c4194445788ae 0x39fe43e86f69cfb 0x1492740c2fb07ad) (w 0x10c429a4e838b12 0x2d9639e8b649d0b 0x3a1e3018a490d61 0x1452744c1f10be5)) (q (w 0x2d3a745c3dd0222 0x254c4cd8e4d1796 0x18ac3198625134e 0x182c6eb4e8d87ba) (w 0x19dc2094dd794b2 0x3ec1954e8f8ce6 0x3a4e22d8e4c9d23 0x149436787030681))) (q (q (w 0x2ec0f44e959996 0x13fc6d440bb8772 0x3a5e0968ab29b53 0x197c7324e9989fe) (w 0x3a7636385309d37 0x236a669ccd30e19 0x17c274fc12d0742 0x2fac0ac4ea189d2)) (q (w 0x10142924ea387ba 0x3a9e281851e9d4b 0x395e4d180171cad 0x1a1a754c5c51d09) (w 0x140c7304eab8586 0x17042e28e569d5b 0x3ac636387049d5f 0x3ace24084850a3a))))) (q (q (q (q (w 0x1b9275ac091089d 0x7d42e94eb786ce 0xc0426b86b68ba7 0x1a1e16086869d73) (w 0x269a75dc12107b5 0x2c843e44ebd8c86 0x3b0617e86b69d7f 0x1c42761c3970df5)) (q (w 0x4c475d4a7194e2 0x3b160968aa69d77 0x13c4763c0b101d1 0x193612f864c9d93) (w 0x14d404384ad089d 0x21404783da9d97 0x3b3e0998aa69d9b 0xd52768c4051c4d))) (q (q (w 0x14142984ed38772 0x3b5e72b8eaf1dab 0x26ac76cc6d31365 0x3b7618b83509db7) (w 0xd4276fc45b087d 0x94c6f24ee1863e 0x3b3418f850706a2 0x3ab60908eac9bcb)) (q (w 0x264a766c08702dd 0x2e40b74ee38dba 0x3b960fd816a8173 0x26cc17e868b09a1) (w 0x10e403283530772 0x14cc29885a30962 0x26ca773c99f12a6 0x3ba6312899f0db2)))) (q (q (q (w 0x3b6a775c6231cc5 0xd8476d4ee99dd2 0x2ac655883549ddb 0x1b82777c4bf0be9) (w 0x39744198ef190c6 0x25bc4d589531de7 0x3bd61ac836106ba 0x395c2ca8b73135d)) (q (w 0x12c428e85530a86 0x14c4299896f0b46 0x39144c984ff19a2 0x3bc65398ef096e7) (w 0x20cc04c8e5d12a5 0x1b8472d88631316 0x5b4567806912de 0x159407d89af11b6))) (q (q (w 0x3bc43fe85151c7e 0x396e4c78ef507ba 0x197c38583a911b5 0x180c2a98565135e) (w 0x29cc41987fd1c7e 0x263c1ee89a3123e 0x266c5b98e5a8ffb 0x159446d4e3f9dd2)) (q (w 0x5b46ce81291cb7 0x38f41ed844b12a6 0x12c430f80650872 0xc7c4b785310a66) (w 0xd4c1a78be70d9e 0x77425685d09de3 0x3b34545842b089e 0x327412e8505010e)))))) (q (q (q (q (q (w 0xb7c1a586310c8e 0xdc42b189ae9def 0x3a344a9864b1b3a 0x396c56a4d9d9316) (w 0x5b426980fb0252 0x9cc70783db134e 0x3a346ce82510c86 0x17541ee8ef71316)) (q (w 0x3bd471f89ab1de2 0x39144c98ee91336 0x383c7238ba29b3b 0x391e129825104de) (w 0x1d8c29a81dd02dd 0xd2c12e8c9500ba 0x1ff43f2476385be 0x32e44d386c71c9a))) (q (q (w 0x25bc72387630c56 0xb7c77b8d9d1316 0x263c77885d50696 0x266c77a8e3f1356) (w 0x1d8e72289931dd2 0x3a343fec6d9133d 0x18c43fe4d9d9316 0xc5c4b789b31b3a)) (q (w 0x266c77a876306a2 0x2dcc71f89ab1dd2 0x236c0958cf68ec7 0x31c41cb839d12de) (w 0x269c6e88cbb10f2 0x268c48f86e50e32 0x37144d78ee91336 0x1d8e1b08763132e)))) (q (q (q (w 0x39746e88ebd12a5 0x7ec46d4b739336 0xbec1364d9d82d6 0x391e0328eba9c7f) (w 0x39f23b1c7631db5 0x254c1cb8e5d043a 0x39f62c5851c9cb7 0xd0a746c25306a1)) (q (w 0x1140b64ebd8266 0x379404d403b8076 0x5b40b5844703fe 0x1d8c01d83db1916) (w 0x17402f8e02888f 0x3ba623185d09bcb 0x2e277ac4451915 0x111c73440b99bca))) (q (q (w 0x3e42a381a908ae 0xc7c281816b0a3e 0x1d8c20783db1d76 0xbf41dc8d188353) (w 0x10fc4a983530fda 0x5b4034808500ba 0x265a223c3dd07be 0x14c42d18eaf0562)) (q (w 0x2c3c46d86db1326 0x111c099812d0a36 0x262c20486ef0352 0x26aa0d4c763080a) (w 0x26cc0d483610da6 0x2a9c74f896e8353 0x1bcc2a98e6d1d9e 0x32ec43c866118e2))))) (q (q (q (q (w 0x6a44cd86ef1ba2 0xd7472d896e8353 0x2c3419842b186b2 0x1f9421f873d00d2) (w 0x2dcc4b8898b1076 0x87477989ab0c82 0x269c37783dd07be 0x111e15885ff0352)) (q (w 0x190c4d5862f1cc5 0x6a44d3844712a6 0x25bc0998cf6888f 0xac44d1891f088e) (w 0x25bc5498ab6888f 0xe242868397073a 0x26aa158c2b1088e 0xac44cd86371dd6))) (q (q (w 0x17c20d4c1a9134e 0xe5c74842b18b46 0x12c42c18e56888f 0x14c4299851f1cf6) (w 0x391c0d489af09fe 0x1b6c4c984ff0a66 0x2e473444579366 0xd4474b831f07b6)) (q (w 0xec4d9845715c6 0x26ac1b08dc50dca 0x6a44d787631db2 0x7742f485d08173) (w 0x325402e853502de 0x1b3c5718c9f069e 0x18dc31f89a71dce 0x117c23186250dca)))) (q (q (q (w 0x264c01d8411082a 0x2e43b1891f1c8a 0x105c22f85d08353 0x2a2c31e850503ba) (w 0x3bc41ed8acd1d9a 0x2e44c789971dea 0x36721edc7630076 0x2b5c28a80db01f6)) (q (w 0x3b5c2008dd11072 0x190452f89af134e 0x1d8c1ee83db1b8a 0x3b8c0d480b9131e) (w 0x2e4318899e8173 0x154c38540b98352 0x2e605c8eda81b7 0x9320d4c09902dd))) (q (q (w 0x3bb405c43db8f1a 0x2e472f88b48173 0x146e1cb83d288af 0x280a2a3c08d089d) (w 0x208a3b1c9e30dba 0x275c00b80110036 0x47c097882291b7 0x14c421a87b29327)) (q (w 0x4a441147b38a6a 0x2c40e249a3823a 0x158c52849af8b22 0x2a4e2708cf894a3) (w 0xc5c1ad81390685 0x41408b8732956f 0x5c00d885e961b 0x1cd25b9c8c70022))))))) (q (q (q (q (q (q (w 0x64267cc503024e 0x13a400b4d1986fe 0xddc14d4d9d89be 0x1c2438282c11ba3) (w 0x23bc2cc89d89c8b 0x337a723c1090222 0x79266fca1f0022 0xe8457d4e579a32)) (q (w 0x396e2c48a8895f7 0xed614482930769 0x33da5a0c2091681 0x2d0272fc93b040e) (w 0x397c48c839714f2 0x234a53cc3c306c2 0x397c0f689191602 0x23dc104836102d6))) (q (q (w 0x2de42214a7994f2 0xc0455c8b7c9cbf 0x2234731c3c31573 0x39a60f681f911ee) (w 0xe541dc8be71231 0x39b63e783d907ae 0x223426980951245 0x39b44188b7d0bbe)) (q (w 0x5b40b58e6911a6 0x245204ac5ad06c2 0xc0417e888d0126 0xd840b680951cd3) (w 0xf0c6cc409581f6 0x7cc04988f7122a 0x2d2247bc0690416 0x82c1328d990f3a)))) (q (q (q (w 0x383c3e142658412 0x2643198085011e 0x3a7c13289149d3f 0x5ac47b888d09b2) (w 0xd840b68e6900d2 0x254495426581f6 0x2524389894104ca 0x29a04ac0fb14f2)) (q (w 0x2544a640a788fe 0x24cc3128936812b 0x39b443e8c710db2 0x39a40fd88d3073a) (w 0x25341b0816d02d6 0x1c6438a89411292 0x25607d8095125e 0xbf41eb8b131ae1))) (q (q (w 0x11fe36d894c84cb 0x35c2446c6d91299 0x1b6c00048f785fa 0x39a61ad8ce494f3) (w 0x1f0c2fe83811a01 0x8ac12882530536 0x340618b893b040e 0xd6c53c8dc5125d)) (q (w 0x24543e1811f115a 0xd044a683511a02 0x39a4597833f17a6 0xd6c18b82071276) (w 0x340636c893694f3 0x25341a88a7904b6 0x245253cc35b062e 0x18dc119894104ca))))) (q (q (q (q (w 0x39a4597833f14f2 0xc5c49d82070772 0x24da103cbe706b6 0x190c38f4265911a) (w 0x2236269871c867f 0x1f4603a82fb0fa1 0x181249bc5b50bb5 0x2f446e3493b8cc2)) (q (w 0x24cc17e86611ae2 0x34043198625122a 0xd6c37287191282 0x29e61038949129a) (w 0x9945e8c62b0235 0x81e1ad820714f2 0x24cc3308a451b8d 0x8241058dee948b))) (q (q (w 0x81c36989448417 0xfbc3034207929a 0x33041e94a798412 0x2514369894c9a03) (w 0x25366478158928b 0x57a6f7c2fd1281 0x1b3c1a14e6980ea 0x3a7e27f8e609cdb)) (q (w 0x3abe32f83890e15 0x144a47bc8f71229 0x13542f04ebb8ac6 0x246455f8b409d9f) (w 0x19844a04ed7840e 0x18fc32189331b8e 0x81c5a089189b8f 0x3b9e1c48adc9dc7)))) (q (q (q (w 0x3bae24982c30d09 0x24ca6e1c5611b85 0x22b2499c92314f2 0x8245ff832d012a) (w 0x357204ac2071232 0x37123a1c07d0e86 0x164c3844a7986c2 0x37be6f78d709ddb)) (q (w 0x15e2778c4ad0bf1 0xc746624ef388e2 0x3bde56385129deb 0x32ec31b86411265) (w 0xd843724ef98f5e 0x3be45ff88ad1df7 0x39fa77cc2071232 0x24bc39e83970ac6))) (q (q (w 0x1c4c38c80951292 0x39fe10389191df2 0x1f0c566820b1245 0x38e40968125115a) (w 0x234c37b8553154e 0x1cf43ca8b0110fa 0x24bc1cb8b411dae 0x82438987191292)) (q (w 0x24ac73f892709fe 0x1f0e103891908fe 0x82c77cc3611159 0x234a77ec7af0f32) (w 0x25241ca80fb1566 0x3bf45a08329065a 0x1f0c37286411246 0x13fc10389190412)))))) (q (q (q (q (q (w 0x11fc4958e7f124e 0x1f0c32189148f87 0x1ec72f820a8f87 0x18f4522420b89a6) (w 0x2524497820b1246 0xfa42a985990b1a 0x424290851f11a6 0x2504103891901f6)) (q (w 0x11fc49584ff0f86 0x248e5a483d68417 0x2464104820b0659 0x1f0c6f7420b840e) (w 0x82c497c7af0f32 0x99631982648417 0xca2105c20b122a 0x35c4522c7990f5e))) (q (q (w 0x99448a82fd072a 0x24641048e9711a6 0x13fc3e18941040e 0x82c456847f1256) (w 0x82477189488413 0x32ec6e388f68417 0x3b5c3ca820b0f5e 0x8244a487c31282)) (q (w 0x18fc32389328413 0x24bc48a8209124e 0x249a105c7af1976 0x2561058209012a) (w 0x81c48c8bff1df1 0x1b941058209124e 0x32aa04ac945012a 0x163c669420789f2)))) (q (q (q (w 0x7fc27c85f68413 0x99627f8d068417 0x22d223fcde508c1 0x124c75540b98172) (w 0x17de74580b88927 0x3aca3e1c1331325 0x7f44d748ad8906 0x22062c18880916b)) (q (w 0x383a469c56d1b2d 0x194c18c48f78026 0x245675180b88633 0x28248cc2f91a55) (w 0xdf204fc09f0016 0x11c46bd40a18a06 0x3f62b680fc86fb 0x228a493c35b1c5d))) (q (q (w 0x117204bc969012e 0x77a495c5550ac2 0x295c55541df8036 0x22e2497c5990272) (w 0x732499cc8d1652 0x251638689419dd6 0x9a24a4c2250659 0xfea4c9c24b00d6)) (q (w 0x161c55543fb812a 0x17f436849af8dce 0x2aae245870c94af 0x24aa594c4f50bf1) (w 0x2545bf8515161a 0xcb473886069683 0x11c307841297ff 0x134c3308b6299a7))))) (q (q (q (q (w 0x1b5c36e8a169a57 0x75650381d49ae3 0x35ee33c83ad0e19 0x365e009800b0285) (w 0x64267dc13b19f5 0x6460f481eb03da 0x37f20f5c55b0a21 0x47c0b54dc7825e)) (q (w 0x4cc70d8ebc9bdf 0x383e77885f29bfb 0x1c2a70dc6f10a25 0x16442fa4e2f8b26) (w 0xb4c35b4e5f89da 0xafc6e84e7f8592 0x2a540e281c705ca 0x17c29a4a9583ce))) (q (q (w 0x21fe43f87109ba3 0x151a745c4291911 0x7dc0f24547880e 0x3aae3e783d09d47) (w 0x13940084eb390fa 0x52c0ae4ed789de 0x177c23885da9dc7 0x5e604a81789dd7)) (q (w 0x353234bc0950d2d 0x2543914d4d812a 0x2604a80088e47 0x1cca393c0950e4d) (w 0x2543944733812a 0x1cbe04a872e8e53 0x1ea23d3c0950f4d 0x2543d147a9812a)))) (q (q (q (w 0x1cb604a872c8f47 0xa1a3cfc0950f3d 0x2546bf4287812a 0x1a6e04a869a9aff) (w 0x1fda54ec0951539 0x25442547f7812a 0x37ee04a8dfa9097 0x2c32131c09504c5)) (q (w 0x130454e4095812a 0x3bc61e183d2961b 0x285277ccc810485 0x26b234ac6910d2a) (w 0x206277ec11d0252 0x14c3994eff8f6a 0x66408181d703b2 0x14c0ec4f018226))) (q (q (w 0x2540bf805383ae 0x20547808ef3020a 0x127422e87a10ef2 0x19542ed85df1dd6) (w 0x1f3440887c50efe 0x1de62a185d082ff 0x256205ec0bd03b1 0x18944e8821d0c66)) (q (w 0x256a3d0caa713a6 0x18944f1821d0c66 0x176c2a987a113ca 0x3ec1e987cd1022) (w 0x1b6c2da83c318b6 0x30542ed47a18db2 0x13fc1e987cd1022 0x3ec3d089ed13b6)))))))) (q (q (q (q (q (q (q (w 0x1b4c36d85b50786 0x2daa3d0c3c316d6 0x18c44de48158222 0x18f45014c158c4a) (w 0x180c60a89bf1de7 0xa0434d84d30d5a 0x143c24e817f04fa 0x176c2ef8eeb0ac6)) (q (w 0x1f3441988111b22 0x19541e98b6b0f8e 0x205405c86d90e22 0x9f61e185b50f42) (w 0x1ab64b4821d18b5 0x282c365862104a6 0x27b421486271502 0x10645ec8a2c982b))) (q (q (w 0xd4436686210c5e 0x232c356825306ba 0xa0434d46ad902a 0x158c24e84d302fe) (w 0x36442ed85df1dd6 0x316c10b87cd1022 0x18a44b483d316d6 0x30544e386ad1416)) (q (w 0x205405c827d142e 0x1c4432a86890f42 0x1b6436d85b50786 0x8744ad417f8da6) (w 0x1354452427d93c6 0x19ac44242819392 0x72a0bfc3c302fe 0x34021803f0326)))) (q (q (q (w 0x19ae269887e8397 0x21ba356c4d30d6d 0x27e400d8011002e 0x2056399845c8f43) (w 0x21fe260841b0879 0x2aaa5ecc5070a61 0x1b243824aab8912 0x232468288b8982b)) (q (w 0x3c0636a8a1a9a0b 0x4244704f038da6 0x732783c1111e0b 0x180a161c2c30582) (w 0xd646724c97992e 0x3c2e6e881689e13 0x3c363d984390a69 0x3c3e14482930765))) (q (q (w 0x1fca788c3571731 0x2d6a789c5ab0b4a 0xd7c1a9834f049e 0x4bc1ac8ce296b7) (w 0x123c24285f09e2b 0x39661ca8e589e2f 0x3c6620381310a49 0x32ca523c21d148d)) (q (w 0x19743834cb3848a 0x9143104f1b8cae 0x3c7e10e826c9e3b 0x14da790c13302d5) (w 0x4440ad4f23886a 0x87451c834c82b7 0x28e6135826d048a 0x291610e8a4504d9))))) (q (q (q (q (w 0x3c9651186d31455 0x3c9e02280f307c5 0x1b82511c6d31445 0x18ac7924d139a26) (w 0xa5614a828f0626 0x37f618b83591bf9 0x2eea511c6331445 0x13fc73e4f298832)) (q (w 0x3cb627f8e389e57 0x288c14a4f2f8b16 0x288e5718530852b 0xd3214ac2951455) (w 0x1b645154f31862e 0xe2c1c987a89e67 0x3cde36c8a129e6b 0x3662691c21d1a45))) (q (q (w 0x16b46f54f3980f6 0x3cee1f78b4e9bd7 0x284a79ec55b0de5 0xa5614a8f339e66) (w 0x1ec4c081111a81 0x3cfe50383ef0002 0x9b27a0cae30a6d 0xe5c6634f4380f6)) (q (w 0x331e32b865d0712 0x378e2998de302d1 0x3d1612e80651c45 0x213a7a3c0650a65) (w 0x19421c484f8f52 0x3d2e3478a9c9e93 0x1e427a6c32507b1 0x104c28e4f4f8e5e)))) (q (q (q (w 0x3d4e08887369ea3 0x2f2e3018bcb0879 0x25947aac6331e65 0xe5c3af89809eaf) (w 0x3d5c12f828f0712 0x287c3158f329eb3 0x3d763188f329eb7 0x248a7afc21504d9)) (q (w 0x1e643ce89238f96 0x9145e689809ec3 0x3d5c1dc835317ce 0x3ca429a4f639eb6) (w 0x1f244f48b2118be 0x2aec1eb85a30b5a 0x28ac7b08a071ec6 0xbf47ae89c309a6))) (q (q (w 0x3ccc3128f5b1eae 0x1d7e1c4875e9577 0xf6262fc6251e65 0xee451c4f298746) (w 0x21f43e7879d07a2 0x3d6c17e8f5918e2 0x1ec51cca071eae 0x1b6450986311386)) (q (w 0x28ac6e28a271eae 0x31ca799cabb13f2 0x3cda639c87707de 0x164c3824f598c62) (w 0x3cca7aec6570cba 0x29a46c34c5f98be 0x317c4638a3900d2 0x27e45038e371302)))))) (q (q (q (q (q (w 0x3d5c7ad825f1576 0x7d465e87b29473 0x371451c8a2698bf 0x3cda51ccabb13f2) (w 0x28e65158a390c4a 0x154c2cc8f3f13ad 0xa3c78d87050766 0x1b8c32b82990cba)) (q (w 0x382a55dca390002 0x2bac27f8e0b8b46 0x289c5b389d71e67 0x27a400089811576) (w 0x196436184bf1bd6 0xa5432b8a390dc6 0x284c31b88c700f6 0x287c32189650c56))) (q (q (w 0x29124ebca2b10ce 0xbec1ad8981198e 0x275c4fc84f9113e 0x1b0c4b28a0700f6) (w 0x287c43386430c6e 0x1b8c14a86570cb2 0x2dba14ac8c71472 0x3d644e14659987e)) (q (w 0xf643e6881116de 0x154c78d83891456 0x1b8c32e86570e0a 0x3d544b282fd1472) (w 0xd6c1d94657852a 0xa3c32b89f91eba 0x28e43718f1b0532 0xa667598c70851f)))) (q (q (q (w 0x281c71b835b1301 0xa3c5138a390c4a 0xa3e14a8f5512ca 0x3cda14ac7cf1691) (w 0x10e2147ca2b051e 0xd84147465780c6 0x87449d428f9472 0x219e10a86108cbb)) (q (w 0x108a44fc3890655 0xc413147df8fbe 0x7ae1f781ea8063 0x9b2463c72f0fed) (w 0x137249dc21905ea 0xa3c79247fb8ff6 0x140c18f8c3c851f 0x260630a826a92cb))) (q (q (w 0x132c22184770bc1 0xfb470085e09387 0x146bf49d78996 0x27e634886b693d3) (w 0x17c2503c07b0885 0xbf435c4a1389ea 0x289e17e83d0943f 0x176c2ef85571ab9)) (q (w 0x51c0a687329457 0x29161c886f49473 0x1ca255dc2f907a1 0x15842f04b49883e) (w 0x30fe2538820987b 0x1e9a663c4710d71 0x1ddc6f5c3c1077a 0x3c6e1ac8a409c03))))) (q (q (q (q (w 0xf42617c137185d 0x26c43704845908a 0x3c96098816c9363 0x2a7279bc8331e75) (w 0x113a178c2f10992 0xfbc5a844c9897e 0x30ea7aac5631e7f 0x1cf472c4c3b863e)) (q (w 0x3d6608b87289eaf 0x129e253849b0d6d 0x2efa670c39d19c1 0x15da5dfc7170b26) (w 0x37ea3dac7b51032 0x19b437a48198a76 0x9b4164824c9bf7 0x1d4136426984d2))) (q (q (w 0x3d7613d824c9eb7 0x2f327b0c6b11439 0x194c60f4f639a9a 0x8741ca83309ecb) (w 0xe4c11183309ecf 0x37ee1cd8dfa8447 0x3da60958359159d 0x23d21edc3db0f45)) (q (w 0xa3c6734f6b9ed2 0x8c017826c99cf 0x3dbe1ac88cc9edb 0x9a27b5cf6b119d) (w 0xe4c1984f718f16 0x1a4c3884f73842e 0x3dde06080669eeb 0x3de66ea83971449)))) (q (q (q (w 0x3dee2b6855b0fe5 0x3df64dd859311bd 0x1e8a7bfc3910651 0x9327c0c3bb077e) (w 0x7d446847938f26 0x1ed423e8cc69f07 0xcc2663c4a70a76 0x10fa1cfc217073e)) (q (w 0x1e1a7c2c41f00de 0xa3c14d4f878fb2 0x22de14788b68537 0x21d2574c28f15d1) (w 0xa3c5aa4875851e 0xea614783a896ab 0x2af25c2c28f1709 0xa3c5974abd851e))) (q (q (w 0x33de1478cf6965f 0x352a008c28f0021 0xa3c00b4d4b851e 0x6e147801a802f) (w 0x11e23a7c28f0e9d 0xa3c6c74479851e 0x136e14784da9b1f 0x3672722c28f1c89)) (q (w 0xa3c76b4d9d851e 0x2a561478a949daf 0x2d6a0efc28f03bd 0x44438428f851e) (w 0xc1c35082e896b7 0x1a2c76042e984b2 0x6c00b88588d43 0x126c21e4f898022))))))) (q (q (q (q (q (q (w 0x5c5ad4f8b8942 0x8341a14b5b8036 0xfa446e4f8d8422 0x4400d881291bb) (w 0x3e4624287049f1f 0x3e4e1c583930f4d 0x3e5646481111305 0x2e0445481151165)) (q (w 0x3e6608888c09f2f 0x3e0c4724f9b92f6 0x7cc4444adb95b6 0x7e44454f8383da) (w 0x5c27c1cf8311a2 0xe4c54e4f9d8126 0x2ad655a88d69f3f 0x18227d0c38f1361))) (q (q (w 0x52c7204fa38cc2 0x2bc0c2829a9f4b 0x3e9e1d481cd038e 0x3c427d4c3bf1539) (w 0xf1c14d4fab8466 0x1a426443c78792 0x72264c15f0bbe 0x3eb6008801b002e)) (q (w 0x1c2254ac1831529 0x4d442f4faf965e 0x22227d8c8a90246 0x3e3a444c1fb03fe) (w 0x159447a4f8f802e 0x42c56788f49f67 0xc5c7464acf81f6 0x3ede31a88589f6b)))) (q (q (q (w 0x3ee6080810f0e65 0x2a527dbcfb7103d 0x138c2fa4a958032 0x2e2414d4fbb8e2e) (w 0x1a4c3594b89878e 0x3efe238843c9f7b 0x232a7e0c1f502d5 0x21627e1c8f10216)) (q (w 0x1b644be4fc58dba 0x1ada7e4c6331f8f 0x3ec67b4fcb9766 0xfbc03b8daa9f9b) (w 0x1b743198a1a9b57 0x3f4636e8a1a9f9f 0x283a776c7151dd9 0x16044c64fd38c7e))) (q (q (w 0x1394277898c9fab 0x3f660c4829a9faf 0x3f6e38b84f90bf1 0x29d27eec5c91319) (w 0x2d4253acb7f09a6 0x2046e04fdf87d2 0x3f8633f829a9b83 0x29d27f1c7291e25)) (q (w 0x174c2f74a758aca 0x117c23184850bf2 0x21722e9c9a10e0a 0x1b7450a4fe58f9e) (w 0x37061848dc09fcf 0x3fa62c085910035 0x5ba7f5cfe507ad 0x12743594fed83f6))))) (q (q (q (q (w 0x9c28a4fef8d72 0x2f865f0815c804f 0x1102062c0c502b9 0x164c7444ff18fd2) (w 0x3fce56b8b7e9d13 0x3ef27eac5911fa9 0x13a44c64fbd85e6 0x205620f88149feb)) (q (w 0x3f3a147c3c7051d 0x3fde6888fcf8db6 0x176a7fcc6db1401 0x32541f14ffb8b5e) (w 0x3ffe5638e589ffb 0xe4c34b500196c2 0x400e3488a9c8d2f 0x40162b6855b1539))) (q (q (w 0x3e02803c4d90bc1 0xc0479450098e52 0x4036451900b80ee 0x17e2807c3c906a9) (w 0xe8c1e9501189da 0x404e36e89088747 0x39625bdcb7b101d 0x61c0e25015957e)) (q (w 0x406636d8fd0a02f 0x263280dc30107ad 0x381280ec57f0b1e 0xf0c7094e058602) (w 0x40861c481cca03f 0x227a6d9cdb310b9 0x29e44fa489f957e 0x40961af86e4a047)))) (q (q (q (w 0x177a813c11511e9 0x2b2a814c6b11766 0x144a815c21d07de 0x23a2564c21d1592) (w 0x9b2816c8df0c62 0x197c48e47978f2e 0x333e03c8ccea05f 0x280a818c4d519a9)) (q (w 0x1ab2819c62b0c6e 0x1cf446a503590ae 0x40e63738708a06f 0x2a7281dccc50535) (w 0x40fe263903d8d26 0x40ea820cabf11a9 0x207a81dc35504b2 0x410e00d8011002e))) (q (q (w 0x40ea5e4cbc90661 0x19e414d503b878e 0x1a6634c84d0a08b 0x7340c380b71319) (w 0x3bd414d40b7838e 0x1b9c2c3870a9deb 0x41263158fd0a08f 0x10645e5504b8db6)) (q (w 0x413e8158a0ea09b 0x2d02828c3c703d1 0x1fac56b887f1f0a 0x412c688487f87de) (w 0x3e1631889ca9683 0x1aca825c4e101c1 0x3e1450d505390a6 0xc4a82ac6db0dba)))))) (q (q (q (q (q (w 0xb7607480e105ba 0x216243ac3c710e9 0x5ac65e8ecd023a 0xd840b7505786c2) (w 0x416e3ce8bcca0b3 0x5aa82ec07506d9 0x1a4c801505f86c2 0x41864b883d4a007)) (q (w 0x272a7f0c6e91fc1 0xf1c77a50638c7a 0x1c1277ac70b0cfe 0x572832c67d0b36) (w 0x1ec5f8506780d6 0x413e312904ea0d3 0x3d3c126506b9fa2 0x2f341368e7f00de))) (q (q (w 0x87443f879b10b6 0x41408b8a0f1452 0xbf426981110172 0x21fe7e886250c26) (w 0x39fe4b6906b1462 0x39a7a7c4851341 0x333c453506d83fa 0x23b44b884ef0fca)) (q (w 0x283c52a86e70712 0x18942e985f9128a 0x23d42c981fb1c1e 0x3ec0888115119e) (w 0x10ec2938a01209e 0x17e2667ca311cfe 0x3f843864e7f83f6 0x3f427f0c3a90e12)))) (q (q (q (w 0xddc1d94ccf999e 0x3d3e7a78704a09f 0x287a667cccf12d9 0x964807506f8cbe) (w 0x3ca603d8f28a0e3 0x333a53dca7b1cb1 0x1bc5cd4ccf8db6 0x280443f906a9737)) (q (w 0x1b6c38a86ef177a 0xc7463b487f999e 0x287a667c3c70536 0xbcc7c94a499492) (w 0x262443f8c10a0d7 0x34da43fd0551682 0x164c7f04b7996f2 0x21fe36d887ea0ab))) (q (q (w 0x12527a5c68d1e95 0x10042cd84eb0162 0x227c3b544018cfa 0x29de53b83d8a0e7) (w 0x64a5eec12917b9 0x2bf41e850758a9a 0x268e09689a2a0ef 0x3ed278ac3171e29)) (q (w 0xf741fd4fb586ae 0xfee7c68b5487bb 0x3d2a5aac5c718bd 0x3e3467b4c5f8caa) (w 0x331e6b78cc69e97 0x2a526e0c1ef1b81 0xea477a4a95823a 0xc5c66b88409deb))))) (q (q (q (q (w 0x2d5e1ad8b5716ba 0x28025aec07b06d9 0x2d744678a7914ea 0x283c51888f505fa) (w 0x2d761ad8b99042a 0x14541dc8eab101d 0x184c6f68a55069a 0x28c417e8389062e)) (q (w 0x2d5c1ad862b16ba 0x3e144b686250876 0x99a5abcfd110fe 0xe247944b5d9662) (w 0x3f3c36d8b569bdb 0x1c34374904496af 0x57a755c3a90e12 0x18f45074f8580ee))) (q (q (w 0x2d5c6884fcf9396 0x4116364835496af 0x2e227eec5c31fb9 0x2ac266dc3c719b6) (w 0x213c34e4ab1848a 0x41e677e816a909f 0xd6c58c86db159d 0x2f8603a8be0959f)) (q (w 0x2b3e5ab8acf10fd 0x3f3283dc6db1435 0xd847c6c0fb1f1a 0x34445678b5710fe) (w 0x2b3e5bc826c90ff 0x2d5e26c882d2035 0x412a5bcc08902d1 0x13942fa4fcd8192)))) (q (q (q (w 0x41f608a88e8a097 0x134283fc11511cd 0x3fdc43f50818d26 0x2f2e1f78bca90ff) (w 0xbe4841c2f30f51 0x15fc2e185f2a10b 0x2cbc432829aa10f 0x1c9603d872490cb)) (q (w 0x272c4b68a0f1312 0x422658c862d0db6 0xcb2845c87f1825 0x1e9a141c1470506) (w 0xe4c840cdeb2102 0x2d62846d06b0716 0x1f1c3ca83d705a2 0x1c43978f932082))) (q (q (w 0x423e141836d00d6 0x1ec848c21d06d9 0x283c84ac2fd2127 0x1b6c84bca311396) (w 0x426e82087c6a133 0x28043978deb07ae 0xe4c17e89f7132e 0xac4846509d95f2)) (q (w 0x1cbc2c584f503fa 0x276c51a88a311e2 0x42743188a211356 0xdb41ca806b00e2) (w 0x87457c828320ba 0x414a158c2fd10fe 0x18c484c5053a082 0x87417e908ea133))))))))) (q (q (q (q (q (q (q (q (w 0x26ac5058a2d15f2 0x423e60890991442 0x25cc2698c4320d1 0x26144c189510c62) (w 0x1c944e24c43a11e 0x3424846508f9412 0x270439781fd0e2a 0x237c7be898b1376)) (q (w 0x1ec03580711266 0xa0c1b69097072a 0x87484782fd15f2 0x383c10481d49a13) (w 0x241c47381f1210e 0xf641e18389072a 0x57c3b887cd07ae 0x1c542c5807b212e))) (q (q (w 0x34244e889f3137a 0x21fc318908f05fa 0x19441588a2c9a13 0x30446218d091416) (w 0xe2482287088563 0x1f341eb83d90772 0x31ec0af82450ee2 0x162c4b9807b05fa)) (q (w 0x25444bc86310e2a 0xac44c289751306 0xac6844887f1886 0x9b4027c04f0499) (w 0x1e2c027424d979a 0xe2c1c982d10f3e 0x268637389a09887 0x2a72158c2b11631)))) (q (q (q (w 0x18941584d0985da 0x16547c742b19a22 0x3f2c2ef50878b06 0x4942818ab29f97) (w 0x423e2a98b6ea113 0x1e9a84bca3b02b1 0x134c5f850998e92 0x10c292509d80f6)) (q (w 0x4286647815ea13f 0xe2c3fb50a380f6 0xac636b82b0a14b 0x2dca853c2590535) (w 0x1c5c50050a98b2a 0xf4c83583d6a157 0x21d2856cdeb20d7 0x3240f448758a12))) (q (q (w 0x236a858c5c9215f 0x39a859c57f0b1e 0x42d606481e9095a 0x3442143c2870789) (w 0x2632158c2b10c66 0xa6a1e2c5830b2a 0xf0c5b542db85b6 0x135c7f8876ea16f)) (q (w 0x37aa7f8cf8500ee 0x164c47050b985f2 0xe643d350bb8b16 0x42e41ec50bd871a) (w 0x120420950b987a6 0x42e413d8f92a17f 0x494438427ba15a 0x30960928c24a15b))))) (q (q (q (q (w 0xf62860c1251359 0xa7e1c98331053e 0x2acc29289a514b1 0x7f472749a58b32) (w 0x5c00d83e09c9f 0x430e207840908d6 0x11e400d83e50a45 0x11e623580170022)) (q (w 0x110c22083ed1029 0x1b420f873e902b 0x1cfe3938f70883f 0x37e637084d31bf1) (w 0x107a7b8c14d20cd 0x18944d4441f829a 0x3d3413650678e2a 0x1dc43cc87cd1e9b))) (q (q (w 0x431617e815d0ede 0x419a863c8310bbd 0xef43fb50678c56 0x4312864c3d907a6) (w 0x1a0c14d50c580f6 0x1f3c3ce8f4ca197 0x2e7429485de9e9b 0x43147a687ed1062)) (q (w 0x431603d84d305fa 0x419c500863312da 0x433607d86311396 0x3444866862b1461) (w 0xac684586db0562 0x43363708da716dd 0x433e2c1859516b5 0x434636d82b11311)))) (q (q (q (w 0x462869c2170f45 0x46605c87230eb6 0x2c623adc1ef1f4d 0xbf453b4fa7a1a2) (w 0xc0444750d189a6 0x12ec03350d585fa 0xc5225dc4330c42 0x30407043159902)) (q (w 0x16fe3d485bea1af 0x1b1c86cc4131cf9 0x18942fc85d3115a 0x1c54318813102c6) (w 0x18ac8338dc50b16 0x2c2e58583308ba7 0x1a407d90db84da 0x3fe286ec16f02d6))) (q (q (w 0x3e9c2938d110ba6 0x437e18f83549ff3 0x160c870c5010a39 0x43960908848a1c7) (w 0x7a2015c02b044d 0x31c85a81e30b9e 0x228c03b89c68b9f 0x19e415986c2a16b)) (q (w 0xf9409e8522a1cf 0x11ac00d8011002e 0x57a874c67d2186 0xe540848bc99792) (w 0x14ae2958440a1d7 0xcc2876c6c70a39 0x1ec7714e719ce2 0x1d40ab4ee3938e)))))) (q (q (q (q (q (w 0x87c1f98606a1df 0x162c71c90d8a1e3 0x43ce26f85eea1b3 0x436287ac21d21d5) (w 0x1b1c73e50f78d8e 0x43e671687091a8e 0x9b287dc3390276 0x43ea87ecceb1266)) (q (w 0x22b487b50fb8b16 0x375a87fc58b1e9e 0x343c8714dd78b16 0x3ac473e4d0f8dce) (w 0x3ac62c590c321d2 0x419400b846b07c9 0x39f48448c2f0d8e 0x30be2c590c31d62))) (q (q (w 0x3c4a6bdcd7b10c9 0x1782758c5db0996 0xf5a789c4cb0ad2 0x1e471f50e385da) (w 0x438e1e090e29c7f 0x23ba874c3070535 0x1c22880c983125e 0x2abc48d50eda1da)) (q (w 0x440e17e8db4955f 0x27d2882c2d7050d 0x3bfc2bc51078db2 0x442603f81669dff) (w 0x3592885c0711471 0x1c46104d6580e2 0xe6417a83d8a21b 0x18442fd864ea21f)))) (q (q (q (w 0x9b41f4865f042a 0xbfc03c8cd50d72 0xafc14d4cd58876 0x13ac27088ec857f) (w 0x444e36989caa223 0x177c2ed85591ab9 0x439609890e4a22b 0x3d8632986551ec1)) (q (w 0x3bfa6d3cda70dc1 0x20442f086b108fa 0x445e434885710d6 0x4f288ccf931b69) (w 0x2a6c467511b81e6 0x447e1ca83d2a23b 0x217a890c6d9119d 0x7f450951238276))) (q (q (w 0x3d6e17f8f5a9427 0x3abe4b88eaf1239 0x35263858d490689 0xd52892c2fd1e85) (w 0xa4c6bd512784b6 0xd5c7985129852e 0x1b4c5004f3184a6 0x8e42078610a257)) (q (w 0x44be1ca8c5aa25b 0x1812898c6d912d9 0x43145eb4a499492 0x44d636c8a00a267) (w 0x1b6451a513793ea 0x44ee1de8a9ca273 0x177a89ec6d91395 0x1d6a3cbc0790f2e))))) (q (q (q (q (w 0x13543cb42e985d2 0x34a469b479785f6 0x28c4694c4d305fa 0x215c3f48799141e) (w 0x1fa43cc8d28a27f 0x154c6a84d2990ae 0x20ac1ec8b6f0712 0x28c417e913f0f96)) (q (w 0x3e9c467807b06b6 0x2d0468889cb12da 0x348a6a8ca012032 0x4b44d2513f872a) (w 0x28c417e913f11ea 0x3adc4c48a0f12da 0x1b6c5a08d111aa2 0x332c73d8d5a934b))) (q (q (w 0x4cc1a38e750d9e 0x1b3c70c8ebc9aa3 0xeb43818a6b0a4a 0x3fe46a8c1331aa2) (w 0xd8468889a52032 0x1ec5fb4d5b9a22 0xbf46ad8fa7117e 0x40644dd895d13f6)) (q (w 0x3e9a5fbcd111682 0x122c6a44d5b97ce 0x149436386cf1cca 0x166409c83af1b02) (w 0x40641dc8d5a9a93 0xbf403d8b949ab7 0x304436d8bbd119e 0x356c18b835b1872)))) (q (q (q (w 0x2e5680c86ef1f4e 0x2d6421e8cb50d59 0x134c3ca87e510a6 0x32d44198eae996b) (w 0x2ef4507898905fa 0x1b1c36583e90db6 0x4b46a48e970a4a 0x354265ac6ef0b32)) (q (w 0x44fc4c44d4986ce 0x2ef450788f505fa 0x3844872816a9aa3 0x1b6c6a84d5b83e6) (w 0x223a65ac6ef196a 0x235c0fc8ab51cc6 0x406465a8c109aa3 0x2d045fb8b951a92))) (q (q (w 0x269661c8d11134a 0x419c87d85d31f4d 0x406429387151b8a 0x43ec4d445d3934a) (w 0x2d062e98d10934b 0x1e643e68ab118f9 0x2ac617e876f0ee2 0x2e5650e84d31ec1)) (q (w 0xd4a5fbc397070d 0x4ec6714c119e92 0x4400d88029873 0x3d340af4cb5802e) (w 0x307c4bf4d818ee6 0x39d65268f649cc7 0x258a757c39712fd 0x2e5417e89c10c8e))))))) (q (q (q (q (q (q (w 0x28427b0ca1d1ade 0x3fe63198f658db2 0x288c1dc85a30e21 0x187c29a506786a6) (w 0x1b642d18a1121cb 0x450632a871121f7 0x173430f863d1e91 0x2d642988533140a)) (q (w 0xd3c485897f0d9e 0x45041dc83c317ce 0x258c17e9067048a 0x21443ce8a5b1ff2) (w 0x27dc50e8f6110ba 0xd8432a8a7906e2 0x20f410e89909ec3 0x190430b8a05143a))) (q (q (w 0x10e450889630c7a 0x1064258861f1c7a 0x1b3c29885331e8e 0x19545f3834f12fe) (w 0x275230bc24506c2 0x270427f845307de 0x18943188cb9140a 0x220c41986d91422)) (q (w 0xee41b086550e22 0x3d8451286170696 0x39d4441434ba1f6 0xd4418b897f20ce) (w 0xd847b08a250696 0x1b4c510434b8caa 0x2aca1a5c34b0c2f 0x2754475883d89fe)))) (q (q (q (w 0x264607d81110212 0x14d271ec6d31451 0x3d862f78e758956 0x14d2229c3ef08a5) (w 0x28a436c8a11085e 0x20d4229506793ce 0x27042148f6488a7 0x3aba229c87708a6)) (q (w 0x3752757c38917a6 0x37565128eaf08a6 0x194c75783c3070d 0x375429a50fb944a) (w 0xd6c2298e629bab 0x200c6f485351446 0x28945ec86531baa 0x24f43d98f6488a7))) (q (q (w 0x121437185ee9bab 0xcc410a8611091e 0x398e1ad897f0222 0x18f451186251e91) (w 0x1cf473151418a6a 0x25fc60f839710fa 0x32d4206914106b6 0x242c5428ed50d96)) (q (w 0x114c5028dd521f6 0x28943298aeb13aa 0x28a41a588c50c2e 0x32d2229d06713ce) (w 0x32d26eac57f0b1e 0x14c476a86c71f22 0x38f451087150bde 0x279c83384531baa))))) (q (q (q (q (w 0x32d631b8a0488a7 0xbf44418a1d2082 0xf0c26889910e22 0xd7c1ad896312fe) (w 0x1b4c51086551b8a 0x2fde1e18bf69323 0x289432987c112fe 0x2a7c4014dd59322)) (q (w 0x25fc47583171542 0x307c1c4839d1d5e 0x1f3c526835f1de2 0xbf4442888312c6) (w 0x28741e184d10e22 0x375432a86530e32 0x185c4628991144a 0x114c2d185c71216))) (q (q (w 0x114e4f38a290696 0xd44312863f1e89 0x200e18b835b19ca 0xf1c48582fd15bd) (w 0x2f7c7d5823712c6 0x2f9c6728a1d165e 0x24f430b835b0c6e 0x3d9230bc9f70caa)) (q (w 0x44b183571d1a 0x27dc18b861711d7 0xc5c4754617918a 0x275407d8a4291d7) (w 0x28841ad880319ee 0x23ac49e86530da6 0x279c4fb8617144a 0xf0c3884617918a)))) (q (q (q (w 0x23ae31b8a1c9007 0x4448158a05213a 0x242e510897f12c6 0x1b3c0af8ab111d5) (w 0x281448585a30a6e 0x388c4ea81112056 0x28844bf896300f6 0x32d2475ca211ff2)) (q (w 0x270432189632056 0x242e4bf89d50222 0x258a4c8c6531795 0x2644502863f17ae) (w 0x4444858a1d09a6 0x25fc2d18aeb13aa 0x2e52485c4191382 0x287426985df1766))) (q (q (w 0x242c36c8a110c56 0x28844e088eb1382 0x242e088815891d7 0x28124c8c7791c71) (w 0x287417e90530c4e 0x1d1c4ea81110c56 0x191c4b186d91422 0x25fc71e8a2111d6)) (q (w 0x231422989f70c2e 0x19544f38a290696 0x1984528434b8ca6 0x3dec2af811888a7) (w 0x157e05c87290fe6 0x28ba0bbc17706e9 0x44fa30bc9ff0e32 0x293437d48c585fa)))))) (q (q (q (q (q (w 0x289636c89d2940b 0x14c429985cd0871 0x29462b58d2a9487 0x19842ef8873104d) (w 0x2ece36e89d290e7 0x13f25e5c6610d65 0x32d623184671102 0x32d42798e291e9d)) (q (w 0x32d6280857f0dce 0x3b544f64dd593b6 0x7dc2f78dd510fe 0x13f26eac57f0be6) (w 0x18f47a74e3d8d76 0x118c2338e3d09e6 0x38f6373857f0e0a 0x17cc0fb85ef1baa))) (q (q (w 0x3b546d14dd58afe 0x368a6eacdd50dae 0x38f2731ced510fe 0x1f3c7784e3d89f2) (w 0x27c434586b110ba 0x1a144f5862513ca 0xe2432f82c11c7a 0x27b448187090e0a)) (q (w 0x12fc37384631daa 0x21fc6ea857f0bde 0x1b5c4e642c19cc6 0x7fc65accb50d63) (w 0xb042bf85ef0be6 0xe9c0c64e3d9daa 0x140468389770aa2 0x353c2bf86e70dae)))) (q (q (q (w 0x17cc6ea86e70e12 0x398e1608ed50afe 0x341c71c911b0aa1 0x398c19186b10a02) (w 0x1b9c71e8cb503fa 0xb042bf85f30bde 0xdec0c646b19daa 0x1b9c2808d070aa2)) (q (w 0x18945d9418d8afe 0x1c142f786bb1e9e 0x1c240c689cd13b6 0x17cc3738ed50d62) (w 0x6361608dd50afe 0x21ac3f58b530881 0x5140a487328583 0x1b5c6d1437b88ba))) (q (q (w 0x1aee84c80a48d63 0x2d4e10882130da1 0x14ba032c06506a9 0x4f46834bb3884a) (w 0x43ca65ac4ff1e5e 0xfbc3014dd58b8a 0x2ece2e28bb29c7b 0x398e53990411951)) (q (w 0x17ec310820f214d 0x36ee2e28dba9d5f 0x3d1666f862d1f11 0x236a7a7c87f1251) (w 0x18827b2cb2b10fe 0x10e27c8c52f0d96 0x3caa7d5c4ab002e 0x5c00d846b07c2))))) (q (q (q (q (w 0x3fe62778ed711b6 0x632737c5c51cdd 0x358c382418d8b82 0x14cc2a485d0a0cf) (w 0xe8453245498a6a 0x426618b835494cb 0x1c326b7cd6f1439 0x162428e509d8e42)) (q (w 0xc7c07c50a7a186 0x1b3c29750f38a0e 0x81e0fb8206a1f7 0x19c266ac4d719a9) (w 0x328288dc7a9108e 0xd443e18de90bd2 0x1f0460989cd1e96 0x22da8a0c31706c2))) (q (q (w 0x117c25686370626 0x17446c38c81040a 0x944650850503ba 0x1f0c6f48f471bca) (w 0xd446728be70256 0x273467b8361062e 0x304c8a083611252 0x2f3431589d8840b)) (q (w 0x25d47b387af0f32 0x25641a88245040a 0xd8431289d11d1a 0x22de1ca817e8f87) (w 0x23824cec3a11339 0xd4412d89a30f86 0x2be23e1c0fb06c2 0x18ac4ec8c13872a)))) (q (q (q (w 0x189431989d112b2 0x3a3607d820512ea 0x20c442e8389152d 0x3ec17e9037064e) (w 0xd4c1dc87c30d92 0x3a3447089a304b6 0x18cc4ac821d06c2 0x273c269820512ea)) (q (w 0x276431889b714f2 0x38dc4ee47c38c56 0x27644ac87c31347 0x8144ba862b0c66) (w 0x1f0c31289d08f87 0xe540f688e08f87 0x1f2c58f83d91202 0x5ac034826d0f32))) (q (q (w 0x8743e1836102da 0x18944e882fd13be 0x8144ba863312b2 0x5fa102c62b13b2) (w 0x201413647c3872e 0xf42402c2fb00f2 0x8146b44e8d872e 0x107620e8c48840b)) (q (w 0x31260af80fb07f5 0x2542433c8670661 0x25d45c98973140e 0x40de34588589e8f) (w 0x4506109820f0c41 0x450e4a383610a11 0x22ba8a2c2fd1025 0x1b4c4a748afa286)))))))) (q (q (q (q (q (q (q (w 0x45263698840a28f 0x16f27dfc4771f7d 0x383429945bd901a 0x1842406c4ff15d6) (w 0x14142354e0d8cfa 0x3a862c88ea088d7 0x22ba7acc1051eb1 0x12d40f248afa28e)) (q (w 0x10e26dec5351b7a 0x1eb457d444b8896 0x12ae25584388f5b 0x2aba57dc5b30bb1) (w 0x1ab28a5c389072e 0x3afc1eb4feb9fd6 0x453617e8b9d1d7f 0x159c3788dc91539))) (q (q (w 0x26c449e891f1f42 0xbe443488570a76 0x21b43e783d705e6 0x3c4448d46f18dc2) (w 0x247c10687ef1f26 0x253a6e4c389127a 0x40dc4a74f118b62 0x445c20c86892282)) (q (w 0x37242b485611f7e 0xbcc48b86f11e22 0x1f3c3f583d705fa 0x4334436886b0a76) (w 0x644d886e11bf2 0x24f448f8015001e 0x11ac6a246f189a6 0x3c00c8621085e)))) (q (q (q (w 0x11ae109820f002a 0xd7c48bd1451fd5 0x5400780190a12 0x251c42c894f0d16) (w 0x5400c800f0de2 0x10648a688128a13 0x3c00c86210c66 0x22bc109820f002a)) (q (w 0x643198916923f 0x247c3448015001e 0x142637889470a12 0xee4107821106a9) (w 0x3d3a284c5090de3 0x30c41a245d38ba6 0x44481549179236 0x199e33386f2923f))) (q (q (w 0x26b249ec68b15bd 0x640078d45a28e 0x23745a84dc9802a 0x3c4636a885891bb) (w 0x3d3e42c86d9129d 0xdb24a4cabf1291 0x18c44924fa185fa 0x3c7a78dc90a12)) (q (w 0x1bb2284c019002a 0x2d4c14b8aeb0b82 0x120c2f9492589fe 0x24a41f78c969b93) (w 0xe241ce83451862 0x1ec00a820d0422 0x246c3788299115e 0xa6617e86611c6e))))) (q (q (q (q (w 0xfbc494cebf1721 0x17e264bc2fd115e 0x4f475fcaab0366 0x39e479589a521fe) (w 0x163c3788c971046 0x252c6e2871508d6 0x54c20c861b0532 0x204c318881f115e)) (q (w 0x24c4312881b0c66 0x3c00c86ab0a12 0x171429a4299802a 0x188414886a708d7) (w 0x246a30dc20f0426 0x186a4d2ce370f82 0x142449886ab0532 0x31c45318bca8533))) (q (q (w 0x1b8c409914b05fa 0x24c438a894b0c66 0x5400780190a12 0x269440945098d12) (w 0x64312881b0a12 0x14263198015001e 0x252c31886330ba5 0xa6449686250a12)) (q (w 0x142c3768b528a13 0x142e14b80190a1a 0x2abc1a18139076d 0xa5c10682110516) (w 0x142c411835b1236 0x119c4a58e371236 0x10dc40d85d31026 0x188431286310c66)))) (q (q (q (w 0x83c14c892d0a12 0x5400780190426 0x1a2c67986b28427 0xe7448b428b8cc2) (w 0x541088389072e 0x84c7a74299841a 0x84e00a800f0032 0x4f42fc81b321f1)) (q (w 0xede2c589a921fe 0x10de2e0857d0be5 0xf62284c6d71359 0x3f7c308450b8602) (w 0x186e2c68d248ba7 0x3c00a82131a89 0x13d463342138032 0x245e36989ac89eb))) (q (q (w 0xea2496d1491359 0x269660a870d20e2 0xf94531c3e30a65 0x199a5a9c213155f) (w 0x43c39746678ada 0x1ec0ad4c978202 0x34962b185d882b7 0x11945a986d71655)) (q (w 0x39e6109846908c2 0x206a7a7c58d0a39 0x20bc7dfc63d1c6e 0x11842328b531eca) (w 0x7527efc21308d2 0x166400e88c50c7a 0x3f7c28e8fbf105e 0x118423283e507c2)))))) (q (q (q (q (q (w 0x2cac284821308d2 0x1194234904316a6 0x26b200ec21308c2 0x1b745954fbf9cf2) (w 0x1184232846916a6 0x3ede7db8fdf8426 0x148a00ec01d1026 0x40de2a9856b1862)) (q (w 0xd6c18b82ab0da1 0xf9c73c898d0c7a 0x1194234904307ca 0x74438821308c2) (w 0x2102155c6ef1f6e 0x3ede42c8e798db2 0x147418b86fd0f81 0x20bc36b8f65131a))) (q (q (w 0xf941f083e70556 0x11942348b531656 0x74438821308c2 0x2cac3198fc4803b) (w 0x11a4230846516a6 0x36841a742ab8426 0xf9c1ad83170da2 0x11a41f083e51cfa)) (q (w 0x3abc11f46fd8426 0x363c53e829305c6 0xd6c7d68c31156e 0x310429142e3862e) (w 0x1bbc81b85a116de 0x18945a04c31832a 0x3104618882e9883 0x1ec21d83e305c6)))) (q (q (q (w 0x332c42f82ab1026 0x2cac00e83e107ca 0x119437e87a116a6 0x3f14109846908c2) (w 0x11842328b531656 0x2162171c21308d2 0x189413f46fd9fbe 0xc5c36886fd0dda)) (q (w 0xaac1f283e706b6 0x11a45a982e31eca 0x9fe109846508c2 0x204a171cbe91789) (w 0xae464c43e79fee 0xf9a161c2c30c22 0x2cac43f882f1c6e 0x11a4230846516a6))) (q (q (w 0xf9e13f88710426 0x21641f3862503a9 0x11a423084651fbe 0x38dc41743e78426) (w 0x2164312881b1682 0x21c421d88410db2 0x204c1f3882304fe 0x11945a98b2b0556)) (q (w 0x74109846908c2 0x1714298401d9f7e 0xaae2e0853084ff 0x10bc368854f0035) (w 0xc40af43e78bf6 0x140c1c1403182ba 0xf1c84c46fd99f2 0xbf406a47a1928e))))) (q (q (q (q (w 0x3b8c516807b0ede 0x3563138623138e 0x8a2556caad13d9 0x1cbc3c187911eba) (w 0x15401781470e46 0x31f4136815f02ba 0x14823c1c2fd00f6 0x4cc1a047918262)) (q (w 0x20e04190d69657 0x19047e78e371461 0x1b744f84be98876 0x35b2620ca1b1863) (w 0x32661ce86fb160e 0x334e73d8cd30a41 0x13bc4764d8f868e 0x158c51b4e7d89ca))) (q (q (w 0x26a66eb89a89dc7 0x2964363848b1bb1 0x3d2a52cc51f0a4a 0x11340b64dd786c6) (w 0x3adc74a860f1a92 0x1c7a226c3671bae 0x363c3208d498bda 0x3c8459586cf14d6)) (q (w 0x29ae75b844d06ce 0x334438f904913e1 0x387465180470bda 0xccc75b844d06ce) (w 0x35240b5433394d6 0x11341b383330c6e 0x386429243339d6e 0xcce53582b90666)))) (q (q (q (w 0x26d4535c1ff114d 0x20cc42986e50e3e 0x272c0b886610c0a 0x190c32382771462) (w 0x28dc1998233141e 0x85454d8367089a 0x30c2199c98913be 0x191c0cb844d89fe)) (q (w 0x210254dc6331436 0x2a6c0938335153e 0xcd6119823106ca 0x277a147c94f051d) (w 0xcd651a8989066a 0xcdc19e894f19ed 0xd965c6826c867b 0x132c54dc5670bc1))) (q (q (w 0x2e361ad8988953f 0xd443e4824516b9 0xc5c4b682fd07ae 0x1840714b5d8772) (w 0x1f441a888a700ba 0x18dc35f86c11a42 0x2f9c1dc8b5d1462 0x1f041a0884101f6)) (q (w 0x233c10a831717a6 0xcf45c68aa312da 0x28d44c48333066a 0xbf486d433393be) (w 0xcd651b8a31072e 0xcd219ece2d0c6e 0xae419e87190e2a 0x10c120823b057a))))))) (q (q (q (q (q (q (w 0x25b4191821501f6 0x11c3078240866b 0x163487588f4867b 0x1ec19a833d0a4a) (w 0xcd64b68323042a 0x149475280470481 0x10c31e8240867b 0x2fa44b6433d867a)) (q (w 0x272c19e858b146e 0xcd619188cf066a 0x19047e78af91461 0x4241ca896d0876) (w 0x42ba307c8cf11ea 0x176c48985a303de 0x151c12046bf9ff6 0x1afc4f884250c72))) (q (q (w 0xee451888a709ee 0x209c28d8d6d18c6 0x23b41cb8b390f8e 0x16642c28597146e) (w 0x28044b683230c1e 0x23b228dc553066a 0x165c2998aeb0962 0x13fc87588f50b0a)) (q (w 0xe5c59c454780f6 0x43ac47a8599146e 0x25b410a85468c1f 0x28d4467851b1396) (w 0x8542a9860e8a8f 0x146c4e5896d00f6 0x1782307ca35119e 0x3fc0a687291d62)))) (q (q (q (w 0x209c0af815d1842 0x151c4f8860f0ed6 0x1ec2a989b31452 0x233c28d89cb12da) (w 0x53651a83351402 0x3e8228dc62511ed 0x3e822a3caa701f6 0x280403d8215218a)) (q (w 0xcd6467896d066a 0x1ec19a854713e1 0x28d4467896d042a 0x11c84f4335829a) (w 0x183e31b8a308a8f 0x90419e89cb066a 0x28d4191814d0a8e 0x3a425780de829b))) (q (q (w 0x4c401c816c866b 0x1b3c6f88c9e867b 0x253c831843b19a6 0xc8c19e82410c4a) (w 0x1f1c6b6860e895f 0x23d41ca8331157e 0x12bc4b680fb025a 0xc8c19e8241042a)) (q (w 0x12be2e58ed4867b 0x183e26a882d18c5 0x3a3219ec3610679 0xcf40a646bf85fa) (w 0x16bc20e414d946a 0xd4c0988ef8867b 0xc8c31f826f02da 0x9dc0a68a3506d2))))) (q (q (q (q (w 0xe5457b426f829a 0x23d470888a70602 0x484098812d1082 0x1134669427781f6) (w 0x190c3238a3104ee 0xda43198a1b042a 0x9be0a68a3504de 0x2fa13ac2750dc9)) (q (w 0x3f4a05fc5ab0982 0x28dc13bc3971332 0x280438c87151462 0x3f4220ec275042a) (w 0x1b064f8844d9f4e 0x1782226c3230899 0x181c35783e9163a 0x20443d78cbb0c0a))) (q (q (w 0x11344f884ff0f62 0x2afc3e3821507b2 0x10742ea86ab0e3e 0xccc0a6826f04ea) (w 0x229a226c9df146a 0x2b346e089cb1f0a 0x422407d82431082 0x166427f8aa70a8e)) (q (w 0x11341ca88f50d82 0x9d419186ab0e3e 0x9bc20e85d5119e 0x283c4ef8a35029a) (w 0x11363d887710666 0x13fc02380430a41 0x11343218a308d5f 0x277c51a8333029a)))) (q (q (q (w 0x1b0607d832c889b 0x3ec51b8ab311e9 0xca41968397072a 0x399447a482d842a) (w 0xca41cb8395146e 0xaf415c882d0d8e 0xae619182150486 0x28dc47a85990a49)) (q (w 0x10c1948397072a 0x85422682b9008e 0xa3a15cc9df0666 0xccc0a682b9045e) (w 0x272a147ca3513be 0x3e9c50d833d0c8e 0x2ef446783230296 0xae638a8a010dde))) (q (q (w 0x3ec7688bff141d 0x13fc28e83e9154e 0x2c84546843c857b 0x272c26985df1052) (w 0x14741f482bd067b 0x27c457585a309fe 0x1c545de8a010572 0x9d42cc86ef042a)) (q (w 0x244c137814d146a 0xae659b883884eb 0x28dc32182771461 0x53451a821504ea) (w 0x190c88a8a3084eb 0x27c457587330b46 0x3e940a2814900e6 0x191c4e58e4121d6)))))) (q (q (q (q (q (w 0xcc43d887711022 0x8544d98a29072a 0x23d420e89130212 0x9bc467828f04ea) (w 0x277c51a8333029a 0x9be60b8330829b 0x396c2be8bb311d9 0x1d1c781427589fe)) (q (w 0xa3e6058f0284ef 0x132215ec6e10299 0xcb488e43319a4e 0x277c74f80fb042a) (w 0x210421583308667 0x28043608989024e 0x1cf4408833304ea 0xaf4436886b0ee6))) (q (q (w 0x3ec7688405042a 0x9d64ef8e9f0086 0x9d44e590a30299 0x9d607d823312da) (w 0x85407d832d1311 0x9d415e886d0e7a 0x13fc1474275919e 0x10c13a81211082)) (q (w 0x430a13ac14d13be 0x1ecc29985430962 0x12dc29a42bd89fe 0xaf478143318966) (w 0x253c290851f008e 0x53413a89df09fe 0x1b402a815c84eb 0x168c03d82c0857b)))) (q (q (q (w 0x165c2c280108583 0x10762178c868667 0x151c2c4857d0021 0x46fe88ce889b) (w 0x9d44b685270482 0x12ce4ef86af13be 0x113627f827f0899 0x49c4768ea91081)) (q (w 0x147429085890afa 0x113627f844d0482 0x13fc093828f1081 0x280422680470482) (w 0x277c13a814d0966 0x15f452f81de8483 0x90428f8e7b032e 0x12cc500844d008e))) (q (q (w 0x77e13a89df09fe 0x65a120c4ff0555 0x9de02384ff04ee 0xd541dc83951361) (w 0x49407a88f504a6 0x10d467d88411312 0x13fc4a78f030a66 0x9d40ef8277008e)) (q (w 0x28da023c9df029a 0x165447a8a011602 0x210447681250b12 0xa3c4c4842f0a86) (w 0x10c7da85330a62 0x13fc10a85210a3a 0x162480842759e06 0x77c023827484ef))))) (q (q (w 0x3292023c9df029a 0x1b5c4f841df8212 0x11e0a6804704eb 0x7320a6c1ed1529) (w 0xff2155c1c514de 0x8745ff43fd88de 0xd54138809c889b 0x320400980d101c6)) (q (w 0x32d478782010566 0x2ba437481b30766 0x162c382870d182a 0x117c7978d471a0e) (w 0x3cac86c848d0902 0x13fc29885c70a66 0x767 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(2,1531274456545304595),(3,9150553446643297149048),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496881),(19,1531270603892400133),(21,10773348923201055662093),(24,5679282683805473255364071801290758),(29,108314244620421),(35,11073994836),(39,1324114368627269641),(41,10551960982613777399815),(50,109414159106183),(65,62871558931741709610090631),(74,15089819494550180372486),(75,9150490359409638965264),(79,900812294652559497),(80,1026937826452086931),(83,9887945740058838016004),(91,41210530509533317509903960959219826808),(92,548888),(93,999887088877297679),(94,47525377332660032134062992879830302726),(95,3579060206902843064342),(98,2951807851951399550984),(103,549707644132965457774102315142),(106,5030609579219194894176842244415513),(109,1139548160517439581),(118,1040453574143418569),(119,815249400095285269),(126,1711436583582441549),(131,7895909072374262341653),(140,25388475337673277540712452),(141,1135044011402985656),(159,846777897163571333),(166,8191345248066774179987),(173,84627943648308485461057558),(187,15384863813639971528733),(188,2150128559605231334346751075393563),(190,126458199531606),(191,572010483016966175),(197,9224371956933029240979),(198,1153060607929049303),(200,549711270910478344306996428942),(203,8412674679794329354372),(207,136354877923448),(208,53198639737299335484866695),(211,544759509646406076895413289100),(212,905324691513933977),(222,66800826099900788803485832),(229,544759510679549850211432243333),(234,1026940575633997924),(239,11363757328497979400217),(245,12544348975607361216585),(258,136903425990740),(259,9445818456958974550161),(260,9445872500153832145056),(261,9445818456959444263057),(265,1335409),(273,1387164214124453908),(275,10773348923201055662084),(276,10773348927599370608644),(285,810742502202318980),(286,1026919682631073957),(287,1026915284316102788),(288,123709756727509),(289,1026919682631049348),(291,923348437818286213),(294,49187399152270641101922636954354393124),(302,1035923583082487942),(304,1711543788650594349),(305,207993875794555024665588318212),(306,1139534415213011092),(308,89471357796387604540751878),(311,93095147369108899786825764),(314,14362329209),(315,9445818456958840709280),(317,14906410433264648798261),(318,8412679160296561352741),(319,123709488251087),(320,9298059812248247607377),(321,3209972179398599802899),(322,120960574963781),(323,38085074311363110877102110),(325,38388006967746293205008432),(327,118211593953401),(330,97020983006028803072319536),(332,117108928127037),(333,102266259734690),(335,1441321209106374676),(336,8892371093253319286929),(341,623988277361513036796581281932),(344,76473081297118850762317849),(346,127008023060627),(347,1261054627659587589),(348,196269335887952),(350,1261048030455603207),(351,851282595832676493),(352,933471777132041410500056391705),(353,567044850418962585529831628948),(358,10551960975468025602070),(365,860289795288826018),(366,594274089346039146732810502280),(369,1265567026333163540),(372,5132046386646391550358984340963473),(376,435579043897361968613270922093486078681105),(394,1080968925808935056),(396,307042076661112988414421516332),(403,2287666510257906286612),(408,16040779983),(409,995412629462950021),(410,7637744768020833730696),(414,532377692877508431404082118724),(415,1157563659411259561),(421,876630),(434,1771072098453726347272),(438,1771072098453726330888),(440,139104932995256),(442,1878035133500973082),(445,2150158270771006118226982751887364),(446,229253879308365),(449,124258908332187),(450,187470759501844),(451,68726725001276),(463,11363433064927097757716),(465,279256163923689480),(468,1139514621251829917),(473,42540427879315699730085141207940759704),(474,138551150149807),(475,348491185430750558095227783178289392271492),(482,9335169515514951745656),(483,105014904504479),(486,176477790969924),(490,228702579818544),(493,32040297616812779986280454),(494,30225949719762040749342724),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,4685803659969039927738732335292563),(508,175930249535519),(509,101167217762452),(510,11953940565911451246596),(512,9335083938325132976273),(520,954875284611965060),(521,1026932878649892996),(522,1026937276696404100),(523,1026937276964839556),(526,1040455223410835663),(527,423386198627786759),(529,12027736550504854511622),(539,9445746396066402181280),(540,1035941177416278150),(547,169334790922293),(549,1035941177348661382),(550,454900949316870164),(553,4612194980717128302677),(555,66525352976425),(557,2695289),(558,15053020595190753755202),(560,923326993851793540),(562,932334193106534532),(564,986377388634980484),(565,123709488226502),(572,564567156877952006079993413780),(575,64987326798107940733657220),(584,9335178524913900683425),(585,138554573168781),(594,1860056472475123774),(595,1657386791655301168),(597,1035942826683719814),(599,14698602655),(605,8523413689380193239175),(616,572017632124321840),(621,65894390187793823386845316),(634,68010194889099754821902481),(644,1116972980930379863),(645,175929444237329),(651,3394583752918306299933),(653,1121522215726678163),(661,2951807853050911178760),(671,572017632124207135),(672,3394583752915957235720),(675,120960574595205),(676,1008924527857025182),(687,20771337599837721755763337266649415684),(734,2150173131189928875084353894891550),(735,277332120402588641210264829996),(743,4543789646985258791548579065503880),(745,126039224589476452859871317),(763,186922681524277),(766,15436906723),(768,16912449657),(775,3579082721601572380689),(779,9482761497890326970464),(781,1013428127954018461),(782,1261048030589820948),(806,1117019166727536681),(811,1035941177416278159),(812,34155733486834873408847880),(813,126459139055716),(814,13134644792563807461417),(819,1711436585461522509),(821,314470926191611300160465256496),(823,13429788193594314162220),(824,13429788191944442740780),(834,1080994217999302828),(835,1135039063399170237),(842,1080990362929848399),(843,2576140873485644109582157144866869),(844,4685896376522069377071),(845,519972560421519405021911862392804667146284),(846,13503584176538181550126),(848,13577375657532225880105),(850,131957436235950),(851,131957436039342),(852,131407076245678),(854,13577312605487772540976),(855,118211795525765),(856,1753209),(861,262466260059102798556430442500),(862,1134993975838253151),(863,11806479219254102499369),(886,138555311210682),(888,1335359),(894,1017930626324930707),(910,3579082725450735730696),(913,1751936540138848260),(914,3726571094801937276948),(915,1769950938648330244),(916,1787965337157812228),(917,68725651185684),(918,1751958533056086060),(919,1823994134176776196),(920,3318039),(921,1842008532686258180),(922,945855437886095507),(923,229252201357332),(924,4612140932572992053308),(925,563000536660877337),(926,3547445),(927,6003845802397697481859374094794756),(928,3318025),(929,1260136399559269751729759626670037723579990020),(931,127008023158985),(932,3318029),(933,3350797),(934,563003286043926557),(935,68916815457832183499653268),(936,3318031),(937,9335169515514481582200),(938,3481873),(939,3514641),(940,3547409),(941,626464157218677831915835392145),(942,10920927381589449711621),(943,9187505468939743592509),(944,208915598762076),(945,126459139768420),(946,12101424440460527869977),(947,1153060608666992819),(950,3449113),(952,3514649),(953,3547417),(955,122408425186410819356295234),(956,1008928926910234782),(957,3514653),(958,3547421),(959,3383583),(960,3547423),(961,402940847706408468003195696562057192480793),(962,3252517),(964,3350821),(966,3252519),(967,8117535783463230546077),(968,959382182505422981),(969,1842028325774876678),(971,3579091728799552012305),(972,3481897),(974,3547433),(975,1769972931565568044),(976,9150400306661633024120),(977,1783483730447679532),(978,14499618272979467206722),(979,1819512527466643500),(980,1842030525603495980),(981,14362673192),(982,1391681010844213277),(985,1040453574143000708),(986,2515281263158786803703400460992540),(987,119688342092277903713206338),(988,194065480204296),(989,120960574963733),(990,4462662491399139192998255449546760),(991,108312969494662),(992,17181909173),(993,572025878662783007),(999,3547457),(1000,279245718563225617),(1002,15301664868),(1003,126458199482454),(1004,3318085),(1007,14647174208971610841094),(1008,3318087),(1011,3023177),(1012,3481929),(1013,3514697),(1015,14942340130748496445506),(1016,3187055),(1017,14610298737421724516418),(1018,175930384293947),(1019,1819512527466668073),(1020,136901344862245),(1021,2271892347914856037619194541916176),(1022,15436079171),(1024,3318109),(1025,1720444884026638367),(1026,2693503890926592098321),(1027,229254349103124),(1028,1585335794821480533),(1030,1035946126091026566),(1032,3514721),(1033,756685010740740136),(1034,3657466509065925752195006043365936717879115780),(1035,990910129817288852),(1036,168797668190788820784223236571619326476292),(1037,1026900988382969956),(1039,900800198816596040),(1040,2555846082063747991168796903096350),(1041,954843394345042004),(1047,1134987379439861884),(1049,3416421),(1050,3449189),(1051,37782658488106155097006109),(1054,1139528917520195732),(1056,80273342496894),(1058,66524614721584),(1060,1080944183911415920),(1061,119996218156275477900419097),(1062,963850593599782998),(1063,311994441502579288907440308268),(1067,3481969),(1068,1035908187637710950),(1071,684627416702812184),(1074,77380587498728999716487330),(1075,762642399272778219490095046676),(1079,1008886589873487968),(1080,810728206269186100),(1081,37783101282034715055489084),(1082,127005942448287),(1087,16979255381),(1088,9445872508950864896200),(1092,1013398437112283152),(1094,4169401060404648001544),(1103,229260858400788),(1110,1153060607123661005),(1111,1335320),(1114,8301958157414907936913),(1115,572010482547023901),(1122,508962286787174429),(1123,262463237744567271133242507268),(1129,1878069770868924493),(1130,1387164214124421140),(1133,981901280825409620),(1134,8458705708371945295712828630147132),(1141,532374669825094139331352469529),(1147,126458267238547),(1157,1261054628464893974),(1162,46733740654612),(1163,1116972980930379903),(1164,68727060791341),(1166,13134568224770857803817),(1167,3726625148993387438105),(1168,1387164214594281513),(1169,130579631929373738161274928),(1170,1135030815585640611),(1171,75264044999736403487424647),(1172,22065479058416164518830105),(1173,123314344747336099095494722),(1174,136349240836228),(1175,1153060607123431581),(1177,900803498021822473),(1179,1585336894333091871),(1181,1333121018059104264),(1182,4685981958111477760031),(1183,138548934582325),(1184,594282856124500891624589729940),(1186,5192923328738667914020240177209492),(1188,1878056573507633157),(1190,66522131382292),(1194,68915560935102388437680265),(1202,117108659953811),(1208,1878056573977665577),(1216,89464606292576719952224264),(1222,1117012568181407864),(1224,67708074105658291420119173),(1225,10920936384940078211079),(1226,46732801343517),(1230,4612194980714175078429),(1232,77380587588826833874542796),(1233,76170148564171179724021801),(1234,633901773380108981305634709661),(1236,9445872508401511735444),(1238,1116972980930379896),(1239,1153060607526084765),(1240,8120680508),(1242,13577366650332836864017),(1249,12987985061900783788040),(1259,13135667103081882558537),(1268,56494056015493839417948360825565659140),(1276,13577375657530682368048),(1282,1878069771338743868),(1283,12101424440460393652249),(1289,8302034753246343700625),(1295,1657386792527724585),(1297,122060220596390),(1298,126458065313876),(1299,1441214007326769193),(1301,1010265462141191375150966882370),(1308,15089828501747556081668),(1309,2892057),(1310,3579091739243838603272),(1311,828761848849604741),(1312,12752191669),(1313,8486470663288422391942),(1314,1711436585125765173),(1315,309519165702428380786294431785),(1316,4169450604948820926500),(1317,1387155418501259289),(1318,3416445),(1319,4612194978516762697788),(1320,37783101282034713646039069),(1321,8855473082259450224692),(1322,1026930674659663941),(1323,1126026365982359730),(1324,9445872508401176191124),(1325,3383679),(1326,56826191963905616159858828),(1327,123709488226505),(1328,968391031363379333),(1329,7933045796687095840900),(1330,1387177408263856153),(1331,169328347684889),(1332,1013411081899679880),(1333,1013398437113085968),(1334,176475173322772),(1336,4685968444013859700798),(1337,3416405),(1338,4169419077552741883933),(1339,436900846270644272),(1340,139104932864153),(1341,3136225748696426741789),(1342,828761849185280148),(1343,1337624618223345684),(1344,127008023134409),(1345,37782916774054982498877460),(1346,123709488251039),(1347,194067829268500),(1348,990909030104408265),(1349,122060220735623),(1351,7010478906672380321934),(1352,1445688469291827220),(1353,71939277553794800009076881),(1355,7464798320405253933127126395519024),(1356,7859141737249454137405),(1357,1585335794821365837),(1358,262470492037476332793191841836),(1359,1585335794821341257),(1360,846777897163399315),(1362,7933005284632488460420),(1363,120960709206164),(1364,12752191635),(1365,1153060606586691772),(1366,16644751480),(1367,968362990125498500),(1368,10367871872285746208793),(1369,1139527817807241364),(1370,6198831172421740118044),(1371,1121513417351659677),(1372,508960090515554321),(1373,1441214007326769197),(1374,105015844151461),(1375,3416373),(1376,9445872508950931939516),(1377,9445872508949925167261),(1378,113260906021007),(1379,2793781),(1380,3726656680787848798228),(1381,382843355278901268),(1382,118211594494087),(1383,279803768023152502811975254024),(1384,229253879201812),(1385,20737130544),(1386,3579082728199984545812),(1387,3514709),(1388,9335178533710866424028),(1389,725163659088871452),(1390,1153060607593250925),(1391,572017632325533727),(1392,123709488152735),(1393,14161477798),(1394,9335052421375286984858),(1395,9445872500154973159629),(1397,14899929301),(1398,209460992057364),(1399,563000534983155732),(1400,9335174030109158318237),(1401,169882935853116),(1402,4612100382582011887636),(1404,4169419057209629024276),(1405,12986944727638283509791),(1406,176475643224084),(1407,905311496300560529),(1409,136901613223960),(1410,1121512867863625752),(1411,3121473),(1412,68725651259452),(1413,1337602078234935316),(1414,17614238560735380151456110419145769004),(1415,98966516506685),(1416,6789163015433608175749),(1417,2629929),(1418,67707742001203571661725838),(1419,9445818456959444811983),(1420,10201260056),(1421,66498779337604652276875317),(1423,175930383663135),(1424,3449161),(1425,3579091732649990455304),(1426,1121513417351659653),(1427,3579091732649990471688),(1428,9445746396615218036881),(1429,7859159753297432559769),(1430,1031425481885720733),(1431,1139514621721690274),(1432,3449129),(1433,1337631218984419376),(1434,117657945759768),(1436,229256563753020),(1437,13134568224769045602309),(1438,194072191664188),(1439,563003285909930044),(1440,9335079439123485098071),(1441,101167217803412),(1442,208915598639157),(1443,1139531116677685405),(1444,119989097659022580941733892),(1445,106397278614312723568787504),(1446,71333560125763488272449669),(1447,1603336997244936233),(1448,229254349103172),(1449,968354193227153521),(1450,69823768085953089964859545),(1451,508960090381336593),(1452,10920927384338698674214),(1453,981897982156111924),(1455,1139534965237235890),(1456,1531277205324603421),(1457,4612172460519632535612),(1458,1950127363832848409),(1459,563003285439946777),(1460,169333179719700),(1461,34088887427092),(1462,1531274456545533977),(1463,1585329197751697481),(1464,563003286044246076),(1465,981897982155882520),(1466,175929444253737),(1467,176480005750844),(1468,720660062952104069),(1469,187468410421256),(1470,1585329197751713809),(1471,1531279404817883209),(1472,810733700538114069),(1473,37783101282028116576018457),(1474,851279847053607069),(1475,27808430126430261910773785),(1476,67101803230257777208451229),(1477,117659824807988),(1479,8855464086055177527368),(1480,12101392913613734617113),(1481,8412616116498780954676),(1482,1657456611449118793),(1483,1878069771674361916),(1484,103366442524836),(1485,99136086609449551411879943),(1486,99136086609449551411879961),(1487,1387155418031357977),(1488,7047484996348241321992),(1489,136901345706132),(1490,3579082725450735714312),(1491,15385039467768931754009),(1492,436900847076155412),(1493,436899747094724628),(1494,12101573072442572193860),(1495,4169401060405453332500),(1496,563009333223718960),(1497,1013428127752904905),(1498,4169450602750603296816),(1499,1589814653826416708),(1500,34155881083315910609543238),(1501,12101519022650443767878),(1502,1157562001888608368),(1503,76473450434678256271859860),(1504,75566055071195379098968221),(1505,153940822007828),(1506,1531279404348022804),(1507,3579051200253008257044),(1508,2213847999418284015624),(1509,13577366650333441073200),(1510,10920981453922841731110),(1511,154487558414356),(1512,1135044010799005880),(1513,136901815607429),(1514,2695449),(1515,34155733401264832295149588),(1516,14899929235),(1517,900799097895395409),(1518,66497856775238581711151237),(1519,136901815607460),(1520,2287612460463764455441),(1521,756683907134595081),(1522,3579082725447514095624),(1523,16711663797),(1525,154487088513044),(1526,1531277205324800068),(1527,414377896640151560),(1528,3579091732646768836616),(1529,16912449623),(1530,16913186940),(1531,572025879400980511),(1532,1585320401457291293),(1533,15053002578593220976646),(1534,563012082002788393),(1536,2629913),(1537,270242367599198228),(1538,279249566853939220),(1539,12080308276),(1540,14362771508),(1541,127008023134343),(1542,16107880560),(1543,10603913246),(1544,8486430125394151063736),(1545,4169419053360532922388),(1546,1153060608667254963),(1548,1878069770600489028),(1549,176473294159880),(1550,4612194978517769330748),(1551,208915598770229),(1552,1261037034399662085),(1553,10920927384338228887560),(1554,66498779238544706425299091),(1555,62870636653085369849487502),(1556,105007387418644),(1557,154485410668564),(1558,72845455256526777146785932),(1559,5192923325414011220622115417260184),(1560,14362329191),(1561,117659019501608),(1562,89464237222577360865640473),(1563,963862685744357416),(1564,8449568153646822473861),(1565,945843343459516563),(1566,1585320400853270605),(1567,2555858464788871334371309776289822),(1568,15436791934),(1569,32040297639339025064321033),(1570,235299515310100),(1571,136901614051380),(1572,10331005443125257904136),(1573,125358687903844),(1574,15302574180),(1575,4868332964281059952614886513688712),(1576,66499000599473590939918484),(1577,3579082728199984422941),(1578,436895898468261917),(1579,68725181423645),(1580,229255422976068),(1581,34088887427108),(1582,1711436585461653596),(1583,279808000370424893023302664236),(1584,414377898989232148),(1585,175925887311889),(1586,4612194980716322660377),(1587,8302025743298779676831),(1588,8302025743298712887456),(1589,118211795779732),(1590,175930249445405),(1591,4612194980716792684617),(1592,1711436585461653564),(1593,1715930838434750537),(1594,209464213676100),(1595,136901949800601),(1596,113260906135695),(1597,2693440830086247030804),(1598,10920801280799883444249),(1599,1531292598487195668),(1600,12819210398),(1601,37783101282028116576272420),(1602,1135012122142802076),(1604,123709756727494),(1605,14430027923),(1606,900799093062967305),(1607,2302073),(1608,12987985061900918005828),(1609,9150553444994096554104),(1610,109413756452999),(1611,14942245541958624911366),(1612,4612194984565083021341),(1613,9482639886410763673736),(1614,8486470663287348805800),(1615,8486452634594114289798),(1616,828754151395762311),(1617,6789217068524942598277),(1619,1040435979876712623),(1620,102767107283359978630840340),(1621,9445746393866908729503),(1622,9445818456958974943392),(1623,9445746390018416705693),(1624,9445746396066401747101),(1625,1071983720074371111),(1626,626465669888815059372287918226),(1627,127006949179570),(1628,1040449725516939442),(1629,3481957),(1630,101165808427141),(1631,4169450589554852831249),(1632,12349489215),(1633,8707854109071897624645),(1634,75564874335441879278280861),(1635,7464233777429254097189286195888156),(1636,8855473099851636269140),(1637,959382182505652377),(1638,4612194984565083340848),(1639,9187262269611392098457),(1641,959382182773956756),(1642,500950148459655933253255014664144809173009),(1643,127005942497415),(1644,1080943083862237225),(1645,67101729398244386517786769),(1646,74961555258889419034435704),(1647,1080983771162443888),(1648,208915598581789),(1649,8449437547608159715461),(1650,12349513903),(1651,9335183005970720981154),(1652,314470925933311835585707646984),(1653,131951059410985),(1654,563012082606768169),(1655,101167016493119),(1656,999900284091367583),(1657,1661896989560578108),(1658,66497856797758229383905413),(1660,117110136324243),(1661,7859209291242790887558),(1662,9298239956233342033961),(1663,1661881595122647120),(1664,175934209933372),(1665,954848893111279751),(1666,8855337958878606925848),(1667,1139534415078768788),(1668,2150158270771006118241827769647145),(1669,1116978477884440637),(1670,1878069769794920477),(1671,9445872502353862287573),(1672,2031703),(1673,8120680496),(1674,1135033560404377661),(1675,1135017067729715261),(1676,981889732597473426),(1677,1130533264211607716),(1678,1585336894333083677),(1679,9298185943824139460677),(1680,125355601207437),(1681,454896551270416425),(1682,12987070831177568526416),(1683,14430027871),(1684,128452537753131901748846600),(1685,37783101282034714921214012),(1686,7047444454062500708488),(1687,66498484090639526938181777),(1688,25568968752),(1689,127008492937417),(1690,102762421323924269040902169),(1691,12101573072442572177416),(1692,29319845709414273399365657),(1693,3579051200253008257049),(1694,968389382498754719),(1695,1265562078530797588),(1696,3394583752915957219336),(1697,3394583752916225695752),(1698,1116982327584538756),(1699,1067478469435760772),(1701,77380587498732848208527522),(1702,2150190453584585897409895756611588),(1703,14228070484),(1704,3407843476352229105886034408046620),(1705,851249056633888809),(1706,693309292636407484270724194324),(1707,14227923028),(1708,76472122102460217629556876),(1709,72543408318602903630782576),(1710,123314603042287727034376258),(1711,1139540462862303411),(1712,626470203840285498541820240044),(1713,16846086342),(1714,1261030437598470149),(1715,1585320401323122719),(1716,15436775508),(1717,1603343596529229865),(1718,175929444237353),(1719,202326246514736),(1720,16644882519),(1721,126454307217436),(1722,3023129),(1723,968371786755506323),(1724,968373436358566035),(1725,77380587593326032837787810),(1726,15436316700),(1727,25994340227052891329839108),(1728,15975119085003753070600),(1729,62870636662092569238446220),(1730,72845455265533977341075596),(1731,1121521663688900766),(1732,1531277205727518788),(1733,1040432680939151519),(1734,1585336894333083733),(1736,1585320401255964703),(1737,1445681871416770568),(1738,1261054626988498963),(1739,954862087519248519),(1740,279249567927812104),(1741,846776247694557221),(1742,1013429776953188487),(1743,1585320400517718047),(1744,138555311210687),(1745,14362288214),(1746,7674777890300112208007),(1747,2891897),(1748,1139528917520589001),(1749,37783101282028116575985681),(1750,9150589481488032718968),(1751,76473708644076886600966264),(1752,572010484359102495),(1753,24763662384),(1754,8120664112),(1755,1585320401457192977),(1756,99135643833552435346219033),(1757,9445746393866841956512),(1758,67103315809226976193020038),(1759,186931808477204),(1761,1585329197751640141),(1762,139104932864184),(1763,6789217058628868120709),(1764,9445746397715266904224),(1765,1261048030589820950),(1766,7932996253789706584092),(1767,1603350194404761668),(1768,122060220211335),(1769,1585335794821406800),(1770,9445746396616157946057),(1773,118211393142943),(1774,564556275180358766082282168468),(1775,1914091971422060592),(1776,12101519022649973981192),(1777,569517405582639575214889050260),(1778,118209849139335),(1779,12101501004952929615880),(1780,122060220457095),(1781,1819524075560099884),(1782,6973198049026039291924),(1783,828761847977156755),(1784,828760198239912071),(1785,1711436585461653557),(1786,208915598639163),(1787,4612194980716792545333),(1788,544997683829129289),(1789,208915598712877),(1791,436900846605934612),(1792,314468810091802611547632033836),(1793,118210789048486),(1794,1657386792527863825),(1795,63778253305456582278062212),(1796,508966138031079441),(1797,67405547489276525028122632),(1798,9335083949870273822884),(1799,1153045214430617760),(1801,14093884491596093440062),(1802,4169459609949858037808),(1803,828746454008995973),(1804,108313439436965),(1805,12544348980005004877844),(1806,68915560935102388437680260),(1807,9335178527112722612397),(1808,6789122481387425898629),(1809,14430150854),(1810,7859128219301800099880),(1811,120960709206212),(1812,1031445275242807497),(1813,12101573059248096747537),(1814,9445872506202488479932),(1815,9335178530961348853917),(1816,12544240884268099248148),(1817,1531276106215890964),(1818,1126026915805282482),(1819,563012082606710825),(1820,120960574963845),(1821,3394583752915957235732),(1822,1603340847750488137),(1823,1333105624627838993),(1825,12544222866020157857817),(1826,77380587633858430155210914),(1827,76473413523137769741950997),(1828,9445818456959444811977),(1829,990909029500035205),(1830,1477242806694649923),(1831,76473450434700800018325649),(1832,68725181497373),(1833,4462669916623847844076646281920645),(1834,8302025743298712903840),(1835,549711270947254738864305225870),(1836,169330495365149),(1838,1603336997177827369),(1839,77380144799411770892746909),(1840,1031441426750709908),(1841,1032510908915233516076616982548),(1842,9335178530960543547549),(1843,238048294379540),(1844,1261030437329993745),(1845,8117414157133615931525),(1846,950360688592978068),(1847,9445746393866841620625),(1848,1607818055877165076),(1849,14430126287),(1850,122060220801231),(1851,1008926177728544926),(1852,80273342496871),(1853,117112082899092),(1854,1013429776952729726),(1855,9445746396615687774361),(1856,175926021529617),(1857,1013427027905642644),(1858,122060220784775),(1859,4169459615997775970372),(1860,9445872500154972758173),(1861,1040455223679312073),(1863,9335137999112780685444),(1864,169334790389813),(1865,544997683828957251),(1867,1139527817807241369),(1868,1139528917520195737),(1869,9335178518314481852525),(1870,16846143703),(1871,1031442526463664276),(1872,8302034745000006516893),(1873,8302034719708084838542),(1875,120960574455955),(1876,123709488226439),(1877,77380587593326032367927453),(1878,1031441426146336915),(1879,8781690636507039613100),(1881,209461126332464),(1882,7674750867053080682629),(1883,140754199945369),(1884,1657386792661884945),(1885,1531292599292960788),(1886,7859141737249454194841),(1887,5192923324204900888526354222653589),(1888,1657386792661942313),(1889,1711436585126035509),(1890,990910129816969369),(1891,62871706577752443885592712),(1892,72845344589573134576918664),(1893,64987400661665223802036359),(1894,905324690909896839),(1895,1585320401322975249),(1896,1031445275377049801),(1897,11946737727),(1898,14899962071),(1899,1013429776952729733),(1900,991299),(1901,2031683),(1902,12349513894),(1903,544975691784421384),(1904,12349390995),(1905,1134976381840236629),(1906,1013411081765462164),(1907,1153060607592603709),(1908,1008928925903593630),(1909,193520556818509),(1910,9335178538108174434461),(1911,9445746397716004733009),(1912,175930383761439),(1913,1121522764542165092),(1914,626473226191728006767756697757),(1915,169880721203220),(1917,17181909145),(1918,9150292209824074612856),(1919,2515281262251981731506388558430236),(1920,15436071033),(1921,1884281),(1922,7822122094977765023765),(1923,954848886466486293),(1924,12148138137),(1925,8191322730618124664967),(1926,67103316016415099577221252),(1927,103915929854108),(1928,1035908187637710969),(1929,1585320400316342301),(1930,125906229338245),(1931,1067476821644779680),(1932,990909029500002437),(1933,12752167065),(1934,1071983720075411495),(1935,10920927384338698674184),(1937,1040453574143393927),(1938,959367885968441477),(1939,7342691439533838475398),(1940,2693494877130267500564),(1941,1139534415213011140),(1942,120960709206149),(1943,1139534415213011077),(1944,127006345175209),(1945,7933059271747420364808),(1946,1842030525804879918),(1947,15385039467770274029609),(1948,2693503884329522348057),(1949,13134536690777708732457),(1950,1711436585126027349),(1951,1878056576125411401),(1952,999917328065298598),(1953,10920801280799883427865),(1954,8043708269824278659174),(1955,6653194914736109980405179775090713),(1956,1035941177416278183),(1957,12349513876),(1958,15975119085003753037832),(1959,1013427028241186973),(1960,68916889244808478203641988),(1961,1878047777884643353),(1962,15385147562959034818633),(1963,238049972101149),(1964,14647097636781151133702),(1965,10920981420936351916049),(1967,1333156202632519688),(1968,9445746397716005183695),(1969,3300664114626740771555920539435111211285495812),(1970,9335034403677772824780),(1971,11363649242107258052628),(1972,139100368904345),(1973,1139510219982995480),(1974,1333091880732368901),(1975,1135008823070654488),(1976,1261055727171215367),(1977,1387137825308483604),(1978,14093884491595489198127),(1979,7305658338148032249991),(1980,208924121587765),(1981,119688268305299409180672066),(1982,9335047906772287815708),(1983,1387177408666705956),(1984,1783483730783207455),(1985,725163654659670032),(1986,1261048029516038161),(1987,2662693),(1988,1035947774888738918),(1989,1477232909882040388),(1990,12349513749),(1991,981897982156013608),(1992,8781690632659889864870),(1993,1819512527668027438),(1994,8855247886883912065045),(1995,810733705034899477),(1996,8412399899736201928725),(1997,8412526029114077519893),(1998,6789163015433339699345),(1999,2150158270771006118243477641142318),(2000,4169148828035968040968),(2001,13134644792563807584292),(2003,1139537711398584407),(2004,2150158270771006118244577152696351),(2005,8486484173537817460935),(2007,77380587633858429484122274),(2008,6678405983748827086872),(2009,702630817612669013),(2010,15503630505),(2011,126453636186244),(2012,15089819494548301324294),(2013,76473450434700800018735264),(2014,1657394489444892719),(2016,1013411081899679892),(2017,9150287705672744869909),(2018,1035908187637710935),(2019,126455917830196),(2020,1121495274604191796),(2021,4169459609949992255536),(2022,62569327476838052316414088),(2023,136897654194248),(2026,9150598491985956544632),(2027,9150598490336890331256),(2028,6420241645857810899091),(2029,9335137992517052792977),(2030,9150598493085333971064),(2032,77380587539282836839481501),(2033,2150175607069896720337864199553028),(2034,3023169),(2035,131956831289431),(2036,1013431426018943123),(2037,4169459609948582821936),(2038,1013411081765462152),(2039,1657386792527716400),(2040,4169292961915741569041),(2041,1932099771653857353),(2042,74961702832839809687953528),(2044,626465669999504546960073957460),(2046,7342632901535245418628),(2047,187472437223453),(2048,53332018634781),(2049,2576145827664243249198766473297964),(2050,2535563671855448907461402672087084),(2051,1585329197751697425),(2052,262463237929012188374643032068),(2053,4169292956418183430161),(2054,614061785242782267584641441812),(2055,97868280283295),(2057,126454441107486),(2058,229253879078941),(2059,66499000473372251483439244),(2060,1884247),(2061,175929444253713),(2062,9335169517714511872120),(2063,14093884491596093440031),(2064,8117288054694178029629),(2065,9335174024058354057312),(2066,17181909161),(2067,702630816807034901),(2068,4169459615997507649616),(2069,3726625148993387438100),(2070,1121482075967914012),(2071,13135149189122788597801),(2072,12101501001654058950673),(2073,136905371730020),(2074,15680241429890661425200),(2076,1153060607593504956),(2077,619039842045550389301737676957),(2078,21103786620225480697445307646606786604),(2079,172882219992887139989534888947869112811564),(2080,1878056573507805204),(2081,981897982156275784),(2082,16845881510),(2083,1139540462795194525),(2085,77379554490089513927573649),(2086,7342290585626864066628),(2087,860291444757594268),(2088,8191129076934129213582),(2089,279807698323486957053413761044),(2090,77380587539285585618550941),(2091,75264118678596069088239718),(2092,136899936329864),(2093,15975389330119258873894),(2094,1771072098453726330897),(2095,136899936329876),(2096,3726521559055132393513),(2098,9445872513899338244253),(2099,9445872506202152952006),(2100,29319919473868719998050324),(2101,14906410425567597281333),(2102,68009751991577410062631048),(2103,1657454962584191017),(2104,127005539819679),(2105,154494067712020),(2106,1004404982089474194),(2107,279256165802967060),(2108,74960189938588396257591416),(2109,15435874391),(2110,8486204891529061244949),(2111,8412417914134711410709),(2112,1000293939306801620494588444716),(2113,15089945617330315075628),(2114,1842034377115516977),(2115,9335047913926496157736),(2116,139102516387987),(2117,16980279383),(2118,122106193763037307189305397),(2119,1585388572453380169),(2120,30527332516336523653840904),(2121,30528070408621319537238036),(2122,34155880975208076122726420),(2123,194065480204308),(2124,12752167078),(2125,1445711009280237588),(2126,76473708756679523212951740),(2128,66522131365896),(2129,544975689837912084),(2130,14905446626656480796713),(2131,69219305189672520399831245),(2132,76472712533407705502777368),(2133,1157564208629399648),(2134,64381941429492603098791988),(2135,8191286718314249969809),(2136,8301967182756507279505),(2137,9335065932723455115348),(2138,9150485859658302169097),(2139,571990141581910036),(2140,14906410433264648798268),(2141,1139534415614607388),(2142,1819512527667970077),(2143,1026935627428962436),(2144,74961259836229473207877752),(2145,1031444175731146949),(2147,237501021929552),(2148,14906410433264178659369),(2149,9335119967121145446562),(2150,544997683829112905),(2151,9335047913926496256052),(2152,4169401061504159547433),(2153,119687567112829833253822501),(2154,92368641335345),(2155,62870046294216368882516103),(2156,76472970819349935096955080),(2157,18135842865286575351300104),(2158,455610297134778458002910683172),(2159,12752044179),(2160,120960977641668),(2161,175930383654953),(2162,127008492937383),(2163,77380587593335930254500013),(2164,8892168410377017901201),(2166,9445872497405590012092),(2167,10330361342607443001361),(2168,1603336997580382213),(2169,118207835963539),(2170,3726481016211514793992),(2171,76473819383094721889534152),(2173,122060220711091),(2174,89469365989441437534855204),(2175,633901773527669425848631042248),(2176,77380587588818580288208924),(2177,66528037273641),(2178,38085258972461381533925406),(2179,126458870620256),(2180,6789122479188067098759),(2181,123615875086324775648419849),(2182,1261037035473543173),(2183,175924880678941),(2184,981899631221940350),(2185,13422764104),(2188,14905514205389902970926),(2189,307042076882518952194490089516),(2191,175926021627933),(2192,10201391128),(2193,64381978300462753186365464),(2194,10920981438528873594905),(2195,127006345150599),(2196,9445872508950931792053),(2197,15033376864),(2198,8707894651364685815941),(2199,34088417525789),(2200,11275132968),(2201,279803768539683866969412804633),(2202,15033229408),(2203,15436873824),(2204,16643981415),(2205,2576128490155799620174094440710188),(2206,13422616648),(2207,454892702644117533),(2209,10939998328),(2211,1335417),(2212,80273342496889),(2214,34155733401264833704566809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ba237c5c11da9 0x2da2259c4e30e32 0x172c86144c98e7a 0x101e20387908d83) (w 0x3dda3c8c12d11e9 0x30458a85cf05b2 0x140c093851e85b3 0x20b67ab88308b9f)) (q (w 0x1ac03d847b07b9 0x57c0d28519000a 0x1dc43bd8ad71aca 0x3d41f143dd8216) (w 0x171c78648ed8086 0x28046e28a36929f 0x326a537c6db1333 0x29ba546caeb1bca))) (q (q (w 0x3bec54689ef0baa 0x37140988121105e 0x36641228ae2952b 0x5b42f680690a3e) (w 0x25ac17e8efb20be 0x26641e18efb0c2e 0x2a547e089110baa 0x2a3440649999b8a)) (q (w 0x18cc3238a6f13de 0x37142ea8efb1332 0x147c2f6816a9333 0x38642f6852494df) (w 0x1b3c53e8ebd02d6 0x24fc53d4a6f94de 0x3e5c6a04a7b91e6 0x2a567c083d6951b)))) (q (q (q (w 0x2614551c6d31311 0x438c3bb87a695d3 0x2c0636c898895ef 0x136e26d84250021) (w 0x3a0a58ac4ff1811 0x2c044be4b1d8812 0x25ea5aec625166f 0x28144294b6998de)) (q (w 0x2e3665f8890940b 0x2fa627784e516b5 0x394a5ffc5c51ec1 0x5a260bc4630b22) (w 0x29e44c34c878252 0x5c401e80e89937 0x22440ff808909f2 0xbac321895105f6))) (q (q (w 0x1bec6398974807b 0x2c440b88b0f0262 0x2544448808f03fe 0x260c33082fd0602) (w 0x2d744bd8c9b007a 0x2c3c5c98a82807b 0x3ec098812912ea 0x224426b8ccc9507)) (q (w 0x311c01e81710112 0x25ec3308a8312e6 0xf65ae8c9b0aa6 0x22445878a051369) (w 0x198401e81ff03f6 0x154c64d8b5d12f6 0xf0c584403d92e6 0x2a0e3158fc6940b))))) (q (q (q (q (w 0x31ce4c18b119312 0xa2c4c4403d807a 0x2d744bd82fd161e 0x191c4a880911fda) (w 0x19044c1863112fa 0xf66238c9b007a 0x1ae2145c631166d 0xbfc26b838919e6)) (q (w 0x22401a8891039a 0x5c201ac1290cc2 0x25ec0a980351606 0x25cc01e8c9b16ba) (w 0xd609481fb0516 0xf601e8b151c71 0xa2c5c98c7518b9 0x15c45ae897b0cc2))) (q (q (w 0x236464d803d12ea 0x3f244c44035806a 0xd601a8951007b 0xd601a8a831305) (w 0x15c40b8c39d1409 0xd601a8988962b 0x322c18f8cb90895 0x112e6f288710a0e)) (q (w 0x112c0b785e91df5 0x2c0c5c585c5006a 0x4012225c98902a6 0x1ecc7e34c9b8d22) (w 0x4747724ca59236 0x26246528b8a997f 0x38f201ac0350896 0x25ca15cc4d30572)))) (q (q (q (w 0x18c47e3444b8516 0x172c26d85329717 0x329627f8da915d6 0x19aa5c5cb8b12e5) (w 0x168c5754cd185fa 0x33de2788d8499e7 0x35262ef8dc30f6d 0xf44a8807b16f5)) (q (w 0x18dc5c94b7b8896 0x112c21d8b7b1c86 0x2dee46c81531f2e 0x15945bd86591305) (w 0x112c03d81531f2e 0x2dee46c803d12a2 0x260c2698e0b15d5 0x254427f844b00f6))) (q (q (w 0x363e6038977007a 0x363a6e0c00b0279 0x2c465bd89751622 0x18dc4c18a5319a1) (w 0x17441e184630826 0x26242ea843b11fa 0x2dee225803d12a2 0x430c3258b0306e1)) (q (w 0x21c421a8b7b0b96 0x2a9c28e8e390242 0x2bac2998e73219e 0x112c21d84ff19e6) (w 0x261c58888b3007a 0x25ea588cc0712ee 0x29d44bd4b7b96fe 0x2cdc31589830c4a)))))) (q (q (q (q (q (w 0x112c46c8b1112ea 0x363c74c88b29623 0x18945bd8b7f92ea 0x261c2f0882714e6) (w 0x134c5888c0712ee 0xc25bdc44b1306 0x57c63e850f057a 0x25bc459807b140e)) (q (w 0x1dcc4a882fd09a6 0x2154590885d0f3a 0x352464887de8063 0x2eec69b806f09a6) (w 0x18944ba897b1726 0x2c8440880311d32 0x25bc760885510b6 0x25dc21d898712fe))) (q (q (w 0x184c5888195180e 0x254422584d31312 0x1bc2114031807a 0x1f7e2698bbb1a6e) (w 0x1fa43e7882b1695 0x1f743ef4b4b8fda 0x15542b08b930f4a 0x25ec21d897f12de)) (q (w 0x1a443128b4b16fe 0x26244c38b7b0062 0x184c5888c0712ee 0x260c17e844b09a6) (w 0x2cdc315803d12a2 0x154c2c98a8c8063 0x371438a83b28f4b 0x87c087836c8767)))) (q (q (q (w 0x57c731876a843f 0x197c0fe8b8c8fbf 0x25164c1870d128a 0x12fc44881fd0bf1) (w 0x1f245908f471c56 0x3e5c4a2838907b2 0x260c3d287df01f6 0x10ec4ba8b9312f6)) (q (w 0xbf4459895100f6 0x260c1d9863312a2 0x3e9c4bb862b0c4a 0xd438a8b0112fa) (w 0x112c21d803112f2 0x17045f44031930e 0x2d6a225c5f30bf2 0x112c2c08e6f0b22))) (q (q (w 0x15c464c444b83fa 0x224422588d90f4b 0x31b2225c6611b56 0x1f7e46c8b0f16ee) (w 0x49429984350039 0x1f7c2c68aa71c72 0x192c225897509fe 0xd4459825f05fa)) (q (w 0x25ec33086ab0876 0x40944a8444b8062 0x112e6398b5d0896 0x25ca3f3c7e7143d) (w 0x154c77749458c62 0x2c0621a8e22951b 0x2c3e2b18b3d0bb1 0x1bb217bc2f70d71))))) (q (q (q (q (w 0xe0e1c186d10a9e 0x2d6a588c32101f1 0x152c3684b3da14e 0x2d2e07a854b8a62) (w 0x2cf25bbd0970bc1 0x2cf627f841d08de 0x2dee039806d0e51 0x25ca5bfcda70bc1)) (q (w 0x1b4c4c24b8d8896 0x200e2da880298e7 0x113a64cc5b50bbd 0x2447034cd1810e) (w 0x2a4e1988a9299e7 0x12526a4c45f1dd1 0x2ba205ac403016a 0xfac5f644038062))) (q (q (w 0x2fb603f90d687d7 0x10f422180510845 0x336e0f78cda9b1f 0x369e2d884c10bb1) (w 0x375e27f805f0a65 0x14c420c85a3164d 0x31644294dd98a66 0x3bea62cc9b50cc2)) (q (w 0xc401a86ef0e3e 0x26245418aa3130a 0x2e2a6fecaa3130a 0x34a4415444b8896) (w 0x25ec269807b0bbe 0x18cc312897312a2 0x260c36c897d0c62 0x25e457585a31506)))) (q (q (q (w 0x112e6fe88b30896 0x1d444da804b0179 0x1dfc42b8b5302e6 0x1a4434981c92102) (w 0xe3c3e287cb024a 0x1f7c26883890736 0x254417e8387163e 0x25ec330894512fe)) (q (w 0x18cc1e18031167a 0x23f471c851d091a 0x178c2f48b5b0e9e 0x10742d185c10b8e) (w 0x2cf44a2843b09fe 0x260c377844b0e3e 0x2f67e38aeb0062 0x25420b9c1372159))) (q (q (w 0x1dcc0af807b0c86 0x1d1c4b985db1062 0x2c040b988d90ad6 0x25e40188dfd1166) (w 0x2f47e3844b0e32 0x2f657585a301f6 0x2bac2a18e7316b5 0x13fc05e8e7b0a3e)) (q (w 0x16145e040bd98e6 0x112e0098dc082e7 0x1d4628e8f270aa1 0x1f7e2e085c516b5) (w 0x205a4a2c585202d 0x127c54e4a83881e 0x2cf605e8988893f 0x367a5adc1fd0be1))))))) (q (q (q (q (q (q (w 0x29cc5b04b8b8982 0xb9c3534b61904e 0x340948c168d4f 0x12342084bc183f6) (w 0x4ac45c40418082 0x32a260bc97311be 0x29cc5e24c7394e6 0xddc15982da9953)) (q (w 0x20e275808285b7 0x3b0413586891e39 0x34446d144eb85fa 0x22f408488e29a23) (w 0x33544644dc192ee 0x5248044dfd9162 0x5243944e07828a 0x16345944e0b828a))) (q (q (w 0x1b5c4f74b2983fa 0x15ec22a85749c23 0x15d6173835488ab 0x23c44b487a51459) (w 0x1b6c4f0457b93b6 0x34445564e199402 0x368e6d189ec9a23 0x3b7a71ec01d1091)) (q (w 0x84c4a14e4180f6 0xe0433e86ec8427 0x1b4c518494388c6 0x43ca729ca2d1c87) (w 0x18947294e5b8676 0x14145af4e538c46 0x442068e0c96bf 0x1b4c4674e0d8472)))) (q (q (q (w 0x25b2741ce411cc7 0x444c7418e8d8da6 0x271c17e89289d07 0xfa474188cb12d2) (w 0x2c7c5898f429253 0x25a44e3890f05fa 0x41b2741ca351196 0x33544434e9589de)) (q (w 0x44944474ea59162 0x3a945f1844109ae 0x224c74089569d4b 0x1fac42b8e951d4a) (w 0x21ac43487cf0f3a 0x427474186e110da 0x1cd4172818f0b36 0xcec55e83c70536))) (q (q (w 0x184410a8237066e 0x2741dc83811252 0xd641aa86d10cfa 0x2d4c77085070036) (w 0xc5c2fd8b5f1c1a 0x84c31486250c4e 0x10d430f84190c46 0x142a172ce53085e)) (q (w 0x3be10a8e6901de 0x1f3c3b9879d1eb6 0x22e44ab86e110da 0x116c2204337862e) (w 0xe0626b89330677 0xe044588be30675 0x9b219bc33709ae 0x1f3c3b9879d01de))))) (q (q (q (q (w 0xbfc26b84410fda 0x232c4b489c7216a 0x122077c317066e 0x250c3684337826a) (w 0xcdc5a9850706aa 0x9b410a86110926 0x390443683e90f3a 0x221c49982fd0dc2)) (q (w 0x3bc44988a3111e 0x189c18b85fb013e 0x10d420c86290c4a 0x1bb204fc6230c3e) (w 0x48c39a86d10312 0x3be18b85fb0a0e 0x25a44e3914d13f9 0x64c45a89b11196))) (q (q (w 0xd5423183b9078e 0xd141c483ab074a 0x3bc1f18239026a 0x18943138317013e) (w 0x106431182130c52 0x27e23184350c3e 0x4262077c57b1465 0x37f444341938c3e)) (q (w 0x32344b643379172 0xb7419b90a10da6 0x21b43ce80fb006e 0x21a442b886b0fd6) (w 0x32141a243378dc2 0x14b42f78203066e 0x1b4438d850707ca 0x12144a180ef078e)))) (q (q (q (w 0x18342498681091e 0x189c18b85fb0cbe 0x188c10986290c4a 0x394c172809f086a) (w 0x1034308409f8326 0x368436842038472 0x27c1018b530a0e 0x118c21a83170bf6)) (q (w 0x27e0c98e5305ca 0x4fc02286870c21 0x3b847fe823919c6 0x188c10983170bf6) (w 0xbf479441938c3e 0x25a44e38fc30407 0x306c6b643379196 0x152a1c0c07b0677))) (q (q (w 0xc5c2fd80110a0a 0x1842249c09f085e 0x104428383e71cb6 0xc5c2fd849316a6) (w 0x64c72984350c4e 0x1bca0c9c2e5013e 0x25ac46b84118ae2 0x272468b86f48927)) (q (w 0x23342088fb08a97 0x141c5a5801a8823 0x152c85184108af7 0x1b844318a4d0926) (w 0x15ec1f1813501de 0x1834343834501f6 0x17ec04f81930cbe 0x18a43128627062e)))))) (q (q (q (q (q (w 0x10bc21a86230426 0x3b845a9409f85ca 0xff2077cf1506b2 0xcc15382291f0e) (w 0x1fac1e88f430eca 0x21b443587cf0f3a 0xee417e8e410dc2 0x276c18b832306aa)) (q (w 0x27c4ac89b71176 0x17fc21a8e5301de 0x106431486250c4e 0xd641a8409f8c3e) (w 0x428c4dc40ef862e 0x64e36b895b117a 0x1b5c0c981071179 0x1e747a14107866e))) (q (q (w 0x256c45e89b910da 0x243a0c9c6d70dc2 0x27b4465896901aa 0x3a8a06ac6290c4a) (w 0x26e2172c1870b86 0x256c45e89ed1c82 0x27c3128d108927 0x152e36b8a2c813f)) (q (w 0xc5c11b83c706a9 0x188c312854a8af7 0x2ab22a5c62313d6 0x57a306c6250dae) (w 0xa9c85c46819562 0x1acc11482d30d3a 0x1f6432f87f10f12 0xff430887d30fb6)))) (q (q (q (w 0x1d9410a80330986 0x1fac42b8c7d1e86 0x21ac43487cf0f3a 0xbf41f486e110da) (w 0x279c4f689b90926 0x17fc306895b117a 0x189c19185fb0c26 0x143420c86290c4a)) (q (w 0x152c30f80ef013e 0x151424780108067 0x63a077ca83225a 0x148c30885970af6) (w 0xf9c2a784091286 0xf8c67c86fd06aa 0x13fc67d86d101de 0x27c0198435085e))) (q (q (w 0x84c18b85fb0c3e 0x27e64580338c46 0x1a1a077cb531091 0x44b41a286ff091e) (w 0x1a9a114ca830472 0x18841aa83e3896e 0x8a21f3c25b0a6e 0x27c07742298276)) (q (w 0x13fc36883e70452 0xcc31183170bf6 0x8dc1d68344813f 0x3abc12c857481df) (w 0x188c10983170536 0x27c68842298066 0x16e4268409f8c4a 0xff63118e4287cf))))) (q (q (q (q (w 0xe0e283838321e5 0x18841aa82e71709 0x85412288e3068a 0x22f40c98c7d18da) (w 0x1b5c18b838313de 0x21b43ce87cf05fa 0xd647a541938dc2 0x189c2fd8193091f)) (q (w 0xcc31182130c52 0x335c71e419387fa 0xc5c78a83590927 0xe246b645458c46) (w 0x22a42b888dc8a97 0x96463e8b85119a 0xf441dc8355048a 0xc5c2fd83450712))) (q (q (w 0x293417e86230426 0x188435383548a9f 0x1a412284bb0aeb 0x8e413682671c7a) (w 0x188c18b85fb042a 0xeac11442678066 0x99c2a743a5874a 0x1f3c3ce81930a8a)) (q (w 0xbf4370886d10c6 0xe941a2419387fa 0x237c18b82670757 0x21b43e7879d18da) (w 0xe0c31382fd0dc2 0x17ec0c989b91392 0x1b5c1fe8627062e 0xc5c2fd83828327)))) (q (q (q (w 0x64c3148e8c84cf 0x238410a83aa8327 0x1f3c3ce8c6d1e86 0xd6445d86e110da) (w 0x26dc4ee82fd1e96 0x189c18b819312b2 0x64e31483fd013e 0x28dc18c8e330e21)) (q (w 0x1acc1e882a91c36 0x18841aa86890772 0x13ac12284c3099a 0xc5c03d8c7d1e86) (w 0x21b43ce87cf05fa 0x218452d886314e6 0x115c370886910ae 0x1acc70d83d08553))) (q (q (w 0x18841aa86890772 0x31fc7d8825b0707 0x3ec18b82a9119a 0x29cc43687cf05fa) (w 0x1b84434885710c6 0x1512154cd4f2226 0xaa474643ab823e 0xcc31385fb0bfe)) (q (w 0xeac31483fd013e 0x4d471e41938326 0xeac7a542a98246 0x1b1c81d43ab86b2) (w 0x60c1a280f9046e 0x188c1098317074a 0x276c685810687fb 0x85406a4107945a)))))))) (q (q (q (q (q (q (q (w 0x41c1d283fd068a 0x27c313831704ce 0x64c31483ab1466 0x3a0a06ac6230c4a) (w 0x8dc71e825b0f42 0x28b431382150472 0x189431483ab0c46 0xe241d28336820f)) (q (w 0xc5c06a8107068a 0x28b404f89db0c4e 0x64c31483ab0c46 0x9141c140d58c4a) (w 0x1e6442b87cd18fa 0x1dac3b7877114e6 0x3ec51682fd062e 0x1ec06a80fb02be))) (q (q (w 0x271c51983ab1196 0x17ec0c989db12d2 0x18a431286230c4e 0x1a0206ac09f0066) (w 0xc5c07d819380f6 0x28b44e3862912d2 0x18941d588cb0c46 0x141c08342378c4e)) (q (w 0xe9c37483450da2 0x17ec11b80ef0452 0x276c43f89ed062e 0x3be31280d5013e) (w 0x41e45d887f1179 0xbf47a183af1b35 0x42c4f589b911c6 0x2732085c0fb10fe)))) (q (q (q (w 0x263c4db89d90f06 0x256443f895a8453 0x8a63098228846f 0x42c4f581931371) (w 0xc8c083822910fe 0x21b43ce8773062e 0x322c085c2370dc2 0xcc04f80ef0756)) (q (w 0x17fc31386230c52 0x96c2ba422981aa 0x42c5af8e0d1c7a 0xcc04f80ef0756) (w 0x17fc31386230c52 0x8a42fd831701aa 0xeac235810a84cf 0x18a4019809f01de))) (q (q (w 0x3542ff86270c46 0xaa41a2433784ce 0x3ebc71e859f0472 0x188412c825b165e) (w 0xcdc3908d630662 0x2d7c109826708be 0x27c07783ab0216 0x188c31286290066)) (q (w 0xc5c06a85ff0c4e 0x448a019c2290bf6 0xbec636409f824e 0xb2c2398a9c81ab) (w 0x37d41ec83d30df6 0x155c58640ef84c2 0x42e77585db0bbe 0x3b5a114c6d31225))))) (q (q (q (q (w 0x16244c6423988de 0x451c8a142618afa 0xcc62c590b284cf 0x23b219bc5c715d5) (w 0x4cc04f420d841a 0xe0e0fc8bdc813f 0x393a1d2c1f72161 0x7dc27a43a78b26)) (q (w 0xff638a89a88757 0x343a0b9c50102e5 0x13947fc44738b06 0x13d6329911a8977) (w 0x16fa147c28f0d61 0x106c05f45458caa 0x153e17d905c817f 0xa0a2bdc2fb17c1))) (q (q (w 0x39cc6f1428381fe 0x87e038821e8b73 0x3ba2dfc11115a1 0x97c66a40ef8ec2) (w 0xe5c2878b388c1b 0x1a0627184bc8ca7 0x1bda343c0111c79 0x13bc0ea469d8a76)) (q (w 0x30f2353c5f91c1e 0x18f428d46d18996 0x20e05880828a37 0x1bb627284ef2085) (w 0x18cc379c6d9137d 0x305c77246fd9396 0xd9c0a9839d1a2e 0x1bfe38a89c912e6)))) (q (q (q (w 0x1f3c1e883b91e35 0x18945c786f510fa 0x255c17e86ff0de6 0x1c644e489c50dfa) (w 0x1b944b989cb0e2a 0x38b237ec97306ce 0x49475346ff8e2e 0x171c6e48caa8e6b)) (q (w 0x5bc02f894e8ec3 0x1d9657081f5197a 0x17e43c1c4ef1f11 0x1e260fe8cb11cde) (w 0xeda3d0c473185d 0x2ca470787a11fb6 0x274c39a812d026e 0x1c543c489e510fe))) (q (q (w 0x12ea1dbc1fd0b26 0x7f42c985f91962 0x1e267818a168977 0x279465887a18e2a) (w 0x1e0a3e9c1fd10fe 0x1e842fc478389ca 0x7f42c987d30f06 0x1f4e5bd87a28f07)) (q (w 0x7a425e82e70d49 0x60c75146a58862 0x13942e285f08fb3 0x1e0c3d084ba89cb) (w 0x3f6c1db8a588f43 0x1b5c50b8715125e 0x1e0c4e987a113ca 0x27921dbc59303fa)))))) (q (q (q (q (q (w 0x22b475f4783a0f6 0x2bac55385c51f12 0x1c540c685931e56 0x8744be47a18f06) (w 0x18141af87c112c2 0xc0458f87c71066 0x19dc33e8a151406 0x14ba3edc65f0e2a)) (q (w 0x17146ea85ef1f56 0x286c3ed852f9f12 0x2424776870d0d8e 0x22742c981f10366) (w 0x1e0c0c68dc5076e 0xf0c83b47f18e2a 0x28544be83011093 0x13b44848389075e))) (q (q (w 0x3e242e38a1b0412 0x1fc42fc8e0f0be6 0xedc44e859301f6 0x1fc63c18715031a) (w 0x171c2f388f7034d 0x121c27487051d3a 0x1c540c68593090a 0x242485b8a1a890f)) (q (w 0x17e446181f10222 0xe2438a85931cfe 0x1e844e983af12fa 0x3e242e28e748f43) (w 0x1c540c687a1090e 0x2422243c7f10f06 0x14bc10481f10fb6 0x3bb438686c71436)))) (q (q (q (w 0x1c546e2818d090e 0x1e0c1db889d0b26 0xe2456143b78f12 0xf9e1e183e6890f) (w 0x28da297c5532041 0x18cc3c1ca190db2 0x7fc7ce478992d6 0x1f6e1ca8b6a8f43)) (q (w 0x24fa3f3c7e71b71 0x32f441747f183f6 0x13aa430c3611d9a 0x24464344eb90ae) (w 0x41843f888608123 0xd4c1a883b9063e 0x175477d861705fa 0x18f450683610f12))) (q (q (w 0x1e643e58b748fe3 0x1e243f88245179a 0x3bec30b863d141a 0x7d443047f18baa) (w 0xf0c1a78911063e 0xd8451b87f10772 0x32f4650882e8fe3 0xd4c488831f03ea)) (q (w 0x21861dc83c3069e 0x283468f821d1595 0x27bc6748a190c4a 0x272403f8de5114a) (w 0x5ac07d816f00d2 0x364c1e8488786c2 0x4741a8893f048a 0x1a4443882f063e))))) (q (q (q (q (w 0xbf40b7816b197a 0x7ec53d488786c2 0xd843f88861110e 0x3bec30b82fd146e) (w 0x27ba3f8c7890baa 0x24446f4868b07ce 0x96c53485e91432 0x4bc417805d1942)) (q (w 0xc5c7a58351023e 0x3bec30b82fd146e 0xc41b387890baa 0xd844cc43e78fe2) (w 0x3e321f3c3e713ba 0x1e523f8c03106b6 0x2e62430cf431952 0xd6c43082151bda))) (q (q (w 0xf9c466891f0062 0x185c3f8878905fa 0x175448f80310f82 0xf9c46687891392) (w 0xd6c7a547f1941a 0x16345538bf490c3 0x21844c3810911e6 0x1fc44ee83e7119a)) (q (w 0x42444c3488781f6 0xf9c466807b0f82 0x221c4e48789141a 0x22d653f8f1e915b) (w 0xbf41f390931199 0x335c41748dd8f12 0x284430813b0c96 0x2374018835b062e)))) (q (q (q (w 0x1e244e4825f0d56 0x221c3f889dd141a 0x13e42c685f890c3 0x43d445288f303fa) (w 0x1f04456898705f6 0x1ec4308a2f0c2e 0xf9c46687891392 0x17543f889dd141a)) (q (w 0xf9c312878287cf 0x15421f3c7830c62 0x38a22a8c1870b02 0x16722c0c5010afa) (w 0x16760e481e50a86 0x20ba30bc31f18ed 0x36623c4c12f023e 0x1fc41747f185f6))) (q (q (w 0x3dbc7a548618112 0x3ff2443c13302a6 0x22b618b812f023e 0x28cc1f3833f1d6d) (w 0xe4417433f8c02 0x5bc6f287888073 0x1804519836702d6 0x39b23c4cbf313de)) (q (w 0x14c46e885070072 0x39b467e8f5e8073 0x106431b879d0a66 0x177c5938d1f1062) (w 0xcfc4b582811646 0x1a44e483e713fe 0x1e240b080390b46 0x27745f989ef06ce))))))) (q (q (q (q (q (q (w 0x146c70e4039910e 0xe443080890636 0xcfc5f989ef02c2 0xe651983670f12) (w 0x29cc41386bd0bb5 0xf9c4ff8a0d1c62 0x18dc38f41619392 0x27fc2b281f302c2)) (q (w 0x26047e5416187ce 0x168c50c8a2f19fa 0x1e7429a86250c6e 0x2e9441884191a3e) (w 0xa0403c85e10e3a 0x23cc2b28161114a 0x25ac0b680fb0256 0x27fc1b38789067e))) (q (q (w 0x2fcc4f78eb707ce 0xe44e4888713ba 0xf9c38f40399466 0x28cc01c86411d6e) (w 0x16643c740398c02 0x1ec171815e82c3 0x279436c89f08503 0x156c2b687fa8637)) (q (w 0x32ec43c8c70867f 0x146e7dc8bfa86cf 0x28f235ec03313c9 0x442c0af471d80f6) (w 0x19b45d8478982b2 0x2a6a336c2f50736 0x16ac2d2845d1aba 0x2cf44ba45a59456)))) (q (q (q (w 0xef475986f48b57 0x2cf4604478f871e 0x52c19d486192ea 0x36e401a88b2910f) (w 0x21547aa8b2112f2 0x100c33086b910a6 0xb1c7ec887091bb 0x1ea402580a9015e)) (q (w 0xe6c39481c7039a 0x3dec22e8389071e 0x3ec59d81010aa6 0x32a45a881eb0dea) (w 0x246c5398833149a 0x100c330896f12fe 0xe3c802851083d7 0x180c41c836715ae))) (q (q (w 0x31f449d8bcb05a6 0xbf4330879510a6 0x7f40f5436780f6 0x22cc1b38ca91702) (w 0x135c4bc8891006a 0x237426984cd0986 0x25bc4bf89731726 0x18c417e84030bfe)) (q (w 0x25f4551898510c2 0x100e4258a9483d7 0x7aa266c84b1f01 0x158c2d541eb8db2) (w 0x7ae0f589888b57 0x149220dc41b1bcd 0x325c28946038816 0x212e18690e89073))))) (q (q (q (q (w 0x2e32430c1f1195d 0x190460389770e32 0x17c42378be890e3 0x322246ec5c703ee) (w 0x2e4c25f8be9209a 0x25ec6d588910cc2 0xd4459897316ba 0x21c44c180bd12ea)) (q (w 0x26240188c0712ee 0x31c407d902091db 0x24a64bd8a4d18e6 0x220c388863314a5) (w 0x168c3ef80b11252 0x23f41e188ed0be2 0x15c446c88dd03fa 0x25444488b690aa6))) (q (q (w 0x2d744bd81eb1b56 0x260c01a88b312e6 0x2f44ba803110e2 0xa2c60389771312) (w 0xa2e2148b36806b 0xd44bc85ab0061 0x18943188b928063 0x29cc28886d912fa)) (q (w 0xd44bc85db104e 0x2f44ba85a30062 0xa2c29a40bd9312 0x294c4c4428b817a) (w 0x25e426980311c2a 0x18941458973006a 0x260c17e81eb12f6 0x2e1a01ac03d12a2)))) (q (q (q (w 0x25d45c985350832 0xf44a88031167a 0x18dc1458973017a 0x325464f4031806a) (w 0x14c429a86cf1606 0x246c01a862b0062 0x10e2018c0bd007a 0xc460440359c6a)) (q (w 0xbd46988dfa8063 0xe74528403d8736 0x107c2eb852a817b 0x7ae51c873316f6) (w 0x2ba2145c0af1859 0x10bc23540318062 0x5740a48fb8883f 0x11743f98b7b02be))) (q (q (w 0x13042ef452b9b2a 0x1b445c5852a8b57 0x4a45bc452b9b22 0x3be07785e08fbf) (w 0x195a17bc66905ed 0x1b5435e4657896a 0xe5483b466993da 0x3f2a438c1150d7b)) (q (w 0x9fc00b48838d16 0x15944ee427f88de 0x22ce38b8ae69123 0x60c14d82d91035) (w 0x7bc49a8a8f030a 0xde407c42d9815e 0x75414d881b0a02 0x78c06480c70182)))))) (q (q (q (q (q (w 0x2bc05481bb126a 0x6ee05881af03de 0xde62e185c903a9 0x23662e685cb03a9) (w 0x2bc49a83c70375 0x19c06e84bc8377 0x7a421882df05ce 0x71c40d8187002e)) (q (w 0x6ec05481ef184a 0x37605888d9018e 0x236406e81b103c9 0x313406380b103de) (w 0x61e2c28c5081bb 0x312a0d8c18503c9 0xa6c50781b111b2 0x324057893501ba))) (q (q (w 0x7bc0dd818703aa 0x7bc0f140dd8162 0x49440d80c10356 0x24d41e380a901ba) (w 0x3cc43af40dd815e 0x1b5c3b186f71416 0xc44138a4d13c6 0x24d41e38b671012)) (q (w 0x28342b185a3015e 0x27cc46c89e310fe 0x3744e880b106f2 0x278c36b8a0a81bb) (w 0x206c02e82d8830f 0xd8430b80c706a6 0x24d41e38187199e 0x2c446c8379015e)))) (q (q (q (w 0x37605480dd1182 0x62c19081c11989 0x75414d881b0dd6 0x24d406480c70182) (w 0x37405480b1015e 0xf1c06e81ef03d2 0x283206ec935015e 0x3fa40c5c9f316ce)) (q (w 0xc408e88c10b0e 0x6ae09289d10246 0x27cc36d8a8513c5 0x2b945078a0d16ce) (w 0x3240c181d50356 0x4944e880f703c2 0x48c018811d1182 0x3fa427785f08357))) (q (q (w 0x6ee5b380308363 0x6ec50683a91ab1 0x23040d581b113e6 0x49408e812313a2) (w 0x60c06e81ef126a 0x6ae0f080c70192 0x283c18f8d771895 0x7520d5c1830356)) (q (w 0x150c0728483095a 0x24d40e181c505b6 0x167443f89e28363 0x79406e837911b2) (w 0x28320e0c9d103de 0x16442cd89f30376 0x7940d881bf0382 0x6ee4e881ef01ba))))) (q (q (q (q (w 0x2fc44f984ef06f1 0x37c0728069097e 0x23040dd81c905b6 0x3ec092811d0246) (w 0x6ac0f285a30362 0x60c06e81ef126a 0x43cc30b81868357 0x165c4e88b671182)) (q (w 0x150c7f481d513e6 0xc406481e7037e 0x31c1d48a0d170a 0x24d40f7818303c6) (w 0x27cc2e38c4c830f 0x4744e888c116ce 0x28340c381c5024a 0x31c5c283a90062))) (q (q (w 0x7bc49a81e703c6 0x61e0d5818301ba 0x23047f4859b0315 0x47406481d513a2) (w 0x78c2a18031024a 0x72452e81c303ce 0x7bc0c181ab030e 0xa405340dd81ba)) (q (w 0x38f2014c2ad0336 0x48471e40a79816 0x61e27f8d071e5e 0x3af20c5c5890c05) (w 0x38f20cdc31706b2 0x38f20d5ce1d023e 0x2ea20d8c137024a 0x1eb40ef41bb8b6a)))) (q (q (q (w 0x7062e18550837f 0xad42148cd11c79 0x5a40438e3c8387 0x141c64e41c58122) (w 0x32f471e831f056a 0x3c120d4cecd0352 0x1f5a0e3c0311702 0x1741a941e18dae)) (q (w 0x322c23784da83cf 0xb6636b89e4855b 0x147c2e7854707c9 0xc8601c88cc85b7) (w 0x10c62b1856b11c1 0xf766b683dd0f99 0x2bdc54e84c120d1 0xe2c52544ada1c6))) (q (q (w 0x1b446c684ad0aa3 0x2afc3e688311ee6 0x57c3b587710ee6 0x4322256c07b0222) (w 0x22ea2ced0e31f26 0x2d9c4ec45c3840a 0x6322e7c8c9145e 0x103400846178e2a)) (q (w 0x14fe29f8904881b 0x34aa375c3e713fd 0x2d240f5475f872e 0x34da0f5c10d01fe) (w 0xfcc08689490fca 0x1ddc13d43f380e6 0x1d8c65487c68ec7 0xfbc2698ad50ac2))))))))) (q (q (q (q (q (q (q (q (w 0x177c65488268f5b 0x31ba3d6c4d30f5a 0x2ccc7ad47d78ac6 0x1cd400e480985fe) (w 0x13bc2fc48d99c96 0x40c47a687ec91bb 0x2fac0af48ed80f2 0x246e71b803091fb)) (q (w 0x2aba494c82b0bbd 0x24ce27f81970242 0x24cc01d813118d5 0x13fc31886251816) (w 0x24d60998a6e9267 0x17b466682dd1a09 0x34842a385530bd6 0x2e8c53e89551c3a))) (q (q (w 0x1f0418b835b0cc2 0x27c4938b3485bb 0x1f0449a88cf05ba 0x24d445882fd06b6) (w 0x1894318835b0f82 0x3a4482f42dd8c66 0x215c4da888f03fe 0x31c443e88790e7a)) (q (w 0xe5c458863112ae 0x18cc16e80311c6e 0x17ae5768c7085bb 0x2f1456b887b0de9) (w 0x17ae1cb85ea8bdb 0x3ec08a8ee511ad 0x38dc45883610bd6 0x24d616e85c30c66)))) (q (q (q (w 0x22e237ecc830df9 0x8541c486fd1906 0xc5c2e18ba30682 0x335c00e46fd8062) (w 0xc5c49fc12f023e 0x249c63a84109287 0x250c45c88bd07de 0x104631886610dde)) (q (w 0x2c621cdc39b0f51 0x18c437e8411127e 0x24d40188b03062e 0xb742e186330c4a) (w 0x104603c8f1e85bb 0x2f040b78de51035 0x265447381fb197e 0x107c5aa846f03aa))) (q (q (w 0x84c17e8c4d06c2 0x84c4998c4a83ab 0x1bf63128361141e 0x24d60fd812b1bb9) (w 0x239c2b8839d17f9 0x7540188317126a 0x257c1b086fd0b86 0x18cc31282dd1182)) (q (w 0x3ec10a8ba283ab 0xfbc4198ca91f46 0x17b633085ec85bb 0x17ac07d8aa70f55) (w 0x38dc63289590b1a 0x283c7118c4a8bd7 0x10b62c688d9085a 0x41dc1dc86e306a5))))) (q (q (q (q (w 0x1cd400e825b10c2 0x302c4f146fd8b1a 0x1f243b681570296 0x120437e89071ada) (w 0x147c209801d01f6 0x1cd417e8f4f1c72 0x10b44de807b0b1a 0x1b8c57146fd872e)) (q (w 0xde42f847ab84b6 0x206c09b818b1dae 0x163439a86a70f56 0xfa4503437983e2) (w 0x1f2407d8b210a4a 0x1a9e285900b09ae 0x1a9c28083791135 0x13fc4f18887120e))) (q (q (w 0x10b44de807b0dfa 0x17c21bcc3970b1a 0x26f211cc5c70472 0xe5c31882038406) (w 0x257c1bc89d10222 0x75431986250bd6 0x4e42a38e1c86f3 0xc5c1ad8ab70b1a)) (q (w 0x8541c48c82885b 0xc5c1ad8ba30682 0xaa44938c328a03 0x255c4af896d0a02) (w 0x10b621689590c62 0x2cc487e81fd1a59 0x329c1dc8a270f92 0x8546908389170a)))) (q (q (q (w 0xc5c5d1834112aa 0x14061ad86310426 0x10b42808cd70551 0xde4018835b062e) (w 0x7540a986330c4a 0xc5c1ad8cd686f3 0x140609d8f4a885b 0x18c4050842d003a)) (q (w 0x1e9446f454786b6 0x2f9a2f5cb8f136e 0x151c2f5807b1742 0xde40ea862505fa) (w 0x151e1ad8631062e 0x21ec30487f90df1 0x34d44058ad71976 0x255c4ac83ef0ae2))) (q (q (w 0x10b47128f4a8bd7 0x257c46b86610bd6 0x18941ad86310a8e 0x151e1bc81d50c66) (w 0x17ae1d081091ccd 0x235c2f5887d1be5 0x2bf463646a792be 0x42437cc3a105fa)) (q (w 0x38dc47346fd8062 0x189435380310dfa 0xc41bc81d50c66 0x1bb42fc41d58a8e) (w 0x185c3ca90fd03fa 0x3df446f89b92082 0x425410e87150baa 0x20243a4802886f3)))))) (q (q (q (q (q (w 0x135c28580d90b3a 0x1e6444a87570f96 0x277c78f84bb0f36 0x26dc4e682fd00f6) (w 0x8741bc8111038e 0x29e47d380310e2a 0x171c74440298c62 0x1f3458f890706f3)) (q (w 0x1ec507815f0ee2 0x26f44f1811105fa 0x18c401489d111ce 0x29e47d380310e2a) (w 0x17e42778f8e8053 0x3e1444781fd1cde 0x185c1f785bf0ed6 0x8dc4ab85930222))) (q (q (w 0xa44af88d712b2 0xa601887150c62 0x39bc2fc84ef16e5 0x3b9c304454783fa) (w 0x43f43ca883312e2 0x8741f785930a8e 0x22e42e188a90c2e 0xa408388b11182)) (q (w 0x18940188fa70696 0x1c543188a790c66 0x3712014c1d507ce 0xf9c014854786b6) (w 0x247c4dc402983aa 0x8dc4f18107139a 0x80e57c82028d4f 0x7dc3b083a51f1d)))) (q (q (q (w 0x3bc41e988fb0772 0x3d4c80587c7111e 0x80c4ac895712da 0x71e0188195038e) (w 0x23042e18f9715f1 0xc40ca81c71162 0x3e9c3538617072a 0x189401485470062)) (q (w 0x1c543188a790c66 0xeca014c1d507ce 0x1c543e0863114f2 0xbf43ca8f42838f) (w 0x22f413e89b92082 0xc40e3895b13c6 0xff45a087c101f6 0x29e431887150052))) (q (q (w 0x18cc31281d507ce 0x247c0e389d88053 0x3e9c46489c513d6 0xc45048a790c62) (w 0x5bc65f847e838f 0x33ac44488ef1c42 0x1f1c1e88c63223e 0x84c1cb83c312e2)) (q (w 0x337c4b38a3106c2 0x107c5aa890d08de 0x3b920eac3610426 0x20dc56588ef01f6) (w 0x247c1f788c906c2 0x2824018821d138a 0x18c44b381c707ce 0x1cf40ef420393b2))))) (q (q (q (q (w 0x163437b88ef10fa 0x27aa1d2c3970aa6 0x28c43a3847f8db6 0x1bb627f8c0c8a8f) (w 0x75651881d508fd 0x39407480c10139 0x104c0fb8481091a 0x3bc428e8e39121a)) (q (w 0x43f43e38397074a 0x23243ca8f4305d6 0x259c4e28a09043a 0x151c0ea86ed1462) (w 0x259c0e383e70406 0xe5c4b88a090062 0x282401881c707ce 0x140471e409d92ce))) (q (q (w 0xd6c31880a1085a 0x15c46a141c7813a 0x1b6c49389ea83ab 0x23bc5188f4b0552) (w 0x1ec6e283e703aa 0x271450483ef12ce 0x276404e835b0c62 0x2a8424941d5838e)) (q (w 0x84c6c58b8517a6 0x6aa101c31706b6 0x35445081ff1b8e 0x15c437b887d0f9e) (w 0xf9c21688ef073a 0x7544648a79126a 0xd6c18b81c713b2 0x18940148967013a)))) (q (q (q (w 0x4bc7a540298c66 0xd6c18b8cd70356 0x44fd409d9192 0x2d0204ec09d12ce) (w 0x21fc4ec81c78c62 0x28c436d809c83ab 0xbd4176810a813b 0xe962d783f907b2)) (q (w 0x1fcc22e81eb0f11 0x177c77585570982 0x270c6108fe30bb6 0x1ec14181eb9ee2) (w 0xe944868d5b1192 0x20443e38c631142 0x1ec455f87e90ee2 0x269c1cb83290f5e))) (q (q (w 0x27145178967143a 0x259c504821d0c62 0x3fcc3d843a583aa 0xe5c3188921138a) (w 0x28bc1d289d90ac6 0x259c4fd8a0903aa 0x18cc014809d0062 0x7e40b541d58c4a)) (q (w 0x10b6014811a874b 0x1e5c07d8e171141 0x96c1f285a31596 0x322c70185330a6a) (w 0x23241f7821d0426 0x7e4477447f923e 0x32f43cb912f1142 0xd4c71e85a30772))))))) (q (q (q (q (q (q (w 0x187c21a8ee11446 0x87448f88c908fe 0x24ca23fc631138a 0x38e405344938426) (w 0x23bc280c5992112 0x124c464807b21ea 0x271423f89d909fe 0x27ec504842d0c62)) (q (w 0xa404e803112ce 0x7544f586250c66 0x29c18f8cb883ab 0x11fe31889c4885b) (w 0xc450489d9123e 0xcca2a3c3611192 0x1ec87a88ef1ce6 0x282471c8747138a))) (q (q (w 0x43d447746ed89fe 0x27140cb807b024a 0x13fc37680a71502 0x209c0f546ed9412) (w 0x1ec4b8876b0fca 0x269c23f821d0506 0xe5c4fd8967143a 0x1bb44f582b1145e)) (q (w 0x7541b088c90a8e 0x28244b3809d0062 0x27601486330c4a 0x20442ef85290675) (w 0x1f34269807b2266 0xe5c6b689bd13c6 0x14a449441d59c6e 0x1ec8998d2906ca)))) (q (q (q (w 0x27bc4e4821d09a6 0x7560ea82fd141a 0x1ae41c486c71d35 0x21742cc8d6d0a46) (w 0x3ec6e087cb07d2 0x3e846948acf1e9a 0x1a9c4f184d300f6 0x7547d389b904fa)) (q (w 0x18cc0eac03105fa 0x18941ad8361013a 0x38dc7d388cc83d7 0x18940f588c1117a) (w 0xd6c0188361013a 0x9f620d881483d7 0xa0e1cb8b970fc9 0x51c07f8c2b02ad))) (q (q (w 0xe5c269828304fa 0x51e3af855707e6 0x291435c90830b49 0x1dcc52688571062) (w 0x1fca0abc76b0ede 0x3fc0aa8b7b017e 0x28e454385a4817f 0x5561f9839702b2)) (q (w 0x1dac0ab8abf0445 0x155c0a380bf02aa 0xe5c330875f149e 0x134c158896b017f) (w 0x257c458895712b6 0x18940f5896312a6 0xc41b0809d0c66 0x414a0a3c63106b6))))) (q (q (q (q (w 0x310c13641558cbe 0x1e546b683d7179a 0x55e17e821d0f8e 0x7ae454883d0b85) (w 0x9f607d8103020a 0x3ec089811703d5 0x46689f811883d7 0x22e2141c2fd1a45)) (q (w 0x1342158c3ef0c62 0x233c6f586930f6e 0x182219dc0b90cc6 0xe4c7c9833b0562) (w 0x1cbc39481190506 0x9f417e821d0172 0x46671b88cd03d6 0xfa463582b10b85))) (q (q (w 0x55c419860701f6 0x51c293834b0c26 0x23041ad8031043a 0xd84458809d0c4a) (w 0x40ac45c41eb8c66 0x23042e1863104fb 0xac660988a88507 0xa0c19dc4ff0a01)) (q (w 0x38dc46681eb0562 0x18cc31288b11182 0xd6c0188361013a 0x41040ab41eb828e) (w 0xd6c01886130507 0x2740a385270696 0x18c425689bc8563 0xac44e8899b141e)))) (q (q (q (w 0xd2c1ad80310c4a 0xac60f581470a4e 0x25b431887ad12ad 0xfce4a9895f12b2) (w 0x27431986250562 0x149c1a5835b0062 0x34a449142b1828e 0xbf4269807b1e9a)) (q (w 0x106c31889b68837 0x256408889d113be 0x18cc31282b10222 0x7ac04e835b0062) (w 0x26f420c8bd68563 0x22dc4838ca50a66 0xc41ca8af9141e 0xa0c473447f89fe))) (q (q (w 0x84c312861308fe 0xd2c1ad8031013a 0x7ac0a382b10a4e 0x1d1c20d88de88ff) (w 0x11fc08488e711ea 0xd6c018809d0c4a 0x11fe15881eb028e 0x38e41dc90df1025)) (q (w 0x302c30f908716d6 0xe5408485331ce6 0xc4319847f11ae 0xac419d84ff06b6) (w 0x235a158c1eb028e 0x1d1c0928957017a 0x13fc5538e39014e 0x26f471b89c888ff)))))) (q (q (q (q (q (w 0x140603d8dd8895b 0x2832294c9a313a1 0x12b42948b67123e 0x14022a3c6310a53) (w 0x18c425685a589a6 0x274312854709fe 0x7ac0a3835b0062 0x423c4ab45478562)) (q (w 0x21ec318847f1022 0x2d9c33086f512b2 0x151c4af896b072e 0xc40a381eb0562) (w 0x274319862506b6 0x38e47399086828f 0x200a0f5c4ff085a 0x1c9c3ee84230d22))) (q (q (w 0x296c5908d951776 0x20a4039806d0ee6 0x32645918831104a 0x25b41f784d30b6a) (w 0xac64a985270c26 0x80c018811107e5 0xac447d8d3b11ae 0x134c0f5895907de)) (q (w 0x257c08d863112ae 0x1b3c30f853283d7 0x32f2158cc7706a6 0xfce298842d03ba) (w 0x29d400e8ab51979 0xfcc367850719ae 0x18c44ab88fb0562 0x1a46a8816e87e7)))) (q (q (q (w 0x177c5918031105a 0xfcc0e785b51b0e 0x255c1f784d312da 0x22c424986310b86) (w 0x18cc312895f03d6 0xd2c0a3809d0052 0x187c77041eb8a4e 0x96c57143f39916)) (q (w 0x13aa211c0a7003a 0x1774418882b0f3a 0x4a40248bdb00d2 0x154c2cf81b903f2) (w 0xddc11e86850e16 0x32046c3871f1a92 0x168c372834f0796 0x14d430c86cf0a0a))) (q (q (w 0x96430f85331ac6 0x108c65e803b0c62 0x5fc4e541b987e6 0x1245ed8069164e) (w 0x3c3c0db81b303f2 0x8f4342870b0712 0x35242e88c810a86 0x168c37283cb0e3e)) (q (w 0x1b2418e8419085e 0x380c1a98a230062 0xec0dc8edd06a2 0x124c1f98423197a) (w 0x73c04e80290c66 0x7ac31281470c62 0x233c17e8db08077 0x264421641b989a6))))) (q (q (q (q (w 0x8f627f8aeb1ce6 0x27401d81b91171 0x46201dc63103d6 0xfbc5e3411980de) (w 0x22a407d809f0b86 0x80c2698f4b19ae 0xc5c46088ab1172 0x250c7a5409f8c62)) (q (w 0x3e0a04fc09f0373 0xfbc567901500f2 0x241c17e8157043a 0xdde8728a228407) (w 0xac61bb81dd0561 0x32f4158820311fd 0xfcc31885c30846 0x149c1a586130926))) (q (q (w 0xec04f803103d6 0x80e312809d028e 0xfbc13e8119159d 0x46617e88b9043a) (w 0x13fc71c8e732151 0x233441981190b86 0xd2c3098e3702ae 0x27c01881eb0a4e)) (q (w 0x51c31886251182 0x80c45584af013a 0x141c216403b8076 0x27401d809f8846) (w 0xea454b403b828e 0x2384415825910ba 0x14a43638ae30f3a 0x140478f90f51a52)))) (q (q (q (w 0xbf4269807b0062 0x73c11e89b70002 0x46631885270426 0x57a101c23d1201) (w 0x34a4018876f0836 0x3ccc03d89df0002 0x8f629384d300f6 0x38e473985950021)) (q (w 0x27c11e89b709fe 0x4018423d8c62 0x12bc11e811a84fb 0x169208cc1190406) (w 0x27444de811b89fe 0x64a08cc6310232 0x134c7cd85010d9e 0x54c29389bd0002))) (q (q (w 0xc408882828407 0x184c08c82030002 0x149c1a5809d0052 0x18940a386310076) (w 0x1abc592403b83d6 0x7ae27f85008233 0x274319815303a9 0x75631283230076)) (q (w 0x12b443f8b410b85 0x7b447142039372 0x35b458f83951206 0xef4830423d85fa) (w 0x2cc420842b18716 0x8f40f987c9112e 0x8740bf890321ba 0xfa4817423d85fa)))))))) (q (q (q (q (q (q (w 0x55c2928e651066 0x3a5c09685990d8e 0x8f41c4839511c6 0x2d041a588bd13e2) (w 0x80c3098bd10b86 0x18cc01481470076 0x8f60ea809d0c4a 0x4b41bbc1f920bd)) (q (w 0x3bec5a0871e87e7 0x170c11e88c113c6 0x18cc014803b03aa 0x16bc868423d8c4a) (w 0x388406e801c8823 0x7e420889072212 0x2bbc30780fb1136 0x283447383970ac6))) (q (q (w 0x23044f1887f18aa 0x7e40b340dd89a6 0x225c07d811511c6 0x2b3c03480792056) (w 0x2fd443f810705fa 0x37410e8a4707de 0x754101823d0a1a 0x18cc04e81470076)) (q (w 0x8da06ec6310c4a 0x26d2083c95b038e 0xfcc44790d51b66 0x71e05e839711ae) (w 0x21ca05fc4d3017d 0x22c20eac4d3186e 0x18c44ab81c7017e 0x25ac4ad895312c6)))) (q (q (q (w 0x257c04e803b020e 0x2fe319862501ba 0x25643eb863112ad 0x257c083896b017e) (w 0x274319862501ba 0x2a6446b40bf8076 0x255c4b580bd03aa 0x256c4af86311682)) (q (w 0x2564229896a817b 0x257c61b80bd046e 0x2d045e840bd862e 0x1c0c16d40dd8c62) (w 0x66c5958efb17a2 0x445e894319ae 0x2f410980dd062e 0x40dc88bc81bb))) (q (q (w 0x1f04845871e8003 0xc405e80dd0002 0x18940a3803b017e 0x604e80290c66) (w 0xee18b8cd70355 0x2f627f81190859 0x84c5e98ce5165d 0x3ec0c988be817f)) (q (w 0x257405f8e1d0076 0xee31889bb062e 0x1f9c16e84c306cd 0x22fa05fc66107de) (w 0xec37580bf0372 0x18c44dd80bd139e 0x27dc4cb89f31c32 0x27cc48d803b92ba))))) (q (q (q (q (w 0x2cc478f40bd92ba 0x22641eb80790f92 0x239456d81f90786 0xbf465e8d23072a) (w 0x247c45f8a01013e 0x21fc4f086311376 0x25744f980bd13fe 0x1baa04fc03b0062)) (q (w 0x124c4f08b411c6e 0x27cc01d803112ba 0x27404f89cf0c62 0x401486250c66) (w 0x18cc05e809c817f 0x2f600080290c4a 0x3761ca810915f1 0x3e9c4f0833b11ca))) (q (q (w 0x2fc45f80bd13fe 0xec018809f139e 0x257431289f3013a 0xee31980290002) (w 0x27e17e8d230061 0x273c48f86311375 0x27c1ca88e50676 0x38dc4ff8fa713c2)) (q (w 0xd841ad88bf0062 0x44f9895d0076 0x18943198029013a 0x2a4463140018c56) (w 0xf0c40240298222 0x272c48f88ce8077 0x27e36d884c813b 0x2f62c3859b11b5)))) (q (q (q (w 0x1cfa05fc7b111a9 0xccc71c4107857a 0x3f607e8a9c8233 0x51e08883970bd9) (w 0x5a43ef807f07c9 0x6ae1ce83808327 0x180a08cc119032d 0x29da0dcc0110666)) (q (w 0x4dc00e41c78602 0x400a00ec83d2112 0x43fc2fc41d58726 0x80e1fe81630b16) (w 0x69a11bc1f317d9 0x14ec77f41a78b36 0xbf4636423d8bbe 0x6c00b868685b7))) (q (q (w 0xcee0fe88dc85bb 0xcec6588e6f05b9 0x13bc5ad436783fa 0xfce3488a708703) (w 0xb2616482d31fd5 0xff62c3859b05b9 0xb72208c38b16d5 0xb7220dc5830b2a)) (q (w 0x28ec803442d89d2 0x1dac7c244539cd2 0xbac78f447f8222 0x12b600086f28927) (w 0x44f44df44e99396 0x13be36c8a3089d7 0x1b6447a4529942a 0x161e00085288a8f)))))) (q (q (q (w 0x165648385c713c5 0x230a2d2d1211185 0x17b600085af8db2 0x180e00086d91429) (w 0x15c41d08af314c9 0x18260008a248c0f 0x186626d85cd1525 0x147a19dc5910675)) (q (w 0x187e37385830ea2 0x1896000913112c1 0x2eca315d0c30a39 0x118c4d0463189fe) (w 0x430c71345838b06 0xc2331c41b0c67 0x10946ed413f827e 0x1a1e2128eca8d0b))) (q (q (w 0x309c06f805f0955 0x11e206fc657015e 0x205c541840b128a 0x11e60f783330152) (w 0xc230dc61b0061 0x171425941398272 0x1a9e27688b28967 0xc2095c12b0061)) (q (w 0x64c2dc46ed97ce 0x1bf62698bb68deb 0x62a381c3611be1 0x42414f418b8262) (w 0x8d611a80308e4f 0xc2115c22b0061 0x3438686 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,1531274456545304595),(3,9150553446643297149048),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9335020892325443321969),(19,1531270603892400133),(20,25691887514813037763829777),(21,10773348923201055662093),(24,1474612),(25,15504023733),(26,619039238394423437415582941318),(28,138550613057660),(29,38386088267637757938229265),(30,68726255099945),(32,116561655931021),(35,11073994836),(39,1324114368627269641),(41,10551960982613777399815),(50,109414159106183),(65,61964864567030738534408327),(72,905311496569036933),(74,15089819494550180372486),(75,9150490359409638965264),(78,60451899358438950529572905),(79,963850593599783039),(80,1026937826452086931),(83,8855477605106101403780),(90,71334740861516989435453573),(91,41210530509533317509903960959219826808),(92,548888),(93,999887088877297679),(94,9335047913376740253780),(95,1927596169408880660),(98,2951807851951399550984),(103,549707644132965457774102315142),(106,1441220602986995729),(109,1139548160517439581),(110,4169419053360532922393),(111,569512871704852527901645709457),(118,1040453574143418569),(119,63145470000283397004509128841547497532),(126,517249969057418876661654349337364661649452),(131,3300891422582621401605587349706196567959076868),(133,58488567378209363114513462012817031212),(140,68916630976878448095764628),(141,64987621626221807515541529),(149,86321931657268),(156,117108525670452),(159,846777896961876020),(163,37783101282028116576215065),(166,8191345248066774179987),(170,586817734834412952495115804692),(171,125732454681519734900826153),(173,84627943648308485461057558),(176,9335020892328060952733),(184,572025878327058461),(185,9224371956382870790301),(187,15384863813639971528733),(188,2150128559605231334346751075393563),(190,126458199531606),(191,572010483016966175),(195,76473413541208803838730374),(197,1013427027905290373),(198,1153060607929049303),(200,549711270910478344306996428942),(201,522459663977790121340132540561),(203,8412674679794329354372),(205,117110136406169),(207,136354877923448),(208,53198639737299335484866695),(211,5131989433544352968066905574359180),(212,8855405539813737365657),(213,37783101155903134801010710),(216,1080981019094589574),(220,8043739796118229385349),(221,4685909894469320433684),(222,66800826099900788803485832),(223,4612122896730717134873),(224,9224385467181551575197),(225,594281042256102087718092349572),(226,72542965488657644033048722),(227,4169401061504629309457),(229,544759510679549850211432243333),(234,21103786620225480697436294949458362421),(239,11363757328497979400217),(240,15436791929),(243,104465953792135),(245,64987621554154867628777497),(257,42540427931313715331564063872918167705),(258,136903425990740),(259,9445818456958974550161),(260,9445872500153832145056),(261,9445818456959444263057),(262,896314743211597958),(265,1966243),(271,3726625135248686653445),(273,1387164214124453908),(275,10773348923201055662084),(276,10604191774),(277,95119098552372),(282,95118829854772),(283,7674561691126296838279),(284,68010194889077214766309509),(285,810742502202318980),(286,479138177808791629217784604360470814015516),(287,1026915284316102788),(288,123709756727509),(289,1026919682631049348),(291,923348437818286213),(294,49187399152270641101922636954354393124),(302,1035923583082487942),(304,9150598491986426708088),(305,207993875794555024665588318212),(306,1139534415213011092),(307,1335449),(308,89471357796387604540751878),(311,93095147369108899786825764),(314,14362329209),(315,9445818456958840709280),(317,14906410433264648798261),(318,8412152194057900466201),(319,1013428127752880263),(320,3726625148992582000660),(321,34156065573279591496491028),(322,120960574963781),(323,38085074311363110877102110),(325,72845455256526777952116878),(327,14093967481),(330,97020983006028803072319536),(332,117108928127037),(333,102266259734690),(335,1441321209106374676),(336,8892371093253319286929),(340,1080963426908545158),(341,623988277361513036796581281932),(342,8302003219252859125907),(344,4685927890723740713001),(346,127008023060627),(347,1261054627659587589),(348,34156139355750090435895369),(350,1261048030455603207),(351,851282595832676493),(352,933471777132041410500056391705),(353,567044850418962585529831628948),(356,4169401049958549151783),(358,10551960975468025602070),(364,126458199482470),(365,1441220607818932253),(366,131956026753228),(369,1265567026333163540),(370,8302021208909404053646),(372,5132046386646391550358984340963473),(376,435579043897361968613270922093486078681105),(379,13577366650331427348521),(394,1080968925808935056),(396,307042076661112988414421516332),(397,15436791894),(400,138550612819992),(403,2287666510257906286612),(408,1139534415615606868),(409,995412629462950021),(410,7637744768020833730696),(411,123709488275615),(413,1153045213423575185),(414,532377692877508431404082118724),(415,20771459326487225480858085001590751248),(417,828760198978109492),(421,876630),(434,1771072098453726347272),(435,77380107905922524633079953),(438,1771072098453726330888),(440,139104932995256),(442,1878035133500973082),(443,1121482629146902673),(444,9445872500154502996125),(445,2150158270771006118226982751887364),(446,229253879308365),(448,8302034753246612136081),(449,8117414155484079988869),(450,187470759501844),(451,68726725001276),(461,15089999660526044921902),(463,11363433064927097757716),(465,279256163923689480),(466,828748653367820433),(467,9335137992517186986129),(468,1139514621251829917),(469,8302025743298309906577),(473,5132066192780510457893617891967128),(474,138551150149807),(475,1139537164662710374),(482,9335169515514951745656),(483,105014904504479),(486,176477790969924),(490,228702579818544),(493,32040297616812779986280454),(494,279804675418570056375554252825),(496,887298196832829572),(497,131957436178623),(498,950348591616016516),(499,138555177050236),(501,1531277205324800073),(505,38387564173825980926386238),(508,175930249535519),(509,101167217762452),(510,1139542661952815261),(512,9335083938325132976273),(513,53174799168554637821224831493932834841),(515,959382182840967301),(518,1031444175261311109),(520,34088820318228),(521,1026932878649892996),(522,1026937276696404100),(523,1026937276964839556),(525,1139542661952872654),(526,1040455223410835663),(527,127008694264015),(529,72544072541014889048604785),(534,8855450585157538005193),(536,954848891298914397),(539,9445746396066402181280),(540,1035941177416278150),(547,169334790922293),(549,810733705035423879),(550,454900949316870164),(553,34155733486817281222803473),(554,12839492374438441811996),(555,66525352976425),(557,2695289),(558,15053020595190753755202),(560,923326993851793540),(562,932334193106534532),(564,986377388634980484),(565,123709488226502),(567,15101288663),(569,1153060608197484757),(572,4361245489508903837087314719416453),(575,15348073915430404825105),(579,9445872508949924913213),(583,12147957908),(584,9335178524913900683425),(585,10921269684298993442824),(591,2150158271677700482952799449350159),(594,1860056472475123774),(595,1657386791655301168),(597,1035942826683719814),(598,136902620471368),(599,14698602655),(601,9187564039927376830671),(605,77380587521265688409940052),(612,238052656455700),(614,5679337158002905140103077129609241),(616,572017632124321840),(621,8043748802220925706402),(626,8302025743298712567953),(628,16711745608),(629,15436677192),(631,16107044967),(634,37480722248663321169739820),(640,64987510873690425371467801),(644,1116972980930379863),(645,175929444237329),(651,3394583752918306299933),(653,2069018730951779147328130038013958),(660,16108011632),(661,7140101458947501073167453675315225),(663,5903665250101810143293),(671,67705675641564158260658224),(672,3394583752915957235720),(674,33854018585804027250196524),(675,10469826588),(676,1008924527857025182),(677,175934544945193),(679,184667377609375761),(680,1387155418434150425),(687,20771337599837721755763337266649415684),(698,72544072590566583067623590),(701,279245718563242001),(704,1031448024424554697),(705,9445872508401713111253),(707,16712073328),(714,8412728730129971986462),(718,14906410433264178602025),(722,15436283928),(725,1585320401457242185),(727,126454038781976),(732,69521167673658756302053524),(734,2150173131189928875084353894891550),(735,1878047778421514265),(737,136903425425432),(743,76171182027723709994508341),(745,126039224589476452859871317),(757,1950127361685168153),(758,136899399245848),(763,186922681524277),(766,15436906723),(768,16912449657),(769,136905304825968),(771,562996686222499865),(772,136903425777748),(774,61151141169391593414703951042989858833),(775,3579082721601572380689),(779,1139547610023682263),(780,539806844529100977525688098961),(781,1013428127953821748),(782,1261048030589820948),(783,626464763342024317485643481222),(786,16711483432),(789,8449599697538059485390),(792,1013428127954231497),(793,8449599697538193727694),(806,1117019166727536681),(809,15385147554161062486037),(811,126457260597391),(812,34155733486834873408847880),(813,126459139055716),(814,13134644792563807461417),(817,76473413559224851750363342),(819,1711436585461522509),(820,1117018616032043094),(821,314470926191611300160465256496),(822,563005484932898857),(823,13429788193594314162220),(824,13429788191944442740780),(832,72846562295392469364818062),(834,118211393167519),(835,7933032307332046069895),(842,1080990362929848399),(843,2576140873485644109582157144866869),(844,4685896376522069377071),(845,519972560421519405021911862392804667146284),(846,1711436584253612092),(848,13577375657532225880105),(850,39881505377466680951602715807198593159),(851,1139543211977195725),(852,131407076245678),(854,13577312605487772540976),(855,118211795525765),(856,1753209),(861,262466260059102798556430442500),(862,279252317176569876),(863,11806479219254102499369),(864,69219231389185426411004063),(872,1585320400853246025),(885,138555176222816),(886,16711663668),(888,1335359),(889,126457260007496),(890,38219666092106099568637356934438207633),(892,4612194954325090607124),(894,13023910276128049774660),(895,9335137998564702724284),(897,1121494174018994311),(910,29319919527911915526496276),(913,1751936540138848260),(914,3726571094801937276948),(915,11807303344999421419545),(916,1787965337157812228),(917,68725651185684),(918,1751958533056086060),(919,1823994134176776196),(920,3318039),(921,1842008532686258180),(923,229252201357332),(924,4612140932572992053308),(925,563000536660877337),(926,3547445),(928,3318025),(929,1260136399559269751729759626670037723579990020),(931,127008023158985),(933,3350797),(934,563003286043926557),(935,68916815457832183499653268),(937,9335169515514481582200),(938,3481873),(940,3547409),(941,626464157218677831915835392145),(942,10920927381589449711621),(944,9445746393866707402911),(945,6490685544094578573011241157541941),(946,557138005042184789482498416793),(947,1153060608666992819),(950,3449113),(952,3514649),(953,3547417),(955,122408425186410819356295234),(956,1008928926910234782),(957,3514653),(958,3547421),(959,3383583),(960,3547423),(961,16913318012),(962,3252517),(966,3252519),(967,572025879401029680),(968,959350843269693468),(969,1842028325774876678),(972,3481897),(974,3547433),(975,1769972931565568044),(976,8301863588419735814289),(977,1783483730447679532),(978,4612194984564613259293),(979,1819512527466643500),(980,1842030525603495980),(985,1040453574143000708),(986,2515281263158786803703400460992540),(987,119688342092277903713206338),(988,194065480204296),(989,120960574963733),(990,4462662491399139192998255449546760),(991,108312969494662),(992,17181909173),(993,572025878662783007),(999,3547457),(1000,279245718563225617),(1001,2150116177182228783602249391816713),(1002,15301664868),(1004,68010268423850280399020174),(1005,34088417468436),(1007,720662262310903941),(1008,3318087),(1011,279807093602250689957939453977),(1012,3481929),(1013,3514697),(1015,14942340130748496445506),(1016,279245719435616264),(1017,14610298737421724516418),(1018,175930384293947),(1019,1819512527466668073),(1021,2271892347914856037619194541916176),(1022,15436079171),(1024,3318109),(1025,1720444884026662943),(1026,2693503890926592098321),(1027,229254349103124),(1030,1035946126091026566),(1032,3514721),(1035,990910129817288852),(1036,168797668190788820784223236571619326476292),(1037,1026900988382969956),(1039,900800198816596040),(1040,2555846082063747991168796903096350),(1041,954843394345042004),(1047,1134987379439861884),(1049,3416421),(1050,3449189),(1051,37782658488106155097006109),(1052,122416283436329225825755142),(1054,1139528917520195732),(1056,80273342496894),(1058,66524614721584),(1060,4685743239840147955732),(1061,1085469776657268881),(1062,963850593599782998),(1063,311994441502579288907440308268),(1067,3481969),(1068,1035908187637710950),(1071,684627416702812184),(1072,9445746390018416697501),(1074,77380587498728999716487330),(1075,762642399272778219490095046676),(1079,1008886589873487968),(1080,382840056744116253),(1082,127005942448287),(1088,9445872508950864896200),(1089,38387564200849228897583152),(1094,4169401060404648001544),(1096,9298113844446847803421),(1103,229260858400788),(1110,7342632903184512917653),(1111,1335320),(1113,9335137992517187403981),(1114,3726481020060610756616),(1115,572010482547023901),(1122,508962286787174429),(1123,262463237744567271133242507268),(1129,1878069770868924493),(1130,1387164214124421140),(1141,532374669825094139331352469529),(1142,240182433026567651508648845329),(1147,126458267238547),(1150,382843353399721992),(1157,1261054628464893974),(1162,46733740654612),(1163,1116972980930379903),(1164,68727060791341),(1166,13134568224770857803817),(1167,3726625148993387438105),(1168,1387164214594281513),(1170,1135030815585640611),(1173,123314344747336099095494722),(1174,136349240836228),(1175,1153060607123431581),(1179,1585336894333091871),(1181,1333121018059104264),(1182,4685981958111477760031),(1184,594282856124500891624589729940),(1190,66522131382292),(1202,117108659953811),(1208,1878056573977665577),(1222,1117012568181407864),(1225,10920936384940078211079),(1226,46732801343517),(1230,4612194980714175078429),(1234,633901773380108981305634709661),(1238,1116972980930379896),(1239,1153060607526084765),(1240,8120680508),(1259,13135667103081882558537),(1268,56494056015493839417948360825565659140),(1276,13577375657530682368048),(1282,572025878327296031),(1283,12101424440460393652249),(1289,8302034753246343700625),(1295,1657386792527724585),(1297,122060220596390),(1299,1441214007326769193),(1311,828761848849604741),(1312,12752191669),(1313,8486470663288422391942),(1316,4169450604948820926500),(1317,1387155418501259289),(1318,3416445),(1322,1026930674659663941),(1323,1126026365982359730),(1325,3383679),(1327,123709488226505),(1328,968391031363379333),(1329,7933045796687095840900),(1331,169328347684889),(1333,1013398437113085968),(1334,176475173322772),(1336,4685968444013859700798),(1337,3416405),(1338,4169419077552741883933),(1340,139104932864153),(1343,1337624618223345684),(1344,127008023134409),(1345,8449599695888791535749),(1346,123709488251039),(1348,990909030104408265),(1349,122060220735623),(1350,9445746397711977652305),(1358,262470492037476332793191841836),(1359,1585335794821341257),(1362,7933005284632488460420),(1363,120960709206164),(1364,12752191635),(1365,1153060606586691772),(1366,16644751480),(1367,968362990125498500),(1369,1139527817807241364),(1371,1121513417351659677),(1372,508960090515554321),(1373,1441214007326769197),(1375,3416373),(1376,9445872508950931939516),(1377,9445872508949925167261),(1378,113260906021007),(1379,2793781),(1380,3726656680787848798228),(1381,382843355278901268),(1382,118211594494087),(1383,279803768023152502811975254024),(1385,20737130544),(1386,3579082728199984545812),(1388,9335178533710866424028),(1389,725163659088871452),(1390,1153060607593250925),(1391,572017632325533727),(1392,123709488152735),(1393,14161477798),(1397,14899929301),(1398,209460992057364),(1400,9335174030109158318237),(1401,169882935853116),(1402,4612100382582011887636),(1404,4169419057209629024276),(1405,12986944727638283509791),(1406,176475643224084),(1407,905311496300560529),(1408,127008023158919),(1409,136901613223960),(1410,1121512867863625752),(1411,3121473),(1412,68725651259452),(1413,1337602078234935316),(1415,4612122919273994256444),(1416,945858736420978835),(1417,2629929),(1418,572025877857296413),(1419,9445818456959444811983),(1421,66498779337604652276875317),(1422,1031448024021835924),(1423,175930383663135),(1424,3449161),(1425,3579091732649990455304),(1430,1031425481885720733),(1431,1139514621721690274),(1432,3449129),(1436,229256563753020),(1439,563003285909930044),(1440,9335079439123485098071),(1441,101167217803412),(1442,208915598639157),(1443,1139531116677685405),(1445,8338914727846705537171),(1446,71333560125763488272449669),(1447,1603336997244936233),(1448,229254349103172),(1450,69823768085953089964859545),(1451,508960090381336593),(1452,10920927384338698674214),(1456,1589824000480419869),(1457,4612172460519632535612),(1458,1950127363832848409),(1459,563003285439946777),(1461,34088887427092),(1462,1531274456545533977),(1463,1585329197751697481),(1464,563003286044246076),(1467,3579082725447514112020),(1469,14647043593583743614985),(1470,1585329197751713809),(1471,66526963794000),(1473,37783101282028116576018457),(1474,851279847053607069),(1476,67101803230257777208451229),(1477,1585320400450560031),(1480,12101392913613734617113),(1482,1657456611449118793),(1483,1878069771674361916),(1484,103366442524836),(1485,99136086609449551411879943),(1486,99136086609449551411879961),(1487,1387155418031357977),(1489,136901345706132),(1491,15385039467768931754009),(1492,436900847076155412),(1493,436899747094724628),(1494,12101573072442572193860),(1495,4169401060405453332500),(1497,1013428127752904905),(1498,4169450602750603296816),(1500,34155881083315910609543238),(1501,12101519022650443767878),(1502,1157562001888608368),(1503,76473450434678256271859860),(1504,8301958157964865118341),(1505,153940822007828),(1506,1531279404348022804),(1508,2213847999418284015624),(1509,13577366650333441073200),(1510,10920981453922841731110),(1511,154487558414356),(1514,2695449),(1515,34155733401264832295149588),(1516,14899929235),(1519,136901815607460),(1522,3579082725447514095624),(1527,414377896640151560),(1528,3579091732646768836616),(1531,572025879400980511),(1532,1585320401457291293),(1534,563012082002788393),(1535,1153045214430683343),(1536,2629913),(1537,270242367599198228),(1538,279249566853939220),(1541,127008023134343),(1543,10603913246),(1544,8486430125394151063736),(1546,1153060608667254963),(1547,7379368705414207340568),(1548,1878069770600489028),(1550,4612194978517769330748),(1551,208915598770229),(1553,10920927384338228887560),(1555,62870636653085369849487502),(1556,105007387418644),(1557,154485410668564),(1560,14362329191),(1562,89464237222577360865640473),(1564,8449568153646822473861),(1565,945843343459516563),(1567,2555858464788871334371309776289822),(1568,15436791934),(1570,235299515310100),(1571,136901614051380),(1572,10331005443125257904136),(1575,4868332964281059952614886513688712),(1577,3579082728199984422941),(1579,68725181423645),(1580,4612194980715517476881),(1581,34088887427108),(1582,1711436585461653596),(1583,279808000370424893023302664236),(1584,414377898989232148),(1585,175925887311889),(1586,4612194980716322660377),(1587,8302025743298779676831),(1588,8302025743298712887456),(1589,118211795779732),(1590,175930249445405),(1591,4612194980716792684617),(1592,1711436585461653564),(1596,113260906135695),(1597,2693440830086247030804),(1598,10920801280799883444249),(1600,12819210398),(1604,123709756727494),(1605,14430027923),(1607,2302073),(1608,12987985061900918005828),(1609,9150553444994096554104),(1610,109413756452999),(1612,1585336894332993567),(1613,172884213875458018691234231915361341915180),(1616,828754151395762311),(1617,6789217068524942598277),(1618,9335020892328396341407),(1621,9445746393866908729503),(1622,9445818456958974943392),(1624,9445746396066401747101),(1625,1071983720074371111),(1626,626465669888815059372287918226),(1627,127006949179570),(1628,1040449725516939442),(1629,3481957),(1630,101165808427141),(1632,12349489215),(1633,8707854109071897624645),(1635,7464233777429254097189286195888156),(1636,8855473099851636269140),(1637,959382182505652377),(1641,959382182773956756),(1644,1080943083862237225),(1645,8191129076934062088337),(1646,74961555258889419034435704),(1648,208915598581789),(1650,12349513903),(1651,9335183005970720981154),(1653,131951059410985),(1654,563012082606768169),(1655,101167016493119),(1656,999900284091367583),(1657,7785431311701242953865),(1658,66497856797758229383905413),(1659,72845344585069535083765900),(1663,1661881595122647120),(1664,175934209933372),(1665,954848893111279751),(1668,2150158270771006118241827769647145),(1670,1878069769794920477),(1673,8120680496),(1674,1135033560404377661),(1676,981889732597473426),(1677,1130533264211607716),(1678,1585336894333083677),(1681,454896551270416425),(1682,12987070831177568526416),(1683,14430027871),(1687,66498484090639526938181777),(1689,127008492937417),(1690,102762421323924269040902169),(1691,12101573072442572177416),(1692,29319845709414273399365657),(1694,968389382498754719),(1695,1265562078530797588),(1696,3394583752915957219336),(1698,1116982327584538756),(1699,1067478469435760772),(1700,123160269267102),(1701,77380587498732848208527522),(1702,2150190453584585897409895756611588),(1703,14228070484),(1705,851249056633888809),(1706,693309292636407484270724194324),(1707,14227923028),(1710,123314603042287727034376258),(1711,1139540462862303411),(1712,626470203840285498541820240044),(1713,16846086342),(1714,1261030437598470149),(1715,1585320401323122719),(1716,15436775508),(1717,1603343596529229865),(1718,175929444237353),(1719,202326246514736),(1720,16644882519),(1721,126454307217436),(1722,3023129),(1724,968373436358566035),(1725,77380587593326032837787810),(1726,15436316700),(1727,25994340227052891329839108),(1728,15975119085003753070600),(1729,62870636662092569238446220),(1730,72845455265533977341075596),(1732,1531277205727518788),(1734,1585336894333083733),(1735,812187196989031197201966637124),(1736,1585320401255964703),(1738,1261054626988498963),(1739,954862087519248519),(1740,279249567927812104),(1742,1013429776953188487),(1743,1585320400517718047),(1745,16644751446),(1746,7674777890300112208007),(1747,12987079838376689000521),(1748,1139528917520589001),(1750,9150589481488032718968),(1751,76473708644076886600966264),(1752,572010484359102495),(1754,8120664112),(1755,1585320401457192977),(1756,99135643833552435346219033),(1757,9445746393866841956512),(1758,67103315809226976193020038),(1759,186931808477204),(1761,1585329197751640141),(1762,139104932864184),(1763,6789217058628868120709),(1765,1261048030589820950),(1766,7932996253789706584092),(1767,1603350194404761668),(1769,1585335794821406800),(1771,118211795296391),(1775,1914091971422060592),(1776,12101519022649973981192),(1778,118209849139335),(1780,122060220457095),(1781,1819524075560099884),(1783,828761847977156755),(1787,4612194980716792545333),(1788,544997683829129289),(1791,436900846605934612),(1792,314468810091802611547632033836),(1793,118210789048486),(1794,1657386792527863825),(1795,262463237929012188375112933380),(1796,508966138031079441),(1797,14647012049144898576388),(1800,138552827412601),(1801,14093884491596093440062),(1802,4169459609949858037808),(1807,9335178527112722612397),(1809,14430150854),(1811,120960709206212),(1812,1031445275242807497),(1813,12101573059248096747537),(1815,9335178530961348853917),(1817,1531276106215890964),(1819,563012082606710825),(1820,120960574963845),(1821,3394583752915957235732),(1822,131951194325124),(1823,1333105624627838993),(1824,4464440867097980248089),(1825,16107118704),(1826,77380587633858430155210914),(1827,76473413523137769741950997),(1828,9445818456959444811977),(1829,990909029500035205),(1830,1477242806694649923),(1832,68725181497373),(1834,8302025743298712903840),(1835,549711270947254738864305225870),(1836,169330495365149),(1838,1603336997177827369),(1839,77380144799411770892746909),(1840,1031441426750709908),(1841,10201538584),(1844,1261030437329993745),(1845,8117414157133615931525),(1848,1607818055877165076),(1849,14430126287),(1851,1008926177728544926),(1852,80273342496871),(1853,117112082899092),(1854,1013429776952729726),(1855,9445746396615687774361),(1856,175926021529617),(1858,122060220784775),(1859,4169459615997775970372),(1861,1040455223679312073),(1862,11275280424),(1863,9335137999112780685444),(1865,544997683828957251),(1867,1139527817807241369),(1868,1139528917520195737),(1870,16846143703),(1871,1031442526463664276),(1872,8302034745000006516893),(1876,123709488226439),(1877,77380587593326032367927453),(1878,1031441426146336915),(1882,7674750867053080682629),(1884,1657386792661884945),(1885,1531292599292960788),(1888,1657386792661942313),(1889,1711436585126035509),(1890,990910129816969369),(1891,62871706577752443885592712),(1892,72845344589573134576918664),(1895,1585320401322975249),(1896,1031445275377049801),(1897,11946737727),(1898,14899962071),(1900,991299),(1901,2031683),(1902,12349513894),(1904,12349390995),(1905,1134976381840236629),(1906,1013411081765462164),(1909,193520556818509),(1910,9335178538108174434461),(1912,175930383761439),(1913,1121522764542165092),(1914,626473226191728006767756697757),(1915,169880721203220),(1917,17181909145),(1918,9150292209824074612856),(1919,2515281262251981731506388558430236),(1920,15436071033),(1921,1884281),(1923,954848886466486293),(1924,12148138137),(1925,8191322730618124664967),(1927,103915929854108),(1928,1035908187637710969),(1929,1585320400316342301),(1930,125906229338245),(1931,1067476821644779680),(1932,990909029500002437),(1935,10920927384338698674184),(1937,1040453574143393927),(1938,959367885968441477),(1939,7342691439533838475398),(1941,1139534415213011140),(1942,120960709206149),(1943,1139534415213011077),(1946,1842030525804879918),(1947,15385039467770274029609),(1948,2693503884329522348057),(1949,13134536690777708732457),(1950,1711436585126027349),(1951,1878056576125411401),(1952,999917328065298598),(1953,10920801280799883427865),(1954,8043708269824278659174),(1956,1035941177416278183),(1957,12349513876),(1958,15975119085003753037832),(1960,68916889244808478203641988),(1961,1878047777884643353),(1964,14647097636781151133702),(1965,10920981420936351916049),(1969,3300664114626740771555920539435111211285495812),(1970,9335034403677772824780),(1971,11363649242107258052628),(1972,139100368904345),(1973,1139510219982995480),(1974,1333091880732368901),(1977,1387137825308483604),(1978,14093884491595489198127),(1979,7305658338148032249991),(1980,208924121587765),(1981,119688268305299409180672066),(1982,9335047906772287815708),(1983,1387177408666705956),(1984,1783483730783207455),(1985,725163654659670032),(1986,1261048029516038161),(1988,1035947774888738918),(1989,1477232909882040388),(1992,8781690632659889864870),(1993,1819512527668027438),(1994,8855247886883912065045),(1995,810733705034899477),(1996,8412399899736201928725),(1999,2150158270771006118243477641142318),(2000,4169148828035968040968),(2003,1139537711398584407),(2004,2150158270771006118244577152696351),(2005,8486484173537817460935),(2009,702630817612669013),(2010,15503630505),(2011,126453636186244),(2012,15089819494548301324294),(2013,76473450434700800018735264),(2014,1657394489444892719),(2017,9150287705672744869909),(2018,1035908187637710935),(2021,4169459609949992255536),(2022,62569327476838052316414088),(2023,136897654194248),(2026,9150598491985956544632),(2027,9150598490336890331256),(2029,9335137992517052792977),(2030,9150598493085333971064),(2032,77380587539282836839481501),(2034,3023169),(2035,131956831289431),(2036,1013431426018943123),(2037,4169459609948582821936),(2039,1657386792527716400),(2040,4169292961915741569041),(2042,74961702832839809687953528),(2046,7342632901535245418628),(2047,187472437223453),(2048,53332018634781),(2050,2535563671855448907461402672087084),(2051,1585329197751697425),(2053,4169292956418183430161),(2054,614061785242782267584641441812),(2055,97868280283295),(2057,126454441107486),(2058,229253879078941),(2060,1884247),(2061,175929444253713),(2062,9335169517714511872120),(2063,14093884491596093440031),(2065,9335174024058354057312),(2067,702630816807034901),(2068,4169459615997507649616),(2069,3726625148993387438100),(2070,1121482075967914012),(2072,12101501001654058950673),(2073,136905371730020),(2074,15680241429890661425200),(2076,1153060607593504956),(2078,21103786620225480697445307646606786604),(2079,172882219992887139989534888947869112811564),(2080,1878056573507805204),(2082,16845881510),(2083,1139540462795194525),(2085,77379554490089513927573649),(2087,860291444757594268),(2088,8191129076934129213582),(2089,279807698323486957053413761044),(2090,77380587539285585618550941),(2091,75264118678596069088239718),(2092,136899936329864),(2093,15975389330119258873894),(2095,136899936329876),(2098,9445872513899338244253),(2099,9445872506202152952006),(2100,29319919473868719998050324),(2101,14906410425567597281333),(2103,1657454962584191017),(2104,127005539819679),(2105,154494067712020),(2106,1004404982089474194),(2107,279256165802967060),(2108,74960189938588396257591416),(2110,8486204891529061244949),(2111,8412417914134711410709),(2114,1842034377115516977),(2116,139102516387987),(2118,122106193763037307189305397),(2125,1445711009280237588),(2126,76473708756679523212951740),(2128,66522131365896),(2129,544975689837912084),(2130,14905446626656480796713),(2131,69219305189672520399831245),(2133,1157564208629399648),(2135,8191286718314249969809),(2138,9150485859658302169097),(2139,571990141581910036),(2141,1139534415614607388),(2142,1819512527667970077),(2143,1026935627428962436),(2144,74961259836229473207877752),(2145,1031444175731146949),(2147,237501021929552),(2149,9335119967121145446562),(2150,544997683829112905),(2152,4169401061504159547433),(2153,119687567112829833253822501),(2155,62870046294216368882516103),(2156,76472970819349935096955080),(2157,18135842865286575351300104),(2160,120960977641668),(2161,175930383654953),(2163,77380587593335930254500013),(2166,9445872497405590012092),(2167,10330361342607443001361),(2168,1603336997580382213),(2169,118207835963539),(2170,3726481016211514793992),(2171,76473819383094721889534152),(2173,122060220711091),(2176,77380587588818580288208924),(2177,66528037273641),(2178,38085258972461381533925406),(2179,126458870620256),(2182,1261037035473543173),(2183,175924880678941),(2184,981899631221940350),(2185,13422764104),(2188,14905514205389902970926),(2191,175926021627933),(2195,127006345150599),(2196,9445872508950931792053),(2197,15033376864),(2202,15033229408),(2203,15436873824),(2204,16643981415),(2205,2576128490155799620174094440710188),(2207,454892702644117533),(2212,80273342496889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc239aca3f0061 0xd04018473f9482 0xd6e1ad80308683 0xc2099c1330061) (w 0xd1c0184345868a 0x4f6191813c868f 0xc20a0c3230281 0xc8c0a14135826a)) (q (w 0x48e09180308287 0xc208fc11f0061 0x4bc0184127824e 0xce619c8030825f) (w 0xc209dc13b0061 0x8c4018436386c6 0xd5e1ab80308463 0xc21acc3590061))) (q (q (w 0x8cc0184317862e 0xdae191836a8467 0x90a11dc3230475 0xebc01842438646) (w 0xeb61d68030875f 0xc23a4cb990061 0xfec018475197be 0x1d5e5c2803087f7)) (q (w 0xc23afcba30061 0x2cbc01847899996 0x1eae7a580308f2f 0xc23d6cce50061) (w 0x35e401847d79946 0x1fe657880308fbb 0xc2050c0a10061 0xc8c1da4809965a)))) (q (q (q (w 0x204e5308030876b 0xc240acb430061 0x26bc0184825956e 0x21ce6f78030905b) (w 0xc243fcdc70061 0xc8c6cb4887925e 0x223e78480309113 0x3c3a44bcf150061)) (q (w 0x3dac01848998646 0x22a667380309137 0xc2458cf690061 0xc8c7cb48bd977e) (w 0x23367da8030917f 0xc246bc3231f29 0xc8c827486590ca 0x236e894803091b3))) (q (q (w 0xc246ecd7b0061 0x1f0401848df9892 0x238e19188ea8f83 0x32d2475c3231f4d) (w 0xc8c15548fb8646 0xece19183b28557 0x112a154c2a90061 0x30e401843238646)) (q (w 0xce01980308897 0xc248dcedd0061 0x58401840398072 0x22b6456803082c3) (w 0xc20cdc19b0061 0xc8401846698cd2 0xc624780308643 0x123e4ed800113a5))))) (q (q (q (q (w 0x1102491c88902d5 0xb72493c26b1966 0x1d8a2c2c5850b2e 0x9cc12e49298f9e) (w 0x24be0b783511942 0x10b2499cafd1ad9 0xe5c499442d89be 0x32c47fa85f889bf)) (q (w 0x271a49acdbb1faa 0xe3c1cd493f8c3a 0x10a475a81c28737 0x35c05d83d68387) (w 0x250e72590c08177 0x243a39fc3590e7d 0x252651a8945a16e 0x13fc00c8a890559))) (q (q (w 0x253e89c8a16855b 0x245a4a8c8af155d 0x3cb471e88410c82 0xab615684ff159a) (w 0x254e7a286ab05b9 0x15f427f8bb305b9 0x254a4aac2ad0b12 0x190431882610daa)) (q (w 0xab42be858912aa 0x15fc2c784da84c3 0x15f60f88e5e855b 0x1bfc7978e8f1e55) (w 0x11bc861463184c2 0x1bfe27f8f2b1ce6 0x15d24a9c03304f9 0x7fc43f45758d96)))) (q (q (q (w 0x32b480e85f890ff 0x32446c88d0892ab 0x1f1c3f2882707ae 0x2566043816892af) (w 0x42a18dc0010635 0x46d1410b8eee 0x27b24adc6d913ca 0xc047f5495d8636)) (q (w 0x27b4000817c92bf 0x1cac3298c1882fb 0x443c89d46538ac6 0x19a24b0c3d321c6) (w 0x3982334c95d0dbe 0x7844a74963825a 0x259e27f863d0c4e 0x1ada241c4830b41))) (q (q (w 0x28d434585ad19fe 0x28b450b88a305fe 0xbfe4ae896913fa 0x16246ce8da505b9) (w 0x21c71484050b02 0x259c2038ead1c7a 0x106c2a184828b03 0x10ac3438535089e)) (q (w 0x189c0f08483810e 0x101c7568e3d0b02 0x10144b389631c52 0x189c323894e83c3) (w 0x1be4519454383c2 0x25a44788a2d0836 0x168427082fe8b43 0x3ec3c484bf0c7a)))))) (q (q (q (q (q (w 0x78431385531cc2 0x3ab471e85810906 0x259c4b18e29080e 0x168217fc543080a) (w 0xbfc227863d084e 0x38f404381e10a86 0x258c20287891d5a 0x38a473080fb080e)) (q (w 0x35c20f0c63912ce 0x137c51942ff8c4e 0x109e18c86b8880f 0x120e51a8627033d) (w 0x3a7c40981271c79 0x137e27f8acd0c72 0x152a17fc2ff13da 0xb4c2a245438f9a))) (q (q (w 0x14602887328b03 0xe5c1ec82a5183d 0x165e2cb8d2e854b 0x1686746862512d1) (w 0x2d022d6c4d314e1 0xcaa312c6410c6e 0x292c1d746f98716 0x4447c247898712)) (q (w 0x259e5b2886c92c7 0x34924b4c3c11ee9 0x1c8460a496b89a6 0x484e83a920e2) (w 0x25be16f862092db 0x136a4b9c7171c91 0x3ae24bac449092a 0x3d6428949779aea)))) (q (q (q (w 0x25ee403886292f3 0x37823c4c73d0f11 0x1c3224cc4430932 0x2b024bec717075e) (w 0x1724825497f8b1e 0x26340008f889303 0x26162e0898c9307 0x43da4c3c5c51d39)) (q (w 0x162c87687091556 0x228c1ae87a09313 0x1e8617e83010b42 0x2646886872f0b39) (w 0x403a23cc13708f1 0x194c431499784ae 0x1fc603c87f08ca7 0x266612282530b42))) (q (q (w 0x110c21e802300a1 0x14636988ca8047 0x10c6218889111e5 0x35fa21ec6c50e0d) (w 0x264c4c8444380ae 0x22463e787730f3a 0x167a4d0cef71495 0x2172233c45f08ce)) (q (w 0xbf47608fcb1252 0x185481a876e8b3f 0x1ec5eb8c7b02be 0xc03e461585fa) (w 0x16421f492982a2 0x7cc85749a380de 0x21b43e780ee83e7 0x21ac4088863149a))))) (q (q (q (q (w 0x122c242844e81df 0x8ce11985a09353 0x26be36386e71ced 0x2ae42aa8561187d) (w 0x16824afc95f16ae 0x170c4ed463f8c7e 0x21604285a0936b 0x1bda47bc00111ed)) (q (w 0x429c4c1426f84de 0x8745858f1e9373 0xe842b586fa9387 0x36a430f84da8df7) (w 0x1ea230fc42b09fe 0xf4c1ec83bd05ea 0x28b23d4d0e31e6a 0xb724f0ca350b5a))) (q (q (w 0x1b6448949e3885e 0x17b446749e79212 0x435a4f7c8cb13d7 0x336c0f38fdd0162) (w 0x251c060828b078e 0x46b941e789f2 0x164c33c897c89f3 0x28c46e78a0e8cf3)) (q (w 0x1b4c487497d946e 0x243a4fbc91306b6 0x24444fb8dc50452 0x254c46685a08453) (w 0x8a448289e70a4e 0x8a460789028453 0x115e22b898a8453 0x367a466c71712fd)))) (q (q (q (w 0xe4c79a8a9d1aba 0x254e68d870a9207 0x69a3efc1f90fbd 0x166405e41a788c6) (w 0x18dc4928414817b 0x38f43168f1088c7 0x24943208946924b 0x26b24bfce3d07c2)) (q (w 0x27fe31b89f78daa 0x289671e86371259 0x1f3c778833711f1 0x26b414c86e110da) (w 0x21041f086ef08c6 0x38f44bf8a25082a 0xf2c19c834c88c7 0x6cc13385c711f6))) (q (q (w 0x262413288b304ee 0x42fc231894b0e2e 0x25fc51284150826 0xa4410782111c7a) (w 0x210404f83e1052e 0x83e0008fb6813f 0x83c4d689250829 0x99e3218e3c8423)) (q (w 0x1cf443c829904dd 0x2d3c10e883b1976 0xfa413385a104fa 0x13fc40d809f10de) (w 0x21348a489470422 0x1e54249409f87c2 0x1aa44b8807b0d86 0x117c1c483390b42))))))) (q (q (q (q (q (q (w 0x351c0cb8aab0c86 0xdc440f8413217e 0x27c4a586410e26 0x13fc40d82911c7a) (w 0xf848a489470002 0xf84457884d0422 0x3f12108c6d7013f 0x8444a382678002)) (q (w 0x213204fc09f07c2 0x18dc71e421184ce 0x27e1f08d45013e 0x210449c8001122d) (w 0x9be55782679cf2 0x1b5c4c686430c49 0x119471e826f109a 0x20bc133846108d2))) (q (q (w 0x14742cc813c8523 0x25ec37042978a42 0xd3632285a08533 0x3d921f0c3ef0b7d) (w 0x20bc2348291155e 0xa46133846508c2 0x10b2231c6430b41 0x64133442d89e6)) (q (w 0x99e2e68e848033 0x20a249c0012045 0x4dc0dc408383de 0xe062c883808373) (w 0x22b22dfc1f71301 0x84c3d9462586b2 0x190e32a884e8427 0x2d2a322c00120ad)))) (q (q (q (w 0xf7c28d40f781ee 0xcfe2b1833e87bf 0x71a0c9c1f90325 0xb4416441c789b2) (w 0x80e1018dc48593 0xeca222c44512e9 0x32c35243b384c2 0x9e08780268a37)) (q (w 0x23b228bc3a10a2d 0xda42d0465585f6 0xc2618485a086d3 0x1682185c30b0b41) (w 0x8ac2d0422d845a 0x191e32385a08457 0x168231dc63b0b41 0x18bc2d046298c52))) (q (q (w 0x18d631a85a08c5f 0x16821afc35f0b41 0xc142d0430f861e 0xc0e18185a0860b) (w 0x1682049c0930b41 0x23c2d040998132 0x22e04585a0811f 0x1682040c0810b41)) (q (w 0xd742d042318462 0xd5e1ab85a086bb 0x1682139c2730b41 0x9542d0424f849e) (w 0x94e12985a084ab 0x1682117c22f0b41 0x9442d0427184e2 0xd8e1b185a084a3))))) (q (q (q (q (w 0x97213cc2790b41 0x97c11f425d84be 0x8ee12f823a847f 0xc4a188c25f0621) (w 0x97c328431384be 0x193e12f864e8b43 0x1922325c25f0c95 0x97c04d464984be)) (q (w 0x97e12f836a8137 0x359a1b5c6ab0c19 0x194c37045578aae 0x1b6436989828c1b) (w 0x119423484611082 0x11960a28b7a88c3 0x231a234c97110c5 0x22bc230465180de))) (q (q (w 0x190471e446182a6 0x217c48f89f7103e 0x27fc40d465388c2 0x24b2329ce3d0ca6) (w 0x118c32988590002 0x194e8a489ad1c7a 0xa4458486f114c5 0x389c2a98291072e)) (q (w 0x194c41184ff013e 0x21342848211013f 0x1c643724211813e 0x83e10789ac8523) (w 0x1a740774509a292 0x178424d8863149a 0xcb2077c86b1022 0x3b842844025804a)))) (q (q (q (w 0x194e1ae808f0937 0x3a234ec35d06a1 0x1a9605583090116 0x69423a847b1a71) (w 0xf6223ac3890ac2 0x1e5c16387a70546 0x251c510817b1496 0x84397873d0f9e)) (q (w 0x1df40d180f1034a 0x13447885650712 0x1e247e1815902be 0xf4a0bdc77302a6) (w 0x1dd43e7818106e6 0x3c40d280210012 0x15941c4877d0346 0x5640af804d11e2))) (q (q (w 0x1dcc0a987891f86 0x34c1e7400982f6 0x34e0108389014a 0x11d406982a3079d) (w 0x1c8c3a2800903a2 0x6940d1802101e2 0x57c0ac804d0aca 0x1df43c488f11f86)) (q (w 0xe240a987cf0ee6 0x177c2d8892a8013 0xc1414d40218bc2 0xbf456740d38616) (w 0x3cfc297897082f7 0x1bc16983da8303 0x5ec5e686ad18be 0x214c3ca821d05fa)))))) (q (q (q (q (q (w 0x3ea20e8c3930716 0x209c1f789571716 0x28844a382e9121e 0x308c3288b588547) (w 0x7441518a2c85d3 0x3ec1f785530aaa 0x38fc451811511e2 0x285c1cb8a33043a)) (q (w 0xe4c3ca82e91a9a 0x45c51081050716 0x1d4c1514305a056 0x7443f98a2d092e) (w 0x45447880fb07de 0x28cc10e8e3f1146 0xba46a68a17072e 0x4141c583930f2a))) (q (q (w 0x74681581171442 0x134c65d866f1239 0x11642888d8f1016 0x1f941f7830503a2) (w 0x1e541748d4d072e 0x2884082838b0726 0x1f8c7ac8843022e 0x363a0e8d02b012a)) (q (w 0x1f8c0e884510996 0x35343f283ef012a 0xe2c1c9879505d2 0x40ac08b8a21020a) (w 0x28841c582e91346 0x40ac08b810507de 0x3cea0e8c7e50f2a 0x87419487af1976)))) (q (q (q (w 0x3cdc0a980b903a2 0x3e2c4b48a3483a3 0x296c59087f30f46 0x1bc42888551eb2) (w 0x28b4269817b143e 0x8ec4a9865f0ce6 0xe0c0e68041015e 0x2e432a88a303f2)) (q (w 0x29cc6c48a2102a6 0x15842a9901511e2 0x41ba0bdc0fb13b6 0x27f4516909d09a6) (w 0x10ac1288e028547 0xd7404c816d1dfa 0x214139849a85d3 0x2522139c35d011e))) (q (q (w 0x2612182ca33072e 0x2b344a1430b8b8a 0xe0e27f85991566 0x30142ef82cd093d) (w 0x3ea20edc1db1b22 0x1dfc2ef81db098e 0x1dcc4188d910ed2 0x4dc29141db82b2)) (q (w 0x276c166c4ff0816 0x2402215c45f0ea6 0x97223ac9cd0b8e 0xc0c6c1449b8182) (w 0x3a402d80e4893f 0xfe01f823a80b7 0x19d430884950576 0x21428442bb89da))))) (q (q (q (q (w 0xbc113452382de 0x14be08e8508805f 0x3042328c25106a5 0x19ce27f8e231ce6) (w 0x5ba33ac3931575 0x379429746ad8126 0x32f4297c16f02d6 0xcb607f832c8de3)) (q (w 0x2c42199c3331c95 0x192c1b441898312 0x9723a2c0010dca 0x132441d47759516) (w 0x140c381820e8993 0x5e40d145038d9e 0x1c0e5528e2282f3 0x33b23c4c08f1e49))) (q (q (w 0x103c63547e3873a 0x2a041298ae2881f 0x140c669480b86ba 0x388a281c1330336) (w 0x1abc3af481b9ffa 0x30544cb46af8276 0x122c19185d11d56 0x65c73984130912)) (q (w 0x4c0058aeb052e 0x1c4c440863709fe 0x422409b820e832f 0x375c5214297907a) (w 0x194a244c00109fe 0xb7c12e448b84a6 0xb7e18f8ee1069e 0xa6a281c8970a05)))) (q (q (q (w 0x489b481f849e 0x8ce11988149047 0x436a0d0c0810341 0x136a038c0710436) (w 0x2a9c1078c8b01ee 0x24c427f8acd1b52 0x86e00085fd0dbe 0x3e00780150031)) (q (w 0x4400b801b0a11 0x662c7857f002b 0x3322bfc5c5162d 0x3a145708f9105c2) (w 0x171421786810416 0x439c18886c2819b 0x1934069420b8d52 0xaec31d40d38d86))) (q (q (w 0x2c7428e81330d96 0x5c10842bba186 0x1b0a008c0110036 0x5200dc4ed0cf6) (w 0x31c24d427784ee 0x32b421b82768623 0x2bc18482c484ef 0x23c108422f845e)) (q (w 0x9cc0b7408f810a 0x1d2221bc35d04e7 0x47c3d5422b8456 0xd8c3eb8522823f) (w 0x1cbc8354363862e 0x2702291ce070937 0x94448d458f972a 0xeb4115464d86ae)))))))) (q (q (q (q (q (q (q (w 0x421422e422b86ae 0x4142878022875b 0x2a404580e08047 0x158c0778b708153) (w 0x2bea077c6e1072e 0x141c61d467b8982 0x20561ae816e8faf 0xbe617c80731c0d)) (q (w 0x20be0fe81f11115 0x204443687730a55 0x163c295484390d6 0x213e2638d9e909b) (w 0xeec48183ad07b1 0x213c3f7906b077e 0x17dc43687cf1b86 0x20446c8886314e6))) (q (q (w 0x10b4633484f90d6 0x8be33f822e90a3 0x3cf47f780fd0d71 0x144e192851281fb) (w 0xcd4162848509f5 0x52162c0af01d2 0xc24074448589da 0x3dda074c1ef015e)) (q (w 0x95621a82550102 0xca41958c71005d 0xa944d88f810f0a 0x21b439e87cf072e) (w 0xbe3708863149a 0xa9668990a51361 0xeec1df87f72231 0x1b445c587ef054a)))) (q (q (q (w 0x115c42789c51b22 0x2166370886b1022 0x2e6a42fcf590655 0xb8412e44218842) (w 0x1bc177826c90df 0x16a43f98979153a 0x34ba177c5f70cf6 0xc9417745a983f2)) (q (w 0xbdc37b8ebb0722 0x1e74333896b09a6 0x218c5268a7310da 0x21a442b886b1022) (w 0x1c2a177c5630dc2 0x3dcc2014667a196 0x3ec815467b85fa 0x381c1eb41818302))) (q (q (w 0xbf414f894d056e 0x21b439e87730f9e 0x33d41a248798dc2 0x107400a4881826a) (w 0x22b65268ce0883b 0x1fba030c06110dd 0x21be6c886d11716 0x2d6413682d1009d)) (q (w 0x3ec155404f843a 0x21161cb8844915f 0x22ce1dd886f0f4d 0x21ac408886f0549) (w 0x1b844318a730bee 0xe461c886f6854b 0x22e040808b1c79 0x148a2fbc35d0ce5))))) (q (q (q (q (w 0x1f3c14f894d028a 0x148e370886d0e7a 0x25340af814900e6 0x231e370886d0ee6) (w 0x5428480b10341 0x90c13c48ed88f2 0xfa409288168487 0x106421a8bad0a12)) (q (w 0x2dfa47cc4ff0a6e 0x1b844358811047a 0x23ee24b8014847b 0x428a481c1371505) (w 0x14da48bc07b1e9a 0xefc1cd40df81be 0x1fbc3fb8db507ae 0x155c1fc8b8b08ba))) (q (q (w 0x204454f886d0f9e 0x11821cdc6e110d6 0x94c1a943f98262 0x842230c35d0bee) (w 0x35341ed42119552 0x3db41b782a705a2 0x35b463e8f4307ae 0x277a153d0a305fa)) (q (w 0x1d8a1b7c5b5109e 0x244c48085579b86 0x27742ab8a36924b 0x37e41b78925168e) (w 0x21ac408886d0f9e 0x21a442b8b951c86 0x3bc6a7436f8dc2 0x396447a436f86de)))) (q (q (q (w 0x155e436873d13be 0x2952492cfb313bd 0x24948138ad50c52 0x3c0c26986d313be) (w 0xdbe05c836f1c86 0x210608e81291081 0x1b3429b84b70c41 0xd74129869d15c6)) (q (w 0x547318f03085e 0xb721b7d11306de 0x208451b8497168e 0x370c6e985551226) (w 0x134c5b78df9109a 0x149c51889b313be 0x21ac408886d0ee6 0x1b8443488570b1e))) (q (q (w 0x1d8a34ec36f0da6 0x24b64e289cb1316 0x24b45be87430bbd 0x36348508027009a) (w 0x2714088890b1b86 0x1f3c4db898b1396 0x218c539886d0ee6 0x215c2c7886b1022)) (q (w 0x2dba3a1c6e110d2 0x24b63698a31124a 0x21ac40887430d3a 0x2eb21b7c36f0dc2) (w 0x295429b841908b6 0xd74129862915c6 0x233c6fc85a31e06 0x116e72186d313be)))))) (q (q (q (q (q (w 0x7bc62786290cad 0x324445382eb14aa 0x1a403b8535094e 0x210c85089131042) (w 0x117c29389df0222 0x1fac2ea836f08da 0x3a4c43488570b1e 0x20445b7853b0b46)) (q (w 0x116c6fc86e110d6 0x11b47498df90ec6 0x163c43687cf06de 0x390c370886910ae) (w 0x20444964077a226 0x444c03b86e110d6 0x1dc3178f0280ef 0xdbe3f08d8e80ef))) (q (q (w 0x336a22dc3930655 0x134c350445f8b9a 0x2d1c22f82dc8d3b 0x117e007867d0cfe) (w 0x272c350cf3b141d 0x197c6df896c8e87 0x175442c8a1f1226 0x21a442b886314e6)) (q (w 0x272c51884d30dc2 0xd243104843801e 0x1734217816703e6 0x25b449383fd00d2) (w 0x3b04489865f0d12 0x175442c82fd143e 0x21ac3f5886d0f3a 0x134c370886910ae)))) (q (q (q (w 0x3c0fc89cb1462 0x229c2fd884301f6 0x28c4434885706d6 0x1b7c4e5886b0fd6) (w 0x59e370886d0f3a 0x18446bf82150659 0x15c1f483f108be 0x56c5ce8a071226)) (q (w 0x229c0b388cf109a 0x1dcc22b86df06d6 0x1fac436873d0f3a 0x21a442b886b1022) (w 0x134c293834b0dc2 0x56e2fd89cb1462 0xbbc76091050d7d 0x28dc2b182f70722))) (q (q (w 0x218c526886d0f9e 0x1dc370886910ae 0x28c426985270696 0x56c35041679396) (w 0x218c41989cb02ce 0x1b4c78180770dc2 0x1b1c1d8870682b7 0x7ce00789a482cf)) (q (w 0xbbe37086d30aad 0xb5454e415b82b6 0xe4c2208e330942 0x1b4406b83250716) (w 0x38fc03c84d51b6e 0x35e17d8c631d02 0xeec3fb8f9307b1 0x1f3c152886f077e))))) (q (q (q (q (w 0x1b84435881110da 0x6bc67b8014854b 0x31c66d81e30b9a 0x7bc1d483b10792) (w 0x41420d7c00f168e 0x139c064828b0b9a 0x428a0f1c00f03de 0x8dc420428b8222)) (q (w 0x166c05884f10b52 0x78c5a381af002a 0x8dc3068a36846f 0xa94489828b119e) (w 0x1e743e780d7114e 0x218c539886d0eb2 0x1b8443588110fd6 0x1dc22b85270696))) (q (q (w 0x24aa06bc6d302b6 0x11720adc5b10f52 0x8de2d384cb0f52 0x104161803f12a5) (w 0xfe38581cd0d8a 0xb8432b90fb06a9 0x444a020c3c903d2 0x13d206bc2ef01ae)) (q (w 0x215c25186b91776 0x20a44158fcb1642 0x158c54e88b30b66 0xeec26985610aaa) (w 0x3204121428b877e 0x21043288251062a 0x5b40fc81ed0252 0x18fc47b808f086e)))) (q (q (q (w 0x232a121ca35119e 0x76a128c35f06ba 0x1e8c2d98bf108ca 0x15842aa82f3075a) (w 0x204429542a589a6 0xb0e3e487cd0eda 0xb0c1eb86750549 0xb0c14f88b2854b)) (q (w 0x1dac55f83bf0222 0x242c48a87731062 0x104415242c38222 0x2d340a042a58222) (w 0x1d6c34181c901e6 0x7bc1e483c70752 0x199a16ac00f0162 0x1b2418e824f0752))) (q (q (w 0xb7416a834f06a6 0x3c17583ad092e 0x1f1c55f845a85ab 0xb547f583d718be) (w 0x244c4af8b47114e 0x14342938411054a 0x26cc2b085550aa6 0xa9608881531462)) (q (w 0x3a1c15c868d1041 0x283c52a870b0cbe 0x1b241278ef50752 0x149c489834f06a6) (w 0x26cc2b085550aa6 0x207a15cc00f09a6 0xd3c1a9829d063a 0x7c15c82c31c0e))))))) (q (q (q (q (q (q (w 0xa941dc86510422 0x41af8a1b0486 0x3c51a89b31462 0x158c51b85270696) (w 0x16c434885ac803f 0x2afc22d8a9c8423 0x9ec7f587c70d26 0x844121c7ef075a)) (q (w 0x40a2152c7fd0822 0x2a743bb82b98d22 0x1c2c14e865f1bd6 0xc7412783a90536) (w 0xee41a783530d92 0xb0e00783c1077a 0x134c00087fd054a 0xa7481e42d58222))) (q (q (w 0xa941d688751fd6 0x243c16184110422 0xd2c08882d51356 0xfca152c4d30a4e) (w 0x104412142d58b62 0x9ec3e48b210046 0x155416a892b0fde 0x149c1a584d30ac2)) (q (w 0x15542a982c30172 0x134c293834b0ac2 0x15542a982a50172 0x90e21d801f0ac2) (w 0x3e140f9845f1145 0xf843b68a171416 0x3fac3e387c90d16 0x10443f783ad04f6)))) (q (q (q (w 0x26ac293834b0422 0xa9608885d50e42 0x14c400485a3218d 0xd5482286cf0e12) (w 0xee436c8a1704a6 0x26ac4878721054a 0x154c121835f04a2 0x7c2b085550baa)) (q (w 0x3932121c4d30876 0xe2c41483ad1642 0x5fc6d885df05aa 0x134c12185b50786) (w 0x149c1a585610aaa 0x23ea121c43b003e 0xa743858a9d0d06 0xc74127829b0752))) (q (q (w 0xf041a783530d92 0xa9600783b9077a 0x90c161c6031459 0x19aa00fc43b003e) (w 0x191c51a42438d16 0x9c0af42d59396 0x1f247058a730eda 0xeb48358c050f8e)) (q (w 0x44420887ef0fe6 0x2afc110832e85bb 0xf6460187c71c16 0x1fcc1d68a9d1e6a) (w 0x88608884c71aba 0xeb216ac01f05a9 0xb8653884d1098e 0x1d8c1d68ddf0f95))))) (q (q (q (q (w 0x1a2c17085b10bae 0x271c4c58001137e 0x44420885610aaa 0x2dac0ea82e085df) (w 0x7cc50b41d58822 0x1ae435b865f0d16 0x1d8c1d687cb10ae 0x243c0ea85b10bae)) (q (w 0xbbc32389ab0e42 0x15542ea85530822 0x7c293834b0ac2 0xa92170c11105aa) (w 0x262c47f835f168e 0xa96293834b138e 0x1c343f7865f0571 0x20c43e7800904f6))) (q (q (w 0x282a004c9ab0bbe 0x2afc6d682230802 0x9ec14e87c719b6 0x13643f78a9d1146) (w 0x26ac293834b098e 0xeb414a4223801e 0x88c00485b10ec6 0x191c4d58721121e)) (q (w 0xb841de83c1054a 0x15842aa85d50aa6 0xb5400f85270696 0x191c4d542958222) (w 0x16d41e181d505de 0x15842aa8111052a 0xb5400f85270696 0x191c17488ca852b)))) (q (q (q (w 0xa7425689c6853b 0xa5600f82d5052a 0xa544e286471459 0x23ec54e401f803e) (w 0xa561c483931586 0xa763e7873d053d 0xe241c590390529 0xa560078eab058e)) (q (w 0x285a14fcf530f8d 0x28d4152c6d90c5e 0x7e00f84630573 0x2daa16ac0eb0a11) (w 0x1ad2170c92b1e6a 0x1a4c42b83a915ba 0xb841d687cb058e 0x10442d885d70ec6))) (q (q (w 0x15842aa855303aa 0x10bc29b42e1801e 0xba65a38dad131a 0x228c85a84d50f79) (w 0xb3c2a242ef938e 0x75c0a2872e859f 0x3e4a17bd06b00a6 0x1a4c0bf8b2106de)) (q (w 0x3bac4f0890f1052 0x288429385a31b5a 0xcbe2368a2d09a6 0x20a43f08b211b1d) (w 0x16d40bf8c99211a 0x278c29b434989a6 0xd244878b4706df 0x3bfc2368477065e)))))) (q (q (q (q (q (w 0x28840ca85270422 0x184c4e384ff1356 0x1bbc4ed8a2d033e 0x16c412a82ee8423) (w 0x11b42158eff0a12 0x28840ca86ef0aa6 0x276c74c88cb1356 0xcbc6d6836e865f)) (q (w 0xf0c4878b4712ca 0x276c27f819f0422 0x84651a82b9003e 0x23e403384b90ba1) (w 0x4dc21a82550102 0x94c1f488170362 0x2c8413d87e11b1e 0x20c44148a170f9e))) (q (q (w 0x169c2ef82ef0db2 0x134c10884590a72 0x17542a98527138e 0x276c74c88cb1442) (w 0x28d415c8a2d003e 0x19e00f89db0706 0x1b64247408188c6 0x7c108c9df026f)) (q (w 0xfa42d1833c803f 0x191c27f8aeb1c4e 0x134c37e85de865f 0x429984190de6) (w 0xcf61f485a309fe 0x389c2c3832f0c8e 0x19c040801f15d6 0x30a41aa401f8aa6)))) (q (q (q (w 0x77440a406784a6 0x484047853108c2 0x20645b890f09fe 0x1e6d6861f000d) (w 0x67a197c73d14cd 0x36b454543499816 0x484040820f1b52 0x290a040c8b7121e)) (q (w 0x243c27f839500ce 0x36a40034067916e 0x4f419180f500ce 0x38e428f80fb0102) (w 0x23c451a88b7121e 0x83a003c00f09fe 0x19e27f81211816 0x23c42b2800713b5))) (q (q (w 0x2492003c01f0aa6 0x15946b940818db2 0x249409b89250002 0x3da07ac007003e) (w 0x3b4407bc0150bfa 0x4f44068e731b52 0x17da09bc4ff0646 0x104c6a4816f03ba)) (q (w 0xda40908647011e 0x2a9c71c81370c7e 0x3d427f8aeb1c4e 0x154c00f80070002) (w 0x4b428f40078baa 0x3d627f801f9196 0x28d21b7c2cd1319 0xeb61cb839182fe))))) (q (q (q (q (w 0xb344518255041d 0xf262d18dad038e 0x5cc217836f0a11 0x41141e485371e46) (w 0x5ce129896509fe 0xe1c33086291415 0x28d40cf81730772 0x276c1cb83ad121e)) (q (w 0x15ac47882b9145a 0x1c2a98a330ac6 0x1c7c1af86e482e7 0x158c4ef436f8baa) (w 0x1c1b781728793 0x1c2318172800f 0x30d45418a0a800f 0x35fc02582bd041e))) (q (q (w 0x372c0af80fb01fe 0x149c598876d221a 0x42a025c07b1356 0xf642ce90e305ea) (w 0x12c3e488290fea 0x28d43e1890f12ca 0x271c4d58a21072e 0x1c0a00fc4ff003e)) (q (w 0x392c1c8890f12ca 0xe5c4ed88f1003e 0x39c45a7401f801e 0x30ac0af410b843a) (w 0x3ec275817380f6 0xe460008397154e 0x123c36c85530792 0x15ac2b3801f0722)))) (q (q (q (w 0xe462a980070ac6 0x23d40928acd0a11 0x52092c4ff0f86 0x4944f38d3d0b96) (w 0x389c5538e3907fe 0x84400084ff15d6 0x15ac2b3801f0722 0x7e2a980070ac6)) (q (w 0x496474812d1185 0xe46460812d11cd 0x1b021e4c791119d 0x4b446843f18b9a) (w 0xf243e183f11156 0xfa407d810b0722 0xe5c5758e27154e 0x158c2b5801f136a))) (q (q (w 0x20c200fc0070aa6 0x1fdc6d843919e9a 0x3bfc2bc84c11002 0x11dc2658b2287e7) (w 0x2b7c2c08f388823 0x14c134442b8786 0x1e2c442879d0f02 0xb3c3cf880304d3)) (q (w 0x1684355842b05da 0x1ec5108a0b043a 0xe2c1c983c3138e 0x3f8221bca3502fe) (w 0x17ec390862104b2 0x285c2ea84370c46 0x174425b842f001e 0xfcc22c85390a7a))))))))) (q (q (q (q (q (q (q (q (w 0x73c0bf838b0822 0x14344d58a210baa 0x168c51a8a1711e2 0x1ec2a9801f1466) (w 0x1d6a21bc007138e 0x2c427880fb1b0a 0x8741778bc903de 0x434451686231416)) (q (w 0x110600789c700f6 0x14746058f271c45 0x7bc05885970392 0x36b4220838905de) (w 0x23c427f8437121e 0x7c51985a3142e 0xe0c0078553000e 0x10de478801f1466))) (q (q (w 0x110617e84d31b61 0x1e7c401821d04d1 0x188c17682cf1416 0x14f42208a2d0856) (w 0xe2c20883f308b2 0x16d40bf83c30726 0x26ac510801f146a 0x3b44e3807b0a1a)) (q (w 0x9a60038a17086e 0xfa45038d810fd9 0x6c417e84d3102e 0x1eca167c07b145a) (w 0xb3c17782a108f2 0x3b44e384ff1e46 0x11b417440ed801e 0x3b42d385b11dfe)))) (q (q (q (w 0x10dc134890f146a 0x28840038553142e 0x28cc27f850d1356 0x2642076c8f1003e) (w 0x3b2134c7cf0ee6 0x134c44140eda272 0x35b451642a185fa 0x282c3b886230f9a)) (q (w 0x271c03d90f502be 0x253c3a38109072a 0xa8a076c00701da 0x188c5168d6d0712) (w 0x1dc450588570f9a 0x271c49f891f0ede 0x243a167c1110baa 0xef41e183c10446))) (q (q (w 0x28d439081d50012 0x26ac51085d50aa6 0x15842aa801f1466 0x276c2b288f10222) (w 0x276c1678a2d01da 0x154c00f8a3301da 0x300a004c007142e 0xb741df81d31f26)) (q (w 0x74e08885b30fde 0x1c84170870f0b3d 0x26ac51085d5146a 0x28b42b288f10ac2) (w 0x276c08880090bae 0x1c00f8a3301da 0x75631682ce8013 0x83a111c6231415))))) (q (q (q (q (w 0x20c05a81c90306 0x7bc4c686770162 0x285a107c4f7168e 0x3b44ed800903aa) (w 0x154c003801f1466 0x3f2c26382dc8013 0xe2c0ed8c5f1c0e 0x44457c821f0726)) (q (w 0x44e400440ed85fa 0x3b0434683188013 0x2afc42b839f0d72 0x134c6b687c70f96) (w 0x14c20eac39505fa 0x28d445b890f07e2 0xfa40858a0b09fe 0x28cc74c88f1072a))) (q (q (w 0x13fc28f851d01f6 0x7c003855313b6 0x7420edc0091196 0xb3e4e381d18a4e) (w 0xe2c192817b104d 0x43442ef83890726 0x282c4e384d30a1a 0x232c0ed850f059e)) (q (w 0x7c51980070012 0x3c33e896c82f7 0x10bc351896e85c3 0x36b44c6814d0322) (w 0x1d6c14980c705c2 0x53600785fb168e 0x2543f6806f1e99 0x5ec2d9892b0046)))) (q (q (q (w 0xb3c505814d121e 0x3ec28786551146 0x26ac51085d50aa6 0x24465801f1466) (w 0x76c17e856511e2 0x28b44e384d3000e 0x20ac42b82a28047 0x175486885df0712)) (q (w 0x109a037ca2d09a6 0x1f2c55f88571ee6 0x16c404ac2fd0f8e 0x26ac5108a3502b6) (w 0x1bc51685610aaa 0x271c26980232056 0x7c51980070aa6 0x3812011ca2d03b6))) (q (q (w 0x7e441988a310a6 0x17fc32f8941123a 0x348c1c4909d145a 0x1be51682fd0baa) (w 0x1ba0a6c6271415 0x23c400380fb0a1e 0x232c0a681db0aca 0x7c51980230012)) (q (w 0x2884141406f8aa6 0x1bc5168a17029a 0x8e50b80070046 0x8ea037c2cf0445) (w 0x18b4037415b8762 0x76c00488cb000e 0x2689c8a170046 0xe4c1c5879d1ec5)))))) (q (q (q (q (q (w 0xbf45a78d231076 0x1be0fc8afe8047 0xe4c1c58c5f1f95 0x5520bdc4d9038e) (w 0xe4c1c5870b18be 0x55617e8af90712 0x25442b868d1d81 0xfc448441918f96)) (q (w 0x348c50d8a03116e 0x3ec8348125072a 0x2bac7138aa70b46 0x49626982fd0002) (w 0x23dc44e81f90de9 0x44428788c30caa 0x159447489bf01f6 0x24aa0e3c00f0002))) (q (q (w 0x128416480590f26 0xbf45eb8c7b20d2 0xd84378405989a6 0x2424141c1ed03b7) (w 0x230c50d84410547 0x159447481c700b2 0x154c4df8125091e 0x28544cf8a11000e)) (q (w 0x7202cc0090002 0x23a200ec4ff159a 0x3b44501801d227e 0x760008a1505fa) (w 0x2b7c1c9838b207d 0x417a092c17f1b62 0x286c092890903da 0x284407d81111186)))) (q (q (q (w 0x155450a82fd133e 0x42b288e90ac2 0xe2c34a903c824b 0x28440bf8adf0726) (w 0x820e3ca15133e 0x1ccc05f8d5d1022 0x3e8455f806b065a 0xbf410e8157043e)) (q (w 0x15544cf8a111de6 0x7b432240218002 0x71c48480211186 0x158447481251436) (w 0x7424785550aca 0x154c50a82fd00b2 0x400f8a19000e 0x65c40640218012))) (q (q (w 0x190438986e506c2 0x227202cc00f0002 0x7b42dc81930caa 0x44428788c311ee) (w 0x242432089bf01f6 0x1594474829502fe 0x1c4c2b0899f0aaa 0x42a98a1b1422)) (q (w 0x40ac819406b801e 0x26fc02c848f00d6 0x175450c80210c82 0x24000801f000e) (w 0x100430c80148043 0x355a02cc00f168e 0x842a980fb154e 0x2fe2268a0e80d7))))) (q (q (q (q (w 0xf2430a89cb1da2 0x389c5538a3107d2 0x154c36c819513be 0x283c20289ca824b) (w 0xe547138af903aa 0x26cc51885690ab2 0x1b642a988f5124a 0x7c003806b024a)) (q (w 0x35bc011406b8042 0x4145a7883310a6 0x44405c850f022e 0x7e40ed402385fa) (w 0x195408bc8a7020b 0x283c467863d1396 0x8e28781110046 0x8c4648bbd1df5))) (q (q (w 0xa0c48340238222 0x1b6401141259f32 0x8c36c90268047 0xbf40e980ec8047) (w 0x125479381c881db 0x197c26d80b1039a 0x7bc2998acd2222 0x244c36386e720a6)) (q (w 0x229c076815518be 0xe4c1c589b31396 0xbf42a78af90712 0x40ac293834b043a) (w 0x552076c8cf001e 0x2e40ed81ed135e 0x154c51b80ed02a6 0x8c2b085550baa)))) (q (q (q (w 0xefc1dd822081db 0x3e7a0aac4c705ba 0x35b4347868d0776 0x5540c88fcb07ae) (w 0x129a0e3c2fd03a6 0x5ec3b7882110ae 0x244c02c88a71cd2 0x18540e389cb141e)) (q (w 0x233c293834b05fa 0xe4c14540599366 0x134c0c88d6d07ae 0xd2c0f68fcf1226) (w 0x15842aa852703b6 0x28dc02c89b305fa 0x15542b0802301da 0x15942a386d91462))) (q (q (w 0x2400f800700d6 0x18dc05f40238042 0x389c55383e901f6 0x154c36c805993be) (w 0x1c00480210046 0x19040cb829680d7 0x38e409b40bf801e 0x3b600084ff154e)) (q (w 0x5ee076863713a1 0x2a9c31c83231019 0x40bd89dd141a 0x64631b87d482f7) (w 0x64432086d90139 0x6463898efa813b 0xac434b41c7813a 0x244417d817f15be))))))) (q (q (q (q (q (q (w 0x76c0fc81ed114a 0x283451b81530172 0x155404e81c70c6e 0x1ac28680810ac2) (w 0x7c00480210046 0x6cc3184007800e 0x27cc4e8826504ee 0x3ec243810a8013)) (q (w 0x2a9c71c83e90826 0x18dc32084ff1c4e 0xec23a401f8e26 0x12ec00a88950d4e) (w 0x26dc7c9846f0966 0x16400f89d5139e 0x87416386410a4e 0x1c4c75586370012))) (q (q (w 0xedc4fa401f801e 0x8e76282048043 0x388a00fc01f08c5 0x192c23986630962) (w 0x1a2c29f403b8002 0x27cc4fd83f105fa 0x86a02cc5a30e2a 0x13fc71c82611da2)) (q (w 0x1c5402c8a0080d7 0x2bac713806b0076 0x1ea201dc0010042 0x135c6648ec11fca) (w 0x18f444a89b713be 0x273c4e887150976 0x401d89d513b2 0x1661d991348077)))) (q (q (q (w 0x1ae00080210bfe 0x3d6c4ef8b1304f5 0x22ec38a84bb112a 0x1ac4ea89d9139e) (w 0x8e011803b043a 0x4010863f00b1 0x1661af8dc48077 0x273a01dc03b139e)) (q (w 0xec1b48ec51b8a 0x2074400801f0046 0x1c2a986ef08aa 0xfc4482401f832a) (w 0x8e1cb89f3216e 0x18dc01dd0b70b29 0x8e1cb85270046 0x42c0118637141d))) (q (q (w 0x389c55383e901f6 0x2c7a011c39715d6 0x9b44ef87990f96 0x240444a82fb00ea) (w 0x5427688610676 0x1c644e8821d08de 0x273c45d86370966 0x11bc24240238046)) (q (w 0x273c25987191cfe 0x8c231406b9d8a 0xe5c424402380d6 0x2060858a0e80d7) (w 0x242201dc3970075 0x2761cb86d9216e 0x430c04e84c912f9 0x208c2e285c10b8e))))) (q (q (q (q (w 0x389c55383e901f6 0x844375800115d6 0x7c011c6eb0046 0x8200fc0070aa6) (w 0x358a04ec001226a 0x125420a800b0872 0x13b438285f9036e 0x185c00a86771586)) (q (w 0x190404e86370966 0x6de000850d0e26 0x8ba0e3c97712c5 0x10c16241d38762) (w 0x6840c1808b0a12 0xa240f7875b0392 0x3c05783090762 0x276003809c8087))) (q (q (w 0x1c344c3867d0029 0x92c42f83891dda 0x1e642a88c7d0f46 0x1dac3b78217157e) (w 0x271416389630a9e 0x33ac30b863d20aa 0x1c541b388a1134e 0x22d450441a1801e)) (q (w 0x235c46480750342 0x1c541b38ceb1142 0x152a0d0c5270696 0x3a7442e87090f9e) (w 0x7562f784bf1d82 0x19f44b190730e19 0x5450788a71f9e 0x1c5408886170b8a)))) (q (q (q (w 0x1dac44f8708842f 0x229c7e789631d3a 0xd9c4678111042e 0x29fc7ad42178e2a) (w 0x87446788a70222 0xd9c0d086d9042e 0x56c68d41a18e2a 0x19f483284810412)) (q (w 0x10b400a87451782 0x6840fd8e7f17fe 0x56e38a83790c2e 0x6dc04e8dc506be) (w 0x400385530042 0x3004631409d803e 0x39a20dbc9630343 0x4c16f41a18342))) (q (q (w 0x37c66d40138002 0x3c0f785050b96 0x826003882281bf 0x222a01dcf990075) (w 0x316a014c8ab0052 0xec10e80290786 0x4442a74029872e 0x283c45388cf043a)) (q (w 0xcec2f788610052 0x1c64237801509da 0x154c29386370966 0x3d243718a228053) (w 0x11bc29a842d18d2 0x171c2f885f30002 0x44485b403b83e2 0x1b6446189090437)))))) (q (q (q (q (q (w 0xec1cb8001043f 0x4444998a308077 0xa401d8397119e 0x1c04e86eb0aa6) (w 0x76a014c209003e 0xa6104802903f6 0x14d42168c691e91 0x41af8a2308de)) (q (w 0x87c0f885c70be2 0x283a01dc3970002 0x28c4467863f18ca 0x5ba01dc4630076) (w 0x23c0b740998132 0xda404c88f7043f 0x824014803b03f6 0x154c00f809d0dd6))) (q (q (w 0x1ba415f401f800e 0xfa456c8899092a 0x42c33b84ed119a 0x185c259817b002a) (w 0x3c07688bb1e0e 0x11d452d901e8053 0x35b40ea87c50b46 0x149c01489d91992)) (q (w 0xe5438a89df0002 0x3da014c0ed11c2 0x20347398ed107fe 0x2a9c71c8323027a) (w 0xee00084ff1c4e 0x212c00d40998422 0x82c374829b0d52 0x13b44668ad91132)))) (q (q (q (w 0x425980150cee 0x6e00786170e2a 0x12ac03289971c89 0x14d421686c70d9e) (w 0x42e385ef0a62 0x19600786170e2a 0x2762a9801b0c05 0x242447483c30d79)) (q (w 0x27417e80010db2 0x2762a98065117e 0x1812076c39502e5 0x1dac65d84cd0cca) (w 0x3d9c82083270f5e 0xbf40768fcf043a 0x28c44d98913072a 0x19404e88f5119e))) (q (q (w 0x149c375834b0036 0x27641188bf0aa6 0x15c447a857109f1 0x164375409d813a) (w 0x27604e882301ef 0x26404e85711af9 0x7c00080070aa6 0x98486182028133)) (q (w 0x1c545ff86171c4e 0x54c6e2801b160a 0x4f638c8efa813b 0x17142e090c31405) (w 0x28545758e271c6e 0x1bac09e86d913a6 0x2764118001013a 0xfa407d90c30101))))) (q (q (q (q (w 0x389c55385c50b82 0x23d44ef839515d6 0x87a040c823013a 0x2a9c37281210bd2) (w 0x84404ec36915d6 0x1baa040c8230102 0x1b6447485710926 0x29e437541738002)) (q (w 0x208c0b988f50ae2 0x154c00f80990102 0x6cc13b401f800e 0x20613286310e2e) (w 0x13fc7979089014e 0x1c00f89fd13b6 0x26600f8a35033e 0x243c1e187bb16d5))) (q (q (w 0x13fc1cb8553066e 0x1c00f89fd13b6 0x26600f80991466 0x28d20b9c40904fd) (w 0xf3a04cc01f0132 0xe2445182fb053e 0x26341e18ac30676 0xde40c6857f121e)) (q (w 0x520bdc7171196 0x171c0f8857d1f76 0xf8423f41b38e2e 0x18ec1a68a0b138e) (w 0x15fc4c6833b1146 0x3b220eac717031a 0x7f4187830b1786 0x4444b188a3074e)))) (q (q (q (w 0x5ec0ea42039196 0x9141aa417b9196 0x106463d83b921f6 0x271c4518ff10fa2) (w 0x2d1c2f8842d1fae 0xbf446585c703e2 0xbf4663901e83ab 0x285c46a814c8413)) (q (w 0x1db442b893f0412 0x1f243e58a5b157e 0x243c58f87c50f8e 0x4440ca89ab03aa) (w 0x28b417e86ef1196 0x1c4fe809902f6 0x193a0a6c01f0aa6 0x1b1c65c42118c26))) (q (q (w 0xec433f8e1f1abe 0x24fa10fc25f10ea 0x285a110c3d71802 0x282c0bd8211043e) (w 0x84646589c7123e 0x84448783c30441 0x1d543e680ba8423 0x258c05dc76f0ee2)) (q (w 0x271c45190b50602 0x17c425f842d1fae 0x87e2e381f1168e 0x221417587731aa9) (w 0x2c42d18e1309a2 0x11bc7eb898d0be2 0x71c45181fd09ca 0x8be4e381110d16)))))))) (q (q (q (q (q (q (w 0x8943e7878105ed 0xfbc5e28acb101e 0x15dc29e86291416 0x2dac236908d1002) (w 0x1c4fe85a30616 0x1bbc08889ab1442 0x7c4e383c3145a 0x92e2378014844b)) (q (w 0x2f54715427f8702 0x139413f428392c6 0xfbc14188a303fa 0x285c11286291416) (w 0x5340ca89c7045e 0x28b410f890f0786 0x27f4465809902f6 0x89600f8553000e))) (q (q (w 0x25c45181fd1d8d 0x134421682eb0602 0x25e2d185c10616 0x1ed4238847d0d69) (w 0x1f2c29d85bb10ae 0x228c1808b1f09a2 0x27f42a980971426 0xf0c0ca89ab1442)) (q (w 0x1a2c31a8a16812f 0x87c4878225012e 0x5ec51686ef1196 0x154c00389fd0132) (w 0x142204bc14d003e 0x146c054c0a90fb2 0xa6a0a6c1fd0192 0x60c0c281410d4a)))) (q (q (q (w 0x127c1d4875b0392 0x3f5c0a680150162 0x50600781fd168e 0x2a20a6c01f033d) (w 0xa6a054c1f10b8e 0x60c0c2808b01d2 0xea400a80b10392 0x3f5c05480c70192)) (q (w 0x3c5a381f104aa 0x258c26b80ba8153 0x2a445190b50602 0x271c51685c703e2) (w 0x97421c8f408153 0x33c41d581e703c6 0x319a05dc1f10b8e 0x188c05d40c789e6))) (q (q (w 0x247c0db8a0b1146 0x154c0f880c7138e 0x264465800713fa 0x97c04b8a33072e) (w 0x232c0888949003e 0x25c5198099072e 0x32dc21c40bb803e 0xb9429b86c90182)) (q (w 0x3f5c2df85050382 0x24d44e381b71146 0xe5c2e381f10bea 0x189c11040c19466) (w 0x304487894f0786 0x1c6c17e8e371416 0x154c12f80bb145a 0x264088800713fa))))) (q (q (q (q (w 0x7c04b8a331196 0x2ec317814c8177 0xc2431480de8183 0x282c4518fd719b6) (w 0x17d44e381472016 0x154c2e381f1126a 0x264088800713fa 0x2ec51983971196)) (q (w 0x25c060871b145a 0x243a05dc00f003e 0x28cc1cb80bb0436 0x7c4658099012e) (w 0x56417c815e812f 0x1f1c3b583d307b2 0x7c04b8a348133 0xea48388040812f))) (q (q (w 0x1b1c367871b0e16 0x13b478b800f0a62 0x31a4237842d002a 0x171c57085f30be2) (w 0x13b4185404183f6 0x2ee38b89550be6 0x59406882890555 0x2c4764805b01ca)) (q (w 0xc34457806a8183 0x30483c40c785d6 0x243c05880c700b6 0x88c50b40c19466) (w 0x1f1c36c8abf1242 0xf0c06088a31d02 0x17141858a3509da 0x28cc1cb8041121e)))) (q (q (q (w 0x2632060c1fb0176 0x17c427184ed1daa 0x194a060c1fb0182 0x5a40b5808504e2) (w 0x28d41e18b6b01f6 0x3041cb890f03f6 0x1040fd80bb1466 0x154c00389fd012e)) (q (w 0x106421f4085803e 0x1bc6458069138e 0x143c59081a702d2 0x289c83b87c901f6) (w 0x28d448783c303f6 0x276c18580b10082 0x154c1b3871b1d32 0xbf404b800713fa))) (q (q (w 0x31e00f8085145a 0xa34149831300b5 0x73407990751dfa 0x7ec06383890392) (w 0x2142a980970082 0xc2c05885c11fae 0x31e00f800713fa 0x7ec06380931029)) (q (w 0x7c04b800713fa 0xdd47ac90d28127 0x31e55f90770652 0x29c06fc6c71c5d) (w 0x53c50580eb0cfa 0x42341ed8731179a 0x31c1c483930716 0x276c29e81d700a6)))))) (q (q (q (q (w 0x149c3778e990f6a 0x54c0ca89ab1442 0x1f1c1858bc108da 0x2cc43bf86910d26) (w 0x13443458a170f92 0x228c74087c50602 0x10448783c30126 0x2145168553012e)) (q (w 0x1c4fe8a350b46 0x17c04d40c7803e 0x26640b485fb0c42 0x24d407d8a0b138e) (w 0x28cc38d806b1c6e 0x1a243458a17018e 0xf0c2d181fb09a2 0x243c1858bc1146a))) (q (q (w 0x1c4fe80970082 0x24c45183010aa6 0x1ae00f8085145a 0x24e0a982510a5d) (w 0x7ec1858bc100d6 0x1c4fe80970082 0x3f5a035c01f0aa6 0x34cc27e409b9daa)) (q (w 0x285c1098bc1083e 0x1f2c52d88570412 0x26c4518e810f8a 0x26ac1e1871b0dde) (w 0x28b4020890f032a 0x1ac2f985f1010a 0x7c4fe809703f6 0x7c51a8553000e)))) (q (q (q (w 0x94465e809280d7 0x7ec035808582a6 0x7c04b800713fa 0x24e64088d880d7) (w 0x4241ca85c71291 0x276a04bc8f11196 0x1c4fe8571066e 0x26e00f806b11e2)) (q (w 0x1a9c0c6857f0029 0x26c18240c78e2e 0x232c08480c71466 0x27f4035809711e2) (w 0x26e2a9801f000e 0x271a072ce5913b5 0x17c44288fd7201a 0x258c64989c681d3))) (q (q (w 0x228c28587c90eda 0x14d423780e903ee 0x4241ca833713b6 0x251404b88f11196) (w 0x23c44658109072a 0x154c00389fd00d6 0x28d400f809b145a 0x1aa4069409b803e)) (q (w 0xaec56c80670dd2 0x276c13082651e5e 0x179c2e085c50e2e 0x31c18586770176) (w 0xd3801e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(2,1531274456545304595),(3,968339897092644917),(4,5192923329040899346388852876771412),(7,163),(8,119860593524789),(9,136901546893353),(10,14631420108),(11,119860593524871),(12,139103322218702),(13,5132066196709519394160257404411945),(14,42041886280966991456639126626625822761),(15,1121514512769065013),(16,1139537160098857056),(17,5111783780758637952099025441947701),(18,1387137823630499845),(19,1531270604227944453),(20,2821383226240577126038810783559051873733746729),(21,10773348923201055662093),(23,37783396483988034987294751),(24,10268868660),(25,15504023604),(26,619039238394423437415582941318),(28,138548733771828),(29,75263749806794126671413301),(30,68726255099945),(31,2821365532222111227716827901162580808235917353),(32,74961702841850304323100825),(33,42041703699666476780890653022158463016),(35,11073994836),(37,4694644460956812871805582933534195902614585369),(39,732949363068277487221908832297),(40,136349643431960),(41,10551960982613777399815),(44,139104932864040),(45,7674638256168252833927),(48,126455045546025),(50,9335174021314072207519),(51,69823399142047373216219256),(53,968360239601262645),(55,905309847033118865),(56,18135842865286574613102597),(59,64987585124560023427915816),(64,9335137992516717682845),(65,7564070381167729320071),(66,7932820613957417893928),(69,1080944184649654312),(71,689131016530862120),(72,905311496569036933),(73,860291443281068085),(74,3579438403195531703970050954169145053478723604),(75,614086269791118155807496011829),(76,8437762201607201133997181297172500),(77,968357490822193205),(78,616562149759008483251184902184),(79,968354193227153461),(80,1026937826451808308),(83,8855477605106101403780),(84,1551071084913281855712251442531542907739046444643666690073),(90,71334740861516989435453573),(91,41210530509533317509903960959219826808),(92,548888),(93,626472622171562600512659652728),(94,1139532215585316948),(95,42041886283444080461029477619698958389),(96,41210956487186388643897219422762737705),(98,2951807851951399550984),(99,9335137992517187502295),(102,633898146676437116465285030041),(103,549707644132965457774102315142),(105,42041866001034779225290414612007551060),(106,1441220602986995729),(107,64987585124560023428177973),(109,1139548160517439581),(110,4169419053360532922393),(111,9335115474518312190109),(114,11364311358668957720605),(118,2693463348083779903508),(119,4612231007314318475317),(122,74961518351890469444583448),(123,1121520010595663912),(126,4237642504136405632161615868210908651648827436),(130,1121514515252584593),(131,3300891422582621401605587349706196567959076868),(133,3726548580652896559124),(139,9187446908949172830224),(140,68916630976878448095764628),(141,64987621626221807515541529),(143,101165338615860),(145,86321663205428),(146,5050884556952735601300378048774165),(147,117107988783156),(149,86321931657268),(151,84122639835188),(153,117108257234996),(154,86321663090740),(155,42041500865665409272167633937939595317),(156,117108525670452),(157,117107988668468),(158,136905372737689),(159,846777896961876020),(160,12706374327609513618145153725793244009481118845899930958471208),(161,7822122130718134927413),(170,153825244086824922074707079235743194013721),(171,125732454681519734900826153),(173,344407132413693974924411442464817336983593),(176,9335020892328060756020),(179,9445872506201548628125),(184,572025878327058461),(185,69219305176161721517645959),(187,15384863813639971528733),(188,3166850113202627131669033295454389267786342420),(189,2821381867769666858300039167507029256013783093),(190,117656267980886),(191,572010483016966175),(192,8458160992990821851599101795672105),(195,76473413541208803838730374),(196,945858736622305427),(197,1013427027905290373),(198,1153060607929049303),(200,139104932995225),(201,63776814436900834930475153),(203,344407132433973907136753674320857550348341),(205,117108995465268),(207,136354877923448),(208,270238519308484625),(211,626459623230327427493937692812),(212,8855405539813737365657),(213,37783101155903134801010710),(215,76473450389646657709121681),(216,1080981019094589574),(217,626470505961059945455249776797),(220,981901830580838533),(221,4685909894469320433684),(222,66800826099900788803485832),(223,4612122896730717134873),(225,72544072541028086879649945),(226,72542965488657644033048722),(227,34156213070655594344685585),(229,544759510679549850211432243333),(232,41210428966243100691753169309418299433),(233,9335083920729994043432),(234,2821381865111109442285863809018883992998715412),(237,1121514515453943961),(239,11363757328497979400217),(240,125908377215129),(241,8892299031258013606033),(245,64987621554154867628777497),(249,77380587570814084632010909),(257,25579100035158570735410387681700610079344738869288),(258,136903425990740),(259,9445818456958974550161),(261,348491185451052776250480853790731445338153),(262,896314743211597958),(263,2821381867769565433869902056682599522818465912),(264,12706374316384267493386806189774439825897332862224328193941524),(265,1080990919061856388),(267,2821383228732981042580778536892482549453594677),(273,1117025214242160740),(275,10773348923201055662084),(276,711636914335367193),(277,139099831173160),(278,95118829854760),(280,90718635196456),(281,1031425479670136872),(282,95118829854772),(283,435582533303409925842277213869775713116201),(284,68010194889077214766309509),(285,774709854475821097),(286,20605488368700845761169915327300517916),(287,1026915284114505769),(288,123709756727509),(289,314470925933356883128531533872),(291,923348437818286213),(293,123709488218316),(294,49187399152270641101922636954354393124),(295,11745419304),(297,15503515688),(302,1035923583015108649),(303,1116994422614433833),(304,123709488275657),(305,207993875794555024665588318212),(306,1139534415213011092),(307,118211392823431),(308,8782597827190121208877708891799558),(311,118207298977924),(313,101165808427048),(314,14362329209),(315,9445818456958974992544),(316,6789194543930004275240),(317,14906410433264648798261),(318,8412152194057900466201),(320,3726625148992582000660),(322,120960574963781),(323,38085074311363110877102110),(327,14093967481),(328,136905372737720),(331,9335020892325443321976),(332,66526628192276),(334,238047824551956),(336,38387564200849228897525801),(337,75264118741644814335131678),(338,1117025207262838824),(339,435610613549096643650375297296190088036358),(340,1080950232232017972),(341,623988277066311086771828523061),(342,76472860120872193237770402),(344,4685927890723740713001),(346,127008023060627),(347,1261054627659587589),(348,136355616063528),(350,1261048030455603207),(352,933471777132041410500056391705),(353,131949919142000),(358,8117535783463834329221),(362,8993669139),(364,126458199482470),(365,1441220607818932253),(369,1265567026333163540),(376,435579043897361968613270922093486078681105),(383,9150616501986083668020),(385,97318524297256),(388,97318390079528),(389,9150598493086072537208),(392,8486254462465070981161),(393,1080961229026328617),(394,1080968925808935056),(395,1466420),(397,16711860310),(400,138546787024920),(403,2287666510257906286612),(406,1387137824704372755),(407,238047824420889),(408,1139534415615606868),(409,959379983817744517),(410,7637744768020833730696),(411,123709488275615),(412,103916265185332),(413,1153045213423575185),(414,5050872177554409233255424882253921),(415,2535578531065224425210870703341584),(416,846777896961998900),(417,828760198978109492),(418,846774597487591476),(419,846777896022474804),(420,9150553449937603911800),(421,876630),(427,12415565864),(428,12416393268),(429,16711622708),(430,12416393256),(431,16711622696),(433,720660062817124392),(434,1771072098453726347272),(435,77380107905922524633079953),(436,136901614051368),(437,7464738912279247193402483138699281),(438,1771072098453726330888),(439,1135044011401945128),(440,139104932995256),(443,1121482629146902673),(444,9445872500154502996125),(445,2150158270771006118226982751887364),(446,229253879308365),(449,76473708644076886600949880),(450,187470759501844),(451,68726725001276),(456,13023640033210224779272),(461,309521583738535044184199733279),(465,279256163923689480),(466,828748653367820433),(468,1139514621251829917),(470,9150148076490566574111),(471,139100905775156),(474,138551150108725),(475,1139537164662710374),(482,9335169515514951745656),(483,105014904504479),(486,176477790969924),(490,228702579818544),(494,279804675418570056375554252825),(495,252565763055637102942576877574),(497,131957436178623),(498,950348591616016516),(499,138555177050236),(501,1531277205324800073),(508,959350843269857414),(509,101165741277236),(510,1139542661952815261),(512,9335083938325132976273),(513,53174799168554637821224831493932834841),(515,76171476761276279192625172),(518,1031444175261311109),(519,1031442526463230085),(523,1026937276964839556),(525,1139542661952872654),(526,8523409191831168762060),(527,127008694264015),(528,99136086636484343516962823),(529,72544072541014889048604785),(534,123709689569481),(536,1135023664799686749),(542,1153060608667312316),(544,4685981954811332206623),(545,25994524856627063637032964),(546,584374197506527094928519217292),(547,169334790922293),(549,8449568153646620778548),(553,34155733486817281222803473),(555,109959283499049),(558,15053020595190753755202),(559,626470204172367430310606119057),(561,16712081448),(563,1008927826794635420),(564,1697912588882845737),(565,123709488226502),(567,15101288663),(577,136354811420792),(578,1085491219885859022),(580,9187446939738652795017),(581,1040415635757121576),(584,9335178524913900683425),(585,1139547605190885472),(588,99135643833551885590626312),(589,6490650879656382500862965567242244),(594,1860056472475123774),(598,136902620471368),(599,14698602655),(601,9187564039927376830671),(605,77380587521265688409940052),(614,5679337158002905140103077129609241),(616,572017632124321840),(621,8043748802220925706402),(623,1031442526463664180),(626,8302025743298712567953),(628,16711745608),(629,15436677192),(631,16107044967),(640,64987510873690425371467801),(641,75264081839173107161432116),(644,9798992004),(645,175929444237329),(649,12544200348021551439909),(651,4612100396326914007069),(657,20106865610995302776446744633031049220),(660,16108011632),(663,7932928701998010933380),(672,3394583752915957235720),(673,235308172845097),(675,10469826588),(676,1008924527857025182),(677,175934544945193),(687,20771337599837721755763337266649415684),(698,72544072523012588657066150),(701,279245718563242001),(703,9445818456959310553295),(705,9445872508401713111253),(706,1080985420899664029),(707,16712073328),(711,1657456617690325089),(722,15436283928),(724,66498484090637877402304657),(725,1585320401457242185),(727,126454038781976),(732,69521167673658756302053524),(734,2150173131189928875084353894891550),(737,136903425425432),(743,76171182027723709994508341),(745,126039224589476452859871317),(757,1950127361685168153),(758,136899399245848),(763,69521167687169557197430824),(768,16912449657),(769,136905304825968),(771,562996686222499865),(772,136903425777748),(775,3579082721601572380689),(778,34155954870281757134102548),(781,1013428127953821748),(782,1261048030589820948),(786,896305396557455412),(788,15504023592),(789,8449599697538059485390),(791,16175128616),(792,9335137992516717682876),(793,8449599697538193727694),(794,15503794216),(797,16175112232),(799,16711983144),(801,38085258954455229361668140),(803,16711753768),(804,1117024664420122665),(805,1080990369708572713),(806,9060122664),(811,126457260597391),(812,34155733486834873408847880),(813,126459139055716),(814,13134644792563807461417),(817,76473413559224851750363342),(820,125908443381812),(822,563005484932898857),(823,13429788193594314162220),(824,13429788191944442740780),(825,8486470664937690087608),(828,9335137992513898651700),(829,3568538506166218326058950428907607129158000660),(832,72846562295392469364818062),(834,118211393167519),(835,7933032307332046069895),(844,4685896376522069377071),(845,519972560421519405021911862392804667146284),(846,111225861386503995550933033),(850,7674624745369370665000),(851,1139543211977195725),(852,131407076245678),(854,828750302635237416),(855,1121514519010517044),(856,1753209),(861,262466260059102798556430442500),(863,11806479219254102499369),(885,138555176222816),(886,16711663668),(889,126457260007496),(892,169328750534676),(893,14020088505352818434077),(895,1139536614907371733),(910,29319919527911915526496276),(913,1751936540138848260),(914,3726571094801937276948),(915,11807303344999421419545),(916,1787965337157812228),(917,68725651185684),(918,1751958533056086060),(919,1823994134176776196),(920,3318039),(922,828757449729155124),(923,229252201357332),(924,4612140932572992053308),(925,563000536660877337),(926,3547445),(927,12751937588),(928,3318025),(929,107602810561788808515723305),(930,9445854494003203473561),(931,127008023158985),(932,103366442385460),(933,3350797),(934,563003286043926557),(935,68916815457832183499653268),(936,136901815468084),(937,9335169515514481582200),(939,851275997957562420),(940,3547409),(942,10920927381589449711621),(943,136900204724276),(944,9445746393866707402911),(945,6490685544094578573011241157541941),(946,557138005042184789482498416793),(947,1153060608666992819),(950,3449113),(952,3514649),(953,3547417),(954,69521425950594337068081193),(955,122408425186410819356295234),(956,1008928926910234782),(957,3514653),(958,3547421),(959,3383583),(961,16913318012),(962,3252517),(964,959367885968416808),(966,3252519),(967,572025879401029680),(971,1139514621251829812),(972,3481897),(974,3547433),(975,1769972931565568044),(976,74961702540072293032140849),(977,1783483730447679532),(978,4612194984564613259293),(979,1819512527466643500),(981,12349243444),(982,12349464628),(985,1040453574143000708),(987,119688342092277903713206338),(988,194065480204296),(991,108312969494662),(992,17181909044),(993,572025878662783007),(999,3547457),(1000,279245718563225617),(1001,2150116177182228783602249391816713),(1003,968361341596369043),(1005,34088417468436),(1006,968361341596360756),(1007,86321931624581),(1009,563012082606612509),(1011,279807093602250689957939453977),(1012,3481929),(1013,3514697),(1015,14942340130748496445506),(1016,328796860410282001),(1018,175930384293947),(1019,1819512527466668073),(1020,9335174030109158121524),(1021,2271892347914856037619194541916176),(1026,2693503890926592098321),(1027,229254349103124),(1028,1031425481348718644),(1029,1040449724912705576),(1030,1035946126091026566),(1032,3514721),(1033,968391031362986036),(1034,87971198992424),(1036,168797668190788820784223236571619326476292),(1037,64987621946021917253320836),(1041,16711942240),(1042,1121513416210751540),(1046,1153060607525888052),(1047,1013398437380734992),(1049,3416421),(1050,3449189),(1051,37782658488106155097006109),(1052,122416283436329225825755142),(1054,1139528917520195732),(1056,707149264137011326),(1058,563016478035976240),(1061,1085469776657268881),(1063,113945427940274350594629663),(1064,68010194902618253036880031),(1067,3481969),(1074,77380587498725151291490356),(1075,762642399272778219490095046676),(1080,382840056744116253),(1081,828750302635253812),(1084,20106865611001045653804348026692771860),(1087,8301863579623105798196),(1088,66497856856305024539598900),(1091,1153060607123234868),(1092,954848892909838389),(1094,4169401060404648001544),(1095,11745304628),(1096,71947041400352655986627024470765936658),(1099,125904350126132),(1100,103915594154037),(1101,1139479978447175704),(1108,9335183005970116919348),(1110,229256563695645),(1112,139098758258740),(1115,572010482547023901),(1118,76473450434668909953187892),(1122,508962286787174429),(1123,2454451368529958358928893877100564),(1126,1139543211977056444),(1129,1878069770868924493),(1131,8855121764102300934165),(1133,9445872508950931791924),(1134,77380587593326032367927348),(1135,10331005431023449350152),(1137,532374667869707735173251375129),(1141,1139537709519003701),(1142,2431073904870263988886923507941674731149860904),(1147,136903627702419),(1148,446488851361889244125355808216026146676809),(1150,382843353399721992),(1153,8449599695888791609477),(1157,1261054628464893974),(1163,130870684414141358951178265),(1164,68727060791341),(1165,12349390900),(1167,3726625148993387438105),(1168,1387164214594281513),(1169,64079857562056183929430069),(1170,954848891366023261),(1171,54504352009753514187713982967000145928),(1172,46196027622608639522112334557918339078),(1175,8486331034106043039897),(1177,508939746798805012),(1178,633900261816934025358023565432),(1179,1585336894333091871),(1181,1333121018059104264),(1182,4685981958111477760031),(1183,84633957858870501090467860),(1186,74959230559257428450779156),(1191,16644882552),(1192,968354193227153432),(1194,5192923331156999191128259740041336),(1196,905311496300560519),(1197,14362337366),(1198,14362280022),(1200,53171695959886790715772456505453125661),(1201,10330559527381406785553),(1202,117108659953811),(1203,1697925784700100633),(1208,1878056573977665577),(1209,9335137992517187502281),(1212,119998431797099967476572166),(1222,1117012568181407864),(1225,10920936384940078211079),(1226,46732801343517),(1230,4612194980714175078429),(1232,3394583748519789797396),(1236,1067465825119158408),(1238,1116972980930379896),(1240,8120680508),(1242,116556286296088),(1244,567044548113797287115416862822),(1249,30527590793275403088855048),(1259,13135667103081882558537),(1267,15436333086),(1268,56494056015493839417948360825565659140),(1269,16711352344),(1271,10201530392),(1276,13577375657530682368048),(1282,572025878327296031),(1316,4169450604948820926500),(1318,3416445),(1322,1026930674659663941),(1323,1126026365982359730),(1325,3383679),(1327,123709488226505),(1331,169328347684889),(1333,1013398437113085968),(1334,176475173322772),(1337,3416405),(1338,4169419077552741883933),(1340,139104932864153),(1344,127008023134409),(1346,123709488251039),(1349,122060220735623),(1350,9445746397711977652305),(1362,7933005284632488460420),(1363,120960709206164),(1366,16644751480),(1369,1139527817807241364),(1375,3416373),(1377,9445872508949925167261),(1378,113260906021007),(1379,2793781),(1380,3726656680787848798228),(1382,118211594494087),(1385,20737130544),(1389,725163659088871452),(1391,572017632325533727),(1392,123709488152735),(1393,14161477798),(1397,14899929301),(1398,209460992057364),(1401,169882935853116),(1402,4612100382582011887636),(1404,4169419057209629024276),(1406,176475643224084),(1407,905311496300560529),(1408,127008023158919),(1409,136901613223960),(1411,3121473),(1412,68725651259452),(1415,4612122919273994256444),(1418,572025877857296413),(1421,66498779337604652276875317),(1423,175930383663135),(1424,3449161),(1432,3449129),(1436,229256563753020),(1439,563003285909930044),(1442,208915598639157),(1443,1139531116677685405),(1447,1603336997244936233),(1448,229254349103172),(1450,69823768085953089964859545),(1456,1589824000480419869),(1457,4612172460519632535612),(1459,563003285439946777),(1461,34088887427092),(1462,1531274456545533977),(1463,1585329197751697481),(1464,563003286044246076),(1467,3579082725447514112020),(1473,37783101282028116576018457),(1476,67101803230257777208451229),(1480,12101392913613734617113),(1483,1878069771674361916),(1486,99136086609449551411879961),(1487,1387155418031357977),(1491,15385039467768931754009),(1492,436900847076155412),(1493,436899747094724628),(1494,12101573072442572193860),(1495,4169401060405453332500),(1498,4169450602750603296816),(1500,34155881083315910609543238),(1504,8301958157964865118341),(1509,13577366650333441073200),(1510,10920981453922841731110),(1511,154487558414356),(1516,14899929235),(1522,3579082725447514095624),(1527,414377896640151560),(1531,572025879400980511),(1532,1585320401457291293),(1534,563012082002788393),(1536,2629913),(1547,7379368705414207340568),(1550,4612194978517769330748),(1553,10920927384338228887560),(1555,62870636653085369849487502),(1560,14362329191),(1562,89464237222577360865640473),(1568,15436791934),(1570,235299515310100),(1571,136901614051380),(1577,3579082728199984422941),(1579,68725181423645),(1580,4612194980715517476881),(1582,1711436585461653596),(1584,414377898989232148),(1585,175925887311889),(1588,8302025743298712887456),(1590,175930249445405),(1591,4612194980716792684617),(1596,113260906135695),(1597,2693440830086247030804),(1598,10920801280799883444249),(1600,12819210398),(1604,123709756727494),(1605,14430027923),(1607,2302073),(1609,9150553444994096554104),(1610,109413756452999),(1613,172884213875458018691234231915361341915180),(1616,828754151395762311),(1618,9335020892328396341407),(1621,9445746393866908729503),(1622,9445818456958974943392),(1629,3481957),(1630,101165808427141),(1632,12349489215),(1633,8707854109071897624645),(1644,1080943083862237225),(1645,8191129076934062088337),(1646,74961555258889419034435704),(1648,208915598581789),(1655,101167016493119),(1657,7785431311701242953865),(1664,175934209933372),(1665,954848893111279751),(1670,1878069769794920477),(1673,8120680496),(1674,1135033560404377661),(1676,981889732597473426),(1678,1585336894333083677),(1683,14430027871),(1689,127008492937417),(1690,102762421323924269040902169),(1691,12101573072442572177416),(1694,968389382498754719),(1695,1265562078530797588),(1696,3394583752915957219336),(1700,123160269267102),(1701,77380587498732848208527522),(1702,2150190453584585897409895756611588),(1703,14228070484),(1705,851249056633888809),(1707,14227923028),(1711,1139540462862303411),(1712,626470203840285498541820240044),(1713,16846086342),(1714,1261030437598470149),(1716,15436775508),(1717,1603343596529229865),(1718,175929444237353),(1727,25994340227052891329839108),(1736,1585320401255964703),(1738,1261054626988498963),(1740,279249567927812104),(1745,16644751446),(1747,12987079838376689000521),(1750,9150589481488032718968),(1751,76473708644076886600966264),(1754,8120664112),(1756,99135643833552435346219033),(1758,67103315809226976193020038),(1761,1585329197751640141),(1762,139104932864184),(1765,1261048030589820950),(1766,7932996253789706584092),(1771,118211795296391),(1776,12101519022649973981192),(1780,122060220457095),(1781,1819524075560099884),(1787,4612194980716792545333),(1788,544997683829129289),(1791,436900846605934612),(1792,314468810091802611547632033836),(1793,118210789048486),(1796,508966138031079441),(1797,14647012049144898576388),(1800,138552827412601),(1802,4169459609949858037808),(1809,14430150854),(1815,9335178530961348853917),(1819,563012082606710825),(1820,120960574963845),(1821,3394583752915957235732),(1822,131951194325124),(1823,1333105624627838993),(1824,4464440867097980248089),(1825,16107118704),(1827,76473413523137769741950997),(1832,68725181497373),(1834,8302025743298712903840),(1835,549711270947254738864305225870),(1836,169330495365149),(1838,1603336997177827369),(1841,10201538584),(1844,1261030437329993745),(1845,8117414157133615931525),(1849,14430126287),(1853,117112082899092),(1854,1013429776952729726),(1856,175926021529617),(1861,1040455223679312073),(1867,1139527817807241369),(1868,1139528917520195737),(1870,16846143703),(1872,8302034745000006516893),(1876,123709488226439),(1884,1657386792661884945),(1889,1711436585126035509),(1890,990910129816969369),(1895,1585320401322975249),(1897,11946737727),(1898,14899962071),(1900,991299),(1901,2031683),(1904,12349390995),(1905,1134976381840236629),(1906,1013411081765462164),(1909,193520556818509),(1912,175930383761439),(1917,17181909145),(1918,9150292209824074612856),(1920,15436071033),(1921,1884281),(1923,954848886466486293),(1925,8191322730618124664967),(1929,1585320400316342301),(1931,1067476821644779680),(1932,990909029500002437),(1937,1040453574143393927),(1941,1139534415213011140),(1943,1139534415213011077),(1949,13134536690777708732457),(1951,1878056576125411401),(1958,15975119085003753037832),(1960,68916889244808478203641988),(1965,10920981420936351916049),(1971,11363649242107258052628),(1977,1387137825308483604),(1980,208924121587765),(1981,119688268305299409180672066),(1982,9335047906772287815708),(1983,1387177408666705956),(1985,725163654659670032),(1993,1819512527668027438),(2005,8486484173537817460935),(2012,15089819494548301324294),(2014,1657394489444892719),(2017,9150287705672744869909),(2022,62569327476838052316414088),(2026,9150598491985956544632),(2027,9150598490336890331256),(2029,9335137992517052792977),(2035,131956831289431),(2036,1013431426018943123),(2039,1657386792527716400),(2046,7342632901535245418628),(2047,187472437223453),(2048,53332018634781),(2050,2535563671855448907461402672087084),(2051,1585329197751697425),(2053,4169292956418183430161),(2057,126454441107486),(2058,229253879078941),(2060,1884247),(2061,175929444253713),(2062,9335169517714511872120),(2067,702630816807034901),(2069,3726625148993387438100),(2070,1121482075967914012),(2072,12101501001654058950673),(2080,1878056573507805204),(2082,16845881510),(2083,1139540462795194525),(2092,136899936329864),(2093,15975389330119258873894),(2095,136899936329876),(2099,9445872506202152952006),(2104,127005539819679),(2107,279256165802967060),(2110,8486204891529061244949),(2111,8412417914134711410709),(2116,139102516387987),(2125,1445711009280237588),(2128,66522131365896),(2129,544975689837912084),(2133,1157564208629399648),(2138,9150485859658302169097),(2141,1139534415614607388),(2142,1819512527667970077),(2150,544997683829112905),(2156,76472970819349935096955080),(2160,120960977641668),(2161,175930383654953),(2167,10330361342607443001361),(2168,1603336997580382213),(2169,118207835963539),(2170,3726481016211514793992),(2176,77380587588818580288208924),(2177,66528037273641),(2179,126458870620256),(2182,1261037035473543173),(2183,175924880678941),(2185,13422764104),(2191,175926021627933),(2195,127006345150599),(2197,15033376864),(2202,15033229408),(2203,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751260 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c193821d0445 0x21c2074c8a305f6 0x18bc35486c305d6 0x45407440f38cee) (w 0xf0c44c80d301e6 0x179c4878677119a 0x17142e3830b03fe 0xe5406380bb0e2e)) (q (w 0x7fc35640bb91e2 0x243c1e187da81a7 0x9944ed40e98b8e 0x61a079c0fb022a) (w 0x2ec4ed84ff0692 0x215c3488eb8828f 0x35b457c87cb012a 0x271c3b288a306ba))) (q (q (w 0x214463484bf1fae 0x3c4d581f50be2 0x28b42378395128a 0x51c2ae856f0a6a) (w 0x1bbc05d80f301d2 0x26c03588f10aa6 0x256003801f13fa 0x14c38884a90abd)) (q (w 0x1f143bf8a5b03b2 0x447c08181130332 0x171c48783c316d6 0x288400389fd0b46) (w 0x15cc04d8153072a 0x1ac47880951466 0x15c44ed8aeb003e 0x1ac47880951466)))) (q (q (q (w 0x1e841ea4007803e 0x26e40338a0b172e 0x62c1e186d9142e 0x17042e3830b121e) (w 0x28b427f83950b8a 0x7c0038a3480a7 0x7e77189de800f 0x2a9c71c8747026d)) (q (w 0x1714319406b89fe 0x1fa449340958b82 0x1a4c64d409b8f32 0x40e60e89c681e7) (w 0x282c3308aed0df5 0x42400381030906 0x13545f241038742 0x44e4e388a3216a))) (q (q (w 0xb2c1b980f10fa5 0x68c1ec8b7702be 0xe5408483d30e4e 0xc0c1d48d4a826f) (w 0x10c66d85cd11da 0x3c0f78599168e 0x10c5a28a328087 0x1cbc0758145121e)) (q (w 0x26ac510827b0e42 0x209c52688310f9e 0x27f451689c716de 0x1340398a35000e) (w 0x23c40898b7702be 0x1dcc39e877d026e 0x134c5b788310f9e 0x26ac4fe89c7145a))))) (q (q (q (q (w 0x2232021c0071442 0x3ae036815d00ae 0x3ac397827b1469 0x1dcc021810d01fe) (w 0x28b45b788310f9e 0x28844d589fd138e 0x2db44ed4043800e 0x2dbc4138a730086)) (q (w 0x27f45168007138e 0x36bc0818a328087 0x22dc51a40eb9196 0x3ae51680eb121e) (w 0x42407589a113b5 0x3ae4658007072a 0x20442ed87631469 0x21f443d84cf0f9e))) (q (q (w 0xe5c3308ec316c6 0xe0c2418a331416 0x28b44d58a21000e 0x1ddc2ed410393fa) (w 0x1f34418827b1b86 0x401a089c7710ee6 0x1403e8a73104e 0x1d0439881510006)) (q (w 0x9c4f44003809a 0xc13d87c714e6 0x44c0af890b009a 0xe08881bb0222) (w 0x370c2f08d9102a9 0x276c0018a34800b 0x10ec07588f10206 0x1c2938a2d0086)))) (q (q (q (w 0x27f446589ab1442 0x176c7898e008007 0x1f34418872707a6 0x1dac3b88773157e) (w 0xae40014027872a 0x28cc2d1874c8007 0x22dc4878daf15d6 0x31844ed4043946a)) (q (w 0x4241ca80070086 0x1f60dd890e8087 0x271c075c07b0cb1 0x1ac739841a8207) (w 0x120c505899d1466 0x1c47881090206 0x28b400189fd1196 0x38dc519406b89fe))) (q (q (w 0x28b424183831416 0x1ec1c88b6e8227 0x40e17e89c70206 0x28b4081811300d5) (w 0x1c46589fd0006 0xe5406e83dc80d7 0x2bc17383128227 0x12f47e681e901ce)) (q (w 0x36b426d80c909c2 0x39e00781ef131a 0x5362008ac91415 0x1a40a68b4701cd) (w 0x228c0818bcf02be 0x44c478811108a6 0x28cc0018007145a 0x232c03589db16ce)))))) (q (q (q (q (q (w 0x1cf433d40e793fa 0x1441887cf0ee6 0x276c08880e7121e 0x28840038a2d00d6) (w 0xc4fe88cb1356 0x57c0138a34800b 0x288400389c700f6 0x4244fe80031356)) (q (w 0x36bc48740279196 0x9c4fe8a35116e 0x2bcc0ef406b91e2 0x8740358a330742) (w 0x23c401384831416 0x9e00188cb000e 0x2b3469e83330a11 0x28d2035c4ff12ca))) (q (q (w 0x20c42f084c1046e 0x57c3b887730f9a 0x1c4e3807b0e3a 0x28ca073c9ab1442) (w 0x1ac48787c30706 0x27f446580e7146a 0x24da073c0270006 0x369c11b41038f72)) (q (w 0x1f2441485db0bc2 0x166451a89650096 0x271c4d58a21000e 0x1f3c11b404b839e) (w 0x2cfc5b8887d0982 0x28d40a6c3970dee 0x2884003804b1466 0x9a2025c9c71356)))) (q (q (q (w 0x24dc08188310292 0x12c4878a350207 0x288400389c700f6 0x1f0c487404b9356) (w 0x2acc51a8a3300d6 0x39c07d80ff0096 0x27f446584ff004e 0x2f3c49f40278006)) (q (w 0x10c073c1110097 0x276c4fe8003000e 0x83a021c8cb004e 0x6bc0a7c1e30ea6) (w 0x201a0a8c1a11146 0x228a0aac111000e 0xe243b58e69029e 0x28cc00380e702a2))) (q (q (w 0x1f40aa811116ce 0x44402188f1146a 0x1c002802713b6 0xe00189fd1196) (w 0x14dc367806106a9 0x11bc4c640058cae 0x297c125402794be 0x18600783a88087)) (q (w 0x1e5a03ec00f0ead 0x3c1f240e7801e 0x54600784da829f 0x22a20aac00f0f65) (w 0x3c5aa416b801e 0x61600783c68307 0x336a0c5c00f1711 0x3c4324199801e))))) (q (q (q (q (w 0x6de00788dc8343 0x3ff20ddc00f19e5 0x3c42541c1801e 0x75e00786248393) (w 0x64a0ecc00f1949 0x3c1564193801e 0x79e007844483bf 0x206a104c00f1549)) (q (w 0x3c0cb420b801e 0xcac5638838801f 0x28d440387c704f6 0x201c3b5815f00da) (w 0x288400386ff13b6 0x28b44e380031356 0x23c41ca88cb0212 0x1e140158af4832f))) (q (q (w 0xf4c17983730f46 0x1f1c0d181a518da 0x311439b89190ef6 0x1c2ff81971466) (w 0x232c0848a2d1442 0x14c2015c8f1072a 0x276c04bc4ff012e 0xe1469a41978006)) (q (w 0x4244e38007032e 0x282c47883951196 0x254298402b8056 0xc2c989db09fe) (w 0x74c2e38198841f 0x402c04c88a3121e 0x26ac5108007100e 0x26646581110006)))) (q (q (q (w 0x50434581c71145 0x232c2e380a9142e 0xc0158593138e 0x29b2054ca2d0a1a) (w 0x1cbc3c3827b044e 0x57c6ca806d00e6 0x243c5e783930222 0x288400380990152)) (q (w 0x4442ff8a2d1356 0x271c015820f1196 0x29c4a74099946a 0xc27f8f2f2112) (w 0x514039849a8283 0x38ec6a087cf0292 0x1464487880f0786 0x276c08883ef0152))) (q (q (w 0x26ac51080070282 0xac51689c71196 0x26651a80991416 0x2c6a054c73b13b5) (w 0x163427f8397000e 0x28cc0e3c0a90006 0x232c003802b0132 0x243a04cc63b0057)) (q (w 0x34d20e9ca05066e 0x65c46589c71ffe 0x1c47880991416 0xfbc69f8202832f) (w 0x1c04089db0222 0x28d2101c0031196 0xe5c001800703a6 0x282c1018a330152))))))) (q (q (q (q (q (q (w 0x1c01581970132 0x276a015c9c71196 0x25c001404b8096 0x1c47881090096) (w 0x842025c8cb0056 0x232c1078a350222 0xbf4001804b0b26 0x276a04bc02b145a)) (q (w 0x25c505891f0282 0x12c01589c71196 0x276c0bd8a348057 0xc2c9802b0102) (w 0x1c0e3402b8096 0xac519804b1196 0xb423d86ba8057 0xf4c0d181a506e6))) (q (q (w 0xc0417987c70ef6 0x265428b8d0d188a 0xe545108a2d1232 0x18d40cf402d9466) (w 0x28ca025ca350056 0x40543e340978e56 0x28b41ca804b1ada 0xac13089db11e2)) (q (w 0xac31c80998006 0x3c487780a48153 0x20fc42387230e96 0xfd41fb82af0cde) (w 0x285c5a789930c0a 0x1aac08889ab0c5a 0x1dec0d181a5043a 0x1ec43cc8cbb0ee2)))) (q (q (q (w 0x2a45058f670f5e 0x276c08880070dde 0x232c001802b04c2 0x26447883950096) (w 0x276c30388ca8133 0x23c4001802b04c2 0xaa04cc0991466 0x44420340a58906)) (q (w 0xc015826113b6 0x2a6516804b1196 0x754487909b163d 0x164c0528a0b146a) (w 0x44451682fd0152 0xc015826113b6 0x12e04c804b1196 0x9844ed859302f5))) (q (q (w 0xac04c804b146a 0x276c08880970006 0x232c001802b04c2 0x106c3154003800e) (w 0xae27f8e73095e 0x12e3a78e3900cd 0x103a002c00503d1 0x1e244ed40678262)) (q (w 0x106421a8bb90a12 0x14dc1f18620812f 0xd4457186cd012e 0x94c5058ee106a6) (w 0xc003835d0c52 0x253c4e389fd145a 0x19c4628a0a812f 0x20442ee85a30426))))) (q (q (q (q (w 0xf6462987cd13b6 0x134c4a7809705fa 0x28b40018007138e 0x19e4fe88f1072a) (w 0x1f1c0f08abf01c9 0xe544628d6d1416 0xc033894f0c6a 0x9e2033ca2d11e2)) (q (w 0xc5421a816d041a 0xd4c1a88e03011e 0x94c0c180d31dc2 0xc4a7809986ba) (w 0x395c00240a580ce 0x195c5ec846f03ea 0x61c51940a98a6a 0xc5758b0100a6))) (q (q (w 0x19f4206886680a7 0x2be43e38a0b157e 0x14c410986cb07b2 0x28b417e839501d2) (w 0x454237841f002a 0x454016805313b6 0x28d4003805313b6 0x19c47880a5129e)) (q (w 0x13fc1e2804a805b 0x162c0a38a348097 0x8da029c50d0006 0x314c2ed8da70f8e) (w 0x19e08a8b61100e 0x2964a7862f0059 0x388c25784b10095 0x243c4ed8aeb0c46)))) (q (q (q (w 0x1c51a817f00ce 0x271c0168a211356 0x253c4fe88f1072a 0x532025c003014a) (w 0x271c51089ab000e 0x12c51989fd014a 0x2814519404b946a 0xcdc029890f146a)) (q (w 0x12c4788395000e 0x407434f80cc80a7 0xb438b8a350176 0x12e4a780030096) (w 0x14c4ed88370445 0x29447889c7005a 0x12e0258a33129e 0xb4025862d129d))) (q (q (w 0x16e42838192805b 0x209c7a688068097 0x1e417d8ecf1062 0x8244d4906680a7) (w 0x2443a9898d023a 0x7b43428b4702d2 0x171c7508026814b 0xae404b402783f6)) (q (w 0x3d47398584812f 0x66205dc4ff02a6 0x10bc2e6853702ce 0x33622f81f307fa) (w 0x385441586890135 0xbf426980791d9e 0x60422f8a0a80f3 0x166c058882703e6)))))) (q (q (q (q (q (w 0x5542d18dad0bb2 0x28b426980070fbe 0x253c05d89db03da 0x10f204dc003005a) (w 0x382403c83890cbe 0x28b404d88a30c1e 0x55203cc007129e 0x2c3c45185a30fbe)) (q (w 0x1e451983970c1e 0x1c05d89db0e42 0x134c4a7802d0006 0x19c203cc9fd145a) (w 0x1e2c41f8451009e 0xe4c3cf872d0c86 0x35b41dd83bf072e 0x20c43e7879d07ae))) (q (q (w 0x11042f08e15176a 0x243c027c2fd09a6 0x28840038a2d00f2 0x27f44e3894f0c26) (w 0x39cc66e4079812e 0x26e25784ff01ea 0xa05dc223129d 0x27f44e3809703a2)) (q (w 0x26e0a9809a812f 0x2ea069c623129d 0xc04d89db012e 0x28ca04dc079005a) (w 0xb40018e99075a 0x26e04d890f13fa 0x26c4ed80970445 0x3f5203cc079129e)))) (q (q (q (w 0x16347624097885e 0xc03c802d13b6 0x2160fd80848137 0x2ee016800300f2) (w 0x41dc053838901bd 0x1f1a06fc0fb023a 0xec41e8823b0ba6 0x19f406f803f0712)) (q (w 0x107c237898d1782 0x7ec0038a0b0bf6 0x2ec17e809b0a1a 0x253c51a83c3145a) (w 0xc2c98041121e 0x5a201fc02d00f2 0x3ec3ca826d00d2 0xfc10e902b1e7e))) (q (q (w 0xc01681fb000e 0xbf44e380790136 0x2b8201fca2d0176 0xb40018041012e) (w 0x2c1c35f4041929e 0x25e1cb83c30dee 0x28cc020890f146a 0x1e400380bb007e)) (q (w 0x1b3c2ba403f945a 0x3bf4053843504b6 0x107c7ea4041823a 0x1e401f80bb0182) (w 0xfe4a7802d0006 0x253c01f880b0005 0x2940dd8a8080f3 0x1e34126409b856a))))) (q (q (q (q (w 0x1a4c3e487a31662 0x5fc56f8b1f0726 0xac4519809b121e 0x1c84505821d1c6e) (w 0xb45108a350c4e 0x253c01f80030c26 0x27f403c8a2d05fa 0x26e1cb8bfc80f3)) (q (w 0x2f042468041034d 0x1c6c2c98e55131a 0x7ec49a8027056a 0x3a2c21681c3005a) (w 0xfc001894f00f2 0xe4a7803f0c5a 0x8da013c111175d 0x57c260802d9802))) (q (q (w 0x2d9c4e4403f8e3a 0x185417e83908083 0x274c4ec807996de 0x196450a40a580f6) (w 0x44403d8bee8177 0x274a052c001014a 0x2ea03cc07b00f2 0x1ec03c81110c2a)) (q (w 0x20445b740798b9e 0x28645018c5d10f6 0x147205dc001142a 0x13fc2cc8aeb067a) (w 0x267c3e7813711d2 0x1cf43be84d30ee6 0x284450a8b6f1062 0x18fc05d40c18002)))) (q (q (q (w 0x286c01389d30182 0x2eb205dc001142a 0x39cc20c841b050a 0x2dbc4148b211c46) (w 0x2ec0038d5709fe 0x1c01380070006 0x3ec7238aa6804f 0x2ec01384ee8183)) (q (w 0xc1b780070006 0x9e00180010b4a 0x21f4290873d088d 0x2ee6fb8ec307d2) (w 0x3aa06fc60913bd 0x37e08d80df0222 0x269c03d803f0a01 0x30451884ff143a))) (q (q (w 0x1e201fc0df014a 0x134c0f5803f0002 0x1c01385a50b0e 0xa013c0030002) (w 0x27d2013c02709d2 0x44d201fc00100b2 0xfc1af80799b8a 0x242201fc003004e)) (q (w 0x280c330833717ee 0x241a052c9f51436 0x198405d40c1866e 0x18fc05286d9141e) (w 0x29627f86eb0002 0xcdc3e78ef11219 0x28c41cb86f710fa 0x1c37580a513f6)))))))) (q (q (q (q (q (q (q (w 0x29601f80270006 0x277a05dc73b13a5 0x405d86d90e76 0x1c2d280bb8dd6) (w 0xc013803f0002 0x162400a403f814a 0x242204ac5c5012a 0x2baa04bca1b012e)) (q (w 0x208c2378095812a 0x2812052c003004e 0x29432540df872e 0x2960018001007e) (w 0xedc4e9811311d1 0xc00386d90002 0x23d42c9821681cb 0x3944ef811101da))) (q (q (w 0x4445f740e58006 0x17fc07289d901d3 0x208c03d80010c96 0x1c013803f014a) (w 0x9c00380bb0006 0x42d280a50006 0xc00084eb0006 0x35240498d60804f)) (q (w 0x77464a841b1902 0x2bac40a8e231ce6 0x13fc74b85f7101a 0x23dc047863f0002) (w 0xfe001802706d2 0x8140b680fb1755 0x134c47b808f06d2 0x14a40018027000e)))) (q (q (q (w 0xfe0018001007e 0x18fc01f871f0e89 0x489b8003004e 0x178c575403f8006) (w 0x23e1b486e5013a 0x274c50183ef1bed 0x277c52a8df6813b 0x14a404e86d9141e)) (q (w 0x1754375863f0002 0xfc04783691b8a 0x13a40138003000e 0x182c385403f8006) (w 0x106c364809321c2 0x325474b802b0cc6 0x388c739864b0e3e 0xd844068efb0ce6))) (q (q (w 0x23a2015c00109fe 0xd2c000804f0546 0x25e43db404f8a4e 0x204421085d907d6) (w 0x215442d8a731642 0x23e269869d10a6 0x14c047811711e9 0xd2c1028c53009e)) (q (w 0x2e429384d30056 0xae000913702a6 0x2b8465587611f55 0x164c0ad404f83ea) (w 0x7d40ed80a8811f 0x124c1f380970b8e 0x24ca049c5d50002 0x25e1cb81fb204e))))) (q (q (q (q (w 0x76c4918cbd1c79 0x283c04a8205012e 0xd8453c83e71c6e 0x11bc47b80930db2) (w 0xc013803f0056 0x22dc4864027800e 0x9c2c3402b91de 0x41447940278006)) (q (w 0x9c274403f914a 0x191c00140278006 0x166400e4093804e 0x745d389d2803b) (w 0x3740ab8a1911d2 0x44618a030136 0x18f436c85270696 0x76414b802a803b))) (q (q (w 0xae01384ff159a 0x6fc486806b11dd 0x9c0158a2f0f86 0x276446b8ac88057) (w 0x18f4504821d0056 0x24c003801d1192 0xa5a00ec003004e 0xa1a015c4ff159a)) (q (w 0xf5c2018bcd0492 0xe2c3e3876b0f2a 0x44457c90410726 0x28dc47a802b13be) (w 0x18f45078e3701ba 0x286c4d98a3105fa 0xd2c000801d119e 0x149c00180270126)))) (q (q (q (w 0xedc06e88e8803b 0x436c89f51406 0x9c049801d0c7a 0x38dc32d402b8006) (w 0x431e802b0dd6 0x7400180270126 0xae00180010b5e 0x171c03281df0a69)) (q (w 0xc015860280cb 0x1ae04780028057 0x68c33281751a99 0x32ec3bd8bcd0c0a) (w 0x1ebc3d883bb0f32 0xe547b38071064e 0x194489806b11ea 0x283c10e8e370dd6))) (q (q (w 0x9844ef81110c7a 0x26cc5188a0105fa 0x7401588cf1436 0x400385270696) (w 0x7604980270006 0xae001863d004d 0x814816907d1ecd 0x10ec00081d903da)) (q (w 0x227426c85dc80cb 0x23a43e681f91022 0x242445b85b5163e 0x6a40ab8abf00ca) (w 0x38dc50c849306c2 0x285450d8a0305fa 0x19632380011422 0x1b64507902715f1)))))) (q (q (q (q (q (w 0x1c60f6854680d7 0x764507865d146d 0x1f1c10286d91066 0x1c41ca83d900d6) (w 0xbf41b081a903da 0x283a035c64700ca 0x1f1c36c8abf1242 0x5b2038c2fd07b2)) (q (w 0x358c0dd870b036a 0x822047c4251ce6 0xff400a8449016a 0x197c823808f0a92) (w 0x7e445384d91492 0x283c51b88f5043a 0xe241cb83950db2 0xd840d4801300e2))) (q (q (w 0x191c03285d500d6 0xe5c03c86ea80d7 0x191c035836100e2 0x9c00e802b00ca) (w 0x19427780070006 0x1c0018027003a 0x247c4e7401d8056 0x53450c402793e6)) (q (w 0x57a015c99f1436 0x130403d871d005a 0x274c088802d97ca 0xb2032c07b133e) (w 0x1b64032402d80f6 0x10602089b680d7 0x74000800f1019 0xaa007c0030baa)))) (q (q (q (w 0x400388e30db2 0x264c397402b8006 0x43407f8deb0f2a 0xe5c57a8b091672) (w 0x26f44e4821d0cda 0xac4c589c1137e 0x118c31b8001001e 0x3e0038003003a)) (q (w 0x3ec47a8e730231 0x283c03d872521ea 0x18dc27f800f1396 0x3e001801d08c6) (w 0x6bc0f180bd0e19 0x3b3c30288950cbe 0x240444888311076 0x3fc4e88103043a))) (q (q (w 0x1ec01681111e0e 0x263c48f899a8057 0x447180650056 0x3c00384630c6e) (w 0x1bcc00e80030e26 0x1aa015c0030002 0x149c01580410696 0xc00e84630002)) (q (w 0x283a015c00f000e 0xb64e589df123e 0x118c31b800f0056 0x23a2007c003003a) (w 0x86501802121ea 0x24014c58b0051 0x1c4c377850d13e6 0xc05f88e48013))))) (q (q (q (q (w 0x204014402b803a 0x2487a802b0053 0x1bbc28680010042 0x2422004c003003a) (w 0x27ca010c9f5066e 0x39746a6402b8182 0x24ec7bf832d21e2 0x84015821d186a)) (q (w 0x1e7439e88351de2 0x21f443b834b0f9e 0x2437583970dee 0x4003852700f6) (w 0x1bbc01440098006 0x37c37540298a1a 0x26ec19b88ff0052 0x18dc0008009137e))) (q (q (w 0x1c001801d08c6 0x16340114009801e 0x2baa011c50d0006 0xa4011803b0bca) (w 0x286c500871904ee 0x7423180010012 0x2742004c00f0006 0xe24402402381d2)) (q (w 0x240400a83c3119a 0x12ec1bc857f112a 0x2402014c8e12176 0x22543bd81f702f2) (w 0xbec3d88497195a 0xcc41f682ed05ea 0x6c08589c31ece 0xa40ca83950212)))) (q (q (q (w 0x8c10e891f131e 0x1ec013846f0696 0x1c4c23186370a4e 0x81c480401b895a) (w 0x9c38c873b112a 0x23fc38c82068047 0x3bc401189bb1126 0x1bdc43e87cf18c6)) (q (w 0xb400d86eb072e 0x118c31b800f0012 0x260038003003a 0x1692007ce730e9d) (w 0x190400180010012 0x19ca004c003003a 0x6e1b0905903ba 0x2c6a487791ea1))) (q (q (w 0x13fc4068aeb1ce6 0x122400d400b8002 0xfa00dc00115d6 0x2e44e4806700a6) (w 0x8e293834b02a6 0x3cec395812520fd 0x9c49089bc804f 0x21f443b873d106a)) (q (w 0x73c01183970dee 0x3e0c82f4023840a 0x1cac62b860f01f6 0x8c4e58a37072e) (w 0xd8431b820506e2 0x8e23181cf0036 0x1754005c6370015 0x20d401340298046))))))) (q (q (q (q (q (q (w 0x1bdc3e1887711fe 0x1e0c31b8205072e 0xa401184630002 0xddc45340238322) (w 0x1cac02980fb204e 0x8c4e58a3713be 0x8e23180290322 0x12bc0008719009d)) (q (w 0x3ec56d905e804f 0x644375872b18ae 0x73c013801b139e 0x58c007401b8046) (w 0x18dc38c82770522 0x2e00584ff08de 0xe5c0008a051211 0x6c0c886eb0db2))) (q (q (w 0x32f404f40278046 0x7fc1b081db1246 0x8743ce8e3f114e 0x18dc3a18a0f1076) (w 0x9c4e589df1402 0x8c00d84630016 0x74004864111ee 0x7a2001c0070006)) (q (w 0xc55640078622 0x1fc044814e8013 0x6e09083f88017 0xcd4024840b09f5) (w 0xc2435280ab045a 0x309c02d80d0803b 0xaac1da82b3015e 0x480c4023839a)))) (q (q (q (w 0xe00480030636 0xc6a004c0011fcd 0x1f1c68040278dba 0xae27880148053) (w 0x8f2016c6d30005 0x160c4eb8015092e 0x23e448182cd141e 0x23ac4f880770a1a)) (q (w 0x134c4d98a29146e 0x20443f588631066 0x154c21d86e110d6 0xc6fc85a311ea) (w 0x6c400e403b9462 0x7bc0cc808b0a12 0x229c27f8f2312ca 0x7c28589f11226))) (q (q (w 0x1bbc1cb86d7005e 0x37e447a85a30076 0x1cf439090cd14ce 0x28a4370886d0f9e) (w 0x1b7c0168a311436 0xc36a80030876 0xc73180032256 0x1b841608df8803b)) (q (w 0x35c4ef403b89a6 0xbf4721403f8006 0x74370886d122e 0x1b54001401d8006) (w 0x12673180028083 0x10d416a401d803a 0x1b403980211afe 0x3ec0af8159118e))))) (q (q (q (q (w 0x1dcc2ea82651e5e 0x13e00186e110da 0x3cbc0278c8b0a11 0x1b4c7818a371602) (w 0x1842027c01d0006 0x295448985fb08be 0x23d4453821507d2 0x258c5cf8515118e)) (q (w 0x28dc4ef81111cb2 0x1dcc21d86d31e06 0x218c539886d0e7a 0x3b6c02780030dc2) (w 0xc35880030dbe 0x390420c8e22809f 0x196795805387d2 0x21b2027c34b009d))) (q (q (w 0x19e00186e10bd6 0x222a035c33711a1 0x16341b385f30b8e 0xbc033806b105e) (w 0x21b43e783970a16 0x1b7c38d80030dc2 0xc35886ef0006 0xb44b389de805f)) (q (w 0x1b8400e804f005e 0x14c292402f8006 0x162420e88e880a7 0x13fc12080530b1a) (w 0x3ec08881091a9e 0xbc00e80032146 0x1bbc7bc80030d62 0x1b844318a4d009e)))) (q (q (q (w 0x277a00ec0410006 0x1b5c00e402f84ca 0x390c001401d8006 0xc731801d0083) (w 0x13e5a381b2803b 0x277c50080d713e1 0x110c21f40538006 0x18bc50d406782ba)) (q (w 0x1b600e802d00d7 0x10ec22b910d020d 0x1e7461a877300f6 0x21b439e821d065a) (w 0x188c50780030dc2 0x1b40168a1b003a 0x1b62c580c6803b 0x7600186d50039))) (q (q (w 0x34743bb85ab0fdd 0x7473140719e26 0x134850401d8006 0x1b84436877302b2) (w 0x1ce1bd85bc809b 0x27c447a883d13bd 0x4284026892880f3 0x1b84436877302b2)) (q (w 0x21b43e782872036 0x1e9c39887410dc2 0x22c01285228117 0x1cf437c90a1009a) (w 0xb400186e110da 0x3ec0888078804b 0xb451b832f004a 0x9600186e110da)))))) (q (q (q (q (q (w 0xd5432f87210ecd 0xb5c1c486b304a6 0x17541eb8db50772 0x21b43e786ab0dbe) (w 0xc370886910ae 0x18d47be404d85e6 0x4114359865f0e16 0xf5c1c483b905ae)) (q (w 0x21a442b87cf07b2 0x21b4129832f05e6 0x28dc02680030dc2 0x74012802d1436) (w 0xb40358a30804b 0xa012c34b004a 0x27c2012c0251db2 0x1b5c012404d805a))) (q (q (w 0x3c0c00140258006 0x74889800280d7 0x22e0c2835480f3 0x44414e886d0dc1) (w 0x1e4016874713be 0x96012806b0006 0x1e616c88eb0099 0x947088003004a)) (q (w 0x91c02140258006 0x24e6478002811f 0xa1c168905b141d 0xe2c48980cd10da) (w 0x21e439086e11a26 0x1b7c35582fd2206 0x4440498e69114e 0x26cc80088f50baa)))) (q (q (q (w 0x25e00185270696 0x277c04b862d1461 0x25e50d89cb0e8e 0x18b4518808f0845) (w 0x229c04b8a011916 0x277c08880931cd2 0x272c214825f0e8e 0x7436f802d1436)) (q (w 0x3dca049c003004a 0x1d1c4ef811115a6 0x286c4e5839305ea 0x94049801d005a) (w 0x1e4012c0030c02 0xc0128e110006 0x274a012c0030daa 0x10a010c9e50042))) (q (q (w 0x9844f840799d42 0x25e62b89de8127 0xb44e586351e05 0x1b8204dc003003a) (w 0xc31c8a0f08d2 0x26c0128a31072e 0x7600e802d1396 0x21b43e783971ad9)) (q (w 0x26c012801d0dc2 0x10200ec0490006 0x72012c06b0c5e 0xb43558a1b0132) (w 0xc895804d004a 0x5b2012c0030dae 0x2c0400d835d0916 0x1b5c00e802d13e2))))) (q (q (q (q (w 0x1ac400140418006 0x12440580768093 0xc30980250082 0x12142fc4025803a) (w 0x106855818d195a 0x9600180251e05 0x6241a7824f0795 0x13618f85071dc2)) (q (w 0x153478c90f30411 0x1ae57585d10ef2 0x1de4b281b912a1 0x2444ac87d704dd) (w 0x39cc03b409983da 0x1de25784ff1bae 0x28dc035839b1395 0x13fc7118e971ce6))) (q (q (w 0x7401281530172 0x280429389130696 0x3bac178406b8006 0x740a980b90bbe) (w 0x1fbc23681508137 0x168c2d985351daa 0xe4c7c98d910136 0x1f3c40883bf0776)) (q (w 0x21b44358d131b6a 0x1bc45386e105f6 0x2e4035803f13be 0xd2c00e802502a6) (w 0xc50085271226 0x39cc3bc851e80d7 0xa62037c4ff15d6 0x26e4ef8925022a)))) (q (q (q (w 0x280403588f500de 0x18e4518406b8006 0x1b84343884f082e 0x82454585491a92) (w 0x474094803f13be 0xd2c00e8841025a 0xc29389131402 0xa3c00d406f80d6)) (q (w 0x6e00e800309fe 0x6c4ef89250531 0x1ac07d806f013b 0x14a035c0031402) (w 0x7b404c816900ee 0x149c035801d02a6 0x39ec00a4053805a 0x23d404d84ff1ce6))) (q (q (w 0x1ac2578a0100a6 0x28da029c02d0006 0x3bc5d4838901b6 0x168c45382fb1b6a) (w 0x2a2c6b189a90106 0x277c104801502ca 0x4a4133852f007e 0x21040f6812d023a)) (q (w 0xc01281530172 0x27407d801d095e 0x2804035805301f6 0xf2a01fc003005a) (w 0xd441a786e904ae 0x42029cd5f0e16 0x740fd84e50b52 0x27742898e3e80d7))))))))) (q (q (q (q (q (q (q (q (w 0x154c2c988a51392 0x941c483971cd6 0x1c6a037c01d03f6 0x17cc2f8801109da) (w 0x2b8400186df18d2 0xad478140778b8e 0x7ec00181c50107 0x1d6406c409b803a)) (q (w 0x272c37084d710da 0x336405188a70136 0x1040e6806b1462 0xe241cb8a370b26) (w 0x1a423785d5004a 0xc00e81fb02d2 0x24404189508137 0x7ec0b48153010e))) (q (q (w 0x20e01f801d0006 0x8c21f87011985 0x2c419d841900d6 0x25440088c8b1fd2) (w 0x1f7c025807f083e 0x1fac63188a71cfa 0x1b84436886b0f9e 0x54c04d80831396)) (q (w 0x1a42378003004a 0x7401f81fb02d2 0x3b4c1e84011805a 0x29cc135806f048a) (w 0x218c17d87cf0f3a 0x64c37088a710da 0x17c5ec86cf0a12 0xcdc2e38a850132)))) (q (q (q (w 0x1a4016801115c2 0x7ec001802502d2 0x318a008c01d007e 0x3b4a011c02515fa) (w 0xbac0e48845063a 0x38402d871b18f2 0x229c73e80b10676 0x1b7c51b83970046)) (q (w 0x594001802d01f6 0x11bc00b81fb0a5e 0x4a4284803f1d52 0x12e00e8011023a) (w 0x8246b189a91c5d 0x1fac42b836a80bf 0x21ac4348a0f0f3a 0x272c370902b10da))) (q (q (w 0x1b7c011838900be 0x17540208a31004a 0x11bc00b859103f6 0xc284801d1d52) (w 0xc4c3418e2e80bf 0x18c0618d6300c2 0x39f405880e100b6 0x12c020805f114e)) (q (w 0x11bc0b280170b22 0x9401689df0a5e 0x4b407d81fb0baa 0x4a4284803f1d52) (w 0x10600e8011023a 0x3c5c0d68e2f00ed 0x3a7400b81e50b22 0x2b842e3846f00c6))))) (q (q (q (q (w 0x4a42848ea90082 0xfc0fd8011023a 0x171401a4011803a 0x322c5ec831f0a0e) (w 0x5c374818e802f 0x248404a8a0e802f 0x1f1c8138abf13be 0x11bc01280d50046)) (q (w 0x308a01ac8f5072a 0xd544b882450f2a 0x2540c7837f141e 0x14244ef831f21e6) (w 0x1a403f808918ae 0x11bc47a802502d2 0x25a020c01d03fe 0xd445380410036))) (q (q (w 0xba01ac8f5072a 0x43ca017c0fb204e 0x40ac2848a0f002e 0x277c4e5807f0112) (w 0x941328aff02d2 0x740ff802f08de 0x154c7ed8a30802f 0x218c3e788071ada)) (q (w 0x6c4ef86e110da 0x8c45381ff002e 0xe5401a8a37005e 0xc012802d11ea) (w 0xe008801d007e 0x346420f9071019d 0x2c0dd8dbd0152 0x7d401281691e16)))) (q (q (q (w 0x14c4367846f17b2 0x2b12005c01d0b8e 0x34640f48355096a 0x28da00bcbd91b7a) (w 0x6f4064801918ae 0x5c01b82391cfa 0x277c36788890286 0x2f64298800b08de)) (q (w 0x171c01688f5066e 0x440018ae103ea 0xe024801d007e 0x2e00181330061) (w 0x140a008c6d70cd1 0x398a00bc00303c2 0x49c284401b8016 0xd5c32682330896))) (q (q (w 0x137a00ec003062e 0x3c0a011d1130006 0x37ac4d840258c46 0x115c038910f217a) (w 0x438c43588110876 0xb6370886d0f9e 0xb4390803b2201 0x163c2ea84ff0dbe)) (q (w 0x1b8443488570876 0x128440c402d8006 0x372c6fc8b6f00ae 0x23d46b28f132146) (w 0x2e7469b83e902c2 0x942c7802d1462 0x10ec22b807b0c02 0x20443f5886d0ee6)))))) (q (q (q (q (q (w 0x1b84434885710d6 0xc00e80230036 0x1b4c0328a00804b 0x1804011801b004a) (w 0xc008401b803a 0x4c10540118036 0xc5c1ad86af0037 0x44519863f0047)) (q (w 0x5cc4d640258006 0x9947978f2b024e 0x2c4f7402d93fa 0x44069402f8022) (w 0x6743e78960806b 0x169c70a885d0ad2 0xa84345869d0b62 0xde26982fd0c2a))) (q (q (w 0xdc01dc033142d 0x2884390888711e2 0x271c51685d51356 0xd451a800305fe) (w 0xbc00e8011004a 0x9427f8011005a 0xc00e80230006 0x27b436e803a8047)) (q (w 0x4600180110046 0x9a012c033033d 0x1b6c18d40278046 0x42011c0110046) (w 0x40118a1b004e 0xc33440118022 0xc0198f028047 0x28d40018025004f)))) (q (q (q (w 0x18f4016c027004b 0xd631b802c805f 0xc1ad81390f55 0xd6c18b801a806f) (w 0x7418d801b8006 0xb41ad83170896 0x6ac47a403b8006 0x33ba01fc14b0db6)) (q (w 0x1f3463e83d7048a 0x237c3b787710f32 0x1ec01b803f2026 0xbf400084e913d6) (w 0xbc18b803b0012 0x1b7c00b803506b6 0xc00e8011005a 0xc09583a48013))) (q (q (w 0x5e00182348023 0x1cd200ec0030685 0xc1a0402f8006 0xee0018344806f) (w 0x49a01fc003068d 0xc09740418006 0x12e00183388093 0xc5a02dc0030275)) (q (w 0xc1d7405f8006 0x18e001874880c3 0x1bb2034c0030ea1 0xc1fd406b8006) (w 0x1c60018b0280df 0x1d7a03bc00300f9 0xc073407d8006 0x20e00187ac80ff))))) (q (q (q (q (w 0x1fe2043c0030fb9 0xc05040898006 0x25600182628123 0x4fa04bc00304f9) (w 0xc40440998006 0x27600188128137 0x20b204fc0031049 0xc43940a18006)) (q (w 0x29600188968147 0x5aa054c0031135 0xc45840ab8006 0x2c600188bc815f) (w 0x68205ac0030f55 0xc46d40b98006 0x2f600181b68177 0x1f0205fc0030c35))) (q (q (w 0xc60b40c18006 0xce0018032818f 0xe2064c0031235 0xc0eb40398006) (w 0x33e001819a819b 0xc2068c0030641 0xc09140318006 0x35e001835881a7)) (q (w 0x311a06cc00306b5 0xc09540db8006 0x37e00182a881bb 0x21fa070c0030269) (w 0xc11440e58006 0x3a6001867881cf 0xd5a075c0030461 0xc44740ed8006)))) (q (q (q (w 0x3c6001836281df 0x8aa07ac003023d 0xc32640ff8006 0x41600186ae8207) (w 0x1cfa083c0031101 0x10cc34040038006 0x32e2e4869f0196 0x28ca084c0e10a11)) (q (w 0x130c4fc410b8dd6 0x44617e8b1e821b 0x44e01980091ad1 0x96013863f0049) (w 0x14d2003c1f7000d 0x17c05280d70382 0x45672888f0804f 0xae07184e70055))) (q (q (w 0x22ac681809b0309 0xd429440e38012 0x26c68140358066 0x324041818504ba) (w 0xcc004806f00d6 0x24ba037c0d9004a 0x17c07780270bd2 0x159405440278066)) (q (w 0x119c029409b9402 0x142403f85490cbe 0x2bc07780cd176a 0x233c04d84d3014a) (w 0x44c00489cb1402 0x9405a82fd0026 0xb401a80d90c7a 0x230c05788e88013))))))) (q (q (q (q (q (q (w 0x9401980c70542 0x36401a80b50c7a 0x44c2da8dff005a 0xb406c80b501f6) (w 0x73c0198009220e 0x1c7c77d85a480a7 0xb401980350d56 0x11044df405380a6)) (q (w 0xb431e8033127a 0x26e012803505fa 0x26c50d86151395 0x2d407d863d0066) (w 0x9401680d9006a 0x14e0298033226e 0x2414484824311fd 0x1c7c2d181dd0012))) (q (q (w 0x17477d816f1bd2 0x20c1dc825d01c6 0x2d417e806b0192 0xcc01280350d56) (w 0x14c01680d90c7a 0x242430a88fe8013 0x240a9806f120a 0x18f4012803300a6)) (q (w 0x36401a80b501f6 0x18744df4009805a 0x2c7c3e486d90eda 0x169405a80fb0c7a) (w 0x2400986e5004e 0x9417e802d01b2 0x1a2029c033006a 0x57c10a87710a86)))) (q (q (q (w 0x14c4e5807b06da 0x18f401982fd0b4a 0x9c01a80b501f6 0x9400980090dca) (w 0x1bc4f3802d01b2 0x4c00486e5004e 0x94019802d01b2 0x2436d80228013)) (q (w 0x961dc806a8047 0x286c01180091861 0x1422004c0230066 0x72011c04100b6) (w 0x2d200ec05b01d6 0x40c00e85090082 0x25c013c0ed003b 0x1b4c4ed800b1196))) (q (q (w 0x9a016c00900be 0x1b4c4fe402780be 0x124284402d805a 0x34cc3ba80c88067) (w 0x14d201ac0d701de 0x10606b80b5019a 0xd3c284802f0309 0x40c076805f010e)) (q (w 0xc606e8030805f 0x3ec5d440539196 0x35c02080b50b46 0x232c02988f10aca) (w 0x16e02f8cc080a7 0x3b40648253033d 0x1b4c4fe8053012e 0xb66d18009005a))))) (q (q (q (q (w 0x37c28480eb007d 0x176069810880a7 0x1be1af8103016a 0x2404dc0010cb5) (w 0x2be037802c814b 0x28544748a7513a5 0x191c00086d9137e 0xb401380a508c6)) (q (w 0xb40009107015e 0x2be04b8070814b 0xb4052809d0035 0x25c00588b88037) (w 0x6e00480a50036 0x27602f81050415 0x24016809101b2 0x29200dc01b0876))) (q (q (w 0x2be004802d015e 0x31e01686410c05 0x7740318c81047d 0x31c37940638092) (w 0x2d2063c02d0002 0x25c2f640d381ba 0x2bc06980a5005a 0x345439c40af8012)) (q (w 0x10c42e186d91406 0x192c77d871301a2 0x240a9843b0002 0x2404b85ae81a7) (w 0x406380af01a6 0x6e00d802d014a 0x11741c78fb90745 0x2be2b6855b200a)))) (q (q (q (w 0xb4000801b220d 0x1fc031892e8037 0x3bc05a871f0082 0x10677d805f0006) (w 0x403886d91186 0x6c355802d014a 0x2405280970012 0x25740168001220e)) (q (w 0x6e36d802d0dbe 0x6200ec05f0039 0x2d405e80cd08d6 0x6c38b80d701de) (w 0x2c40e5823e805b 0x1c606c829080c7 0x282400d86d31416 0x7d413940a58012))) (q (q (w 0x164c02740b186ba 0x31e6508508809f 0x34453c802d1459 0x2c544da402d8036) (w 0x21448788f1004e 0x2d2042c01b0162 0x191c47b81030066 0xce016835d010a)) (q (w 0x454042c0dd1dc9 0x2c06b805b13b6 0x17a401a400b8036 0x3bec06d864b0352) (w 0xcc0058001027a 0xb6004801b005a 0x164c04484b30029 0x1c4465401588de)))))) (q (q (q (q (q (w 0x1b4c4ae802d1192 0x1a9c021402d8036 0x2ac1298a568067 0x26428485071dc2) (w 0x17c076810301fe 0x93c03f40898012 0x3fc07380890116 0xc2c4b9408b80be)) (q (w 0x1c5c2c980611586 0x30c183802a8133 0x123401182011bae 0x99413b90d900fe) (w 0x63427f86311e56 0xa02015c0090e2e 0x2ae0a989c71f86 0x175408580590549))) (q (q (w 0x2b410440598036 0x14b402580f903ce 0x2ec8338083031e 0x23343538677017a) (w 0x63452f80430032 0xea00cc05f0e2e 0x641004043808a 0x190427989550132)) (q (w 0x662ea810b0e2e 0x42c00c85c70065 0x3ec03140198baa 0x271c1f7807b11fa) (w 0x5405089db0176 0x2042c9806101d2 0x276a00ac0090e2e 0xce06080a50156)))) (q (q (q (w 0x1c5c05280150056 0x6402c85d50216 0xca00ac01b02a6 0x542e3804f00da) (w 0x1c5c0a980590032 0xb400d85d50216 0x56369895d0da6 0x142200cc3ef1a81)) (q (w 0x40c02e80ed009a 0xfc04180768057 0x40c02e802b01d6 0x18b40cf403381da) (w 0x1162628db8807f 0x12e1f783cd1d01 0x296c59080450d35 0x13443e287c905a6))) (q (q (w 0x29417d87f11d02 0xb8c49f40458786 0x16ec039404d938e 0x15ec3e88045021e) (w 0xf0c016801b0baa 0x1c4424e8db8808b 0x1f143e48a5b1642 0x382c05787a30fea)) (q (w 0xf0c01e807b0292 0xcfc24e84a4809f 0xfbc0ae80c50ed2 0xbb434c4059814a) (w 0x164705804f1ef6 0x13e1e1807b014a 0x16ec19f80730189 0x114026810f009e))))) (q (q (q (q (w 0x6c2ea855b0ada 0xfbc016807b1356 0x29401e86d3138e 0x366416984d0808b) (w 0x382c39787a30fee 0x1504027c3c30292 0x1666a08101021e 0x2d443d187c721c5)) (q (w 0x2c241c7803d1c16 0x234c3fd40638786 0x18c0ae80c50ed6 0x43c02c85bb0b6e) (w 0x2c246a0804b071e 0x175401e83c3008a 0xb403d89ab0036 0x29436989c707de))) (q (q (w 0x2fc4ed8033007e 0x243c1a580150036 0x2c040cf40338da6 0x276c27f851f0046) (w 0x8e0b885530ae2 0x276c7e185710031 0x23c200cc8f102a6 0x1b4c48780330046)) (q (w 0xce00d8071002a 0xfe0f885c700f1 0x73406580b30a11 0x41c403b818b016e) (w 0x13436c80fb142e 0x154c00d81f100be 0x21c19b89db0b8e 0x11600d803f005e)))) (q (q (q (w 0x1fc42bd80551afd 0x6647ea80b68097 0xe2402588a303c6 0x73c4d585c71612) (w 0xfc4e3802f03e2 0x5c01d404b8036 0x96428480770316 0xee41aa8005224e)) (q (w 0x3ec08781010096 0x1ec1f780451a82 0x7c4017803f138e 0x276c02f85c7010e) (w 0x1a002c01b066e 0x35449f88a30c5a 0xd5407687cf0ee6 0x1bdc1dc805b10fa))) (q (q (w 0x3f0c1ce85711612 0xcdc4ed800511e2 0x6c2e3815300be 0xb400d803300e2) (w 0x5f405280150da6 0x1b4c16140058da6 0x3282002c6db000a 0x142429a8d630922)) (q (w 0x32403f8049019a 0x6c07780b501ea 0x1e028895b01ae 0x34402886d30015) (w 0x1b6468a4007800e 0x3342f485348017 0x407780b5125e 0x6c06080d900be)))))))) (q (q (q (q (q (w 0x436f895d0b5e 0xe247784007800e 0x192200ac0890116 0x1435585350852) (w 0x5e004801b0b8e 0x4043b887eb00cd 0xfbc63d879b021e 0x5c4e3807b18fa)) (q (w 0xcdc1aa89db048a 0x4441eb890f0772 0x1c002801505fa 0x42c4d58a0b00be) (w 0x2400d85d50da6 0x5e041807e802b 0x15d2016c0ed0112 0x1aac566825b14be))) (q (q (w 0xce00d805f000a 0x7f410a8f5b1145 0x164c02e81070076 0x13a022c0050036) (w 0x1d487781451a4e 0x113c3df80428093 0xe3402488a3011a 0x1144788fc30732)) (q (w 0x1d744d581530712 0x276c505800505fa 0x24284801b04c2 0x11603080448087) (w 0x322c019808f0a11 0x5dc024404b8036 0x12c4518f5b0432 0x10c02288f11f86)))) (q (q (q (w 0xf0c50b80330a12 0xd2c02f81530db2 0xbf43ae87c71356 0x322c13089db1662) (w 0x282c6498c89085a 0x543e4876d005a 0x1400385d50216 0xce004801b0da6)) (q (w 0x324c0198ae1121d 0x29a019c6d30036 0x6c27f80911e5e 0x10e00480050d56) (w 0xfbc15e83df1721 0x285c02189db127e 0x1b6400489c71416 0xcc4e38c7d021a))) (q (q (w 0x1db442b802d05fa 0x1f243e58b211662 0x1754369810b002a 0x5600380050036) (w 0xbc015800d00a5 0xe1c1c4839d11e2 0x1aac076810300b6 0x240028a0b0cc2)) (q (w 0x3ef47f79004801b 0x1f2c526885718ba 0xfc48781110f8e 0x9844ed87a511e2) (w 0x1e3c01e89ab0036 0x282c330800d05fa 0x3f2015c009000a 0x293442b89db1f7a))))) (q (q (q (w 0x23c43e387cb017e 0x26ac00d80230222 0x3417e878f007a 0x240028a0b0cc2) (w 0x31bc0f88a8c8047 0x171c4ed80190fce 0x1ec011890f066e 0x1984006802b138e)) (q (w 0x1bbc38d86d31416 0x1aac00d834b002a 0x1e0048007000a 0x361f387150181) (w 0x293401440158036 0x2744473839d19c2 0xe1a00cc00900be 0x1433086ef0016))) (q (q (w 0x9c0378019004a 0x2e06c80150002 0x66004809b000d 0x215c62e80f31795) (w 0x1f2c4cf89d3149a 0x1e3c08886d90f8e 0x8e00282fd0cc2 0xfc3d28dcd0a69)) (q (w 0x1b6448480210b8e 0x64330803d0046 0x4c325809d0876 0x5406c834b0016) (w 0x6c2ea80070002 0x256c00480050d56 0x58db6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2040039),(1,1556633),(2,127),(4,229),(6,16711950460),(7,68916815466841032290271380),(8,101165607100561),(11,16980091064),(14,14295695400),(15,1135023662786420829),(18,2039871),(24,1286297),(26,999917328266371113),(27,103366442500244),(28,16912687228),(29,103366039732372),(31,1013428127148531869),(32,5050914272049770270158132631248937),(35,11073994836),(47,179),(50,626465669888815026931123953689),(52,16711647396),(53,2039998),(55,16711393320),(56,16712081633),(59,12685000861),(62,16711450772),(65,1507503),(66,123707407442073),(73,1013427027636633686),(74,25389877308238377689071620),(75,1026874047126118425),(79,136903493189789),(81,101165808427155),(84,139096676859928),(92,1153060607593136300),(95,123709488275613),(96,2097401),(99,6789154008234084941956),(100,1507494),(103,14295531673),(107,1515673),(108,2039993),(109,16711622809),(112,10537312389),(114,1013411081496961157),(118,1515560),(119,1433753),(120,87971199074344),(122,12349284499),(123,1121520010595663912),(200,139104932995225),(212,8855405539813737365657),(287,1026915284114505769),(297,15503515688),(304,123709488275657),(314,14362329209),(339,435610613549096643650375297296190088036358),(347,1261054627659587589),(365,1441220607818932253),(431,16711622696),(434,1771072098453726347272),(446,229253879308365),(465,279256163923689480),(499,138555177050236),(561,16712081448),(567,15101288663),(588,99135643833551885590626312),(614,5679337158002905140103077129609241),(677,175934544945193),(803,16711753768),(805,1080990369708572713),(856,1753209),(916,1787965337157812228),(924,4612140932572992053308),(942,10920927381589449711621),(952,3514649),(953,3547417),(974,3547433),(999,3547457),(1009,563012082606612509),(1013,3514697),(1016,328796860410282001),(1032,3514721),(1049,3416421),(1110,229256563695645),(1170,954848891366023261),(1181,1333121018059104264),(1322,1026930674659663941),(1333,1013398437113085968),(1337,3416405),(1338,4169419077552741883933),(1340,139104932864153),(1448,229254349103172),(1473,37783101282028116576018457),(1532,1585320401457291293),(1568,15436791934),(1580,4612194980715517476881),(1598,10920801280799883444249),(1600,12819210398),(1705,851249056633888809),(1717,1603343596529229865),(1727,25994340227052891329839108),(1756,99135643833552435346219033),(1762,139104932864184),(1776,12101519022649973981192),(1856,175926021529617),(1920,15436071033),(1921,1884281),(2072,12101501001654058950673),(2128,66522131365896),(2129,544975689837912084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2751260 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x1e00286d51469 0xd42005c0051435 0x3b402f800b04a6 0x19045184007800e) (w 0x191c4e5400b800a 0x277a009c005000e 0x14003835f003a 0x1c2318a30802b)) (q (w 0x1bc47a4019800a 0x283c00c8a750037 0x1400a8013000e 0x191c00340138012) (w 0x7623180068033 0xe462c8a6b01e1 0x1c1af8a7901ea 0x6452a89cb141e))) (q (q (w 0x280400e8a31002a 0x8600480050026 0x8e00980f7000d 0x233c0118b830035) (w 0x272c00e8a310042 0x1c5078a010032 0x2400280150026 0x277c02380ce800f)) (q (w 0x25a009c005119e 0x2400380158dae 0x643208a348033 0x1451889cb0026) (w 0x272c13082748037 0x2c51a401d800a 0x272c00d8a01003a 0x2e00289df000a)))) (q (q (q (w 0x140678015119d 0xe8a00ac009000e 0x1f41c480fb004a 0x1ec00a8a3500d2) (w 0x1c00280cf119e 0x1400580471402 0x3a00ac00513be 0x1ac400484ff08de)) (q (w 0x1ec21d90a101f6 0x1c451a400f800e 0x5400589df001e 0x1451880050026) (w 0x1a400b871e8017 0x6451a80d90182 0x2c35580471402 0x2802007c0050026))) (q (q (w 0x140038009012e 0x1f342a5803a802b 0x5741b28771042a 0x24a00bc00705fa) (w 0x6600786d7000a 0x6400dc0051469 0x3c00689cb0033 0x27c47a400d800a)) (q (w 0x6450780470fc6 0x1c002800b001a 0x277c00289cb0012 0x24507400d800a) (w 0x1f8c4784019800a 0x27c200ec9ed017e 0x1c51b8a3500ca 0x15404a4021800a))))) (q (q (q (q (w 0x5c16d8c7d0eba 0x21b407d87cf0f3a 0xbf437089b32146 0x8400c807b00be) (w 0x3400789df0026 0x7400280070016 0x3400580190042 0x1c00989df001e)) (q (w 0x3e00d86d7000a 0x2400380010c95 0x1aac006843b001e 0x36286800b8016) (w 0x2fe42ed80a9003d 0x204446780350b46 0x1400686e110d6 0x1442007c0070016))) (q (q (w 0x3c52a8031124a 0x233c370886314e6 0x1b5c4f880151402 0x14006800b146a) (w 0x18b4781400f8012 0x1f1c4568a368027 0x17a42f283d70172 0x4c51881a905fa)) (q (w 0x3bc01a85c71902 0x21447a80030772 0x1c002800b01ae 0x39405180c6802b) (w 0x272c3f888a703fe 0x3241dc8245002a 0x1b5c4f880d70006 0x1c002800f146a)))) (q (q (q (w 0x1400989ca8007 0x1c6b584cc8027 0x10a478040158016 0x5448985c70a6a) (w 0x4c51882fd07ae 0x1f3c4d98a291396 0x218c419886d0ee6 0x1c0028a0f0dc2)) (q (w 0x3a0426e40138012 0x1ca415384cd0ffe 0x126408080571afe 0xdf46f0893b02ba) (w 0x36e403d83ef2146 0x1e743f582b70026 0x218c43587cf0ee6 0xc46786e110da))) (q (q (w 0x1b5c4f8800f0baa 0x28a44d98a0f146a 0x24002800b000e 0xe7439c800a8007) (w 0x40c4453801111ea 0x272c52a8b510fca 0x36c51b801f0c82 0x149c04b88cf0322)) (q (w 0x2c0038005141e 0x2802005c00d0012 0x2e002800b00e2 0x25c46780db0081) (w 0x2c29380011402 0x1400480070006 0x17c6a98036801b 0x1a2007c00701b2)))))) (q (w 0x20c6408077047e 0xfc00780e100d6 0x192c1f387e311ea 0x28c400680d91b8a) (w 0xc0008a0f0016 0x1e0028009000e 0xc00380011881 0xa)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h75 h91 h108 h116 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z824 u96 96),(R Z4140 u127 127),(R Z824 u96 96),(R Z824 u96 96)⟩,Z1750,Z2560⟩,⟨⟨Z173,Z3881,Z173,Z173⟩,(R u21 Z1050 21),(R u101 Z1932 101),Z2798⟩,⟨⟨Z463,Z3970,Z463,Z463⟩,(R u32 Z1202 32),(R u121 Z2096 121),Z3199⟩,⟨⟨(R Z644 u5 5),Z4045,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1488 85),Z2359,Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z900,Z4156,Z900,Z900⟩,Z1775,(R Z2646 u123 123)⟩,⟨⟨Z193,Z3914,Z193,Z193⟩,(R u21 Z1078 21),(R u37 Z1969 37),Z2839⟩,⟨⟨Z489,Z3992,Z489,Z489⟩,(R u121 Z1280 121),(R (R Z2167 u108 108) u122 122),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R Z693 u16 16),Z4090,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1519,Z2379,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,Z933,(R (R Z1843 u44 44) u52 52),(R u116 Z2690 116)⟩,⟨⟨Z331,Z3932,Z331,Z331⟩,(R u85 Z1111 85),Z2016,(R u116 Z2903 116)⟩,⟨⟨Z509,Z4009,Z509,Z509⟩,(R Z1337 u122 122),(R (R Z2299 u41 41) u61 61),Z3357⟩,⟨⟨Z717,Z4108,Z717,Z717⟩,(R u32 Z1562 32),Z2409,Z3610⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,Z995,(R u101 Z1890 101),Z2764⟩,⟨⟨Z401,Z3950,Z401,Z401⟩,(R u85 Z1167 85),Z2044,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z602,Z4027,Z602,Z602⟩,(R u91 Z1430 91),Z2340,Z3422⟩,⟨⟨Z770,Z4124,Z770,Z770⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4144,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1755,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z178,Z3896,Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1936 101),Z2806⟩,⟨⟨Z471,Z3974,Z471,Z471⟩,Z1220,(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨⟨Z650,(R Z4049 u127 127),Z650,Z650⟩,Z1500,Z2366,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,(R Z4160 u127 127),Z908,Z908⟩,Z1799,(R u116 Z2677 116)⟩,⟨⟨Z284,Z3918,Z284,Z284⟩,(R u21 Z1083 21),(R u37 Z1974 37),(R Z2858 u127 127)⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2188,Z3321⟩,⟨⟨Z701,Z4096,Z701,Z701⟩,Z1536,Z2386,Z3525⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,Z943,(R u116 Z1850 116),(R u116 Z2695 116)⟩,⟨⟨Z335,Z3936,Z335,Z335⟩,(R u21 Z1130 21),Z2020,(R u121 Z2941 121)⟩,⟨⟨Z517,Z4013,Z517,Z517⟩,(R u91 Z1372 91),(R u101 Z2313 101),Z3378⟩,⟨⟨Z721,Z4112,Z721,Z721⟩,(R u91 Z1596 91),Z2417,Z3616⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1898 101),Z2768⟩,⟨⟨Z405,Z3954,Z405,Z405⟩,Z1180,Z2048,(R u121 Z3138 121)⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4031,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,Z1440,Z2344,Z3432⟩,⟨⟨(R Z775 u75 75),Z4128,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1712,Z2471,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4148,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1760,(R Z2592 u122 122)⟩,⟨⟨Z182,Z3901,Z182,Z182⟩,(R u85 Z1065 85),(R u101 Z1940 101),Z2814⟩,⟨⟨Z475,Z3979,Z475,Z475⟩,(R Z1229 u96 96),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4082,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1507,Z2370,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,(R Z4164 u127 127),Z923,Z923⟩,Z1809,(R u116 Z2681 116)⟩,⟨⟨Z288,Z3922,Z288,Z288⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z500,Z4000,Z500,Z500⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3326⟩,⟨⟨Z706,Z4100,Z706,Z706⟩,Z1546,Z2390,Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z970 91),(R u37 Z1873 37),(R u116 Z2699 116)⟩,⟨⟨(R Z352 u69 69),Z3940,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),Z2026,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z538 u27 27),Z4017,(R Z538 u27 27),(R Z538 u27 27)⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2325,Z3388⟩,⟨⟨Z736,Z4116,Z736,Z736⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2432 u127 127),Z3620⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,Z1023,(R u37 Z1907 37),Z2778⟩,⟨⟨(R u1 Z417 1),Z3958,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1190 32),Z2053,Z3178⟩,⟨⟨(R Z617 u108 108),Z4037,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u21 Z1455 21),Z2348,Z3437⟩,⟨⟨Z807,(R Z4132 u127 127),Z807,Z807⟩,Z1727,(R Z2483 u108 108),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4152,Z896,Z896⟩,Z1765,(R u116 Z2624 116)⟩,⟨⟨Z187,Z3909,Z187,Z187⟩,(R u85 Z1073 85),(R u37 Z1959 37),Z2826⟩,⟨⟨Z481,Z3983,Z481,Z481⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),Z3307⟩,⟨⟨Z678,Z4086,Z678,Z678⟩,(R u32 Z1514 32),Z2374,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,Z929,Z1814,(R u116 Z2685 116)⟩,⟨⟨(R Z298 u69 69),Z3928,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z504,Z4004,Z504,Z504⟩,Z1326,Z2276,Z3333⟩,⟨⟨Z712,Z4104,Z712,Z712⟩,Z1553,Z2401,Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z980 91),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z379 u16 16),Z3944,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1156 85),Z2031,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4023,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u91 Z1423 91),Z2333,Z3399⟩,⟨⟨(R Z748 u16 16),Z4120,(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2456 u44 44) u64 64),Z3639⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,Z1036,(R u37 Z1911 37),Z2794⟩,⟨⟨(R Z455 u75 75),Z3962,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u32 Z1197 32),Z2057,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,(R u85 Z1478 85),Z2354,Z3449⟩,⟨⟨Z814,Z4136,Z814,Z814⟩,Z1734,(R Z2487 u108 108),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z826 u96 96),Z4141,(R Z826 u96 96),(R Z826 u96 96)⟩,Z1751,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z174,Z3882,Z174,Z174⟩,(R u21 Z1052 21),(R u101 Z1933 101),Z2799⟩,⟨⟨Z465,Z3971,Z465,Z465⟩,Z1214,(R u121 Z2100 121),Z3200⟩,⟨⟨Z645,Z4046,Z645,Z645⟩,(R u85 Z1490 85),Z2361,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,Z4157,Z901,Z901⟩,Z1791,(R u116 Z2674 116)⟩,⟨⟨Z247,Z3915,Z247,Z247⟩,(R u21 Z1079 21),(R u37 Z1970 37),Z2851⟩,⟨⟨Z491,Z3993,Z491,Z491⟩,Z1288,(R Z2168 u122 122),Z3317⟩,⟨⟨(R Z694 u16 16),Z4092,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1525,Z2382,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,Z934,(R (R Z1844 u44 44) u52 52),(R u116 Z2691 116)⟩,⟨⟨Z332,Z3933,Z332,Z332⟩,(R u85 Z1112 85),Z2017,Z2909⟩,⟨⟨Z510,Z4010,Z510,Z510⟩,(R Z1338 u122 122),(R u101 Z2304 101),Z3359⟩,⟨⟨Z718,Z4109,Z718,Z718⟩,(R u32 Z1563 32),Z2412,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1001,(R u101 Z1891 101),Z2765⟩,⟨⟨Z402,Z3951,Z402,Z402⟩,(R u85 Z1168 85),Z2045,(R u116 Z3096 116)⟩,⟨⟨Z603,Z4028,Z603,Z603⟩,Z1434,Z2341,Z3425⟩,⟨⟨(R Z771 u75 75),Z4125,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u101 (R u65 Z1698 65) 101),Z2464,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4145,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1756,(R u116 Z2579 116)⟩,⟨⟨Z179,Z3897,Z179,Z179⟩,(R u85 Z1061 85),(R u101 Z1937 101),Z2811⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,Z1221,Z2112,(R Z3209 u122 122)⟩,⟨⟨Z651,Z4079,Z651,Z651⟩,(R u32 Z1501 32),Z2367,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,(R Z4161 u127 127),Z920,Z920⟩,Z1800,(R u116 Z2678 116)⟩,⟨⟨Z285,Z3919,Z285,Z285⟩,(R u21 Z1084 21),(R u101 Z1985 101),Z2859⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2192 u41 41) u44 44),Z3322⟩,⟨⟨Z702,Z4097,Z702,Z702⟩,Z1543,Z2387,Z3564⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,Z946,(R u116 Z1854 116),(R u116 Z2696 116)⟩,⟨⟨Z344,Z3937,Z344,Z344⟩,(R u21 Z1131 21),Z2022,(R u121 Z2942 121)⟩,⟨⟨Z519,Z4014,Z519,Z519⟩,(R u91 Z1378 91),(R u101 Z2316 101),Z3380⟩,⟨⟨Z722,(R Z4113 u127 127),Z722,Z722⟩,(R (R Z1603 u96 96) u127 127),Z2421,Z3617⟩⟩,⟨⟨⟨Z149,Z3863,Z149,Z149⟩,(R (R Z1014 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨Z406,Z3955,Z406,Z406⟩,Z1182,Z2050,(R u121 Z3150 121)⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z4032,(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,(R Z1446 u96 96),Z2345,Z3433⟩,⟨⟨(R Z776 u75 75),Z4129,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1723,Z2475,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4149,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1761,Z2594⟩,⟨⟨Z184,Z3906,Z184,Z184⟩,(R u85 Z1066 85),(R u101 Z1941 101),Z2815⟩,⟨⟨Z476,(R Z3980 u127 127),Z476,Z476⟩,(R Z1230 u96 96),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3301⟩,⟨⟨(R Z670 u69 69),Z4083,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1511 32),Z2371,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z4165,Z924,Z924⟩,Z1810,(R u116 Z2682 116)⟩,⟨⟨Z290,Z3923,Z290,Z290⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z501,Z4001,Z501,Z501⟩,Z1319,(R (R (R Z2220 u75 75) u108 108) u123 123),Z3327⟩,⟨⟨Z709,(R Z4101 u127 127),Z709,Z709⟩,(R Z1547 u96 96),Z2391,Z3570⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z971 91),(R u37 Z1874 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z365,Z3941,Z365,Z365⟩,(R u21 Z1142 21),Z2028,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z565,Z4020,Z565,Z565⟩,(R (R u91 (R Z1392 u75 75) 91) u123 123),Z2329,Z3394⟩,⟨⟨Z743,Z4117,Z743,Z743⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2434 u127 127),Z3632⟩⟩,⟨⟨⟨Z156,Z3874,Z156,Z156⟩,(R u116 Z1025 116),(R u37 Z1908 37),Z2790⟩,⟨⟨(R u65 Z437 65),Z3959,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1191 32),Z2054,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,(R u21 Z1461 21),Z2349,Z3439⟩,⟨⟨Z808,Z4133,Z808,Z808⟩,Z1728,(R Z2484 u108 108),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z4153 u127 127),Z897,Z897⟩,Z1770,(R u116 Z2626 116)⟩,⟨⟨Z190,Z3910,Z190,Z190⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z2829⟩,⟨⟨Z484,Z3984,Z484,Z484⟩,(R u121 Z1271 121),Z2152,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z688,Z4087,Z688,Z688⟩,(R u32 Z1515 32),Z2375,Z3514⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,Z930,Z1818,(R u116 Z2686 116)⟩,⟨⟨Z300,Z3929,Z300,Z300⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u116 Z2897 116)⟩,⟨⟨Z505,Z4006,Z505,Z505⟩,Z1328,(R u37 Z2278 37),Z3337⟩,⟨⟨Z714,Z4105,Z714,Z714⟩,(R u32 Z1556 32),Z2402,Z3604⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z982 91),(R u37 Z1880 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z382,Z3947,Z382,Z382⟩,(R u85 Z1157 85),Z2034,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4024,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u91 Z1424 91),Z2335,Z3412⟩,⟨⟨(R Z749 u16 16),Z4121,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1659,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3641⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,(R u21 Z1044 21),(R u37 Z1912 37),Z2795⟩,⟨⟨Z459,Z3963,Z459,Z459⟩,(R u32 Z1199 32),Z2058,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z628,Z4042,Z628,Z628⟩,(R u85 Z1481 85),Z2355,Z3456⟩,⟨⟨Z816,Z4137,Z816,Z816⟩,Z1735,(R u121 Z2516 121),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z827 u96 96),Z4142,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1752,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z175,Z3886,Z175,Z175⟩,(R u21 Z1057 21),(R u101 Z1934 101),Z2802⟩,⟨⟨Z469,Z3972,Z469,Z469⟩,Z1215,(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨⟨Z647,Z4047,Z647,Z647⟩,(R u85 Z1493 85),Z2362,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z903,Z4158,Z903,Z903⟩,Z1796,(R u116 Z2675 116)⟩,⟨⟨(R Z270 u5 5),Z3916,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R Z2854 u127 127)⟩,⟨⟨Z492,Z3994,Z492,Z492⟩,Z1305,(R (R Z2169 u108 108) u122 122),Z3318⟩,⟨⟨(R Z697 u16 16),Z4093,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1532,Z2383,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,(R u116 Z1847 116),(R u116 Z2692 116)⟩,⟨⟨Z333,Z3934,Z333,Z333⟩,Z1128,Z2018,(R u121 Z2939 121)⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,(R Z1339 u122 122),(R u101 Z2310 101),Z3372⟩,⟨⟨Z719,Z4110,Z719,Z719⟩,(R Z1579 u27 27),Z2413,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),(R u101 Z1894 101),Z2766⟩,⟨⟨Z403,Z3952,Z403,Z403⟩,(R u85 Z1169 85),Z2046,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z605,Z4029,Z605,Z605⟩,Z1435,Z2342,Z3427⟩,⟨⟨(R Z772 u75 75),Z4126,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u101 (R u65 Z1703 65) 101),Z2465,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4146,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1757,(R u116 Z2580 116)⟩,⟨⟨Z180,Z3898,Z180,Z180⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2812⟩,⟨⟨Z473,Z3977,Z473,Z473⟩,Z1224,Z2117,(R Z3210 u122 122)⟩,⟨⟨(R Z665 u69 69),Z4080,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 Z1503 32),Z2368,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z921,Z4162,Z921,Z921⟩,Z1801,(R u116 Z2679 116)⟩,⟨⟨Z286,Z3920,Z286,Z286⟩,(R u21 Z1085 21),(R u101 Z1986 101),Z2862⟩,⟨⟨Z498,Z3998,Z498,Z498⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2207,Z3323⟩,⟨⟨Z703,Z4098,Z703,Z703⟩,Z1544,Z2388,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u27 27),(R u116 Z1860 116),(R u116 Z2697 116)⟩,⟨⟨(R Z347 u69 69),Z3938,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1132 21),Z2023,(R u121 Z2943 121)⟩,⟨⟨Z521,(R Z4015 u127 127),Z521,Z521⟩,(R (R u91 Z1389 91) u123 123),(R u101 Z2317 101),Z3384⟩,⟨⟨Z723,Z4114,Z723,Z723⟩,(R u32 Z1608 32),Z2426,Z3618⟩⟩,⟨⟨⟨Z150,Z3864,Z150,Z150⟩,(R (R Z1015 u28 28) u52 52),Z1905,Z2771⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1187 32),Z2051,(R Z3155 u127 127)⟩,⟨⟨(R (R Z615 u75 75) u108 108),(R Z4033 u127 127),(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,Z1447,Z2346,Z3434⟩,⟨⟨Z804,Z4130,Z804,Z804⟩,Z1724,Z2477,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4150,Z883,Z883⟩,Z1762,Z2613⟩,⟨⟨Z185,Z3907,Z185,Z185⟩,(R u85 Z1068 85),Z1957,Z2823⟩,⟨⟨Z478,Z3981,Z478,Z478⟩,(R Z1232 u96 96),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3302⟩,⟨⟨Z671,Z4084,Z671,Z671⟩,(R u32 Z1512 32),Z2372,Z3509⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z4166 u127 127),Z926,Z926⟩,Z1811,(R u116 Z2683 116)⟩,⟨⟨Z291,Z3926,Z291,Z291⟩,(R u85 Z1105 85),(R u101 Z1997 101),(R Z2883 u64 64)⟩,⟨⟨Z502,Z4002,Z502,Z502⟩,Z1322,(R (R (R Z2221 u75 75) u108 108) u123 123),Z3328⟩,⟨⟨Z710,(R Z4102 u127 127),Z710,Z710⟩,(R Z1548 u96 96),Z2392,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3828,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z374 u16 16),Z3942,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u21 Z1143 21),Z2029,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z567,Z4021,Z567,Z567⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2330,Z3395⟩,⟨⟨(R Z746 u16 16),Z4118,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2435,Z3633⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,(R u116 Z1030 116),(R u37 Z1909 37),Z2791⟩,⟨⟨(R u65 Z440 65),(R Z3960 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1193 32),Z2055,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,(R (R Z1470 u25 25) u61 61),Z2352,Z3446⟩,⟨⟨Z810,Z4134,Z810,Z810⟩,Z1729,Z2485,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4154,Z898,Z898⟩,Z1773,(R u116 Z2627 116)⟩,⟨⟨Z191,Z3911,Z191,Z191⟩,Z1076,(R u37 Z1961 37),Z2832⟩,⟨⟨Z486,Z3990,Z486,Z486⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2164 u108 108) u122 122),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z690,Z4088,Z690,Z690⟩,(R u32 Z1516 32),Z2376,Z3515⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R u65 Z66 65),(R u65 Z66 65)⟩,Z931,(R (R Z1839 u44 44) u52 52),(R u116 Z2687 116)⟩,⟨⟨(R Z323 u5 5),Z3930,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),Z2009,Z2900⟩,⟨⟨Z506,Z4007,Z506,Z506⟩,Z1331,(R u37 Z2285 37),Z3339⟩,⟨⟨Z715,Z4106,Z715,Z715⟩,(R u32 Z1557 32),Z2404,Z3606⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,Z985,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z392,Z3948,Z392,Z392⟩,(R u85 Z1158 85),Z2035,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4025,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u91 Z1428 91),Z2336,Z3417⟩,⟨⟨Z760,Z4122,Z760,Z760⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2459 u16 16) u64 64),Z3644⟩⟩,⟨⟨⟨Z164,Z3879,Z164,Z164⟩,(R u21 Z1046 21),(R u37 Z1913 37),Z2796⟩,⟨⟨Z460,Z3964,Z460,Z460⟩,(R u32 Z1200 32),Z2060,Z3187⟩,⟨⟨(R Z639 u5 5),Z4043,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1482 85),Z2356,Z3458⟩,⟨⟨Z818,Z4138,Z818,Z818⟩,Z1737,Z2537,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z830,Z4143,Z830,Z830⟩,Z1753,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z176,Z3895,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),Z2803⟩,⟨⟨Z470,Z3973,Z470,Z470⟩,Z1218,(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨⟨Z648,Z4048,Z648,Z648⟩,Z1496,Z2365,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z4159,Z906,Z906⟩,Z1798,(R u116 Z2676 116)⟩,⟨⟨(R Z272 u5 5),(R Z3917 u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R Z2856 u127 127)⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,(R (R Z1309 u25 25) u28 28),Z2170,Z3319⟩,⟨⟨Z698,Z4095,Z698,Z698⟩,Z1533,Z2385,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,Z942,Z1848,(R u116 Z2693 116)⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,Z1129,Z2019,(R u121 Z2940 121)⟩,⟨⟨Z516,Z4012,Z516,Z516⟩,(R Z1340 u122 122),(R u101 Z2311 101),Z3373⟩,⟨⟨Z720,Z4111,Z720,Z720⟩,(R u91 Z1591 91),Z2415,Z3615⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3861,(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1895 101),Z2767⟩,⟨⟨Z404,Z3953,Z404,Z404⟩,(R u85 Z1170 85),Z2047,(R u121 Z3137 121)⟩,⟨⟨(R Z612 u75 75),Z4030,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1436,Z2343,Z3428⟩,⟨⟨(R Z773 u75 75),Z4127,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u101 (R u65 Z1704 65) 101),Z2470,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4147 u127 127),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1758,(R u116 Z2583 116)⟩,⟨⟨Z181,Z3900,Z181,Z181⟩,(R u85 Z1064 85),(R u101 Z1939 101),Z2813⟩,⟨⟨Z474,Z3978,Z474,Z474⟩,Z1227,Z2135,Z3231⟩,⟨⟨(R Z668 u69 69),Z4081,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1504 32),Z2369,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,Z4163,Z922,Z922⟩,Z1808,(R u116 Z2680 116)⟩,⟨⟨Z287,Z3921,Z287,Z287⟩,(R u21 Z1086 21),(R u101 Z1988 101),Z2875⟩,⟨⟨Z499,Z3999,Z499,Z499⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2217 u108 108) u123 123),Z3325⟩,⟨⟨Z705,Z4099,Z705,Z705⟩,Z1545,Z2389,Z3568⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z967 91),(R Z1866 u108 108),(R u116 Z2698 116)⟩,⟨⟨(R Z349 u69 69),(R Z3939 u127 127),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1133 21),Z2025,(R u121 Z2944 121)⟩,⟨⟨(R Z536 u27 27),(R Z4016 u127 127),(R Z536 u27 27),(R Z536 u27 27)⟩,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R u101 Z2322 101),Z3385⟩,⟨⟨Z724,Z4115,Z724,Z724⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2429 u127 127),Z3619⟩⟩,⟨⟨⟨Z151,Z3866,Z151,Z151⟩,(R u116 Z1019 116),(R u37 Z1906 37),Z2777⟩,⟨⟨(R u1 Z411 1),Z3957,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1189,Z2052,Z3158⟩,⟨⟨(R (R Z616 u75 75) u108 108),Z4036,(R (R Z616 u75 75) u108 108),(R (R Z616 u75 75) u108 108)⟩,(R u21 Z1449 21),Z2347,Z3436⟩,⟨⟨Z805,Z4131,Z805,Z805⟩,Z1726,(R Z2482 u108 108),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4151,Z894,Z894⟩,Z1763,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z186,Z3908,Z186,Z186⟩,(R u85 Z1069 85),Z1958,Z2824⟩,⟨⟨Z479,Z3982,Z479,Z479⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2142 u41 41) u58 58),Z3304⟩,⟨⟨Z677,Z4085,Z677,Z677⟩,(R u32 Z1513 32),Z2373,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R Z4167 u127 127),Z927,Z927⟩,Z1813,(R u116 Z2684 116)⟩,⟨⟨Z293,Z3927,Z293,Z293⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,Z1325,(R (R Z2222 u75 75) u123 123),Z3331⟩,⟨⟨Z711,Z4103,Z711,Z711⟩,(R Z1550 u96 96),Z2398,Z3598⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z979 91),(R u37 Z1876 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z378 u16 16),Z3943,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1144 21),Z2030,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4022,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u91 Z1422 91),Z2332,Z3397⟩,⟨⟨(R Z747 u16 16),Z4119,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2437,Z3635⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,(R u116 Z1031 116),(R u37 Z1910 37),Z2793⟩,⟨⟨(R u65 Z441 65),Z3961,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1195,Z2056,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z621,Z4040,Z621,Z621⟩,(R u85 Z1475 85),Z2353,Z3447⟩,⟨⟨Z812,Z4135,Z812,Z812⟩,Z1732,(R Z2486 u108 108),Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨Z899,Z4155,Z899,Z899⟩,Z1774,(R u116 Z2630 116)⟩,⟨⟨Z192,Z3913,Z192,Z192⟩,(R u21 Z1077 21),(R u37 Z1962 37),Z2838⟩,⟨⟨Z488,Z3991,Z488,Z488⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2166 u108 108) u122 122),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R Z692 u16 16),Z4089,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1517,Z2377,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,(R (R Z1842 u44 44) u52 52),(R u116 Z2688 116)⟩,⟨⟨(R Z326 u5 5),Z3931,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1110 85),Z2011,(R u116 Z2902 116)⟩,⟨⟨Z507,Z4008,Z507,Z507⟩,(R Z1336 u122 122),(R u37 Z2291 37),Z3341⟩,⟨⟨Z716,Z4107,Z716,Z716⟩,(R u32 Z1561 32),Z2408,Z3608⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,Z989,(R u101 Z1889 101),Z2753⟩,⟨⟨Z400,Z3949,Z400,Z400⟩,(R u85 Z1166 85),Z2042,Z3052⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4026,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u91 Z1429 91),Z2339,Z3418⟩,⟨⟨Z765,(R Z4123 u127 127),Z765,Z765⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3645⟩⟩,⟨⟨⟨Z172,Z3880,Z172,Z172⟩,(R u21 Z1048 21),(R u37 Z1915 37),Z2797⟩,⟨⟨Z462,Z3969,Z462,Z462⟩,Z1201,(R u121 Z2093 121),Z3192⟩,⟨⟨(R Z643 u5 5),Z4044,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1487 85),Z2358,Z3460⟩,⟨⟨Z821,Z4139,Z821,Z821⟩,Z1749,Z2541,Z3691⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
