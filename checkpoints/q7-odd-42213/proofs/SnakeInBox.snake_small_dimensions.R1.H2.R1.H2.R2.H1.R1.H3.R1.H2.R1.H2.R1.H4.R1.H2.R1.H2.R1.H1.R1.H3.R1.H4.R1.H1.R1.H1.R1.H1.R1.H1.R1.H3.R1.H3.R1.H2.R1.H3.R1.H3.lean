import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823216672799) (lf 8255135803) (lf 136354877866086)) (node (lf 10182981059645553131524) (lf 1794253) (lf 3522871) (lf 10182981059645553131524)) (node (lf 29139809902597) (lf 1117012018962530504) (lf 100065222246416) (lf 29139809902597)) (node (lf 106114751783081) (lf 16712016103) (lf 12080627764) (lf 106114751783081))) (node (node (lf 4764917767) (lf 581699) (lf 8389599297) (lf 4764917767)) (node (lf 118209782210711) (lf 5436465223) (lf 3244363) (lf 118209782210711)) (node (lf 88859811084653856798556166) (lf 52232909938719) (lf 126454307012636) (lf 88859811084653856798556166)) (node (lf 1387141674136125476) (lf 1941613) (lf 117660629778496) (lf 1387141674136125476))) (node (node (lf 900812294115631238) (lf 8412670172896167502018) (lf 3375385) (lf 900812294115631238)) (node (lf 1286173) (lf 15101206729) (lf 3318163) (lf 1286173)) (node (lf 483373) (lf 123709958062240) (lf 12080021539) (lf 483373)) (node (lf 16711688361) (lf 16040911055) (lf 16913031292) (lf 16711688361))) (node (node (lf 7674638256168252833928) (lf 8486430125394151096454) (lf 3457321) (lf 7674638256168252833928)) (node (lf 2214830097) (lf 1540282755446358038) (lf 3539315) (lf 2214830097)) (node (lf 15906218125) (lf 130857454854310) (lf 138549740404776) (lf 15906218125)) (node (lf 106115557187741) (lf 2040037) (lf 14228111444) (lf 106115557187741)))) (node (node (node (lf 1597575) (lf 106115691405471) (lf 8523735135) (lf 16644923512)) (node (lf 3691241495) (lf 1053962173398220994) (lf 3547567) (lf 3691241495)) (node (lf 55528894275589) (lf 53332555817045) (lf 136349106503696) (lf 55528894275589)) (node (lf 11879686313) (lf 128108608430249) (lf 117659958689846) (lf 11879686313))) (node (node (lf 11208417415) (lf 1613893) (lf 3187075) (lf 11208417415)) (node (lf 188425) (lf 7449731143) (lf 3178833) (lf 188425)) (node (lf 819750800968704134) (lf 123710025195735) (lf 10470015004) (lf 819750800968704134)) (node (lf 1396146124410372118) (lf 16980484325) (lf 12885778496) (lf 1396146124410372118))) (node (node (lf 112711552966797) (lf 56630687899719) (lf 3522841) (lf 112711552966797)) (node (lf 846764701413228684) (lf 6107603027) (lf 3391845) (lf 846764701413228684)) (node (lf 10994736881380318609442) (lf 6913040483) (lf 1032227) (lf 10994736881380318609442)) (node (lf 136352328220840) (lf 15906709713) (lf 15772221512) (lf 136352328220840))) (node (node (lf 237587) (lf 12101532530700077023240) (lf 3244331) (lf 237587)) (node (lf 123705863954577) (lf 999917878962077846) (lf 3473785) (lf 123705863954577)) (node (lf 4228243495) (lf 1908841) (lf 12080144436) (lf 4228243495)) (node (lf 106115557138589) (lf 2072789) (lf 14362329174) (lf 106115557138589)))) (node (node (node (lf 4630585349) (lf 860289795624386718) (lf 14093884496544365527102) (lf 1925246)) (node (lf 5838921751) (lf 7315529805) (lf 3342661) (lf 5838921751)) (node (lf 1368103) (lf 105181121531399715726917660) (lf 92369446043676) (lf 1368103)) (node (lf 11879653521) (lf 9150634525732254580904) (lf 15772074038) (lf 11879653521))) (node (node (lf 2751537159) (lf 55530236715013) (lf 3260675) (lf 2751537159)) (node (lf 120407194837147) (lf 1712209) (lf 3359063) (lf 120407194837147)) (node (lf 10920940888539839889416) (lf 123710025097375) (lf 109961766567966) (lf 10920940888539839889416)) (node (lf 104465886920854) (lf 16980484269) (lf 12885934144) (lf 104465886920854))) (node (node (lf 113810124972175) (lf 98531217785703672605851654) (lf 3260709) (lf 113810124972175)) (node (lf 86441664369572064459407374) (lf 6107586579) (lf 3457383) (lf 86441664369572064459407374)) (node (lf 3288703013) (lf 13134550210374361710628) (lf 13087604776) (lf 3288703013)) (node (lf 12819325083) (lf 130857454665904) (lf 117661971955796) (lf 12819325083))) (node (node (lf 237573) (lf 8560226109437932765320) (lf 3277107) (lf 237573)) (node (lf 123708011454609) (lf 123709622509781) (lf 3219847) (lf 123708011454609)) (node (lf 11745419407) (lf 66527500755017) (lf 117659824472116) (lf 11745419407)) (node (lf 139101174472861) (lf 1745077) (lf 136354475212896) (lf 139101174472861)))) (node (node (node (lf 13221601413) (lf 12953559217) (lf 8523817057) (lf 13221601413)) (node (lf 47832447049751) (lf 15906480325) (lf 3408201) (lf 47832447049751)) (node (lf 56628540153895) (lf 53332690001999) (lf 116558702215196) (lf 56628540153895)) (node (lf 3959873587) (lf 876643) (lf 12885450816) (lf 3959873587))) (node (node (lf 4899086345) (lf 97926681115943859833552900) (lf 3416479) (lf 4899086345)) (node (lf 120409073901723) (lf 15101206735) (lf 3539287) (lf 120409073901723)) (node (lf 11342766217) (lf 6510338081) (lf 126454441230366) (lf 11342766217)) (node (lf 12953510057) (lf 69826438291535) (lf 15033983072) (lf 12953510057))) (node (node (lf 927837190414786694) (lf 127008023060679) (lf 3227943) (lf 927837190414786694)) (node (lf 8191210140627843072142) (lf 14497259716) (lf 3285391) (lf 8191210140627843072142)) (node (lf 7315365933) (lf 13208364209916567371814) (lf 123156577386536) (lf 7315365933)) (node (lf 68723570860085) (lf 811059) (lf 14227955796) (lf 68723570860085))) (node (node (lf 696325) (lf 745551) (lf 3522869) (lf 696325)) (node (lf 417827) (lf 123709622493385) (lf 3506559) (lf 417827)) (node (lf 1450033) (lf 66527500738601) (lf 12080472116) (lf 1450033)) (node (lf 35738356211743) (lf 2040041) (lf 136354743648356) (lf 35738356211743))))) (node (node (node (node (lf 1106053) (lf 96114251527134608856825886) (lf 2072701) (lf 138553901154406)) (node (lf 1237015) (lf 1695939) (lf 3211583) (lf 1237015)) (node (lf 55528894308389) (lf 6376104027) (lf 105562780467216) (lf 55528894308389)) (node (lf 106114751783057) (lf 15638257865) (lf 105565330604086) (lf 106114751783057))) (node (node (lf 4765048839) (lf 680003) (lf 8389402689) (lf 4765048839)) (node (lf 118209782145159) (lf 6376005711) (lf 3260747) (lf 118209782145159)) (node (lf 88859811120685952352403462) (lf 69825364418639) (lf 10469859356) (lf 88859811120685952352403462)) (node (lf 1499191) (lf 68726792429645) (lf 123158187999296) (lf 1499191))) (node (node (lf 900812294115631236) (lf 1630279) (lf 3408153) (lf 900812294115631236)) (node (lf 103914654638235) (lf 123709085524113) (lf 3342687) (lf 103914654638235)) (node (lf 876589) (lf 123709957996704) (lf 14227767331) (lf 876589)) (node (lf 105565331554472) (lf 16040911023) (lf 1032259) (lf 105565331554472))) (node (node (lf 1204243) (lf 1646665) (lf 3522857) (lf 1204243)) (node (lf 87046201075363972919820304) (lf 1540278906820018198) (lf 3252619) (lf 87046201075363972919820304)) (node (lf 3288719399) (lf 1071984270166769830) (lf 11275321384) (lf 3288719399)) (node (lf 139101174472891) (lf 2040021) (lf 15772336214) (lf 139101174472891)))) (node (node (node (lf 1597587) (lf 106115691372719) (lf 8523735103) (lf 16912449643)) (node (lf 5838725143) (lf 1679437) (lf 3178821) (lf 5838725143)) (node (lf 88255274414894044026257412) (lf 68725718605909) (lf 138548129792016) (lf 88255274414894044026257412)) (node (lf 106114751766673) (lf 15638241481) (lf 123157516910646) (lf 106114751766673))) (node (node (lf 13355901063) (lf 46734412161093) (lf 3195139) (lf 13355901063)) (node (lf 153933775552520) (lf 14966989007) (lf 3211601) (lf 153933775552520)) (node (lf 1035923583082487942) (lf 123710025195679) (lf 92369580261406) (lf 1035923583082487942)) (node (lf 1396149973036613654) (lf 15906676941) (lf 15772155968) (lf 1396149973036613654))) (node (node (lf 918828891648401540) (lf 47833655336967) (lf 3244315) (lf 918828891648401540)) (node (lf 103364831715468) (lf 5704933395) (lf 3457381) (lf 103364831715468)) (node (lf 1532077) (lf 1876069) (lf 98967321215016) (lf 1532077)) (node (lf 4228358203) (lf 130857723298000) (lf 136352864600136) (lf 4228358203))) (node (node (lf 434195) (lf 12101532530700077006856) (lf 3309867) (lf 434195)) (node (lf 123708011454623) (lf 122060287959190) (lf 3506553) (lf 123708011454623)) (node (lf 7449600047) (lf 66527500755045) (lf 13087703092) (lf 7449600047)) (node (lf 139101174472885) (lf 2072757) (lf 125359358771296) (lf 139101174472885)))) (node (node (node (lf 303109) (lf 1581121) (lf 8523849849) (lf 138555109113976)) (node (lf 47830836371475) (lf 7315497029) (lf 3211591) (lf 47830836371475)) (node (lf 30239724216359) (lf 105181121517887267174711324) (lf 98966515908636) (lf 30239724216359)) (node (lf 12953460881) (lf 1925227) (lf 136351656640566) (lf 12953460881))) (node (node (lf 4899020807) (lf 55531042086981) (lf 3293443) (lf 4899020807)) (node (lf 120407060603027) (lf 12396644407632502292496) (lf 3408215) (lf 120407060603027)) (node (lf 10920940892388331929608) (lf 122610245099679) (lf 116558836432926) (lf 10920940892388331929608)) (node (lf 12953510069) (lf 15906480301) (lf 14227767363) (lf 12953510069))) (node (node (lf 96217938911367) (lf 98531217821735768159698950) (lf 3309861) (lf 96217938911367)) (node (lf 88521357615255) (lf 1744981) (lf 3539303) (lf 88521357615255)) (node (lf 4094042157) (lf 1062977070777794724) (lf 109962437656616) (lf 4094042157)) (node (lf 104466222637210) (lf 129757943038128) (lf 123159530176596) (lf 104466222637210))) (node (node (lf 434205) (lf 8560262138234951729288) (lf 3375413) (lf 434205)) (node (lf 864779649745649808) (lf 123709622509769) (lf 3416479) (lf 864779649745649808)) (node (lf 16040452263) (lf 66527500754985) (lf 123157382692916) (lf 16040452263)) (node (lf 139100905971869) (lf 1135043460841767092) (lf 138553498501216) (lf 139100905971869)))) (node (node (node (lf 882795696314450053) (lf 12953559201) (lf 8523817025) (lf 882795696314450053)) (node (lf 47832446984199) (lf 13758931085) (lf 3457353) (lf 47832446984199)) (node (lf 56627600613383) (lf 69825498701911) (lf 117658213859356) (lf 56627600613383)) (node (lf 3691405331) (lf 1007723) (lf 13087801408) (lf 3691405331))) (node (node (lf 4899282953) (lf 117111747322053) (lf 3547567) (lf 4899282953)) (node (lf 120409073868947) (lf 123709085556937) (lf 3178845) (lf 120409073868947)) (node (lf 11879653541) (lf 6510223393) (lf 136350046027806) (lf 11879653541)) (node (lf 16711688375) (lf 69826438291503) (lf 16643981379) (lf 16711688375))) (node (node (lf 927837191354310790) (lf 118210990497927) (lf 3309863) (lf 927837191354310790)) (node (lf 1318945) (lf 1761367) (lf 3342703) (lf 1318945)) (node (lf 15906250925) (lf 13208337187768711561254) (lf 125355600674856) (lf 15906250925)) (node (lf 33538661785629) (lf 679987) (lf 15772319828) (lf 33538661785629))) (node (node (lf 696373) (lf 12175328519692063703106) (lf 3359031) (lf 696373)) (node (lf 29140078370853) (lf 136904298930389) (lf 3539327) (lf 29140078370853)) (node (lf 26941055115281) (lf 57731139051561) (lf 15772057652) (lf 26941055115281)) (node (lf 69823350956087) (lf 8523849851) (lf 138553766936676) (lf 69823350956087))))) (node (node (node (node (lf 1597573) (lf 96114251522628260181950494) (lf 8389501021) (lf 15436071014)) (node (lf 3691175955) (lf 1794255) (lf 3350935) (lf 3691175955)) (node (lf 55528088969221) (lf 14967070875) (lf 116557896908816) (lf 55528088969221)) (node (lf 12953460911) (lf 15638257833) (lf 13087719478) (lf 12953460911))) (node (node (lf 10134560903) (lf 1614019) (lf 8120967233) (lf 10134560903)) (node (lf 819742003734659206) (lf 7449747535) (lf 3293515) (lf 819742003734659206)) (node (lf 127005338443943) (lf 69825364418591) (lf 136349911810076) (lf 127005338443943)) (node (lf 1396149973036711974) (lf 68726792429613) (lf 125357211287616) (lf 1396149973036711974))) (node (node (lf 112710479126669) (lf 47834058006599) (lf 3473689) (lf 112710479126669)) (node (lf 87971467575436) (lf 15101206673) (lf 3514795) (lf 87971467575436)) (node (lf 483375) (lf 1013431976446263456) (lf 16643981347) (lf 483375)) (node (lf 136351657132200) (lf 1076488969238724782) (lf 1597566) (lf 136351657132200))) (node (node (lf 188435) (lf 40136939708425) (lf 3162411) (lf 188435)) (node (lf 106113677910173) (lf 1540282755446259734) (lf 3375481) (lf 106113677910173)) (node (lf 4228259887) (lf 127558852591782) (lf 100067638165556) (lf 4228259887)) (node (lf 139100906021021) (lf 2039989) (lf 136353804124246) (lf 139100906021021)))) (node (node (node (lf 106662426886276) (lf 106115691372703) (lf 8523604031) (lf 16913358972)) (node (lf 3691175943) (lf 5436448837) (lf 3227973) (lf 3691175943)) (node (lf 810742502202318980) (lf 53332555767885) (lf 9664708624) (lf 810742502202318980)) (node (lf 12953460909) (lf 15638241449) (lf 125356540198966) (lf 12953460909))) (node (node (lf 13356032135) (lf 55530505183301) (lf 3227907) (lf 13356032135)) (node (lf 10404369013426366930962) (lf 14027448463) (lf 3375445) (lf 10404369013426366930962)) (node (lf 1384489) (lf 123710025162959) (lf 98966650126366) (lf 1384489)) (node (lf 12819292327) (lf 15906676909) (lf 136352327729216) (lf 12819292327))) (node (node (lf 918828892453732493) (lf 56630687948871) (lf 3490079) (lf 918828892453732493)) (node (lf 1302559) (lf 6107619411) (lf 3539301) (lf 1302559)) (node (lf 128655344124076) (lf 13134568226422340206660) (lf 100066832859176) (lf 128655344124076)) (node (lf 4094124083) (lf 130857723297968) (lf 138551887888456) (lf 4094124083))) (node (node (lf 696339) (lf 128106595147973) (lf 3326251) (lf 696339)) (node (lf 123705863938193) (lf 118761685827734) (lf 3539321) (lf 123705863938193)) (node (lf 7449468943) (lf 57731273498697) (lf 109963242962996) (lf 7449468943)) (node (lf 106115557073053) (lf 1876181) (lf 126458870415456) (lf 106115557073053)))) (node (node (node (lf 565253) (lf 11806208975238779502624) (lf 8523849825) (lf 16644030584)) (node (lf 47832446984211) (lf 7315628109) (lf 3342663) (lf 47832446984211)) (node (lf 56628003282983) (lf 1826911) (lf 100066027552796) (lf 56628003282983)) (node (lf 3691421747) (lf 893035) (lf 138550679928886) (lf 3691421747))) (node (node (lf 4899020805) (lf 97926090784102505085681668) (lf 3326211) (lf 4899020805)) (node (lf 120409073885339) (lf 123709085573321) (lf 3473751) (lf 120409073885339)) (node (lf 10920940892388331913224) (lf 1004422578034032798) (lf 117658348077086) (lf 10920940892388331913224)) (node (lf 12282405033) (lf 9298226494919463764140) (lf 14228676692) (lf 12282405033))) (node (node (lf 113810124955783) (lf 118211393167559) (lf 3326245) (lf 113810124955783)) (node (lf 8191210140627843104918) (lf 6241820741) (lf 3178861) (lf 8191210140627843104918)) (node (lf 7315267629) (lf 1892455) (lf 116559507521576) (lf 7315267629)) (node (lf 1548349) (lf 1007667) (lf 125358553464916) (lf 1548349))) (node (node (lf 696349) (lf 647245) (lf 3391797) (lf 696349)) (node (lf 303139) (lf 136904298930391) (lf 3359103) (lf 303139)) (node (lf 16040452239) (lf 57731273269289) (lf 125356405981236) (lf 16040452239)) (node (lf 139100905906333) (lf 2039929) (lf 15033417824) (lf 139100905906333)))) (node (node (node (lf 4764803079) (lf 869299194305052832) (lf 8523620417) (lf 4764803079)) (node (lf 118208171532435) (lf 15906480269) (lf 3490121) (lf 118208171532435)) (node (lf 56628540203047) (lf 53332690001951) (lf 123155772080156) (lf 56628540203047)) (node (lf 92484965266054652776169490) (lf 1941739) (lf 109964048269376) (lf 92484965266054652776169490))) (node (node (lf 110512261111943) (lf 125907840344261) (lf 3383707) (lf 110512261111943)) (node (lf 837756402579759250) (lf 14027432137) (lf 3277149) (lf 837756402579759250)) (node (lf 11879653513) (lf 123709622460577) (lf 138549069316126) (lf 11879653513)) (node (lf 12953493673) (lf 13503516619794991923246) (lf 16644595832) (lf 12953493673))) (node (node (lf 44533509529617) (lf 127008023109831) (lf 3375401) (lf 44533509529617)) (node (lf 2214846481) (lf 52232641372183) (lf 3482023) (lf 2214846481)) (node (lf 11611185293) (lf 131407143297191) (lf 15771959336) (lf 11611185293)) (node (lf 68723570810925) (lf 1666398938913718322) (lf 136353669906516) (lf 68723570810925))) (node (node (lf 3557007365) (lf 1695949) (lf 3473719) (lf 3557007365)) (node (lf 24741763391493) (lf 136904298930377) (lf 92368640737296) (lf 24741763391493)) (node (lf 35737416572945) (lf 66527500509225) (lf 136351522422836) (lf 35737416572945)) (node (lf 69823216705591) (lf 8389615707) (lf 15301853284) (lf 69823216705591))))) (node (node (node (node (lf 1204359) (lf 106115691405495) (lf 16980476092) (lf 16643981419)) (node (lf 5838659603) (lf 1794243) (lf 3522881) (lf 5838659603)) (node (lf 55528894341157) (lf 14899962010) (lf 15771762704) (lf 55528894341157)) (node (lf 106114751766697) (lf 136904835915977) (lf 116560447045686) (lf 106114751766697))) (node (node (lf 11208351879) (lf 1630403) (lf 3162371) (lf 11208351879)) (node (lf 270359) (lf 6375989319) (lf 3342667) (lf 270359)) (node (lf 127005875364007) (lf 105785658228184424664121374) (lf 138548935098396) (lf 127005875364007)) (node (lf 1396149973036711958) (lf 13429788191944845393964) (lf 126456722931776) (lf 1396149973036711958))) (node (node (lf 95118293049477) (lf 56630151028807) (lf 3490073) (lf 95118293049477)) (node (lf 103364831715482) (lf 5839167571) (lf 3375461) (lf 103364831715482)) (node (lf 876603) (lf 123709555343520) (lf 16912449571) (lf 876603)) (node (lf 136352328237224) (lf 16040960209) (lf 116561655005256) (lf 136352328237224))) (node (node (lf 10403111059) (lf 12101532526851584983048) (lf 3195179) (lf 10403111059)) (node (lf 123705863954589) (lf 122060287959238) (lf 3408249) (lf 123705863954589)) (node (lf 7449485359) (lf 130857387475110) (lf 105565196386356) (lf 7449485359)) (node (lf 106115557138605) (lf 2072805) (lf 138552827412566) (lf 106115557138605)))) (node (node (node (lf 73733) (lf 106115691307167) (lf 69826438225983) (lf 1032299)) (node (lf 5838659591) (lf 6241787981) (lf 3293509) (lf 5838659591)) (node (lf 1026919682631073957) (lf 68725718556749) (lf 86871887822876) (lf 1026919682631073957)) (node (lf 12953460905) (lf 15638012073) (lf 126456051843126) (lf 12953460905))) (node (node (lf 1122313) (lf 55531042054213) (lf 3252619) (lf 1122313)) (node (lf 102815008792731) (lf 16040845519) (lf 3391829) (lf 102815008792731)) (node (lf 10920940892388331929636) (lf 123710025162911) (lf 100066161770526) (lf 10920940892388331929636)) (node (lf 12282290327) (lf 16980484301) (lf 138551351017536) (lf 12282290327))) (node (node (lf 96217938927759) (lf 56630687883271) (lf 3326241) (lf 96217938927759)) (node (lf 52231030448159) (lf 5839151123) (lf 3359079) (lf 52231030448159)) (node (lf 1417261) (lf 13134568226422340206628) (lf 105564391079976) (lf 1417261)) (node (lf 12685107355) (lf 130857723101360) (lf 13422805064) (lf 12685107355))) (node (node (lf 3557007379) (lf 7969930299079227113608) (lf 3178801) (lf 3557007379)) (node (lf 123708011454621) (lf 122060220711062) (lf 3187075) (lf 123708011454621)) (node (lf 11879702695) (lf 57731273498665) (lf 116560312827956) (lf 11879702695)) (node (lf 139101174472877) (lf 1876149) (lf 15772418144) (lf 139101174472877)))) (node (node (node (lf 11074117765) (lf 12953575601) (lf 8523849793) (lf 16912466044)) (node (lf 47830836371463) (lf 15906513101) (lf 3375433) (lf 47830836371463)) (node (lf 30239321546759) (lf 53332690034775) (lf 105563585773596) (lf 30239321546759)) (node (lf 3959857203) (lf 909419) (lf 12214845494) (lf 3959857203))) (node (node (lf 2751602697) (lf 97926681079912863791333380) (lf 3350935) (lf 2751602697)) (node (lf 102815008776339) (lf 14027448521) (lf 3490135) (lf 102815008776339)) (node (lf 11879653543) (lf 1843297) (lf 123155906297886) (lf 11879653543)) (node (lf 16711606453) (lf 1957999) (lf 14362894422) (lf 16711606453))) (node (node (lf 113811198828687) (lf 127007486189767) (lf 3211559) (lf 113811198828687)) (node (lf 8191210140627843104910) (lf 1531274456545771588) (lf 3244399) (lf 8191210140627843104910)) (node (lf 4094009381) (lf 13208364209916567371846) (lf 117659019165736) (lf 4094009381)) (node (lf 33539064504349) (lf 811091) (lf 126458065109076) (lf 33539064504349))) (node (node (lf 434181) (lf 745549) (lf 3473717) (lf 434181)) (node (lf 319523) (lf 136903762043081) (lf 3383707) (lf 319523)) (node (lf 8781505959783715618958) (lf 66527500738633) (lf 126455917625396) (lf 8781505959783715618958)) (node (lf 1564735) (lf 25233924200) (lf 15772450916) (lf 1564735)))) (node (node (node (lf 2617434119) (lf 565315) (lf 8389599329) (lf 2617434119)) (node (lf 118209782145171) (lf 1062963875027648652) (lf 3162443) (lf 118209782145171)) (node (lf 88858040197222780681601030) (lf 69825364451415) (lf 125354795368476) (lf 88858040197222780681601030)) (node (lf 1482805) (lf 1958123) (lf 116561118134336) (lf 1482805))) (node (node (lf 110512261111941) (lf 117111478853765) (lf 3277077) (lf 110512261111941)) (node (lf 981886983818403986) (lf 15101206733) (lf 3211615) (lf 981886983818403986)) (node (lf 385069) (lf 123709958062288) (lf 10604232734) (lf 385069)) (node (lf 16711688373) (lf 13503584176538449985582) (lf 16912449603) (lf 16711688373))) (node (node (lf 7674638256168252850312) (lf 7896134315035445444742) (lf 3408169) (lf 7674638256168252850312)) (node (lf 4362346527) (lf 1540282755446358086) (lf 3359091) (lf 4362346527)) (node (lf 15906349229) (lf 130857454854342) (lf 136350717116456) (lf 15906349229)) (node (lf 106115557187765) (lf 2072825) (lf 138552693194836) (lf 106115557187765))) (node (node (lf 5704687645) (lf 1679555) (lf 3506487) (lf 5704687645)) (node (lf 55528357437477) (lf 1117015867454570708) (lf 98965710602256) (lf 55528357437477)) (node (lf 11215908654132681342992) (lf 15638257893) (lf 138550545711156) (lf 11215908654132681342992)) (node (lf 69823216672815) (lf 8389615675) (lf 15772467302) (lf 69823216672815))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8230cc24905bd 0xe24138461b858e 0x187627984c88713 0x110421e84b105c9) (w 0xa6c025461f8156 0x12c627b84b08537 0x13dc23d4497892e 0xa22311c4410c43)) (q (w 0xb82312c3310656 0x6540d3462787b6 0x13d2315c0990c53 0x95417444f589ee) (w 0xfac309462d865a 0x3ac29e462f87ca 0x532318c5f30b5e 0xd5a319c209041e))) (q (q (w 0x3ac2d646358692 0xcfa31bc5f10a76 0x137c1ee46398582 0x137425a44df887a) (w 0x13cc25744b589a2 0x18f612c82ec8c77 0xb6231fc1870299 0x11ec0d2423b8476)) (q (w 0x1906160834688f7 0x190e1f283df0afd 0x1772322c3a9080d 0x19261ef864787d2) (w 0x192e1f583e90add 0x9ec23584c10949 0x10dc23644a58292 0x13cc23a446d8292)))) (q (q (q (w 0x16f62de800c8c9b 0x133a327c3af080d 0x11ac0a444cf89ee 0x2ce059830688d7) (w 0x6261d8818907a5 0x11d623a84f308bd 0x11a427bc4e30859 0x13dc25046518002)) (q (w 0x68227bc27b0002 0x13cc24c4653832a 0x2c41834499895e 0x19560ca81a489e7) (w 0x7960f281f50299 0x10d20fac10306a1 0xf5c1a64435886e 0x10e425784c905ae))) (q (q (w 0x10e626284b6886f 0x12de17284af88fe 0x4de0b781370251 0x1272264c4af0351) (w 0x108c2d8449d898a 0x112621d84488847 0xf8c32bc4150bc1 0x196e11782d68cb3)) (q (w 0x232ec0750a25 0x11ea216c42f085a 0xdc286442f887a 0x11ee03d8658887b) (w 0xf341e882970769 0x16040df84228cb3 0x2bc06a4423882a 0x108e23d84228cbf))))) (q (q (q (q (w 0x11ee2b6822f0ae9 0x1202231c43b08c5 0x10ec23c44818876 0x11e632881488877) (w 0x692234c4690291 0xec133465187b2 0x1286250827a8cc3 0x185a0efc1df0299)) (q (w 0x1d4294466387be 0x126e26e849a8ccb 0x1ec32e4667888a 0x19ae04481aa8cd3) (w 0x2336c41d0a9d 0x198a213c429084e 0x1ec2bf4429883a 0x10a42d781bf0cc7))) (q (q (w 0x19be100866a8853 0x10a621183df0851 0x1182338c1bf0b5d 0x19ce222846189ba) (w 0x2aa264c4c905c5 0x7e40d54675811a 0x19e6045852e8cef 0x6a233dc07b0ac9)) (q (w 0x108c2ef467d832a 0x108e1ef842907c6 0x10a6081837b0261 0x2aa023c0470195) (w 0xc6c2b146678cce 0x1cc293467f8aae 0x1a0e05880c68d03 0x77a02cc17100b1)))) (q (q (q (w 0x1ec2e941df83ce 0x1a1603d85e083cf 0xf942c0468787c6 0xa5c1e646878d0e) (w 0x5c402d429787a2 0x92419282e480b7 0xb8c1eb83568d13 0x126624c826a8d17)) (q (w 0xbb2346c32d05cd 0x19a42b7468f813e 0x7840f6814c8d23 0x125e24b826683c3) (w 0x14b2349c2bb068d 0x18962b5857b0c4a 0xd12268c4dd09a1 0xd1a34ac2b9065a))) (q (q (w 0xca41a04697857e 0x132e26e84ca8d33 0x177a0e9c0af03a5 0xb041e844dd8826) (w 0x10d4000469b8716 0x1a762098596886b 0x121a34fc34906b1 0xd241ad44878912)) (q (w 0x532350c2490913 0xa6a351c1ef03c6 0x9c02d40198032 0x9e013805880b7) (w 0x98202cc39f0789 0x89c12f4261844e 0x896112824084bf 0xed2120c2f30c59)))))) (q (q (q (q (q (w 0xe541d3429b873a 0x47e07b811e874f 0x482091c0f70245 0x3e40ce40f781ee) (w 0x48610f823881f3 0x94a0cec21f046d 0x88412842378442 0x9461cb83be8473)) (q (w 0xef211ac21f0469 0x3d40854253872e 0x42e1b686a081eb 0x21dac08b0d11) (w 0x10ac00043bd8866 0x62188000877f 0x5221e2c4650291 0x11c407c414988ce))) (q (q (w 0x10ae24f827a81f3 0x9ea218c4a304f5 0x13841ee427b894e 0x10ce262844687bb) (w 0xf12223c4c50899 0x13bc21543c589de 0xefe27883be8857 0x11620a4c4f10291)) (q (w 0x138c246444d89c6 0x114626c845088b3 0x10c2000c4d90001 0x1304247443189b2) (w 0xef626083bc88cb 0x113a22ac48508a9 0xa0c006444f890a 0x89e113800c8507)))) (q (q (q (w 0x3213fc27f0019 0x15440064287850e 0x11c62da800c88cf 0x32242c59b0019) (w 0x1714006448d8b82 0x127e2db800c891f 0x32251c5850019 0x15ac00644a78b72)) (q (w 0x2e0058288801b 0xa22002c0050511 0x2c2de40098012 0xa2630480050012) (w 0x1292260c481034d 0xd441ca81550526 0x92c21644c5869e 0x136617082e5059e))) (q (q (w 0x13862e783770bf9 0x138e2ea83770b8d 0x1084277c41b0c2d 0x154615c833e89e3) (w 0x15ae2b683770ae9 0x16162fd83770b99 0x13da2cdc48b0469 0x185227bc2cb0592)) (q (w 0x46c23c45b5882a 0x60c0a64115822a 0x21421641838316 0x16de08c869e8317) (w 0x69a199c33309e5 0x21604285b98336 0x10fa2e0c3db034d 0x8bc135443f8002))))) (q (q (q (q (w 0x45c0d445c58076 0x14004848e8c5b 0x2340c546898c22 0x62e04481a6811b) (w 0xe9a350c1f70439 0x1a961ca842b09aa 0x5fe0bf83c508dd 0xe9a215c42b0951)) (q (w 0xf641ad43a782aa 0x12a60d9859688df 0x16c2040c43f0101 0xd6a21fc5970366) (w 0x58c34f46a78042 0x132c27446a982ce 0x132e1a483f7069e 0x1aae0f581e90a4d))) (q (q (w 0xfda00fc01f0d4d 0x13b2219c43309d6 0x1a9e1fb80ab0892 0x185a356c3eb0c2d) (w 0x1ab2357c419083e 0xfda20fc41f0832 0xc4a274c46109d2 0x10b425e806d00d2)) (q (w 0xd32034c4a10862 0xec1344295852a 0x10c609381b08627 0x4c225ec0310ce9) (w 0xfac2d740138026 0x1ab624e84ea8ceb 0x1652358c4190bc1 0x532359c1b307d6)))) (q (q (q (w 0xb417746b5830a 0xa4421b46b78362 0x13a40994291851a 0x13a60c9850c886f) (w 0x1ae61ca83990699 0x89a35dc0890351 0x49c1b046bd8016 0x2424f46bf8786)) (q (w 0x127e2f1800b000a 0x178e12d80a305d9 0x9aa360c2c905ad 0x1852361c4450936) (w 0x101a362c415083e 0x46409846c78762 0x107c362862e8d93 0x16dc154835a883f))) (q (q (w 0xaa608c834906de 0x22405586230cdd 0x1b1620a86128c47 0x107a269c48109a5) (w 0x10bc22e441f87ca 0x18440058688885f 0x1b2e0f9864e8d13 0x1ad2339c6730155)) (q (w 0x10542fd46b5831a 0x20c12182ee8d9b 0x95412d86bc8d9f 0xd7c0b981288d7b) (w 0x1d428d412986ca 0x14d604485348da3 0xe8e11683a30699 0xa9615282a106ad))))))) (q (q (q (q (q (q (w 0xd1233bc0890ced 0xeac1e946d3856a 0x5cc1ae812a8dab 0x122c0ce4173805a) (w 0x924172435d884e 0x21c04784348917 0x1b5e250827b09b2 0x1b6617284b506ad)) (q (w 0x1a2a36dc4b506b5 0x4aa345c4b1099e 0xb041e9412b82de 0xcb415a833e82df) (w 0x1b761608344856b 0x16ca36fc09105c5 0x105c2e146e180f6 0x1b961f185b28dc7))) (q (q (w 0x1b92373c2b10685 0x1b7a372c56900f6 0x170a374c2230442 0xfac2df86eb8826) (w 0x12c427283f68ddb 0x8fe11f82d88ddf 0xd7a378c2c50685 0x15c06c425784ae)) (q (w 0x1bd619783408de7 0xab61a282ad01b1 0xd0a356c6ad07ed 0x7c420346f7862a) (w 0x1bce19886f28df3 0x1b8437583e90b7d 0x69a370c6ed0ad2 0x130425c46eb83ee)))) (q (q (q (w 0x8040ca818a8983 0x1bee07783428ddb 0xae173802b05d5 0x1b8c2cc81bf0dc9) (w 0x16641ef85be8b33 0xa417b82ec8b33 0xbde01c80aa8053 0x16ea371c37d07ed)) (q (w 0x31a2ccc5990dc2 0xfda370c0ef03d2 0xca418346e586f2 0x1bfe0fd81a68dfb) (w 0x964094802906c9 0x7cc3224029870e 0x96609683908253 0xb8a1c3c26105cd))) (q (q (w 0x1c0611182210dde 0x432381c44d0245 0x189c0d4410d82ba 0x14005847082bb) (w 0x18fa382c5db0012 0x7fc25241818302 0x7cc28b463f83fa 0x1c1e31381a68a2f)) (q (w 0x1c2625886210122 0x12c40d4802305c5 0x26c27684e50902 0x11fc21c861a8e17) (w 0x42c25a82e48e1b 0x104c2a244b58492 0x1c4611783508e1f 0xd1a389c4130a91))))) (q (q (q (q (w 0xf8c2a14715858a 0xfac38985468e2f 0xd1a2a2c3e50a8a 0xb0417c871381de) (w 0x151403d85408e33 0x15041f485428a83 0xaac1a345438a8e 0x151617c83468557)) (q (w 0x150438b45478582 0xebc15f83d28a83 0x193e0f8864e8e2f 0x15242a185410e1d) (w 0x12261b584888a83 0x132a2a1c36b0d3d 0xbcc15a44cb86d6 0x17161bd85c48a93))) (q (q (w 0xe02080030085 0xa42020c36f0b6d 0xc3413d4043851e 0xd240fa428f8612) (w 0x19400f847883eb 0x4bc0d081650396 0x118c21d86550352 0x150408c81950902)) (q (w 0x4bc0a981a08523 0x654231843b0522 0x10bc09741538232 0x4641b786a902d6) (w 0x1941de42918082 0xd440d48015003e 0x117c22e861d0c42 0x40c1a48599032a)))) (q (q (q (w 0x7e2a0811906de 0x1962cc800f02a5 0x8d41fe82cb07b9 0x99414983a7077a) (w 0xd441a784c50022 0x4bc00e8065099a 0x119426a801f0262 0xaa42cc846b078a)) (q (w 0xd2408c836f06b6 0xe5c08181950522 0xf72008c5410082 0xf720a9c40105a2) (w 0x11641ff823509ee 0x150414984a10d4a 0x109c164859a846b 0x8d4200815307ba))) (q (q (w 0x99414981550022 0x1942668351069e 0x1041cb82a90b32 0xd6c098801d025e) (w 0x15041a4811906de 0x8bc24c82d68023 0x15041ae4065858e 0x8d614c840682a7)) (q (w 0x99631084b102b9 0xd041a182c10601 0x72c0e681a48533 0xb2632883588553) (w 0xd5a0b3c16702ca 0xcfa165c3490492 0xb82168c2c105f2 0xde42b14309810e)))))) (q (q (q (q (q (w 0xd660a880f486af 0x244372826509c9 0xe9e377861a86bb 0x184a1e2c4130c21) (w 0x104c2fa43dd8b6a 0xaae155834087fb 0x6aa1ffc2bf0685 0xb82200c2010132)) (q (w 0x8e2190c08b0642 0x1e421a842f892a 0x1b4055801d08cb 0x8c23244798a82) (w 0x11e406781ab010a 0x120422484b10dbe 0xfdc1d384ed09ca 0x2162a0808b058e))) (q (q (w 0x150418f83230949 0x22c06f80aa819f 0x4562a0811488cb 0x2213c541084d) (w 0x15041df40018a82 0x10d62a08434877f 0xef2216c5410859 0x150423543bd8a82)) (q (w 0x11b62a0846c88d7 0x522234c54108d1 0x150426c41498a82 0x5fe2a0817e88f3) (w 0x202034c54100d1 0x150404640818a82 0x12662a086d6811b 0x3da252c5410c7d)))) (q (q (q (w 0x9ea22dc3bd08b6 0x1cc28c44c5886a 0x87226cc07b09ab 0x12820adc15f02b6) (w 0x69a0afc319062e 0xb8218cc1950122 0x183227bc3250116 0x40c09a45418826)) (q (w 0xd84016835e8b37 0x46432a402d873e 0x16d61ce840686bf 0x2aa2dbc1190cd5) (w 0xf1430645f581ba 0x17dc1f0860907ce 0xd7608c835c878b 0x150231fc1190265))) (q (q (w 0x16d610c86110b6a 0x133c1af840b0081 0x4bc328c45d0c42 0x11aa335c1190206) (w 0x7c148815903b2 0x187426781a1069e 0x4bc22f845d0c9a 0x4640ca860d0206)) (q (w 0x6fc2c883df0af6 0xd241c981790376 0x18242ae83c506de 0xfac306401f8b6a) (w 0x7e0c7801e825f 0x68209bc1bb026d 0x40c0ca813508ea 0x7c1c085fe8523))))) (q (q (q (q (w 0xd8401681368727 0x7c2ff839f0726 0xb621a842e803f 0x7e00f85b50c11) (w 0x184209bc09505c1 0xe4e00f85ab0836 0x120404885c10dbd 0xf1627284b109da)) (q (w 0x10be24482dd0355 0x5660ab8159069d 0x16ac20b83df0c19 0x18441c98609003e) (w 0xe4e1b7866a803f 0x6921c3c02b070d 0x139424084cf08de 0x11be08c83f709da))) (q (q (w 0x120408c842f06b9 0xd7627284cf09da 0x136a217c03b0269 0xf32128c25108da) (w 0x11b600f839d073e 0x11b223ac1030341 0x1ab413443f987f2 0xfe420c860888db)) (q (w 0x4ba26dc5ef0c22 0x10a42bd812f8826 0xc4c12183670222 0x13b42758463093a) (w 0x17242ae803b07ee 0xdfc1c183850bee 0xda41fc86090c22 0xe7c1e782b1079a)))) (q (q (q (w 0x15022aec01f073a 0x150611785db07d2 0xfe4304812f0c21 0xe342a085f6825f) (w 0x17241e683f90c12 0xe741cf83cf0582 0x1ec2ed4541803e 0x9ac2a0839107da)) (q (w 0x15ec1fb84eb093a 0x17242838039025e 0x157426d82c1058a 0xf341e783690562) (w 0x184400f839d073e 0x68200fc3f90c12 0xc2c360412f832e 0x10ac1594197845e))) (q (q (w 0x46c12784888617 0xe4601d826a8237 0xe7623481170859 0xe7e043808f0869) (w 0x4ca1e6c2c5079d 0x8e400ec01d0046 0x10d4171849507f3 0xefa215c0310152)) (q (w 0x10ac2498133022e 0x1b430d82a707f2 0xb1c04886df00f2 0x93c17143f98dd2) (w 0x1b02215c39f086a 0x124413d819d0606 0x8cc14a82d6833b 0xa5606d83428467)))))))) (q (q (q (q (q (q (q (w 0xe6c0a380f909bd 0x51e20d856281f3 0x9cc13882c105fd 0x12261f584f08737) (w 0xe7c21a801d05c5 0x3e61cc80f8803b 0x10c35c830300d1 0x1714117865b0496)) (q (w 0x139c30e863b058e 0xa9c03c84eb093a 0x9ec0cb823880d3 0x10c35c8435092a) (w 0xb42e2822f00d2 0x1274273861d0c76 0x1b403c82a709d6 0x16540d985ae8087))) (q (q (w 0x65e0f5851680d3 0x4c409a81630245 0x1a4209843e8473 0xd0a1ccc48907d6) (w 0x8c098443f8586 0x1246047803105c6 0x80a249c1b30b29 0x9ec0cc84830642)) (q (w 0x6a41df816b081e 0xd74020842b0466 0x12041a481190236 0x139c30e863b09da) (w 0xb1c36f82a7099e 0x139425880910c36 0x46e036807907ee 0x52406784830405)))) (q (q (q (w 0x3fc04281650466 0x6ac1ec81990266 0x1c2c01884910496 0x120408d8043022e) (w 0x187431d84ed08c6 0xb1c36f82a709ce 0x139425880910c36 0x1a840d5408587ee)) (q (w 0x12f408b817901b6 0x8bc0f4804307f2 0x1ae42d485230082 0x186c03a8085072e) (w 0x16641cc80910dbe 0x118c30e84b1099e 0x139c27284810892 0x122416383f709da))) (q (q (w 0x153c0d9854c8083 0xa62021c0410912 0x19fc2ac408581de 0x33e18a82db010a) (w 0x144208dc4130ac5 0x24430d8075019e 0xb4c1fb84e50962 0x1042a7804307ea)) (q (w 0x104c2d740418912 0x14a409485fc8087 0x16940cb8644819f 0x52620985b08253) (w 0x3d4099813f0245 0x16ba099c23906b2 0x852094c1290292 0x50409f8157040a))))) (q (q (q (q (w 0x185a09fc35901ea 0x106c067c0cf0842 0x4a602080750252 0x1be40d983a90b19) (w 0x12a20a0c1b30a2a 0x1d40a080690826 0xe9c04881290426 0xa8c13d40698082)) (q (w 0x40a980f90626 0x21c048821f073e 0xe2c138408785ba 0x10842d841298586) (w 0x57c0ce83110646 0x10d403a84e70c76 0x3e421384bb085a 0x1b416384e50002))) (q (q (w 0x67c048808f00f2 0x127416a82670606 0xb7405483f709d6 0x55e20d86748283) (w 0x9d4187830d064e 0x22c03483030282 0x1e403683bf097e 0xaca0a0c041011e)) (q (w 0x16c409f813502fa 0x54c13c831f0626 0xb74045808702be 0x3e42558483085a) (w 0xefc1de84530002 0x4fe0cf8091011e 0x22c193841302ad 0x54e04783bf097e)))) (q (q (q (w 0x54c18d84250b61 0xb5c09f827504ee 0x139402082c70282 0x18ec2768463090e) (w 0xfdc275849d09ce 0x29c036807900d2 0x3bc29b40a98152 0xc8c254413f81ca)) (q (w 0x12a20a0c30304f6 0x50416b8087063e 0x23c048819f058e 0xc9c20986b2810f) (w 0x12a20a0c27704ea 0x2a404381410636 0x421a84bf01f2 0x1040cf82c7077e))) (q (q (w 0x1274273863b09ca 0x1e403483f709d6 0x22c047809100da 0xd6424840878b32) (w 0x7622a801d086a 0x16a413d830f0ce9 0x407a84908153 0x12c40a180f908a2)) (q (w 0xc9c20d80a88003 0x1b4380801d0986 0x104276846300f2 0x21c17182a7033e) (w 0xc0c16384e50962 0x414783f700d2 0x7403482e3054e 0x1e403680870e02)))))) (q (q (q (q (q (w 0x13b423184e50962 0xb1c0cf804107ee 0x3d60d181c68153 0x14a2054c3f50152) (w 0xa6207cc64503e6 0x149c2f9850b01da 0xdc1fa85fd01f2 0x9ec18785b108ca)) (q (w 0x112416d82d30002 0x1b4380801d00ea 0x118c27284b100f2 0xb1c0cf83f709da) (w 0xec2db802c81f3 0x37c23281f9097a 0xc7419280f90b62 0x112424083030152))) (q (q (w 0x1a417182a7062a 0x1e403680870e02 0xfdc27684e50962 0x19d2016c2c70082) (w 0x114c09940a98826 0x92c1df83bd08ae 0x9dc0ce803b0492 0xa9c05480df864e)) (q (w 0x74261806905c6 0x1e403680870e02 0x13b423184e50962 0xfdc273863b033e) (w 0x3d42d48041058e 0x106c06f40a987ea 0xa9c273863b0002 0x1c0400e84c305c6)))) (q (q (q (w 0x1394258807900da 0xb1c1fb84ed08c6 0x1a41fa80a901ea 0x60cf8041010e) (w 0x9ca054c3390155 0x1674054802f0716 0x16942d4827b0456 0xb8c15382430892)) (q (w 0x1b40438701003a 0x118c27284b100f2 0x8a40cf804109da 0x139c31d802d05ae) (w 0x1a418b82c707ee 0xb6c000833705fe 0x421282d307ea 0x37421f85028003))) (q (q (w 0x13b422480ab01b6 0x18ec16b822b0b3a 0x2a616383f709ce 0xbc01b81290a05) (w 0x9ec115859d0152 0x90c2d285a90b46 0x118c380801d05c6 0xb5c114819f09da)) (q (w 0x12c419084e70c76 0x7616383f709ca 0xc9400e8075019d 0x1040168001063a) (w 0xa9c0368079062a 0x1394258808705c6 0x603482c707ee 0xfbc28f80850bd5))))) (q (q (q (q (w 0xc5416d82d307ea 0xfbc2fe401d80ea 0x1a4000801d0636 0xfac2b040018082) (w 0x600085630826 0x72200ec4130ac1 0x1602016c3f50002 0x2bc35a40418826)) (q (w 0x15fc0f8821d018e 0x14b42b2820d027e 0x1ec3348041003e 0xb41d3808b0122) (w 0x106c2c0402d8002 0x159a043c07b00d3 0xb4c1fa8087010a 0x15cc334831505b6))) (q (q (w 0x1042bf40a980f6 0x4054802c8083 0x2a60f8821c805b 0x1ec067c4190b01) (w 0x159a000c02d0002 0x1c0c234402d8836 0x4e007801281bf 0x10a07ac4570471)) (q (w 0x104c2bf40438836 0x4a60ec812e81f3 0x432097c4a90b01 0x2542dc4017802e) (w 0x43600f814c812b 0x1962099c01f0c65 0x7c0f24141803e 0x53600f81de8287)))) (q (q (q (w 0x1a8a0a9c01f03c1 0x7c0024157803e 0x57e00f8182800b 0x2a004c01f0011) (w 0x7c35a400b803e 0x5ae00f86bc82cb 0x3200fc01f0301 0x3a4378400d800a)) (q (w 0x606005848c82fb 0x16c20c1c1b50b05 0x20cbc001037a 0x159a0c1c183037a) (w 0x1ec2c0419d80f6 0x143a0cbc197036b 0x4fe09f851d01d6 0x3600580090019))) (q (q (w 0xb4c2b980850cd1 0x77e0de81b48393 0x786002800b08cd 0x6020f2c349069d) (w 0x65a0c0c0050012 0xd420cbc3eb09e2 0x65c0da41f38692 0x7e6075852e832f)) (q (w 0x159a101c1b90b61 0x40c185650372 0x60c04883a68307 0xb041c783d08307) (w 0x78600481e0840b 0x3da10ac2070219 0x10640cb40f782d2 0x8ae2098196843f))))))) (q (q (q (q (q (q (w 0x19d20fcc1f90b15 0x7242b34233837a 0xb6c18a822b0466 0x60c10f800107ea) (w 0x60e10582148003 0x10d20e4c4190ae5 0x210ac06d00f2 0x603d81970836)) (q (w 0x14920cbc2b90685 0xf0c1b0421f80ea 0x8ce36d86de8457 0x65a11cc3310511) (w 0x2c414442718662 0x9d624b86de84e7 0x1bc213bc6c30155 0x105c2d640ed81da))) (q (q (w 0xeac11e835284f3 0xa9e20b8614851f 0x9a2159c4050699 0xaec14442c38072) (w 0xb5e20b861285ab 0xaac19582bf0511 0x167216ec3470682 0xc9438642e3882e)) (q (w 0xbfe04882010c56 0x312181c2fd0db9 0x10742f940c58162 0x93c12684c4861b) (w 0xc46260861a849b 0x1bfa139c27301a9 0x97c1b34317832a 0x2b605680d084bf)))) (q (q (q (w 0x131c23184cf0021 0xd24081834f099a 0x80418840d1832a 0x7ac3344311864a) (w 0x6ec2b241eb83e2 0x1d4288431b837e 0xc9e0e9810c863b 0xf4219cc0eb0a55)) (q (w 0x74c0b243538782 0xc421acc21d03a7 0x55c10e43118132 0xd5e1ab85fc86bb) (w 0xde42a5436787ce 0xf9c2ad43978aea 0xe7e1f385f88733 0xf7c03d83eb0af9))) (q (q (w 0xf7c03d857c874f 0x4b41f383968753 0xe5e000807b07d6 0x3bc10e81d1018d) (w 0x15dc1e1810d0cd2 0x8142ba818906d6 0x15cc0c783e70582 0x106403d854b0ada)) (q (w 0xfac1cb800106d2 0x24404581f8872f 0x10161b5860487f3 0xe5c00081df06cd) (w 0xab20f5c1eb074e 0xf9c2b542ad8662 0x98c1d4800100f6 0x6760ce83eb03d6))))) (q (q (q (q (w 0x6720f5c2b706a5 0xf04344419d87d6 0xe041c185ca856f 0x2c4024828886a7) (w 0x95a024c0c70196 0xdbc0f243678782 0xe5e25782e083cb 0x682018c0310155)) (q (w 0x5d412f40fb81f6 0xa3a029c05700a6 0xdbc0fa41758716 0x97e1c1836683eb) (w 0x18fa147c2cd0641 0x884126432186e6 0x14e0b88052849b 0x3420b3c11d02cd))) (q (q (w 0x40c00840d186de 0x5c61b682ca8023 0xb2e26784610021 0xd6a11cc32b0471) (w 0xf64264435b89a6 0x1002119c0910466 0xd9e1928099072e 0xd0a1cbc0e70685)) (q (w 0x18121d4c0e70472 0xd021e0c56306e6 0x10142fe44018656 0xe9c043819c880b) (w 0xf7c2ee408787d6 0xe9e0dd8586833b 0x362207c3c307a1 0xa62028c33100a2)))) (q (q (q (w 0x1096382841d8656 0x75e0eb81db08d5 0xb840ff82cf08b5 0x1664258870904ca) (w 0x8c17241db8122 0xf460c983d0884f 0xc0207ac3bf01e9 0xa7438282ab04be)) (q (w 0x21406380cb060a 0x14640f880ef0df2 0xc60478030810b 0x244132842703b5) (w 0x24433c408f8962 0xc7c16682e083b7 0x10b404b847884bf 0x4de1678136812f))) (q (q (w 0x7fe0ff81130ca9 0xef2132c09b0c59 0x1c12037c06f00fa 0x1bc0eb407d8162) (w 0x193c03e80c680df 0x1764037851904e2 0x65423a406f83aa 0x756039852480fb)) (q (w 0x7120ebc0730a29 0x1cc29441c5833e 0xaae1eb82de84e3 0x80404c84b70c55) (w 0x12042588706884f 0x10ae1fb84ed09ca 0x79426684630025 0x4641b7810301a2)))))) (q (q (q (q (q (w 0x34633685628027 0xd6a0f2c66704d1 0xf6c26481a907ae 0x46408542338466) (w 0x264100842a8217 0x8c41a84099864a 0xc62082c37b020a 0x38417b42318816)) (q (w 0xd46192842685ef 0x92430c84090c69 0x244119435b86da 0xf3a119c1190492) (w 0xfa435843cf80b2 0xfa42e98649010e 0x5643524409810e 0x7d423a84cb045a))) (q (q (w 0x7d61a483770206 0x7d4116c1b30add 0x161c1dc83db059a 0x100c085817106b6) (w 0x13b421d85550b66 0x133c25884e70c3a 0x17541bb83f709ca 0x1ba085c08707d2)) (q (w 0x7fc0ca81a104ca 0x3ac04385b30206 0xb6c039808480df 0x14ca042c08707d2) (w 0x21c2aa809900de 0xfdc276843b0902 0x175c042864a80df 0x17742e385e10216)))) (q (q (q (w 0x42e20483e9010e 0x5c62cf841b0bc1 0xfa404385dd0216 0xf14205868a8217) (w 0x7d627280910492 0xc642068077011d 0x13b427281f50902 0x167c0de856f07ee)) (q (w 0x21c1f485e10836 0x15ba047c12d06ee 0x6e42cf41f5837a 0x23c2c385e10836) (w 0x1774085808707d2 0x21c1f485d50b8e 0x42e0cf81c2811f 0x8ca047c3df011d))) (q (q (w 0xf9c04741c386ea 0x8ce039856e811f 0xde42f0806f0811 0xfa404385550baa) (w 0x21c32480870c96 0xe8437c84d480df 0x40c0dd85dd0996 0x9961f480870aaa)) (q (w 0x6ec13280850bad 0x1754204806f0b0e 0x161c11683e9010e 0xf9c1f4808700de) (w 0x67404383e902e2 0x11aa037c08707d2 0xc6408e83bd03fa 0x6e4238858700c6))))) (q (q (q (q (w 0x93c1cd803d007e 0x150c31a82290486 0x120430e84cf069a 0x139c27281070212) (w 0xb6c1fb84cb09da 0xe3c1fa85d90b66 0x17541b583490742 0xedc1c7816f03ea)) (q (w 0x106c2cf818f040a 0x23c204806f0bc2 0x109201ec08707d2 0x17c00c403f81d6) (w 0x4e402d80c90712 0x14641b280ef016a 0x14cc1a880730486 0x4340dc8587007e))) (q (q (w 0xf0c2b7870502ae 0xf42eb83eb03d6 0xe3c10287170312 0x106c2cf818f0582) (w 0xfa416d83f50bc2 0x1bc204808f010e 0x661f380870c92 0xb7a01ec38303d5)) (q (w 0x25a01fc2210446 0x10d202dc4790126 0x160202fc07700d6 0xdc42e74063837a) (w 0x924330406f8c0a 0x23e19c854e810b 0xc22049c091062d 0x1ec2ec4097859e)))) (q (q (q (w 0x47610d84068213 0xe7209cc0ef0681 0xa8c155416f8226 0x2340d44189854a) (w 0x654035807702de 0x196c1bd82b2811b 0x30c05e419d845e 0x73e0698067039e)) (q (w 0x179437e80d305d5 0xf7c1a08647010e 0xba4121846c83d7 0xe427186fd01a6) (w 0x171c1f385050ba2 0x7ac00c82b107d2 0xb0419f834101d2 0xbac36841eb867e))) (q (q (w 0x640f5830701a6 0x15c2069c34101ce 0x1afc08641eb80f6 0xb9c01580a504c2) (w 0x101c1d883c905d6 0xa1437e80b50186 0x2cc069833f0682 0x2cc04381ea8167)) (q (w 0x34c1a080f307d6 0x2ce19f82c50c72 0xf241e381af06c1 0x19c0e780a5080e) (w 0x1bf41c382eb0056 0x3bc33440c3850a 0x2ce1a080b307d6 0x34c19f80c30681))))))))) (q (q (q (q (q (q (q (q (w 0x34e00c85d08187 0xb0406180b307d2 0x1b3c13440b3867e 0x13ac224849d0156) (w 0x171c01c83f709da 0xac419e82c10532 0x141406e83f50166 0xd0c07781708187)) (q (w 0x30e29980ed0186 0x30c07383330531 0xf9c27140c387ea 0x642e882f301e7) (w 0x30e1f480b30186 0x30c28d80730ae1 0x8ca0b8c3eb0032 0x5c4178851907d6))) (q (q (w 0x1ada061c0b30186 0x43c00d82870146 0x74402683e7044a 0x2f614080bd0296) (w 0x43e0c184310219 0x98408781ef0d8d 0x1c03380bb05de 0x6e4001c003017a)) (q (w 0xa1407580f101de 0xbcc17886fd07d6 0xa003c3290166 0x1bf437883eb050a) (w 0xca405982f305e2 0x57c1ae40038372 0x9c0d8404f809e 0x83405080d9009e)))) (q (q (q (w 0x872013c2850172 0x2d40b283b10306 0x9c00181f10df2 0xe00383290dfa) (w 0x1e2b780870ae1 0x9e28280390b8d 0xfa41f5807b000d 0xc1f480d30006)) (q (w 0x1e19681968007 0x3bc065829d0e0a 0x1cc28c81f10df2 0x10a40b18134809f) (w 0x15ba050c1030076 0x6cc1f485d1009e 0x1352027c0030032 0x6cc2b840b581de))) (q (q (w 0x2e6027808700f6 0x13a05dc32f0685 0x3205ec1b30cd2 0x32c14e800700f6) (w 0x2f40f886f901de 0x2e402780030366 0xbcc19686d28007 0x13e01b85f4800f)) (q (w 0x2e624f80870e09 0x2ca05ec2bf0019 0xcbc05240b38652 0xc173810f85da) (w 0x4d617980b302d6 0x2cc09a82b50011 0x86c11a413585e6 0x1a4c15d802504de))))) (q (q (q (q (w 0x96c176825b05e6 0x1409a827f05e6 0x6436240258016 0x57e00780aa826b) (w 0x123a07dc1dd01f5 0x21c2c341638836 0xcac06141718b12 0x6be1db86d8832f)) (q (w 0x18620e7c1bb0b3d 0x15c20f5c2cd063e 0x10642de41ef8032 0x11cc165847683e3) (w 0xbd417341f5832a 0x1b403c83bc8437 0x88e196802a80db 0x184a015c3290055))) (q (q (w 0xc6404042298032 0x1b22040c599012a 0x19cc21440958076 0x974346422d8076) (w 0x8d619482ea8467 0x5ba127c4f10b61 0xdf421741d983b2 0x486146812084b7)) (q (w 0x1212ec3df073d 0x18920b5c16b04aa 0x9561a08347057e 0x159a130c4170b01) (w 0x5ac1764265882e 0x2f615c80bc84df 0xa661a083470652 0x98632182610acd)))) (q (q (q (w 0x15ba14cc0ef0531 0xa6428983e300ea 0xa62151c2610533 0x3ac12a429985ea) (w 0xc6c08c83670a5a 0x152c2b782c705fa 0x15b40e1831a854b 0xf8c0e0854b054a)) (q (w 0xa6614c85710aee 0x162152c1ef01f1 0x87202cc3cb030a 0x6640b742ab82a6) (w 0xace0e0854a82df 0x190a15dc0910635 0xb2e2c0857d082a 0x50202cc05907a5))) (q (q (w 0xb3e0a981ed0786 0xb3c1ec86eb0439 0xb7e201834b033a 0x69c0d5814f02dd) (w 0x15d2173c1f70266 0xc6c2a582df07c2 0x15b403a85130382 0x18ec30e825505fa)) (q (w 0x186c25c84b30902 0xe041f1856f058e 0x15f42c082990c86 0xaec06682cb0ae6) (w 0xc6c2be42558afa 0x4441db83608577 0xaec100866f0822 0x12e421c848109f2)))))) (q (q (q (q (q (w 0x954296808b0c36 0xe041f1856f07f6 0x15f42c082990c86 0x31a12ac2cb0ae6) (w 0x19a4063c0af02a6 0x12e4224804f0a5a 0xf8c2b780910c36 0x64c27f8165030a)) (q (w 0x15f412a818f0a96 0x19720a9c57d0636 0xf8c2b7815301de 0x54e2be82cb0ae6) (w 0xb2c2b982f50545 0x1b9c03242558afa 0xec2ba837b062a 0x9d4125821480cb))) (q (q (w 0x194187827b0576 0x15e42b4837b0076 0x15b4191831f0c86 0xc0c23d8575058e) (w 0xc54192852d01d6 0x15bc12a857102a6 0x15cc2be858107c6 0xf842be82b30596)) (q (w 0xaf436a40658afa 0xd4019842c82a7 0xd603282648067 0x1a4c00642558c86) (w 0xbcc05980ef056a 0xfa434841ef83de 0x15f42b9802d03de 0xb62c084030c86)))) (q (q (q (w 0x100c32180cf0af9 0x4cc193402d805a 0x50e0a186f90762 0xd20f7c1930799) (w 0xd6016857f0826 0x3e2016c02d01f1 0xfd412a426587d2 0x9540e4857c84ab)) (q (w 0x954132857c8393 0xca4196800c84ab 0x6261508188801b 0x602132c2f709fd) (w 0x104c2f042758656 0xa8e209848e8533 0xace20b84150b45 0x20200bc017053d))) (q (q (w 0xf140d5815f0046 0x13b422484810122 0x20610a84948047 0x54a028c0e900a1) (w 0xdd404240e98716 0x460ca8010810b 0x11e204ac3750129 0xfc02d4153807e)) (q (w 0x17341b88602807f 0x180c1b585fa80b7 0x856021824e82bf 0x3e214fc087037a) (w 0x104c2ca42b5810e 0xad603d82b48577 0x6d215ec29f036a 0x21c15d429f853e))))) (q (q (q (q (w 0xeac00b81748577 0x5d61f782b4802f 0xcdc318841d0a79 0xcdc09f8342856b) (w 0xedc0c9869a8597 0x13e402784110a16 0xf5438484390882 0xc4410085af0c36)) (q (w 0x244043841b064a 0xb6c27882b485bf 0x1a2215ac3f505a6 0x41b482b704ae) (w 0xfbc00b425782ea 0xaf41608257047a 0x8f60ba8664802f 0x16c212bc32b072d))) (q (q (w 0x21c18284f10dc2 0xaf437d824e857b 0x5d400b823d036a 0x16c200bc2c1010e) (w 0xa7c1e0417583be 0x5c15d81b58002 0x10c0de8560847b 0x104c17f82df0afe)) (q (w 0x21c15a829f810e 0x5c0da823d0826 0x8f62098604836b 0x104c1e084f10405) (w 0x6d400b80870002 0x21c0dc85ae8407 0x180c1b9856109e2 0x40438203056b)))) (q (q (q (w 0xad20dac1b5002e 0x80e0438001002e 0x60415786310685 0x63c0748205053e) (w 0xb0419b80430836 0x180c1b98561036a 0x80c2ca8001002e 0x6d60438617010e)) (q (w 0x5d60da842102e9 0xf02101c3150df5 0x104c00b800102ea 0x104c2024017836a) (w 0x400b808702be 0x17ec1bc856082bf 0x6e4108815a82eb 0x52e0a5825701de))) (q (q (w 0x14a4031c07f00c5 0xf4c15b829b0296 0x87203fc3c3031e 0x3bc16780c903a2) (w 0xa7408680630a52 0x8141e1807f0766 0xda4043818f07a6 0x57c00b82c10002)) (q (w 0x40438357049e 0x4cc19a4063802e 0x3bc16786fb043a 0x1fe1e983b30502) (w 0x1fc064c0750a4d 0xf4160836905b6 0x5d40af8043031e 0x18c2098001002e))))))) (q (q (q (q (q (q (w 0x52c064407f810e 0xf0c03f81810536 0x63c1e98205007a 0x18c209804302ea) (w 0xb040008369010e 0x158200bc15f002e 0x158a01ec5cd06fa 0x16c42e7837d03be)) (q (w 0x404384f10826 0x6f43314063802e 0x18c30b803d0086 0x600b8001010e) (w 0x5e037841300b5 0xf60e681cb034d 0x194c098800f03e9 0x3e08181190ca2))) (q (q (w 0x1582021c32d0aa1 0x1ec2ef405b8032 0xfd4317866280c7 0x1fe1f1806f8bbe) (w 0x166a043c0390a15 0x20411b410d86f6 0x118403b80108103 0x6a4008c47d09a2)) (q (w 0x1fc00086128297 0x17cc20c861282b7 0xc320afc61702b6 0x57c331867102b6) (w 0xa7414d415b8c2e 0x194130415f82c2 0x1b4235406587ea 0x5861be831280db)))) (q (q (q (w 0x5d603280690af9 0x1020dac08b05c9 0x159c032857d0006 0x33c2b9404182ea) (w 0x106032857d0082 0x159a067c1c90b01 0x1a6032857d00d2 0x33c03486fb0cd1)) (q (w 0x7bc132851282eb 0x10441d7864f076e 0x62c20983d50afe 0x3429682010112) (w 0x13d40ba8315065e 0x13b427284810892 0x33c12a856f07ee 0x1604020856500d2))) (q (q (w 0x160415280650afa 0xa92006c0650afa 0x33c032857d0652 0x30c1f3847a8083) (w 0x3e406780650afa 0xfdc275849d04d6 0x2f427f80390082 0x15b400682b1058a)) (q (w 0x1604032857d019e 0x1604032857d005a 0xb601a8580801b 0x15f42b583e701f1) (w 0xb4006858100ca 0xe406e86a6801b 0xd603d800c805b 0x174201cc14d0019))))) (q (q (q (q (w 0x1961f4804180f6 0x194034c3eb0019 0x1962f484130bce 0x3205ec0730019) (w 0x88c00440c3837a 0x24435340cf8056 0x536178869881f3 0x5ba0bac4170b49)) (q (w 0x56c2ef416f8336 0x6fc006415b8bce 0xde01b817e8337 0x56a0a5c1190295) (w 0x17842e884150032 0x10542ca41bd80f6 0x66c1f181bc8393 0x7fc15480368397))) (q (q (w 0x3c098839502aa 0x4c1c986510022 0x3e08c810306de 0x4e0e482130d9a) (w 0xd7a01bc07b0b0d 0x19c18340118022 0x4c603d85d480cf 0xf8c1ef80130d09)) (q (w 0x175a009c1bb07c2 0xf8c009815580f6 0x4e0e081bb0052 0x4c0e4c07b0aa9) (w 0x66c0e081cb07c6 0x72e03d85c68027 0x72a0e6c219059d 0x4c0cd81df87c6)))) (q (q (q (w 0x175c01485d08027 0x19040f3402987c6 0x7bc17e81e683df 0x66c00983e30396) (w 0x79e03d86568027 0x6f403d80b50ba5 0x3bc0eb40b58026 0x6f40f3858a837b)) (q (w 0x3c34241bd8b2a 0xa20ebc1310426 0x6f416d81d700f6 0x4c0ef83df016a) (w 0xf8c0dd81c907c2 0x52a009c19b0382 0xcac2794029832a 0x52e0d9800c816b))) (q (q (w 0x1a040dec41304e1 0xbcc389800d0393 0x75e0d980030582 0x77e006866909a9) (w 0x79e03280010531 0x56a0f7c2f9047d 0x7d600181e783ce 0x62f480010bc1)) (q (w 0x75e0eb81ef03e9 0x14a20f7c1b30179 0x7be38c81ef0826 0x7bc29384930179) (w 0x7d438c80030346 0x7be151848c817b 0x27c347823502d5 0x904004416b85e6)))))) (q (q (q (q (q (w 0xae17980a30056 0xac001816b03dd 0x178a015c1d7017a 0xecc1e740bd85e6) (w 0x81c0c1820b02ca 0xb641f941ef84fa 0x5cc074829704da 0x6c434780030256)) (q (w 0xb0417981ef0366 0xd5405e827f013e 0x8f430140bd8372 0x3a6179863d0006) (w 0x3a4051809f04fd 0xbe411d409f817a 0xac04f81f50147 0x173a015c01303ae))) (q (q (w 0xc04fc5cd0826 0x31c0b2402b8056 0x19205ec0e5030a 0x10642b140c78032) (w 0x4ae20b858281d3 0x1a120b9c2f50165 0x1ec2cf41b3882e 0x7be20b85e083af)) (q (w 0x320d9c1b303ad 0x105c03f41f5883e 0x8160db800c83ff 0xd2103c41703ad) (w 0x1ec23841bf837e 0xf7c0d9807e8417 0x6dc00683e30367 0x19ec2c341b78376)))) (q (q (q (w 0x8661f281b707c6 0x32111c3e50069 0x98c009423787ca 0x26c12582e48477) (w 0x69c0b781aa8137 0x7740ec416f8b32 0x24429a41d98b32 0x188405381a883bb)) (q (w 0xec0ca842908ba 0x8f607586f4814f 0x8ec1f181b3046d 0x8ee03982368367) (w 0x1be1f183df00dd 0x174a120c1c10aa9 0x1c12127c22307c6 0x1a641f182330d2e))) (q (q (w 0x1462119c2f501de 0x88c127823307c6 0x1fc10382368447 0xf8c343822307be) (w 0x8da111c23b0846 0x1061f182230082 0x44c2cc808d08d1 0x65404886210352)) (q (w 0x44e053822c811b 0x4220d4c41500dd 0x57a084c23707c6 0xb141e9806107c2) (w 0xf7c2aa80270322 0xec01783e30366 0x67c0ef80e700f6 0x872013c3e3046e))))) (q (q (q (q (w 0x11cc0bc862105ce 0x7341bd807d0522 0x29a017c5990baa 0xf842ea802f03b2) (w 0x105c2cf81c10aaa 0x77c07380270156 0x67c03d806b00ee 0x86404883df046e)) (q (w 0x10403786870212 0x3ec046402787c6 0x9042cf402f832a 0x24c0fe802f00f6) (w 0x110432686210632 0x8dc1f180270886 0x1bc34381090432 0x1a1c0d4824f0082))) (q (q (w 0x4c17140278702 0x1a1c03781b3004e 0x14c418885c6804f 0x7040898554805f) (w 0xf841b185d50222 0x90c27d8411076e 0x80419283510902 0x81c04885330dda)) (q (w 0x6540d9802f07f6 0x1bc343802707c6 0x1ec10c82370082 0x32013c381046e) (w 0x6fc2aa402f83d2 0x1a5c0f0404187c6 0x22401640618d2a 0x155c209805a80df)))) (q (q (q (w 0x16e020855f0ac6 0xb0403ec2f3068d 0xfa400e405b80b6 0x157c18e85550ac6) (w 0x7602d80ef0082 0x1a0c06281ed0095 0x32025c28101ca 0x105c2b1405b87e2)) (q (w 0x24e020854f011b 0xd2053c3e30aa9 0x782062c31d0d96 0x5cc17a80c50086) (w 0x24c2b04043814e 0x2342b040438086 0x1042a785570032 0x51c2af40438086))) (q (q (w 0xddc1cc408d8086 0x13f404482f70866 0x3bc078808f0a22 0x742a680610aa6) (w 0x104c2b080030166 0x157c046854f0ac6 0xfac01a401d8086 0x741788555006b)) (q (w 0x46c2b080190aae 0x156200ec0430abe 0x342021c01d01d2 0x157c00e85590082) (w 0xfbc006401d8086 0x10e317800c8083 0x32030c6ab0019 0x9c2eb400d8dc2)))))))) (q (q (q (q (q (q (q (w 0xf8c2e8408d8bba 0xd1a047c19b00f6 0x1c179869905aa 0xf8c0a485ac800f) (w 0xaa049c3e90b5e 0x8fc2de40a784c6 0x6ec17985e3014e 0x29c051816a814f)) (q (w 0x31616b8614814f 0x29c04983e909dd 0x31405380930842 0x29c1f4809307c6) (w 0x29e1f4848c8127 0x9ba062c69d0b29 0xbcc06780a5046a 0xb42049c0a30126))) (q (q (w 0xbaa049c093065e 0x24c005832900ce 0x19e17980a30a92 0x1682049c0e707fd) (w 0x23c2f240a3811e 0xff42f9408f80ca 0x7742c440a58d5e 0xc402f40cf83b6)) (q (w 0xbcc05980248063 0x17e1d78549004b 0x1524012811d0d25 0x23a012c2f300be) (w 0x1792012c0250032 0x2fa02fc5cb0916 0x15c37980d7013a 0x87405481e302ae)))) (q (q (q (w 0x63c02bc32d050a 0x27603d85dc811f 0x70400e40a987d2 0x1ec04680290167) (w 0x224054825d07d2 0x20c0fb82ac817f 0x34c014801105ea 0x14cc07581c1003a)) (q (w 0x2a403d80bf011a 0x11c205fc3e904ba 0x2bc05b804d0036 0x4ec00f813d00aa) (w 0x36406a8051030e 0xcc4075827d00ae 0x83c0a184d88037 0xd2c11280830036))) (q (q (w 0x6e1f4802504fa 0x6c31481f7011d 0xddc1fb84ed0902 0x2fc06380eb017e) (w 0x68c0e283e90a66 0x178200dc0bf07ea 0x120400d801f8dda 0x2fc1bb83f709da)) (q (w 0xf9c2ea401b87d2 0x72c03d83e90036 0x72a00dc3e9004a 0x3ca026c02507d2) (w 0x961f4802500f6 0xfa41b6807b0119 0x9412e804d004a 0x1361948288804b))))) (q (q (q (q (w 0x1362028c3df0151 0x7c29940558c9e 0x15403d8705032e 0x6c1fb84ed0902) (w 0x6e1f48051004a 0x1a200fc0c30039 0xdc423740258036 0x15e0c7801c80ab)) (q (w 0x123a046c1630909 0x29c105408f882e 0xbd4087821a815f 0x89c10281f5094e) (w 0x9fc24682870172 0x29e05780a70506 0x28205bc4190269 0x88404040a186f6))) (q (q (w 0x2e607283588103 0x7205fc38d0039 0x6e400e40c3870a 0x76092801c818f) (w 0x712068c12d038d 0x4b408540d3825a 0x123c05381f081ab 0x129c012808c81af)) (q (w 0x29c2de848d01ae 0x29c0b185bc811b 0x29c0a58484814f 0x236057808d0946) (w 0x6640bf40a78546 0x120403786770d76 0x232057c3f709da 0xf8c23840d78826)))) (q (q (q (w 0x35c2de40d980f6 0x15a06bc48f01b2 0x23206cc179021a 0x16f40cd8485011e) (w 0x1bea046c0a701ae 0x13ac24e85c50562 0xcc413a408f87ee 0xe4419d80e2814f)) (q (w 0x96c038801502f6 0x13b42758463093a 0x3f41be86a707ee 0x7ec10084a501ee) (w 0x1c240a980330492 0x4dc04d815d05ca 0x9ec22784a1089a 0x1884048825f0b32))) (q (q (w 0xf6c20681a6802b 0x5600a86210122 0x142c17b80b50a4d 0xae415f82c50302) (w 0xce29e85f3052a 0x56a038c43305ed 0x10cc01940b580b6 0x1fc3098315064a)) (q (w 0xca06bc5e70122 0x2dc29e85f3014e 0x80412280150516 0x12c438482e505c2) (w 0xfd430583f709ca 0x185a00ac5e70866 0xef4305846b03fa 0x17ea019c5bf00ee)))))) (q (q (q (q (q (w 0x56c08380a787da 0x38c019842a81c7 0xfdc27284b1012e 0x40c05340338bce) (w 0x115c0ad8033023e 0x1dc04b85bf077e 0x179c1fb84e50962 0x7cc149834e8067)) (q (w 0x182c12683ed0bf6 0x29a071c15b0bce 0x48c01e846902b2 0x56c30581a101c6) (w 0xb94273861d0902 0x10b417082cd07ae 0x25c2df83bf08ae 0x1394258862700ee))) (q (q (w 0x179c1fb84ed0876 0xee431a40338066 0x136196804c807b 0xeac02b80bf07a5) (w 0x18c405d40bf857e 0x4205dc3370a7a 0xd3a007c00f03f6 0x174a008c3a5020e)) (q (w 0x38e052803507d2 0x292073c0c70b29 0x38c20c85e107d2 0x30c00e822a814b) (w 0x38c03d81f4803b 0x46416440a5814a 0x139426784ed0902 0x106c01a85e081c7)))) (q (q (q (w 0x94001858681d3 0x29407480350b3e 0x21c134403587d2 0x852043c2b1058a) (w 0xd403140e9806a 0x180c0e1859480c7 0x12c404d803281e7 0x19f418c816909ca)) (q (w 0xfdc27684810122 0x26e07783fe8067 0x3a207bc3f501a5 0x3bc15540fd803e) (w 0x24002808c820f 0xd400b40058016 0x18c20986848013 0xd40f380a48017))) (q (q (w 0xd426e85e0802f 0x27e01a809e811b 0x4260de80350d01 0x21e3018249010d) (w 0x181428682490585 0xac403280870826 0x4e437d80ed05e2 0xfdc275849d0212)) (q (w 0x27c0748035014a 0x12043c00b0012 0xcb4194810b8d2e 0xcc2ca410f85e2) (w 0x1814048848a8227 0x19408984130b2e 0x3bc18a84b1021e 0xfdc084808709ca))))) (q (q (q (q (w 0x2404f8035014a 0x8f2043c0e90016 0xd4062410985e2 0x14f4037850a818b) (w 0x44e2098664821f 0x18c410e807500c1 0x464190866f02f2 0x29419b86170c06)) (q (w 0x118c240808d0426 0xec01a83f709da 0x27c00480c501fa 0x199208dc0e9010e) (w 0x14fc075821d005e 0x5e40b38151015e 0x181408c80950642 0xec08d84130c1e))) (q (q (w 0x120404680a501fa 0x139426784ed08c6 0x21c004809f07ee 0x7a057c0c501d2) (w 0x1b207ec0e9010e 0x841dd81510332 0x38c19081a50356 0x180c08c809500aa)) (q (w 0x120423186170c16 0x8601d83f709da 0x59c0a8819904a1 0x38c19081a5048e) (w 0x181408c809500aa 0xec01084130c1e 0x166405781f701fa 0x13b42318481011a)))) (q (q (q (w 0xd41fb84e5099e 0x860628009013e 0x8202ac08900e1 0x3a2010c08700b6) (w 0x42a036c021018e 0x1c61788695029a 0x294043c0ef0d01 0x48204ac0e9006a)) (q (w 0x17412d810d0202 0x1284185803108b2 0x584146818904f6 0x19412481eb010a) (w 0x31c01d809500e2 0x118c25884cf093a 0x13b427284eb0892 0x16fc305860307ee))) (q (q (w 0xd405283370c2e 0x84004809f01d2 0x1262018c00b05a6 0x17630c82cd00ee) (w 0xa3415881890dee 0x194124808502c2 0x170c00580a500e2 0xc420986050c1e)) (q (w 0x127427284cf0962 0x27c00483f709d6 0x3bc138400980da 0xc4209800900db) (w 0x840a580e9014a 0xcc4002400981d2 0x1cc01140218802 0xcc1fb840d01ae))))))) (q (q (q (q (q (q (w 0x185c04f80a5066e 0x19403182d3006a 0x8c1f685848047 0x18c01a80a500e2) (w 0xd407480a5010e 0xc601a80e901ce 0xd9435f81ad020d 0x40c2fd803386fe)) (q (w 0x90c125819301ea 0x149c03b80970a16 0x22c192804f036a 0x241aa80e900e6) (w 0x1124032803b0b7e 0x139425884ed08c6 0x1c401185950dc6 0x2940318617012a))) (q (q (w 0xd404f803106fa 0x49c0298176810b 0x14e10681070786 0x21e2ca80710d02) (w 0x14f404380d9014d 0x13b40118463010a 0xec04a86e300e2 0x294031803106fa)) (q (w 0x27c00480e9006a 0x14a400e81068047 0x120418c807303ee 0xfb4270401d80ae) (w 0x19400e84ed07ee 0x104c052800b00e2 0x31407480090046 0x104c07480a500da)))) (q (q (q (w 0x7607480c70046 0xcc2fe403181ee 0x90c12580f50206 0x1434076831505ca) (w 0x22c03b802d00d6 0xd5407480530a7e 0x8c20985c30012 0xc40d1803b06fa)) (q (w 0x12c4276846300ca 0x2c03886e309ca 0x9c400e809f014a 0x14fa005c0230826) (w 0x20c294802d017a 0x10dc08881b100e6 0x5e40c684e90306 0x8c20980e90016))) (q (q (w 0x27c00e803b06fa 0x8c209806d0062 0x7c005c0e9014a 0x3fc0b7401d81d2) (w 0xf640468711020a 0x804032818b00e2 0x31430580990112 0x13b424085fb0296)) (q (w 0x185c1fb84e70c3a 0x29400e837d006a 0x8e04f80e90016 0x2342e282b10175) (w 0x12742fd82130212 0x741be83f709d6 0xd429e809f014a 0x35c384402d81d2))))) (q (q (q (q (w 0x7dc016806501f2 0xfdc272803b066e 0x741be80350c2e 0x52016c09f014a) (w 0x19404880f901ae 0xec1be80a5066e 0xd430b809f003a 0xb4030821c802b)) (q (w 0x1c4046802300ea 0x2940a580c5002a 0x32011c0e90016 0xb6115821103a2) (w 0x8e00580410045 0x82403a80b90a4d 0x64c0b28039021e 0x1c40468023030a))) (q (q (w 0x2940a580c5002a 0x2c04f801d06fa 0x52a00ac03501d2 0x312011c0e90016) (w 0x149c285802300aa 0x5407780f10c62 0x3a41098035066e 0x27c00e837d014a)) (q (w 0x17f41bf802c802b 0xf641ed8111033a 0x334044818b0356 0x23c2fe402383ee) (w 0x8c29f832f0082 0x3140048071011a 0x187431d84ed0902 0x104c0a583f709ce)))) (q (q (q (w 0x29400e837d002a 0x2604f80e90016 0x874004805b0001 0x542098529005e) (w 0x6074800b014a 0x2606081130029 0x24011c05b0bc1 0x2c00a84130002)) (q (w 0x61401c81d28003 0x13a4037853f0266 0x31404f801d06fa 0x40c6800b0296) (w 0x600a841301d2 0x429480750045 0x600a84130016 0x14fc286806f025d))) (q (q (w 0x104c00080eb01e2 0x2c00e837d002a 0x607480a5013e 0xb0403e8545002d) (w 0x722004c001014a 0x3a4052800901de 0x3a400f8009806a 0xd4064808c8017)) (q (w 0x44c07480a501de 0x3a405280ef011a 0x29400b82c100fa 0x10f435340158002) (w 0xde41a380db01e2 0x104c06285fd0122 0xb041f680b50056 0x19c17c80650016)))))) (q (q (q (q (w 0x41318009002a 0x6052803501d2 0x164a004c3e30b3d 0x11c099400b818e) (w 0x5607281cd043a 0xe01280030b25 0x75407780710139 0xf8c0eb40178b5a)) (q (w 0x8e1f483dc803b 0x272012c09d0be2 0x5c01240238046 0x1e0778006802f) (w 0x2a430982a7002d 0x5c059801c802f 0x961f18016803b 0x1782015c02702a9))) (q (q (w 0xac098807b001e 0x3c03d83a6801f 0x7400b83e307c2 0x5c1698009001f) (w 0x7fa007c00f03ae 0x5c012868507be 0x8a42f2400f801e 0xae41d44017801e)) (q (w 0x13cc144401d84fa 0x6ba012c2bf0472 0x17e412c81410692 0x334165831507da) (w 0x172c30083750492 0x2f410e81ed004a 0x149400e800f0bca 0x164c1068073018e)))) (q (q (w 0x120411886d88057 0x17e425c834906da 0xea418a80bf00be 0x17c412480cd0596) (w 0x17942e581c3016e 0x740128525001e 0x2dc2f880730a4a 0x18dc015800f0bca)) (w 0x16b430a80b70be2 0x179430083e9019a 0x25801e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,121),(1,1139547060267655288),(2,14631420108),(3,74961702819324611886555256),(4,136902083248192),(5,1116998818513469480),(6,1013416029567795252),(7,14429388853),(8,107599010100150317097590829),(9,16711688264),(10,5111741694122328030616202689880197),(11,136347764326453),(12,2072663),(13,1139534413735321653),(14,9150598484286221033592),(15,12952436776),(16,8302039254647149166751),(17,136347495702581),(18,5030607098506364848312175034802198),(19,2040039),(20,3800484172986658922518),(23,106115556941876),(25,571997517454945276534319349917),(27,116560446799925),(30,108203546796935026236317766),(31,119998505593084561550729220),(32,1876020),(33,8322482228),(36,614080526102013752174391304312),(37,8080543186434577793156),(38,9150598493086072537208),(39,1261030437732663313),(40,16979525685),(41,4685793756146125205363009529307293),(43,12953460776),(44,8707908164362255843521),(45,1744948),(46,56826647010267201703336762033184456757),(51,123709488275657),(52,2072628),(63,16913473660),(64,3763523147339181645830),(73,1013431975707664541),(75,188022797295635),(77,1013431975707943069),(78,136353669906485),(80,10920927395334150545449),(81,136903559659584),(86,389329884951174371177438964367626783047694),(89,16711688232),(92,869299194304913565),(94,106114751651997),(97,15638257704),(99,12953509928),(103,117659959279639),(104,136352328237097),(105,136351656091689),(106,105565330513961),(111,262474118076966323544475885574),(118,123709957578897),(121,76170812957718852141654057),(122,402911604467305548626650698080924291088388),(125,11363757328498919055401),(131,8301904132362797957277),(132,1013428127954116767),(134,89464237222577361335427080),(138,2150190453584585897409895756611588),(148,1387177408666705956),(149,864791192537112630),(153,106115691282591),(156,1013431976446140573),(159,869283245211238428),(165,12953509940),(175,138554371768461),(178,12953534641),(183,767554863178799545422083964932),(184,1139528367697477686),(186,1026926276680589412),(190,123709957595281),(191,32038895664264827462058000),(193,106115691372716),(205,16711688244),(206,7221379655909367276171702131302441),(218,1540282755446259743),(219,2039991),(225,463918595274367017),(230,76170886965428710440149149),(231,1121512867729408064),(234,136349911810101),(242,31435023117833409923301384),(247,116556621840449),(250,794676),(252,7121262956101197283358),(255,138555176247361),(257,1013424278320947295),(271,136349911810133),(276,136347764326487),(283,2039860),(284,9150598493085333971064),(297,1648378493358686254),(300,9150634525732254580777),(313,41210571074357361143712565876545994872),(315,31435023117832310411673608),(316,1116998269227999352),(324,1117012568181407864),(327,188022595969055),(339,136347831435329),(345,123158188253309),(363,1135043454063018049),(366,9150598489234090483832),(392,4685864854622742921247),(424,4685864846376405737503),(425,128108607766600),(435,4685864852973475381279),(465,107599010100150317097787465),(474,12618144960200697258015),(488,1071984268623224977),(508,7121262956101197553687),(519,1044962121103048879),(532,89464237222577360865640456),(540,3514711),(541,3547445),(547,3514655),(560,3481897),(561,3547433),(576,3547447),(588,56826646987983072070380302455825514500),(589,3481929),(600,3383639),(602,31133566520765789206003734),(615,3383655),(635,1540300897388216351),(675,123709353959584),(781,1540282755446382614),(782,3416421),(783,3468379737510031573000),(785,4685720713594600153096),(787,1540282755446104086),(795,9150310206077084893214),(806,3416373),(815,67102393593621030745907350),(843,123709555318944),(883,123709957603409),(886,1396185707164639263),(893,1013431975909269661),(900,1860038328989499447),(906,123709554950289),(908,1013427027637182621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x30c02b83ed0029 0x3b40258288802b 0x32a015c01d0136 0xafc0e683d302be) (w 0x54015823907da 0x179400c80730a4a 0x34c0618057001e 0x3c05e8052802b)) (q (w 0x18dc00a801983aa 0x16b401280230be2 0x9ca00ac09d019a 0xf402e40258136) (w 0xd3c26384b1099e 0xd2408180590742 0xafc1f685f904b2 0xc5411c86150516))) (q (q (w 0xdd40ea801d004a 0x181c2dd86010492 0x6400785cb0bca 0x8c2f88637018e) (w 0x164c1068083019a 0x3c2f280150122 0x27200ac09d0b5a 0x8c2f886370a8e)) (q (w 0x41a00ac015019a 0xd4430a4019881e 0x179412480150a76 0x180400585cb001e) (w 0x5b405640258b5a 0x112c26b8253028a 0xa3c04b8411007e 0x111c21c84fb00ee)))) (q (q (q (w 0x1bb4122847f0902 0x22c1a880730402 0x2c015c32507f6 0x179401283550c2a) (w 0x184c00a853b001e 0x16b401185f10006 0x96069800b8b96 0x12d400881290229)) (q (w 0xfb42fc83490206 0x10ec30e807700d6 0xc941da84b90966 0x17741ba86070b76) (w 0xc30985cb00f6 0x22c00580230be2 0x3c2f280150a76 0xb630086150b5a))) (q (q (w 0xcc2fc837b0745 0xb8403b849907ae 0x91430e84b1051e 0x187c22184410486) (w 0x22c30385bb0156 0x8c2f880030c26 0x172c005803b0b5a 0x1cc292802d004a)) (q (w 0x5429d8615064a 0x60a018c00f0bca 0xdfc00c83d3075a 0x92c07d80de8033) (w 0xb9431384290142 0x193425884610252 0xec2218441088a 0xf5c1d140338206))))) (q (q (q (q (w 0x12c414782e10932 0x3d422f845d0c3a 0xec04582450496 0xf64008403586f6) (w 0x434094817f01f6 0x118c21d861d0142 0xd40da84b90966 0x40c1bd807700d6)) (q (w 0x142416280190bf2 0x1854192803101ba 0x5429d86070b76 0xc309800f0bca) (w 0xec2d680230be2 0x940d185cb0016 0x1cc292802d06aa 0x17741f685f88023))) (q (q (w 0x13c192807b0066 0x440c985090c2a 0x940d1802d06aa 0x22c30385cb0016) (w 0x3c2f280150a76 0x8c2f880030c26 0x1c6404e400b8b5a 0x8c2f880730a4a)) (q (w 0x5a005c00b0b5a 0x197a005c00b054e 0x8a2008c165042e 0x179a00ac5ad082e) (w 0x28a00bc41707be 0x8200cc00b001e 0x5c00c40238d2e 0x3c2f4800f0016)))) (q (q (q (w 0x66059800a802f 0x22011c0230681 0x2603d800b0032 0x7bc00cc3e30015) (w 0x2c004805100fe 0x9602881fe8013 0x3ca004c07b0011 0x24005802707be)) (q (w 0x1692016c415002e 0x1ec014859f07da 0x4c2d385830122 0x5c0058027005a) (w 0x6c2c740298012 0x2c01385ed0b4e 0x70c1f481708037 0x2400b800f0036))) (q (q (w 0x1a5c01081388037 0x4fc29c852105f6 0x1ec01580730bae 0x3cc2f685a70b1e) (w 0x9c00b80290036 0xd1200dc0090016 0xc9415882fb03f2 0x187c0f28587062a)) (q (w 0x9241ba803b00f6 0x8a010c1c30b16 0x33c01b802385f6 0x162c007802107f2) (w 0x2c00b80090386 0x37438a8500801f 0x36c17d80230a5e 0x160c2c5800f006e)))))) (q (q (q (q (q (w 0x5c004801b0386 0x352007c0290016 0x2c00780138026 0x84c06a400f8012) (w 0x1812007c009001e 0x6e007800b004e 0x5c00d81c30b2d 0x2c009800f0012)) (q (w 0x9400540098012 0x2c03d81ce801f 0x2600780190012 0x1ec00480190bc1) (w 0x2e00f80098002 0x24020400f84f2 0x5e004814a8027 0x8da00cc0090335))) (q (q (w 0x24034401b8012 0x86004805a803f 0x7d2011c0090085 0x2400640258012) (w 0x26004802e801b 0x87a013c0010c29 0xb141e84029800e 0x13c2088509076e)) (q (w 0x1c2421c844109f2 0x244100832509ee 0x401285f08057 0xacc00f85f2805b) (w 0x4643114025804a 0xb400c8024805f 0x4c00f85fa804b 0x17e400c8174805b)))) (q (q (q (w 0x4e009802d0002 0xb629280750bb9 0x16b2011c0010045 0x19c2ee84170052) (w 0x105c0114029804a 0x99c15080808063 0x9dc08b84450936 0xec31180ab005e)) (q (w 0x132017c22f0112 0xb1437d80cb008a 0x87c012800901de 0x177401780dd0a12) (w 0x16b4005853b0042 0x8c01485cb0062 0x122017c0010026 0x4410e8133003a))) (q (q (w 0x4600480eb0106 0x8bc01d86e704ed 0x87c2e580eb0022 0x14058800c8023) (w 0x161978093003a 0x1494070817d0a11 0x4242ee8011000a 0x16b4005802f065e)) (q (w 0x4c01280290062 0x1600d80230002 0x164c011801704f1 0x4aa006c001000a) (w 0x8c0068019036e 0xdec2e54005800a 0x9413c800b000e 0x400280130046))))) (q (q (q (w 0x172c033802c800f 0x1c012800f06f6 0x1400980230002 0xc405140058036) (w 0x1600280010bca 0x2c2d6801f05ad 0x84c06840078002 0x6741a9400b800e)) (q (w 0xf6425684c70c02 0xd9c18887090232 0x842ee82c70056 0x4c29d83250402) (w 0xfec2c98007000a 0x2c2d680030c26 0x2e2001c001004a 0x12040b7814f0266))) (q (q (w 0x181c30d84b900f2 0x1410180090122 0x2c2d68593000e 0x401085dd0006) (w 0x2e2003c0250582 0xc0416e40098012 0xb6c00481f7000e 0x2c2d6800301d6)) (q (w 0x140008021004a 0x401085dd043e 0xc00b80148007 0x9c00d80050002) (w 0x36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h120 h122 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1572,(R u57 Z3124 57),Z4151⟩,⟨(R u10 Z484 10),(R u101 Z1891 101),Z3579,(R u10 Z484 10)⟩,⟨Z897,(R Z2273 u76 76),Z3902,Z897⟩,⟨Z1213,(R u120 Z2678 120),(R Z4049 u127 127),Z1213⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1672 1) 37),(R u64 Z3277 64),(R u1 Z103 1)⟩,⟨Z557,(R u37 Z1959 37),Z3665,Z557⟩,⟨Z959,Z2395,Z3954,Z959⟩,⟨(R (R Z1310 u28 28) u58 58),Z2753,Z4069,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z192 u76 76),Z1759,Z3432,(R Z192 u76 76)⟩,⟨Z671,(R u120 Z2054 120),Z3756,Z671⟩,⟨(R u21 Z1046 21),(R (R Z2484 u110 110) u128 128),Z3983,(R u21 Z1046 21)⟩,⟨(R u92 Z1438 92),(R u120 Z2838 120),Z4100,(R u92 Z1438 92)⟩⟩,⟨⟨Z405,Z1814,Z3512,Z405⟩,⟨(R u12 Z788 12),(R (R Z2193 u44 44) u59 59),Z3841,(R u12 Z788 12)⟩,⟨(R u85 Z1112 85),(R (R Z2642 u113 113) u123 123),Z4032,(R u85 Z1112 85)⟩,⟨Z1529,(R u122 (R u121 Z2974 121) 122),(R Z4123 u127 127),Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1582,(R u64 Z3219 64),Z4157⟩,⟨(R u12 Z518 12),(R u101 (R Z1904 u69 69) 101),Z3620,(R u12 Z518 12)⟩,⟨Z903,Z2330,Z3915,Z903⟩,⟨(R u120 Z1221 120),Z2683,Z4055,(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1712,Z3318,(R u65 Z128 65)⟩,⟨(R u12 (R u10 Z567 10) 12),(R u37 Z1970 37),Z3689,(R u12 (R u10 Z567 10) 12)⟩,⟨(R Z983 u81 81),Z2409,(R Z3960 u127 127),(R Z983 u81 81)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u120 Z2790 120),Z4073,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z293,Z1773,Z3439,Z293⟩,⟨(R Z721 u110 110),(R u57 Z2070 57),Z3776,(R Z721 u110 110)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2490 57),(R Z4015 u127 127),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 (R Z1446 u76 76) 92),(R u120 Z2897 120),Z4109,(R u92 (R Z1446 u76 76) 92)⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),(R Z1843 u44 44),Z3521,(R u12 (R u10 Z460 10) 12)⟩,⟨Z812,(R Z2218 u105 105),Z3862,Z812⟩,⟨(R u21 Z1140 21),Z2647,Z4036,(R u21 Z1140 21)⟩,⟨Z1538,(R u122 (R u121 Z2978 121) 122),(R Z4132 u127 127),Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1605 u127 127),(R Z3237 u59 59),(R Z4161 u127 127)⟩,⟨(R u12 Z522 12),(R u37 Z1908 37),Z3641,(R u12 Z522 12)⟩,⟨Z936,Z2353,Z3943,Z936⟩,⟨(R u120 Z1227 120),Z2697,Z4060,(R u120 Z1227 120)⟩⟩,⟨⟨(R u12 Z149 12),Z1728,Z3323,(R u12 Z149 12)⟩,⟨Z648,Z2011,Z3716,Z648⟩,⟨(R Z1013 u28 28),Z2417,Z3969,(R Z1013 u28 28)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u120 Z2794 120),(R Z4078 u127 127),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z335,Z1788,Z3493,Z335⟩,⟨Z750,(R u57 Z2083 57),Z3789,Z750⟩,⟨(R u21 Z1077 21),(R Z2565 u58 58),Z4021,(R u21 Z1077 21)⟩,⟨(R u85 Z1487 85),(R (R u120 Z2910 120) u128 128),Z4114,(R u85 Z1487 85)⟩⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z1867,Z3559,(R u12 (R u10 Z470 10) 12)⟩,⟨Z823,Z2250,Z3868,Z823⟩,⟨(R u85 Z1167 85),Z2655,Z4040,(R u85 Z1167 85)⟩,⟨Z1542,(R u122 (R u121 Z2982 121) 122),Z4138,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1643 92),(R u64 Z3270 64),(R u65 Z68 65)⟩,⟨Z531,(R u101 Z1937 101),Z3653,Z531⟩,⟨Z945,Z2387,Z3950,Z945⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2719 21) 37),Z4065,(R u57 Z1248 57)⟩⟩,⟨⟨(R u12 Z159 12),Z1737,Z3331,(R u12 Z159 12)⟩,⟨Z660,(R u120 Z2045 120),Z3724,Z660⟩,⟨(R u92 Z1023 92),(R u64 Z2445 64),Z3974,(R u92 Z1023 92)⟩,⟨(R u92 Z1425 92),Z2823,Z4086,(R u92 Z1425 92)⟩⟩,⟨⟨(R Z349 u69 69),Z1799,Z3501,(R Z349 u69 69)⟩,⟨Z775,(R (R (R Z2165 u74 74) u105 105) u110 110),Z3823,Z775⟩,⟨(R u21 Z1085 21),(R Z2616 u59 59),Z4025,(R u21 Z1085 21)⟩,⟨Z1507,(R u57 Z2927 57),Z4118,Z1507⟩⟩,⟨⟨(R u12 (R u10 Z474 10) 12),(R u37 Z1879 37),Z3570,(R u12 (R u10 Z474 10) 12)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2260,Z3885,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1182,Z2662,Z4044,Z1182⟩,⟨Z1559,(R u122 (R u92 Z3093 92) 122),Z4145,Z1559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1577,Z3158,Z4152⟩,⟨Z512,(R u101 Z1894 101),Z3608,Z512⟩,⟨Z898,(R u37 Z2278 37),Z3903,Z898⟩,⟨Z1216,(R u120 Z2679 120),Z4050,Z1216⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1677 1) 37),(R u64 Z3280 64),(R u1 Z104 1)⟩,⟨Z558,(R u37 Z1960 37),Z3666,Z558⟩,⟨Z962,Z2399,Z3955,Z962⟩,⟨Z1341,Z2770,Z4070,Z1341⟩⟩,⟨⟨(R Z193 u76 76),Z1765,Z3433,(R Z193 u76 76)⟩,⟨Z700,Z2055,Z3757,Z700⟩,⟨(R u21 Z1048 21),(R (R Z2485 u110 110) u128 128),Z3995,(R u21 Z1048 21)⟩,⟨(R u92 (R Z1441 u76 76) 92),(R u120 Z2839 120),(R Z4101 u127 127),(R u92 (R Z1441 u76 76) 92)⟩⟩,⟨⟨Z406,Z1818,Z3515,Z406⟩,⟨Z801,(R (R Z2194 u44 44) u59 59),Z3854,Z801⟩,⟨(R u21 Z1130 21),(R Z2643 u113 113),(R Z4033 u127 127),(R u21 Z1130 21)⟩,⟨Z1530,(R u122 (R u121 Z2975 121) 122),Z4128,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1584,(R u64 Z3220 64),Z4158⟩,⟨(R u12 Z519 12),Z1905,Z3632,(R u12 Z519 12)⟩,⟨Z908,Z2335,Z3916,Z908⟩,⟨Z1222,(R u120 Z2685 120),Z4056,Z1222⟩⟩,⟨⟨(R u65 Z129 65),Z1723,Z3319,(R u65 Z129 65)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u101 Z1986 101),Z3690,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨(R Z985 u81 81),Z2412,Z3963,(R Z985 u81 81)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u120 Z2791 120),Z4074,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R Z296 u69 69),Z1774,Z3445,(R Z296 u69 69)⟩,⟨(R (R Z723 u74 74) u110 110),(R u57 Z2074 57),Z3780,(R (R Z723 u74 74) u110 110)⟩,⟨(R u85 Z1062 85),Z2541,Z4017,(R u85 Z1062 85)⟩,⟨(R u21 Z1449 21),(R (R u120 Z2906 120) u128 128),Z4111,(R u21 Z1449 21)⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R Z1844 u44 44),Z3524,(R u12 (R u10 Z462 10) 12)⟩,⟨Z813,(R (R Z2219 u105 105) u123 123),Z3863,Z813⟩,⟨(R u21 Z1144 21),Z2649,Z4037,(R u21 Z1144 21)⟩,⟨Z1539,(R u122 (R u121 Z2979 121) 122),Z4133,Z1539⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1606,(R u64 Z3265 64),Z4165⟩,⟨Z525,(R u37 Z1911 37),Z3644,Z525⟩,⟨Z941,Z2354,Z3944,Z941⟩,⟨(R u120 Z1228 120),Z2700,Z4062,(R u120 Z1228 120)⟩⟩,⟨⟨(R u12 Z150 12),Z1729,Z3325,(R u12 Z150 12)⟩,⟨Z651,(R Z2035 u56 56),Z3718,Z651⟩,⟨(R Z1014 u28 28),Z2421,Z3970,(R Z1014 u28 28)⟩,⟨(R u92 Z1421 92),(R u120 Z2795 120),Z4081,(R u92 Z1421 92)⟩⟩,⟨⟨Z343,Z1791,Z3495,Z343⟩,⟨Z751,Z2117,Z3792,Z751⟩,⟨(R u21 Z1078 21),(R Z2590 u113 113),Z4022,(R u21 Z1078 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R u120 Z2911 120) u128 128),Z4115,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z1868,Z3563,(R u12 (R u10 Z471 10) 12)⟩,⟨(R Z824 u76 76),Z2254,Z3875,(R Z824 u76 76)⟩,⟨(R u85 Z1168 85),Z2656,Z4041,(R u85 Z1168 85)⟩,⟨Z1545,(R u122 Z2998 122),Z4139,Z1545⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u92 Z1644 92),(R u64 Z3271 64),(R Z87 u74 74)⟩,⟨Z532,(R u101 Z1938 101),Z3656,Z532⟩,⟨Z946,Z2388,Z3951,Z946⟩,⟨(R u57 Z1251 57),(R u37 (R u21 Z2720 21) 37),Z4066,(R u57 Z1251 57)⟩⟩,⟨⟨(R u12 Z161 12),Z1749,Z3339,(R u12 Z161 12)⟩,⟨Z663,Z2048,Z3742,Z663⟩,⟨(R u92 Z1026 92),(R u64 Z2455 64),Z3978,(R u92 Z1026 92)⟩,⟨(R u92 Z1427 92),Z2824,Z4097,(R u92 Z1427 92)⟩⟩,⟨⟨(R Z352 u69 69),Z1800,Z3505,(R Z352 u69 69)⟩,⟨Z777,Z2170,Z3825,Z777⟩,⟨(R u85 Z1106 85),(R Z2618 u59 59),Z4026,(R u85 Z1106 85)⟩,⟨Z1517,(R u57 Z2928 57),Z4119,Z1517⟩⟩,⟨⟨(R u12 (R u10 Z475 10) 12),(R u37 (R Z1888 u5 5) 37),Z3572,(R u12 (R u10 Z475 10) 12)⟩,⟨Z894,Z2261,Z3886,Z894⟩,⟨Z1194,Z2663,Z4045,Z1194⟩,⟨Z1560,(R u57 Z3106 57),Z4146,Z1560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1579,(R u64 Z3172 64),(R Z4153 u127 127)⟩,⟨(R u12 Z515 12),(R u101 Z1895 101),Z3613,(R u12 Z515 12)⟩,⟨Z899,(R u101 Z2317 101),Z3907,Z899⟩,⟨(R u120 Z1217 120),(R u120 Z2680 120),Z4052,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1692 65) 101),(R u64 Z3283 64),(R u65 Z116 65)⟩,⟨(R Z559 u76 76),(R u37 Z1961 37),Z3668,(R Z559 u76 76)⟩,⟨Z969,Z2401,Z3958,Z969⟩,⟨(R (R Z1363 u28 28) u59 59),Z2771,Z4071,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z288,Z1770,Z3436,Z288⟩,⟨(R (R Z719 u74 74) u110 110),(R u120 Z2057 120),Z3763,(R (R Z719 u74 74) u110 110)⟩,⟨(R u21 Z1050 21),(R Z2486 u128 128),Z4011,(R u21 Z1050 21)⟩,⟨(R u92 (R Z1444 u76 76) 92),(R Z2858 u127 127),(R Z4102 u127 127),(R u92 (R Z1444 u76 76) 92)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z1822,Z3517,(R u10 (R u1 Z408 1) 10)⟩,⟨Z806,(R (R Z2195 u44 44) u59 59),Z3858,Z806⟩,⟨(R u21 Z1131 21),(R (R Z2644 u113 113) u123 123),Z4034,(R u21 Z1131 21)⟩,⟨Z1536,(R u122 (R u121 Z2976 121) 122),Z4130,Z1536⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1585,(R u64 Z3221 64),Z4159⟩,⟨(R u12 Z520 12),(R u37 Z1906 37),Z3635,(R u12 Z520 12)⟩,⟨(R Z930 u81 81),Z2340,(R Z3917 u127 127),(R Z930 u81 81)⟩,⟨(R u120 Z1223 120),(R u120 Z2686 120),Z4057,(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1724,Z3321,(R u65 Z130 65)⟩,⟨(R Z643 u5 5),(R u101 Z1988 101),Z3707,(R Z643 u5 5)⟩,⟨Z989,Z2413,Z3964,Z989⟩,⟨(R u92 Z1372 92),(R u120 Z2792 120),Z4076,(R u92 Z1372 92)⟩⟩,⟨⟨(R Z297 u69 69),Z1782,Z3465,(R Z297 u69 69)⟩,⟨Z724,(R u57 Z2076 57),Z3783,Z724⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2562 u58 58),Z4018,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u21 Z1452 21),(R (R u120 Z2907 120) u128 128),Z4112,(R u21 Z1452 21)⟩⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z1847,Z3525,(R u12 (R u10 Z463 10) 12)⟩,⟨Z818,(R (R Z2220 u105 105) u123 123),Z3864,Z818⟩,⟨(R u21 Z1145 21),Z2650,Z4038,(R u21 Z1145 21)⟩,⟨Z1540,(R u122 (R u121 Z2980 121) 122),Z4134,Z1540⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z1627 u28 28),(R u64 Z3267 64),(R Z4166 u127 127)⟩,⟨Z528,(R u37 Z1913 37),Z3651,Z528⟩,⟨Z943,Z2382,Z3945,Z943⟩,⟨(R u57 Z1239 57),(R u37 (R u21 Z2710 21) 37),Z4063,(R u57 Z1239 57)⟩⟩,⟨⟨(R u12 Z156 12),Z1734,Z3327,(R u12 Z156 12)⟩,⟨Z654,Z2042,Z3721,Z654⟩,⟨(R Z1015 u28 28),(R Z2434 u127 127),Z3971,(R Z1015 u28 28)⟩,⟨(R u92 Z1422 92),Z2804,Z4082,(R u92 Z1422 92)⟩⟩,⟨⟨Z344,Z1796,Z3496,Z344⟩,⟨Z773,(R u10 Z2135 10),Z3810,Z773⟩,⟨(R u21 Z1080 21),Z2594,Z4023,(R u21 Z1080 21)⟩,⟨Z1500,(R u57 Z2925 57),Z4116,Z1500⟩⟩,⟨⟨(R u12 (R u10 Z472 10) 12),(R u37 Z1873 37),Z3564,(R u12 (R u10 Z472 10) 12)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2255,Z3880,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1171 85),Z2657,Z4042,(R u85 Z1171 85)⟩,⟨Z1546,Z3052,(R Z4140 u127 127),Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1656 u128 128),(R u64 Z3274 64),(R u1 Z92 1)⟩,⟨Z551,(R u101 Z1941 101),Z3658,Z551⟩,⟨Z954,Z2389,Z3952,Z954⟩,⟨Z1256,(R u101 (R u85 Z2736 85) 101),Z4067,Z1256⟩⟩,⟨⟨Z177,Z1750,Z3341,Z177⟩,⟨(R Z665 u69 69),(R u120 Z2049 120),Z3746,(R Z665 u69 69)⟩,⟨(R u92 Z1032 92),Z2479,Z3979,(R u92 Z1032 92)⟩,⟨(R u92 Z1431 92),(R Z2829 u56 56),Z4098,(R u92 Z1431 92)⟩⟩,⟨⟨Z373,Z1808,Z3508,Z373⟩,⟨(R u12 Z782 12),Z2188,Z3830,(R u12 Z782 12)⟩,⟨(R u85 Z1108 85),Z2639,Z4029,(R u85 Z1108 85)⟩,⟨Z1518,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4121,Z1518⟩⟩,⟨⟨(R u10 Z476 10),(R u101 Z1889 101),Z3577,(R u10 Z476 10)⟩,⟨Z895,Z2266,Z3900,Z895⟩,⟨Z1199,Z2667,Z4047,Z1199⟩,⟨Z1566,(R u57 Z3111 57),(R Z4147 u127 127),Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1580,(R (R (R Z3208 u110 110) u125 125) u128 128),Z4156⟩,⟨(R u12 Z516 12),(R u101 Z1898 101),Z3619,(R u12 Z516 12)⟩,⟨Z901,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3913,Z901⟩,⟨Z1219,Z2681,Z4054,Z1219⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1698 65) 101),Z3317,(R u65 Z126 65)⟩,⟨(R u12 (R u10 Z566 10) 12),(R u37 Z1969 37),Z3670,(R u12 (R u10 Z566 10) 12)⟩,⟨Z980,Z2406,Z3959,Z980⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2777 u56 56),Z4072,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z290,Z1771,Z3437,Z290⟩,⟨(R (R Z720 u74 74) u110 110),(R u57 Z2067 57),Z3775,(R (R Z720 u74 74) u110 110)⟩,⟨(R u21 Z1057 21),(R (R Z2487 u110 110) u128 128),Z4013,(R u21 Z1057 21)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R u120 Z2888 120),Z4103,(R u92 (R Z1445 u76 76) 92)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1842 u44 44),Z3519,(R u65 Z443 65)⟩,⟨Z807,(R (R Z2217 u105 105) u123 123),Z3859,Z807⟩,⟨(R u21 Z1133 21),(R (R Z2646 u113 113) u123 123),Z4035,(R u21 Z1133 21)⟩,⟨Z1537,(R u122 (R u121 Z2977 121) 122),Z4131,Z1537⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1587,Z3231,(R Z4160 u127 127)⟩,⟨(R u12 Z521 12),(R u37 Z1907 37),Z3639,(R u12 Z521 12)⟩,⟨(R Z931 u81 81),Z2346,Z3940,(R Z931 u81 81)⟩,⟨(R u120 Z1226 120),(R u120 Z2692 120),Z4058,(R u120 Z1226 120)⟩⟩,⟨⟨Z141,Z1726,Z3322,Z141⟩,⟨Z647,(R u101 Z1998 101),Z3708,Z647⟩,⟨(R Z1011 u28 28),Z2415,Z3965,(R Z1011 u28 28)⟩,⟨(R u92 Z1375 92),(R u120 Z2793 120),Z4077,(R u92 Z1375 92)⟩⟩,⟨⟨Z334,Z1785,Z3475,Z334⟩,⟨Z734,(R u57 Z2080 57),Z3784,Z734⟩,⟨Z1076,(R Z2563 u58 58),Z4019,Z1076⟩,⟨(R u85 Z1481 85),(R (R u120 Z2909 120) u128 128),(R Z4113 u127 127),(R u85 Z1481 85)⟩⟩,⟨⟨(R u10 Z465 10),Z1866,Z3545,(R u10 Z465 10)⟩,⟨Z819,(R (R Z2222 u105 105) u123 123),Z3866,Z819⟩,⟨(R u85 Z1156 85),Z2651,Z4039,(R u85 Z1156 85)⟩,⟨Z1541,(R u122 (R u121 Z2981 121) 122),Z4136,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1637 92),(R u64 Z3268 64),(R Z4167 u127 127)⟩,⟨Z530,(R u101 Z1934 101),Z3652,Z530⟩,⟨Z944,Z2383,Z3946,Z944⟩,⟨(R u57 Z1242 57),(R u37 (R u21 Z2716 21) 37),(R Z4064 u127 127),(R u57 Z1242 57)⟩⟩,⟨⟨(R u12 Z158 12),Z1735,Z3328,(R u12 Z158 12)⟩,⟨Z656,(R u120 Z2043 120),Z3722,Z656⟩,⟨(R u92 Z1020 92),Z2435,Z3972,(R u92 Z1020 92)⟩,⟨(R u92 Z1424 92),Z2806,Z4084,(R u92 Z1424 92)⟩⟩,⟨⟨Z346,Z1797,Z3500,Z346⟩,⟨Z774,(R (R Z2138 u44 44) u58 58),Z3821,Z774⟩,⟨(R u21 Z1081 21),(R Z2615 u59 59),Z4024,(R u21 Z1081 21)⟩,⟨Z1506,(R u57 Z2926 57),Z4117,Z1506⟩⟩,⟨⟨(R u12 (R u10 Z473 10) 12),(R u37 Z1875 37),Z3568,(R u12 (R u10 Z473 10) 12)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2257,Z3881,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1180,Z2661,Z4043,Z1180⟩,⟨Z1553,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4143,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1666 1) 37),(R u64 Z3276 64),(R u1 Z102 1)⟩,⟨Z554,(R Z1957 u110 110),Z3661,Z554⟩,⟨Z957,Z2394,Z3953,Z957⟩,⟨Z1288,(R u101 (R u85 Z2742 85) 101),Z4068,Z1288⟩⟩,⟨⟨Z183,Z1753,Z3417,Z183⟩,⟨(R Z669 u69 69),(R u120 Z2051 120),Z3752,(R Z669 u69 69)⟩,⟨(R u21 Z1044 21),(R (R Z2482 u110 110) u128 128),(R Z3980 u127 127),(R u21 Z1044 21)⟩,⟨(R u92 Z1433 92),(R Z2830 u56 56),Z4099,(R u92 Z1433 92)⟩⟩,⟨⟨Z404,Z1813,Z3509,Z404⟩,⟨(R u12 Z783 12),(R (R Z2191 u44 44) u59 59),Z3833,(R u12 Z783 12)⟩,⟨(R u85 Z1111 85),(R (R Z2641 u113 113) u123 123),Z4031,(R u85 Z1111 85)⟩,⟨Z1527,(R u122 (R u121 Z2973 121) 122),Z4122,Z1527⟩⟩,⟨⟨(R u10 Z478 10),(R u101 Z1890 101),Z3578,(R u10 Z478 10)⟩,⟨Z896,(R Z2272 u76 76),Z3901,Z896⟩,⟨(R Z1206 u56 56),(R u120 Z2674 120),Z4048,(R Z1206 u56 56)⟩,⟨Z1571,(R u57 Z3112 57),Z4149,Z1571⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
