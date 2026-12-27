import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2569962 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560118005452542083208) (lf 122060287959190) (lf 3547567)) (node (lf 1171471) (lf 3691405331) (lf 14967070935) (lf 3506497)) (node (lf 12282159251) (lf 175926021685296) (lf 893035) (lf 3441009)) (node (lf 6509830169) (lf 15906480269) (lf 811059) (lf 123157382692916))) (node (node (lf 2483200005) (lf 7315234829) (lf 6376104027) (lf 3424537)) (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 141302345490649) (lf 3342667)) (node (lf 101715094462601) (lf 55531042086981) (lf 139104127590605) (lf 3408255)) (node (lf 1351843) (lf 14966972615) (lf 141303956054201) (lf 2031683))) (node (node (lf 11208302727) (lf 12819243183) (lf 12839352759550854397980) (lf 3227943)) (node (lf 46730922074117) (lf 4228358203) (lf 1603340847750594628) (lf 3342685)) (node (lf 10537361555) (lf 127008023044231) (lf 110621361574202983892762670) (lf 85772107743256)) (node (lf 30239321546759) (lf 62128917192721) (lf 141304358756543) (lf 16913186902))) (node (node (lf 84122371432583) (lf 3288670225) (lf 69825498701911) (lf 3391797)) (node (lf 47830433718279) (lf 8523341879) (lf 130857454854310) (lf 3539301)) (node (lf 10805797015) (lf 1695939) (lf 1657386792661942320) (lf 117658213859356)) (node (lf 127005875298439) (lf 1531274456545771540) (lf 141303956250849) (lf 16913317990)))) (node (node (node (lf 1204357) (lf 483373) (lf 136903762043093) (lf 3227913)) (node (lf 13892722831) (lf 29140480991253) (lf 17114587351) (lf 3342663)) (node (lf 14429642887) (lf 175925887369248) (lf 1941739) (lf 3539313)) (node (lf 10805813393) (lf 6376005711) (lf 2040037) (lf 116560447045686))) (node (node (lf 11074084997) (lf 12684992653) (lf 6376087579) (lf 3277083)) (node (lf 5570224147) (lf 855785096552431766) (lf 8302034753247350751392) (lf 3424597)) (node (lf 119307280490633) (lf 1630279) (lf 9298226494919463764140) (lf 3539327)) (node (lf 55528357437477) (lf 8781650092566125265038) (lf 13946306040904549089338) (lf 17047249022))) (node (node (lf 13355901063) (lf 12819226767) (lf 121510733455517) (lf 3424553)) (node (lf 86321931657363) (lf 12819325083) (lf 1062977070777794724) (lf 3375457)) (node (lf 120407060603027) (lf 4765294601) (lf 140203907735759) (lf 117657945423896)) (node (lf 56628540203047) (lf 132506252353741) (lf 1153061708313116862) (lf 131956428636256))) (node (node (lf 92918464454789) (lf 97318524493969) (lf 12913153249393756520526) (lf 3522869)) (node (lf 10256632912558071889926) (lf 12819325111) (lf 130857387475110) (lf 3457383)) (node (lf 12819062927) (lf 1679437) (lf 141303419363561) (lf 16644276252)) (node (lf 1384489) (lf 990910679573102740) (lf 3187075) (lf 2031851)))) (node (node (node (lf 1335443) (lf 1417261) (lf 136903762043033) (lf 3457297)) (node (lf 18143082831881) (lf 1387141674136125460) (lf 53332690051105) (lf 3457353)) (node (lf 10330320810210796666888) (lf 811075) (lf 62129722662957) (lf 3449251)) (node (lf 15100813457) (lf 5302181903) (lf 2072789) (lf 131953610063926))) (node (node (lf 1105927) (lf 3288719399) (lf 1810525) (lf 3522845)) (node (lf 1220629) (lf 104465886920854) (lf 9445746396616225063072) (lf 3359063)) (node (lf 7969714099905612644488) (lf 5839052807) (lf 62129856897071) (lf 116557896908816)) (node (lf 55528894275589) (lf 62128917192783) (lf 69826438225983) (lf 14227955796))) (node (node (lf 1677795335) (lf 1450033) (lf 123709890863261) (lf 3195179)) (node (lf 7822230220957885309074) (lf 4094074925) (lf 1612349146651181094) (lf 3490145)) (node (lf 85837127663781805736230924) (lf 1477224662940811272) (lf 9372026984762366017710) (lf 10201423896)) (node (lf 88859811120682653817520134) (lf 1080987069898670284) (lf 141304359002353) (lf 126459138850916))) (node (node (lf 42333143965709) (lf 132503030833321) (lf 15101321435) (lf 3473719)) (node (lf 100615582834835) (lf 140200551833775) (lf 132506789404841) (lf 3244397)) (node (lf 999903581619568790) (lf 5436448781) (lf 9445818464107210014896) (lf 2031779)) (node (lf 1333091880732508168) (lf 1540282755446358038) (lf 3260675) (lf 16644964464)))) (node (node (node (lf 872488965) (lf 7315267629) (lf 1117015867454570708) (lf 3277079)) (node (lf 6493974569610265067656) (lf 1499191) (lf 1585320401457348640) (lf 3195211)) (node (lf 1261025489527668744) (lf 5704884293) (lf 132507057823917) (lf 3342715)) (node (lf 123705863905425) (lf 14027448519) (lf 17249018073) (lf 14227767363))) (node (node (lf 2617434119) (lf 7449468967) (lf 53332555767837) (lf 3227941)) (node (lf 46732801122323) (lf 136901614297241) (lf 59930162520133) (lf 3490135)) (node (lf 7969822190145161560200) (lf 98531217821735768159698950) (lf 69826438291503) (lf 131951059927056)) (node (lf 8412526040113556504708) (lf 62128917192781) (lf 1720444884026638398) (lf 139652204838996))) (node (node (lf 1677860873) (lf 7583703087) (lf 1826911) (lf 3457327)) (node (lf 1237015) (lf 1564735) (lf 131407277777063) (lf 3375461)) (node (lf 8117414157133615939732) (lf 647245) (lf 62129856946257) (lf 139648178307096)) (node (lf 127005875314855) (lf 5839151123) (lf 141304358904033) (lf 139653278580836))) (node (node (lf 95118293082253) (lf 3691421747) (lf 140202833862863) (lf 3375425)) (node (lf 14429659287) (lf 4228358193) (lf 136905372803241) (lf 3285391)) (node (lf 53328528777241) (lf 7315496973) (lf 1007715) (lf 116559507521576)) (node (lf 128105521160329) (lf 119311441649815) (lf 3416479) (lf 17047683198))))) (node (node (node (node (lf 155653) (lf 8560118009301034123400) (lf 118761685827734) (lf 3383707)) (node (lf 1216014781417381894) (lf 1482805) (lf 17114587355) (lf 3522881)) (node (lf 14429642899) (lf 175926021685280) (lf 909419) (lf 3457393)) (node (lf 6509830161) (lf 8707854109071898083468) (lf 679987) (lf 131953475846196))) (node (node (lf 4630683653) (lf 11879686309) (lf 8255152219) (lf 3473689)) (node (lf 1204243) (lf 1396149973036613654) (lf 141302345474265) (lf 3359055)) (node (lf 119307280507017) (lf 55531042021381) (lf 139104127590573) (lf 3441023)) (node (lf 1368227) (lf 16040714439) (lf 1153058409375531192) (lf 2031811))) (node (node (lf 13355786375) (lf 12819226791) (lf 123709890978005) (lf 3309863)) (node (lf 46732801155093) (lf 8254890043) (lf 1603340847750594596) (lf 3211615)) (node (lf 12550643867) (lf 963883583311200390) (lf 140203907735783) (lf 98966247473176)) (node (lf 56628540153895) (lf 132506252353743) (lf 140754603065566) (lf 125359358771296))) (node (node (lf 92918464454791) (lf 7583703081) (lf 69825498701903) (lf 3424565)) (node (lf 47832447000599) (lf 8523341871) (lf 1071984270166769830) (lf 3359079)) (node (lf 14966595739) (lf 1794255) (lf 1657386792527724592) (lf 123155772080156)) (node (lf 6715398561535624495238) (lf 1531270608053633044) (lf 1157564759124345056) (lf 139653412798566)))) (node (node (node (lf 1597573) (lf 10994736881380318609442) (lf 119311441764505) (lf 3178765)) (node (lf 11745222791) (lf 33538661720085) (lf 17114587343) (lf 3375433)) (node (lf 14429905047) (lf 565315) (lf 1958123) (lf 3359091)) (node (lf 15100813469) (lf 7449747535) (lf 2040021) (lf 123157516910646))) (node (node (lf 11074117765) (lf 15906218125) (lf 14832853147) (lf 3326235)) (node (lf 82814444134824463330082835) (lf 104465954168998) (lf 9445746397716005191840) (lf 3473749)) (node (lf 119309428007061) (lf 5839118407) (lf 1957999) (lf 83572547584016)) (node (lf 29139809902597) (lf 1712209) (lf 1153060608667254972) (lf 117661971955796))) (node (node (lf 13356032135) (lf 16040583343) (lf 139103053766813) (lf 3457321)) (node (lf 86321931657349) (lf 104466222637210) (lf 1892455) (lf 3408225)) (node (lf 120409073885339) (lf 5436399625) (lf 140203907735727) (lf 123155503644696)) (node (lf 56628540137479) (lf 123709085556881) (lf 1153061708313116862) (lf 16644833376))) (node (node (lf 92919001325701) (lf 132503030849705) (lf 12913288357932669026382) (lf 3359031)) (node (lf 10256777027746147745798) (lf 140200551866551) (lf 136904835916005) (lf 3506535)) (node (lf 14966546575) (lf 5436448837) (lf 141303419363505) (lf 16912711708)) (node (lf 10920688686960707141640) (lf 1761367) (lf 3195139) (lf 2064491)))) (node (node (node (lf 1597587) (lf 3288703013) (lf 136904298930389) (lf 3391763)) (node (lf 44533509398537) (lf 1387137825643986964) (lf 53332689952801) (lf 3490121)) (node (lf 1261025489527685140) (lf 1614019) (lf 13429734148749316948012) (lf 3187075)) (node (lf 88521223381137) (lf 7449862223) (lf 2072757) (lf 16644489270))) (node (node (lf 1543577607) (lf 4228259887) (lf 53332555817045) (lf 3178785)) (node (lf 15944596496403) (lf 136901614297269) (lf 6913040483) (lf 3408215)) (node (lf 7969822190145161576596) (lf 6912794631) (lf 69826572574799) (lf 117657408552976)) (node (lf 88255274378863047984037892) (lf 53331750412305) (lf 1720444884832075870) (lf 131955623329876))) (node (node (lf 2751537159) (lf 3288719401) (lf 139103322218653) (lf 3244331)) (node (lf 7822230218758660702340) (lf 4094074909) (lf 1612345298024710182) (lf 3514795)) (node (lf 103914386186381) (lf 180324605132808) (lf 8855513644349823500462) (lf 131951596797976)) (node (lf 88859811120685952352403462) (lf 5839167571) (lf 141304359002337) (lf 131956697071716))) (node (node (lf 9887797121270329483268) (lf 132503030833297) (lf 123710025162959) (lf 3506487)) (node (lf 118207768879251) (lf 17114325175) (lf 136904835915945) (lf 3309933)) (node (lf 999903581619536014) (lf 6241755205) (lf 8892402629997261095088) (lf 2064419)) (node (lf 1333091880732491784) (lf 1540278906820018198) (lf 3293443) (lf 16913399920)))) (node (node (node (lf 1409359877) (lf 4094009381) (lf 1008925627905638552) (lf 3326231)) (node (lf 7674566190327676371080) (lf 34638307581975) (lf 12986944728738600452128) (lf 3244363)) (node (lf 84122774184073) (lf 5167947781) (lf 139104396091597) (lf 3416479)) (node (lf 303139) (lf 14966989007) (lf 17249018041) (lf 15033172035))) (node (node (lf 4764917767) (lf 7449600047) (lf 53332555702301) (lf 3309861)) (node (lf 29139004497941) (lf 136901614182553) (lf 59930162520101) (lf 3539287)) (node (lf 1269787) (lf 127008023109831) (lf 69826438094895) (lf 16644177936)) (node (lf 1368103) (lf 7584096337) (lf 14093884496544365527102) (lf 123159664394326))) (node (node (lf 2751602697) (lf 3288703017) (lf 53332690034775) (lf 3522863)) (node (lf 30238247673875) (lf 4228341815) (lf 128108608413863) (lf 3391845)) (node (lf 8117414157133615939724) (lf 745551) (lf 1657386792662171728) (lf 98966515908636)) (node (lf 127004935774343) (lf 1744981) (lf 141304224751857) (lf 15435915366))) (node (node (lf 112710479126669) (lf 3959857203) (lf 15101321423) (lf 3408193)) (node (lf 100615582834823) (lf 4228358177) (lf 1117024664621465828) (lf 3342703)) (node (lf 2214830097) (lf 14832771277) (lf 1007699) (lf 117659019165736)) (node (lf 6789194545579406164104) (lf 122609976533143) (lf 3449251) (lf 17047715966))))) (node (node (node (node (lf 9518817198302440767492) (lf 8560118009301034107016) (lf 122060220711062) (lf 3178761)) (node (lf 9731956871) (lf 33538661834789) (lf 140202699579599) (lf 3547567)) (node (lf 118209782145171) (lf 1441185969645944864) (lf 876643) (lf 3482023)) (node (lf 10625756950164750401552) (lf 1695823) (lf 1666398938913718322) (lf 16644472884))) (node (node (lf 4630814725) (lf 15906250925) (lf 6241869851) (lf 3490073)) (node (lf 1543675923) (lf 105015777091751) (lf 141302345441489) (lf 3375445)) (node (lf 119309428007063) (lf 117111747289221) (lf 139104127393965) (lf 3473791)) (node (lf 1351717) (lf 13893165199) (lf 8523833435) (lf 2064451))) (node (node (lf 13355835527) (lf 11745419407) (lf 139103322218715) (lf 3375401)) (node (lf 46732801187861) (lf 4228341787) (lf 1603336999258325028) (lf 3318163)) (node (lf 14698127515) (lf 1035941177349128326) (lf 132507192058063) (lf 100065759117336)) (node (lf 56627600613383) (lf 123709085573265) (lf 140754603065534) (lf 126458870415456))) (node (node (lf 92919001325703) (lf 7583703057) (lf 69825364451415) (lf 3473717)) (node (lf 47832446984211) (lf 69823216705591) (lf 127558852591782) (lf 3408231)) (node (lf 14966841505) (lf 1794243) (lf 132507192107241) (lf 126454307012636)) (node (lf 8486322024707362447522) (lf 12544200348022960848916) (lf 1157564758855909600) (lf 16107044971)))) (node (node (node (lf 1204359) (lf 1433773) (lf 136904298930391) (lf 3244301)) (node (lf 13892706439) (lf 11363464594523139899412) (lf 1843297) (lf 3408201)) (node (lf 118209782145159) (lf 581699) (lf 1941613) (lf 3391859)) (node (lf 10805780625) (lf 6375989319) (lf 2039989) (lf 125356540198966))) (node (node (lf 13221601413) (lf 8707709976289488437388) (lf 14967070875) (lf 3440925)) (node (lf 10134659219) (lf 104465954168982) (lf 9445746397716005126304) (lf 3490133)) (node (lf 119309428007049) (lf 6912860231) (lf 69826572574823) (lf 85771570872336)) (node (lf 55528894308389) (lf 6510223439) (lf 2089087) (lf 123159530176596))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 123709890928845) (lf 3506473)) (node (lf 117108525703317) (lf 1548349) (lf 61029808136231) (lf 3440993)) (node (lf 1286173) (lf 5436383241) (lf 140203773452495) (lf 125354526933016)) (node (lf 88858040197222780681601030) (lf 132505178579089) (lf 140203706269886) (lf 16913268832))) (node (node (lf 92919001391241) (lf 132503030849681) (lf 12913288357382577635406) (lf 3408183)) (node (lf 10256777044238822162438) (lf 17114325179) (lf 128108608659625) (lf 3539303)) (node (lf 855771900466610318) (lf 6241787981) (lf 132507057856721) (lf 139648446742556)) (node (lf 1333091880732508196) (lf 52232641372183) (lf 3227907) (lf 2064619)))) (node (node (node (lf 873787397950718084) (lf 4094042157) (lf 136903762026649) (lf 3211543)) (node (lf 82209907429036952849072136) (lf 11363464594523139899412) (lf 1585320401457348688) (lf 3539273)) (node (lf 1261021641035644936) (lf 1630403) (lf 13429720636300764741676) (lf 3219847)) (node (lf 123705863938201) (lf 7449731087) (lf 1876181) (lf 16912924726))) (node (node (lf 2617319431) (lf 7449485359) (lf 51133398294557) (lf 3244321)) (node (lf 29138736029715) (lf 101717107875993) (lf 106993846205060452603936802) (lf 3424599)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 69826572574767) (lf 123154966773776)) (node (lf 95119098552453) (lf 6510223437) (lf 1720444884832075838) (lf 16644735060))) (node (node (lf 13745036271621) (lf 62125695688745) (lf 121510330736797) (lf 3309867)) (node (lf 7822230220957683957892) (lf 139100906021021) (lf 1612349146650951718) (lf 3539297)) (node (lf 6936696433977169445004) (lf 180325276237832) (lf 9372026984762365821102) (lf 16644243480)) (node (lf 100617059377319) (lf 6107603027) (lf 141304358969585) (lf 16644866148))) (node (node (lf 86321394720901) (lf 132503030800529) (lf 140202833862871) (lf 3522871)) (node (lf 10268893319) (lf 17114325167) (lf 132506789388457) (lf 3342701)) (node (lf 1318945) (lf 5167947789) (lf 9445818464107209818288) (lf 2064547)) (node (lf 101716705222823) (lf 1540282755446259734) (lf 3326211) (lf 139654083887216)))) (node (node (node (lf 2483101701) (lf 7315234853) (lf 1117012018962530456) (lf 3375385)) (node (lf 7674638256168252850316) (lf 1396149973036711974) (lf 1585320401457250336) (lf 3260747)) (node (lf 101715094462613) (lf 6778691653) (lf 139104396091565) (lf 3359103)) (node (lf 319523) (lf 16040730831) (lf 16712016089) (lf 15435874371))) (node (node (lf 4765048839) (lf 91277957943850287122137102) (lf 51132995575837) (lf 3326245)) (node (lf 46731190542357) (lf 1116994424628740264) (lf 55531981545509) (lf 3277149)) (node (lf 1270064576834273307) (lf 118211393151111) (lf 110620845065368920025317422) (lf 16912613392)) (node (lf 30239724216359) (lf 6510223377) (lf 141304358887647) (lf 125358687682646))) (node (node (lf 2751668233) (lf 62125695672361) (lf 69825498701915) (lf 3211569)) (node (lf 47830433718291) (lf 8523341883) (lf 131407143297191) (lf 3457381)) (node (lf 8117414155484147122316) (lf 12175328519692063703106) (lf 1657386792662171696) (lf 100066027552796)) (node (lf 127005875364007) (lf 51132995510293) (lf 141304224751841) (lf 131956831289446))) (node (node (lf 95118293049477) (lf 3557187603) (lf 17114603743) (lf 3440961)) (node (lf 118207768879239) (lf 4094042145) (lf 1080992019110461608) (lf 3375473)) (node (lf 6509830173) (lf 15906513101) (lf 1007667) (lf 16644374568)) (node (lf 8560118009301034123428) (lf 122060287959238) (lf 3482023) (lf 8560118009301034123428))))) (node (node (node (node (lf 1106053) (lf 385069) (lf 123709622509781) (lf 3211529)) (node (lf 11745239183) (lf 33538661834773) (lf 14967038159) (lf 3211591)) (node (lf 12282159239) (lf 175926021586976) (lf 1007723) (lf 3506545)) (node (lf 10805813401) (lf 5436465223) (lf 2072825) (lf 16912908340))) (node (node (lf 10000343173) (lf 15906218149) (lf 6376087635) (lf 3522841)) (node (lf 1812127763) (lf 105015777091735) (lf 9445746397716005191888) (lf 3391829)) (node (lf 101715094446217) (lf 954875284410613892) (lf 8855504637150434525356) (lf 3506559)) (node (lf 29140078370853) (lf 16040714383) (lf 8523833403) (lf 2064579))) (node (node (lf 11208417415) (lf 16040452263) (lf 123709890977949) (lf 3408169)) (node (lf 46732801122309) (lf 12819341499) (lf 1603340847750348836) (lf 3342687)) (node (lf 102814874558611) (lf 5436399685) (lf 132507192058031) (lf 116558433779736)) (node (lf 30239724199943) (lf 132505178595473) (lf 140754602934462) (lf 15033262176))) (node (node (lf 84122371432581) (lf 91882494582086001678942224) (lf 69825364418639) (lf 3506485)) (node (lf 47832446984199) (lf 69823216672815) (lf 1071984270166769830) (lf 3424615)) (node (lf 10403111055) (lf 1053962173398220994) (lf 132507192107217) (lf 131951865233436)) (node (lf 8486322024707295297670) (lf 1531274456545656852) (lf 3162371) (lf 2031723)))) (node (node (node (lf 1597575) (lf 1053944579064430754) (lf 123709622509721) (lf 3244303)) (node (lf 927837190414786694) (lf 1387141674136125476) (lf 53332690051153) (lf 3424585)) (node (lf 1253401) (lf 680003) (lf 62129722662989) (lf 3252619)) (node (lf 15100813465) (lf 7449731143) (lf 2072805) (lf 126456051843126))) (node (node (lf 11074183301) (lf 1433647) (lf 122060556427418) (lf 3490077)) (node (lf 84672462880915) (lf 101167352037526) (lf 9445746397715736690848) (lf 3539285)) (node (lf 6789122479188201341064) (lf 6912925767) (lf 62129856897103) (lf 100065222246416)) (node (lf 55528894341157) (lf 7583965263) (lf 69827243663455) (lf 126458065109076))) (node (node (lf 1122313) (lf 8781505959783715618958) (lf 139103322218701) (lf 3522857)) (node (lf 117108525670533) (lf 4094124085) (lf 1612349146651181126) (lf 3473761)) (node (lf 85837127663781805736280084) (lf 180325276237892) (lf 140203773452463) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 132506252353681) (lf 141304359002361) (lf 139653010145376))) (node (node (lf 756683911430455428) (lf 97318390276241) (lf 123710025195735) (lf 3424567)) (node (lf 10268893331) (lf 12819292335) (lf 136905372803303) (lf 3178861)) (node (lf 999887088542466190) (lf 7315529805) (lf 9445818464107210014928) (lf 2031651)) (node (lf 1333088032240467976) (lf 1540282755446358086) (lf 3252619) (lf 17046683755)))) (node (node (node (lf 1089541) (lf 3288702989) (lf 136904298930329) (lf 3227927)) (node (lf 114908697059465) (lf 1387141674136010772) (lf 12986944728738600452128) (lf 3162443)) (node (lf 1261025489527685128) (lf 1613893) (lf 139104396091621) (lf 3309947)) (node (lf 123705863938193) (lf 100949364644900102929432590) (lf 17249018089) (lf 139650191573046))) (node (node (lf 4764803079) (lf 4228243495) (lf 53332555767885) (lf 3178789)) (node (lf 46730922074131) (lf 136901614297257) (lf 1876069) (lf 3473751)) (node (lf 7969822190145161576584) (lf 56630687883271) (lf 69826438291535) (lf 126453501706256)) (node (lf 125905692598437) (lf 7583965261) (lf 1720444884831944766) (lf 16913170516))) (node (node (lf 1677795333) (lf 3288719377) (lf 139103053652125) (lf 3326251)) (node (lf 7822230220957885309060) (lf 139100905906333) (lf 131407277777095) (lf 3342691)) (node (lf 8117288054694580748428) (lf 180325276221448) (lf 1974385) (lf 16912678936)) (node (lf 100616656707719) (lf 5704933395) (lf 141304358969569) (lf 16913301604))) (node (node (lf 95117487743109) (lf 1080961229026328720) (lf 15101321431) (lf 3350935)) (node (lf 12282175639) (lf 1144019321196298414) (lf 136904835899561) (lf 3244399)) (node (lf 2214830105) (lf 7315628109) (lf 9445818464106941382832) (lf 17046986878)) (node (lf 101716168335497) (lf 122610110881991) (lf 3350935) (lf 2064632)))) (node (node (node (lf 4630585349) (lf 7315365933) (lf 1117015867454554264) (lf 3408153)) (node (lf 7674638256168252850312) (lf 1396149973036711958) (lf 1585320401323032608) (lf 3293515)) (node (lf 119307280507029) (lf 5704818693) (lf 132507057627309) (lf 3383707)) (node (lf 811043) (lf 14027448463) (lf 16712016057) (lf 16107044931))) (node (node (lf 10134560903) (lf 11879702695) (lf 12839366271999406604316) (lf 3211559)) (node (lf 29138736029701) (lf 1531963) (lf 59930162274341) (lf 3293533)) (node (lf 1270064576834265106) (lf 127007486173319) (lf 110621361578709332567638062) (lf 139647641436176)) (node (lf 56628003282983) (lf 7583965201) (lf 141304358887615) (lf 16644751446))) (node (node (lf 79790579942186610048679940) (lf 7583703085) (lf 53332690001999) (lf 3375413)) (node (lf 30238247673863) (lf 4228309039) (lf 130857454854342) (lf 3506533)) (node (lf 8117414157133615890572) (lf 1679555) (lf 13577312605488510795824) (lf 116558702215196)) (node (lf 127005338427527) (lf 1531274456545771588) (lf 141304224686305) (lf 16644882534))) (node (node (lf 112711552966797) (lf 3959873587) (lf 140202699612375) (lf 3473729)) (node (lf 118209782161559) (lf 1441185969645944864) (lf 1117024664621449384) (lf 3408241)) (node (lf 2214797329) (lf 13758931085) (lf 811091) (lf 16912810024)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 3514795) (lf 8560081976655523119240))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfba2d4c5070b51 0x117c1f747fd865e 0x19c00a47ff866a 0x1c44366480180c2) (w 0xf4c1f848038c42 0x201e2bd85b6900b 0x1bfc404c71b0db5 0x203606182909017)) (q (w 0x12141fe480f84f2 0x204e38f86b09023 0x1c7c33548158d16 0xa7c40cc61d102f) (w 0x206e06182790226 0xbc42e282470561 0x16ac16a82d7041e 0xb9c0de829c903b))) (q (q (w 0x18dc32981b30416 0x179c2f685e90bde 0x38c0894637800a 0x208629685b4903f) (w 0xa7a411c8130c39 0x19cc412c5b70afa 0x1ae42fd85ff0e46 0x160c1f848278d6a)) (q (w 0x20ae13c829e9053 0x1002416c3d307c1 0x1c7c38e482f81f2 0x20ce2c387869063) (w 0x164c3fb48358f0a 0x63c09b48378b1a 0x20ee25984ce9073 0x1ac441ec71f0d49)))) (q (q (q (w 0x198c388862c907f 0xa3614681511083 0x1a62421c71b0cf5 0x1c7c36448458e2a) (w 0x1274424c71d108f 0x213641f83e29097 0x1c2e301870b0b09 0x1002331c7110cc5)) (q (w 0x1c1435b484f8912 0x15fc26248518dd2 0x215617982ac90a7 0x1b2c42bc71b0d4d) (w 0x211e42386b090b3 0x1a04368c6d30da1 0x198242ec49d10b7 0x217e17f88439086))) (q (q (w 0x18b4354c7110d51 0x10021f2c15107ca 0x15ec2d9486188ee 0xb842db486387de) (w 0x219e0ed804c90cb 0x3a2434c71f0cf1 0x205c33c40e98c2a 0x21ae183829d0c2b)) (q (w 0x10962148425092d 0xa72436c18702dd 0x9e4149486f8cd6 0x21ce38f86fc90e3) (w 0x18ba419c58d1065 0x16443da462f8bfe 0x1a7a43bc58710eb 0x82c1ae86550d8a))))) (q (q (q (q (w 0x21ee0eb82ae90f3 0xe561c8839510c5 0x195a431c2d90559 0xfba32bc20b0bee) (w 0x1604262487d900e 0x2206244882e90ff 0x186a30bc70f0c2d 0x1c6c330461b8bee)) (q (w 0x1dc43d180149107 0xad415d87928f47 0x115c28d85aa910b 0x22263698666910f) (w 0xf8c149888b8d5a 0x1aaa447c279111b 0xf8c448c6dd0e0a 0x216424f4893898a))) (q (q (w 0xbae175820e912b 0xc22434c8690e39 0x22541f348979086 0x226636986ac912b) (w 0xffa44dc50d0b55 0x1c7c371489d88ee 0x22862d285b6913f 0xf8a451c44f094d)) (q (w 0x195410548a58b06 0x21ce439871c8cab 0x12aa453c5b90ac2 0x524217442b8856) (w 0x22ae30a83029153 0x22b6301866b0541 0x4e2457c8430521 0x2002458c175009e)))) (q (q (q (w 0xb8414e48018282 0x32c06480149167 0xb84455829c916b 0x198438d86469157) (w 0x6b4131828f03da 0x22e60588134916f 0x19f245dc0cb0271 0x22aa324c6490e22)) (q (w 0xa42455c2d302fa 0x1ae443e48bd8b06 0x19cc2fd85ff0e46 0xb84230829d0cde) (w 0x22fe38886b490fb 0x2194460c3ef0e46 0x118443e857d0b06 0x230e388868e90fb))) (q (q (w 0x231e1aa88c58d9a 0x1c4433748c9893a 0x16dc14e88cb8e46 0x233e38785ec919b) (w 0x1a6a468c0050ca6 0x233e1ae8005119e 0xfba469c279051d 0x161c3ab48d588c2)) (q (w 0x1a9c38d868c91af 0x21ba46dc34f11b3 0x21aa437c68b0c06 0x112c217486b85c2) (w 0xb8418348dd828a 0x23862c0829c91bf 0x83a471c2790539 0x131216ac2d505ae)))))) (q (q (q (q (q (w 0xb2417b48e5835a 0x17d217bc17302de 0x15fc26045f58bee 0x17e435386db07be) (w 0x239e36884948bef 0x19cc474c6d30d71 0x7b2476c3ef11d7 0xb8447148ef835a)) (q (w 0x10e406283e091e3 0x23d624485c291e7 0xfba47bc8590931 0x210c18148f987a6) (w 0xeec24f48fb8522 0xd9a47fc18111fb 0x15dc2b883990a3e 0xa942e2451f862a))) (q (q (w 0x168c1fb85c29203 0x240e1d0834287ef 0x7d40f149058b86 0x162c20d4907847e) (w 0x98c0f8441b8b46 0xd5434985ff0c9a 0x242602e85ff8776 0xfd4475c8eb0541)) (q (w 0x1a4a485c0e304f2 0x243e326890d8da6 0x464313c6010c4d 0x244e24084009223) (w 0xf9a48ac05d06a9 0xc741ef4917863a 0x1d6e05e875a9233 0x17be2f785ed0009)))) (q (q (q (w 0x15ba48dc61f0231 0xdf4294491d8756 0x15da294c5710aee 0x50c0b8491f8756) (w 0x248e32b86fa9243 0x1b342fd868f069d 0x2c41f34925893e 0x193e300864e924f)) (q (w 0x21ba33ac6010ce9 0xeec1aa492985c2 0x56a496c05d1257 0x30c438492f8286) (w 0x19a6300866890e3 0x127a468c8d10415 0x194c1054931918a 0x24ce34d835c8ca7))) (q (q (w 0x1b3c381c7050e05 0xeec498892a926b 0xeec18e8924926f 0xc7406188949273) (w 0xd3a49dc7d70f0e 0x173c3ec493d863a 0x17543f9493f8fae 0x176c3fa49418b9e)) (q (w 0x24e44a1c9410ff6 0x1fca4a2c181127e 0x60449c893b123e 0x16340fa85870fae) (w 0x1714152824303c6 0x12c0d1832907ee 0x24ee2c387fa923f 0x247e1948945123e))))) (q (q (q (q (w 0x120c4a2c145085d 0x24f228fc5290a3e 0x21bc28f87f30776 0x16340fa878704f2) (w 0x1f5c3ca876b03c6 0xb6412182a50fda 0x24ec1fb85c50b0e 0x12c0dd81a30652)) (q (w 0x10e421884dd09b6 0x147e06c840083eb 0x2c404c804f0231 0x1e40ad815f02d2) (w 0x994166873d0312 0xc1c181820f04a2 0x68c16c824305da 0x188c34785fb0cfa))) (q (q (w 0x17343f686910bfa 0x17ec366849d08b2 0xeec0c0893d0d1e 0x250c26e87fb0ed6) (w 0x7d449f85870652 0x136c48f84310872 0x10e444a41f589ba 0x21be1dd88948bfb)) (q (w 0x247e330871b0c3d 0x1a320fac58903e9 0x98c477493f9012 0x1a9c4528292928f) (w 0x187c2fc89498cc2 0x1804384494b8232 0xa4a300c6830ac6 0x1c14348494d8186)))) (q (q (q (w 0x1d6a4a7c6230d23 0x9e4494475b8186 0x253c08c4929927a 0x22cc2be886492a3) (w 0x1b24301866b0e3a 0x57a4a9c181093a 0x50c165495580ea 0x1744a8892a8597)) (q (w 0x464401849e92af 0x238c40c811892b3 0x15f42db495b8186 0x257e42b861e92bb) (w 0x20ca4b0c43707bd 0x6ec4b1c66b11c6 0x124b2c79505c2 0x1e1a2f3c5e90bce))) (q (q (w 0x1f5a2f4c2790b1a 0x25a618e89678b12 0x116410285a10801 0x3640d288070efe) (w 0x25341f1804f00ba 0x1e1c061895b1036 0x17ec39189690b1a 0x6040dd88b30cde)) (q (w 0x9442f4879505c2 0x197c33c86a5060e 0x60426d89650c06 0x16860fa879505c2) (w 0x10c421c89450ed5 0x254c24f836708b2 0x15c42bb83ab06fa 0x19e4364830704a2))))))) (q (q (q (q (q (q (w 0xb840c087ed062a 0x17a430189628bd3 0x6ec3ca82e10b42 0x1fcc19d84dd09b6) (w 0x6b44a545a183ea 0x20cc3eb80c3063a 0x7643bf805d0b12 0x1dfa2d0c1810b42)) (q (w 0x1f5a2f4c1d91212 0x1e542c488331252 0xeec0fa81bb0652 0x6b43eb41f58b42) (w 0x7d2337c5891066 0xca42c385a10bd2 0xf820fac8d70376 0x197a2d0c5f90d4e))) (q (q (w 0x38c43883f31026 0x1c1432545e987a6 0x250a325c6230bf3 0x11643fd85cb1212) (w 0x6ec19483ef11aa 0x17408c45cb89ba 0x172c35886030c3a 0x764152877f0302)) (q (w 0xf4c19485e90f2a 0x208c1f942a58186 0x17a61e980e3103e 0x23543fd82f30b95) (w 0x1e540ec877f07a6 0xca406181810bd2 0x21c621c84988b97 0x9e4484c8eb07e5)))) (q (q (q (w 0x11842db492981c6 0xab416c82f30ff6 0x15f40c0811301b2 0x187432f8723129a) (w 0x1ac435a86030bf6 0x19bc15285cb0186 0x24a43ca81d90efe 0xca43e083d31066)) (q (w 0x7d60fa88d70376 0x2532152c2f30b99 0x1b2c47e45cb8cd2 0xf844af81128bf7) (w 0x188638886208c07 0x24a608986b58cfa 0x2352483c1a3120d 0x161c0fa494587a6))) (q (q (w 0x252e2be85b283eb 0x248a4a9c3150685 0x16dc11d853d05ba 0x17408b49238b66) (w 0x258e2cd82ac92b7 0x7ba4b2c0bf0231 0x7d43db496b835a 0x19ec18141f58b0e)) (q (w 0x1894444829092db 0x211c24e48898226 0x253c08b496f87ea 0x9ce139809c92e3) (w 0x2ba4b9c90f12d5 0x162c0fa49758282 0x25de48886d483eb 0xf424bcc57d0521))))) (q (q (q (q (w 0x64c04c809f00f6 0x216e42d849e92f7 0xeec286856f0fe5 0x1a2c36c834f098e) (w 0xc744a286b10e3e 0x1dfc3eb87fb0cde 0x16242e187b70f82 0x22c22b7c5990b0e)) (q (w 0x252424e896b0162 0x1b4c38d86cd0c9a 0x1a3c349868d0e22 0x1daa4bec31d069e) (w 0x2c406281330326 0x1b4c36f84c692ff 0xf8c2b986ad0a1a 0x1c840f6880704a2))) (q (q (w 0x25fc4a4871b0c8e 0x25f41d583bd0e7a 0x19bc18e87fb0bc6 0x1dfc3eb84590b82) (w 0x162416c84010f6e 0x104407f89630b0e 0x137426d83290376 0xae40ec8833091a)) (q (w 0xeec4a145c183ea 0x1a34359834f128a 0x1402985fe8d5b 0x1c3c37785ed0a26) (w 0x1a5c34d821f0e26 0x10dc2c0835d051e 0x131c05c80c70866 0x1b6c4a483df11ca)))) (q (q (q (w 0x1ab438d86610d4e 0x1f5c1e9866f063a 0x1e943f587c10efe 0x161c2c487b70ee6) (w 0x17fe07b812e8bdb 0x198649e890f128d 0x17041a183850bd9 0x12c18a83290376)) (q (w 0x15ba2e0c83303b2 0x10441a183a10732 0xc5419485c10b46 0x76426e84db0096) (w 0x1fb22b7c1f50572 0x162c2b745c18b0e 0x17b61dd86608adf 0x19ac330c71f0c89))) (q (q (w 0x5b440081308d37 0x60c353c73d01f2 0xc1c13086a68d5b 0xc540d188b50d5a) (w 0x21f43e082e10096 0x19ac38f86790652 0x22aa353c1bb11e2 0x19cc47846ad84f2)) (q (w 0x1ae64a286b90da6 0x24143fd46db8ff6 0xca40dd87c10d72 0x20cc26e804b062a) (w 0x162c3db856f0f2a 0x17b43f946b98b0e 0x78c3bf820d0a52 0x10442d182bb120e)))))) (q (q (q (q (q (w 0xca40d181bb0d72 0x7d426e84db0096 0x1f5c3f6856f1066 0x161c2c587b70b12) (w 0xd3c049873c841b 0x5d40c9830712d6 0x1a9c33c86450d16 0x1ab4335876b0e3e)) (q (w 0xca40dd82e111e2 0x78c1218245063a 0x1dfc3ca804b0346 0x14a622c882e8127) (w 0x16243eb81e90125 0x161c2cc858b0f6e 0x1dac0c980a08127 0x1ab411381b90056))) (q (q (w 0x9d42b9806d040a 0xeec1de87f30e7a 0xa0c0d181bb0756 0xd44458849c8057) (w 0x1c7c45a868b0d92 0x23c4356866b0ed6 0xc5419481a30376 0x24c3bf802b0096)) (q (w 0x1edc18e85990b36 0x1e542c487d70b16 0xae2cc85290b0e 0x136c01588810ff5) (w 0x15bc2c381f509ba 0xae10685991066 0xb6436986730539 0xe841a785cd0d26)))) (q (q (q (w 0xca41a1831d0776 0x12c0dd8941062a 0x1f0436d879504f2 0x1f5c3db820d0056) (w 0x161c2c4858b0f2a 0xca40dd88330ade 0xfec481402b89ba 0x211c24a4093862a)) (q (w 0xd7442286c283eb 0x22021a1c46d041b 0x3dc15643518822 0xfde1fb890487f7) (w 0xaec0f1446d862a 0x1714121846d0572 0x90e02581a31276 0x11b618386150545))) (q (q (w 0x14a626e847d0b85 0x1e2c3dd890b0f01 0x170c22c85290e96 0xac2c683290376) (w 0x240426e88f509ba 0x12c18a83f709ba 0x90c49d84dd09b6 0x1fea121c4db09ba)) (q (w 0x90c01587cf0bba 0x136e494830887ef 0x1f32294c71f0db1 0x90c1fb85cf0bae) (w 0xae41fd42438056 0x15dc1be857087ef 0x7c4325811887f7 0x1740f8456f80ba))))) (q (q (q (q (w 0x133c2bc85ba8ae7 0x16662bf84ce8aef 0x1c722e7c52d0b65 0x1c4439145ed8a52) (w 0x1a4e27584e48cd7 0xff2353c8d906ad 0x20fc1f046ad88e6 0x11f42e346b9900a)) (q (w 0x4464a781108db7 0x1e06024804b055d 0x21e23ddc3a30aa9 0x134a3f6c5370a72) (w 0x20541a948018afe 0x21163888700900f 0x157243ec6fd0ac1 0x15e426748ab9016))) (q (q (w 0x22d61a585609163 0x1b9a448c8910981 0x20f438e466b8cd6 0x1ba638286e88e3b) (w 0x12ba41ec477095d 0x12aa47ac3c308e6 0x1b8a480c46f088e 0xca427446618cc2)) (q (w 0x240e0dd852b0dc7 0x4ca36ec7050db9 0x1a3a482c137004e 0x21c127468f908a) (w 0x6ec19484e4849f 0x241e2038400908b 0x1eba330c66109a9 0x1ac2485c7b30a5a)))) (q (q (q (w 0xc741f984c50a52 0x1392294c4b3065e 0xefc1ab46b18086 0x17d62fa80049253) (w 0xaba4a4c05b06ad 0x784157494f8082 0x25f6043817292c7 0x16e2175c2f105d5)) (q (w 0x1a3c1aa497f90d2 0x26061df852d0ac2 0x10024c1c4b309a1 0xb64154498588ea) (w 0x1a1434149878376 0xaa412281728d07 0x12cc269424585de 0x1c443734989865e))) (q (q (w 0x1ae61e986b88dcf 0xa7c388c2d90b8d 0x83c17685c69317 0x263e18e87d6931b) (w 0x154a0f2c1a303c9 0x142c2a845538a16 0xd1618a83448aa3 0x78a189c313064d)) (q (w 0x68c0f341e38346 0xc9e285855483cf 0x6e2284c5090a4d 0x161c33741a18342) (w 0x142e28587ba8373 0x144a28ac5010a29 0x6740e845138a02 0x7360ce81cc83a3)))))))) (q (q (q (q (q (q (q (w 0x73a0e9c19d03a5 0xc3419c419d833a 0xce6281853e839f 0x14f2293c5030a81) (w 0x141425a453d8a06 0x6ce0cd81b2896b 0x1fb21cac4670729 0x66c31b453f8a06)) (q (w 0x15062f980048337 0x122aac5eb0009 0x184c05540058be2 0x82e328820a8157) (w 0x8f22f5c6590479 0x1a5c1ae423d8cb6 0x17ce34c835c8be3 0xd72309c69d06b9))) (q (q (w 0x1a841ae46378d3e 0xe5e351839686bb 0x161225ac6d70969 0x1c642d445858e1a) (w 0x16a638b85a88ca3 0x2aa1cbc71f072d 0x1c6c2c240ab8e36 0x184638286108b0b)) (q (w 0x18922f5c7050bd5 0x1a1431846258da6 0x8f6342823c8c63 0x15522f8c7130be1) (w 0x1c5410545558e2a 0x17ce38a85f28417 0x18e2304c70f0c11 0x1c3c32046398e1e)))) (q (q (q (w 0x1637c80048c83 0x1afa309c6f90c25 0x1b142a046598d8a 0x18de36286368a83) (w 0x18aa31ec6770c79 0xd8400a462b8cee 0xc5618a801486c3 0x521afc35f0029)) (q (w 0x1e9c00a436586ca 0x563d480148cb7 0xd9a009c01306cd 0x3c1b3400b8016) (w 0x67e0cf84b4801f 0x521b3c7750cb5 0x6b426340158eee 0x6b443f828e896b))) (q (q (w 0x19be169876a8cb7 0x19de13e827b11a1 0x196e44188090cb5 0x2c00780130f45) (w 0x3c43d146858fd2 0x764272469781f6 0x1a7633a829e8d33 0x2012253c3c3094d)) (q (w 0x225c147469f904e 0x1a8e2d388648d43 0x1afe12082490131 0x1b161eb83d5119d) (w 0xd5a369c0bd07cd 0x257c1f346d78776 0xd5a382c1190df3 0x1164202470d9262))))) (q (q (q (q (w 0x215c45282908e1f 0x71446847139106 0x42c15641bf837e 0x1c5e295855c8e2b) (w 0x228238cc0db0bdd 0xee41ae471b88ba 0x70c4c1471f8762 0x1430c80ec8eef)) (q (w 0x14ac22c85c28f4f 0x15842d8849c8f53 0x1eee13183088b63 0x1fb628085030ab9) (w 0x1c2243fc48111b9 0x40c05748978c4e 0x1c242d848a18282 0x1bcc28a45b18daa))) (q (q (w 0x212424c48a58c6e 0x2376219845d0e36 0x36c498c281053d 0x12e625c85849323) (w 0x12624c9c43307bd 0x171a4cac43308ba 0x12f42c249978912 0x266623f8684897b)) (q (w 0x1a124cdc1c309a5 0x133a4cec4870902 0x158a4cfc4b30a5a 0xc224d0c1f3097e) (w 0x15f414e49a38d06 0x17418e8356934b 0x26a60e082a0934f 0x1c621dcc3b9093d)))) (q (q (q (w 0x20c4412471981be 0x209636a86c90cea 0x26ae08181090f45 0x26b611982350b69) (w 0x26be11982350b71 0x14042f886ef0a25 0x8c44d289ac8be3 0xbbc12746ef8466)) (q (w 0x26962e885c2849f 0xd724d8c2f30b8d 0x141426149b38c36 0x26de2e885c6936b) (w 0x134a4dcc58109a5 0x8c44c149bb8076 0xe44dd49bd846a 0x265e17989969377))) (q (q (w 0x13024dfc4890ff5 0xddc26349c18966 0x2cc22049c386e6 0x184c2f786bd016e) (w 0x140c2d940b39266 0x169c2db44418a0e 0xddc260450785ba 0x26d628089b4938b)) (q (w 0x2a605b80a907c1 0xffa4e3c10b0561 0xdbc2fb49c988b2 0xca44e4436b86d6) (w 0x140428284c086df 0x27262d385b48a0b 0x8b24e5c1bb0561 0x45a4e6c0790a3a)))))) (q (q (q (q (q (w 0x96c32a49cf9006 0x77427049d184a6 0x23141ab49d38a8e 0x19240f848c5893a) (w 0x275617585c68c93 0x134a463c8c7093d 0x141c43c41c5838a 0x275e1ea83de8a0f)) (q (w 0x2766310867d0605 0xc1a35ac6b50231 0x112c342497f92fe 0x1a441ab49db88ae) (w 0x70c0f749dd8c46 0x278619483fe93bf 0x170a429c85307bd 0x27962ea89e38a86))) (q (q (w 0x18da4f3c6750dd9 0x24ca4f4c46308ba 0x264a4f5c46308ba 0xca41a9499387aa) (w 0x27be085885493db 0x2312325c64b022d 0xca420248c5877a 0x464401849c93e3)) (q (w 0x27d61a0840293e7 0x27de33c8817053d 0x139426f824703c5 0x91e42c83e683c7) (w 0x12644fcc85907c1 0x27f641885b493f7 0x171c2e1824b0aa5 0x126442485b293ff)))) (q (q (q (w 0x280e03d815e9403 0x9b4502c0870139 0x282617a85c4940f 0x21404c4a0b8a96) (w 0xd3c1c6849c941b 0x26f41834a0f875a 0x284619483fc937b 0x284e186830b069d)) (q (w 0x285616f81c90539 0x1c6450bc1cb0541 0x286632a86530a82 0xe2e1c58387099d) (w 0x138250dc34d0231 0x28762d684df0486 0x135e26b83a30689 0x1272049c0490125))) (q (q (w 0x5f44384a1f877a 0x288639385b890e3 0x2602511c7030ac1 0x10c1a24981865e) (w 0x103c07c8860944b 0x1ac602086b0944f 0x100a514c0ff0801 0x14bc31b4a2b81fe)) (q (w 0x10041d08344945b 0x3d409b4a2f8806 0x133a518c061031a 0x16e2519c52f065a) (w 0x24d424f4a358a5a 0xc7444a4a378ac2 0x1ff43d484ce9473 0x20043fe47a9865e))))) (q (q (q (q (w 0x137c01584e09003 0x14b44748a209477 0x20fc48c4a218ffa 0x1b4a51fc7fd147b) (w 0x13ac51d46d3863a 0x290e29985b29483 0x14cc1958395072d 0x133a1cac8311026)) (q (w 0x2144269439790a2 0x12cc18e8892948b 0x4ee09d814e948f 0xf8a494c0591251) (w 0x12cc2614a499122 0x108421383e08987 0x292e07183f2884f 0x22ea526c6f90225))) (q (q (w 0x104441748bb80d6 0x293e0c08112905f 0x294605e843907cd 0x209e23082e1104d) (w 0xa42438c46110e1 0x9340b94a539116 0x204c46a4a558b92 0x29661e784ac94af)) (q (w 0x102c4404a5b8bbe 0x297602783529103 0x297e25683ab069d 0x1aea530c0c50521) (w 0x19a4148469d8d3a 0x29962c387a094c7 0x299e20083a10805 0x53a534c4090801)))) (q (q (q (w 0x2182535c2911082 0x1b40974861881a 0x1b742624a6d831a 0x9841834a6f8cca) (w 0x299653287a494e3 0x133a539c69106a5 0x16d253ac5cf0cd6 0x1242004a7785c2)) (q (w 0xcf41ff404987fa 0x4242024a798212 0x29f6023840294f7 0x156a53fc1950955) (w 0x292a405c4c11016 0x12aa540c353102a 0xb8414f4a838316 0x2040b94a8584f2))) (q (q (w 0xcf4202408185b2 0x2a2613c8584950f 0x15d2215c42d0855 0x5dc089442d8482) (w 0x2a2e237842e8aeb 0x1582529ca5307c5 0x284a546c265077e 0xc3426786eb121a)) (q (w 0x1582509c52d0622 0x1a441a74a8f84c6 0x227c2694a918d6e 0x212e42585b89527) (w 0x2a561e6807b0141 0xc0a505c5d11415 0x3e40984a9782fa 0x2a6e1a283fc9533))))))) (q (q (q (q (q (q (w 0xac24d1c2631345 0xeac2564a9d85e6 0x14ac1524a9f88b2 0xa2614485849543) (w 0x7ca551c04b0689 0x7641574aa584c2 0x2aa60c78132954f 0xc02515c0431455)) (q (w 0x5d409b4aab84a2 0x2abe32081d2955b 0xa82558c0c3103d 0x2144334ab39052) (w 0x2ad603d815690cf 0x9ac2b84ab788a2 0x9ae2d582d50a8e 0x15c61bb842106b9))) (q (q (w 0x17d2273c54309cd 0x2a2a55cc0b9018e 0xbac2e24a8b888a 0x38c414829e9577) (w 0x83a414c813102e 0x19dc14842c7858e 0x2af620c81328cef 0x154a55fc4ed0d31)) (q (w 0x1312126c24d074e 0xf4c2944ac1863a 0x2b0e0ec82aa8a53 0xfda4ecc9d90225) (w 0x43443d4ac585b2 0x2b1e2a185c490f7 0x1c3a564c3bb0ac1 0x11642e7470f8652)))) (q (q (q (w 0x2b361de849e9597 0x2b3e27083a312a5 0x2872568c0f7154d 0xb6436d4ad38a86) (w 0x2b5e20b85a295ab 0x8ae1c0822b0a11 0xee21c0c4190261 0xe6c25843b9886e)) (q (w 0x14262d285848737 0x2b661bb836d0ac5 0x1dca569c4ef15a5 0x199414747738b0e) (w 0x1dcc3b74adb8bf2 0x1dce03581388edf 0x16aa45cc04f1171 0xad41574add8a3a))) (q (q (w 0x19ac2e74adf83b2 0x67e188819e95c3 0x2ada188c5d1158d 0x14042b84ab7832e) (w 0x2b1e0068a2e8ae3 0xe52452c5011149 0x13c4135439588ce 0x34400480d684d7)) (q (w 0x3461b6836a8013 0xd7206bc3af0729 0x23921b5c433086e 0xa241f143958966) (w 0x1b9435987a88513 0x16ac115815e8f53 0x2944dd88d08457 0xa4c14782330582))))) (q (q (q (q (w 0x19a447182a103da 0x70c13c86750c9e 0x85414742c18ede 0x193c33482c103da) (w 0xa4a160c1c304f2 0x9e433482c10036 0xd2426242c194ca 0x1ddc28182c10dc2)) (q (w 0x12cc0e184d303de 0x1dde0d882928583 0xc74353c6a707bd 0x174c2e148d187a6) (w 0x29662ec8a5895c7 0x2ace40b88131565 0x24641f18ab906d5 0x29bc1494ae58ede))) (q (q (w 0x2b9e20e84aa94df 0x208e08988231009 0x133a470c8e109a1 0x2bae2598ae9865e) (w 0x352576c0e30229 0x233a006c00d000e 0x20141f780dd066a 0x1b0c23540d58ede)) (q (w 0xcbc1f946c38be6 0x2bbe28784c0919f 0xa0607282810541 0x138a578c2390a4d) (w 0x153c2e64af38a9e 0x130410e851295eb 0x12aa10ec57f098a 0x1144256439b8736)))) (q (q (q (w 0x8e42b04af78792 0x15ec5214af98462 0x158410c88a49487 0x27dc1804afb8ab6) (w 0xb1a4fbc2e104f2 0x55c0ac82490452 0x3aa114c17110da 0x92614f829d0072)) (q (w 0xb1e2d284650b65 0x203257ec19102dd 0xf14005480d84f6 0x174c4d84aff8796) (w 0x248e3b789229603 0x6fa29fc76f0a7d 0x1dbc2f341bf8ede 0x163b780048bcf))) (q (q (w 0x1b122aac76f0aa9 0x1dbc2fa46c58ede 0x17be3b785ee8beb 0x19522a0c76f0a81) (w 0x1dbc32b46558ede 0x194e3b786528caf 0x1e9a105c76f0415 0x1dbc28347a78ede)) (q (w 0x21e63b788788a0f 0x2ca4e8c76f13a1 0x1dbc38c40b38ede 0x28663b78a188e33) (w 0x2ae233bc76f0ced 0x102c3df476f8ede 0x10543a44ab98eaa 0x1e8a55ccab90812)))))) (q (q (q (q (q (w 0x10443a34b038192 0x32c3d147ab8f56 0x190c0ce4b058192 0x150432a4b078a82) (w 0x14f42f786f69613 0x1ff446a838f0662 0x1eae55c87aa8def 0x1382585c0c311f5)) (q (w 0x1cf2276c1d909da 0x1dbc1ae4b0d877a 0x2c462f38604961f 0x2c4e0d985410c75) (w 0x73632986410399 0x229a58ac4670b71 0x10cc4fd4b178776 0x11842dc4b1988b6))) (q (q (w 0x1e8c03281369637 0x208a34bc8bb0d2e 0x17d41ae4b1d81c6 0x29401d8387163f) (w 0x201424a80230642 0x1b441f083df07de 0x1c8c3938857117e 0x8e23083d30e42)) (q (w 0xd3a052c2db13a1 0x57a590c3ad0656 0xa4a0aec15d02c6 0xa40fe4163835a) (w 0x2ec3af40298406 0x845894b238186 0x131a592c28f0522 0x1dbc0cf4b278516)))) (q (q (q (w 0x3a2594c32f0662 0xd0427240e98aaa 0x116c4994b2b83b6 0x8d429e4b2d88be) (w 0x2cc61698a60965f 0xa7a599c319163d 0x239259ac27901c6 0x10c4a94b378b02)) (q (w 0x2ce60d681f28087 0xaba53dc34114f5 0x2b409c4b3b81fe 0x70c4714b3d826e) (w 0x2d060618114967f 0x2ba24f0c9e109a9 0x239c3834b438b02 0x252e4a5829091cf))) (q (q (w 0x7ca5a2c42110f1 0x2b6e0d6827915b6 0x4ba559c0e31565 0x3941f84b478196) (w 0x2d2e07f81369693 0xaa22e0c5c10fd1 0x21e23f4c2b501ee 0x1c4c3724b4d85be)) (q (w 0x2d462968ac8969f 0x2d4e16782d10cad 0x27aa5aac8430601 0x12454d4b578bde) (w 0xe525acc4771537 0xcbc4004b5b863a 0x2d760c083069003 0x2d7e06480ef14d9))))) (q (q (q (q (w 0xa7236dc2f30db5 0x19d444f89b99372 0x2d8e085840496c3 0x4c25b2c0f907fd) (w 0x7b2512c403144a 0x10742574b67837e 0x3a605c80e896d3 0x2002025c04b14f9)) (q (w 0x21e2400c813113e 0xa2c18445318a62 0xeec230849494fb 0x2db6061871296d7) (w 0x24fe260893f069d 0x2dbe288850f10f1 0x173a35ac6b50611 0x1b9c57448c19182))) (q (q (w 0x173c46087230afe 0xa3a460c32f0a5a 0x25dc47e4ae9835a 0x116022834492ef) (w 0x194a5b8c31d07c5 0x36c0894b738e32 0x118c29b85b296eb 0x30c18e871296ef)) (q (w 0x2dee2a089d096f3 0x2df60d4825b03e5 0x15c02885550cb9 0xb744e44b7f84ce) (w 0x143c06885629703 0xe1c52183ee81a3 0x194c0e085ee9707 0x2e1e1318562970b)))) (q (q (q (w 0x17d25c4c2630601 0x156a5c5c0dd01c2 0x194a10cc5610432 0xe4c1a146098c12) (w 0x674105863e971b 0x241e0858906971f 0x2e4617182dd0ca9 0x22c44104b9393d2)) (q (w 0x13525cbc52d172b 0x17c25ccc2a90376 0x15e42684b9b932a 0x2e7e29685cf173b) (w 0x17ba5a3c06b168d 0xb6c3294ba181ce 0x2e9620c81369747 0xb7c17d83b910f1))) (q (q (w 0x8dc11d84d08773 0x92400286188477 0x18660e085408493 0x158a5d3c31f07cd) (w 0x60c5384ba9843e 0x2cc42c188f294e3 0x17ba5d5c66910ae 0xe242b04bad818e)) (q (w 0x11f45804baf8726 0x2ec607385f49603 0x2c525d9c5d30b8d 0x27141ef4bb59722) (w 0x1af421f49c58642 0xd6c21f46bd8c26 0x215c1e98b70976f 0x2eee42b8b709773))))))))) (q (q (q (q (q (q (q (q (w 0x7bc0f9823103a5 0x2efe5c5836a977b 0x1f925e0c03d03dd 0xd2408a4bc38ab6) (w 0xd261e983e307e6 0x25825e2c2370601 0x6bc14b4bc78642 0x30c5b84bc985a2)) (q (w 0x28225e6c3d31797 0xcac58f4a098a9e 0x2abc3294bcf863e 0x2e7c4c38a34955f) (w 0x2f462fa836a930f 0x7ca5e9c1e109c9 0xa5a010c01b0042 0x1d325eac1a705a2))) (q (q (w 0x31c0744bd78b1e 0x16941ae40e994ca 0x2f662dc85b7071e 0x2f3c59485a50e15) (w 0x2e41e9831d0632 0x2f76042804c97b7 0x194a5efc3870939 0x145212ec25d04aa)) (q (w 0xb3c5b34be186ee 0xd645db4b6785a2 0x108c1618650976f 0x194614d83008847) (w 0x2f3e18c8331179d 0xe9e0b983a70b99 0x7ba5e0c0371781 0x2f041f980390066)))) (q (q (q (w 0x2f8e2c787d29783 0x2ebc2108ad90d79 0xa16142870a95b3 0x270c385c421087d) (w 0xcc40298352975f 0x2f9e2c787c297cb 0x24c25f4c54f15c5 0xe241a7493181ca)) (q (w 0x83e2e0820e97d7 0xb5240ec5c11039 0x170417542d58b82 0x26362e0898c85d7) (w 0x3a005c5c10015 0x1704009400f8b82 0x27562e089d48027 0x9aa55dc5c11575))) (q (q (w 0x170457f426b8b82 0x8a62e0822895ff 0x4cc2e0c0ef06cd 0x2fbe16f865497db) (w 0x93a282c31d0a09 0x93e0ee826d0a8e 0x2632136c01306cd 0x2faa4c6c5c705ea)) (q (w 0x20fc4674beb871a 0x2fc617a820e907f 0x163c57185670455 0x154a5f9c4ad0b56) (w 0xe742b3811f154e 0x159e25684ab0b56 0x9b25fac03707e5 0xc02136c00b001e))))) (q (q (q (q (w 0x2c961478b250426 0x2fde16782d10ca9 0x13222a9c1d90aa5 0xcc41f94bf98a2e) (w 0x12cc2624bfb81ce 0x295617a8a5497fb 0x1e0e3a980c30f05 0x1d6c3a080c50e85)) (q (w 0xbd617a8af48e87 0x1d8a3adc26500bd 0x1cb257ac187031e 0x16aa396c187031a) (w 0x9a404c4bff85aa 0x55c0af816705aa 0x21c04c415780ea 0x174c16a8bf29803))) (q (q (w 0x2b8c16a856717e7 0xad42e985c705e2 0x159e12f81b285e3 0x83a601c2fd15b1) (w 0x57c0ac80790286 0x1dbc1f14c0585aa 0x1b0c23583730d8e 0xba4107446b8842)) (q (w 0x1945d246c385de 0x236e46d83e28d8f 0x8a25d2cbcf07c5 0x6bc1474c078282) (w 0x30c0744c0985a2 0x114c52a8bf29817 0x303e5f48bf2981b 0x30362e9847d1819)))) (q (q (q (w 0x149c57882df11c5 0x2bc61e5826c8a4f 0x238a607c453181d 0x30460ce865505b6) (w 0x2c4a609ca8d0309 0x1db2589c02505a2 0xc8c58f4c158872 0x8de11b819c982f)) (q (w 0x306603280f5025d 0x672603c0ef180d 0x114c603419d8472 0xc7c5994c1b831e) (w 0x2dc06085f49667 0x307e1858b32983b 0x1fa2008c011180d 0x67c28447e98d86))) (q (q (w 0x215c25989c49843 0x142c2764c239012 0x2bd4097450b957e 0xc02612c0b1018a) (w 0x12b2597c5b5165e 0x30a62ef8c278786 0x30ae3618921041d 0xc025ccc2d91731)) (q (w 0x14d42ae49ad935a 0xcbc40383ee985b 0x86e10d81b2985f 0x16e2618c2930522) (w 0x3082619c8e3033a 0xc7c18e8b330bea 0x238c0ce85ba9843 0x114c0ca82f0833b)))))) (q (q (q (q (q (w 0x2aa607b8aa885e3 0x262261ac6c30559 0x139261bc8cf10a2 0x1d52567c4f3159e) (w 0x20d261cc769017a 0x1e042724c3b906e 0x4ca61ec4f3159e 0x158261fc195082e)) (q (w 0x161c1b34935926a 0x1af2078c0fb01e2 0x10e44fc4c4186e6 0xf92438c3d310e2) (w 0x1c621e832100e2 0x1cea2fdc8570bf5 0x3d43d149f980b2 0x111c3424c4381de))) (q (q (w 0x12ac57b83c3188b 0xf2c3424c47895e 0x257c40f4c49878a 0x2b3240fc3d307c6) (w 0x2914525495f8306 0x2b3612b8304948b 0x1af21e7c3cf0961 0x11ec6144c4b8642)) (q (w 0x30e40bb8602989b 0x2462627c7550ed2 0x120c34245fb8bf6 0x1184413880498a3) (w 0x314e132873a904f 0x31561e9883f1231 0x215c31288e90691 0x1e8a62bc66d0ce6)))) (q (q (q (w 0x316660c812f00d6 0x313a458c52d1161 0x5ca62dc7690872 0x3945994c5d8482) (w 0x13e42f085a298bf 0x63c60c8bec98c3 0x13cc2a78a1c97db 0x1ac03283669833)) (q (w 0x31962f78b2c98c7 0xd3a633c065159d 0x116c62f45598ab2 0x1ff43ff88cf069e) (w 0x1ffe1e98bfb065e 0x246262fc6830e11 0x21645b54c6990b2 0x211c46a4c6b9232))) (q (q (w 0x6ec100484796d6 0x2b5656a829e91ab 0x2472636c85115d5 0xcbc575834f0a56) (w 0x31be336829e923b 0x31c605e8177103d 0x31ce14f857d0b69 0x88c56780070341)) (q (w 0x30dc0d288d48343 0x80a111c3d30a52 0x1e1a0d0c2010342 0x22441ef4203906e) (w 0x235662f83069123 0x2c1a61bcb2106d5 0x5143424c5f95f2 0x2fec198880698eb))))) (q (q (q (q (w 0x27764ee8116900f 0x2a0a63bc69106a9 0x1c9c2bb4a8388a6 0xfbc35b88e90dd2) (w 0xcd619a84670a6e 0x22422bbc41718c1 0xc74259891d0a1a 0x1aac34886a5113e)) (q (w 0x246263cc3d31232 0x278c3ef4c7b9132 0x15345714c7d88b2 0x31162288c4498ff) (w 0x204c62a8c7d1009 0x31561e989190d4a 0x88a628c48b18a1 0xcbc3eb898f14ba))) (q (q (w 0xf4c46786b70d22 0x1ba45a1829e8447 0x233c35d86b70cea 0x1acc42b828894bb) (w 0xc741e988cf0a52 0x6c444742898966 0x19dc17189ac9687 0x19a414b8bc90362)) (q (w 0x1c4c33d87210d5e 0x96461649ad87c6 0x31f60288114985b 0x2de44d6861f01c2) (w 0x30fa640c3d3063a 0x1dac0ca88bb01e2 0x3c620b80b1018a 0x13cc0ec8c670341)))) (q (q (q (w 0xa0c1f582890fc2 0xc745a78aea98cf 0x36456f87e10a5a 0x1fec3ca80f118ce) (w 0x63c3b98bec95bf 0x8c41918b068ee7 0x20841f183010072 0x19ec459829f1262)) (q (w 0x220c40b88311132 0x2c4148865f0cce 0x2b7c13c82e10ee6 0x1fec3d281e907a6) (w 0x263c1f14adf882e 0xa443338899169f 0x319e1e980f117db 0x8c4191825f1611))) (q (q (w 0x24c41f183010072 0x226433d88b3053e 0x197c3338883102e 0xb843b980b10522) (w 0x15f42d38c670f2a 0x1e9461d83d315be 0x318a56fc4170ff6 0x105c09b8c3f0192)) (q (w 0x3d42e04c3f832a 0x19bc0ca88bb187e 0x170661d841715be 0x30c3fd87a51901) (w 0x2fb256fc5d71876 0x30c1e98adf0afa 0x1fcc2e087571876 0x2b7e3fb85d70bc2))))))) (q (q (q (q (q (q (w 0x7645f6c52b09c5 0xca417d87e10b6a 0xf4c1f981130446 0x320e197899e98cf) (w 0x189c409883118cd 0x1f8435786a509e6 0xf4c4c7828907c6 0xa1435242898186)) (q (w 0x194a142c3e31126 0x1ddc25d85ef185a 0x160433487030526 0x37407086af0d56) (w 0x263c14483e3050a 0x30c3fd87a507a6 0x17843f985c10eae 0xb3c16887f70bae))) (q (q (w 0x22d2144cc3b15be 0x4541f982590a6a 0x204c06b870310f2 0x1a94355850f0c4e) (w 0x263c1f18a490d5e 0x30ec06187a507a6 0x15e43f985c10eae 0xd7225dc7fb0b4a)) (q (w 0x143c06b88b59716 0x29bc52486a50362 0x1e941e9898f07c6 0x15e42d284bb0186) (w 0xb4416782890afa 0x17043ab87fb15be 0x1fdc2eb85e10fe6 0x300c1f042899876)))) (q (q (q (w 0x220c42b8703101e 0x1a7c336867102ee 0x38c25dcb351036 0x30c144879505c2) (w 0x30ec1e985c10eae 0x17843f987a5091a 0xa263fb85d70ff6 0xb8407180c30975)) (q (w 0xadc15d87950eae 0x1e943fd87f30512 0x175c2468c3b07a6 0x2b3a144c7f70bc2) (w 0x76461e44bb820e 0x38c62b8b348b83 0xa243eb4adf85c2 0x1dc46038c588513))) (q (q (w 0x5cc12685cc9807 0x128c2508c06849b 0x62c3b8813318b2 0x128e05880c30eaa) (w 0x204c31288990691 0x203c603c65f0cce 0x2b3e0ec8ace987b 0x74389861f0229)) (q (w 0x27f2012cb1f004a 0x38c61e49fd85b2 0x16241444b1f8186 0x22ec1b342898fee) (w 0xaec20b80f501de 0x30c62b4c3d8316 0x319e17181cc98b3 0x1f7a56fcadf0f29))))) (q (q (q (q (w 0x32160dd81d91312 0x1acc01980e90e25 0xc743fe8223185e 0xaec08787d707a6) (w 0x31b43fe4c8788c2 0x321c16882cf0a7e 0x1e941e984370866 0x31b623082990fae)) (q (w 0x28fa438c0c510e1 0x1f846368a3f87a6 0x13e423080f7154e 0x1f3461d85e30ff6) (w 0x1fdc15d87d70512 0xfcc4dd80e8990f 0x215c409889f07c6 0xcbc49e868d0d16))) (q (q (w 0x12cc1e9831d0776 0x3dc55387e11913 0x30ec14c8c871282 0x43c3eb82890f9a) (w 0x2322643c7f70576 0x1cf4027832b0306 0x29b4097836b161a 0x1e9461d80b10ede)) (q (w 0x17d45ec894494db 0x1a940d887271026 0x29b41f1888f1132 0x11843d283d3086e) (w 0x39c07280d905c2 0x21c43b58187104e 0x141a586c31d1876 0x2c8424a8239076a)))) (q (q (q (w 0x22cc60485b90e36 0x19a441886910d96 0x1a9435588570cea 0xc7458689190d5e) (w 0x30ec13c87a507a6 0x1fec586c2e108c2 0xaec3eb82890f9a 0x322e64387950fee)) (q (w 0xcc440380351211 0x2c8440a8804900f 0x1dbc2f7836b165a 0x323621b80b9018e) (w 0xa7c59082db1699 0x1aac0d786750d22 0x32341f1888f0d5e 0xc7440384370866))) (q (q (w 0x17a5a6c3d304f2 0x5c16d82df0c12 0x19a41b3829f1812 0x60c07a80ef0cea) (w 0x24642fd86a70d5e 0xc741dd8807169a 0x43c3d281e907a6 0x5e06c8c3b04f2)) (q (w 0x9e4479888b1661 0x1e5400b87d681eb 0x31c6328a6c8c13 0x29b621b87a51876) (w 0x6c434885f5186d 0x29b41f1888f0d56 0x2d3407280e7030e 0x1e5407a876b0f4a)))))) (q (q (q (q (q (w 0x29b618e83d31876 0xca43f0886706cd 0x1cf41a787ff16be 0x13c4098691168e) (w 0x1a9435581750306 0x29b448c85fb0d4e 0x1dac3d2831d0776 0xf4c61d879501ea)) (q (w 0x322c4a086090bf7 0x1f5c14487cd190e 0x2d3a304c7f70576 0x364089861f10ae) (w 0x60461d83d30186 0xa243e686090eae 0xc7442687fc8d4f 0x11843f0886787a6))) (q (q (w 0x30c3eb87fb154e 0x1f3430487571876 0x1a9c3fb82b70512 0xeec19788da969f) (w 0x1f8446dc3d3063a 0x1a9c5a78941154e 0x30c3eb87f7056e 0x1f3430487571876)) (q (w 0x2f2443c46a78512 0xe3416d82df1106 0x206c301861f06e6 0x2ac440f85e9163a) (w 0x1e94353879501c6 0xf4c0618b190fae 0x18243ab81811876 0x1fdc2c482890f9a)))) (q (q (q (w 0x80411f81e68513 0x6ec15041e7840a 0x204c34887fe871b 0x21e2304c6a50d56) (w 0x19d459a46a78a66 0xeec0fa87fc8fff 0x1ff42bc839683eb 0x11841cbc8c1065e)) (q (w 0x5e447b49418a5a 0x248247bc8f30872 0xf0c342492185da 0x1dc411484ad028a) (w 0x215258cc19515ee 0x99435a4b4f856a 0x1ad639d817f00b2 0x142c5afc2ef0561))) (q (q (w 0x216424a450b83b2 0xf24258485987c2 0x11c423d8685188a 0x76425d4c37988e) (w 0x15de15d85768977 0x1702622c31d14a5 0x143452445c1856e 0x17043f084b3123a)) (q (w 0x1a94355889f0d22 0x259c2c4898f07c6 0x2b7c27c83d307d6 0x1d5c06182890ff6) (w 0x170661d87f70aee 0x296433684310b41 0x5fc17d873d166a 0x2d122d0c0c307a6))))) (q (q (q (q (w 0x180c16f83190656 0x206c40f85e9163a 0x2c7c16882cf0b42 0x38c06187a507a6) (w 0x187c4418b308b43 0x5d40c581130ed6 0x1e5413c80e30b42 0x1d5c061847d0db6)) (q (w 0xa2461d85c10aee 0x267c3fd45778fee 0x1a9442b889f0f52 0x263c1e980f107c6) (w 0x13cc3f084b3065e 0x105c2d184f70fae 0x30f461f40f18576 0x1dcc0588a530cde))) (q (q (w 0x263c078879504f2 0xaec20b85a309ee 0x30ec1e987f30eae 0x3c62bb87f70512) (w 0x76456786b10341 0x32020d0c4f3056e 0x30c1e98a530afa 0x6862c481a089ef)) (q (w 0xcbc57585591491 0x1a440d087e10966 0xf8c35286ab113e 0xfac2c487d7131e) (w 0xbec3ff455987a6 0x2c7c1f1881f0d5e 0x168606183d3063a 0x2c7436083730e15)))) (q (q (q (w 0xbec32b8603103e 0xb3c62b8b3505be 0x38c58f82d305a2 0x30c3f985590f2a) (w 0xf4c246857701e2 0x3c63fb8c3b0506 0x6ec40288511305 0xaac06c84590a56)) (q (w 0xbcc42a85c70b8a 0x15de2c487c28ab3 0x28fc3f984f918d9 0x1f341e984611282) (w 0x1f842c487d701e2 0x30ec14187f70342 0xaec2ac45c187d6 0x30ec14181a10fc2))) (q (q (w 0x1fdc2c487d707d6 0x1d5c2e087fb0512 0x31e406c8a6c8ab3 0x3c43e684f90446) (w 0xa243fb87570576 0x17ea111c4b70ab2 0x88c00bc7f3002e 0x1d5c15d80f10f9a)) (q (w 0x88e2ac87950fee 0x15643ca82bb1619 0x1fdc3ab80f10f9a 0x1fec56980168b83) (w 0xaec07887cd0b82 0x15643ca87f70eae 0x1fdc4b382230fc2 0x13e446d87f2802f)))))))) (q (q (q (q (q (q (q (w 0xadc0d0841b0fc2 0xa0c1f585a10f2a 0x3c43e687f70512 0x30ec00b80c3021e) (w 0x1da200bc7f712ce 0x1f7a078c0c50946 0x227c64181a1954e 0x3dc07883e30d4a)) (q (w 0x1fc43fc831d07a6 0xa263358a348447 0x177c111441b9906 0x5c61d87cb0ba6) (w 0x219c45c8c2e8447 0x128e230831d07a6 0x128c2accad10fbd 0xfac246841901ee))) (q (q (w 0x32243ef44a387b6 0x1fe42e887f115a2 0x30ec14c82230946 0x314a111c755002e) (w 0x1da40abcad902ae 0x215c3818b311232 0xa7c33686711106 0x310c08f81230d3e)) (q (w 0x1e8400b83d301b2 0x63c17082790ee2 0xc1a08fc7cb1876 0x14d431981239826) (w 0x2fec58385e704b2 0x204c38188f11262 0x1aac16986830cea 0x294c0d886af0d4a)))) (q (q (q (w 0xc741e9888f07c6 0x22ea251c2e104f2 0x1da46218453023e 0x177c3f880c501e2) (w 0x174c3fc8c3b031e 0x320a078c7cb002e 0xf8c25186a5113e 0x177c3fc87f101e2)) (q (w 0x7a41e987cb0ba6 0x1d543d080171876 0x60c46240f1863a 0x2af40328b02823f) (w 0x61c45d8c43026e 0x123420c80f50ed2 0xf6c111879301e2 0x1d5461d83d307d6))) (q (q (w 0x66c00e835281e3 0xb4416786750d22 0xf8c52986af0d56 0x30ca0cdc279111e) (w 0x163c3ea42238c7e 0x3c42e0c0170b43 0xd601a835481e3 0x158c1ef85a90971)) (q (w 0x124c24882cf0c6e 0x215c183830101a2 0x19c440b87030cf2 0x21e2068c279053e) (w 0x34416d82df178e 0x9e444188571812 0x17345b7871681a3 0xa7c16c82db05be))))) (q (q (q (q (w 0x116c068866d0dfe 0x1e841e9845908be 0x12e661d82790ff2 0x16a60c18265060d) (w 0x24643b4843102ad 0x220c42b87031662 0xa7c34f866d0ce2 0x36408e81211886)) (q (w 0x1dc43d0801707a6 0x63c1708c3b04f2 0xc0208ec7cb110a 0x22404f41218c02) (w 0x48412882650e76 0xa2c25281450d0a 0xdb44e181310452 0x1af4058836906ee))) (q (q (w 0x215c404891907c6 0x1f2c0c787710f42 0xd72090c14d063a 0x24f40abc76f076e) (w 0x2fec64183ed0946 0x1a3435986e5053e 0x119c23281210cda 0x9e43d083d308b2)) (q (w 0x47444282e11876 0x174c3fc85df0fe2 0x114c3aa80f103d2 0x48a252c7cb002e) (w 0x1a0c38182590a6a 0x23343948725160e 0x17bc31a82e110ca 0x4845db89188247)))) (q (q (q (w 0x30ca090c14d10ae 0x4842f4c66d0e42 0x128431f81230b4a 0x1dbc09885550d82) (w 0x39425180b1018e 0x129434f841b01ce 0x30ec13c87a107a6 0x474442818f05c2)) (q (w 0x174c3fc85df0fe2 0x5343aa80f103d2 0x4763e5801708a6 0x229c0218bed0fbd) (w 0xefc22c847b1302 0x1e8c39d8c1b04ca 0x49c032806d03ee 0x47402781f900d6))) (q (q (w 0x177c3f8877107d6 0x1f2c2e987f905c2 0x3c43aa8885002e 0x3141698a528087) (w 0xf4c18e80430ed2 0x1d54078888504f2 0x16bc2ad40439876 0xb442c28be106da)) (q (w 0x2ca437a835d07be 0xfcc3b78bcf164a 0x1c0c474867917f6 0xa7c3388673102e) (w 0xb8413c81e907a6 0x215c441846508ce 0x156a08ecc3b0172 0x16bc090c34f0d1e)))))) (q (q (q (q (q (w 0xf7c2c2837706da 0x1dbc599819f06ba 0xf4c08e80e707da 0x215c232846704f2) (w 0x48208ecc3b0172 0xd741ef837706da 0x2974073876f1666 0x2e408e832f0a5a)) (q (w 0x119c1708c3b07a6 0x1af208ec85708ca 0x4861f183e10632 0x119c1e98857023a) (w 0x55c0cd411d88ca 0x2fec1f68b33069e 0x1a34359829f1262 0x119c232811d0cda))) (q (q (w 0xb8461d827907a6 0x1c943818af8823b 0xb844788c33160e 0x158a093c5550c7e) (w 0x1a4438183570eb6 0xddc1b681270ce2 0x9e4610835d07be 0x179c302876f10ae)) (q (w 0x23b40934157818e 0xf4c0ab83af0656 0x1a7c07280e703d2 0x17a461d80c705c2) (w 0x1554091863f0b4a 0x30ec13c81e9018e 0x288434f80e501ce 0x1682091c3d305c2)))) (q (q (q (w 0x1cea021c0170086 0x47e027806d023e 0x19d441885550445 0x223c35786a50362) (w 0x4c4058886707c6 0x1e840f4831d023e 0xf4c07a8769030e 0x39c06c846105c2)) (q (w 0x5c2d0882701ca 0xfac1ed848d0832 0x3c43aa88850086 0x39c5a641279876) (w 0xc741e9891915ca 0x9643048c1082af 0x15041f6863f0972 0x30245fd893d0aaa))) (q (q (w 0x19d433488130d22 0x55c35786a50d56 0x1e840f483d308be 0x31c05c83bb04f2) (w 0x28f440241579876 0x47c09880d9169a 0x61c3d080b102ae 0xf4c61d80f50ed2)) (q (w 0xbe414f419b863a 0x30ec13c83ed0972 0x12540728bd083ef 0x2c8449e81f7100a) (w 0x204c34886cb17f6 0x1aac42b81b10cea 0x294c44786af0d4a 0xf4c18e819b07c6))))) (q (q (q (q (w 0xeec61d82790f42 0x242434880348337 0xd65fd83310d6e 0x17443f8819b0b41) (w 0x123420c81270ff2 0xfac00b83db0086 0x10e3aa80f1110a 0x2cc41f18c4b07c1)) (q (w 0x305a078c88310ae 0x149c2ad41278642 0x17dc259866d0dfe 0xd7428783211122) (w 0x7de37d836b0e3e 0x1dbc2fa83231685 0x1b2c1dc829e83f3 0x215c16882cf0cea))) (q (q (w 0x9e41f18a530d5e 0x1a942668a568447 0x8c1ef85b91866 0x2c9c180402387a6) (w 0x8c434188090a26 0x2c1c3948721040e 0x10dc1b583351866 0x7a41e988f10046)) (q (w 0x18fc3b786f505c2 0x31c41380e70aaa 0x2f62011cc3b0172 0x1ca41ef8945086e) (w 0x19cc33a885711d2 0x264a1bbc3d30cda 0xddc011871b0e3a 0x209c073876f05c2)))) (q (q (q (w 0x1a7440240239876 0x60c42e85a886ef 0x133461943b98782 0x204c41889450b72) (w 0x19d42aa88f10c7e 0x223c35786a50362 0x39c17083d307c6 0x2dba20dc82701ca)) (q (w 0xbf42b185610a6a 0xeac49e83ed0226 0x1c0c229818b0952 0x1aac3b486270d22) (w 0xf8c16982cf0d5e 0xf6c20e831d09ee 0x43c3d083d307d6 0x30ec02184590186))) (q (q (w 0x119423385df0fe2 0x128600b85d30ff2 0x16042be82851359 0x128e13e8127050b) (w 0xd74329850f1859 0x19a43bb85f50bde 0x294c35782d1059e 0x452093c12707c6)) (q (w 0x38430f86b317ea 0x128625087ca894b 0x233c1948abf0fbd 0x215c09044b987e6) (w 0x4743c984b90d66 0x10c06187a107a6 0x119c2ef87f11876 0x1f2c2e987f908ca))))))) (q (q (q (q (q (q (w 0x47625087d5002e 0xa5c13e843d0049 0x5341698b31189e 0x474061810f0f42) (w 0x10c06183d3180e 0x1fe423284671876 0x9600b87cb0ba6 0x253208ec5411721)) (q (w 0x48606182911626 0xd4c1db80571169 0xf8c3558691069e 0xfb406e83d31666) (w 0x10c06187a1004a 0x119c2ef87f11876 0x1f2c2e987f908ca 0x159c26d4025802e))) (q (q (w 0xb4c0bb863d052e 0xf841b98c4106ba 0x1294603885707c6 0x1284012800101c2) (w 0x1fe43f8846708ca 0xf4c3e585d30bbe 0x5c06187a103d2 0x4f2000cc3b0086)) (q (w 0x9f40558291059e 0x18ac1f183230bea 0x187c1b5888310ae 0x316c0898603029a) (w 0x604061810f0f42 0xf841918bbe804b 0x1f7a055c3d307c6 0x227c41d8a9d03b2)))) (q (q (q (w 0x173429580ab0d4a 0x38c1f6879305e6 0x1e841e9802501b2 0x117c61d84590186) (w 0x11843fc804308b6 0x2eec30f40258002 0x940708113027b 0x60461d80c307a6)) (q (w 0x62e080010086 0x10fc29986591769 0x2eec35940259882 0x30c250c3d3100a) (w 0x1bfc09344a59876 0xc22093c4a301e2 0x220c5c8867b04be 0xb4c0bb8b3111f6))) (q (q (w 0x2e2c2a086c1087e 0xf4c1f183e10646 0x10fe07080dd0186 0x2e0c58a82f90ac1) (w 0x204c41887030522 0x1abc35286ab0cd2 0x49c2998359087e 0x30c25280dd01c2)) (q (w 0x8f221fc3d31876 0x2e441c881d104b2 0x2f241f780d50caa 0x150433488bf0c7e) (w 0xc8c39487230aaa 0x15f413d82850b66 0x49c1ac8533087e 0x30ec06181e907a6))))) (q (q (q (q (w 0x129407080dd01c6 0x1ddc08e85b681ab 0x1a9433488311792 0x3740618bcd0d5e) (w 0xa1208ec5a501c2 0x35408e8127863a 0x30c1e984a501c2 0xb444a540d59876)) (q (w 0xdcc62080250a66 0x5dc42b872707c6 0x208c60386b311d2 0x30c1e988050d72) (w 0x28d46338b9e804b 0xfbc1948abf0fbe 0x1a94409889f1062 0xa441f182d1059e))) (q (q (w 0x30c0f483d30242 0x1fc406a87d51876 0x1f2c2e987f90bbe 0x3743d08001002e) (w 0x10c071879301c2 0x22645d283ee823b 0xf4c32f86671026 0x1f7a0e8c0c30f42)) (q (w 0x15f4285823d9182 0x3743c981d1023a 0x30ec01280d901c6 0x177c3f880d50faa) (w 0x5c3e585d30ff2 0x963d080430002 0x14ac3ef84ed0f25 0x169416385cf10ca)))) (q (q (q (w 0x1e4c55f823c81bb 0xd241f780e30652 0x1c8c3138857117e 0x169406e87290e42) (w 0x1fc406a87d5004a 0x1f2c2e985df0ff2 0x30c3d0801707a6 0x960008c3b0086)) (q (w 0x1b2c3bb8bbf0931 0x2ac35788570cd2 0x10a055c1810186 0x251206ecc3b179a) (w 0x215c40986cb17be 0x1e8405580dd0d4a 0x5c2e888230ff2 0x30c01281810002))) (q (q (w 0x3840938c3b0086 0x1fc42e887f91046 0x6043d0801707a6 0x10c0618001004a) (w 0x219c3ef40dd9876 0x36417982b103b2 0x3742ab85e51046 0x30c0c08b1d0f26)) (q (w 0x9424680011876 0x60441140018086 0x5c00085a0804b 0xad407b8c028003) (w 0x10e0ca845308b2 0xf4c48c8bb708d5 0x303c3ef883f1876 0x1e8400b83d30ff2)))))) (q (q (q (q (q (w 0x1da43e584590ee2 0x47613289f681bb 0x15e4145805f165e 0x24644e28baf06ae) (w 0x308c34886790e52 0x205c33a88571012 0xd7414f866d0ce2 0x374233846505c2)) (q (w 0x179c36086fb0c0a 0x1e4c13c80350ede 0x12b41d5831d0086 0x31c3b48453032a) (w 0xf4c05880b9018a 0x1e8400b8c3b03d2 0x1f2c22c87550002 0x204c4678558806b))) (q (q (w 0xf4c18e83e30d4a 0x160414a40dd856a 0x3743aa41279126 0x3c463740dd806a) (w 0xf4c233846505c2 0x19d44c540f184f2 0xf4c18e83e30d5e 0xb4c62241d184f2)) (q (w 0x7443fc423d8ed2 0xd406e879301e2 0x116400087a11876 0x11142278684806b) (w 0x23c46418c5e81bb 0x227c38387f90fe2 0x24346068b190cea 0x39c1a786950d16)))) (q (q (q (w 0xc7425687930756 0x1da422981950086 0x2c405c80c5018e 0x11643b887a103d2) (w 0x1fa2021c3ed01b2 0xc140bd873b04de 0x49c0d281fb04a2 0x12b4229876905a6)) (q (w 0xaa41d5804f05b2 0x1a44642834f06a6 0x1aac3418669113e 0xc741f186af0d4a) (w 0x36422c877107a6 0x1f2c15a804307da 0x114c52f40f18eaa 0x1aac16986910ed2))) (q (q (w 0xc743e583e314a6 0x63c078879304f2 0x1f2c01a83ed0086 0x400b8c3b07a6) (w 0x1fc201ac4590eaa 0x1e845a6815718aa 0x11843fc89b10f26 0x10e61d84590002)) (q (w 0x3c60e583371211 0x2d3462a82230fe1 0x10c3d083d3063a 0x26c43c9845b08be) (w 0x116400084610ff2 0x285419c40439876 0x1fc44f187df1076 0x19d444f81f70ff2))))) (q (q (w 0xc841ef86af0d4a 0x1e8437d836b06ba 0x39c07281f904f2 0x26c43c9804307da) (w 0x118422f845b0ff2 0x30ec1e98459006a 0x309201ac0010f42 0x1e4c021c2b501ee)) (q (w 0x1a441ab804f150a 0x201435d86b70cea 0x12b41d580350ff2 0x65400b8453063a) (w 0x1d5461d80c50ed2 0x93c0010f96 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9482743439510144213077),(2,1805979735667294212),(4,954862087519273109),(5,119860593524869),(6,954862087519248519),(7,119860593524871),(8,67103500276666613709832339),(9,119860593524883),(10,1143994578694602878),(11,1135000021944164437),(16,1333091880732368901),(17,15438527294091883468384049079990805987022319575061),(18,29319919505400513385644052),(20,8560118009301034123397),(21,1121523314164293729),(26,614069340512591993854027800600),(33,453137137139644127582418804757),(34,126457663250575),(36,122060287959175),(37,118761685573767),(56,2048733844561317598386226358026257),(64,999887088273317903),(73,14966907031),(82,14905446627756126642217),(84,12544200348019135275027),(85,1182076985717155296462739875082598158614863895),(89,17614157431096058850378155918396276740),(104,20941183851568885740224520460717818069770756360848274148950038),(106,230051983825162245870609984603013599739929),(107,1860056472676393039),(110,1139547060267884750),(116,25691666153874806527926278),(120,31133049957870936080433159),(122,3579051201351647666205),(136,12138101729434332725256),(142,38387564007171352424529937),(143,74959636504729988704747588),(144,419244493120719170420333786172812253347846),(145,15438527295453012834648325159656183137925551292437),(147,2832532237210879582659041741231816949517959189),(157,85839452097665674579779604),(158,1265567026333237268),(174,8228238752157111845004),(177,11363649242107862130708),(205,2765586436665861892003613907621609022052540471),(206,4259864331906035996931539528247902600201306118),(207,224307217989731),(208,9150413823508030341222),(217,10773348923201055662084),(220,16710443045),(223,2150190453584585897409895756611588),(226,13208332681418425835527),(230,262460819745340580137078677510),(231,12027736550504854511622),(233,10847144912193109417990),(241,8560329690579020873862),(242,1035927981531660455),(243,574473698252265855907775185030),(250,34155954870293305429254226),(251,37269696852710776011423773145685025602453794906165),(257,2064436),(261,1769972931565568044),(262,12950091770787864870978),(263,102266259734690),(268,1657386792661942317),(269,10773348932546904498180),(270,110025384171170425272369220),(276,4503239674595355761083128193663124),(277,5192923328738667914020240177209492),(283,10847144917140509089798),(285,1612345298024652847),(286,614065411319138740828968992788),(289,1121523314164293758),(290,8191183131675536392342),(291,1589821251701473300),(292,51509329287318229683920247373133037572),(294,77077876473537963310186646),(295,1085494516071653521),(302,14610330271413866733609),(309,5192923329041194566386265514852509),(310,138553096519884),(313,72845455256526777146785932),(320,1396163716931960851),(322,172881056715514734135695860044930664792070),(324,13245334264205454065726),(326,1866130252360779871084523250941964),(338,140203706269879),(352,886454532439467932373360123940),(357,104466222637213),(362,1139514621251829917),(373,1148522920622260386),(376,5172640914601322892468917567201433),(378,140203236507823),(379,76774980719648480066453646),(392,1148557009375518910),(393,116561924366468),(394,896305396087570564),(403,1144046262788145326),(410,4685936913318104653886),(417,311992929939422362203222278210),(418,126457663250566),(424,140204444410009),(430,15053020595190753755202),(431,923326993851793540),(432,932334193106534532),(434,986377388634980484),(435,138548264091780),(437,123314344747336099095494722),(439,972895727079120967),(443,28412966877252667945926678),(448,5030592243528567605032049909596296),(453,1612345298024800335),(454,1396207697397170198),(458,13134545706772720951337),(459,38387564232377724824117330),(461,9445746396616225054880),(467,9408839390521353044118),(476,508960090515554321),(487,77380144799410672119316625),(498,1866192158128120523177374324523020),(507,136901949841561),(509,9445818464106941358256),(525,1416234810301726839448864548010525579949703188),(529,1837537925454864445),(530,12986944727088527310875),(531,1531276106215890964),(533,9445746396066468855963),(534,77380144857966262831538351),(544,210015244607582),(566,2287643989510319243286),(592,3726665689088762494996),(595,77380144799411771899838671),(602,13134568224770857803817),(605,9187518997881305768087),(606,126035018155287723565793317),(609,1603340847884836900),(619,131407277514886),(627,9408924972660920205478),(642,195720251220053),(643,63473212927221098099327446318045315116),(644,15385156568508619440178),(649,1639371844329504812),(650,1639370194458083372),(655,122060287959063),(660,3800484190580992409622),(664,18777597050402363529304283675741339692),(670,13503521126143398363182),(671,314470321470415540720478142508),(672,1823994134176776196),(680,1144046262788341934),(681,72544367648387123878633639),(682,1769950938648330244),(695,1771072099553707761684),(696,15053034108739421585474),(697,1333091880732508185),(698,1261023840260243476),(699,136904230862944),(716,1612349146651058246),(720,16980574308),(724,1441214009675595793),(728,1069618581506742375796047216672),(736,9150346227177791086677),(741,15975263202941212065817),(743,14093884496544566927454),(755,1751936540138848260),(757,128452426897000134244352014),(758,3137893),(759,1787965337157812228),(760,33853944744784538091667500),(761,14499618272979467206722),(762,1842008532686258180),(764,3481897),(766,29319587432472643843104788),(767,6789226065828122886280),(769,27808430166941764950343700),(776,3481873),(777,14794766178158820032578),(778,2629943),(779,3252503),(780,122406174453919455710953476),(781,3350807),(784,3449113),(786,3514649),(787,3547417),(791,3514653),(792,3547421),(795,14942340130748496445506),(796,3252517),(798,3350821),(800,3252519),(804,1445681871416770568),(805,1337586683192983560),(807,3547433),(808,11806186453391546572823),(809,1783483730447679532),(810,1819512527466643500),(811,1842030525603495980),(813,15385039458423552778281),(816,1337629569381351462),(817,3449141),(820,3547445),(823,138548934582325),(826,3547447),(827,51177427936563469212387987540404125700),(833,3547457),(834,136354073264332),(840,3481929),(841,1121523316177813670),(843,5030572427419925521217902966153362),(844,1044962120432017577),(845,2548009),(848,2213848007116409045024),(849,1720444882952609847),(851,21103786620225480697436294949256937516),(852,3449173),(854,1013428677844263110),(858,9150233641032712658964),(860,3468402264857574031380),(862,262472305979671133941301526556),(863,7047444454062500708488),(865,105015642783906),(866,262468981064678267941168398340),(867,41210611658986026705938331489403060359),(872,3514721),(873,12544240884268098887705),(875,1477242806694608904),(878,3481957),(881,130857387212871),(883,3449191),(884,3481959),(887,14094708658021262041135),(891,3813600311002575922585655363221319542504570884),(892,1265562078530797588),(897,3481969),(898,27808430103891370167140360),(902,3579082725450399875080),(903,118207567093831),(904,140754602934335),(905,15384967400829514850324),(906,118210252177591),(908,14647012062339038109700),(909,1720444883154198590),(911,123314603042287727034376258),(918,88520953921552),(929,810733705034899477),(951,15089819494550180372486),(955,11363649242107861958661),(960,109413756493959),(961,8855247886883912065045),(977,136349240836228),(979,25994340335139282386731012),(981,1121515609998917656),(989,1441214007192395808),(1014,202317723689008),(1022,1540287703718486098),(1024,1860043277261791270),(1025,2892057),(1026,1540282755446382614),(1027,26297162148921287502905351),(1028,3416421),(1029,34156213174253781957345348),(1030,11363577188362718978073),(1031,11363577188362450542617),(1032,1148536666665377990),(1033,3383639),(1034,2810185),(1035,3383607),(1036,2547993),(1037,25691961310803128658108438),(1038,5192928284428129117191315299475606),(1040,14093884496544566927422),(1041,28412966877236173258014740),(1042,13023973324872827199510),(1044,15237433991081979469849),(1045,1396149973036736534),(1046,1531274456680013844),(1047,136904097587353),(1048,3383679),(1049,2039860),(1050,1474612),(1051,181),(1052,8302007711854148894856),(1053,1612349146651205702),(1054,9445746394417134698656),(1056,2531613),(1057,2629941),(1058,127558851551271),(1059,38387564173824881884545094),(1060,3137889),(1061,38387453493361538668937248),(1062,1544781406935744532),(1063,140202229817494),(1065,107606942186586264648056868),(1066,140200082071702),(1067,3416405),(1068,29319919527918515348176916),(1069,1445708812874547232),(1071,1391646373744869408),(1072,136904298913942),(1073,101167351906367),(1075,3800484194429417725972),(1076,3137857),(1077,4685720720192743718944),(1078,8191061518541202309262),(1079,34155733486841473364394004),(1080,4685909891720541544477),(1081,3137905),(1082,16980574292),(1083,2072660),(1084,262470492037476332793191841836),(1085,968375087236718727),(1086,1855545176266244144),(1087,139102919516317),(1088,140202162692249),(1089,3416373),(1090,101716168220726),(1091,9445872508949925167261),(1092,18135842874288826065534996),(1093,2793781),(1094,25692699239112873404039188),(1095,25692699239113973116993556),(1097,30528992889958886600376340),(1098,29319845709414273399390228),(1099,3023129),(1100,3514709),(1101,1153060607593250925),(1102,1013428677844189334),(1103,3383655),(1104,118208037290131),(1105,77380587521269540660576461),(1106,32946918338680239438708780),(1108,999920078253432979),(1109,1607847196761096240),(1110,1860016886029533206),(1111,1445688469291941908),(1112,13208440781556264263750),(1113,1396185707164614694),(1115,34155880916661281571020838),(1118,1387154318989631508),(1119,3449175),(1120,4686022496006085263447),(1121,3449161),(1123,3579082725450534092808),(1124,3579091732649788833800),(1125,3137847),(1126,38387896201690914952200230),(1127,1540287703248683030),(1128,3726656681889508229128),(1129,1387141674270367780),(1130,202864056467488),(1131,16711352344),(1132,2793801),(1134,4685909893919564873760),(1135,1441221703438303264),(1136,108210298332287599078989862),(1137,1396149973036736550),(1138,13134536697924198768681),(1139,1661881595122647120),(1140,3514711),(1141,1544764912113598486),(1143,10920927384338698674214),(1144,1396185707164639270),(1145,12544222866021097578525),(1146,77380144799408473029337248),(1147,29319919496391666742566937),(1148,1540282755446382662),(1149,2287666510258040471572),(1150,1585329197751697440),(1151,1585329197751697433),(1152,77379554476576516559077533),(1153,127001042673703),(1154,7969822190145161576581),(1155,1013431976379195575),(1156,26297162157928486757777430),(1157,8855473099851636269140),(1158,3514697),(1159,2695465),(1160,1950076232515354632),(1161,120411020517526),(1162,1477224662940590105),(1163,1531279404817883156),(1164,1531279404817883218),(1165,1873515038850056200),(1167,2531609),(1168,9408839379524223475862),(1169,7748194942241286634894017040072748),(1170,3579082725450534387744),(1171,1531305793096949828),(1172,1477242804748099601),(1173,1477242806694625288),(1174,12101573072442370629657),(1175,8117414171977224265868),(1177,14610298737421724516418),(1178,1589832798251384880),(1179,4169401060404446363656),(1180,34155881083315910609518624),(1181,17047691390),(1182,1477236208819634246),(1183,3984951637365066612804),(1185,141303955308656),(1187,10920981453922841731110),(1188,1477224662806372369),(1190,11363577184513824161817),(1191,828762946817564807),(1192,1481701871268823048),(1193,117661570228358),(1194,66497856775238581375606917),(1195,34155733387738089890455572),(1196,29319845686869884097691656),(1197,1261030437799796758),(1198,1720444882952634419),(1199,193520556802065),(1200,12544222866021097775172),(1201,1040432681274491015),(1202,10330415389651463372805),(1203,16913473636),(1204,138555175903301),(1205,10920927384338228887560),(1206,228702579818528),(1207,29319919505397767626555414),(1208,1481701871268839432),(1209,12138412493203059294216),(1210,86321730322579),(1211,34155733486812333420478472),(1212,1387176309222187028),(1213,4868332964280174423327107244474504),(1214,8191210148874247389329),(1215,4685968442362444513312),(1217,1612349146651205670),(1218,1148541614534877334),(1219,7748766889280406320438368174661726),(1220,1612345298226176038),(1222,1153061707238965410),(1223,138553766617157),(1224,1396149973036507155),(1225,1531277205727518788),(1226,12987079838376621940768),(1227,140754602877111),(1228,9408956492909435797708),(1229,13208332681418425950249),(1230,136354408882380),(1231,13208440776058035019846),(1232,7464659628802952667877398832029704),(1233,1950120765085261856),(1234,1148557009375576286),(1235,12101519022650443505689),(1236,11437229051169969717255),(1237,136353871487108),(1239,1720444882952527919),(1240,140754602934455),(1241,10293760624173689438274),(1242,195720251220004),(1243,1148557009375445182),(1244,108210298300744259745538086),(1245,1612345298024325127),(1246,108210667235642776366735392),(1247,138553432137854),(1248,1603340847884836932),(1249,1603336998922854436),(1251,118210252169382),(1252,1720444884026376251),(1253,104465886789671),(1254,626470504595802700874704461969),(1255,1589788262325731336),(1256,1819512527466668073),(1257,1085495069048758447),(1258,9445881505702342918306),(1259,1531274456948449348),(1260,2287666498711490576404),(1261,1139547059999326365),(1262,2951785314162053398536),(1263,10920936392636995239944),(1264,886432171481282684980134993958),(1265,1153061708514517214),(1266,1148554810352263390),(1267,2941239),(1268,122408425186410819356295234),(1269,119688342092277903713206338),(1270,180333262176264),(1271,140202162454711),(1272,122060220317767),(1273,29319919473846178935898120),(1274,1040450275608019079),(1275,4685743240939995267094),(1276,136349105725449),(1277,29319919527918515347783700),(1278,1860091657988292718),(1279,9445881515601102094542),(1280,38387896273767753061204000),(1281,66498484090639526938181777),(1282,7674638264415596716172),(1283,8892267488468502978700),(1284,140754603008175),(1285,140204713058479),(1286,6493974569610130817159),(1287,12987985061900917964832),(1288,122060287959111),(1289,572019281995890755),(1290,1396172513025081391),(1291,11437445226701466550279),(1292,3456759802610970293228846808983953707041439748),(1293,10330541510782464761876),(1294,1148554810150944999),(1295,1585320401456857105),(1297,1914091971422060592),(1298,569517707998561897618575900820),(1299,15101255833),(1300,999917878961954969),(1301,7969961814377993674887),(1302,1002765588071216758497387053122),(1303,1035946675980648582),(1304,972878684850626695),(1305,1612350795918622799),(1306,14093884491596093440062),(1307,34156213124709237045723168),(1308,30528956027997586645581844),(1309,1121527164670107745),(1312,1121527164602982497),(1313,14093884491595489370191),(1314,255045269985471697525504524313),(1315,3800484189481279455252),(1316,32644723813297375276466196),(1317,12617964804669589348377),(1318,27808430103891370167156756),(1319,1261061223655587860),(1320,12544222866020157857817),(1321,25692699239116721896177684),(1322,9445881505701805949078),(1325,76473450434700800018350225),(1328,11363577188362316300317),(1329,1950091627557437460),(1330,67),(1331,118761685901462),(1332,1121518367436087446),(1333,227799103071384259407772860436),(1335,30528992813381748808515604),(1336,1441205211233591313),(1337,233650919079944),(1338,314473646385444449263001780294),(1339,1720444884832075831),(1340,999917878962151559),(1341,127008492937351),(1342,11806154924345126027285),(1343,77379554490089514531528857),(1344,26297162157935633918795784),(1345,9445872500154973225117),(1346,1396185707164639254),(1347,999917328668999815),(1348,15385134050509878386741),(1349,1139534415481462938),(1350,202317723713553),(1351,1657386792661942313),(1352,188571613446212),(1353,1860043277530087462),(1354,72845344589573134576918664),(1355,1441205211233746973),(1356,7969961801733610045576),(1357,1035949974583173326),(1358,140200014823574),(1359,9445746396612466040913),(1360,140202632208495),(1361,126457663250599),(1362,1333088032106094600),(1363,1040432681274646678),(1364,8302007711856162185364),(1365,175933739221052),(1366,7969822186296669437985),(1367,262474118076966323544475885574),(1368,84628017489329076144701465),(1369,15237433991081509568537),(1370,66498483964537087903039633),(1371,8301958157414907936913),(1372,119311306506264),(1373,9445881514498435940514),(1374,5030592243528567713122289458528404),(1376,1603336999258464292),(1377,1040435979876753577),(1378,136901479833663),(1379,1035946675980648595),(1380,1657386792662081584),(1381,14094316844858177626215),(1382,11806195463339513217041),(1385,140204444623079),(1386,93701196901641104059154454),(1387,9445854489604955504793),(1388,7464206540632769634497637359419420),(1389,30527590802285351592599560),(1390,9445872508950931800237),(1392,13245334269153927553118),(1393,1148557009174143198),(1394,462801633332184016474644802299873380966406),(1395,5192910944804581875748044407046296),(1396,11363649245956354228265),(1398,10330568524683177787400),(1399,13134590742771008118852),(1400,9298172442926567243921),(1401,9408884439712303276198),(1402,88520954478620),(1403,77380144799411770892746909),(1404,1657386790648406055),(1405,7464206541841843005539712053641282),(1406,8302034716959037333646),(1407,1013429776952729733),(1408,140204712927415),(1410,1116979029519540358),(1411,252559716987521837668862312452),(1412,262463237744553761983627837444),(1413,25691961333321128002977817),(1415,2150158272886700134584118252052486),(1416,1193490186344906756),(1419,38387564232374426289029168),(1420,42540326499454122751438827206739148948),(1421,14093884489946423287870),(1422,28412966877248818111520788),(1424,1477234009930588228),(1425,954848886466486293),(1429,1044962121572753543),(1430,119687567288493311217205314),(1432,1387155418031472669),(1433,262470492295739758674184388614),(1434,11437373172956055117849),(1435,13134536681430517702697),(1436,10920927384338698674184),(1437,968375087236694169),(1438,7969822190145161552008),(1439,11437445230550093045801),(1440,10330559516384411435016),(1443,55616823422432118175875205),(1444,12617996332616565317651),(1445,65289927187904618030112904),(1447,1148518521636069526),(1448,13577375657532226019376),(1449,1842030525804879918),(1450,169878707732528),(1451,2576128492272046993798198600974340),(1452,1035951623850614990),(1453,13134545706773861802025),(1454,1441205211233648665),(1455,100617059352726),(1456,130881457447797740938911782),(1457,122060220711095),(1458,999917878962077849),(1459,402911936794586906575333554695848488747012),(1460,5192910944804581848725346862760088),(1461,12987079847173117673559),(1462,15384967400829514850329),(1464,1531279404348096532),(1465,2150098843603716468584700197396484),(1466,10330424396850718212115),(1467,14093884496543895789647),(1468,15385039467769401614361),(1469,262463237744567271133242507268),(1470,1333121018059104264),(1471,18610530701354691351287750754771795977),(1472,210015244632123),(1474,17613609726801645310645872814238875652),(1475,1657386792527724585),(1476,1441214007326769193),(1477,15089828501747556081668),(1478,311994441502547770308997775426),(1479,262474118076930293647676858374),(1480,1819524075560099884),(1481,314468810091802611547632033836),(1482,945894393560868001294238400574),(1483,115465624213973144219205694),(1484,886420685468218481171663208511),(1485,479138676391014217953052519052876662013984),(1486,1612356293946564646),(1488,119989097627488584571437060),(1489,14610298722576773791788),(1491,1531274456545263621),(1492,13577312588992682000429),(1493,15976758422209103831069),(1494,119989023840511190087385094),(1495,881518488244171929152976617500),(1496,123615875086332472095555588),(1497,1148557008301703358),(1499,1567305453124837404),(1500,1878056575789867028),(1501,1878056575655624724),(1502,732949363068065805943653335046),(1504,103374078441400680801665031),(1505,13577884562641187070032),(1506,1441184869329002535),(1508,1387164214124453908),(1509,12544240880419607060505),(1511,262470492369558261266127536146),(1513,1044962120432017543),(1514,1387137825308483604),(1515,139098422280216),(1516,8276168942867201469388755357417534),(1517,4605276764553005239723485886665544237253304326),(1518,7305658333200229924999),(1521,139104327958628),(1522,1477228511097069575),(1523,139103254118496),(1524,9408979015306290380975),(1525,180326282944580),(1527,14905446627756328017964),(1528,1148522920823586978),(1529,42374274372414038500186952163359170708),(1531,1819512527668027438),(1532,9335137996365947764900),(1534,1603338098971279396),(1535,77380587570808034231074973),(1536,6494042131851214160008),(1538,626464157218677832465591206033),(1540,1387164214124494893),(1541,3136189716049103593478),(1542,631425892895399069774253310100),(1543,5172640916414822477991840629104788),(1546,9371648620262064889941),(1548,1148554809680715945),(1550,15089819494548301324294),(1551,32039855016569794759639046),(1552,4649878254950370722153936976326051671744593926),(1555,77380144799411771899764896),(1556,76473450434700800018735264),(1557,549700692219197857197966205078),(1559,3800452665383399751688),(1560,762659319474213650280250245124),(1562,828762948294164630),(1563,77380403125888046870036637),(1564,1116978479696093205),(1565,52),(1572,1117016417277452433),(1574,9335137992517053178016),(1575,74959156884855732812005398),(1576,140204377366732),(1580,11474266673747723493398),(1582,8191151602079091572878),(1584,9187564039927108141225),(1585,1135000025098764425),(1586,2150175607069896720337864199553028),(1588,1589826199973699666),(1589,314470925859569905735121412178),(1592,3210116312180875042841),(1593,115463853326540416083222550),(1594,1117005970977038491),(1595,233651590184968),(1597,1932099771653857362),(1598,1261021641035644935),(1599,9408979015306290381007),(1601,13208440776058035019863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569962,get4 s2569962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc2f781af1745 0x1f7c13c88070a52 0x2fcc6078793045e 0xf4c18e812705e2) (w 0x2c401a87710f42 0x5c22980c70172 0x30ec0628769032a 0x1f7a093c7550f96)) (q (w 0x55e0278aa7185e 0xc741e9804301ee 0x19d45428793110a 0x30ec3fc88050d76) (w 0xd43aa812708fa 0x10e01a84a10f96 0x49e15a8157025d 0x48e61d80c50245))) (q (q (w 0x23e41ae85090d65 0x1f7c259832f066a 0x1a141b4851b04d6 0x1fc46268b1908e2) (w 0xb84073876f0246 0x1fe4093879304f2 0x43b887a107a6 0x5c22980b1006a)) (q (w 0xc740628769032a 0x1d543e5804301b2 0x1dc460641239876 0x48c093c19501b2) (w 0x30ec05880c50ed2 0x10c3e58755002e 0xfbc19781a08247 0xc741f186a51026)))) (q (q (q (w 0x55e06c82b507a6 0x285452485790339 0x16ac32a863f0a1a 0x19d441885550a82) (w 0x6bc0d882cd059e 0x223c52986af0d4a 0xc74170827907c6 0x5ee3e587a108a6)) (q (w 0x20c42fa8bd911f1 0x197c19083231026 0x1da41698b3114a6 0xb8407380e502f6) (w 0x1fe40ab879304f2 0x5c61d81e907a6 0xd43aa80010f42 0x1f2a0abc1230086))) (q (q (w 0x5c0ab817b9602 0x2b8c26c84fa833b 0x1474112820503f6 0x16ac094820f044e) (w 0xb5454189210256 0x29543b88453024e 0x8f40c780d908fa 0x55c0ce879304f2)) (q (w 0x400b8c3b07a6 0x10c3e584b70eaa 0x3dc55e40438246 0x48e24683eb07b6) (w 0x21c4093c1870ed1 0x106434b412b8ff2 0x221409581230192 0x1da433a8a850f26))))) (q (q (q (q (w 0x1fe440288710d76 0x123461d83eb07b6 0x2c415a812282af 0x30ec06281268247) (w 0x1dbc1b541238246 0x48e09184a0824f 0x314416a84570455 0x171418885c70a9e)) (q (w 0x31c2a080f10fbe 0x1e841e980b10172 0x12f20cec2790ee2 0xa4414983e30846) (w 0x195432b819d0d72 0x19a442b81871812 0x1acc16c82db05be 0x20141bb87690d76))) (q (q (w 0x48c3c9827901ea 0x30ec1e981570b5a 0x1d5425b8001002e 0x8a091c043006a) (w 0x1b41c04023863a 0xb8401183b90e76 0x2c40958abd110a 0x12343d083eb07b6)) (q (w 0x8e61d87f901b2 0x2d1c06486c70f45 0x12341f583db157a 0x30ec3fc88710ed2) (w 0x221418e841a8257 0x1fe43d08c3b03d2 0x61c09540238046 0x1fe443887690046)))) (q (q (q (w 0x4c2011c0d91876 0xf6c20c831d023e 0xb6c5f7411f891a 0x2c406c811e8257) (w 0x3143b4818707d6 0x2d3c3c9411f9876 0x278c4438c5082af 0x219c52987df059a)) (q (w 0x5c3f883d3063a 0x3d43b482790002 0x66a07ac3d31876 0x12341f583db0832) (w 0x16b406c815701ea 0x10c091811f0046 0x57a011c755006a 0x8c2d04035859a))) (q (q (w 0x10745414023802e 0x10e1f583db08b2 0x5c011810f0002 0x107461b40f58f96) (w 0x3543f8411f8316 0x2c043fc80f5023e 0x1e8400b83eb07b6 0x1f2c011810f0002)) (q (w 0x2e44566865681eb 0x220c3408bc9101a 0xb4c061861f0c4a 0x1545c5411f82ee) (w 0x18dc08f81130232 0x30c1e9807106ba 0x1194233817705a6 0x18c409d8afc80ab)))))) (q (q (q (q (q (w 0x1a1406c86af0112 0x11142278c4f07c2 0x1cec0c88ae70862 0xfac1ed845900aa) (w 0x30c08787a107a6 0x1563b4817705a6 0x1a141e4841d0961 0x1c65738c4d08e2)) (q (w 0x1a1423d83c316d1 0xf6c0388445089e 0x16448d407187d6 0xb4c061831d16da) (w 0x1c40c8873b02ee 0x1fe402a80d50fe2 0x43d080171602 0x1da461d87cb021e))) (q (q (w 0x2c8202ac02301ea 0xa1435580ab0d22 0x3841e9831d07c6 0x30c0c084611046) (w 0x2ae36182b080e3 0x15461d87a100e1 0x154a038c0230f26 0x207428d8a9d03aa)) (q (w 0x314422b802501b2 0xbcc2e284590916 0x5c03887f91362 0x8c06180010ee2) (w 0x963c980551876 0x1fe44d8845911ed 0xf4c012876910e2 0x1e4c02a8c3b0002)))) (q (q (q (w 0x10a012c5c10046 0x203a021c7cb021e 0xddc17d86bb0cd2 0x9e40618b1d100a) (w 0x247c558405581c6 0x1c613c81771662 0x1c43b4804300a9 0x195c168880e8087)) (q (w 0xdac16d82df1106 0x117c40d86030c3e 0x1540218181149e 0x5c1e9802501c6) (w 0x8c06180010f42 0x161c00b40019876 0x6944a640178002 0x1aec33a8a848047))) (q (q (w 0x105c2574025900a 0x15629683968087 0xfc2038c0c50ed9 0x39c07840d591d6) (w 0x6b418e888c81c3 0x16ac28684b481e3 0x242207ac43107ba 0x125208fc1c10662)) (q (w 0xef44a4412398d2 0x55e1e98c6a8277 0x224a0cdc7031591 0x3c6078819d8b02) (w 0x2ef40f9864104b9 0x6b418e80f08343 0x756165820e83a3 0x83a0fccc4d18e9))))) (q (q (q (q (w 0x70406a41fb8116 0x7843d140d581ce 0x11e02384e4840b 0x75615881dd03a9) (w 0x41c4a942238d86 0x77462684e30156 0x1a12083c2d50316 0x5640af814500fe)) (q (w 0xb5c2a58aba844b 0x21a44ae422785aa 0x9ae0bb8762847b 0x41a142c2ed17e1) (w 0x41e16a82d70a8e 0x2b9214ac6c302e5 0x243444c8b2117ca 0xd3a163c31d07a6))) (q (q (w 0x23bc1da81bb0dc6 0x150437a89d10a26 0x1a442a28bc10ede 0x1a9435586851026) (w 0x3d42d589190896 0x2e40638557110e 0xf4c0e880c50ed2 0x14345ad87df0c9a)) (q (w 0xb3c1668c09098e 0x1b7c4728581051e 0x1e841638667063a 0x2c8207ac1ad0fce) (w 0x248c29d86f7102a 0x17443fc84610b66 0x16042bc8c0901ea 0x199c36f88e516b6)))) (q (q (q (w 0x1f9c2ab82c70e4e 0x2e4063831d0f42 0x41a07ac3d303a2 0x41e229877107d6) (w 0x151461483a109bd 0x274c107814b0d0a 0x221c2d581590a3a 0x114c2ef8771020e)) (q (w 0xfbc195853c820f 0x2e442d384590b76 0x1cec12d89d114b6 0x2ef40e9805b11de) (w 0x1dbc2a086fb0c86 0x1a34359872117ca 0x196c11787f90c8e 0x155c16682d5044e))) (q (q (w 0x6b43b887a10fce 0x177c05c80c7063a 0x3d43e5819508a6 0x30c3aa80c50ed2) (w 0x52e14c83d303a2 0x23bc10782bf13a1 0x150427481bb03ba 0x204c1f78bc10652)) (q (w 0x1b8436c84590c9e 0x15b42b284b5095a 0x52c2d5850d0a3a 0x1dc43d087e7020e) (w 0x31c058831d035a 0x65422985df0172 0x3143b480f50f96 0xf4c0e880c30eaa))))))) (q (q (q (q (q (q (w 0xb842dd41078996 0x1fe45d78bb70a7a 0x282436086fb0af2 0x22643b788e51232) (w 0x19943338be50dba 0xa3c117868d0e42 0x1e8416682d50cb6 0x1da418e81ad0ee2)) (q (w 0x132c1e981d1018a 0x7e40ac414b84f2 0x41c3c9814b110e 0x114c2ef80b10aae) (w 0x1da407a87cb032a 0x7440618755018a 0x2a7c1a7410787a6 0x1b7c409890d07de))) (q (q (w 0x1f7c1978b5b0db2 0x177c2298195020e 0x1d543b480f50f96 0xc740e880c3018a) (w 0x1e143be85a107a6 0x204c5e040f58b0e 0x130a083c76f0c9e 0x17b44da414b9156)) (q (w 0x3dc09b41f98882 0x1a6c47142bf8572 0xb1e16f81bd128e 0x204c33d86511009) (w 0xa3c45b865f1106 0xf4c06a854117ee 0xb1c13c81ad04c6 0x34432389468597)))) (q (q (q (w 0x7dc3b780e70382 0xf4c165845f08b6 0x98c53280b9018e 0x14cc51186b681a3) (w 0x3a41b5871f07e2 0x30c53283d30ede 0x2f020fbc43308c2 0x2f02178c6470d66)) (q (w 0x1ca4391864f117e 0xcde29a86a6860b 0xb3c2bc83050b66 0x202432d84c505a2) (w 0x10dc21981f705e2 0xb2c13183d307ba 0x299423081ad03f2 0xc1a0fbc0c70172))) (q (q (w 0x19e40f580830122 0x19c440b85f90bd6 0x183c29a81bd11e2 0x98c2a085ef17ee) (w 0x1744f9408385c2 0xf7454840918302 0xf4c0fa832f0ffa 0x6044ab41eb8776)) (q (w 0x83c29285aa83eb 0x7745af41f985aa 0x137c0f08952860b 0x2cc219cc32709c2) (w 0x7dc0ab434984f2 0x2f6c13c80e882af 0x215c40983df100a 0x211c36586c90662))))) (q (q (q (q (w 0x30c53283d316d6 0x2c8458740e988c2 0xf7421b843317ca 0xdce029892a83ef) (w 0x117c22d8b33179e 0x1b440fb83df092a 0x1c0438388571186 0x2e41dd83d30dfe)) (q (w 0x1a2c0d3810686ef 0x14cc452835d0d2a 0x158c21b843303ee 0xf4c1bb80e9151e) (w 0x55c1dd8a6504c6 0x110443987ec81d3 0x3a6131846101d2 0xebc06b853310f9))) (q (q (w 0x41e12c8bf681af 0xa920abc90f0dad 0x115c3428c510a9a 0x14bc29841f78896) (w 0x2a7403e8204854b 0x5640af814103aa 0x75617981f70ee2 0x25520fbc28b16cd)) (q (w 0x8f447d42058196 0x1df40e885a0847b 0x7462c383d30f0a 0x20c4441895d0521) (w 0xe0618086790cf6 0xb841c8cb550521 0x61c0ea439784f2 0x30c3aa80b101ee)))) (q (q (q (w 0xb340eac0c50ed2 0x11640ca8c0e8743 0x1f9c06882cb0f96 0x31c05887710f42) (w 0x1da406187550172 0x1df42d087f9018a 0x1e140e880f50fe2 0xe84068c5870f26)) (q (w 0x161c0e887850ff2 0x20245ad85a08597 0xb2c3ef81f70c8e 0x1df413187a10fce) (w 0x2e406380f50fe2 0xb2e2c3878503a2 0x1e8c0f0833f09c9 0xc14111833900fa))) (q (q (w 0x13fc3b880f70282 0x57c2d683eb00fb 0x30c3aa819502b2 0x3a43e58453059a) (w 0x1da4058877d0fe2 0x47a0f0c58f018a 0xf4c041811f81ce 0x1982041c26301ae)) (q (w 0xcbc29681f7037e 0x20c3c981e10fbe 0xa2c16882cf0596 0x98c3d087e7050e) (w 0x31c07a87f10efa 0x161c3c281d10172 0x173404982b08107 0xbac2a781dd15e6)))))) (q (q (q (q (q (w 0x13fc0ea82d705aa 0x163c06287690ee2 0x1e140e887f901a2 0x2a82049c58701ea) (w 0x7ac1bb8ac908b2 0x98c0bd87a10fce 0x2af2068c7df0fe2 0x242406c8187181a)) (q (w 0x1e4c15e82790386 0x24c3ef832f01a2 0xf4c1f583db0ff2 0x2c43be877101ea) (w 0x3143b480c30eaa 0x24e2c3878503a2 0x5640af85ad00f9 0x1f62c7819508a6))) (q (q (w 0x30c3aa80f70609 0x1dc41f5807d05aa 0x1da407487cb0162 0x1fc40618755018a) (w 0xedc5ec407d8efa 0xf7c1a9835715b2 0x215c4618703009e 0x4bc3b78c211062)) (q (w 0x19e433d867d0cfe 0x27dc18080d901ce 0x1e4c15e827905c2 0x1f9c1e984cb00fa) (w 0x20c05c80b10f42 0x1f2c0ca826301ae 0x1df407a87f101d2 0x1d5406287690126)))) (q (q (q (w 0x161c3c281d10186 0x34623f840480fb 0x1b1206bc40b1451 0x174411340e9861e) (w 0x7461868bce82f7 0x8a20eac5030549 0x6b416041dd830e 0x7ae1868bd883c3)) (q (w 0x7aa008c0c90021 0x17457641eb8882 0x88e21086bc83ef 0x89e0bf80590231) (w 0x30aa114c2bb15ad 0x1a92143c6c312fa 0x134a152c6af16c2 0x22b430e42b193ce))) (q (q (w 0xb2e0a281708583 0x21e211ec23d0605 0x6043a042eb8b4a 0x1604484433982fa) (w 0x2fda19fc0e3148a 0xdde16389470c32 0x16a20abc15703e5 0xe860c183c110b6)) (q (w 0x1d721e0c0670261 0x3143b243c3818a 0x196c3728c8287e3 0x1f418e87f10fbe) (w 0x1df4041809301ea 0x161c3ea85870f0a 0x317417b407d8b26 0x1f62c7807c8107))))) (q (q (q (q (w 0x1adc33a86e91371 0x1c0c33840938d76 0x10665ce882081eb 0x106e12f82590cad) (w 0x161c3f3800100f9 0x1f617d89788003 0x19da20ec0d91509 0x10865e482970362)) (q (w 0x1272211c00110ed 0x200c089443f926a 0x113e16789d08883 0x68c157445b8a82) (w 0x68413d82928347 0xc0c08383068343 0x682232cb91020f 0x30d20d0c6690c9e))) (q (q (w 0x2bfc04d41a38346 0x5ca0b3c14502ce 0x90410744678112 0x11ae12c84208483) (w 0x1641df8c770c45 0x97c5c844a1844e 0x1d40c581668947 0x12965fb842082cf)) (q (w 0x108617182fb0841 0x128e18184a30611 0x1194251820717ed 0xa5c1098308840f) (w 0x97c1cb421385a2 0x64452d446585a2 0x12e60cb8a5a8947 0xfba25ec32709d1)))) (q (q (q (w 0x7ca186c30d061e 0x17e4340830f94fa 0x98c08b86230c4a 0x131645480128987) (w 0x130a263c17b110d 0x193c18744c380ba 0xfb424e430f8d06 0xc3c34a86d5125a)) (q (w 0xeec0c082630986 0xf645a444c380ba 0x13660c48c0487b3 0x238a26dc583051d) (w 0x26a276c2e7037a 0x39c4d444f7810a 0x13ee13c8ae881cf 0xac2284c97106a9))) (q (q (w 0xac648482a10afe 0xac21c6c38d09c9 0x262219fc33f0b06 0x38c19f450b8386) (w 0x31fa19fc1c3065e 0x2fdc147451d88f2 0xed421d849e8a4b 0x94e12983068877)) (q (w 0x94a293c05b1549 0x15ec02a425385c6 0x97c09540559182 0x2ec2297c3090606) (w 0xc22186c30d07b2 0x2854252453184b6 0x3945d044a58a82 0x14042818bc28a7b)))))))) (q (q (q (q (q (q (q (w 0xca41f6838c8a07 0x153e2bc85ce871b 0x7d22a9c46100a9 0xc1416a44c38986) (w 0x93e12784d8860b 0xeec13189a10dad 0x156638186910bf2 0xb4c184884315d1)) (q (w 0x240c564456382fa 0x1a3437f88ef069e 0x140a2b2c3bb0c8e 0x171a281c7e50776) (w 0x103423a85a3054e 0x29bc2c18892854f 0xaa22b3c1ad063a 0x161c3f5456d9546))) (q (q (w 0x169e1eb83e28b0b 0x16e22c2c5850fcd 0xaa420082d908b2 0x16be45e83e08b53) (w 0x44a2dbc70315f5 0x6f45c245bb8186 0x1f342f087f28b83 0x158e13185628b9b)) (q (w 0x1eda1bcc37900e5 0x1e044a945e98b0e 0x1394157854507f2 0xc7c44645eb89c2) (w 0x174c4ff45ed8356 0x2a2c0b084008bef 0x12ac43a80010f7e 0x4620b0c587088a)))) (q (q (q (w 0x222c5b844458066 0x108e21187be8bf7 0x2702300c8091381 0x3c1a24603863a) (w 0x11bc0b046058732 0x182602e89ce82c3 0x183e23185330b71 0x30408c801f07cd)) (q (w 0x1b2c42b86d50c4e 0x153419d84de8c33 0x153623a8bb289bf 0xf84019801f01d1) (w 0x18ae089811907ce 0x1452319c31507f9 0x1fea28ac6570dea 0x15fc5b8464393ca))) (q (q (w 0x161c3ba464d8ace 0x2cfc4f3850a8cab 0x195632a87708a17 0x2b8a106c20d08d1) (w 0xcb41a7446988ea 0x31c124438b8716 0x932124c2790172 0x2e45d6424d8912)) (q (w 0x31c19985ee8cb3 0xf5c1f046618172 0x19fe22c8a108cd7 0x2b22347c3990689) (w 0x91c24a469791aa 0x1a6e17289c8848f 0x12aa34ec0c30c99 0x110c255469f86f6))))) (q (q (q (q (w 0x1a9e12c8b728887 0x1ac6132817f0611 0xa1a260c89b0981 0x10341fe42878216) (w 0x103c07c889c8d7b 0xc1618285aa8d83 0x1a12361c4890809 0xd941af83610b0e)) (q (w 0x15021b0c3670caa 0x2d021b2c0b70182 0x11d435e46c580ba 0xf4c09e81f68d8f) (w 0x1b6e2398048827b 0x8ee259823b1379 0x1b7e42b880910a5 0x2b220f9c64b03e5))) (q (q (w 0xe7c04c464b84c6 0x98c0f646e38142 0x70c19782b08def 0x117c1d6896e8563) (w 0x72c16081168df7 0x1744ef42c180a2 0x11e02381e28e17 0x112622a84490015)) (q (w 0x100222ac33b0d59 0x12cc53746ad88de 0x460c380108e2f 0x130238bc1ad0e2d) (w 0x2db41f182cd0afe 0x79a260c8571012 0x1b2a025c2010096 0x168238ec6d51756)))) (q (q (q (w 0x3cc201471f8b0e 0x1826304849c8e83 0x204c559884507e9 0x3fc43143f581c6) (w 0x13464e584d08eb7 0x2a9a3aec3cd140d 0x40c31947738216 0x2382081c4010212)) (q (w 0x2dc2319c6750dce 0x87642b8809043a 0x1b6c35e868f095d 0xd4a347c40d08e6) (w 0x15c1ab46db8666 0x1ca431987228f0b 0x50c0aa46338b6a 0x1106220849e82ab))) (q (q (w 0x1ea602b80510bdd 0x17aa3dfc3991021 0x20c45ca45eb83b2 0x17a3f4c52d113e) (w 0x26ec50b47ed9622 0xff419484ce8fff 0x11d42fb44cf8afe 0x152424289a48bef)) (q (w 0x200e18c89608a93 0x73a27bc06109ed 0x201e1a78357006e 0x1252143c189050d) (w 0xaba408c463075a 0x11644644815820a 0x207620184010652 0x29c2300c6010dfd)))))) (q (q (q (q (q (w 0x22f4479481f85c2 0x1b5433480c51047 0x902413c6cb10ae 0x92c19342418592) (w 0x14b4300855c8593 0xb41bf8312864f 0x1dfc15d8756805b 0xdfe0c8873c8627)) (q (w 0x13822aec57f14dd 0xd045e946018592 0x1d1c0008748907f 0x1de4000877a8e93) (w 0x1dfc32587cc8ef3 0x8dc150477b8fe6 0xd142014237853e 0x108a421c87b154e))) (q (q (w 0x8841bc44238b0e 0xde623b89068443 0x812240c481105d 0x114c25c42058326) (w 0x7e622b81f88973 0x14521d3c48b074d 0xcac37d448b8a02 0x145618e86de8a03)) (q (w 0x17b236fca671449 0x37c16045ed818e 0x48618581208583 0x1302124ca650491) (w 0x30c3c344c18186 0x2c1b046fb8eae 0xf3e2f083ce905f 0x46408b80df1839)))) (q (q (q (w 0x1c640598a4e8bc3 0xd742f0805700a2 0x10dc21981811266 0x17d460e8b748167) (w 0x17862f0805700a2 0x20f2422c44714fd 0x156a34fc4770d3e 0x109c10648478916)) (q (w 0x12e623b84b8884f 0x1542428c7a90ca5 0xcf40b983a90496 0x50457e424b8212) (w 0xea6260861e867b 0xae407b88550ff5 0x10c401a45518fee 0x214e00b87c0806b))) (q (q (w 0x17343fd82d30239 0x2b5208ec48d0bae 0x2a143fd85d701b2 0x110a42dc27901b2) (w 0x19b4415444388e2 0x1edc16c80d916f2 0x162c2e389850fae 0x103423a85d70b12)) (q (w 0x5d416c881a90bb 0xe641d184af0b92 0x114413644af88ea 0x1cf40cb84ab1202) (w 0xd1456987f30942 0x19bc2eb80c3095e 0x261406c804910ba 0x11d435e8329081a))))) (q (q (q (q (w 0x12be2c587b68943 0x120413644a18942 0x12ac021837b0f7e 0x1d5c20684750bae) (w 0x1e522e4c757031e 0x12426b82a70942 0x1b1c2068833130a 0x17242eb84750b86)) (q (w 0x291c2c18a6e8093 0x24a2153c0c30966 0xdfc088c0590222 0x2bc21bfc0c302ea) (w 0x12ac1cd84b108de 0xf9c1e984310f82 0x1ea436d44a196e2 0xf5c1c5893301d2))) (q (q (w 0x42c42144d787aa 0x135c46787c10d1e 0x1a4436e86030a1e 0x1a943558813113e) (w 0x16743d287eb0942 0x1f84259859f0b2e 0xdfc06187d709e6 0x16244c784f90fe6)) (q (w 0x135e419858b0f6e 0x1cf4088c17f0221 0x1fcc2c4898f09ae 0x1edc41980c309f2) (w 0xbec40744d78b16 0x189c334882b0226 0x1cf425086af0cea 0x12861bf80c30222)))) (q (q (q (w 0x17261e9884d119d 0x167425084d70f29 0x13e43f982a70362 0x165c4c784f30fc2) (w 0x16243eb858b0f6e 0x36443042a79066 0x1fac42982a70943 0x1d5a153c58b0f6e)) (q (w 0x1fac42982a7144e 0x318a153c58b0f6e 0x654077c13901de 0x1bec3b58313082e) (w 0x20dc05880c50186 0x1dfc2c587b71066 0x105c15d80ee89af 0x205c542879481df))) (q (q (w 0x4541b3861d020a 0x165e027806300d2 0x9e402581a514dd 0x167625984cb0532) (w 0x165c2ce810b0f29 0x168c2e681110e7a 0x10343eb82a7091a 0x17243e080490ff6)) (q (w 0x162c3db8589131e 0x3be41980ef0eae 0x3bc2cd868f16b1 0x17243e0840d0996) (w 0x162c3db8589131e 0x4462e487c081df 0x1edc2c4898f081a 0x4443db45978b16))))))) (q (q (q (q (q (q (w 0x1cf408e87948223 0x6540cc80ff0ed6 0x12342e6837f0eae 0x4762c587b71066) (w 0xadc3ca82e11035 0x47411485a30eae 0x165c08880490ff6 0x20cc4c780ef02ea)) (q (w 0xa9c2c587b70b12 0x12a077c4d70efe 0x3fc07e8361005e 0x105c08d898f0222) (w 0x1edc2c487570626 0x135c3bf82a70b16 0x12e07780ad0996 0x46e265810b03cd))) (q (q (w 0x1a7c347890104d9 0x44408d859b0316 0x1edc2c4898f0b2e 0xbc26582a70b16) (w 0x240698007004e 0x3bc056804b021e 0x135c3bf858b106e 0x1d40b3815a800f)) (q (w 0x45439e8431009e 0x40c1f382cd0cde 0x2de4312817502fe 0x19b4339881b10ae) (w 0x1dd454282e108ee 0x162c3db85890fae 0x1243fd8833081a 0x2b0c63086008013)))) (q (q (q (w 0x243ca82b703b2 0xa9c206804908aa 0x162c3db8589131e 0xfd41c68a4a8013) (w 0x1abc35286751026 0xf4c3ca8b7104f2 0x20cc00487c10976 0x162c3db85890fae)) (q (w 0x2ee43364009854e 0x16243eb883310b6 0x1e52013c58b0f6e 0x289c3e080270976) (w 0x1c3f080090eae 0x1e430877f09ae 0x1dfc004c7eb002d 0x1c3e0858b0f6e))) (q (q (w 0x1c2508852800f 0x1dfc3f5858b0f6e 0x19d43928c72800f 0x5e17086ed0dd2) (w 0x237a013c0f9026d 0x1f5a025c17f04ca 0x6ec194869315b6 0x13b447883ef17ee)) (q (w 0x16c3f588171026 0x2ce44b340ad84c2 0x16c13080ad0c8a 0x11f43fd8459000e) (w 0x1fca056c83307a6 0x6142288207079e 0x19e432f8b310ed6 0x3be39e848d0fd6))))) (q (q (q (q (w 0x204c41881eb07dd 0xb843f080ad01de 0x105c087847d0ff6 0x11ec1368369031e) (w 0x3942fa854108e2 0x14f431a845901aa 0x20cc13c85ed0f4a 0x1ff2056c00707a6)) (q (w 0xf4c0e1832f0126 0x24c05680248127 0xb8422c80071066 0x96257847d0ff6) (w 0x5ac1668aab0139 0x1ec55b845102ba 0x9b439e876b0796 0x2c40ba817f02ee))) (q (q (w 0x7dc08b847108f6 0x17441486790c3a 0xb84012875701c6 0x1c22c847d0ff6) (w 0x24646388222804b 0x1e943f587d7131e 0x316459a409d87a6 0x2b617080e31066)) (q (w 0x12d41bb89c30a25 0x196c28a85f91812 0x19b433888831012 0x6b413c87a50fd6) (w 0x27b427240ef863a 0x4c42cf868d009e 0x3640dd865b0266 0x13b454288f117ee)))) (q (q (q (w 0x1dbc2a086f501de 0x1f8444680b10172 0x259c0d6850b063a 0x9e408f85ed031e) (w 0x2b43ab88370f0e 0x1c3d287eb07a6 0xbda056c4af05c2 0x11c349808503be)) (q (w 0x5fc194873d03c6 0x23a408b8a4b02ea 0x13ac07182990c4a 0x13842958a76808f) (w 0xa7c151857d0376 0x13ac02386730e4e 0x11e07182e10b5a 0x6a432388091581))) (q (q (w 0x160413f85c116fa 0x272077c29f0546 0x24644d3880506da 0x19cc42b869111d2) (w 0xcac077866d0ce2 0x4f454080c1016e 0x1f8402387d7131e 0x38c19f805d07a6)) (q (w 0x105c20987570f6e 0x1e943f582e1015a 0x9400381e9091a 0x1dac06280f0804b) (w 0xdec1368845131e 0x20cc02184ab073a 0x6e402487c107a6 0x170c2c487d7000e)))))) (q (q (q (q (q (w 0x12bc23e818f082e 0x20f41cc826c808f 0x105c36084810d3e 0x943ca4049831e) (w 0x258c037409d8572 0x3dc15f87e1120a 0x7a4012879500aa 0x2740c78417000e)) (q (w 0x12402387fb0f82 0x6e44c7888e80ab 0x152037c5891066 0xdec3f984ab08b2) (w 0x63c20b83c90796 0x16c468896680ab 0xf141cd873d0862 0x162c3db805504da))) (q (q (w 0x1f040c78417000e 0x1fea02ac3ab0092 0x1243e08047004a 0x3404b808e815b) (w 0x2aa415f824502de 0x1e5407b82b90b1a 0x21142158443015a 0x105c02a836308e2)) (q (w 0x2743fd4055831e 0x11e02487c1008e 0x1fcc0dc806f0341 0x13c3f0833109de) (w 0x204c41c87fd07de 0x1ae435786a501b2 0x1c3f580c5105a 0x11443b5843108b2)))) (q (q (q (w 0x168c3e087b707a6 0x9b42268049008e 0x12c4021847108f6 0x20cc20b818f00aa) (w 0x9601287c08087 0x175c3fd80f70f2a 0x2184023c0f90086 0x10c2eb87fb004a)) (q (w 0xae44a78136804b 0x6ec32483008093 0xd9c06482af0cde 0x4cc482804f0092) (w 0x63c15c8263026e 0x943ca82b910c6 0x123402185cd082e 0x964198047000e))) (q (q (w 0x159c35785810b95 0x10e06181ad0d3a 0x943ab80071066 0x2ce2012c4af0fae) (w 0x162401240478c9e 0x1260ce888c804b 0x1560a28447085d 0x141c5fb825b0601)) (q (w 0xcd438d85390c6e 0x1fda037c4611636 0x16243fb408f804a 0x1dfc0dc87f6812f) (w 0xeec10f855e813b 0xb0c12e81ed0b82 0x67c5208a890a56 0x1f843d287eb0fae))))) (q (q (q (q (w 0x31c05c85ef06ee 0x1c0c14782930ede 0x1acc35b864f0cd2 0x1fdc3d287eb0d76) (w 0x1dfc13c83d301aa 0x2b604e808f0f9a 0x2de3d287eb06ed 0x19ec1318651128d)) (q (w 0x38e05b88d31106 0x220c14782c717ed 0x31c2a080e30c8e 0x38e13c87a50fd6) (w 0x12dc071898f1119 0x239c54740e384f2 0xeec195830d06d6 0x1f5c520852b0bda))) (q (q (w 0x23e440283d901c6 0x1fac06a809d015a 0x23c3e683d30f4a 0x1fdc3f082790efe) (w 0x1dbc1b58918813b 0x191442b881701ce 0x31c05c80b70c8e 0x1e943f58ae902c6)) (q (w 0x1f3422f827907a6 0x27404b87d7011e 0x49c32640ad8efe 0x226417880b79232) (w 0x6b405686671106 0x27422f80970fae 0x1f341e987a50fd6 0x25e3c3877f011e)))) (q (q (q (w 0x200404ec8031659 0xf4c323864510ae 0x17b407285ef0dee 0x70c3d287eb0562) (w 0x9e404b80e10efe 0xf4c04787cd0f0e 0xa9404e8092815b 0x39429e85410256)) (q (w 0x1e943f582b1065e 0x9e4070877f0386 0x69c1e9808f0f9a 0x2b4049c77f0356) (w 0x1e1a04bc787012e 0x31c22d40938126 0x17e4147829303da 0x1fac33686711106))) (q (q (w 0x3843bf81c30f4a 0x24c1e9878704f2 0x1fac168812a813b 0x17e405281ec815b) (w 0x150405688d30cca 0x2963d287eb018e 0xc7c18c8c651001 0x29444682930cbe)) (q (w 0x1e943f5809d167e 0x9e4070877f0386 0xf4c04787cd0f0e 0x39415840938126) (w 0x1e1c13c877f0126 0xca427387fa8127 0xf641f981bb08c2 0x197c40b88130502))))))))) (q (q (q (q (q (q (q (q (w 0xf4c07280b90526 0x13bc13c808f0f9a 0x1184321409d8fee 0x1fdc04787cd08b2) (w 0x10cc0e888f8815b 0x199c409889907c2 0x1fac44682930cbe 0x9e404787cd07a6)) (q (w 0x3863f0809d015a 0x138c3fd852b1635 0x20c447c832909ce 0x13bc04787cd1026) (w 0x1492071c0ad0fee 0x1fac14d80e30cbe 0x1492071c1bb04f2 0x38c40286bb0cd2))) (q (q (w 0x6f407080c70a82 0x9e43d287eb0382 0x1e1c3f0809d015a 0xa3c22781ec81c7) (w 0x19b433888830bf2 0x31c0528541053a 0x38413c87a50fd6 0xf4c06a809d01c6)) (q (w 0x24c3f080ad04f2 0x1dfc3c380970fe6 0x20dc3bf87f70372 0x25e1dd81228127) (w 0x14a204ec5431475 0x16243f087d70372 0x1fdc3bf87fb15a6 0x141c1688530814b)))) (q (q (q (w 0x1a0c2808253132a 0x1c9c40986c90d76 0x1acc42b880311d2 0x2b61e98461100a) (w 0x1f5a06acac50601 0x1f8429588ef1482 0x2fdc0378b1b0472 0x1e943f580d505f6)) (q (w 0x24c3ca87f707a6 0x23c3e6877f0406 0x26bc12d850680df 0x1e943f5863700de) (w 0x23c3e684610efe 0x3564b4899280df 0x35403789691641 0x1a443938803015a))) (q (q (w 0x23a4341864f10ae 0x201435d86b30d6e 0x1e943f580a508c2 0x80c04787cd07a6) (w 0x2f92037c7f70efe 0x302c01c803312e6 0x1f5c4c781ad0092 0x24c3fb83d30b12)) (q (w 0x1be037877f0406 0x1bc3ab804312cd 0x1be3bf82030fee 0x2f9402980470d29) (w 0xc7442b8564808f 0x2fdc11c877a814b 0x193c32d870711de 0x2c8434a868d121a))))) (q (q (q (q (w 0x11c2a080a5016e 0x13f402480c70172 0xf4c3d287eb063a 0x1fcc131808f0f9a) (w 0x1dfc3eb81ad00de 0x24c2a88794808f 0xcbc2618757015b 0x1fdc02384eb0fc2)) (q (w 0x1f3403787f30efe 0x2de3fb8833011e 0x11c27585530fc1 0x23c3e680b70406) (w 0x11e03787f30fee 0x1fcc04785530f99 0x14ac58b40b780de 0x24206aca3b158a))) (q (q (w 0xeec06a87570df6 0x11842c680b70fc2 0x1f3404987950fee 0x1bc3f98263011e) (w 0x1f82048c0470efe 0xca419781bb09ca 0x1fcc13181f50ade 0x1f340c0804700de)) (q (w 0x1bea023c77f011e 0x11e3ab8047106e 0x2402380910159 0x19c03083668013) (w 0x1be2c687f6808f 0xf841ea83d7183d 0xf5c401408f87ce 0x24e19283e88123)))) (q (q (q (w 0x2b624f89a30da9 0x249205bc2e1152d 0x9ca06ac3ad065a 0xb411640e180f2) (w 0x38e06583c0805b 0x1352072c183143d 0x2ca073c231046a 0x37c63e40b3941e)) (q (w 0x1161d2804481df 0xa42078c479184d 0x31413c82d310be 0x40e21c87b681ef) (w 0x1002088c5df1145 0x146c1c141178822 0x12144cc411b879a 0x47e4fa8360823b))) (q (q (w 0x27d2091c8b10b9d 0x243db412781fa 0x2a40df40098f82 0x1562388054827b) (w 0x436086810506c1 0xfe020803f0551 0xf9a020c5931069 0xb3c406414591b2)) (q (w 0x58e24182ca82bb 0x168a0b3c0250f99 0x12ec16483f90b7e 0x1a642708aa70746) (w 0x76415b84f30556 0x27a4103416b8f2a 0x5ae2c3816a830b 0x1a520cac5870f29)))))) (q (q (q (q (q (w 0x16c0c1813b061e 0x6762c380248333 0x47a0cfcc7b0ccd 0x161c3f9410d821a) (w 0xfb4367849c823f 0x174261855903e6 0x1f5c3e081ad0776 0x20d42c3818104c6)) (q (w 0x162c2f441a1823e 0x65415c88d68353 0x182433f85088373 0x6f602e881d01b2) (w 0x1edc0e8c0430fad 0x16243bf858b03bf 0x6e4159883502d6 0x6f20dcc1950b0e))) (q (q (w 0x161c3bf41bd8776 0x20520f3c16b03c7 0x45a015c7410056 0x5941fb411781fe) (w 0xac0868905022e 0x6e4015c41101fe 0x6f2086c8d7032a 0x43408bc11f0302)) (q (w 0x161c0ef41bd83ce 0x6f42048837106a 0x43608681e70b12 0x6862c482830342) (w 0x6f63de80010fad 0x3143b081930bfd 0x16c32687330162 0x98c0ab80a5009e)))) (q (q (q (w 0xc7400480010e92 0x6a41ed81bd035a 0x47c0dc810d0342 0x122000c589032a) (w 0x1de2052c5670afe 0x5ac000877f0b22 0x1f32000c833021a 0x47e0ce810d8b0e)) (q (w 0x17ac2d140018002 0x42778195056e 0x6862c5800882d7 0x10442d141b98b0e) (w 0x10c3ab82b9037b 0x6e43eb877f0f6e 0x20d42c4858b0b0e 0x427781950b1a))) (q (q (w 0x6b4052416b82d6 0xcec27140a5863a 0xac08f41df8a8a 0x1dca015c1950572) (w 0x10c25741e7856e 0x16243eb8837106a 0x176c3e0802b0eae 0x1dfa015c00102d6)) (q (w 0x6543e0802b03ce 0xae000816b0bb6 0x40b585db0341 0x2a62000c02b07d6) (w 0x1b44059402b8326 0x1c0438386271186 0x2ce0c08a650e12 0xeec18e88950ab6))))) (q (q (q (q (w 0x9e42b1416b8302 0x2c2248092832b 0x24e01c82488017 0x19a454288f10526) (w 0x79e13c82e10cea 0x30c2004c5870011 0xb4419b41ed96e2 0x16e44658a8483e7)) (q (w 0xff4201845901b2 0x79c39441f785c2 0xa7c049829c8407 0x1c7424f409384f2) (w 0x64c33786a0843f 0xbc13b813902ea 0x80412881a5036a 0x3cc1b0806b0052))) (q (q (w 0x16f41fe84010486 0x24ec5698a1d1832 0x168c2c3800104f2 0x13cc59584110576) (w 0x7a400385e28273 0x16b427985a30b0e 0x161c51d8166800f 0x80c2dc420189e6)) (q (w 0xc54079840108b2 0x13740fe8029034a 0x804295856b03ee 0x2cac09c82e1000e) (w 0x235c15d84110b46 0x13cc000858d106a 0x19540dc83eb0352 0x4ec28a868c800f)))) (q (q (q (w 0x4e60e0808e8053 0x13da04ec09d1275 0xb8404e413b831a 0x276277811f0002) (w 0x7062c485870fad 0x1edc56081e70dc1 0x80c2da41fd835a 0x6b43db81fd0af2)) (q (w 0x13bc51d852b0b16 0x404e8ad31276 0x47c003877f0382 0x2943db409d87d6) (w 0x20d20fec0b1019a 0x2760d0806f013a 0x664027802b0e79 0x1edc18e80a502ae))) (q (q (w 0x1dac0fe81a10b16 0x2743f982630ac6 0x1bc41a8279035a 0x4003811f0efe) (w 0x17f2003c5870382 0x1bfc5c3402b82fa 0x104420a800880df 0x20ba003c8d7000e)) (q (w 0x212a004c013001e 0x27ac499809d8a66 0x14144f584988343 0xed436e86cb0f52) (w 0x2254355885701b6 0x299448b8a4d0e0a 0x1a0c5ae41fd863a 0x80e06d8a4e8403))))))) (q (q (q (q (q (q (w 0x22111c857011d 0x8d6225822988ae 0x15c4b2891f0eed 0xf5c5dd866c8487) (w 0x190438c85ef046e 0x1574446423794ca 0xeb429d884a848b 0x27ac49986530493)) (q (w 0x19cc312811484bb 0x1c6411b8a8500a2 0x10c061827914ca 0x238c06f8b06822b) (w 0x22645b883d7053e 0x2de4407866d0cce 0x9e453282cf05b6 0x90a11bc0430186))) (q (q (w 0xb3c47d4243817e 0x9ce5c788f084db 0x10dc16782d104b9 0x4540fe8b0b11ba) (w 0x90c0618a6505c2 0x28ea08ac2790302 0x1f5c021877f09e6 0x7f600388330b0e)) (q (w 0x187c3d488570b4d 0x194c38c811313ba 0x14445648259046e 0xeec0b588950166) (w 0x7f429585430fe6 0x60408a82431276 0x413c8a650996 0x20cc00380c30fd6)))) (q (q (q (w 0x1edc2c3898f0fae 0x47c2c4858b0b0e 0x9e417088fa8003 0x14440d7814a800f) (w 0x1bb45cb40b384be 0x19d447141158e52 0xc8c0d88a6e8297 0x6c62bd8a0082d7)) (q (w 0x4420fec0c30c55 0x10b42e241118792 0x12244c642378a96 0x5dc05d821284bb) (w 0x34e14180d284ef 0x3213fc2830579 0xa0c3a1400d8506 0xa0e14187828503))) (q (q (w 0x741f185831299 0x9e45304291803e 0xa764a886d68537 0x9e415084ed16e5) (w 0x6ac0d388e305ca 0x6ae06d8540834f 0x7260e4825910d5 0xa72150c6830309)) (q (w 0x21e405f80570636 0x20c44c8869b1432 0x11742318279102e 0xa7629683bb1096) (w 0x23fc2ad8b530ae1 0x19e436486fd0606 0x212c12f8463053a 0x14b40c081c90d2e))))) (q (q (q (q (w 0xa7613c83bb05c2 0x2d92151c5910fed 0x20418342a58912 0x108c3fb4081812a) (w 0xa9e0c58af6812b 0xaa644188570b5d 0xaae06580c906bd 0x1f02157c26316a1)) (q (w 0x272417542b18846 0xebc1db88311042 0x202c36c825904be 0x12cc18e8603064e) (w 0x1ba45ce42b38a5a 0x14b415ec6710c66 0x1a5a15fc2e111e2 0x2ff2161c2650306))) (q (q (w 0xaf459f42c78dba 0x3a45e542bd8386 0xb2e08587928593 0x17d2172c46f1535) (w 0xeec42542eb806e 0x73601e81cc85e3 0x89a178c18105e1 0x30c049430d8186)) (q (w 0xb9620682e48127 0xc5618c83b5069d 0xb9218dc8971519 0x1a172c00106c6) (w 0xc4047432385a6 0x4160828404864b 0xb9e17381c711c5 0x23a193c2d9136d)))) (q (q (q (w 0x2b2c267432b8cb2 0xb52197c52d0af6 0x39402f4237846e 0x1554499860717d6) (w 0xd3c01b80b90cb2 0xeec4c986d7086e 0x17e0f1877c806f 0x21ba072c2d704b9)) (q (w 0x1d1a0f1c43902fa 0xf82140cb230502 0x161c3aa4331865e 0xcde2c387f0866b) (w 0x101219fcae1133d 0x1aaa092c3fd024a 0xb1e48b831d058e 0x17c03480630f45))) (q (q (w 0xd7e12882630132 0x14b444f88310831 0xd3c00d82ea86c7 0x40c3b5401b86ae) (w 0xbae09582fe8207 0x188a0d8c1b113f5 0x15bc08c84cd0336 0x604131805d03ea)) (q (w 0x7d606188888337 0x14c1b3c03d06a5 0xdde0c6846686db 0x1e8a1bfc9e71335) (w 0xa207ec0f301fa 0x10dc5c64029863a 0xb0c1d083b90866 0xe3608e89a48707)))))) (q (q (q (q (q (w 0xa2032c06500bd 0x3cc5634029835a 0x195a079c4110002 0xc0c18482dd04b6) (w 0x1d2a129c25316a6 0x1cd2135c33904d6 0x1d2a19cc72b0302 0x1d521cdc17f0306)) (q (w 0x8ea0bbc76902ee 0x1b0a1d1c683113e 0xc7426043a581f2 0xf062438a788773) (w 0x38a19cc39b0671 0x176407840e38326 0x406080897481e3 0x2732005c0cf0015))) (q (q (w 0x31c0b540cf85ae 0x92e046824a82d7 0x662060c0c10521 0xaec02f419984c2) (w 0x17a15dc5a30523 0x9bc02f439b89f2 0x9c6138805e84df 0x17a0dac1b500bd)) (q (w 0x13c402f43c589ea 0xade15b805e8793 0x17a13ac27500bd 0x1b402f426984d2) (w 0x1ae035805e80db 0x17a034c06900bd 0xad402f406380c6 0x76e0ed805e856b)))) (q (q (q (w 0x17a0ecc1d900bd 0x75c02f41b7836e 0x17e0ff805e83af 0x13fa0f2c1e903c9) (w 0x7a413f41ff83d2 0x9fe0298b7a83d3 0x17e0ec83c900bd 0xad4035881506c1)) (q (w 0xf3e15a8b3a8797 0x1dc13780690141 0xd94335854080ef 0x4fc1a6842487a7) (w 0x29c01980050c52 0x188450d8a50800b 0xc0c33d867d10ae 0x184c314813f058a))) (q (q (w 0x127c214838906e2 0x4fe21c80bd0932 0x8cc10b80331611 0xc0c1848119058a) (w 0x1b5430c86830c4e 0x29c21c80bd027e 0x1ca05ec7a10fce 0x27ac10484970766)) (q (w 0x23cc1ba80e9000a 0x182c333889914a2 0x1e9c2f385ef101e 0xaa430f81190066) (w 0x1605380c3104e 0x1e9c0a88841101d 0x187c08c8033000a 0x1605380c30552))))) (q (q (q (q (w 0x64146858307c9 0x208a00cc01d003e 0x53c31686a90cc6 0x187c08c8019000a) (w 0xdaa002c0c30552 0x1ce24f849d08c6 0x196a09fc26302ad 0x6b418e8515006a)) (q (w 0x1a240f081ce806b 0xe1c40a876f0f26 0xd5c1a981bb007a 0x191c34686e503de) (w 0xd201ec1ad063a 0xe140a4801300f6 0xb3416885f102b2 0x264c25a8431086e))) (q (q (w 0x215c40485150cb6 0x18409f8361007a 0x2994027812d00ce 0xc74158840f0f96) (w 0x1da40c980b1035a 0x2ae43da80a5018a 0x93c3f84013821e 0x4b63fb803d8ee2)) (q (w 0x137c08e84c506c1 0x155c0ff85e5107e 0x1ec09781e9025a 0x64c102803501fa) (w 0x14342d581990e76 0x10c416687f70fbe 0x145432d8b5b096a 0xc7425b87cb1012)))) (q (q (q (w 0x3143b480b1035a 0x8e45574035814a 0x251c56481d500a6 0x191c0d68263027e) (w 0x3f616882cf0dfe 0x23ba08ec771049d 0xf2096c96b04fe 0xc74218843301fa)) (q (w 0x1cec06287690162 0x1e4c3fb81ad0a4e 0x4b40df87df0b82 0x2e416782d10c8e) (w 0xf605280c70fce 0x1fc41c289db0239 0x2c418e80fd1266 0x149c39d80c50ed2))) (q (q (w 0x17043c987f7035a 0x191c09681bf0fbe 0x1f9c05c82cf05a2 0x12d207ec0a5018e) (w 0x1aac1dd86dd0a26 0x3f41ad89d7100e 0x6fc346831d007a 0xb3c1688647025a)) (q (w 0x1bc406387e70172 0x2943b786890cb2 0xd641da8806807b 0xc743b78689007a) (w 0x191c09681bf0d1a 0x1f9c05c82cf05a2 0x4b41b680a5018e 0x2e418e87e7059e)))))))) (q (q (q (q (q (q (w 0x1a3432380a5018e 0x14c1b381ee807b 0xa3a07ec68d0c8e 0x9ec074836b033e) (w 0xd4c4e883b5070e 0x6b418e8b3906ae 0x2e406385410ede 0x192c289411d814a)) (q (w 0x12d40e78359071e 0xa3c33286dd16b6 0x6b418e820904f6 0x15a42a38bfe8293) (w 0x143427484e503fe 0x1b743fb84b513b6 0xc7425b87710cca 0x13ec5e281d282af))) (q (q (w 0xe1419687df02ae 0x18fc33d80c50ed2 0x15044e883290aaa 0x1a240a4812d0376) (w 0x3f432c86f10ede 0x1bfc01e831d035a 0x29405c80c70c8e 0x2462096ca650fce)) (q (w 0x1b74355866509b6 0x4b41b58807072a 0x2943b786890696 0xc740d680fd023a) (w 0x1f9c323868d007a 0x2cdc147411d94ca 0x1abc35586690dba 0xeb4074836b07be)))) (q (q (q (w 0x1dbc08e834f062a 0x2994346803d01fa 0x31c0d6831d0fce 0x66439d403d814a) (w 0x29401e80350026 0x43c55c87b5063a 0x4e158840f0f96 0x3f639386eb0245)) (q (w 0x4760c380f90499 0x131a091c8af0a5d 0x1043fb412d8ba2 0x44c30f88830692) (w 0x1da40878c3902ee 0x44e1348a048083 0x2cf409b80fb06c1 0x3ec01f836081f7))) (q (q (w 0x3ee0648360807f 0x5262018a670ad9 0x4dc0998a2b01f5 0x55e48280fb81fe) (w 0x67e05a827d0525 0xf3a057c147015d 0x1e041a2414783b2 0x407f82b90806)) (q (w 0x3fc0a441bf94ce 0xe6c2ea82ba8293 0x11640dd89e083a7 0x227c41889870b52) (w 0xdfc59f41e18a5a 0x28d41b787e883ff 0xa244cf42099062 0x100c534832908b2))))) (q (q (q (q (w 0x8e60ec83ca842f 0x5040a181fb06c1 0x1fa20b8c17102e6 0x7ee296889f1732) (w 0xafa126c0631419 0x11cc253424f8386 0xa2656e89d484ff 0x1d5a146c1cb011d)) (q (w 0xd820e8c7b703a2 0x213a035c06500d6 0x106c1ae428f883e 0xac65a9835c8527) (w 0x6a01bc3dd006d 0x2ea200dc0b907ba 0x1a404d4215842a 0x394443409b80ea))) (q (q (w 0xe9c0b1800881cb 0xaee15a875a82c7 0x12b218ac2b51695 0x17dc2348453073a) (w 0x28ca1a2c4750ba6 0x224004434d8afe 0x11fc225828886a7 0x1524096817b0012)) (q (w 0xc84577412d8ba2 0xa262bf8a9282f7 0x1b8c116837d07a1 0x22190c0790142) (w 0x4da176c2ed03f2 0x9bc050435780d6 0x2f721acc18900f2 0xd040ed80630212)))) (q (q (q (w 0xd6e190820e8213 0x211a1b3c33306e5 0x64c501436d83aa 0xdc607c86de86df) (w 0xfa010c021174d 0x17444cb403f920a 0xdd6179879486e7 0xa3a029c053183d)) (q (w 0xd94101428f8216 0x2dfa101ca650a82 0x1a41b0436580b2 0xad40a4406380c6) (w 0x30543dc40698816 0x32406580148293 0xd541948104802b 0x67a064c04f00d6))) (q (q (w 0xb2431c87a90436 0x144060846313d6 0x1fd40a488fc8197 0xad407f812e820b) (w 0x2a541a9809e8293 0x1b413a819f8312 0x67c1e380088437 0xf3a0cfc275152a)) (q (w 0xad415642c983ae 0x5640a0806a855b 0x326064814882b3 0x1f62d9807d0b71) (w 0xd4e32a82111869 0x21fc0048487050d 0xdf632a85210a46 0x22182c6550609)))))) (q (q (q (q (q (w 0x5b424381530eba 0xb5c1778087050e 0x21fc0c4810b05aa 0x121c14a41538caa) (w 0x42c1e3808901c2 0xd72070c6550312 0x11741da849304a6 0xd3c029835482db)) (q (w 0xdbc09d82aa80a7 0x145209dc07b079a 0x27c40294253835a 0x116422e816d00a7) (w 0x4ec004428781fe 0x195443f80e102a6 0x4ee43f80e10452 0x54e29a82551591))) (q (q (w 0xcd2114c5870f25 0xad43aa425581fe 0x95442a4295856e 0x9ec1364255852a) (w 0x43c2c3828e84db 0x9561ed848d04aa 0x8a412a85870ff1 0x1fec1ba87148453)) (q (w 0x1fdc3ca82b70f2a 0x14cc17842298452 0xd4c43c425588c6 0xa4c34b853504f7) (w 0xaae509879c851f 0x6041368255051d 0x161c3d0810b10c6 0x272147c5850186)))) (q (q (q (w 0x12fc245409d88c6 0x9642ad8713052e 0x19a438182fd04be 0x1ca43908725162e) (w 0xb5e1dd860f0a66 0x2c5c1c0853516a5 0x10cc16b836b0526 0x2c12178c491086e)) (q (w 0x8ac4ce8685150e 0xba416a858f03f2 0x21fc0c382ad05de 0x161c3aa85e50457) (w 0x1234218828f0216 0x8a42d684370866 0x1cea147c6550532 0x1f54113830506fa))) (q (q (w 0x14b41dc86210fbe 0x81c34b867b0cfa 0x95413686370526 0x16b42f287a10b0a) (w 0x42c0c080c3091a 0x1cc36880fc85fb 0xa4c32b8463065a 0x10fa07ec3bb04be)) (q (w 0x14b407e85b10542 0x3f617182dd0776 0x3f43ef81d9138d 0x1e840c082fd05b2) (w 0x10c414782b7052a 0x8a42c284370866 0xd2c073428f8532 0x21e431386e70232))))) (q (q (q (q (w 0x16e41d687290e46 0xb4429f884b12fe 0x39e0c0826d047a 0x8aa147c28f066d) (w 0xa4a115c65501fe 0x7cc425897f0762 0x4aa0f9c26d047a 0x189c33482030426)) (q (w 0x1b5402880570d06 0x604061849d13e6 0x189c10181068543 0x1b5402880570d06) (w 0x30c1dd849d13e6 0x21c1ad42fd8302 0xd84031835f005e 0x56c12681410286))) (q (q (w 0x1a5c03d825102be 0xd0c1c283930d0a 0x1cec43f818905fa 0xfac47d82cd0706) (w 0x6040618279091a 0x299411485870fce 0x19542188433086e 0xbe428f8888805f)) (q (w 0x15c101415f84f2 0xc24077811917ee 0x2b2438486830c4e 0x11641a1839302be) (w 0x107c01782df0542 0x30c0c085870fce 0xf6c24683eb021e 0xeec53284370866)))) (q (q (q (w 0x3cc1ab402f8452 0x61c07c84110522 0x21c58284d882bf 0x1954128835f049a) (w 0x47413782408407 0x56c1b08109049a 0x122400882cd040a 0x80c1c882058caa)) (q (w 0x5c2120c4890022 0x195403a8079050a 0xde368803680f3 0x19f434088571186) (w 0xc040b8c0c70cf6 0x1e410182050482 0x1cb424480f90022 0x10c41f583830e76))) (w 0x1f9c3fc8279029a 0x299411485870eaa 0x11805e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,11601851317854410268041595779293731041195445133335),(3,4685743240939995136020),(4,14631420108),(5,8043753310768690602117),(6,954848892909838389),(7,119860593524871),(8,2821370974412554965351626231066701038644273192),(9,74961407392141272873869353),(10,9371653138708589232254),(11,1616862092596797462),(12,1866192151478474986872263139205125),(13,1012734087484126712123007344661),(16,102769615554113014088409093),(17,11363937490076401287193),(18,16913473761),(19,7969961814928219381896),(20,30528956027997584833716241),(21,3579051200253008257044),(22,71334445664062866655125668),(23,2821370974412554965351626231066701038040186905),(26,69291039872532568497346963043867074601),(27,321046972203727483667723822000733539715483341022208004),(30,1030041069812931695062792183849),(31,534847527736942039470343110802),(32,9150287668834742771734),(33,454910295165706265),(34,15436669071),(35,1134991228535971977),(36,30528513261094473681895444),(37,11806488226452887248913),(41,446487355838243774316170337398426312187922),(42,15101288605),(47,72846303851798961427906600),(49,80274080735272),(50,84121834545192),(52,69521167687164059169529896),(53,84122438541352),(54,84122371432488),(55,1873559574641508393),(56,9371648620261259255829),(57,8276094666464844360088008698380320),(59,7674624745369370665000),(60,77077212075463599038013581),(62,945879281988109298831223693332),(64,53174637196502568180384559759244795912),(65,76774980719650129333895310),(71,102762605791365006471888902),(72,1531277205324800019),(73,93694924242954495960981525),(74,2031830),(75,34155881083317010591031378),(77,62870046285209169761968168),(78,38387564173818284277743648),(82,454910295165706260),(84,12544200348019135275027),(85,824253300950188182),(86,34155733486838724048527392),(87,842259452048605331),(89,4169459613248996679725),(91,11806488217657130016797),(94,41208035473531888018580247874227068941),(96,102770058244427991996243973),(100,6653180060361705641174112420888616),(101,254446340349323815831158412285537489637781867749122057),(103,76473450213997476484194449),(104,1148538315932745878),(105,7822104116319625445429),(106,3800466178930859606048),(107,999917329071923353),(110,1139547060267884750),(112,8892299031259624218769),(113,7969700589106730508421),(114,633902378470253120376727158941),(115,1416241616946047119618303677609552514977570836),(116,32039670540121858879045636),(119,1261038133911388167),(120,9408924968811891384480),(121,136903627317395),(122,3023159),(123,25691961310803129731907613),(125,534855083523314630902953484420),(126,1416251145350903106199886582258745107735289888),(128,100615851245715),(129,1135023664799686749),(130,871586563301845246753528094752),(131,122113314206249756928679968),(132,1040449721154461736),(134,16711942240),(136,9335137992517187469517),(137,7674633752568625463336),(138,15938558898967048405054),(139,75264487681061770232143897),(141,76473450412173454421926028),(142,77077876473534115019464857),(143,2039904),(144,51177306289150288878322039418528088070),(145,8194373286362901424020454916751380),(146,999917328065306777),(147,1040450275608043655),(149,1819512527802261548),(150,77078356138419626899161245),(156,6896281736338326593700355950043156),(157,76473450389643359039987857),(158,31058091872988832152401219494363735365369504915460),(159,4169401047208360706056),(162,1481734860644581396),(163,1040449723704746024),(164,64986515033277358788378664),(165,1950092727203307558),(169,13577375657531822956585),(170,6936818032816577216652),(171,534855083523314630902953484438),(172,544750442702754461377952292904),(174,1387155418434150425),(175,1121514515252584488),(176,9445872500154771898583),(177,9408758316380198248598),(179,16913473632),(181,3726683702385613094917),(182,53171695959888906963168605208242987049),(184,436941336622101055489037740728229994627093),(187,136349912072225),(189,13134590742771008184397),(194,53171695977222787670108087562583580704),(202,34155881083295567496683549),(204,3578974624214123978769),(205,4169428084749043441684),(206,2040033),(207,72845824132859806914510888),(208,539028372989374369486206884551102074175520),(209,101167352086678),(211,51510160965148391471071185977613787161),(212,2039892),(213,122406174453910658544091140),(216,314470019017617731374547206164),(217,10773348923201055662084),(218,95118829854760),(219,125905692565544),(220,2040022),(222,9445854489604284416153),(223,9187451444436650893462),(224,2039908),(226,13208332681418425835527),(228,38387564200826136200339488),(230,262464748901864310168371920935),(231,12027736550504854511622),(232,9298185950423088013353),(233,9408961006404734492712),(234,279808000370424893023302664236),(235,100616522227752),(236,127005875298344),(237,127004801294376),(238,549711874340239876355876110484),(239,8892375605649576943782),(240,8377170021391663199715618162876519),(241,4169401056556021424148),(242,1035927981531652137),(243,1072094460589134899425434697752),(244,1116994424627699753),(245,123324527485173324740878398),(246,56498437525999524954736013585454104580),(249,1416251145350781404314624104437488252092678164),(250,25691887514817985297719318),(251,65289927250924223131476021),(252,77380587431177754084917405),(253,1022594089789610320757087068230),(254,56497869158019043824780075128464867353),(255,31133455732201210788618281),(256,1950111969126514713),(259,122113314269304002955354144),(260,1022603762376758858507896021054),(261,1769972931565568044),(262,262472306053458114634320543810),(263,102266259734690),(265,11807303344999421444116),(266,1657386790648520749),(267,41376602901658493032145805962541572158),(268,1657386792661942317),(269,72845824349032589565239336),(270,1032552009146117663328416858132),(271,29319845709414272392757277),(272,1207024624592855044),(273,126034427818946618084982790),(274,614084758006532751171349880980),(275,153933305774097),(276,7932667458580174520360),(277,42540427928837834957800345651933028392),(282,139103053660317),(283,5192928284428313656703392140247197),(284,69823399006939383589814312),(285,13209309965288424726560),(286,38386863039906499495460884),(289,3726481021159518445573),(290,30528513198035832360173588),(291,29319919527918515213860884),(292,38386973864496575793192992),(293,5152326320067807220812740979589255),(294,6493974569610130808872),(295,4685981958108659228713),(297,15385039471619370033193),(298,4685981954811735031833),(302,1153061706769203362),(308,97318524297256),(309,123155772538913),(310,279255616047022100),(311,97318390079528),(312,132503030833192),(313,421971238626584755520611908643265645445126),(314,132503030603816),(315,11807303344999421419545),(317,30575955955424584973074270700825952302),(319,77380144799410672119767247),(320,954848893110493205),(321,8855121764102300934165),(322,140200551743650),(323,2010873621685275455393855506946695591455276612092179062802),(324,1860043276523454502),(326,6896281739663130883595460829044756),(327,42041703677372371923160072554690289704),(328,136901614051368),(329,279806488733480985624857493553),(330,101717106819096),(333,11363577188362450542621),(334,2576145826152975325735736842821657),(337,2031829),(338,1148536666665304217),(339,9445818456959444689053),(340,15384998935372755279892),(341,1035897740867534915),(342,855784544783220776),(343,13577375657532226019369),(344,262470492037476332793393225774),(345,2576145826757548943048334918565950),(346,101717107744808),(347,136901614297128),(349,968374535466770472),(350,38387453520365542569320489),(351,4685981958108659228710),(352,3800277004653611393031),(353,508967237542461457),(355,3800484193329771479060),(356,968374535467360296),(357,136353871487030),(362,1139514621251829917),(363,1416251143855339039541537539250631691576025108),(370,136904298946775),(371,11437553313092724973575),(373,1000352269719136422296327389216),(374,5192928284427464971358665824288925),(376,1416251145350781401837232499639311344102285332),(378,140203236507823),(379,76774980719648480066453646),(390,1261054628464893969),(391,130868175544350745624223752),(392,1148557009375518910),(393,1135044007710490648),(394,65289927183388373549121576),(397,154488967905297),(400,39881383598817348051967330852317307016),(401,4685720721840937345044),(402,102763675765575525170003988),(403,1148557009375445055),(405,8052958443916356020440079561826310),(407,945894396844847822923050573907),(408,520010946504559467480336860186940514410516),(411,16980508784),(412,123155504037921),(414,68010268414839232853581966),(415,38387896287281850947977286),(418,631425893449107672498221351069),(420,1387155418165714973),(422,1612350795918499919),(424,140204444410009),(428,7674624743720103247912),(430,15053020595190753755202),(432,9798992004),(433,15237582624166085378086),(434,2271793298505211346592743012057097),(435,12101573075742717452295),(437,123314344747336099095494722),(438,500914421542397684542554080826645390147628),(440,8486475169634144428180),(441,1148557009375387831),(443,8191286718313780134033),(444,123709488275639),(453,13209345994085242626116),(454,77078356169959121633337548),(459,4685743240939995267092),(461,136905372803112),(464,508960090381336593),(465,15976740411110202925088),(466,140202162569369),(467,1148531717184946326),(468,5699991000398908616757949638287385),(480,118761685901447),(481,6715317451105015078933),(482,132506789388328),(484,132506789404712),(487,968374536339922984),(489,1002834193910409017964586123268),(504,8486204891529061244949),(509,9445818464106941358256),(526,1396198906136027189),(528,51177853966212741009640274432440303622),(531,56494339993990114379708428226505752596),(541,1585320400316006429),(544,29319845686869884097708052),(546,10330320810210863775751),(562,4685981931720245878804),(565,51177570012478289886240828373113929734),(566,2287643989510319243286),(576,136903896260761),(581,4021840609816753848364),(593,9335137992517187502225),(594,28320028682343657189770624113516424199377566875652),(599,16913473620),(604,9335137992516717224081),(606,76775645023129110087844006),(616,108205871442498523329519714),(620,76472675441733133644497041),(630,11437553313092724973609),(641,202326246514785),(643,63473212927221098099327446318045315116),(649,1639371844329504812),(654,1148557008704381135),(671,314470321470415540720478142508),(672,1823994134176776196),(676,1148557009375387855),(678,1148557008301646014),(679,14093884491596093481054),(697,1333091880732508185),(698,1261023840260243476),(699,136904230862944),(706,107),(716,1612349146651058246),(720,16980574308),(731,8620303889249988219704705376944194),(733,10330559516384881221654),(752,123622995615119366364069913),(756,16711843924),(760,33853944744784538091667500),(761,14499618272979467206722),(764,3481897),(765,1391667815899611156),(769,1603340847884836949),(770,1035947775090065607),(775,14093884491595690663998),(776,3481873),(778,2629943),(779,3252503),(781,3350807),(784,3449113),(786,3514649),(787,3547417),(789,56497869158019043824780075127055523860),(791,3514653),(792,3547421),(795,14942340130748496445506),(798,3350821),(807,3547433),(809,1783483730447679532),(810,163),(811,1842030525603495980),(812,14647097636781151133702),(816,119989688008876135176118293),(820,3547445),(826,3547447),(827,51177427936563469212387987540404125700),(833,3547457),(834,136354073264332),(840,3481929),(843,4169459609947844509728),(847,9445746394417134674080),(849,1720444882952609847),(851,18777495539305540421248370225539375108),(854,1013430327178879126),(856,1441214007192264721),(858,9150233641032712658964),(863,7047444454062500708488),(864,123709488152729),(866,10330559516385485201430),(872,3514721),(873,12544240884268098887705),(878,3481957),(879,69521204589642911155667092),(881,7637744768020833730696),(887,14094708658021262041135),(892,1265562078530797588),(897,3481969),(898,27808430103891370167140360),(901,10920936392636995239961),(902,3579082725450399875080),(903,118207567093831),(904,140754602934335),(905,15384967400829514850324),(907,31133566403653505653219348),(908,14647012062339038109700),(909,1720444883154198590),(910,1589824000480419869),(911,2072676),(918,88520953921552),(951,15089819494550180372486),(962,1477224662806241285),(977,136349240836228),(979,25994340335139282386731012),(980,1787965337627672585),(981,1121515609998917656),(989,1441214007192395808),(1014,163420175329391131706479656964),(1023,108210298300759652438523911),(1025,1531277205324841037),(1029,34156213174253781957345348),(1031,11363577188362450542617),(1032,1585336894333091919),(1035,3383607),(1036,2547993),(1037,25691961310803128658108438),(1039,11806488217656794357777),(1040,14093884496544566927422),(1042,13023973324872827199510),(1043,13023838211936069525533),(1048,3383679),(1053,1612349146651205702),(1054,9445746394417134698656),(1060,3137889),(1061,38387453493361538668937248),(1064,262463237744553761984097697801),(1066,140200082071702),(1067,3416405),(1068,29319919527918515348176916),(1073,101167351906367),(1078,8191061518541202309262),(1082,16980574292),(1083,2072660),(1084,262470492037476332793191841836),(1087,139102919516317),(1088,140202162692249),(1089,3416373),(1091,9445872508949925167261),(1092,18135842874288826065534996),(1093,2793781),(1098,29319845709414273399390228),(1100,3514709),(1103,3383655),(1104,118208037290131),(1113,1396185707164614694),(1121,3449161),(1123,3579082725450534092808),(1124,3579091732649788833800),(1126,38387896201690914952200230),(1131,16711352344),(1135,1441221703438303264),(1137,1396149973036736550),(1144,1396185707164639270),(1145,12544222866021097578525),(1146,77380144799408473029337248),(1149,2287666510258040471572),(1150,1585329197751697440),(1151,1585329197751697433),(1154,7969822190145161576581),(1157,8855473099851636269140),(1160,1950076232515354632),(1161,120411020517526),(1162,1477224662940590105),(1163,1531279404817883156),(1164,1531279404817883218),(1168,9408839379524223475862),(1171,1531305793096949828),(1175,8117414171977224265868),(1177,14610298737421724516418),(1179,4169401060404446363656),(1180,34155881083315910609518624),(1182,1477236208819634246),(1183,3984951637365066612804),(1185,141303955308656),(1190,11363577184513824161817),(1196,29319845686869884097691656),(1197,1261030437799796758),(1198,1720444882952634419),(1199,193520556802065),(1206,228702579818528),(1211,34155733486812333420478472),(1213,4868332964280174423327107244474504),(1215,4685968442362444513312),(1217,1612349146651205670),(1219,7748766889280406320438368174661726),(1223,138553766617157),(1230,136354408882380),(1231,13208440776058035019846),(1234,1148557009375576286),(1237,136353871487108),(1239,1720444882952527919),(1240,140754602934455),(1241,10293760624173689438274),(1247,138553432137854),(1248,1603340847884836932),(1260,2287666498711490576404),(1261,1139547059999326365),(1268,122408425186410819356295234),(1269,119688342092277903713206338),(1271,140202162454711),(1273,29319919473846178935898120),(1276,136349105725449),(1278,1860091657988292718),(1285,140204713058479),(1290,1396172513025081391),(1299,15101255833),(1302,1002765588071216758497387053122),(1303,1035946675980648582),(1304,972878684850626695),(1305,1612350795918622799),(1307,34156213124709237045723168),(1308,30528956027997586645581844),(1313,14093884491595489370191),(1318,27808430103891370167156756),(1329,1950091627557437460),(1330,67),(1331,118761685901462),(1333,227799103071384259407772860436),(1337,233650919079944),(1338,314473646385444449263001780294),(1341,127008492937351),(1346,1396185707164639254),(1347,999917328668999815),(1351,1657386792661942313),(1355,1441205211233746973),(1356,7969961801733610045576),(1366,7969822186296669437985),(1370,66498483964537087903039633),(1372,119311306506264),(1402,88520954478620),(1404,1657386790648406055),(1405,7464206541841843005539712053641282),(1410,1116979029519540358),(1413,25691961333321128002977817),(1432,1387155418031472669),(1449,1842030525804879918),(1451,2576128492272046993798198600974340),(1457,122060220711095),(1467,14093884496543895789647),(1468,15385039467769401614361),(1472,210015244632123),(1476,1441214007326769193),(1479,262474118076930293647676858374),(1481,314468810091802611547632033836),(1485,479138676391014217953052519052876662013984),(1514,1387137825308483604),(1515,139098422280216),(1518,7305658333200229924999),(1521,139104327958628),(1523,139103254118496),(1524,9408979015306290380975),(1525,180326282944580),(1531,1819512527668027438),(1532,9335137996365947764900),(1536,6494042131851214160008),(1551,32039855016569794759639046),(1565,52),(1572,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x83c1128a7b1609 0xbd449083a705aa 0x12240c380f9023a 0x1fe43aa801105b2) (w 0x1954218802f0b0e 0xa4c29686968023 0xbe53285850f1e 0xa4c43c85350d2d)) (q (w 0x1e4c000802e8407 0x954136820308ca 0x1e3a017c18114ca 0xb8407e87930002) (w 0x29940618181005e 0x9e0c38026805f 0x1d12102c0f300d6 0x1194101415f82be))) (q (q (w 0x18dc103817104da 0xeec21b8433013a 0xb3c531872882e3 0x124413c82f10d46) (w 0x215c34880368407 0x31c33686710ce6 0xde0b882030126 0xdc0afc15f0f25)) (q (w 0x10cc21b802f14ca 0xb840af403787d6 0x442c2802f006e 0x4614784370866) (w 0xbe2f088191429 0x118c4f4836b17ee 0x30c0c080e7000e 0xb8413c84370866)))) (q (q (q (w 0x460088336806f 0x4642dd80c10e31 0x1bfc313866910ae 0xbe432985610e12) (w 0xb7c0c080c305a2 0x91424540c185b6 0x156c08c801f003a 0x1c0c31285410432)) (q (w 0x199433380db01be 0x30440781f50246 0xb7c0c080c304f2 0x1b4013401d85b6) (w 0x19a4109401f8522 0x6240cf40c18d06 0x1854049415f809e 0x27ca0b8c2e10606))) (q (q (w 0x194c4f483ad0f52 0xb440c08bf710f2 0x188c0e78a728407 0x307c2f086870f52) (w 0x10cc1b585f31266 0x118c12441cf886e 0x10cc01b8203039e 0x9b413c8b0b086e)) (q (w 0x206c06f80db0186 0x52a01bc18105c2 0x16e44bf87290462 0x37e17084630a76) (w 0x1e843f383eb006d 0xcc13940378b0e 0x1b5441288c90cea 0x212c039853f071e))))) (q (q (q (q (w 0x2fdc43c89e9075a 0xb44170826d16a6 0x215c0f6414b800e 0x95c183867b1106) (w 0xf5c035819f0e76 0x61c07580a30006 0x19c2001c75504f2 0xb9c019803b14e6)) (q (w 0xec43f80028077 0xe18e82e107d6 0xc14f821d0cd9 0xb8413c8557063a) (w 0x18f430d86f30e3e 0x52c06f836b0c6e 0x442c387a10fce 0xe01b8433086e))) (q (q (w 0x79c1d686d500e5 0xb3c1688b5310f2 0x6c24789ae8147 0x19d423686910e52) (w 0xb9c0e3803b0ce2 0x28c06f836b0ede 0xc1ee81710516 0x161c3d087e707d6)) (q (w 0xdc1708433086e 0x1b443f819e8007 0xee0ba81830e76 0x161c01b87550006) (w 0x39434240038022 0x1fe42e8854910fe 0x442c387930006 0x57c39d40038caa)))) (q (q (q (w 0x2fe201bc2270232 0x1f5418b81a5078a 0x30c5bc8713052e 0xeb403940a39106) (w 0x1b5410988790cae 0x189431388830d02 0xb7443f80370c3e 0x1ce06187a10fce)) (q (w 0x37e18180a30cf5 0x16436a82670401 0xeb432e89f3093a 0x2fdc43c820b13d2) (w 0x1cc13680df05a2 0x30c3d087e70aae 0x1a44065835480e7 0x188c194888310ae))) (q (q (w 0x42c01b83ff0c3e 0x1f9c21b8459091e 0x8a072c0c30f42 0x220c418822d12ba) (w 0x187c30e827100fe 0x30c08580370156 0xf240ec81df0d0a 0x77c342851b0caa)) (q (w 0x39c3ef83c903b2 0x8bc16a80c301ca 0x1fe403982e301be 0x1f9c3d08003025a) (w 0x10cc21b80110b0e 0x43c20f887f0caa 0x8e2c383db091a 0x1f9c11e846304f5)))))) (q (q (q (q (q (w 0x1f7a039c26d0f42 0xeb4425853f028e 0xb445fb887913d2 0x3fc3d087e700e6) (w 0xb24582407384da 0x1b4424e84590192 0xc1c33e86811186 0x61c39d83bd04ae)) (q (w 0x1cc03fc2bb0276 0xc09687f90576 0x10cc21b80110b0e 0xef400d40738caa) (w 0x19f409d88c30e76 0x1e843f38b530606 0xeb429b884a8037 0x1fc00d40ab88c6))) (q (q (w 0x1f7c055836b00e6 0x4b43fc82bb028e 0x161c3d087e70006 0x52200dc6550022) (w 0xf3c0eb8b0502b2 0x61c15682ef05aa 0x1d52039c65501fe 0xc01182950036)) (q (w 0xec3aa40038b0e 0x1884222401b8302 0x276413e867d01da 0xa011c8fb0606) (w 0xe00885870036 0xeac1de821b0e75 0xee0b880068023 0x161405589b30045)))) (q (q (q (w 0x1884065811880ff 0x19ec33e888310ae 0x7cc30b81850046 0x161421b84330342) (w 0x21da011c0c30776 0x2d8c3c440038006 0x1eac00f40cb85c2 0x60c0c087310e8e)) (q (w 0x59418a401f87d6 0x1da421c887681cb 0x1cb409b40038006 0x3f401140e781f2) (w 0xe2c380028047 0x33407c81870dbd 0xfac3aa8ab901d7 0x2c450836081db))) (q (q (w 0x3e40938a671226 0xfac3aa8ab9019a 0x33600187f68017 0x48a07ec2b713dd) (w 0x30c13c81f50356 0x1a5c353881a824f 0x49c16781d5003a 0x263c1218245035e)) (q (w 0xeec3f587a50fae 0x49e13c82c10186 0x2c2c0918a2d0039 0x48e06182790776) (w 0x194c38487a91221 0x206c12c80db06da 0xb3c0ea801d0d2e 0x49c25b812305a2))))) (q (q (q (q (w 0xeec3f587a50186 0x1d5c2088204803b 0x8c11441238626 0xfac0918181003a) (w 0x1f843f587a50206 0x10dc21987f30002 0xc066858b0f6e 0x8e07e87fa803b)) (q (w 0x144c1d6832d127d 0x90c38c86f11266 0x1e943eb898f0966 0x132207ec2790fd6) (w 0x9c428c81b7005a 0x3f4388881a805b 0xe6c2ab82cd005a 0x1edc00087e10302))) (q (q (w 0x150417540fd8422 0x285408c805706ca 0x36c40b86250cf6 0x222432f86671106) (w 0x97410880fd101e 0x1e5413c82c1137e 0x1e9406181810046 0x1fec00087e10fd6)) (q (w 0x162c3db84370866 0x8e32a85571286 0x8c18981bd0ead 0x8e1cd85571286) (w 0x1b6207ec2b710c5 0x1f5c30186e10746 0x17c443c81a3005a 0x2ac13682cd05a2)))) (q (q (q (w 0xadc08580fd00fe 0xe6c2ab83eb0f2a 0x43f087eb0f4a 0xb63db80c30302) (w 0xb441b5802f10f1 0xb8401d80ab04da 0x10dc061802d04f2 0x6042c587b70866)) (q (w 0x1f843f587a507d6 0x40a011c0230002 0x74011858b0246 0x3b2001c003019a) (w 0x17544d8400b8016 0x8e18786d4803b 0xa8c3da80430e3d 0xbe001802d8fee))) (q (q (w 0xd203fc8770fed 0x6b401e813f009e 0xbd201ac48d07d6 0xd438f40cd8912) (w 0xbc3aa87f707ba 0xd63f8800300fe 0xd4076c0a50e3d 0xd603f87f70006)) (q (w 0x4cc39d813b03d1 0x2c41f580130332 0x1fdc38f80f9030e 0xbc3aa800307ba) (w 0xbe03f84390ed2 0x1fc3fb80ed0005 0x55a017c035005e 0x1f8201ac4110572))))))) (q (q (q (q (q (q (w 0xbc076c0010b0e 0x48e0d4802e81fb 0x1cf40c980471531 0x104405880f30332) (w 0xd607f8034808f 0x161c0814127830e 0x4b611f81e48207 0x4fe334883100f9)) (q (w 0x12200ec4890039 0x1260d687170b06 0x70425b858703a1 0x11c024414b87b6) (w 0x161c2c487d7131e 0x48c1ed81030296 0xe001802f01fa 0xc6c186402f823e))) (q (q (w 0x205c20e8208808f 0x2bd401a404985c2 0x3f60a6824f0f16 0x21d2081c0430aed) (w 0x48e01787f7005e 0x1d54021c0430b41 0xc3425c873a8297 0xc741d4814d8eaa)) (q (w 0x1d542ef858f0faa 0xbc0a5812282af 0x12c165808082b3 0x188c31286110d02) (w 0xf8c2bd88208097 0x187c30e88571062 0x1c643d4831f0232 0x724136865301b6)))) (q (q (q (w 0x9e417084651036 0xcf41b040818186 0x92c04dc09b1356 0x83a0afc1970112) (w 0x5040a180d300ee 0x44c16a84d902b6 0x31240af800900f6 0x1de32a819710fe)) (q (w 0x14b4023873b08ee 0x16b43aa83db0fbe 0x10c409181570fe2 0xbc00187cb02b2) (w 0x62c23b809a81a7 0x18c1ac820e8137 0x1ec0ad81410286 0x21c04482d50012))) (q (q (w 0x62c0848c490136 0x12a04dc65510fe 0x5fc132830d077e 0x62c04d873b13f2) (w 0x34c025c7f108ee 0x1f2c218815702b2 0xbc3aa81230006 0x2204dc02f0fee)) (q (w 0x62c07885d9054e 0x10e02187f681a7 0x174c28e8be905d9 0x15423a83450a9a) (w 0x1fdc078c6550316 0x10c423a805501a6 0xbc3e5809b0ff2 0xa5407d40558006))))) (q (q (q (q (w 0xa5407f8905021e 0x289c02a409b821e 0x156001802f0f96 0x1ed2069c5a10fed) (w 0xc3e584070086 0x22021c02f0eaa 0x177c088816104fe 0x10c07dc7f70013)) (q (w 0xbc00187cb08ee 0x11dc07d40438862 0x10c401780030f96 0xc34251873a81f7) (w 0x1ed43fb80a30c3e 0xb4c02180fb080e 0x15423b87690eaa 0x10c401780030f96))) (q (q (w 0xde419187928087 0x1da43aa80bb02ee 0x12a462486b48147 0x19f4310830c81f7) (w 0x3ec0c8873b0d62 0x1c3c9810b0d5a 0x5dc16980a30f6a 0x11dc3b487550176)) (q (w 0x10c400187cb00aa 0x1e01780430fe2 0x2fac33b8a430bf5 0x97c12c803300ae) (w 0xc242ba81190c6e 0x187c3468721040e 0xb4c18e8b790cf6 0x10f43fb871f0176)))) (q (q (q (w 0x1c20387b5086a 0x1d540bb87a10fce 0xc3e580550ed2 0x1e01780430fe2) (w 0xb6438f8b7912d9 0xb4c2c8854d0f6a 0x5dc00387f90fee 0x1da400187cb0eaa)) (q (w 0x3da003c02f00aa 0x11dc004404384a2 0x289c0034009881e 0xe001802f0f96) (w 0x1c2a003c8810f69 0x9a4600402f834e 0x70c281802e80ab 0x28e18f8784805f))) (q (q (w 0x256207bc3bb1471 0x3ee39d89f9077a 0x15c2a0812b020d 0x30408c80ef01b6) (w 0x1a0c1dd81810882 0x30647f86d50c4e 0x8cc16280a710a1 0x53c18484410232)) (q (w 0xb4c05d8a9704ee 0x160c09040ef8302 0x245c08c80330152 0x30c44a85bb07c2) (w 0x19a442b82a30f6a 0x23fc36a86cb0c4e 0x1fc40c080030776 0x542054c7550f96)))))) (q (q (q (q (q (w 0x199c317814f017a 0xa8c3da80410692 0x2ec16981810006 0x2e4a020c7550ed2) (w 0x9dc54b84990876 0x189c44186810daa 0xb4c0c0861f0c4a 0x9f40538a6a817b)) (q (w 0x46401980570f4e 0xb4c0c080bd0aea 0x116419340a78176 0x29c24c80df0ff2) (w 0x1e843f3800307d6 0x1fdc16988270302 0x1da402082a30f6a 0x10605487cb0eaa))) (q (q (w 0x204411883b50561 0x1c6c18188df093e 0x20c434086d511e2 0x18743128627102e) (w 0xda053c2e10302 0x1f9c00180a710fe 0x1fdc06181810f42 0x221c1e68236806f)) (q (w 0x152443f86850a36 0x1fdc01b87f90ba2 0xa8c3da80c301f6 0x19543e581810006) (w 0x1c1418b811a806f 0x276c342804f00f6 0x244c0c480e1033e 0x30c07d87f70216)))) (q (q (q (w 0xc15187b5083e 0xdc3c987cb0302 0xde3aa80a90082 0xaa4002861f0b75) (w 0x1d52002c1790186 0x28a016c037005a 0x2d8a01bc31f028a 0x19541074041808a)) (q (w 0x29e32a82d48147 0x7e2054c65503b9 0x195426c40df8caa 0x3ee32a828481c3) (w 0xf4a083c65504b9 0x97c12c86771116 0xaa433d82070612 0x44e2c787f68223))) (q (q (w 0x1c1402880570221 0x1f9c0018877063a 0x1d5405d81770f42 0x46e3ea876905a6) (w 0x19a4028846b05fd 0x2de435787050cf6 0x21dc16c86d3063a 0xc08d87f90a9a)) (q (w 0x5dc01687a10fce 0x1da416987550176 0x1fc408987f70faa 0x14b4023873a8237) (w 0x11dc02587df00ee 0xb408d84530eaa 0x1ed43f885ad07b6 0x3c43fc40478b22))))) (q (q (q (q (w 0x1fdc08d802d008e 0x1f7c11089c0808f 0x6943d4805f0c1a 0x54413a879304fa) (w 0x1641a48b31052e 0x1b7402789f900ae 0x1aac38286690c62 0x1e84369831d0d5e)) (q (w 0x1fc16987550176 0x1da40bb81130faa 0x532025c0470006 0x1ed4061831d0df2) (w 0xb43aa80030b22 0x12c08987d50fee 0x52c43a402d808e 0x54a016c7f7005a))) (q (q (w 0x5ca023c4ed01ea 0x209c3da40418082 0xc1f58ab9093e 0xb4c0be802d021e) (w 0x12433c80b68097 0xb415a879300af 0xb4c02b405985a6 0x784364849e80af)) (q (w 0x12c02c80570f26 0x5f4016800301f2 0xb2025c7df0776 0x209c24f4059800e) (w 0x5f4001805900bf 0x1fc43e583bb05a6 0x1fc43e5804b0ff2 0x5f400180ad0ed2)))) (q (q (q (w 0x1fc41dd876905a6 0xec03f404b8f96 0x166169817d07d6 0x1643fc805f000d) (w 0xb4c0be802d0006 0x1f2c3f883bb0ed2 0x1660a38792800f 0x1e025802d000e)) (q (w 0x16543c981950fa9 0x1b4424d845901ae 0xc2402f86810f6a 0xc1dd800704c6) (w 0xb4c0be87f1005a 0xb2003c7cb0ed2 0x1e003804b944e 0x1ffc269832d01d1))) (q (q (w 0x23cc18f83190afe 0x1b94333889907ce 0x9e4154829b0cda 0x2943ea4077818a) (w 0x13240db810680ff 0x2dc3fc85d10a2e 0xc5c16982a90cf6 0x245c3ea83c507ce)) (q (w 0xc1a486671132 0x1da415187b5018a 0x70c03b40ad800e 0xa8c3da87f7015a) (w 0x1da416987e70006 0x3740c788f480ef 0x103c00385df0012 0x1dc3e587f7005a)))))))) (q (q (q (q (q (q (q (w 0x2e6c4e040098fbe 0x35436e86cb076a 0x6bc3558857112a 0x1de1638917063a) (w 0x1264408867b02d9 0xb4c41382a900be 0x1f5202fc0c502fa 0x155c3d0858f00ee)) (q (w 0x2b63fc87b50fbe 0x1ed4062817d0fee 0xdec06886848177 0x28604c80a1008a) (w 0x243c983730175 0xa8c3e58003000e 0x21da004c7f70ed2 0xee1f587f90076))) (q (q (w 0xe3416c804307f5 0x16442a183110f6a 0xb4c003803b0ba2 0x1da43e5817d0012) (w 0xb41e480590fee 0x1fa003c009000e 0x16443da858f018a 0x12c3fb80070ed2)) (q (w 0x1014022886c800f 0x1e8a004c0f90282 0x27c03a839917ba 0xbdc04181410d7e) (w 0x121c044837702de 0x37a021c0f9030e 0x1ec02a80a7125e 0x1b402189db0d0a)))) (q (q (q (w 0x1fdc0dd873b10fe 0x1e4c17082bf0742 0x1c0c387f90006 0x1ac0a44043805a) (w 0x26745438009160a 0xba411580df13b6 0x61c07c82ad05de 0x10c3fb802d000e)) (q (w 0x17943e587df0fe2 0x24cc04882868087 0xd9c3da832b08ba 0xc2058811092a) (w 0xeec01687e70f42 0x1c24341824f0f26 0x1c0446186ff10ae 0x11615787070da2))) (q (q (w 0x10426884590a9d 0x20c4022820905b2 0xabc3c986fd113e 0x61c07c8043049e) (w 0x1c01687f90a5a 0x10e3e587f10fbe 0x1f9c05883251609 0x2c140b480a8808b)) (q (w 0x1b8c12680a10132 0xe8439d807904de 0xb6407d800900d6 0x61c08e80f90912) (w 0x1fc4003802d0006 0x34a004c7cb0086 0x4e1f5802d0026 0x1cec0998a311609))))) (q (q (q (q (w 0xb6417983a103d2 0xc0c3811d01f2 0x1fc40098007005a 0x263e580430012) (w 0x4e5bb88491021 0x23c405580930519 0x121c064404385c2 0x1cc05689db0162)) (q (w 0x215c46180430f26 0x1b5436586cd0cea 0x6c43f8011093e 0x1f7c3f3800307d6) (w 0x61c20587b50ff2 0x1663fb802d000e 0x11644ce83690a0d 0x33c051808702de))) (q (q (w 0x96c0d280af0282 0x7c40f787a304a2 0x1cec027806100ce 0x1144af871b025e) (w 0x215c2fc86d10e52 0x19cc33a85370a72 0x22cc15e866d0ce2 0x70c13c82e103d2)) (q (w 0x3e400381870532 0xc3d087e70ff2 0xc3c1114045805a 0x1b543658333065a) (w 0x9840c1895f118e 0x1e4a027c05b077a 0x1c01680450276 0xc3f3804f0e76)))) (q (q (q (w 0x1ed402c80458fee 0x1663ef802d0816 0x1c016810f0015 0x19d442b80428017) (w 0x4424f86d50d96 0x1e4c3fb801b10fe 0x2c3da81870136 0xb43f3800307d6)) (q (w 0x3ac016400b800e 0x1143da4043800e 0x1fe402c800b0086 0x37c342400b8fbe) (w 0x15242e8887f1416 0x3e424489210fee 0xb40058007030e 0x2602587cb0012))) (q (q (w 0x134046808b0979 0x4a4582834103b6 0x29c0aa80a28017 0x6d4190404380aa) (w 0x15402180a704de 0x2ad4342404380ea 0x121c0924045846a 0x1e8c0a080450676)) (q (w 0xe8439d81090086 0x524097879305c2 0x11643f87f10f96 0x1cec3c982e10741) (w 0xc032806d0472 0x112026c009005a 0x1c0c380090016 0x1fe40268003005a)))))) (q (q (q (q (q (w 0x2e3fb87cb0fe2 0xb841d081090e75 0x26c0988793160a 0x1fe40058187009a) (w 0x24003802d0006 0xe92005c7cb0fe2 0xb2022cb050682 0x8d2026c007030e)) (q (w 0xd641378099073e 0x2484051807901c2 0xe9c22b822480ab 0x1b402a405982c6) (w 0x16416c83a10e76 0x122449080a70146 0x1c0168003019a 0x1143f887cb0012))) (q (q (w 0xb40058009000e 0xb407c87f7009a 0x1bbc01c8b8e8017 0x20c41838a851166) (w 0x1b5436486830cea 0xb441678011093e 0x1fdc00d803b10fe 0x1f9c00187f905c2)) (q (w 0x1e4c13c84cb000e 0x1e0168009028e 0x150c24489a50fed 0x2400587cb000e) (w 0x24c09c88e2800f 0x1b54365867510ae 0x261dd809d093e 0xc6443c89e905ad)))) (q (q (q (w 0xf9c1678bf707aa 0x220c5ea82a907c2 0x94c01e400b90ae 0x1f2c003800307d6) (w 0x1fdc2c887b50e3e 0x11742db40078096 0xc7418c86cf08c6 0x18c407740118362)) (q (w 0x1b5405e86830cd2 0x1ecc3af88ff0776 0x6e3a387990f62 0xf8431581851485) (w 0x14b45198afa805b 0x15fc1ea802d0e9e 0x20c438183e10b0a 0x1a0c3138857113e))) (q (q (w 0x1b5436586c90d9e 0xaac44a849f0632 0xb4c002402d8776 0x1d4c3cf87e50ece) (w 0x1407b802c800b 0x442002c2810036 0x15d408c80330032 0x1d8c16982a90c3e)) (q (w 0x1e6c3e387ad0f92 0x9ac14080050e96 0x1db438e8104800b 0x9ac00287cf0f72) (w 0x7340658362800b 0x261c0fd84590652 0x20c415b8b810216 0x1e2412c825f113e))))) (q (q (q (q (w 0xa741dd8a370d92 0x242c3d9801f11fe 0x1d1c3d787990f62 0x1c20480010006) (w 0x60451c802c8033 0x1fb200dc3bb0186 0x99419980c70172 0x28dc49c88950e1a)) (q (w 0x195a00fc31d0776 0xd744c18b8115f2 0x117444f88310e06 0x91c35286ab08c6) (w 0xc7429683bb122e 0x4544f581ea805b 0x19d432c876f0e52 0xb8415f80930396))) (q (q (w 0xc402183608067 0x4c08080e900c6 0x7ea009c40d0af6 0x25c35289eb0cc2) (w 0xadc08580131232 0x2c406380330e8a 0x7c0ba8339005a 0x12cc059880b0a1e)) (q (w 0x1d3c2968bd7063a 0xeec155801b0ea2 0x4e206800107d6 0xa0c0c0807717c5) (w 0x4c3a987dd0f3e 0x1c00080030032 0x662068be68027 0x2cc040823b0399)))) (q (q (q (w 0x7e296883b1306 0x108410685a51041 0x5ec199801f00fa 0x1b740ae883b0716) (w 0x19a444f88310d22 0x1abc35286ab0d06 0x6418e84b307ce 0x1f143e480c30a5a)) (q (w 0x1d2c3cd87c70f5a 0x400183eb0026 0x4e003840d0812 0xc641f0834d03f9) (w 0x22543138857113e 0xeec36a86cb0d92 0x1ee447f80c30302 0x1f8c3e787ef0fea))) (q (q (w 0xfac00280130eb2 0x103420480010006 0x6c3ab4005800e 0xc3f987b70002) (w 0x1f3400280070812 0x1fec0028007081a 0x66c3d74005800a 0xbc3d340138002)) (q (w 0x189c327870312b6 0x1b5436783330cea 0x2d402e88fd126e 0x1ebc0098181017e) (w 0x1d1c3d980010f32 0xfac204801b0027 0x4444a40198002 0x3a2008c3bb093e))))))) (q (q (q (q (q (q (w 0xbec30783670632 0x230c01083e707c2 0x193c42b82a91062 0x1c2437f86fd0e02) (w 0x443a88263055e 0x4c000874f0a5a 0x4600083bb0556 0x125422c845d00a5)) (q (w 0x42c46186d11022 0xabc3a287010e0e 0x2e43a883bb049e 0xfac20480130022) (w 0x4600080190e9e 0x125c1eb833316ad 0x1a4436a83e1122a 0x187c311862710ae))) (q (q (w 0x17438281190632 0x15fc0e24019806e 0x215c44f83e1011e 0xd1c30f861d075a) (w 0x17438281190032 0x1e7c3f282830302 0x4c00887530fba 0x46000840907d6)) (q (w 0x15cc5ea815d0279 0x193c33488570d8a 0x2a3c38486ff0c4e 0x1f1c3cd803704c6) (w 0x14b420487ad0186 0x4e000840d0f8a 0x215c44f859907c1 0x4641a3861f0c3a)))) (q (q (q (w 0x15fc53a40198e0a 0xf9c1f083470af6 0x16944fe401f8a5a 0x109c10680410d4a) (w 0x1a92010c3eb08b2 0x8400f86af027e 0x5d4127878b0216 0x4c1db83af0032)) (q (w 0x17406187c70f36 0x14b420487ad0e96 0x103400887c50f92 0x30c0cd40118002) (w 0x1f8c3e787f50f72 0xc00280110eb2 0x1c20684090002 0xadc0608788800b))) (q (q (w 0x1e22008c7b10f32 0x110406c80c110aa 0x1ecc1dd87b10f32 0x460c087b30022) (w 0x160c31d81b31299 0x1c0c1f083d3042a 0x14433488570552 0xc7c36a86cb0d9e)) (q (w 0x23f44ac830b063a 0x44009c3bb112a 0x7e2c380068033 0x1400881810025) (w 0x1fcc00180070812 0x30c2f44005803e 0x160038409000a 0x14008c01f0ead))))) (q (q (q (q (w 0x16003840d021a 0x23fc0cd82630045 0x6044bb40138302 0x4c3d740218fba) (w 0x66c010401380ba 0x1fcc02e80130186 0x420485870eae 0x1d2c08187ac8027)) (q (w 0x102420680050026 0x1a002c0070006 0x6c25740138b16 0x7c3f980010ff6) (w 0x1a00dc0070006 0x2e040e640218b12 0x20c40248983133e 0x28dc3648259113e))) (q (q (w 0x8e29680b3093e 0x1b2424a870f1279 0xadc08581e10d16 0x143c01680330e8a) (w 0x4c3a3831d1016 0x843a684b30166 0x1d44532800507d6 0x1d4c3ac83bb0a5a)) (q (w 0x1c000801b0e9e 0x30c3db40138006 0xc2c581810032 0x1fcc00f8013000e) (w 0x235a008c011003e 0x140038011022e 0x36400b899e800b 0xb840fb82170652)))) (q (q (q (w 0x7c0b340118a5a 0x35a002c005000e 0x78a009c06901ca 0xc74013876507e2) (w 0x104400087af0fa2 0x39a00bc2910b12 0x14b417080570586 0x8c07c8aac8033)) (q (w 0x5c2c280190f1a 0x1ac14885890822 0x1f4200bc3bb01e6 0x215c44f88310662) (w 0x225436586c9063a 0x4d40ba80b1093e 0x5c07f85e9062a 0xa442c484110002))) (q (q (w 0x5e1dd80f300d6 0x9c038802b0ed9 0x5c3ec87b9063a 0x1ac2c480030776) (w 0x14148841101e6 0x2c403b4019800e 0x3e409b813502ea 0x1f743fa87b30fa6)) (q (w 0x400185910032 0xa442c48a650822 0x1c00280f300d6 0x1fcc00b87fa8033) (w 0x1400180190b16 0x443c54017800e 0x3cc03584110026 0x1f0c3e480010f8a)))))) (q (q (q (q (q (w 0xcfa008c7cf0b12 0x3a42bd8beb065a 0x1a940e5850f1232 0xafc0b582b30d16) (w 0x12cc13c82e10092 0x1a944934013863a 0x1e2c07f81e1026a 0x443d6831d0026)) (q (w 0x1f143e487c30f9e 0x400180170f8e 0xa442c48a650822 0x1c00280f300d6) (w 0x5d449c87b68023 0x3e415281370652 0x3cc03585890fae 0x1fcc14884110b0e))) (q (q (w 0x161c0b385871102 0x1400380030022 0x1ba008c007033a 0x2c1b482cf0916) (w 0x3c052839708ca 0x1b7c1b080b10782 0x1cdc07c848101c6 0xe843b280090e5a)) (q (w 0x1ebc02382e100be 0x41f587db0fc6 0xeec53280f30822 0x5f410f400984c6) (w 0xca414486c88017 0x11645ee849510b2 0x6344bd8083025a 0x2c41e08061010a)))) (q (q (q (w 0x2c3b686df002a 0x3e4027873f031a 0x161412781c30f72 0x420882990012) (w 0x1d92004c58b0776 0x3e000878f024e 0x2044401832b13d5 0x1b441978367092a)) (q (w 0x215c44f88311186 0x1bfc37e87010e0e 0xd2009c3bb055e 0x1db439f80158326) (w 0x3c02780130f2e 0x242c285e90016 0x299420883bb0b16 0x5d416c803e8013))) (q (q (w 0x78433c87bb1712 0x1e2c16980ff0572 0x1f3c07e824f0ec6 0x3cc20880090f8a) (w 0x1a7c30240098002 0x17740c786c1107a 0xb9400284110002 0x2e0038025000e)) (q (w 0x14008819d0011 0x2da004c003000e 0xc941b0400f85a6 0x3e436f80e30162) (w 0x1d9c2c881930f66 0x19e440f8739001e 0x19b440b853710ae 0xb843f988b3057a))))) (q (q (q (q (w 0x3cc20882790386 0x3e3f280010fba 0x13c3b3872d0069 0x43ee8a6500be) (w 0x3c3c881a90fca 0x2400587f50f92 0x4400380050006 0x1cf400a876a8013)) (q (w 0xd44004400b8f2a 0x1da002c007000a 0x1edc06187d70f4a 0x1fec0c0855701da) (w 0x47c2c4858b0b0e 0xc003800511ae 0x19d433484a48013 0x90c52686af01b6))) (q (q (w 0x1f5c3f5898f122e 0x60413c82c10186 0x7453287950f6e 0x42c4801f0fc2) (w 0x1c00280090b16 0x235c003811f0006 0x3409a4009800e 0x162c07c8027145e)) (q (w 0x1044000829100d6 0x15e4466400d81e6 0x100c22c832903fe 0x1f840e182790802) (w 0x161c3fd879505c2 0x3e400684110002 0x17c027800a801f 0x43f0858514ca)))) (q (q (q (w 0x161c3fd85e90532 0x47c006858b001e 0xdc2006c8810017 0x2c41f8800f8326) (w 0x1f4401480a50e6e 0x162400680010f5e 0x46208800b03a6 0x171c19482d903fd)) (q (w 0x1f5c2598489054a 0x74c2c485d50b0e 0x4600884110016 0x2c41e1800f0e5d) (w 0x43c680a50052 0x104400581d30b12 0x600680110bd2 0x2e20880ff037d))) (w 0x240058001023d 0x60018007000a 0x40dc4003812a 0xc3b0006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h62 h64 h79 h100 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569962 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1039,(R (R Z2219 u105 105) u123 123),Z3339⟩,⟨Z300,(R u57 Z1251 57),(R u79 Z2421 79),Z3618⟩,⟨(R u79 Z550 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3828⟩,⟨(R u32 Z796 32),(R u101 Z1941 101),(R u57 Z2927 57),Z4041⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1086 21),(R u37 Z2278 37),Z3434⟩,⟨Z405,(R (R Z1365 u28 28) u59 59),Z2467,Z3670⟩,⟨Z599,Z1729,Z2796,Z3882⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1995 101),Z3097,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),(R Z2354 u62 62),Z3501⟩,⟨Z474,(R u21 Z1449 21),(R (R Z2562 u52 52) u58 58),Z3749⟩,⟨(R u79 Z645 79),Z1811,Z2832,Z3918⟩,⟨Z944,Z2031,Z3247,(R Z4131 u62 62)⟩⟩,⟨⟨Z172,(R u32 Z1199 32),Z2388,Z3564⟩,⟨Z521,(R u32 Z1560 32),(R (R Z2642 u113 113) u123 123),Z3783⟩,⟨(R u79 Z751 79),(R u101 Z1894 101),(R (R Z2884 u52 52) u64 64),Z3951⟩,⟨Z982,(R (R Z2140 u44 44) u58 58),Z3307,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1046 21),Z2252,Z3353⟩,⟨(R u79 Z335 79),Z1296,(R u79 Z2427 79),Z3651⟩,⟨(R u79 Z556 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3832⟩,⟨(R u79 Z805 79),(R u37 Z1960 37),(R u122 (R u121 Z2974 121) 122),Z4054⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1110 85),(R u37 Z2291 37),Z3446⟩,⟨(R u1 Z421 1),(R Z1388 u89 89),Z2483,Z3710⟩,⟨Z606,Z1765,Z2804,Z3886⟩,⟨Z896,Z2009,(R Z3129 u62 62),Z4102⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),Z2362,Z3510⟩,⟨Z486,(R u85 Z1487 85),(R Z2590 u113 113),Z3758⟩,⟨Z651,(R u36 Z1822 36),Z2840,Z3930⟩,⟨Z954,Z2051,(R Z3261 u125 125),Z4137⟩⟩,⟨⟨Z179,Z1214,(R Z2404 u15 15),Z3570⟩,⟨(R Z533 u15 15),(R u79 Z1591 79),(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨(R u79 Z764 79),Z1905,Z2890,(R Z3958 u60 60)⟩,⟨Z989,(R Z2165 u105 105),Z3318,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1076,Z2259,Z3395⟩,⟨Z358,(R (R Z1311 u28 28) u58 58),Z2439,Z3656⟩,⟨(R Z587 u44 44),(R u37 (R u1 Z1678 1) 37),Z2766,Z3861⟩,⟨(R u79 Z812 79),(R u37 Z1971 37),(R u122 (R u121 Z2978 121) 122),Z4061⟩⟩,⟨⟨Z88,(R u21 Z1130 21),Z2329,Z3458⟩,⟨Z459,(R (R Z1393 u89 89) u123 123),Z2487,Z3716⟩,⟨Z613,(R u36 Z1774 36),Z2813,Z3907⟩,⟨Z903,Z2019,Z3231,Z4118⟩⟩,⟨⟨(R u36 Z150 36),Z1182,Z2370,Z3519⟩,⟨Z508,(R u32 Z1511 32),(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨Z697,(R (R u36 Z1840 36) u44 44),Z2854,Z3934⟩,⟨Z960,(R Z2058 u100 100),Z3292,Z4141⟩⟩,⟨⟨Z262,Z1221,(R u79 Z2412 79),Z3577⟩,⟨Z541,Z1597,Z2680,Z3813⟩,⟨(R u79 Z773 79),(R u37 Z1909 37),Z2907,(R Z4012 u60 60)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3323,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1080 21),(R Z2270 u100 100),Z3427⟩,⟨Z400,Z1341,(R (R Z2458 u44 44) u64 64),Z3663⟩,⟨(R (R Z591 u28 28) u44 44),(R u36 Z1723 36),Z2792,Z3872⟩,⟨Z821,(R u101 Z1985 101),(R u122 Z3090 122),Z4081⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),Z2342,Z3491⟩,⟨Z469,Z1430,Z2547,Z3722⟩,⟨Z617,Z1791,Z2824,Z3914⟩,⟨Z934,Z2025,(R (R Z3236 u59 59) u64 64),Z4123⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1191 32),Z2382,Z3540⟩,⟨Z512,Z1553,Z2627,Z3775⟩,⟨Z720,(R u37 Z1873 37),Z2862,Z3939⟩,⟨Z971,(R u57 Z2080 57),Z3298,Z4147⟩⟩,⟨⟨Z287,(R u57 Z1239 57),Z2416,Z3614⟩,⟨(R u79 Z545 79),(R u32 Z1608 32),Z2691,Z3823⟩,⟨Z790,(R u37 Z1915 37),(R u57 Z2923 57),Z4023⟩,⟨Z1035,Z2205,Z3331,(R Z4166 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1040,(R (R Z2220 u105 105) u123 123),Z3341⟩,⟨(R (R Z322 u5 5) u15 15),Z1288,(R u79 Z2424 79),Z3619⟩,⟨(R u79 Z551 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3829⟩,⟨(R u32 Z797 32),Z1957,(R u57 Z2928 57),Z4046⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1103 85),(R u37 Z2284 37),Z3436⟩,⟨Z406,(R (R Z1366 u28 28) u59 59),Z2473,Z3680⟩,⟨Z600,Z1732,Z2797,Z3883⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1996 101),(R Z3103 u123 123),(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),Z2356,Z3505⟩,⟨Z475,(R u21 Z1456 21),(R (R Z2563 u52 52) u58 58),Z3752⟩,⟨(R u79 Z647 79),(R Z1813 u100 100),Z2837,Z3923⟩,⟨Z945,Z2045,(R (R Z3258 u123 123) u125 125),Z4133⟩⟩,⟨⟨Z173,(R u32 Z1200 32),Z2390,Z3566⟩,⟨Z522,(R u32 Z1562 32),(R Z2643 u113 113),Z3784⟩,⟨(R u79 Z754 79),(R u101 Z1895 101),(R (R Z2885 u52 52) u64 64),Z3952⟩,⟨Z983,(R (R Z2141 u44 44) u58 58),(R Z3314 u96 96),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 (R Z1059 u5 5) 21),Z2253,Z3372⟩,⟨(R u79 Z343 79),Z1305,(R u79 Z2428 79),Z3652⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3833⟩,⟨(R u79 Z807 79),(R u37 Z1961 37),(R u122 (R u121 Z2975 121) 122),Z4056⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),(R u101 Z2311 101),Z3449⟩,⟨Z429,(R (R Z1389 u89 89) u123 123),Z2484,Z3712⟩,⟨Z607,(R u36 Z1770 36),Z2806,Z3895⟩,⟨Z897,Z2011,(R Z3208 u125 125),Z4114⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),Z2365,Z3512⟩,⟨Z496,(R (R Z1496 u89 89) u125 125),Z2594,Z3759⟩,⟨Z654,(R u36 Z1825 36),Z2841,Z3931⟩,⟨Z956,Z2052,(R Z3262 u123 123),(R Z4138 u60 60)⟩⟩,⟨⟨Z181,Z1215,(R Z2406 u15 15),Z3572⟩,⟨(R Z534 u15 15),Z1592,Z2675,Z3791⟩,⟨(R u79 Z765 79),(R u37 Z1906 37),Z2894,(R Z3959 u62 62)⟩,⟨(R Z1010 u28 28),Z2170,Z3319,(R Z4158 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1077 21),Z2261,Z3403⟩,⟨Z372,(R (R Z1312 u28 28) u58 58),Z2444,Z3658⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R Z2777 u62 62),Z3866⟩,⟨Z814,(R u37 Z1972 37),(R u122 (R u121 Z2979 121) 122),(R Z4062 u60 60)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1131 21),Z2330,Z3469⟩,⟨Z460,Z1424,(R u57 Z2490 57),Z3718⟩,⟨Z614,(R u36 Z1775 36),Z2814,Z3908⟩,⟨Z906,Z2020,(R (R Z3232 u59 59) u64 64),Z4120⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1187 32),Z2371,Z3521⟩,⟨Z509,(R u32 Z1512 32),(R (R Z2618 u52 52) u59 59),Z3763⟩,⟨Z705,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2855,Z3936⟩,⟨Z962,(R u57 Z2067 57),Z3293,Z4144⟩⟩,⟨⟨(R Z270 u5 5),Z1224,Z2413,Z3578⟩,⟨Z542,(R u79 Z1598 79),Z2682,Z3816⟩,⟨(R u79 Z775 79),(R u37 Z1910 37),Z2908,(R Z4013 u62 62)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2194 u44 44) u59 59),Z3325,(R Z4163 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1081 21),(R Z2271 u100 100),Z3430⟩,⟨Z401,Z1358,(R Z2459 u64 64),Z3665⟩,⟨Z593,(R u36 Z1725 36),Z2793,Z3875⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),(R u122 Z3091 122),Z4085⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),Z2344,Z3495⟩,⟨Z471,Z1440,Z2548,Z3724⟩,⟨Z618,Z1808,Z2826,(R Z3915 u60 60)⟩,⟨Z936,(R u36 Z2028 36),(R Z3237 u59 59),Z4124⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1193 32),Z2383,Z3543⟩,⟨Z515,(R u32 Z1554 32),Z2630,Z3776⟩,⟨Z721,(R u37 Z1879 37),(R (R Z2880 u52 52) u64 64),Z3944⟩,⟨Z972,Z2117,Z3301,Z4148⟩⟩,⟨⟨Z288,(R u57 Z1242 57),(R u79 Z2417 79),Z3615⟩,⟨Z546,(R u32 Z1609 32),(R Z2694 u100 100),Z3825⟩,⟨(R u32 Z791 32),(R u101 Z1933 101),(R u57 Z2924 57),Z4024⟩,⟨Z1036,Z2214,Z3333,(R Z4167 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1041,(R (R Z2222 u105 105) u123 123),Z3351⟩,⟨(R u79 Z331 79),Z1293,Z2425,Z3620⟩,⟨Z554,(R (R u32 Z1630 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3830⟩,⟨(R Z799 u15 15),Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1106 85),(R u37 Z2285 37),Z3437⟩,⟨(R u1 Z408 1),Z1372,Z2478,Z3707⟩,⟨Z601,Z1756,Z2799,Z3884⟩,⟨Z883,(R u101 Z1997 101),(R u57 Z3117 57),(R Z4099 u62 62)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2358,Z3508⟩,⟨Z478,(R u21 Z1461 21),(R (R Z2565 u52 52) u58 58),Z3756⟩,⟨(R u79 Z648 79),(R Z1814 u100 100),Z2838,Z3924⟩,⟨Z946,Z2046,(R (R Z3259 u123 123) u125 125),Z4134⟩⟩,⟨⟨Z175,(R u32 Z1202 32),Z2394,Z3568⟩,⟨Z528,Z1566,(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨(R u79 Z760 79),(R u101 Z1898 101),Z2886,Z3954⟩,⟨Z984,(R Z2142 u58 58),(R Z3315 u96 96),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1060 85),Z2255,Z3375⟩,⟨(R u79 Z344 79),(R Z1309 u28 28),Z2435,Z3653⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),Z2753,Z3835⟩,⟨(R u79 Z808 79),(R u37 Z1969 37),(R u122 (R u121 Z2976 121) 122),Z4057⟩⟩,⟨⟨(R u65 Z68 65),Z1128,(R u101 Z2317 101),Z3454⟩,⟨(R u65 Z434 65),(R (R Z1390 u89 89) u123 123),Z2485,Z3713⟩,⟨Z611,(R u36 Z1771 36),Z2811,Z3896⟩,⟨Z898,(R u36 Z2016 36),Z3211,Z4115⟩⟩,⟨⟨Z139,(R u85 Z1171 85),Z2366,Z3514⟩,⟨Z498,Z1500,Z2613,Z3760⟩,⟨Z671,(R u36 Z1831 36),Z2849,Z3932⟩,⟨Z957,Z2053,(R (R Z3263 u123 123) u125 125),(R Z4139 u62 62)⟩⟩,⟨⟨Z184,Z1218,(R Z2408 u15 15),Z3574⟩,⟨(R Z538 u15 15),(R u79 Z1595 79),Z2677,Z3792⟩,⟨(R u79 Z771 79),(R u37 Z1907 37),Z2897,Z3960⟩,⟨(R (R Z1011 u28 28) u52 52),Z2188,Z3321,(R Z4159 u62 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1078 21),Z2265,Z3424⟩,⟨Z378,(R Z1313 u58 58),(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R Z2778 u62 62),Z3868⟩,⟨Z816,(R u37 Z1974 37),(R u122 (R u121 Z2980 121) 122),(R Z4063 u62 62)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1133 21),Z2336,Z3471⟩,⟨Z462,Z1428,Z2511,Z3719⟩,⟨Z615,Z1782,Z2815,Z3909⟩,⟨Z921,(R u36 Z2022 36),(R (R Z3233 u59 59) u64 64),(R Z4121 u60 60)⟩⟩,⟨⟨Z152,Z1189,Z2373,Z3524⟩,⟨Z510,Z1536,(R (R Z2619 u52 52) u59 59),Z3764⟩,⟨Z718,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2856,(R Z3937 u60 60)⟩,⟨Z967,(R u57 Z2070 57),Z3295,(R Z4145 u60 60)⟩⟩,⟨⟨Z284,Z1227,Z2414,Z3579⟩,⟨(R u79 Z543 79),(R u79 Z1599 79),Z2686,Z3817⟩,⟨Z777,(R u37 Z1912 37),Z2909,(R Z4014 u62 62)⟩,⟨Z1020,(R (R Z2195 u44 44) u59 59),Z3327,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1083 21),(R Z2273 u100 100),Z3432⟩,⟨Z403,(R (R Z1363 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3666⟩,⟨Z594,(R u36 Z1726 36),Z2794,Z3880⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),(R u122 Z3092 122),Z4089⟩⟩,⟨⟨(R u1 Z104 1),Z1154,Z2347,Z3496⟩,⟨Z472,(R Z1442 u96 96),Z2551,Z3746⟩,⟨(R (R Z642 u5 5) u15 15),Z1809,Z2829,(R Z3916 u62 62)⟩,⟨Z941,(R u36 Z2029 36),Z3245,Z4125⟩⟩,⟨⟨(R u36 Z161 36),Z1195,Z2385,Z3546⟩,⟨Z516,(R u32 Z1557 32),Z2639,Z3780⟩,⟨Z722,(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u52 52) u64 64),Z3945⟩,⟨Z980,Z2135,Z3302,Z4150⟩⟩,⟨⟨Z290,(R u57 Z1245 57),(R u79 Z2418 79),Z3616⟩,⟨Z547,(R u32 Z1620 32),(R Z2696 u100 100),Z3826⟩,⟨(R u32 Z793 32),(R u101 Z1934 101),(R u57 Z2925 57),(R Z4031 u60 60)⟩,⟨Z1037,(R (R Z2217 u105 105) u123 123),Z3335,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1044 21),Z2250,Z3352⟩,⟨(R u79 Z334 79),Z1294,(R u79 Z2426 79),Z3644⟩,⟨(R u79 Z555 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3831⟩,⟨(R u79 Z804 79),(R u37 Z1959 37),(R u122 (R u121 Z2973 121) 122),(R Z4048 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1109 85),(R u37 Z2287 37),Z3439⟩,⟨(R u1 Z417 1),Z1373,Z2482,Z3708⟩,⟨Z605,(R Z1760 u100 100),Z2802,Z3885⟩,⟨Z894,(R u101 Z2000 101),(R u57 Z3118 57),(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),Z2359,Z3509⟩,⟨Z479,(R u85 Z1475 85),(R (R Z2567 u52 52) u58 58),Z3757⟩,⟨Z650,(R u36 Z1819 36),Z2839,Z3929⟩,⟨Z953,Z2047,(R (R Z3260 u123 123) u125 125),Z4135⟩⟩,⟨⟨Z178,Z1205,Z2399,Z3569⟩,⟨Z532,Z1571,(R Z2645 u123 123),Z3787⟩,⟨(R u79 Z761 79),(R u101 (R Z1904 u69 69) 101),Z2888,Z3957⟩,⟨Z988,(R (R Z2143 u44 44) u58 58),Z3317,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 (R Z1075 u69 69) 85),Z2256,Z3385⟩,⟨(R Z349 u69 69),(R (R Z1310 u28 28) u58 58),Z2437,Z3654⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),Z2765,Z3854⟩,⟨(R u79 Z810 79),(R u37 Z1970 37),(R u122 (R u121 Z2977 121) 122),Z4058⟩⟩,⟨⟨(R u65 Z69 65),Z1129,(R (R Z2325 u105 105) u125 125),Z3456⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1391 u89 89) u123 123),Z2486,Z3715⟩,⟨Z612,(R u36 Z1773 36),Z2812,Z3902⟩,⟨Z901,(R u36 Z2017 36),Z3225,Z4117⟩⟩,⟨⟨Z141,Z1180,Z2369,Z3515⟩,⟨Z503,(R u32 Z1501 32),(R (R Z2615 u52 52) u59 59),Z3761⟩,⟨Z694,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2850,Z3933⟩,⟨Z959,Z2057,Z3291,Z4140⟩⟩,⟨⟨(R Z190 u100 100),Z1220,Z2409,Z3575⟩,⟨(R u79 Z539 79),(R u79 Z1596 79),Z2678,Z3810⟩,⟨(R u79 Z772 79),(R u37 Z1908 37),Z2906,(R Z4011 u60 60)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3322,Z4160⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1079 21),Z2268,Z3425⟩,⟨Z386,(R (R Z1314 u28 28) u58 58),(R Z2457 u44 44),Z3661⟩,⟨(R (R Z590 u28 28) u44 44),Z1712,Z2790,Z3871⟩,⟨Z818,Z1983,(R u122 Z3089 122),Z4064⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1140 21),Z2340,Z3488⟩,⟨Z463,Z1429,Z2541,Z3721⟩,⟨Z616,Z1785,Z2823,Z3911⟩,⟨Z922,(R u36 Z2023 36),(R (R Z3234 u59 59) u64 64),(R Z4122 u62 62)⟩⟩,⟨⟨(R u36 Z156 36),(R u32 Z1190 32),Z2375,Z3525⟩,⟨Z511,Z1546,Z2626,Z3774⟩,⟨Z719,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2859,(R Z3938 u62 62)⟩,⟨Z970,(R u57 Z2074 57),Z3296,(R Z4146 u62 62)⟩⟩,⟨⟨Z285,(R Z1232 u96 96),(R u79 Z2415 79),Z3613⟩,⟨(R u79 Z544 79),(R Z1601 u96 96),Z2688,Z3821⟩,⟨(R u32 Z789 32),(R u37 Z1913 37),Z2910,Z4016⟩,⟨Z1023,Z2201,Z3328,(R (R Z4165 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1085 21),(R Z2275 u100 100),Z3433⟩,⟨Z404,(R (R Z1364 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3668⟩,⟨Z595,(R u36 Z1727 36),Z2795,Z3881⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1988 101),(R u122 Z3093 122),Z4095⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),(R Z2353 u62 62),Z3500⟩,⟨Z473,Z1447,Z2560,Z3747⟩,⟨(R (R Z644 u5 5) u15 15),Z1810,Z2830,Z3917⟩,⟨Z943,(R u36 Z2030 36),Z3246,(R Z4130 u60 60)⟩⟩,⟨⟨Z162,(R u32 Z1197 32),Z2387,Z3563⟩,⟨Z520,(R u32 Z1558 32),(R (R Z2641 u113 113) u123 123),Z3782⟩,⟨Z723,(R u101 Z1890 101),(R Z2882 u52 52),Z3950⟩,⟨Z981,(R (R Z2138 u44 44) u58 58),Z3304,(R Z4151 u60 60)⟩⟩,⟨⟨Z293,(R u57 Z1248 57),Z2420,Z3617⟩,⟨Z548,(R u32 (R Z1627 u28 28) 32),(R Z2699 u100 100),Z3827⟩,⟨(R u32 Z794 32),(R u101 Z1938 101),(R u57 Z2926 57),(R Z4032 u62 62)⟩,⟨Z1038,(R Z2218 u105 105),Z3337,Z1038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
