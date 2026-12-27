import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2690333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (lf 123705863905425) (lf 12819292335) (lf 1153045214564843680)) (node (node (lf 9731907719) (lf 1597475) (lf 9731907719) (lf 9731907719)) (lf 92919941079177) (lf 14027382981) (lf 7449927759)) (node (node (lf 46731190542357) (lf 123158187999296) (lf 46731190542357) (lf 46731190542357)) (lf 16040452239) (lf 53331750412305) (lf 141304224653501)) (node (lf 981886983818403986) (lf 8254890043) (lf 68725718605909) (lf 3326247))) (node (node (node (lf 1597575) (lf 9664552976) (lf 1597575) (lf 1597575)) (lf 55528894341157) (lf 141300197728433) (lf 9003074083391570215076)) (node (node (lf 95118293082253) (lf 1925283) (lf 95118293082253) (lf 95118293082253)) (lf 483363) (lf 1925325) (lf 811059)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 97318524493969) (lf 5704933395) (lf 17249042624)) (node (lf 8117414157133615939724) (lf 68723570860061) (lf 123709890978005) (lf 3277119))) (node (node (node (lf 11074117765) (lf 125354526933016) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 1728707) (lf 6913040425)) (node (node (lf 13892706439) (lf 15771959336) (lf 13892706439) (lf 13892706439)) (lf 3020201997) (lf 15906513101) (lf 1859763)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 12148170899) (lf 1098999269653364932) (lf 3326217)) (node (lf 999903581619536014) (lf 139101174472891) (lf 8265136760400524181660) (lf 3342667))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 8412670172895966150788) (lf 1941613)) (node (node (lf 5570224147) (lf 105565330604086) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 7449862223) (lf 1007707)) (node (node (lf 87971199107208) (lf 15301738596) (lf 87971199107208) (lf 87971199107208)) (lf 134153036538020) (lf 1108007568553853078) (lf 3277083)) (node (lf 10805813401) (lf 9298023808194401632412) (lf 14967070935) (lf 3162467)))) (node (node (node (node (lf 155655) (lf 10939924496) (lf 155655) (lf 155655)) (lf 319523) (lf 35738221944865) (lf 106993846205060452603936802)) (node (node (lf 84122371432581) (lf 14228414548) (lf 84122371432581) (lf 84122371432581)) (lf 96768366002340) (lf 114362498449544) (lf 131407344877774)) (node (node (lf 29139004465157) (lf 15772155968) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 12396716465226540220432) (lf 9445872513900345000124)) (node (lf 33537319477269) (lf 12685107355) (lf 53332555767837) (lf 3260715))) (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 1153027620231151792) (lf 7449927719)) (node (node (lf 112710479093893) (lf 16912769148) (lf 112710479093893) (lf 112710479093893)) (lf 1532077) (lf 1794243) (lf 2056437)) (node (node (lf 10256777044238822162438) (lf 917571) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 106114751766673) (lf 14430150867) (lf 3187075)) (node (lf 14966595739) (lf 35738221912093) (lf 121510733455517) (lf 3178821))) (node (node (node (lf 1105927) (lf 10201464856) (lf 1105927) (lf 1105927)) (lf 30239724199943) (lf 46734412128261) (lf 7584129065)) (node (node (lf 44533509398537) (lf 105565196386356) (lf 44533509398537) (lf 44533509398537)) (lf 11879686309) (lf 13758931085) (lf 16980549845)) (node (node (lf 118209782145159) (lf 15772336214) (lf 118209782145159) (lf 118209782145159)) (lf 6863008549520194945170) (lf 1098999269653364932) (lf 3178773)) (node (lf 35736342732825) (lf 106115557138605) (lf 6510338139) (lf 3227987))) (node (node (node (lf 13356032135) (lf 15771861020) (lf 13356032135) (lf 13356032135)) (lf 8486322024707362447522) (lf 12027736546106338197510) (lf 68726792429645)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 14966989007) (lf 1135045110511911098)) (node (node (lf 10738671752) (lf 15435956326) (lf 10738671752) (lf 10738671752)) (lf 34088551858214) (lf 6376087635) (lf 3244321)) (node (lf 10805780625) (lf 35738356211759) (lf 53332690051105) (lf 3178861)))) (node (node (node (node (lf 548883) (lf 105562780467216) (lf 548883) (lf 548883)) (lf 1368227) (lf 35738154827808) (lf 7315693637)) (node (node (lf 10268778629) (lf 15033720928) (lf 10268778629) (lf 10268778629)) (lf 96768365985928) (lf 13960249480) (lf 62129856946225)) (node (node (lf 83417800140907063963435012) (lf 14228676692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62126769446957) (lf 15101206733) (lf 8255168575)) (node (lf 2213753419977885646860) (lf 12550824091) (lf 68725718556749) (lf 3211569))) (node (node (node (lf 1409392645) (lf 98966247473176) (lf 1409392645) (lf 1409392645)) (lf 125905424130181) (lf 1153027620096835744) (lf 495452590436827174)) (node (node (lf 1216014783430647814) (lf 11274838056) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1925295) (lf 5436448837) (lf 2056439)) (node (node (lf 10268893319) (lf 117661971955796) (lf 10268893319) (lf 10268893319)) (lf 1466419) (lf 14430134419) (lf 3260675)) (node (lf 12819062927) (lf 68723570810925) (lf 123709890928797) (lf 3227975))) (node (node (node (lf 2617434119) (lf 92369446043676) (lf 2617434119) (lf 2617434119)) (lf 88859811120685952352403462) (lf 15369609413) (lf 893035)) (node (node (lf 114910844690577) (lf 117659824472116) (lf 114910844690577) (lf 114910844690577)) (lf 12684992677) (lf 8707854109071898083468) (lf 16443416757)) (node (node (lf 13745439023113) (lf 126458870415456) (lf 13745439023113) (lf 13745439023113)) (lf 32988906012692) (lf 51682885648454) (lf 3162391)) (node (lf 53330676293661) (lf 139101174472877) (lf 6376087639) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 11275624488) (lf 22541666164743) (lf 22541666164743)) (lf 26940786663461) (lf 15503909063) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 12214689846) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 16040714439) (lf 68726792364093)) (node (node (lf 1270064576834273307) (lf 16912449643) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 855784546461073558) (lf 14967070875) (lf 3195173)) (node (lf 15100813457) (lf 4228309039) (lf 436900847076114464) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 117657408552976) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 106115691323553) (lf 1099008066820260036)) (node (node (lf 11342585993) (lf 15436374118) (lf 11342585993) (lf 11342585993)) (lf 876589) (lf 12175328519692063703106) (lf 508967238280806448)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 91882494649641645491191848) (lf 1008921229322190992) (lf 8188051518)) (node (lf 121508719730843) (lf 35738222026781) (lf 105180088500219139439820828) (lf 3277117))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 680003) (lf 1108012517094375590)) (node (node (lf 11745239183) (lf 123156577386536) (lf 11745239183) (lf 11745239183)) (lf 3288703013) (lf 7315497029) (lf 2056419)) (node (node (lf 118207768879239) (lf 14227955796) (lf 118207768879239) (lf 118207768879239)) (lf 3959873587) (lf 50583239802948) (lf 3350935)) (node (lf 855771900466610318) (lf 95509714830349899919622172) (lf 139103053717709) (lf 3195211))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 15369543813) (lf 1941739)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 7449747535) (lf 2056315)) (node (node (lf 13745371906056) (lf 138553498501216) (lf 13745371906056) (lf 13745371906056)) (lf 1098981675319574692) (lf 1108007568553951430) (lf 3293463)) (node (lf 53330676293649) (lf 139100905971869) (lf 15101321435) (lf 3342685))) (node (node (node (lf 9740061023700435124228) (lf 12215148598) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 2751766537) (lf 118211393151111) (lf 1957999)) (node (node (lf 46731190509587) (lf 12885450816) (lf 46731190509587) (lf 46731190509587)) (lf 11745419407) (lf 16040714383) (lf 563017030879117372)) (node (lf 120407060603027) (lf 1107989974220062870) (lf 1810525) (lf 3211559)) (node (lf 123705863938201) (lf 106115691372719) (lf 1153045214564942032) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 864796144299327662) (lf 1153045214430625952)) (node (node (lf 92919001325703) (lf 1335363) (lf 92919001325703) (lf 92919001325703)) (lf 97318121824393) (lf 13356277897) (lf 7449927727)) (node (node (lf 29138736029701) (lf 125357211287616) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715618958) (lf 62128917192781) (lf 139104127525053)) (node (lf 1286173) (lf 4228341787) (lf 68725718605853) (lf 3162411))) (node (node (node (lf 1335443) (lf 15771762704) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 141300197728417) (lf 1099008066820014244)) (node (node (lf 112710479126669) (lf 917539) (lf 112710479126669) (lf 112710479126669)) (lf 10994736881380318609442) (lf 1695939) (lf 679987)) (node (node (lf 47832446984199) (lf 876611) (lf 47832446984199) (lf 47832446984199)) (lf 106114751783057) (lf 6107619411) (lf 141304157438144)) (node (lf 990895282651873420) (lf 35738221977645) (lf 139103322218715) (lf 3309887))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 1859779) (lf 925799)) (node (node (lf 927837190414786694) (lf 11275206696) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234853) (lf 14027432077) (lf 1728691)) (node (node (lf 12282159239) (lf 125358687682646) (lf 12282159239) (lf 12282159239)) (lf 12550856883) (lf 120960574963908) (lf 3244301)) (node (lf 999903581216882830) (lf 103916399665309) (lf 9298167940976811278492) (lf 3178833))) (node (node (node (lf 13355835527) (lf 125354795368476) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 1630279) (lf 68727060930661)) (node (node (lf 3025491222364862709779) (lf 12214362166) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228259887) (lf 6375989263) (lf 1007675)) (node (node (lf 10738671766) (lf 138553766936676) (lf 10738671766) (lf 10738671766)) (lf 1499191) (lf 9076798001593970114710) (lf 3293467)) (node (lf 10805813393) (lf 1564735) (lf 14967038159) (lf 3309923)))) (node (node (node (node (lf 286727) (lf 92368640737296) (lf 286727) (lf 286727)) (lf 417827) (lf 35738289143856) (lf 15504023779)) (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 114362498449544) (lf 131407344681134)) (node (node (lf 46731190509573) (lf 12885819456) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446959) (lf 15101206735) (lf 9445872513899808129212)) (node (lf 51129505521685) (lf 16845873339) (lf 68725987057741) (lf 3309867))) (node (node (node (lf 1409359877) (lf 10200834072) (lf 1409359877) (lf 1409359877)) (lf 125905692598437) (lf 1153027620231151776) (lf 6912794663)) (node (node (lf 112711552966797) (lf 98967321215016) (lf 112711552966797) (lf 112711552966797)) (lf 1925293) (lf 1925339) (lf 2007267)) (node (node (lf 10268893331) (lf 1597552) (lf 10268893331) (lf 10268893331)) (lf 106114751733905) (lf 14698586323) (lf 3195139)) (node (lf 10403111055) (lf 68723839311917) (lf 139103053766813) (lf 3227973))) (node (node (node (lf 1543577607) (lf 138548666662936) (lf 1543577607) (lf 1543577607)) (lf 56628540203047) (lf 55531042021381) (lf 827433)) (node (node (lf 2951623176328392572936) (lf 12080144436) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12685025453) (lf 15906611405) (lf 16980549813)) (node (node (lf 7896026202252887867526) (lf 14362214486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482805) (lf 134155184283844) (lf 3227925)) (node (lf 53328528777241) (lf 106115557138589) (lf 53332690001999) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 10469900316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486285992611741450374) (lf 14430101703) (lf 68726792429613)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (lf 4228243471) (lf 16040730831) (lf 2072701)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 34088551858198) (lf 4501428942933745877018) (lf 3293473)) (node (lf 12953329817) (lf 4362592311) (lf 53332555735073) (lf 3195245)))) (node (node (node (node (lf 9518817198302440767492) (lf 9664225296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466531) (lf 106115691421873) (lf 6778560549)) (node (node (lf 11342520453) (lf 15301640227) (lf 11342520453) (lf 11342520453)) (lf 385069) (lf 630851) (lf 7584210993)) (node (node (lf 83418980732527781374738436) (lf 14362001475) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416572945) (lf 14027432081) (lf 7449862207)) (node (lf 3394345040695296950284) (lf 9224227824150620029082) (lf 51132995575837) (lf 3309873))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 1597507) (lf 1108016365720846534)) (node (node (lf 9731956871) (lf 13087604776) (lf 9731956871) (lf 9731956871)) (lf 1925307) (lf 6241787981) (lf 2023651)) (node (node (lf 12282175639) (lf 123159530176596) (lf 12282175639) (lf 12282175639)) (lf 3691421747) (lf 8043744303020015894674) (lf 3293443)) (node (lf 14966546575) (lf 68723570810909) (lf 139103322218701) (lf 3293511))) (node (node (node (lf 4764917767) (lf 98966515908636) (lf 4764917767) (lf 4764917767)) (lf 100617059377319) (lf 13758931077) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611185293) (lf 1695823) (lf 16577781975)) (node (node (lf 18143619768329) (lf 15033262176) (lf 18143619768329) (lf 18143619768329)) (lf 29140413874196) (lf 51682885648406) (lf 3211543)) (node (lf 35736342700049) (lf 139101174472861) (lf 6376054863) (lf 3244381))) (node (node (node (lf 13745036271621) (lf 12080021539) (lf 13745036271621) (lf 13745036271621)) (lf 22542605918217) (lf 14430036103) (lf 130307497500845)) (node (node (lf 29138736029715) (lf 15772074038) (lf 29138736029715) (lf 29138736029715)) (lf 11879702671) (lf 13893165199) (lf 68727664902236)) (node (node (lf 10537361555) (lf 16913358972) (lf 10537361555) (lf 10537361555)) (lf 1107989974220161190) (lf 14698569883) (lf 3227941)) (node (lf 15101075617) (lf 11732417495893935570990) (lf 53332622835744) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 141300197744817) (lf 1099008066820260004)) (node (node (lf 11342651529) (lf 876579) (lf 11342651529) (lf 11342651529)) (lf 385059) (lf 1695949) (lf 1007715)) (node (node (lf 30238247673863) (lf 15301640259) (lf 30238247673863) (lf 30238247673863)) (lf 91882494582086001678942224) (lf 1728595) (lf 7382745150)) (node (lf 846764701413228684) (lf 68723839311931) (lf 105181121531399715726983196) (lf 3309885))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 811075) (lf 1108016365720617126)) (node (node (lf 13892722831) (lf 125355600674856) (lf 13892722831) (lf 13892722831)) (lf 4094042157) (lf 7315628109) (lf 2056403)) (node (node (lf 118209782161559) (lf 15772319828) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 50583239802900) (lf 3178761)) (node (lf 999887088542466190) (lf 95509714816837451367415836) (lf 121510330736797) (lf 3244363))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 125908377247941) (lf 1958123)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 6375989319) (lf 1024123)) (node (node (lf 17593863946248) (lf 126459138850916) (lf 17593863946248) (lf 17593863946248)) (lf 134153036538034) (lf 999917328870719638) (lf 3326231)) (node (lf 10625612834976674545680) (lf 139100905906333) (lf 123710025162959) (lf 3211615))) (node (node (node (lf 9740061028098481635332) (lf 12885426211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 3288670217) (lf 127007486173319) (lf 7584211047)) (node (node (lf 46732801122323) (lf 13087801408) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 8781650092566125265038) (lf 68726725247036)) (node (lf 12550627475) (lf 9076653868811560468630) (lf 53332555817045) (lf 3227943)) (node (lf 106113677893777) (lf 12953575607) (lf 1013431976714698912) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 85771570872336) (lf 286725) (lf 286725)) (lf 1335331) (lf 1581121) (lf 1859683)) (node (node (lf 10268778631) (lf 1597603) (lf 10268778631) (lf 10268778631)) (lf 97318121808009) (lf 14027366537) (lf 110620845065368920025317422)) (node (node (lf 46730922074117) (lf 126456722931776) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 53331750395921) (lf 9445872513900345131228)) (node (lf 33537319477275) (lf 4501284810151336230938) (lf 53332555767885) (lf 3195179))) (node (node (node (lf 1597587) (lf 9664593936) (lf 1597587) (lf 1597587)) (lf 88255274378863047984037892) (lf 141300197630113) (lf 1892455)) (node (node (lf 112711552868493) (lf 1335408) (lf 112711552868493) (lf 112711552868493)) (lf 1433773) (lf 1794255) (lf 67076786634802)) (node (node (lf 10256632912558071889926) (lf 1925187) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 106114751766697) (lf 5839151123) (lf 17248813248)) (node (lf 990895282853224588) (lf 35738221977629) (lf 123709890977949) (lf 3326271))) (node (node (node (lf 13221798021) (lf 10201423896) (lf 13221798021) (lf 13221798021)) (lf 30239321546759) (lf 1613893) (lf 843817)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 4094009357) (lf 14832738501) (lf 9224480056518695862450)) (node (node (lf 14429642887) (lf 126458199326806) (lf 14429642887) (lf 14429642887)) (lf 12282388627) (lf 134155184283858) (lf 3244303)) (node (lf 1318945) (lf 139100906021045) (lf 1826911) (lf 3293521))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 56630687948871) (lf 68727060930637)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 7449731087) (lf 16980599003)) (node (node (lf 10268885128) (lf 15435915366) (lf 10268885128) (lf 10268885128)) (lf 34638307680295) (lf 6376104027) (lf 3326235)) (node (lf 12953329821) (lf 35738356244535) (lf 1008928926708973774) (lf 3342691)))) (node (node (node (node (lf 548871) (lf 98965710602256) (lf 548871) (lf 548871)) (lf 811043) (lf 35738289143840) (lf 1876069)) (node (node (lf 9731907717) (lf 14362632278) (lf 9731907717) (lf 9731907717)) (lf 92919873962120) (lf 13289160840) (lf 7584211053)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 14027448465) (lf 9335178535360133824700)) (node (lf 51131384602653) (lf 12819325083) (lf 53332555702301) (lf 3326251))) (node (node (node (lf 2483101701) (lf 10939990040) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 9445602264933595480224) (lf 61029808365607)) (node (node (lf 918828891648401540) (lf 100066832859176) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433763) (lf 1053962173398220994) (lf 2007251)) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (lf 864788446912544936) (lf 14295916691) (lf 3227907)) (node (lf 12819062935) (lf 68723839311901) (lf 123709890928845) (lf 3293509))) (node (node (node (lf 2617319431) (lf 10469269532) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 11953940561512599404548) (lf 925737)) (node (node (lf 2951695233922430500872) (lf 13087703092) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686285) (lf 14832738445) (lf 16443547861)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 1761367) (lf 3293461)) (node (lf 35736342732817) (lf 139101174472885) (lf 6510338135) (lf 3293523))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 15503843527) (lf 110016382146554406048989228)) (node (node (lf 14161240211) (lf 125356540198966) (lf 14161240211) (lf 14161240211)) (lf 7449600047) (lf 14027448463) (lf 68727732019293)) (node (node (lf 1270046982634954770) (lf 917611) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 30239925518358) (lf 14967087323) (lf 3326241)) (node (lf 15100813465) (lf 4362592303) (lf 53332622934096) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (lf 1859747) (lf 106115691421857) (lf 59930162274341)) (node (node (lf 92919001391241) (lf 15302156388) (lf 92919001391241) (lf 92919001391241)) (lf 368675) (lf 745549) (lf 7584194641)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 123709085556881) (lf 8188182622)) (node (lf 103914654638235) (lf 1548349) (lf 68725718556701) (lf 3178813))) (node (node (node (lf 2483200005) (lf 105563317338136) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 565315) (lf 1108016365720846502)) (node (node (lf 96216999387271) (lf 116559507521576) (lf 96216999387271) (lf 96216999387271)) (lf 1053944579064430754) (lf 7315529805) (lf 2023635)) (node (node (lf 14429659287) (lf 125358553464916) (lf 14429659287) (lf 14429659287)) (lf 3959857203) (lf 1744981) (lf 3318163)) (node (lf 14966841499) (lf 68723570745373) (lf 123709890863261) (lf 3342663))) (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (lf 96218610196615) (lf 15369674949) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 125356405981236) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218149) (lf 5436465223) (lf 16577781943)) (node (node (lf 18143619751945) (lf 15772418144) (lf 18143619751945) (lf 18143619751945)) (lf 32988905898004) (lf 47834259308566) (lf 3227927)) (node (lf 53328528744465) (lf 103915996946589) (lf 12913153249393756520526) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 12080930868) (lf 22541666164741) (lf 22541666164741)) (lf 2751782949) (lf 15503777927) (lf 1067481769849749676)) (node (node (lf 46730922074131) (lf 12214730806) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 16040845519) (lf 68727664902204)) (node (node (lf 12550643867) (lf 16912449648) (lf 12550643867) (lf 12550643867)) (lf 1107989974220161174) (lf 16846119067) (lf 3309861)) (node (lf 88521223381137) (lf 106115691405495) (lf 53332488618016) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 141300197744801) (lf 1062975421309026468)) (node (node (lf 9887797121270329483268) (lf 1925155) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483375) (lf 1679555) (lf 1007699)) (node (node (lf 47830433718279) (lf 15302418532) (lf 47830433718279) (lf 47830433718279)) (lf 91882494649641645491191824) (lf 5839167571) (lf 141304224555201)) (node (lf 990879889489084556) (lf 33539064504349) (lf 105181121531399715726917660) (lf 3162431))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 8412490009117514285188) (lf 1614019) (lf 9076870067985174806694)) (node (node (lf 113811198713999) (lf 126455112319016) (lf 113811198713999) (lf 113811198713999)) (lf 7315267629) (lf 14027432133) (lf 2056371)) (node (node (lf 12282159251) (lf 14227996756) (lf 12282159251) (lf 12282159251)) (lf 12282405043) (lf 46734747664404) (lf 3211529)) (node (lf 999903581619568790) (lf 106115557187765) (lf 139103053717661) (lf 3260747))) (node (node (node (lf 13355786375) (lf 116558702215196) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 117111747289221) (lf 1925347)) (node (node (lf 1204243) (lf 12080513076) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 7449731143) (lf 8389615707)) (node (node (lf 17593863929864) (lf 15301697636) (lf 17593863929864) (lf 17593863929864)) (lf 134152566751396) (lf 1108007568553951382) (lf 3162395)) (node (lf 10625756950164750401552) (lf 7084401006900703232156) (lf 15101321431) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 12886237248) (lf 84122371432583) (lf 84122371432583)) (lf 216195324652584968) (lf 127008023044231) (lf 7584211023)) (node (node (lf 15944596496389) (lf 116561118134336) (lf 15944596496389) (lf 15944596496389)) (lf 12819226767) (lf 1712209) (lf 141304224768237)) (node (lf 14698111123) (lf 4228358203) (lf 68725987057755) (lf 3260711)) (node (lf 123705863938193) (lf 12953575599) (lf 1153045214564941984) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 9663963152) (lf 548869) (lf 548869)) (lf 303139) (lf 35738356260897) (lf 6913040483)) (node (node (lf 11342520455) (lf 14227767331) (lf 11342520455) (lf 11342520455)) (lf 792726454291169416) (lf 13960265924) (lf 131407143362735)) (node (node (lf 46732801155093) (lf 12885778496) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 62128917192721) (lf 9445872513900345131196)) (node (lf 51131384569883) (lf 12819341499) (lf 68725987057749) (lf 3244331))) (node (node (node (lf 873787397950718084) (lf 138548129792016) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 869299194305052832) (lf 7449927751)) (node (node (lf 95118293049477) (lf 16912449571) (lf 95118293049477) (lf 95118293049477)) (lf 1417379) (lf 1925327) (lf 2023669)) (node (node (lf 10256777027746147745798) (lf 1925315) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 97318390276241) (lf 102157552558725185994768402) (lf 3162371)) (node (lf 10805797015) (lf 68723839311925) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 882795696314450053) (lf 15771828248) (lf 882795696314450053) (lf 882795696314450053)) (lf 56628540153895) (lf 55531042086981) (lf 925797)) (node (node (lf 44531361882121) (lf 100067638165556) (lf 44531361882121) (lf 44531361882121)) (lf 7315365933) (lf 15906480325) (lf 16980549861)) (node (node (lf 14429905047) (lf 14362173526) (lf 14429905047) (lf 14429905047)) (lf 12550824083) (lf 134154714497220) (lf 3293455)) (node (lf 18143888220177) (lf 139100906021021) (lf 53332690034775) (lf 3162451))) (node (node (node (lf 13355901063) (lf 10469859356) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 56630687883271) (lf 68727060930605)) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 14027448519) (lf 16980598971)) (node (node (lf 87971199107208) (lf 15772467302) (lf 87971199107208) (lf 87971199107208)) (lf 34638307680279) (lf 6241869907) (lf 3178785)) (node (lf 15100813469) (lf 4362592315) (lf 1843297) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 100065222246416) (lf 286739) (lf 286739)) (lf 1351843) (lf 35738289045536) (lf 59930162520101)) (node (node (lf 92919001325701) (lf 15033172003) (lf 92919001325701) (lf 92919001325701)) (lf 96768366002312) (lf 13960265864) (lf 62129856946257)) (node (node (lf 46732801122309) (lf 14227767363) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605713) (lf 123709085573265) (lf 9445872510601273245884)) (node (lf 51131384569877) (lf 16845889723) (lf 68725987057693) (lf 3178801))) (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 1153027620231053472) (lf 61029808136231)) (node (node (lf 918828892453707908) (lf 105564391079976) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532079) (lf 1679437) (lf 2007219)) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (lf 797232803100295312) (lf 14698602707) (lf 3252619)) (node (lf 14966546583) (lf 33538661785629) (lf 139103322218709) (lf 3211591))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 4764803079) (lf 4764803079)) (lf 88859811084653856798556166) (lf 14295867589) (lf 1621357445350457384)) (node (node (lf 114908697059465) (lf 116560312827956) (lf 114908697059465) (lf 114908697059465)) (lf 15906250925) (lf 15906480269) (lf 16443547829)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 32988906012708) (lf 52232641372183) (lf 3326229)) (node (lf 53328528777233) (lf 106115557073053) (lf 6510338127) (lf 3342675))) (node (node (node (lf 13745036271623) (lf 11274616867) (lf 13745036271623) (lf 13745036271623)) (lf 1384489) (lf 13893165191) (lf 139104127590605)) (node (node (lf 945853788618670227) (lf 126456051843126) (lf 945853788618670227) (lf 945853788618670227)) (lf 11879702695) (lf 14966972615) (lf 68727731888189)) (node (node (lf 1270064574820999186) (lf 1925232) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 34088551759894) (lf 14832853147) (lf 3178789)) (node (lf 12953329809) (lf 4228341815) (lf 53332622934048) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 116557896908816) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 141300197744829) (lf 486444291670442020)) (node (node (lf 10268844169) (lf 15435874339) (lf 10268844169) (lf 10268844169)) (lf 483373) (lf 745551) (lf 7583965233)) (node (node (lf 30238247673875) (lf 15033172035) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446929) (lf 15101206673) (lf 8188182590)) (node (lf 103914386186381) (lf 35738222026805) (lf 68725718491165) (lf 3244349))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 581699) (lf 1071983720075411622)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 6241755205) (lf 2023603)) (node (node (lf 100615582834823) (lf 126458065109076) (lf 100615582834823) (lf 100615582834823)) (lf 3557187603) (lf 51132995510293) (lf 3326211)) (node (lf 14966513807) (lf 95507501207548606221221916) (lf 139103322218653) (lf 3162443))) (node (node (node (lf 9597689991) (lf 105563585773596) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 14295801989) (lf 1007723)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 6376005711) (lf 16577650871)) (node (node (lf 17593863946260) (lf 15033303136) (lf 17593863946260) (lf 17593863946260)) (lf 103366241173668) (lf 51682885550102) (lf 3277079)) (node (lf 53330676293657) (lf 139100905971885) (lf 123710025195735) (lf 3293533))) (node (node (node (lf 22541666230281) (lf 12214255651) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 127008023109831) (lf 1135037413930401964)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 14966972559) (lf 68727664771132)) (node (lf 14698127515) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 3162407)) (node (lf 106113677893785) (lf 12953575611) (lf 141302345490593) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 29140078338053) (lf 106115557105825) (lf 1099004218327990436)) (node (node (lf 86321394720901) (lf 1335403) (lf 86321394720901) (lf 86321394720901)) (lf 876591) (lf 1794253) (lf 1007667)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 6107603027) (lf 17249042656)) (node (lf 990895282853224602) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3211583))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 1630403) (lf 843877)) (node (node (lf 11745222791) (lf 11275165736) (lf 11745222791) (lf 11745222791)) (lf 4094009381) (lf 14832771277) (lf 1859795)) (node (node (lf 14429642899) (lf 138552693194836) (lf 14429642899) (lf 14429642899)) (lf 12550840499) (lf 50583239688212) (lf 3293449)) (node (lf 999903581619568782) (lf 106115557187741) (lf 139103053652125) (lf 3293515))) (node (node (node (lf 10134610055) (lf 117658213859356) (lf 10134610055) (lf 10134610055)) (lf 100617059360903) (lf 125908377182341) (lf 2056427)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 5302181903) (lf 8389615675)) (node (node (lf 87971199107208) (lf 15772450916) (lf 87971199107208) (lf 87971199107208)) (lf 1098981675319574692) (lf 1108003719927611542) (lf 3244315)) (node (lf 10625756967207516209168) (lf 9298023808194401697964) (lf 15101321423) (lf 3342687))) (node (node (node (lf 92918464454791) (lf 548899) (lf 92918464454791) (lf 92918464454791)) (lf 97318121824421) (lf 8486466157489704943750) (lf 7584210991)) (node (node (lf 29139004497941) (lf 117660629778496) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 62128917192783) (lf 141304224653533)) (node (lf 14698373275) (lf 4094124083) (lf 53332555816989) (lf 3309863)) (node (lf 123708011454621) (lf 12819325111) (lf 9445746397716005126304) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25de23285cb0aa1 0x25e6477864311e9 0xdc61b886b706f1 0xd5e1ab86af06c1) (w 0xdd2119c23307aa 0x8b41ab4379867a 0x25f636d871892f7 0x14e24bfc51d0aa5)) (q (w 0x1c624c0c6f30d3a 0x132405649838d3a 0x1c3c354870a930b 0x1c3e08383508e17) (w 0xf2c1ad49878666 0x187435586229313 0xfc412183688c3b 0x1dbc3c382250546))) (q (q (w 0x1c9c39687290e5e 0x1b0431a46238026 0x47c0ab498b8d6e 0x263e33d8716931b) (w 0x12b24c8c69f06d5 0x154a4c9c5df0bb2 0x1ab42a149958d46 0x1aec2a245438a96)) (q (w 0x265e36487050a97 0x14ea4ccc33306d5 0x5cc0cd499b8a3a 0x4ac0988026933b) (w 0x156c35a8560933f 0x15862ed846b0ab7 0xd424d0c4570a8d 0xd0c0c049a381fe)))) (q (q (q (w 0x1fdc3be49a5868a 0x25640f9890c8efb 0x26a60f68166934f 0x26ae1fb83fd0569) (w 0x1ee24d6c1eb02cd 0x14742a847b99002 0x7b44d68900935f 0x11cc03549b182ce)) (q (w 0x1b4c12d86389367 0x241447089b588e2 0x18e24dbc8ff115e 0x11c42af49b988e2) (w 0x26f636d87149377 0x1c524dfc5dd0ab9 0x270e2a889c18d3a 0x1c5a4e2c44f0a81))) (q (q (w 0x1b442a249c78db6 0x8bc4af82b49393 0x156a4e5c20f044e 0xfac38c49cd88e6) (w 0xad24e8c6db139f 0x18fc4a749d384aa 0x275e3a9812493ab 0xd6a4ecc1e10371)) (q (w 0xc9415a49db8d6e 0x277e199835293bb 0x103a4f0c44f0a85 0x7840dd49e387d6) (w 0x1cd639a875893cb 0x1d6636586c9119d 0x12643c587dd0f7d 0x9641bb49e78546))))) (q (q (q (q (w 0x27ae1a0835a93d3 0x137e26f84e51385 0xd5a272c473004d 0xf8c1ba49c3844e) (w 0x1b2c1e6870893db 0x15e41ca870893df 0x1e320c8c1930322 0x15120c9c2a30e72)) (q (w 0x9641b8478d8a52 0x1c224f9c3fb13e3 0x15424fac3d90d96 0x1b9c15a49f788c6) (w 0x1d563fe875493f3 0x16f44fdc6c90a89 0x123425e848e93fb 0x1d6e39c875a93ff))) (q (q (w 0x1c22500c2c90569 0x11cc2af4a038d5a 0x21243238840940b 0x28261a28026940f) (w 0x282e12d86d50c75 0xdc2506c3d906b5 0x89c1484a0f84a6 0x161c4254a11864a)) (q (w 0x139621f84e49427 0x2856499820311f9 0x285e0fc81f71201 0x286610782110519) (w 0x273250dc51d0a79 0x17742ad4a1d8bae 0x28863708718943f 0x288e35a86c306ed)))) (q (q (q (w 0x15da512c69f0e31 0x1a8c29e4a278dca 0x1e2e3c582a29453 0x27d2515c25d051d) (w 0x190c4244a2d8b6e 0x11d45048376945f 0x1c12504c25b0daa 0x19e438d4a318d5e)) (q (w 0x28d64c185529467 0x4d44468915133d 0x28de36b8376933f 0x28e6108821310f2) (w 0x28ee19e86cb1419 0x1bda51ec3eb06dd 0x29062c78a3f8766 0xd42521c3eb0819))) (q (q (w 0x163c37b4a458666 0x29262dd89e0948f 0x1bda525c09702c1 0x73c2f84a4d8db6) (w 0x293e36d86f48be3 0x273a528c5790ded 0xfac1b44a538b8a 0x295e22a861e94ab)) (q (w 0xd4252cc5cd0aa1 0x1ee43f94a5b8d46 0x1cb252ec6850932 0x4c3c38a5f8ffa) (w 0x187c16a867694c3 0xb541484a638c32 0xad2532c677059e 0x1eea1e2c3c507ae)))))) (q (q (q (q (q (w 0x297e24c801314be 0x1eea533c333069d 0x16ac2bb4a698ffa 0x19bc30c4a6b82ee) (w 0x29be337861a94db 0x29c61a386e70d89 0xad2539c33306d1 0x100a1e3c3c707b6)) (q (w 0x29d60e081bb071a 0x3ba39bc7390e6d 0xb4415a47398682 0xde41ae835b07fe) (w 0xd0c3624a77867a 0x29ee222861894f3 0x2342484a7d8a72 0x52e072814a94ff))) (q (q (w 0x2a061f186d90e31 0x1bca541c3430569 0xfac5394a858db6 0x1624086853a950f) (w 0x2a2e1fa842a9513 0x1bd2546c6670de9 0xf3c4d54a8f8d22 0x2a460f28431085e)) (q (w 0x214a549c5070be5 0x13f42fa4a958202 0x2a660f2842a952f 0x1cb6397872d0025) (w 0xd4c397c6a30a75 0xbdc177842c9537 0x2a7e30e8960953b 0x1bda550c1750379)))) (q (q (q (w 0x1dc0ad4aa3872a 0x2a9e1d386f6954b 0x1bca554c11502ad 0x2a0c1ba4aab8972) (w 0xd62541c21104c2 0xe3c3624aad867a 0x84415a8a830686 0x95c15a438f84c2)) (q (w 0x2ac60ba81a0955f 0xa8a559c10713bd 0x8d45564a6194c2 0x2ade34f8350956b) (w 0x2a9e55383a7020e 0x1bca3c3c7870545 0x126255cc53b0d3a 0xef415a47bb8f76))) (q (q (w 0xf541e182b49577 0x2afe4848857157b 0x2b0629c869d0ded 0x29c2561c6bd06bd) (w 0x4044354a718a62 0x2b1e168835a958b 0x2a52564c10706a5 0x3ac1a44a95820e)) (q (w 0x2b2e34f89ce8693 0x186a566c33106bd 0x111429e4acf8ce2 0x75c0e5885695a3) (w 0x1ca4393801295a7 0x1ca61fd84268e4f 0x296256ac5890a75 0x147452c4ad788c6))))) (q (q (q (q (w 0x2b6e2c485ee95b3 0x155a56ec1cb0bdd 0x82c5644adf822a 0x111429c4ae1840e) (w 0x2b9608d815a95c7 0xe4a573c1770959 0x162442a4ae98686 0x2bb6199836c95d7)) (q (w 0x17ba577c45f0c3d 0x40c0ae4af18b9a 0x2bd60b9819e95e7 0x1bda57bc0a101ad) (w 0x2bee1a88af98d3e 0x22da3aec7ff0eb9 0xd143624afd8b9a 0x5cc0774aff8a5a))) (q (q (w 0x14b4581c3451603 0x6fc0a581c0960b 0x238412d88ae8297 0x1be636d86f8960f) (w 0x57a584c08901a9 0x16f42a24b0b822a 0x2c3e0bb819e961b 0xecc588c10d06a1)) (q (w 0x1f743e285089627 0x2c56294855c8f8b 0x2c5e33383b10de9 0x1ee624c87b90fb5) (w 0xf7a3edc09f1611 0xbe406143df8712 0x2c2604d816885f3 0x104258cc1150aa9)))) (q (q (q (w 0x1a742a84b1b8626 0x2aee1e48aba963b 0x2b9a58fc2d107c1 0x264c0e081bd09e6) (w 0x17742fd44f3887e 0x187c263861a95cf 0x2c8e29485469643 0x2c961d681c90821)) (q (w 0x2c9e1d985950ded 0x10bc21583231575 0x2cae08088549653 0x404596c5951335) (w 0x2cc63608620965f 0x1c1c35e82c906b1 0x165429d4b33859e 0x2cde05c80d8966b))) (q (q (w 0x156259cc67b0e29 0x175c2ac4b3b8bb6 0x14c42af4b3d8a5e 0xad259fc6d70282) (w 0xdda5a0c3bf079e 0x1a2a5a1c06700d2 0x1a0c4f34b4589e2 0x182c31a4b478d02)) (q (w 0xdd417b826a9693 0x2d025a5c6c31446 0x2d36217843107f2 0x16cc5a7c5110c05) (w 0x233446d899296a3 0x2d4e2ee86009327 0x1bd25aac09102d1 0x118c31e4b578cc6))))))) (q (q (q (q (q (q (w 0xdda5adc67916b3 0xe1c58f4b5d822a 0x10ba58fc35d06b6 0xf2455d89ab05de) (w 0x10c419489aa96bf 0x2e41814b618856 0x2d7c4d583230607 0x2d7e5b083c91576)) (q (w 0x1c245b1c6bd06b5 0xdca5b2c5390af2 0x5d41c94b6784c2 0x2dae01e835696d3) (w 0x67a5b6c6790c65 0x19ec49b4b6f82ea 0x14744a24b71927a 0x1c745164b73926e))) (q (q (w 0x28061788a00945b 0x28025bac05d0c71 0x10c41ad8361067e 0x2dde05f81c086c3) (w 0xd625bcc03f0c3d 0x186c5bdc6ab0d82 0x1aac360835c96fb 0x2e06369863c96ff)) (q (w 0x2c8a5c1c2f5085d 0x13043014b858da2 0x1cde39b8012970f 0x18e25c4c5d70ab5) (w 0x2e363058b8b8da6 0x2e3e1ca83e30855 0x2e46326864b12c1 0xdda5c9c05b06ed)))) (q (q (q (w 0x145c06c4b9584ca 0x2e6605c81c0972f 0x2e6e367823906b9 0xdda5cec2fb06e5) (w 0xbde19e837905ee 0xde25cfc6d516cd 0x11d42474ba18daa 0x2b1e563835c9747)) (q (w 0x2e9618a83131049 0x6925d3c2ef06e1 0xbdc53b4ba98082 0x2eae05d84fa94ef) (w 0xd742a384550479 0x7cc4d5842e975b 0x2ec62d78544975f 0x2ece1e883c10569))) (q (q (w 0x2cd25b6c46316d9 0x2e9c2174bb5821a 0x118c2444ba787f2 0x126453487aa976f) (w 0x1ae43104a69889a 0x19643834bb98e0a 0x10ac1ad83610d7a 0x2cd44ba4361879a)) (q (w 0x10c4c24bbb90d6 0xbe603082f8930b 0x1ba2134c21104d1 0x196c34446e98cbe) (w 0x11fe21f847e8d13 0x1182299c4410a65 0x8441334461887a 0x9b6108826c84cf))))) (q (q (q (q (w 0x1a2a135c21104d5 0x196433a468b8cb6 0x19de32c86768ceb 0x8ea11ec20f0479) (w 0x83c11f423b841e 0xd261c88348847f 0x2d12500c20f1401 0x19443364b458cb6)) (q (w 0x94610482508cdb 0x149a127c209049d 0x10d422645278872 0x11a621b8468889b) (w 0x1822342c6530d09 0x81c11246098caa 0x27ce0a189f2844b 0x29ba515c0871455))) (q (q (w 0x21f455f4a6f8d8e 0x295e3668a56957f 0x1f6a567c6c7159d 0x1b3457747db83ea) (w 0x2ef6368854695df 0x2cca5dcc6c71771 0x1b545414b3387ae 0x299632c8a649507)) (q (w 0x2d82279c1e709e5 0x1ad45a54b6183de 0x282621f8a089697 0x2d1a26fc5d309bd) (w 0x7bc5af4b478ca6 0xe3e36a838e96bf 0x188a5b2c6cb16c9 0x1ccc0094623840e)))) (q (q (q (w 0x1cae39580128e67 0xa8a009c7310025 0x1e1415147318f06 0xa8e3c482a28f07) (w 0x12623c2c7b70931 0x1efc24c47898f7a 0x12663e084988f6f 0x149a3dec7cd0a4d)) (q (w 0x1f2c29347bf8f92 0x1f263e785268f83 0x1822293c7c70a4d 0x1f8c30447c78fca) (w 0x18263f086088f97 0x1d423cec7ff0f39 0x1ffc3bb47518ffe 0x1cc63ff87308eef))) (q (q (w 0x149a3c2c7ff0f09 0x1ffc30445278ffe 0x1dc640087708c13 0x1caa3e6c8010fd5) (w 0x20043c1472b9002 0x1d2e3fe874a8f07 0x1dea3b9c7fd0ee5 0x1ff43d5477b8ffa)) (q (w 0x1ec63fe87b08f57 0x1efa3e7c7fd0fcd 0x1fdc00947bf8ffa 0xa8e3fb82a28027) (w 0x1cfa3c4c7f70f11 0x1f743a3473f8fba 0x1d363ee874c8e8f 0x1daa3b1c7dd0ec5)))))) (q (q (q (q (q (w 0x1f743d6476b8fba 0x1ece3ee87b28f5b 0x1cca3ebc7dd0fad 0x1f743db47338fba) (w 0x1ef63ee87bc8f6f 0x1d923d2c7a70f49 0x1e9c3c047658f4e 0x1d063d387408f03)) (q (w 0x1db23a7c7a70e9d 0x249c013476d8f4e 0x128e25180268f4f 0x9a220c441004d) (w 0x2204013443d887a 0x10ce21980268fbb 0x9a21fc43f004d 0x127401344438886))) (q (q (w 0x12a62548026893b 0x9a3f0c8b3004d 0x244401347e3923a 0x1f9e47d80268fcb) (w 0x9a3f5c92f004d 0x245401347f79256 0x1ffe47280268ffb 0x9a400c921004d)) (q (w 0x246401348399072 0x22ce46680269103 0x9a40ac815004d 0x94256402790b6) (w 0x216e44284ac804b 0x12b200dc01b0959 0x228442d40218042 0x1e9e45087a6895b)))) (q (q (q (w 0x1f721a4c2130691 0x220c21947dd840a 0x110e10a84428867 0x1f2a3e3c20d0f8d) (w 0x83430447cb841a 0x1f8643887e08c13 0x1f923f1c8950fc5 0x21f43f347e59112)) (q (w 0x1fae45487ea8fcf 0x1ff23fbc8a50fed 0x21e43ff47fd911a 0x200644c88008fff) (w 0x220241cc82d1071 0x21d4459485b9122 0x202640488149103 0x2cca013c84f004d))) (q (q (w 0x2a0c1b848158d96 0x14b422b8440910b 0x1b242d785450a86 0xe941d3886c9143) (w 0xcdc19a8a609167 0xd541a8821b119b 0x23ee22a849091cb 0xd74563803d0479)) (q (w 0x4dc096843c9223 0x246636a8638922b 0xb64384491d84b6 0x131c35d89218cea) (w 0x1b242a28543124f 0x8fa495c5af132e 0x974515828d0592 0x8bc1a0835c925f))))) (q (q (q (q (w 0x237433d88d694c3 0x245421f848c9507 0xd72599c12d026e 0x2f0619e8bbf845a) (w 0x191c46a4bc38d96 0x191c47a4bc591ba 0x191c4ba4bc791da 0x191c49e4bc992c6)) (q (w 0x191c4b44bcb926a 0x9642204bcd8c7e 0x24843824bcf9446 0x2f46296843c9243) (w 0x1f825e9c5431392 0x18d25eac137025a 0xfe42174bd784b6 0x2f6e357870897b3))) (q (q (w 0x297e290851f14bd 0x2f762c481010a7d 0xd425efc5c50ac5 0xb3c4fc4be19452) (w 0xd824fcc70b0e12 0xc8c15a43618d96 0x45c3964be38652 0x28862e48a2097cb)) (q (w 0x2f9e27f85030931 0x29aa5f4c0fd02b9 0x29ae37285e10a5e 0x2fae298813f01dd) (w 0x2fbe0b98bed8682 0x2fc609480130ead 0x2fce40781fb10a9 0xdaa561cac30e19)))) (q (q (q (w 0x2fde08b8bf58676 0xcf40a383fb06e9 0x7145544bf98dae 0x2ff62bd853897f7) (w 0x15ec5ffc5c90bdd 0x300e26586749803 0x1c22602c6a306d5 0xa8c3cc4c078dce)) (q (w 0x15fc5ff43bb8776 0x20440f1885697ff 0x302e23784889813 0x1cca606c5b91389) (w 0x943f34c0f81e2 0xda2608c01b0042 0x9141b64c138d3e 0x305e0d980d6982b))) (q (q (w 0x306604f808d01b5 0x36a60dc5790a75 0x2840694c1d8a1a 0x140c2fa4c1f8166) (w 0x2f9608d8be49843 0x17d24e6c1451399 0x1bd44b84c238b0e 0x2d5a612c6510cae)) (q (w 0x24fc49a8c278db6 0xede3ca83b69853 0x2812615c6570de5 0xce43524a05828a) (w 0x30be2f1855a985b 0x2682618c6df0ded 0x198c5424c338da2 0xb8c1728716986b)))))))) (q (q (q (q (q (q (q (w 0x10e421a8538986f 0xb846098c369873 0x1e143e14c1385c6 0x25b449485098a12) (w 0x1b4c23885588f87 0x30f619e835a9877 0xdba181c4010605 0x30aa61fc2e305c2)) (q (w 0xaec37d4c2b8ca2 0x310e1cd8c309883 0x311603a810502b9 0x14ec29f844714bd) (w 0xf3461e4c479872 0x11c45c54c498d96 0x1b2c1e68aac9717 0x3d4078859e9897))) (q (q (w 0x1eec3c4872d0faa 0x313e35e8708989b 0x194c38a4c5186be 0x1b8c38c4c538cae) (w 0x314262bc3e718ab 0x1b4449f4c518d96 0x316e238863298b3 0x103262ec5290a91)) (q (w 0x317e38483e3072a 0x173c2f984d90e29 0x318e1f3840c98c3 0x183e376860f0d49) (w 0xdea376c0450879 0x1c45724c6584c2 0x3d4070853a95cb 0x9401087e298cf)))) (q (q (q (w 0xaf46204c698036 0x31ae29489ba9883 0xdb2636c3ed081d 0x1b2c62c4c6f84e6) (w 0x31c61f1871898b3 0xdea376c20f0dd9 0x24246084c73828e 0x31d62e787189823)) (q (w 0x170a63bc6e30e2d 0x10fa63cc547098a 0x12d44c04c7b804a 0x1fbc3364c7d8962) (w 0x1fec3424c7f8f6e 0x318e1cd8c629903 0x320e183830d0f15 0x9400d80210ff9))) (q (q (w 0x192c4a14c859292 0xd045638bac990f 0x157a5d6cc330da2 0x322636b84730292) (w 0x279a645c44f0911 0x147c29c4c8d98ae 0x3246373870c991f 0x30f2565cacb06d5)) (q (w 0x30ea649c6d10796 0x19e438a4c3b8a52 0x325e238848e992b 0x1bda64cc4d70bdd) (w 0x1eda64dc58f075a 0x1eea64ec5cf0b92 0x2ff264fc5cf0b92 0x178c6084bfd8a3e))))) (q (q (q (q (w 0xbfc55d4ca18bc2 0x7bc5b08b5f1652 0x2d7e28285f49653 0x163c2f74ca38b0a) (w 0x84c1078358994b 0x158c35f8638994f 0x32ae2c388f69953 0x222449d8b29102d)) (q (w 0x11ac2398c7a995b 0x9401087f698f7 0x14a46194caf92de 0x114e22984909963) (w 0x32ce23585e30ab1 0x11864ff84610919 0x99a565c3eb1595 0x32d631c863305f6))) (q (q (w 0x121a65bc4e9091d 0x1bea65cc48f007e 0x5242ad4cbb872a 0x14c42204cbd88e6) (w 0x2d9e2008b66997f 0x1a2a660cabd06b5 0x30e44874cc389d6 0x11343d687ee998b)) (q (w 0xb1c01b8cc78cda 0x111c4c04cc98a76 0x32642fa4ccb8cd2 0x3336036828a9933) (w 0xfa4667c24b06d1 0x2f94126836c99a3 0x334e3c587870e66 0x36c059809f0fcd)))) (q (q (q (w 0xec06b4cd581b2 0xc3c2084cd781b2 0x336e129837299b3 0x337622581050a7d) (w 0x19b266fc3a70de9 0x115411e4ce18fd2 0x338e091824e847b 0x35c06c803b015d)) (q (w 0x339e0e88ada99cb 0x177c674c50b0c01 0x6ec17e80c299d7 0x12942ec8ced837a) (w 0x4ac09887e099df 0x33ce2d7854299e3 0x29425cac6d51729 0x198430e4a51872a))) (q (q (w 0x2dd602d8b7499eb 0x33de1bb805b02c9 0x230a67cc69d0aa5 0xdc267dc8bb0c8e) (w 0x2240b44cfd84be 0x4ec511855e99ff 0x340e04284409a03 0x1f40f4813102cd)) (q (w 0x58c02c81689a0b 0x8f622b823c9a0f 0x1132684cb7f0c3d 0x1c323d4c7270f52) (w 0x1b441ad4d0b8ce2 0x343e305861a9a1b 0x1f825cec2ff1739 0x157a688c13d0286)))))) (q (q (q (q (q (w 0x8f42a14d138a52 0xefc5f18a90847b 0x345633e8714877f 0x109a1dfc3bf16c1) (w 0x34a68bc1ef17c6 0x16bc3854d198082 0x344e0a48d129a37 0x34762be85c70bdd)) (q (w 0x347e1d58c410821 0x34862b285690a75 0x348e104820b06d1 0x10dc692c11f0aa9) (w 0x191c48d4d278872 0x10e4083853c9a53 0x1b6c4964d2b886a 0x17f4697c71d1a5b))) (q (q (w 0x34ce1f5836a9a63 0x55a69ac6db0d49 0x216269bc1010396 0x161c61c4d3982ee) (w 0xd6c1a086ec9a77 0x3fc0ab4d3d86ae 0xccc69a4d3f8396 0x350e0eb81569a83)) (q (w 0x1c5a69ecd3d0a91 0xccc3524a8f951e 0x351e21d84391a8b 0x162469c4d498db6) (w 0x35362ca8c389a97 0x34e26a7c3010381 0x15144878d519512 0x354e2b785730872)))) (q (q (q (w 0xb5421982390ce9 0x1c341ad83570682 0x127c6a988cb079a 0x354e496856f0aea) (w 0x355621a84390a79 0x232c6aa810d1a71 0x354c36486cb121e 0x10e469a4d53925a)) (q (w 0x34ec4874d558876 0x355e6a488cb0da2 0x355c69d8545121d 0x354e2b9856f1aa6) (w 0x10ec21c8d310d49 0x245c10183331a63 0x238c2b8856f1aa6 0x15bc2b885fc9ab3))) (q (q (w 0x353442c4d5b8406 0x10e435283311312 0x272448786db0876 0x24a44968d290d9e) (w 0x35644658d5b0e3a 0x15bc2b98d53122e 0x2cc41af4d5391c6 0x10402186cf0cee)) (q (w 0x10cc0d28d29014e 0x5e41e581ff145a 0x24a429e810110b2 0x15d424f84350872) (w 0x349c48941798ade 0x5e44e4890e945b 0x24a20bcc56f0ae6 0x1512598c91b0c8e))))) (q (q (q (q (w 0x34c26acc56f0ae6 0x150a6adc33303e6 0x356c4654d5d88ae 0x238c2b7857102f2) (w 0x24b20bccd53106e 0x35643648d559aaa 0x238c1998d2b121e 0xd7a6adcd53106e)) (q (w 0x2164376858f1546 0x1a94198817702fa 0x152436d843b0872 0x15cc69d890f0da2) (w 0x19344584aa38ade 0x243c5ee8d389abf 0x24b41e686cb1a7a 0x10d46ad88cb1546))) (q (q (w 0x5e448b856f0ae6 0x232a0bccd53106e 0x1b24365890f1aa2 0x3312551c92d0872) (w 0x246a69ec90f1a96 0x151469e4d4b88aa 0x2a8e551856f0ae6 0x34f61d281d11485)) (q (w 0x17ea6a8c3951485 0xc5c409851703e2 0x15bc2b883eb081e 0x354e55189171252) (w 0x204c6adc5170bf5 0x15c40bb8859039a 0x245c6a981c50ade 0x5e447c88e31546)))) (q (q (q (w 0x5e46a488e282f3 0x34e66a68d389547 0x2a8c46586d1121e 0x35644874aa382f2) (w 0x5e60bc8aa31a72 0x2962551c22f06ad 0x1e1a69cc439086e 0x26641cb81270eaa)) (q (w 0x44006892310fe 0xdac198835a9a9b 0x21fc1518757024e 0xe54008800d1246) (w 0x304c6a688cb0d96 0x534206840f0576 0xe04616400d925a 0x30b621d84390023))) (q (q (w 0x2fbc19886ed06bd 0x216435286d1170a 0xeb436d88cb121e 0x304c0068d4d1a76) (w 0x244c0a6843b0872 0x30b420782bb072a 0x2240b0400d881a 0x216440981730866)) (q (w 0x4d40e281d103b2 0x2e141f5800c970b 0x34e448988f9122e 0x6a006c8e3122e) (w 0x15845c2c5fb0a22 0x17ea6a9c1350bba 0x10ca6b0c5db0a16 0x316a6a9c9251aa6))))))) (q (q (q (q (q (q (w 0x358e3058c5b8da6 0x354c012851115cd 0x247a6a9c9251ac2 0x359e4948d658c86) (w 0x15526a9c1ed1aa5 0x5826b4c439086e 0x4540b14d6b8122 0x354c4898d691adb)) (q (w 0x354e0bc800d03da 0x10ca6b7c27f0c69 0xd426b8c0250036 0xccc6b9c10d074a) (w 0x35de2bc8c389aeb 0x1afc310803d02d1 0x117c15485470cee 0x5e421981ed0302))) (q (q (w 0x11542a34d798d9a 0x1b346bc80ed1af7 0x16b42d886471236 0x354c6bb890f0b5e) (w 0x2982006c929001a 0xf2c0c04d538d9e 0x192c4584d778712 0x35f60f581629af3)) (q (w 0x7ac5aa4d7f81ca 0x360068d7f0866 0x32d26bfc6d30abd 0x246c36984710c16) (w 0x22c4322864b123e 0x360e16a823a9b03 0x5a26c2c3d30e15 0x26c0b24d8783d6)))) (q (q (q (w 0x361a6c5c8b11b13 0x16246624d8d8136 0x7dc48b88591b1f 0x244a6c8c90f0406) (w 0x1b4c4dd4d938aaa 0x36566c089129377 0x150c25e84e91ae1 0x249410186030bfa)) (q (w 0x8bc6938d949b2f 0x2cc4471800d106e 0x36666bb83569b2b 0x247a6cdc63f1235) (w 0x3945168d9b1376 0x36026cccd9901da 0x36546cc8d771546 0x3441b88e302f2))) (q (q (w 0x35dc075835c9aef 0x5e46ca8d990d9e 0x28b4006883711c6 0x35de471800d106e) (w 0x247c61d81af1375 0x1c326c0c5290c7e 0x243a6cac6c90b7a 0x349c69589131b02)) (q (w 0x232c471800d106e 0x15126c0c91b1aee 0x366e2948d998d9a 0x349c4898d2b121e) (w 0x10e436c86a49b3b 0x1dcc1124d9f8876 0x29cc3a182731b43 0xebc0638711013a))))) (q (q (q (q (w 0xd440c885ef0bea 0x72c4ef86a502ba 0x36742bc85af122e 0x124c21d80070872) (w 0x216407f860d02d6 0x34ac48786cd1b3e 0x26ec6b240078666 0x72c0ab8115013b)) (q (w 0x1c38e8929122e 0x243c294885901fe 0x2c3469389131a56 0x34ac48785290d9a) (w 0x36046aa8d271226 0x20dc6bb88cb0666 0x290a003c8e3001a 0x20dc42c81c9075a))) (q (q (w 0xd7c3608aee818f 0x1b3c22f8c5d0332 0x35845c2416b8472 0x15e448b85dd03ce) (w 0x5ac4878cc51a76 0x244c49281730866 0x23e406388371a4e 0x64667a86fa82d7)) (q (w 0x117c10b8c5d0af2 0x1b340b98433069e 0xccc1d38d2b121e 0x244c063816b1196) (w 0x2cc441b88f91a4e 0x1c496800d02f2 0x3ac50640c791c6 0x40429e416b8d96)))) (q (q (q (w 0x10341ca835a8333 0x1b2c47183eb11f2 0x124e41b88f90392 0x18723a1c60b14ad) (w 0x124c42c4b0d88aa 0x31c003800d02d6 0xe944d140eb81d6 0xccc0b9885902d7)) (q (w 0x2e163648bb08927 0x20dc07584931195 0x1c47c88e3001a 0x15142948a2c81d7) (w 0x2162249c6c90b5e 0x232c29e8101141a 0x20dc21a84391a56 0x283648786c30d5a))) (q (q (w 0xcc41b58115137d 0xf641f5835b0d6e 0x1b2c29e810110b2 0x34ac69388cb1226) (w 0x243c50684350872 0x124c471883711f2 0x1c471800d106e 0xaec1dd4493818e)) (q (w 0x103460989bf985a 0x2f741f58a0d881e 0x248c43f8a2d9a56 0x23e40eb86eb086a) (w 0x27f442c4cf5906e 0x355669c89130a52 0xd6c465833302d5 0x60c0c083910712)))))) (q (q (q (q (q (w 0x1b2441b88f902f2 0x124c48b8cf5121e 0x238c006800701d6 0x33d44878d55018e) (w 0x1c0638493122e 0x582003c8e3001a 0x157a006c1a50076 0x17ba063c55d09de)) (q (w 0x16cc48b80eb83ae 0x7a4525416b8af2 0x1514262854682f3 0x124e63c85448723) (w 0x10b2262c3050521 0xc4c2074c7997c6 0x355623889fe99eb 0x244a6b0c5c513a1))) (q (q (w 0x19c2ae4d658bba 0x11e42ad4d778ab2 0x1a2a6c0c021028a 0x13a40104d9d89ea) (w 0x368e0f385fc9b3f 0x27426d2c4550c31 0x1b346bd4da78b9a 0x36a62e289cc9af7)) (q (w 0x14a42a285790bde 0x35dc6b0892c9b57 0x14a46d586a70d92 0x30fc4df4dad83ae) (w 0x248c43f840f081a 0x34ec69b8d2b07d6 0x244c0038dad121e 0x238c41b81d71a72)))) (q (q (q (w 0x30363648c0c937f 0x7545494daf8a52 0x69405188131b63 0x34dc2bc885907a6) (w 0x846d7890f198a 0x17142b881a90bc6 0x179c38f89cd124a 0x36ce22784869a6f)) (q (w 0x34de47c8d371251 0x34da6d4cda912f9 0x34e44898007137e 0xd9c35249bf906e) (w 0x36bc49686db1b52 0x27342b885e30042 0x34de21d8439124a 0x8428380a31025))) (q (q (w 0x24942e285e30be6 0x26ac5bb82b49b53 0x2b0a5bbc9251106 0x36a45bb82db05a6) (w 0x5d40bb86cb034a 0x232c0a783d303ca 0x14f42bc892d10b2 0x34ec4948bdd1a56)) (q (w 0x10e469b890f198a 0x2b0e08a88f9086a 0x248c43f8d3b1459 0x26fc56181d7086a) (w 0x238c0038d391226 0x15d40c04a2d906e 0x34dc48745758dce 0x34e448989bf145a))))) (q (q (q (q (w 0xeea4dfc00711c6 0x30b415d85891a9a 0x103c2068c391826 0xfac0a6892310fe) (w 0x1b246d5890e945b 0x1bac4898a2d121e 0x2b0e29489fc945b 0x2dde2f384050e49)) (q (w 0x30b609c80851359 0x23e269bc9ab084d 0x244c09c8b771afa 0x35361d9835096ef) (w 0x1c69c8b77137d 0x2dde23989fe937f 0x826d4c08502c1 0x272423c83910ade))) (q (q (w 0x1714465855b0da2 0x249436d89d11a8e 0x216223cc5290272 0x24b45168ac303a2) (w 0x30b447c854d08f2 0x6560ca816288f3 0x246c23e863f123d 0x28b635386c70abe)) (q (w 0x1ac436c8a531aed 0x280a516ca2d0e12 0x4e40ca8a2d0d76 0x23e461c8579000e) (w 0x30e42c4885911c6 0x11e44878d3b125a 0x26fc4718007185a 0x11e669d892c832b)))) (q (q (q (w 0x654501cd391225 0x28b66bd891a832b 0x84616c5e31399 0x24942a3844f1ab2) (w 0x20dc69389130a52 0x35666a4892c9873 0x30e436886c91196 0x34ac5b288ca9873)) (q (w 0x24b421a843907a6 0x2f7442c4b659a76 0x2d96487843516ca 0x2d926bbcd2b1195) (w 0x243a5b2c8371872 0x30e636486cb1aee 0x24b26a4cd491195 0x243a6abcc391aae))) (q (q (w 0x349c4898d3b1b5a 0x20dc0038b6511f2 0x24b447189bf032a 0x1ac423985629aef) (w 0x1b6452981450d76 0x17ba529cb6511f2 0x131c0104dab8af2 0x34ac48785e318ba)) (q (w 0x36ac4fa87051196 0x36ae2b885c5124a 0xe24010816b0e11 0x15c46d581810bc6) (w 0x75c00e89250b8a 0x15bc2658d8082d7 0x354449287090e0e 0x35dc529816b03ae))))))))) (q (q (q (q (q (q (q (q (w 0x20dc5b288f91aae 0x1c47189bf032a 0x734207416b9406 0x35a21c4c317032b) (w 0x1c742fe456f822a 0x131c6cf49bf8406 0x294e38286030bfa 0x28325b2c6bb0e11)) (q (w 0x28361f5892310fe 0x10325c3cb870e15 0x17744e64d518392 0x35de69389131aaf) (w 0x35dc41b81ed1a0d 0x238c003816b122e 0x5ae6b48912800f 0x35326b4c1150272))) (q (q (w 0x14442fd4d4d8666 0x144422884889aef 0x367e33d89c69b03 0x36ae2bc85b11989) (w 0x67a6d6c3cb1545 0x150a6dac1ff0796 0x36e64878db788aa 0x14f408081e710b1)) (q (w 0x2f4a6ddc4350872 0x2f4e22b816500ce 0x4bc1a0853101dd 0x158450e80209b7b) (w 0x34940f68836943b 0x15126dfc439086e 0x846b84dc18a5a 0x360450e4d71924a)))) (q (q (q (w 0x2876042813908e6 0x2146df8d6902c1 0x35a64928a1d1226 0x18746c0c2db0ced) (w 0x371628584909b87 0x370c35c85a30aed 0x10cc11c80470c3e 0x1c6de852f0bae)) (q (w 0x35a46e28d710d9e 0x8bc6af4dbd91c6 0x11fc305861f1b8f 0x3714367848d1b7a) (w 0x36f647189291ad2 0x36f46e2c5110921 0xd046e3835c9b7b 0x1b3c6de84590866))) (q (q (w 0x35a647189291ad2 0x357a6dec52d1af5 0x35a64948d690136 0x2fb26e3cd2711c5) (w 0x2fb66e38913000e 0x370a6e4c60b0c3d 0x10cc261823908b2 0x6742ee8d570bf6)) (q (w 0x40442c819f07b2 0x36ec662853d0af2 0x10e46e3891317da 0x20dc29a8007086a) (w 0x1afc5314bed9ad2 0x150c6bd8cf30b5a 0x1b3c5f6890f08aa 0x177c2fd4bed924a))))) (q (q (q (q (w 0x289e2eb8a269ad3 0x2fb64948bed1a51 0x5ae09a811502d5 0xee056803b02c2) (w 0x244c2eb85db1ae1 0x145c2fd85c50aa2 0x36ee21c84370076 0xc5c6e1c3eb0815)) (q (w 0xe546dd80a31026 0x7e40ce819f05ae 0x14f42bc810d10b2 0x10e46958837198a) (w 0x243c4658007086a 0x371e49488e317da 0x1c0cf83d31ab1 0x23e44718bed1196))) (q (q (w 0x14f26accdab1b8e 0x36ae21a8439021a 0x36ac42c81ff1ab1 0x232c4878dc711f2) (w 0x15446b24d5997da 0x10dc6988dc78b8a 0x34c62d883330872 0x6741ed84c91b75)) (q (w 0x16c40038543033e 0x14a45d84dbb9ab2 0x36ec41b8d251226 0x356421c84370d92) (w 0xb5c4c24dbb91c6 0x145c2a1819f033a 0x36ec4968d610bf6 0x238c0038d3111f2)))) (q (q (q (w 0x35642d88bed1196 0x294c6cb4d3183ce 0x2ec441b852b0406 0xe541a880ff0a86) (w 0x1b6c49686c90e12 0x294e36c8333124a 0x17f42ef85d91ae1 0x150c41b84bd03da)) (q (w 0x23e41d2835101fe 0x294e6a3833314a6 0x180c2fc8dbf1ac9 0x10dc6e34a5394a6) (w 0x33c6764d658872 0x6ec0b0805709da 0x7b46b285fb02d6 0xe941a880ff106e))) (q (q (w 0x1c5298d2f11f2 0x34c442c8d590666 0x238c5f688cb1a8e 0x33c2d78d2c819f) (w 0x232c4718d591a8e 0xeac54640cf97da 0x2a361998d3294a7 0x1b6c5934bed823e)) (q (w 0x34b61648ace964f 0x26ea697c3a7069d 0x26c4884d318a62 0x35663a587969223) (w 0x35ea6b2c60b0c31 0x243c4898d978a52 0x245c4718d3b1a4e 0x16f42a04dbb819e)))))) (q (q (q (q (q (w 0x24b461c84550a52 0x238c69389131b76 0x33142bc819e9b7f 0x23e442c83d31b7e) (w 0x1c0e281d70396 0x33c48b8dbb125a 0x79450688f89b7f 0x232c42c83d9033e)) (q (w 0x33146958bdd0af2 0x24b40038435121e 0x238c06789171b76 0x11545914a0d9b7e) (w 0x30e46938913141a 0x34a44718dbb125a 0x191c5164a0d9252 0x85c30e4a2d8a52))) (q (q (w 0x28b651689289647 0x245a61cc09b1af1 0x35e60678cc59a72 0x10ca516ca2d1226) (w 0x10ca6ddc139025e 0x36ec2af80ef08e6 0x36fe5068837000e 0x10ca6e3c0850865)) (q (w 0x243a6e5c083011e 0x10e42bc8a2d0a72 0x9741464a2d886a 0xa445308dca9b9b) (w 0x35c26e7c22f0d9e 0x14ac319848f09d6 0x2f4c22786b50d7e 0x247c04d85431392)))) (q (q (q (w 0x20dc51688830c7e 0x274c21949c9941a 0x372c577833f051a 0x29845bf835d0596) (w 0x246c1178aa31b9e 0x34ec48786d11392 0x33c48b89251106 0x27264968a0d106e)) (q (w 0x192c69d8db91235 0x33c48b89c91162 0x18d24e4c92d145a 0x27246a449d384ce) (w 0x20da4e4c92d11c6 0x363a5e9ca0d03c2 0x34ee06789170a6a 0x3172239c47308c1))) (q (q (w 0x27c6df4c5d88aa 0x19bc35986c10076 0x85c0ce861d0c3e 0xe541ed834f17a6) (w 0x36ac42c8333000e 0x283441b8c5d121e 0x2cc44e486c711c6 0xee5168d791226)) (q (w 0x101401d87250e11 0x33c4718d470db2 0x28b459889c90d8e 0x36441e9819e8077) (w 0x36ac42c803b11f2 0x20dc62e890f000e 0x2cc44e486c7141a 0x1e5168d791226))))) (q (q (q (q (w 0x21641ec8aa31abd 0x243c00388cb1a76 0x2724363892918ba 0x28b46bc89131662) (w 0x11646dd809c800f 0x24a45068837000e 0x1e6bc89131662 0x35c40428cb70ab5)) (q (w 0x11446dd843318f6 0x2cc4492888308b2 0x14bc2988a0d106e 0xee6bc8913000e) (w 0x11ac24680911b8d 0xec30c866f1ae2 0x1c35f85310a5e 0x35e44898b310d8e))) (q (q (w 0x1e50688371392 0xee29785e10ab9 0x27624684711acd 0x14c44dd8645123d) (w 0x26c04288b10866 0x276003813b013a 0x592067c52f0ab9 0x4ec04e88e38122)) (q (w 0xd141bb409d800e 0x187c6c186189393 0x280a506c6ad0d7e 0x26a2516c917013a) (w 0x28b404e89130ade 0x15be0f68162813b 0x2442194a2d945a 0x2745168059025a)))) (q (q (q (w 0x96c146409d800e 0x2cc609b8da8945b 0x187a5e9c13719ed 0xdea62ec60b0462) (w 0x96c4584cb78dae 0x1c31f864b123e 0x34ee04d89a899ef 0x26c2484d498266)) (q (w 0x16bc36485409abf 0x35c612d83769acf 0x5943768483167d 0x2f4e09d86d717a6) (w 0x17ea6bcc33106a1 0x282431c4d838b8a 0xddc48f88b10d82 0x246c67b863f0c96))) (q (q (w 0x1c441845508ae 0x18fc6a54cf7813a 0x1c67b86d5123e 0x115c48a4cf7813a) (w 0x274441800719ee 0x352e09d89ba99ef 0xdc41a182ff0569 0x220c12d822b06ee)) (q (w 0x2f4a6c7c007124a 0x296448989bb0d86 0x2740038439086e 0x274241816497a7) (w 0x1c48a8bd29b23 0x23e25e9c09d1106 0x80c13e88130626 0x5940b1806d012e))))))) (q (q (q (q (q (q (w 0x1b546c886390482 0x2744418007122a 0x182c10b8bd3122e 0x23e40c7840c9027) (w 0x7e4101853910b2 0xf8c50d8163038a 0xd1459f83751226 0x364431c82650866)) (q (w 0x33dc48784350872 0x1c48a860b0daa 0x280a5e9c09d1106 0x2b3c363838f0a62) (w 0x11e4003860b124a 0x364431c82650866 0x24543058cf7121e 0x245c409809d1106))) (q (q (w 0x10ce00386d517a6 0x363c1a28dcb0519 0x22c412d863506ee 0x27444189150866) (w 0x116430580070daa 0x1b3c1ae409d813a 0x362a23cc33d0867 0x4ec6c948138c8a)) (q (w 0x10e421b8813022a 0x27604e891f000e 0x5920b3c09b02cd 0x30e40b248139222) (w 0x2760b5809d1236 0x11e20b5c2d30475 0x24c1464883845e 0x24564ca836c9223)))) (q (q (q (w 0x8400d80250fc9 0xe1c1b94a039276 0x2af455d83e10d4e 0xcf41ab835d0596) (w 0x157423e8cbe97a7 0x1a2a61cc6d30ab6 0xcfc1ac4cbf85ea 0xc7c4ee4cf7845e)) (q (w 0x362e36a837293bb 0x12626c7c51d0aa9 0x31aa6c8c4bb0aca 0x1b5453c4c6b8da6) (w 0xfbc1f889e694f3 0x36ae2c385ee9b27 0x215a6dcc0450475 0x182c48e4dbb87b2))) (q (q (w 0x2eae2868baa9b7f 0x324615a83c71921 0x371e07d810f0e6d 0x6c01080251071) (w 0x14bc5134dcb908e 0xe340c04a278b46 0x142c2888020871b 0x47c4ca836a9b9f)) (q (w 0x374e1c382b49ba3 0x375643585bd1279 0x32ba6ebc0ff020e 0x2e42657c96f0036) (w 0x1cdc6c84dd994ae 0x1bdc1a886f5006a 0x4cc1b84ddb869e 0x16ec2d48cae9bbb))))) (q (q (q (q (w 0x233646683509bbf 0x1bda6f0c6db1481 0xc9c1454de38762 0x27126f2c08b0452) (w 0x305411249c58b5a 0x1e1c39987730246 0xb0c37d4de78f16 0x15526f4c3b1069e)) (q (w 0x37ae091836d00aa 0x1f726f6c4d508d1 0x173451a4def8682 0x82c6974df187d6) (w 0x2a1c43d4df3840e 0x21bc44188929beb 0x157a6fbc6450c7e 0x1b445df4df98276))) (q (q (w 0x27a60a489e8977f 0x37ee09b812d0fb9 0x225a6fec63f1125 0x1ab40774dff8c7e) (w 0x380e0a187dc9c03 0x38162e681d50be5 0xa22703c3f9141d 0x147469a4e0985e2)) (q (w 0x1b443658887114e 0x221a69ac20d0416 0x15e42ca851b0a8a 0x213436d8a4d0d4a) (w 0x82c1e28abd114e 0xe54106889d040a 0xdc409e8e029c17 0x8b470582530802)))) (q (q (q (w 0xcf469a835b06ba 0x1f7411682889a6b 0xbdc1b9814105e2 0xcf436b89e904a6) (w 0x2f0c5e982889c07 0xddc0a087dd045a 0x1b5c4f4889d040a 0x225a4f4ce03067a)) (q (w 0x222c4f4825b1bee 0x9845a449e99a6a 0x2f4e32588929693 0x2e3269ac64510dd) (w 0x1ec43fa4b8d88e2 0x380e32688a29bef 0x154a4f4c9e910de 0x1dc0ae49c19382))) (q (q (w 0x82c1048a549c17 0x383e361835c9c1b 0x6c01080250fb9 0x277412b82889c23) (w 0x225c1178cf7056a 0x228c326864310de 0x1b2c44e82050ce2 0x47c1b64e13879a)) (q (w 0x385e11a8ace9c2b 0x295a70cc1eb0855 0x191c4494e1b8d7e 0x387e326886e9c3b) (w 0x17b25bec22f16f9 0x89c1444e218af2 0x389617a898a9c47 0x38364f48e0d10ed)))))) (q (q (q (q (q (w 0x21bc4498e1316f9 0xf34451864d0c8e 0x383443d4b7d8d96 0x14743524b7d96fa) (w 0x2ce2709c20d0416 0x3852713c6db0b9a 0x1c5270ac20b0412 0x266a714c6db0b9a)) (q (w 0x13d4010499b8b0e 0xd645b58dee9c57 0xa4412e82571576 0x21ec44e82050512) (w 0xc9433b4def9c1a 0x186c30f8def08a2 0x3874367860b045e 0x383443d8b7d1146))) (q (q (w 0x146c5ef87149bdf 0x19e403286db0d4a 0x82c31c8633196a 0x1b4c5be88a7041a) (w 0x2df66f7847113d2 0x21bc5be860b17a5 0x80c5844b7d9bde 0x2f7e36d8e1297a7)) (q (w 0x45408f8d7d1055 0x21dc105820906da 0x222c706887b13d2 0x14b45d649e996fa) (w 0x2eb60f58d3696fb 0x34de36783bd19ed 0x1f726f7c1c702b9 0x1b3c5308b7f16f2)))) (q (q (q (w 0x2774144829100b6 0x21ec44e82051a6e 0x225c69a822f1c1a 0x27a444b8dfd13d2) (w 0x2986584886e93d3 0x21ec42681f70c96 0x27a443983a70766 0x82c6bd8893069e)) (q (w 0x2de64f48873040e 0x34d64f48df310e5 0x22742dd85a91c21 0x37f60a785569be7) (w 0x182c706c643112d 0x224c36684550c32 0x15e437986610cc6 0x384c6cc8e1c9c27))) (q (q (w 0x834352851b1146 0x18e2709c20b110e 0x38be12e8e2d88ea 0x2c62709c6db1c25) (w 0xdb443b4b1988c6 0x38ce26086189c63 0xdca5efcbdf1c25 0x2b844394e138686)) (q (w 0x15e45714e3593d2 0x2a2e54589dc95c7 0x38de42683a5069d 0x82c10181f910f6) (w 0x38e64f48873040e 0x38ee26782db0ce9 0x2986451864d14c1 0x38e671a882b1c72))))) (q (q (q (q (w 0x59a71ec13302bd 0x16146104e3f822a 0x38d4530882a9843 0x81c105835294c3) (w 0x2982720c9e910e6 0x223c544884d03c2 0x147471a882b1c72 0x2132530c9e910e6)) (q (w 0xe541d287090b7a 0x390e35d85489c73 0x21ca722c5bd0e11 0x38e636489e91c72) (w 0x14b40bdc17b01dd 0x20c4ee87dd068e 0x8140af8427011e 0xe5470f81eb113a))) (q (q (w 0x81c10588a3069e 0x27a44398a61110e 0xc8459b43479056 0x4541a38df4966f) (w 0x824691836d07c6 0xd1e4f488730416 0x1b242d78b651761 0x37d635d89fc96cb)) (q (w 0x229c1d28e39109a 0x21cc530888717be 0x35640894e1f93d2 0xa5400780050772) (w 0x6245784d598542 0x387c6accd59031e 0xd3c1a98bdf14c2 0x27a443982070416)))) (q (q (q (w 0x38e627486029c3f 0x223c1a7839516c9 0x229c103820b1c3e 0x21cc530888717be) (w 0x23c6fd4e1f93d2 0x38da6fdc16902c6 0x19344378dfb03f2 0x82c38e887b1146)) (q (w 0x21cc5ef88a7040e 0xd1c43b882b13d2 0x2f7c6ac4dfb9c3e 0x1b843524d5994c2) (w 0x387e106820b0a46 0x49620381251469 0x1734007800b0be6 0x391e259859e9c6f))) (q (q (w 0x38dc72381250bdd 0x1d443ec85cd1c3e 0xe9408987490e9e 0x223c720834f1ab2) (w 0x1410583471bf6 0x2f7c103800f0016 0x164f4887314c2 0x2ec2005c5cd01d5)) (q (w 0x221c364800f8a36 0x3ae5ef88a714c2 0x19344378dbf1c19 0x133c16d88a30cea) (w 0x154436c84631b2a 0x21dc10680eb0d4a 0x16f40f381a51c2a 0x2f7c4538a61110e)))))))) (q (q (q (q (q (q (q (w 0x82c103834f072a 0x21cc72080ff109a 0x702075c00513d2 0x27c05c87dd0286) (w 0xad418b8401100e 0x365420782db1146 0x227410286d90e22 0x67c0ba8173034a)) (q (w 0xd3c1ca85bd03ce 0x82c10389e910e6 0x3c35241258b8a 0x21dc364820d024a) (w 0x229c53088871c2a 0x3fc426820b17be 0x144f488731c82 0x10040e0400f81d6))) (q (q (w 0x1f7415a8143016a 0x74c403809f0142 0x5d407585c5001e 0x79c0d2819f02e6) (w 0x21dc1ca800b111e 0x21342de8e15069e 0x8141058e4101fe 0x2f7c4538207113a)) (q (w 0x27a44398a61110e 0x31e44c240b5800a 0x1aec16d83fb0a92 0x1c24385817510ee) (w 0xf4c0d2819f1c2a 0x81472080ff109a 0x27a443986c9113a 0x221c2d7871d000a)))) (q (q (q (w 0x7cc5ef88a714c2 0x1e741f98982824b 0xee40a787950aa6 0x3fc70a834f0bde) (w 0x49444785cd1c82 0x81c10580b510f6 0x2f7c150829b052a 0x2d600289e910e6)) (q (w 0x17cc0a783f31469 0x1e6c3ce87d71c8e 0xa6c14a83b90f2a 0x17345308bdf0542) (w 0xa564f4887301fe 0x318426a869d14b1 0x12cc3e887850537 0xa540eb85f31c8e))) (q (q (w 0x3fc70f8e15069e 0x81c10585cd1c82 0x29845ef889b10fe 0x2d400289e910e6) (w 0xa8636a8b48852b 0x5d44498897056a 0x191c32186790142 0x12cc34c81a5033e)) (q (w 0x21dc1ca84090976 0x38541a787851146 0x21342cd88070fa2 0x17440e281c903a6) (w 0x21ec075800f0ba6 0x15e414a888f024a 0x2274102820b016a 0x2f7c44d887f040e))))) (q (q (q (q (w 0x144f4887314c2 0x3e1a18b68800b 0x1b042ab8b5b1381 0x1b541b88373022a) (w 0x118c24640b58b9a 0x496047816881d7 0x38c214ac89d1c21 0x26d21a3c1150276)) (q (w 0x24424644098c16 0x4bc698459b88b2 0x27fc2978e2a8e9f 0x4e45ba89bb0ab6) (w 0x18cc2cd874f0fba 0x2274369860b08e2 0x14be70680051116 0x222c1058209068d))) (q (q (w 0x14bc70e4347800a 0x262c1fc868a8a5f 0x34041bb837108ee 0x166e09d86d704b6) (w 0x2682297c52f1145 0x2b8444347518a52 0x1e6e4f488730b7a 0x81c1058395069d)) (q (w 0x18ca3cec9e910e6 0xad414a84770d0e 0x1e7438586710cde 0x1b9c3728643112e) (w 0x227410286b10d72 0x1e6c45180051116 0x1c2214ac52f1056 0x1e6c36382950f3a)))) (q (q (q (w 0x185a14ac52f1056 0x14a43648549088a 0x81c7208107110e 0x21cc002888b041a) (w 0x1e74385866113d2 0x20ac3cd82951126 0x3fc720420d8a5e 0x14bc415820d109a)) (q (w 0x2e1a106c9e910e6 0x83445342958b66 0x2de23cecd35041b 0x1444588870a52) (w 0x2d345a08a8a8fbb 0x81644e8205174e 0x21dc6918b8f069d 0x21cc103820b040a))) (q (q (w 0x7dc701886f13d2 0x21cc589884d068e 0x1e7443d820b13d2 0x2b844154205841a) (w 0x8164f48873040a 0x383400284091115 0x228c70e8e0310de 0x348c1f18a988813)) (q (w 0x21ec1ca840910ee 0x3fc4268d35069e 0x21cc103820b1c82 0x832103c20d13d2) (w 0x814103882b0fba 0x228c2cd8e0c840b 0x3662103c0051116 0x228c38f8e1d0b62)))))) (q (q (q (q (q (w 0x222c71a88870a52 0x390407f884d000a 0x21cc103882b040a 0x1e6c4fd420d93d2) (w 0x390407f884d041a 0x20ac71a88870a52 0x222c4f48873040e 0x37fc4494207800a)) (q (w 0x221c2948d7b18d6 0x20ac71a80051116 0x8241b681151afa 0x81e10388770416) (w 0x1c8a106c3471b11 0x37cc2a286c90bba 0x1b5c2ae855f09de 0x82c1048a5510ee))) (q (q (w 0x221c294887b040a 0x816002888b1c6a 0x81452a814710ed 0x83441580ff109a) (w 0x14445820b0412 0x27a4439820710f6 0x365c44342059c82 0x14bc449882b1c6a)) (q (w 0x222c102886f0c96 0x27441b4005800a 0x81621d87ca813b 0x1822103c43b0f8d) (w 0x133c6c042098876 0x836693809c8417 0x2d9a1a3cd2b0139 0x1b5c68944098daa)))) (q (q (q (w 0x14be3288d908877 0x2df22cdc6cf19ed 0x164466546098046 0x1e6e00a892e8e47) (w 0x33523cec6d11981 0x1acc31d47c783c6 0x21c3cd46378c6e 0x1e6e2c88c7c8c77)) (q (w 0x1f2e322864b12b5 0x2f3a3eec21d13bd 0x2cfc36b855f1472 0x20ae1138c4a900f) (w 0x20de2bd85850931 0x3f600280fd181d 0x1b242de854b13e9 0x21be0a388e0909b))) (q (q (w 0x1c2c439ce3b0349 0x21ee10386a490ef 0x1ea2111c22306a5 0x145c30147a9800a) (w 0x149408c855490ff 0xdf41bf8368910f 0x223e08f81589117 0x31a2449c5cd0aa5)) (q (w 0x4642a9489792be 0x20c12c828c9137 0x70c0f08180913b 0x160429c48a38382) (w 0x1439b87a90932 0x48419d836c914f 0x16445558538925f 0x1c9c3a48110930b))))) (q (q (q (q (w 0x4bc0b149b5800a 0x27d6101816893d3 0x27ee5df86c31865 0x152251ac64712dd) (w 0x1274254843d0b86 0x298612a82868b87 0xa1620f828502d1 0xa16142809b051d)) (q (w 0x20c4ee8a610569 0xd0424985c30956 0xef41e582130d86 0xd5c1ae83c9079a) (w 0x361a2e1c9fb0da2 0x341a140c5c30502 0x1b0c2a3843d03d6 0x83c4fd835b0682))) (q (q (w 0xa0414286d10b86 0x38e42fe42818b86 0x48409189b4850b 0x16dc38645c3823e) (w 0x29861fd837093f7 0x2a2e2b385690bd9 0x1f0254cc69d1a29 0x74c66c45698ad2)) (q (w 0xbf416b8dd28f83 0x6f44f2819d033e 0xda4028812685fb 0x1a42ad49e586d6) (w 0x1742ad4ae180ca 0x4fc61c4b4980b2 0x5e01180170bba 0x2cf636984711679)))) (q (q (q (w 0x2d6e37085d10e29 0x11a24c8c9910e2d 0x174c4f34b678f6a 0x1c3a5bcc0050ba2) (w 0x143c00d470f866a 0x1afc2a44b7d8a2a 0x12cc2f74b878d56 0x145a34b8f8be6)) (q (w 0x239600288e4968f 0x4a393c0050e4d 0x143954013800a 0x297e0028a5e8e57) (w 0x1cb239bc0050e6d 0x14399472d800a 0x1e2e002878a8e67 0x1e1a0c9c0050325))) (q (q (w 0x143984787800a 0x1e0e00287828e63 0x311a151c0050545 0x145f84bb1800a) (w 0x2f7e0028c8c979f 0x320a4f3c00513cd 0x141dd4bf1800a 0x303e0028c4c8777)) (q (w 0x334a5f2c00517c9 0x146c94c47800a 0x233600288cc9897 0x371a626c0051bb5) (w 0x146f34c69800a 0x31e61d38a4c800b 0x31f60418259051d 0x320e399877f049d))))))) (q (q (q (q (q (q (w 0x3236476863f11dd 0x2512660c7890fa9 0x1e2a665c9430e86 0xc3c4f34cd38e66) (w 0x182c5eb430f8a12 0x1e4393873a99ab 0x89439987748e77 0x33de2e9871a99b3)) (q (w 0x34062e3857b0bdd 0x9400d802110b5 0x1cdc24c4d1392aa 0x16fc2d58dca9a2b) (w 0x349e0e88ca49a47 0x92c695c3f114e5 0x1b5c0a0855c8497 0x6a40d24d318a62))) (q (q (w 0x8741a941a38346 0xa3c01e82888353 0x28c635e8a309a6b 0x356608380ff10b9) (w 0x360616d82d90349 0x18dc557c211155d 0x1e143e885989b0f 0xd4401a8cd89b23)) (q (w 0xb3c2164cd9869e 0x8dc30e4d9385b2 0x271c1748a729b8f 0x16442c08c4b13ce) (w 0x275a6e9c3b1073e 0xabc1ee49d78e56 0x11f431c4ddb854a 0x26d26f3c6d304ba)))) (q (q (q (w 0x171c3dd49b581be 0xb943424df38b96 0x35c636a8d709bf7 0x37fe199811f06d5) (w 0x25c07280ad0335 0x341c0b481630f4e 0x434423886916aa 0x380e25082ab020e)) (q (w 0x2304706c64d12dd 0x18d270ac32b1c23 0x187430c827f0d4e 0x3854197853d088a) (w 0x380c62d89490a3a 0x1964158865b0556 0x257c20984190cba 0x1b5466a4e03946a))) (q (q (w 0x161c38589729c2b 0x369270ec6590af2 0x369632e86590d9a 0x24ec70fca3512be) (w 0x2f5a701ce031c57 0x118c31b4bd78daa 0x197432d8d6e9c63 0x18d403486329adf)) (q (w 0x38d635b865d0cb6 0xd6c3678a35112d 0x104c25584a70942 0x11a271bce0311b6) (w 0x38da71cc7bb0f62 0x35bc4e94e359c6a 0x1adc19e8e3506ae 0x196c70188db1c6e))))) (q (q (q (q (w 0x104e209865d0562 0x25ba4e9c21d112d 0x104c4b38e038c86 0x38d632189668827) (w 0x56271bc24714e5 0x199c4f34e3b820e 0x392604889f49c83 0x225a725cbd30501)) (q (w 0x363c49d8da50c8e 0x47c25584a70942 0xcac061814a9c9b 0x104c25382b104ce) (w 0x18403281c08297 0x24542e281f30296 0x393423186370482 0x316c4a488f3023e))) (q (q (w 0x104c70189670cba 0x12ac6e5896f0cb6 0x23020a5c4a1094e 0x1b5431a825b0c9a) (w 0x196c32e896f0296 0x38aa0a5ce0312ce 0x1b54319846315b2 0x196c32e8c5b1292)) (q (w 0x38c2133ce0312ce 0x47c48a85570482 0x344c2e6826711e6 0x197462d89490296) (w 0x128425384ab1b96 0x52e32d8e0312ce 0x155a133c11f1229 0x1cdc5b34413823e)))) (q (q (q (w 0xdec2318ade96cf 0x393636a863d15bf 0x393e4b98d9510d1 0x39461b686a31a49) (w 0x96c23188f3023e 0x252431a86330482 0x394e32d865d18b6 0x187430c86a71add)) (q (w 0x344a6b7c65d0cb2 0x80c212841f1c3a 0x35bc222853902d2 0x52c6d2893b0136) (w 0x129c2558e0312ce 0x36e430c414b8942 0x14744a444258c36 0x230449d8c5b0296))) (q (q (w 0x28d43268e1f12be 0x196c32e8e0312ce 0x4842a9414b92de 0x129e09581628943) (w 0x7403280611145 0xaac0a5832c80c3 0x18c53a42ab8562 0x75c4f1406380ce)) (q (w 0x228e2e685568957 0x5826b7c3950821 0x135c68a41f583ea 0x38763518a549b73) (w 0x196c2e68c5b1291 0x186a70fc9550cba 0xacc158895f1396 0x2f5a159c65d0cb2)))))) (q (q (q (q (q (w 0x7d24e5c65d0cb6 0x118c4a488a3022a 0x21a431a86370da6 0x75c423809503a2) (w 0xfac20781d91046 0x197432d89cb11e6 0x52c4848955060a 0x28941b440958556)) (q (w 0xfac04a824103eb 0xaac4e588f31c3e 0xd5a04ac14b1212 0xc1413f8dc3072a) (w 0x208e0a589090556 0x228e08f8c051a49 0x7144518b09108d 0x118c4a483eb081e))) (q (q (w 0x208c31a86370da6 0xaac182865d0cb6 0x27ea411c14b1212 0x25cc43486350d4e) (w 0xe541d383a50482 0x196c32f840b14e6 0x2424182865d0cb2 0x25441188db0296)) (q (w 0x2560a5890907d6 0x16bc0a5c6c90f19 0x2544e588f28f1b 0x2bc06a40958556) (w 0x1de415f87828557 0x27ee09989a89047 0x2564b780951c69 0x393a5ebc5790015)))) (q (q (q (w 0x197c1ca83a5074e 0x15e429c4c058cb2 0x1864571870c9c3f 0x25cc49d86c70a3a) (w 0x197c1ca83a7180a 0x180a32fc65d0cb2 0xcf41b949738e42 0x257c36782b295c7)) (q (w 0xe5c1d181928567 0x38d60998376980b 0x393e047822d0519 0x1ed272ac6af06e5) (w 0x4541bd4e578e6e 0x103a72dc3e31cb3 0x1dcc3c34e5d83ae 0x1b742c086f29cbf))) (q (q (w 0x1a9c35b83589cc3 0x16c141826a9cc7 0x9a4034843a8507 0x161c63c426984d6) (w 0x31e61f58d9e8877 0x18d44798241150d 0x399632e865b1396 0x399e1f585cd0e31)) (q (w 0xd52734c57d168d 0xf8c6ee4e6b842e 0x39be10e834e9cdb 0x39c608180f3188d) (w 0x104a739cbe50f0d 0xacc46044138b9a 0x1b5c0a38b149ceb 0x46c08b86229cef))))) (q (q (q (q (w 0x39ee19a834e9cf3 0x1c5273ec33906d1 0x1fa2340c5cf0d02 0x4f458047e98e62) (w 0x2f3a580c52d068a 0x9143964c6798ce 0x26541a94e7f8f0e 0x17cc2be8be69d03)) (q (w 0x47439b4e838bde 0xe7c37a4e858232 0x1b6c59c4e878dbe 0x3a2662d89669673) (w 0x3a2e32e865b0c86 0x2b72746c4451435 0x1347284add8b1e 0x17fa728c11f009e))) (q (q (w 0xe0c0b84e8f8a2e 0x93c3c187788707 0xfb41f3878a9d23 0x286c3538a7a9d27) (w 0x252449d81071ca6 0xacc46d8e8b1b4a 0x190c323896712be 0x3844423865d0cb2)) (q (w 0x14744c2465992de 0x261605681a4908f 0x29ee38e85b71b09 0x39d26c2c24106dd) (w 0x394e4b786470c9a 0x370c66c82b9069d 0x37ac1b5865f0242 0x257c6d2893b0a3a)))) (q (q (q (w 0x236c19989250c8e 0x272c47983eb1ca6 0x38344608e0312ce 0x2f4c4aa465f92de) (w 0x23ce70688c10cb2 0x197c4a486d31cc9 0x38344608e0312ce 0x23cc4848e5311b6)) (q (w 0x23ce047815e8cbf 0x1cb2492c58b16bd 0xf943c3493b8246 0x29cc138834e92ab) (w 0x4c3ab495f8816 0xfc4398401393ca 0x33d23abc3b90f2a 0x1a8c544496783b2))) (q (q (w 0x28d4159496f9ae6 0x384432f896f11b6 0x236e087872c8567 0x21a432c81e102cd) (w 0x59a159ce110566 0x3834460886983d6 0xace15989090cb2 0x197432d86451d11)) (q (w 0xacc08a88929213 0x9b232fc65f0a3a 0x23043d38d3518b6 0x242409d8139025e) (w 0x196c159865f1292 0x196404a865d0562 0x4740ac40959c56 0x62420542b180e2)))))))))) (q (q (q (q (q (w 0x395c6f642b3881e 0x196e15f878a8cb3 0x3a1439b84670aa9 0x197e7498cf68cbb) (w 0x15443d3c4dd1379 0x1f542ce48938ba6 0x136c3d347898f12 0x1f566f685508f4f)) (q (w 0x23062c086dd0ded 0x28f2335c66b0de9 0xf346dd490980aa 0x25be74288369293) (w 0xcec0e3838301c5 0x1d0439b807917ee 0x112c72884990eca 0x26344478d21096e))) (q (q (w 0x349426d853b0a7a 0xe0e08f897f0a3a 0x7fc38e85b710ed 0x1d9636f86f48e83) (w 0x1c5a316c62d0d49 0xbc3d4498d87d6 0x136c0178a689397 0x57251ac55502b2)) (q (w 0x348451a4a3d805e 0x14ec29e84b712fe 0x18bc1b74b5f8a3a 0x1bc41aa4cf59322) (w 0x195c66f89069b4b 0xa8c3cc4dbb8ca2 0xbb41f947998772 0x1d061e987409c07)))) (q (q (q (w 0x142c28b801b0159 0x69416d866f0dca 0xf4c36387090bfe 0x7fc38e85b714f6) (w 0x8841aa42db812a 0x2a741bd45ff8746 0x1c2421686b113f2 0x383604a86c70e3a)) (q (w 0x1faa335c3ab0cd5 0x28cc31b4e11810a 0x38ae3d982049467 0x10c23b2c39b0ec9) (w 0x38e2729c3cd0e3a 0x99431c4e5789ba 0x1c24540842a9ccb 0x1b6463883749503))) (q (q (w 0x84415a4e758d62 0xdd41bb83f507f2 0x19543524e89812a 0x2a144b84e8b8cae) (w 0xe8c1aa4e958ca2 0x1b8424c4e978432 0x1c6c38c84dd1d33 0x38343638c4e9d37)) (q (w 0x38361fd842a989f 0x188a74ec3ef18a9 0x3a7e10e83330432 0x1c62750c0b300d5) (w 0x812751c6e306fa 0xf4c47042058f6e 0x16043dd4ea590aa 0x16dc4314ea78b22))))) (q (w 0xe7c73d4ea9929e 0x14f425b87a89cf7 0xbac0584eab8a76 0x3abe34f86f29d5b) (w 0x18840b5c04102d5 0x84c10883729d63 0x8641d783549d67 0x1d6b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,436899747228819481),(6,66497856775238581711192197),(7,9224227824150620070045),(8,441397847553171511),(9,1744450652739608897723787269685252),(11,127008694263955),(13,1053962173398220933),(16,1053962173398220935),(18,1053962173398220947),(19,702641815212294172),(29,135254628819094),(48,67103426624814251550908551),(49,67102725657544451289251975),(74,235),(78,548888),(90,8523251546599468048471),(99,1108003719927685270),(103,1108007568822427798),(117,13154451527),(126,14942159953224739758086),(146,92919471218821),(165,139102986625237),(179,92919471218838),(181,98967322140813),(188,10268885137),(189,945858738031607955),(200,8449491581454282096700),(201,1842030525603495980),(202,292768063861006353),(204,382851052866871321),(209,1004423675800428684),(212,454892702778335252),(250,51681207705638),(258,262474119626695511910847709250),(259,224307217989731),(260,213861857525859),(261,16913375373),(262,5839020087),(273,454892702778163205),(274,10773348923201055662084),(281,99517413433477),(285,810742502202318980),(286,990909027553968293),(287,1026919682631049348),(293,56628540252207),(295,10847144907794660253702),(296,10847144912193109417990),(307,423386197419933721),(308,8486470664935945076903),(309,1035923583082487942),(310,1035927981531652230),(320,8265100717857529208985),(321,1035925232752582793),(322,1153045214430617760),(330,9445872500153832145056),(333,436896998047211552),(336,1071983720276615343),(337,1806001728584532012),(341,4219246329085289787507094672441476),(344,391835709247488007),(345,292768063861006357),(365,9335083949321658835101),(379,1107986125795221654),(380,113260906021007),(382,4746633559128831132592460893724822),(385,8781474434586324025489),(391,152464114477142015958780054190553332850734),(419,5704802357),(420,100067639189659),(427,12617949348),(432,9445872482560035274912),(440,104465886920854),(444,1107989974220185750),(449,2150185508172285532132468093820948),(452,508942496181755921),(454,981889732597473426),(455,4949487369053198098334472266375318),(456,134154714497229),(475,117268165960611931365933084),(477,307041168527758110209454997532),(479,9445786914165840126097),(482,9335106447525834768546),(483,9335106447525364908189),(495,9298023808193998979227),(516,127005875388591),(521,436896997308817433),(530,73753182891143742128226472),(537,125906229543076),(541,563003285440045109),(542,887298196832829572),(543,896305396087570564),(544,950348591616016516),(545,124804368744580),(550,1459221259950268420),(553,114362967720069),(560,1026937276561686660),(564,1468229558850871302),(569,8412683688088800649348),(572,125906363785380),(575,1035945575865442438),(585,76171329655755785862004892),(588,15053020595190753755202),(590,923326993851793540),(592,423386199232012307),(593,932334193106534532),(595,10738671763),(596,986377388634980484),(597,436884901674221593),(598,119860593524899),(610,92919739514929),(623,5839118351),(626,968383332164452484),(633,70730462401132714161053846),(644,277330608654923736974124138512),(659,14351972260597132320786),(663,15053034108739421585474),(665,981902380739747986),(673,14765695172),(677,138005085651157),(685,122060220711062),(688,123709488226454),(692,14757823148216879308818),(695,15100747926),(698,1139548704904274066),(717,1031427681311695017),(737,215421516141055859897210675204),(760,3579091739247529664529),(767,454899300049461268),(772,117110136438931),(775,37782953708079925550268453),(782,129757741613220),(785,144296340263207871467024375518977994047492),(790,4501505510174120886311),(795,130857387475110),(797,1040456870329131143),(812,30830597092504843537399812),(813,14905446626656816316453),(814,1012666085185398941849200246788),(815,122105566542203157305892908),(821,563017030409134125),(822,13429734148748914294828),(826,130307430383788),(827,138554371571884),(832,67077122302031),(834,13503521126143398363182),(836,16040902862),(837,16040706222),(884,138555311210682),(886,108312969494662),(892,68726725247036),(901,1153060608667254972),(903,382838957635182617),(913,68726255427661),(915,1751936540138848260),(916,869298094457880736),(917,1769950938648330244),(918,1787965337157812228),(919,50583239548948),(920,1751958533056086060),(921,1823994134176776196),(922,3318039),(923,1842008532686258180),(924,945855437886111891),(925,19948751844240868136501252),(927,3318025),(928,1139536065151377565),(929,127008962683044),(931,3318031),(933,3252501),(934,3318037),(935,127008022667411),(936,134154848739461),(938,3252503),(939,2515281253486273311526558770757660),(940,139104663273524),(941,3350807),(942,3186971),(945,3318043),(946,68726725025851),(949,3318049),(950,3350817),(952,3219749),(953,3252517),(955,3186983),(957,3252519),(958,3285287),(960,3350823),(961,1769972931565568044),(962,14352044320389790793794),(963,1783483730447679532),(964,2515281263158786803703400460992540),(965,1819512527466643500),(966,139103322169557),(972,307041168638452088749129302044),(973,68725181653069),(974,70730019575680607756501149),(978,3350847),(979,8389255239),(980,30225949706249592599789572),(981,3252549),(982,3318085),(984,3252551),(985,3318087),(987,14942340130748496445506),(988,12950091770787864870978),(989,14610298737421724516418),(990,14942268070955837972498),(991,14647120165776485146642),(992,292766964148019217),(993,4132476041012858945552),(994,14942367147398458343440),(995,515041091276020755919761637440),(996,15052948535398095282194),(997,15436906537),(998,3219821),(999,3252585),(1002,98531217857769513719308294),(1003,3318109),(1005,7674552683927042113669),(1006,454893802491289620),(1008,756685010740740136),(1009,1026900988382969956),(1010,954843394345042004),(1011,864771401797632064),(1012,1643872141999194156),(1013,1134987379439861884),(1019,80273342496880),(1022,963850593599782998),(1023,819735405523927094),(1024,1035908187637710950),(1027,64987068539191157731655734),(1028,657604719426961424),(1033,9003038028203050606742),(1034,1153060604975915181),(1041,10884056418588134064165),(1045,9334921796642577686697),(1051,123314344747336099095494722),(1052,684627416702812184),(1059,563017029469773901),(1062,1153060607123431581),(1069,1008886589873487968),(1076,106114214731926),(1079,968379483134885942),(1081,8744783632612264771741),(1083,77380587534779238151618717),(1085,15053092659383337893938),(1087,1153045214430232721),(1088,810728206269186100),(1089,125906363785385),(1090,8634116662475879710870),(1091,47833453633555),(1093,33539064520742),(1095,391843405828882440),(1097,68725315878991),(1099,1026940575633997924),(1101,423386199231766547),(1102,824251651548455047),(1104,1139534415078375558),(1105,391851654649405465),(1107,170158797759864816824706172686144343425028),(1113,1134992872366907445),(1120,68725584339004),(1126,2150098844208105591415719610859524),(1133,119989023840511190087385094),(1137,10268885125),(1138,2150098844208105591415721020260358),(1145,761196308224721029),(1149,125908377272456),(1156,319791311362375687),(1160,92919873962117),(1162,423386197419933718),(1164,1040455772025577638),(1166,1040455772025577641),(1168,77380587633871626778149068),(1170,563003284902903825),(1171,633901773675283912484691009733),(1173,1153060608130425045),(1175,47832447107091),(1181,119989097627488584571437060),(1188,1139514621720789020),(1194,119687567144360528807575596),(1199,19647332235249081842548777),(1203,436884902143926289),(1207,17614238568164834107961725334996574212),(1209,9298172444026011648160),(1211,463924093772251215),(1212,15436529718),(1213,103366241099909),(1214,8389378110),(1215,51682885672982),(1216,563009333223923780),(1217,6308913214),(1218,544755279439118145865691299972),(1219,382838957366747161),(1220,1098984424098644125),(1221,130857387319462),(1222,67077591801911),(1223,67077793439806),(1224,60477300727830),(1225,1013432525396541492),(1226,51682885394454),(1227,1153060608667254997),(1228,34088551882774),(1229,563003285574426644),(1230,846764701413171340),(1231,84122774044758),(1232,134154714497157),(1233,270245118056046617),(1234,981885336094474395),(1235,1134995625105686592),(1236,123705327009928),(1237,1053948428495978658),(1238,106113140965512),(1239,51682885673030),(1240,689133215487361088),(1241,7932847631706153353351),(1242,163423802254450953630540414980),(1243,68311392817365298125914152),(1244,1108012517094514854),(1245,127008023134358),(1246,8389509214),(1247,9335065933273747693721),(1248,60479448473622),(1249,103366241132713),(1250,1099002018432434381),(1251,8389509182),(1252,1107986124788383891),(1253,30225949706249592599814150),(1254,14899929223),(1255,67076518060087),(1256,68725785501751),(1257,68916815426303677304217637),(1258,125359358795872),(1259,19949268380100378662846468),(1260,7010469897823791005838),(1261,135806062133429),(1262,8633945523490613698722),(1263,30240126828564),(1264,14765695181),(1265,35737819283488),(1266,84023517582450822507331602),(1267,262470492037476332793191841836),(1268,118208238657683),(1269,134153036538003),(1270,1107986125593690175),(1271,9445872513898734166197),(1272,855784545856962695),(1273,106115154387079),(1274,123708011389064),(1275,109407715909714),(1276,5192923329947815094563755007525026),(1277,123707340300424),(1278,139102516822173),(1279,13758939272),(1280,1053947328648847525),(1281,981901280825409620),(1282,135254360342663),(1283,15302066200),(1284,69822808711137822655037572),(1285,1071983718196240553),(1286,8449559153044570308740),(1287,855784546259771542),(1288,869294245496037512),(1289,9297843613625530097688),(1290,7822144650911939199040),(1291,725165861937872960),(1292,11342733448),(1293,47834460618772),(1294,8634107674520225783943),(1295,123709488152726),(1296,6510305342),(1297,116010759012502),(1298,6308741171),(1299,1139534415481462938),(1300,46733808001044),(1301,127005405552775),(1302,1040432130579267720),(1303,10201391128),(1304,1153060608667254963),(1305,1040440376714575934),(1306,1182075624255299484123335678538351554777497620),(1307,968374537145335958),(1308,118208439959606),(1309,139100503318685),(1310,310765968152494085),(1311,563017029805056029),(1312,563017030140600349),(1313,35738154885152),(1314,32989040254996),(1315,563017030140657693),(1316,14295867549),(1317,87971199107217),(1318,8389361724),(1319,8389492796),(1320,121508719468666),(1321,563017031214440493),(1322,35737819299878),(1323,125909249728676),(1324,53332153090118),(1325,45633759518740),(1326,2271904730338006202848682145497134),(1327,262468981064678267941168398340),(1328,106115154362518),(1329,76171329700797830322028740),(1330,1135037411916849288),(1331,32989040255012),(1332,262473514794756239832709087236),(1333,139102919516317),(1334,9335151505515361181892),(1335,1139536614974398628),(1336,76473634987712128721838227),(1337,34088551882790),(1338,67102467358087024095707278),(1339,74357940971350594772287638),(1340,75566866777478066511241399),(1341,1139540463197888669),(1342,73753182891143736221933650),(1343,114362363814021),(1344,633901773675207332047424323678),(1345,126455917699124),(1346,8389492828),(1347,35737819324454),(1348,436895898602479645),(1349,53332421533776),(1350,35737819324438),(1351,4612235519708495314993),(1352,9445786914166779691165),(1353,508960090515308561),(1354,810733700538114069),(1355,114905475416096),(1356,62128715882575),(1357,414377898519330836),(1358,9445602263833211363488),(1359,1062957275205730404),(1360,8191210155471317213334),(1361,125906699329705),(1362,184665178586136593),(1363,4612100396326712680473),(1364,83015275585556),(1365,563017029805252677),(1366,1098981675453816996),(1367,8634116660276118233255),(1368,8117414171977224265868),(1369,382836208453320729),(1370,9003042535651304448173),(1371,67623992074260),(1372,563009333223923732),(1373,8633945525140149616802),(1374,8633927506343123763357),(1375,7084401004151520624668),(1376,563000536661000252),(1377,139102651064477),(1378,702623120225411093),(1379,134152566751405),(1380,382835108740366361),(1381,51681409032214),(1382,1098981675319459891),(1383,1139536614974136484),(1384,108307600261140),(1385,864776896871931929),(1386,436895898602283028),(1387,109407917236306),(1388,53332153114694),(1389,436900846605959197),(1390,563003286043729945),(1391,609126650398519927660924878935),(1392,122060220457095),(1393,1107989974220185766),(1394,247720521641435143),(1395,1013430876867526816),(1396,9224227824150620070042),(1397,6715317457704702353462),(1398,30240126844950),(1399,1031448573777313925),(1400,53332488675360),(1401,238708374114467845),(1402,990895282853224595),(1403,62870636653085369849487502),(1404,68725651243059),(1405,563000534983155732),(1406,963862685744357416),(1407,75566940623001156706558099),(1408,117110270566547),(1409,945856537599066259),(1410,959367336481177747),(1411,8523260544995784310824),(1412,11342708889),(1413,87971198992407),(1414,129757741752484),(1415,990912327162527901),(1416,382838957232504861),(1417,562996686222671901),(1418,1108007568553975958),(1419,563017031214342189),(1420,109411541114962),(1421,292766963879641105),(1422,67626274054214),(1423,76171329511625752231428252),(1424,1099004218328064164),(1425,129757741613093),(1426,562985690770677785),(1427,68725181423645),(1428,9445786914167115235473),(1429,6715317451105014849557),(1430,562997787881611284),(1431,562997787881611289),(1432,100616052613255),(1433,6752237998240103989380),(1434,562996688168656916),(1435,7674633757517434462344),(1436,68727060881502),(1437,9076811512392852299974),(1438,127008694296791),(1439,118210789040275),(1440,8633945525139679756445),(1441,1107994922022486151),(1442,16040648878),(1443,33551491928950896100589612),(1444,122060220211335),(1445,69521019978091384634785926),(1446,633896029395829624506663829661),(1447,1153045214430601376),(1448,1153060607928934560),(1449,1153045214095081632),(1450,10738671749),(1451,563017031214735420),(1452,9076870067985174544455),(1453,7382720599),(1454,1107986125593821207),(1455,262473514684107295087332081684),(1456,9445786914167584997521),(1457,138005085388981),(1458,1153060607929000124),(1459,30830486412040401280090116),(1460,9224227824150620029085),(1461,103366240837765),(1462,1108012517093662791),(1463,990895284665188509),(1464,126458065182804),(1465,1035945576267300947),(1466,1108012517093875847),(1467,118211258417287),(1468,262472003526792244406432153644),(1469,124807187701924),(1470,8634089656273022886021),(1471,15235195044),(1472,8781690634858913120422),(1473,9445809432165856174240),(1474,139103322153170),(1475,124809335447748),(1476,1013430327111630998),(1477,127008761372838),(1478,127008962699430),(1479,53332622811168),(1480,1867817),(1481,9076622340863510519943),(1482,1040432131183132807),(1483,8301827554674377605256),(1484,8191210148874247389329),(1485,125906229543045),(1486,1108016912255041711),(1487,1040435979809603759),(1488,1040435979809628310),(1489,127007552766087),(1490,79169199677481),(1491,9445602261084432236694),(1492,8117414159882596360325),(1493,1071978770998018193),(1494,70729281737441757120184473),(1495,77379886544978794094362786),(1496,262473817100029646078455365636),(1497,9335106449725394895010),(1498,562996688168853533),(1499,114362363740231),(1500,77380587570812985120686244),(1501,9297861636269839892500),(1502,117112082825397),(1503,959366238378991749),(1504,1098978926540431493),(1505,1139511323186765957),(1506,15302295604),(1507,15302311990),(1508,16913301628),(1509,15302557780),(1510,1884261),(1511,25994340335139282386731012),(1512,7859263343234412232836),(1513,123708011520153),(1514,6752265019837868179496),(1515,995348849801830425),(1516,9445602261084499468448),(1517,9445872513898734125235),(1518,436895897662758937),(1519,2150168177918171692144604718940204),(1520,382843355748802580),(1521,8633945523490613641361),(1522,14647012062339038109700),(1523,123314603042287727034376258),(1524,144131132672245765),(1525,118209446625427),(1526,391848905400557593),(1527,118209647976595),(1528,14905446628855839596585),(1529,7121262956098378498064),(1530,34088551628819),(1531,34088551653395),(1532,118210453495989),(1533,88520819679252),(1534,53332421550148),(1535,53332421115933),(1536,53332421550112),(1537,130307430523052),(1538,15089914069593136472110),(1539,9445872510600199241915),(1540,864779643436367888),(1541,936862535100989575),(1542,139102516822221),(1543,168797668150216573936684183442075429158916),(1544,981897982156210240),(1545,3691388975),(1546,247725470047715335),(1547,67405289081771745413832844),(1548,7674638256169058181253),(1549,121501739794452),(1550,7637744768020833730696),(1551,53199119357155448965890183),(1552,508960089911697440),(1553,563003285440167968),(1554,16912310332),(1555,68727060865084),(1556,9298185950420471021628),(1557,8389484636),(1558,14430101639),(1559,118211393142934),(1560,68725651243067),(1561,117112082702469),(1562,68727060865116),(1563,8187682863),(1564,8523395679379461947524),(1565,127008492937429),(1566,134153036554421),(1567,30239858483222),(1568,68725651152941),(1569,68725651284027),(1570,382828510462550021),(1571,144296838723706290810476723457673614475268),(1572,139101174423733),(1573,262470492037476332793527459884),(1574,170161456337575601869779096912309474443270),(1575,2854839789220959218097590328691828623316091030),(1576,9445872497403912167588),(1577,876638),(1578,6308741179),(1579,6308765755),(1580,134702322122836),(1581,130857387704535),(1582,9003051565391419875461),(1583,633901773896676362166603358240),(1584,67076719501344),(1585,68723839295520),(1586,74357461157846294518423702),(1587,1866194634914819644647154707906564),(1588,15089819494550180372486),(1589,127008023158934),(1590,35737349513248),(1591,2029367050631890780169),(1592,12818792542),(1593,9076766462650871070886),(1594,67076719501374),(1595,7382483003),(1596,563012082741026871),(1597,70730204196258027511496836),(1598,824255500174696583),(1599,2271899778577775274351287710793772),(1600,15053047628335000698926),(1601,252559716987521837668862312452),(1602,981902380337037398),(1603,125358687567913),(1604,118211594346631),(1605,959381083598143624),(1606,126459139506230),(1607,50583642480708),(1608,5132053815798301307210009802981533),(1609,959372835784401053),(1610,16040018014),(1611,127008023117960),(1612,53332488609824),(1613,563017030140698653),(1614,14942340134597927993410),(1615,14610298741271156064322),(1616,1004420928095387712),(1617,436895898266763281),(1618,563003286043754525),(1619,134153036538019),(1620,74357461301979076122427542),(1621,9297978721614351212598),(1622,9445687834975312445456),(1623,119860593524848),(1624,118211795656837),(1625,135254360342735),(1626,74357461319984127709347974),(1627,7932955736241568268438),(1628,13960265861),(1629,103912238317660),(1630,122060220588167),(1631,16040706225),(1632,12876304794493026664514),(1633,16040730798),(1634,15033098307),(1635,33853944789819434383802372),(1636,2271899776764091374508365482336317),(1637,7896165820435117408342),(1638,792726454291169289),(1639,463904850171019311),(1640,463906499438460975),(1641,262463237744553761983627837444),(1642,9076870067985376010409),(1643,7674638256168252850309),(1644,2028404386586195586886435954900998),(1645,9076653868811560542377),(1646,454914145603756037),(1647,563017030878896181),(1648,14315177864286972772396),(1649,727939573918184966781059522583),(1650,515044718053547161499015979150),(1651,436900846606229533),(1652,1153045214564835488),(1653,140752589545632),(1654,67102983767830900373586054),(1655,68010157747887788702957702),(1656,756688860172288040),(1657,139103322153156),(1658,463909798443147286),(1659,60478978646078),(1660,67626274054166),(1661,15302197288),(1662,855784546259615879),(1663,87971199066245),(1664,436899197473169440),(1665,7785255666367503343748),(1666,10268844167),(1667,10738671751),(1668,1099004216314601636),(1669,76473782561666368001245357),(1670,117110606307506),(1671,1099008066954502308),(1672,824251100920053800),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,70729281746455554384216209),(1676,53198824209243672341971077),(1677,9445872506202488479932),(1678,563003285842878496),(1679,563000535318634528),(1680,52232909922324),(1681,9335047910074916995096),(1682,391858252256043033),(1683,563003286044024861),(1684,15301746755),(1685,30240126918694),(1686,1139536614974169261),(1687,562985691106394148),(1688,122060220588179),(1689,35737819299862),(1690,96768366002309),(1691,1031430430090764457),(1692,6510272579),(1693,123706400776342),(1694,436884901674262557),(1695,436878302859436054),(1696,563003834994450485),(1697,436884899660742676),(1698,549493036112338997),(1699,67074706038837),(1700,123707340431513),(1701,1040449725516931225),(1702,562980193548083220),(1703,8818543570815791923350),(1704,292768064666312729),(1705,125906229469331),(1706,127008023093384),(1707,15101255815),(1708,954848886466486293),(1709,1013431976714305681),(1710,14765695109),(1711,114362364010649),(1712,122603935637559),(1713,130857387729111),(1714,1099008066954502340),(1715,1139534415078768836),(1716,1013430876397756576),(1717,87971199107205),(1718,10738671639),(1719,103908211294240),(1720,1040432131183288470),(1721,382841706011574301),(1722,382841706145816605),(1723,1013431976714674336),(1724,98410317651988),(1725,15369674962),(1726,12953264278),(1727,1040449725517054102),(1728,1067474069577007261),(1729,1013430876397371487),(1730,91813382119446),(1731,71939720383737310022566057),(1732,11342651542),(1733,1040435979809603750),(1734,12953395353),(1735,47834460635158),(1736,2150173130585465956269840052797468),(1737,9445800424966601416864),(1738,9335178530960543547549),(1739,15369691349),(1740,125908847075538),(1741,125908847091925),(1742,16040845486),(1743,68727060881470),(1744,14647165178680061501444),(1745,1153045214564941981),(1746,4612176961917619044372),(1747,563003285574262839),(1748,87971199107207),(1749,563003286044188704),(1750,1031430429688012957),(1751,139102651064525),(1752,508960090515251217),(1753,117111948681414),(1754,8302025731202339807386),(1755,15369732309),(1756,2150170653798360943369593620054020),(1757,105561505751093),(1758,15369674899),(1759,1040457421293019305),(1760,134155184283795),(1761,35738154885168),(1762,123708817047688),(1763,1062975419295572101),(1764,1099005318040944804),(1765,981897982155882520),(1766,1040424433662099591),(1767,1053966022494265479),(1768,423386197889835033),(1769,2535563671855448907461402873487413),(1770,1139532209276485660),(1771,9335047858390890127381),(1772,124259109470249),(1773,864795044384989340),(1774,104465886920857),(1775,995412629462950000),(1776,68725986730013),(1777,563017029805056045),(1778,779215655408902277),(1779,1040455773166313607),(1780,563000534513369133),(1781,391858251249369095),(1782,1468229559052197894),(1783,130618134431408136),(1784,436896996973273110),(1785,119687567288493311217205314),(1786,139105066983581),(1787,3006791),(1788,9076766473646994022553),(1789,13503521126143398363185),(1790,3468379737510098706453),(1791,391847256133115929),(1792,1103479775576637587),(1793,11732629165626513375286),(1794,436896997979660305),(1795,869295345141883030),(1796,860283747437953188),(1797,184665178586120209),(1798,1153027620096893088),(1799,134154580041892),(1800,9297848144166145523836),(1801,1107989974488637606),(1802,1071983720276615337),(1803,1139536614974202029),(1804,1153027620231151769),(1805,125908377297060),(1806,45634095079462),(1807,121501739794500),(1808,121502545199184),(1809,815248301188522150),(1810,1040429932092973222),(1811,563012082741289047),(1812,68726859505751),(1813,179776997064803),(1814,1108012517094113415),(1815,1108012517094137991),(1816,130857387212871),(1817,9003042556543770403012),(1818,1107986125593821337),(1819,463904850171043881),(1820,262474119257666047147430658054),(1821,382835107062530056),(1822,100616052613256),(1823,92919471218711),(1824,20771479616327491572077834781940203566),(1825,1130537661654278340),(1826,77380587633871625771253917),(1827,105181121517887267174752284),(1828,123708011389061),(1829,959372835650085017),(1830,4827785482278566801817606686490711),(1831,815244452427931781),(1832,391843405828792327),(1833,9335065917328211706016),(1834,1108020211259728038),(1835,274854729019115365490154291206),(1836,9076653868811560468503),(1837,9076622340864583655447),(1838,436884902143983641),(1839,1319612968828518444),(1840,68726725238869),(1841,135802303979684),(1842,9076838540037124972679),(1843,549492486692151351),(1844,2535576054278599099717986134999084),(1845,90713736257556),(1846,100616455266367),(1847,454896551270432809),(1848,144296838723706290810587421937615168020501),(1849,2150098843603716468584700197396484),(1850,1130504123730542686),(1851,122060220833975),(1852,144296340263207871467024375518978463948804),(1853,68723436593188),(1854,34088820334630),(1855,17613609726801645310645872814238875652),(1856,3468379728164451172372),(1857,1010196855158174857030877593632),(1858,15089828501747556081668),(1859,68726724976693),(1860,9076667379610442629270),(1861,7181320242),(1862,108307734503444),(1863,9445746397716004733073),(1864,262474118076930293647676858374),(1865,1819512527936544812),(1866,16912310364),(1867,292763115857453076),(1868,15053097165180512075842),(1869,123314344733815953424924734),(1870,6308716599),(1871,17613609726801645568886776846857846788),(1872,7305658333200229924999),(1873,6308732987),(1874,9334903781686459678748),(1875,119688268305299409180672066),(1876,9335079443514820132892),(1877,247613700556306142509884555268),(1878,1216014784571498502),(1879,68726725247027),(1880,604186074244249544311061151885),(1881,135252682399907),(1882,238715522013962260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690333,get4 s2690333 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690333 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ea75bc12101c5 0xdb41b582470e22 0x3ae63d6877490f7 0x1ae430c4ebb889a) (w 0x2fd60908bf49d7b 0x11a275fc6710475 0x62c2064ec1848e 0x25415a4ec3831e)) (q (w 0x26ae04a89aa856b 0xe3a442c0951109 0x25453b438f812a 0x2a4604a8a9094ef) (w 0x2af21e3c095078d 0x2545314abd812a 0x2aee04a8aba94c7 0x13ca5a0c0951681))) (q (q (w 0x2545a644f3812a 0x280604a8a00969b 0x2eba5b0c09516c1 0x2545d94baf812a) (w 0xf1604a83c49767 0x27e200dc0950035 0x2545f149f9812a 0x8604a802097c7)) (q (w 0x1e72012c0950049 0x254594479d812a 0x31ee04a8c7a9653 0x345a50ec0951439) (w 0x2541df4d17812a 0x277604a89dc877f 0x32426e7c0951b9d 0x2545be4c91812a)))) (q (q (q (w 0xbf604a82fc96fb 0x361a5d6c0951759 0x2545574d87812a 0x27406f89d6812b) (w 0x7ac0f9883e93af 0x3b1600d8880955f 0x2622763c14306e1 0xfa43c54ec98d9e)) (q (w 0xede39883b69d97 0x3b3600d80250ffd 0x844004ecf9b9e 0x21aa768c01b004a) (w 0x2012769c90b03ca 0x302660481ef03ca 0x31a476ac3331bd5 0x8bc3678d089daf))) (q (q (w 0x7940f988609db3 0x253c6d688609db7 0x2aea6d6c83f0202 0x847624edd84a6) (w 0x10cc44a4ec5804a 0x10ba219c213041e 0x32ec1af4edf87fa 0x187c30e86c10cc2)) (q (w 0x234c3a08a949977 0x3b8e4ee84269dc3 0x943f04ee59356 0x27742174ee78036) (w 0x2eb411582909dd3 0x10ac1fa89dc975b 0x27745ec4eeb8862 0x2f6677583c11766))))) (q (q (q (q (w 0x20ca4edc6a713b5 0x3bbe4638eed820e 0x1bea76bc51d1dad 0x1a7c1a74ef1874e) (w 0x3bd60c982069de7 0xd3c66c82b90815 0xe5c1d1878a9def 0x3bee1d688509df3)) (q (w 0x234a77ec1f91611 0x1bda77fc83f020e 0x74c4024f019de6 0x84c107835c9e07) (w 0x212408388dc9e0b 0x20a408688309e0f 0x41c4204f09952a 0x11b42454f0b91aa))) (q (q (w 0x143406c4f0d8a1a 0x3c4605d8cae9e1f 0x3c4e0f081ed10c1 0x7a60f081e91009) (w 0x279a78acb091185 0x7844284f178746 0x3c6e1178dc89e33 0xc840694f1d8d9e)) (q (w 0x6740d281ab078e 0x2e40694f1f813e 0x3c86037815a81a7 0x2d7a4f8c13713e1) (w 0xad21c1c383023e 0x6940cf80a102ea 0x36fc4824f23878e 0x3c9e6ad880a9e4b)))) (q (q (q (w 0xb0616082b90199 0x3ca6367822f1559 0x3cae20083ff0569 0x275a771c1751dc5) (w 0x16ac6084f2d821e 0x95405f806a9e5f 0x940108026817f 0xc841e34f318036)) (q (w 0x144c05180db034a 0x3cd6168870a9e67 0x3cde4698883129d 0xbf2595cb2b1065) (w 0x8bc68442fd82e6 0x3ce636e856a9a13 0x3aaa79dc09b0919 0x36fc4a74f3d8072))) (q (q (w 0x8841a74f3f92a2 0xd146b84f418746 0x7e410088049e87 0x3b9e0108ee69e8b) (w 0x847664f4796a2 0x3d261fa82b49d9b 0x35c27a5c0b901a9 0xc2c2074f4d867a)) (q (w 0x2dbc15a4f4f87d2 0x3d4e16f8f51878e 0x3d566b886c11239 0x2fd47abc2e7049d) (w 0x135424c4f59925e 0x17cc6008b8f1d0a 0x10dc2e6814f020a 0x3d7648e88009eb7)))))) (q (q (q (q (q (w 0x6f27afc25b1b15 0x3b927b0c1bf00be 0x26ac7b04ee582ea 0x3b940cf4f619dca) (w 0x3d9621383251ec7 0x220434380a90035 0x5dc0b982b51b0e 0x21d40d2819f02ea)) (q (w 0x133419580ac9ecf 0x26ac7b1819b084e 0x7cc4754f639dca 0x3dae12c8ec69ed3) (w 0x234c78482db1dc1 0x2d8c4f74ee19062 0x2f625b1c6cb079a 0xa427b6c71d03e6))) (q (q (w 0x3dbe1178d3713ba 0xa0a17ec12b05f9 0x109c0af825304b6 0xa0e1fd81331bba) (w 0x10c47b8c3251355 0x27745d74e199c32 0x38645d7c3d10782 0xfe47a44f738e3a)) (q (w 0x3dd6174824e9e93 0x3dde09e814310b5 0x3de607a81050e6d 0x26405c8321172d) (w 0x3d762218f5c972f 0x3dee4b18a3b10c5 0x4427bec67f0e2d 0x8c17e41118002)))) (q (q (q (w 0x3dfe2008a0e85fb 0x8fa79bcf3711d5 0xa2c60c80db05a6 0x36fc5a28cd49f03) (w 0x7b47b94cd58daa 0x1c5c348840a9ee7 0xe9c37a8b171d26 0x145c7c04f838db6)) (q (w 0x2a8415a4f818132 0x2d047714aa19e56 0x3e1661b840a9dc7 0x18d45a284011a9d) (w 0x8fc1444d4f923a 0x28247aa4f879a6a 0x3e260fc81669413 0xd447c5c2bf0449))) (q (q (w 0x29cc7ba871a9f1b 0xb6e16d87409eeb 0xaec06647419e12 0xb041a742c5858a) (w 0x17cc3c381db058a 0x135426f83f107de 0xccc2c288371d36 0x1da44d78363000e)) (q (w 0xb06789816683b7 0x17640d184cf1b95 0x16dc53d83d30bbe 0x20d4784884b0e82) (w 0x26120d1c2c1107e 0x16dc5a8800d1b02 0x7ac0bc8a7b0e3a 0x4340d1400d87a6))))) (q (q (q (q (w 0xc7c5a041a38696 0x15ba160ceeb169a 0x2d1431a42c58266 0x11e105804689bf) (w 0x1d064308101107d 0x262c1b882ff1689 0x261612d8f551ae2 0x14744bf8f5b0aa1)) (q (w 0x3a6e16383b6969b 0x2b3a3c4c4b70f11 0x270c7b14eeb8456 0xd6a4bdc3cb12f6) (w 0x270e1a081731c02 0x25fa677c17d19dd 0x307a700c11f0b9a 0x19c415a4c1f80fe))) (q (q (w 0x2dec56782b49eab 0xa4417783c50b36 0x8bc04d859b851a 0x3e3e09587fe9eb7) (w 0x37ca7c8cabd06ad 0x32fc3194f938e5a 0x1c5c33c86349f2b 0x8bc50c859a9f2f)) (q (w 0x3e6617a86368b37 0x37327cdc05516cd 0xb7c15a4f9d810e 0xcfc11382b49f3f) (w 0x307a7d0c35b06ae 0x19947204c1f864e 0x34246a9843c9c83 0x4ac4404d099e0a)))) (q (q (q (w 0x214c1e988c89f47 0x3e9e17487169f4b 0x32ea7d4c04d0e75 0x368a65dc539088a) (w 0x7fc1604da38b6e 0x3eb62ca88609f57 0x3ebe2d185b31d89 0x11fa7c2c3ed1f09)) (q (w 0x3ec6246849109ce 0x21aa7d9c6790c6d 0x3c567838f1503f2 0x3ed6147846d197d) (w 0x3ede11884590c39 0x11e1188459008e 0x2f827dcc6bf14c5 0x1acc30f4fbb8072))) (q (q (w 0x4c47c74fbd8d4e 0xdb426d8f9a9f1f 0x3e6e28e855512fe 0x9b25a1cb43087d) (w 0xa44146826d85de 0x3f06120836c9f7f 0x3f0e09e81430fd5 0x6b67b281ad033d)) (q (w 0x3d8619284211ec1 0xc942108ee50341 0x16442c089e69ecb 0xcac2ef82f89f8b) (w 0x3b8c21381bd0372 0xfec5308a0f1682 0x1fa43364ee383fe 0x75428385f48fd3))))))) (q (q (q (q (q (q (w 0x277420d8e129f8f 0x1f563ea85ec9c27 0x33547e4c40106f5 0x5dc0ce4fcb84b6) (w 0x3f3e76d842a9f9b 0x119623384651a29 0x247268ac24d19a5 0x118c7d94fd1968a)) (q (w 0x335417f83709f67 0x14f27e9c25b1c2a 0x3f561a98eab0072 0x27c64f8841b18f9) (w 0x127c2d580ad1ec9 0x3b944ec84f70bca 0xc94195841b1ec2 0x7dc47983d3175a))) (q (q (w 0x187c3058fbe8837 0x76418b840e93b3 0x3b962c28a6898fb 0x3f5429e853b0006) (w 0x5c43ae876e9ec3 0xe8c1cb82250af6 0x14ec001812101c6 0xccc7ea835106a6)) (q (w 0x362071c51d1512 0xe8c11241718176 0x3b923aec35106a6 0x18bc7ba4ee58002) (w 0x3d965438ad90e36 0x14ea72fce5f0449 0x3f2a7bac53d0f12 0x112c4b74fbf8daa)))) (q (q (q (w 0x25be28e853d0a76 0x167433e87d70cbd 0xafc3ab465f8f12 0x1e262df8f328eaf) (w 0x3ba2765c3e51d95 0x38641e883c11356 0x13e40e04e1983d6 0x3cce1ca81a49dd3)) (q (w 0x8c4047845913b1 0x2f8479e835493b3 0x114475e87049e7b 0xd527e5c6c70cde) (w 0xafc3cc4fd7805a 0x3f6e04c82909fb3 0x3f7609581310fcd 0x3f7e10b84451b91))) (q (q (w 0x3cba7f0c3c70e11 0x26ac2154f2f8b7e 0x3dc67b8842a9fc7 0x10c27f2c1e51522) (w 0x7cc5d78f719ee2 0x3dc60f98f709fcf 0x3a7a411c823049d 0xbc44fc4e9f8436)) (q (w 0x3fa6236863885e3 0x394c21588151355 0x3fae0ea8aa49ca7 0x25fa7f6c1d51c15) (w 0x9cc0ac4fef823e 0x47c199836d1566 0xf444424ff1820e 0x3fce1fd81f30856))))) (q (q (q (q (w 0x180467585a31d9d 0x3b3e7b48b510bfa 0x3b327facf6919d5 0x2d447fa8ecf0bb2) (w 0x3fd675a88e49d9f 0x14f27fbc2d301ad 0x48c2a94ff98c26 0x38360f58e0c9ff7)) (q (w 0x10ac2188d2d1e91 0x3d245c182a09a5b 0x182c69683d11766 0x11d413186389707) (w 0x3afc30f4ffd856a 0x14745444ebf8c32 0x3afe3638ebe9fff 0x400622c82390c3d))) (q (q (w 0x11d4801c0650c71 0x401e3268848a00b 0xc7c2145009905e 0x20b41e98fe4a017) (w 0x2ebc4168f70a01b 0x40344148fff107e 0x1ed25d7d009105a 0x147429d87d518d2)) (q (w 0x403e325894ea01b 0x10b435386ab1f29 0xf8c36c81c50e12 0x135467b87150be6) (w 0x15ec71c84d309ba 0x14c80685790b0a 0x173452c897f08c6 0x2e4467d4f958a3a)))) (q (q (q (w 0x1b942d1870899f7 0x255c5a88ceb195e 0x404636389570406 0x43442881150019) (w 0xccc76a8fd506d6 0x2e0c1f188ad17ea 0x21c445c82030856 0x14747ca90110c9a)) (q (w 0x33ec3068baf013a 0x2e0e326886a801b 0x39ac30f501190a2 0x405650d9013888a) (w 0xe541e99011021a 0x33ec363860b001a 0x405e1a18d8a801b 0x3404d8a191c31))) (q (q (w 0x2774147400d975e 0x19344b450199432 0x386480ec8bd2037 0x2ebc006901f9132) (w 0x255c323894e801b 0x286604d8a18975f 0x408646a864b1155 0x408e46e864d1155)) (q (w 0x7ac3058e171fc5 0x40248118ca719f6 0x3f8e0068cfb0d8e 0x347f183cd2045) (w 0x409670c88309fc7 0x3bac4ee80950511 0x409e3058d37045e 0x40948138e19140d)))))) (q (q (q (q (q (w 0x40a650c882ca04b 0x3f8c814800d2049 0x3480f8842801b 0x3d240968884801b) (w 0x4540fb81629fc7 0x2a244bf886b203f 0x1c7428e89570b9a 0x25fc80f8850a04b)) (q (w 0x193445c85cd1512 0x407e38e851d204a 0x1adc19f8ffd0fed 0x19627fec98913d6) (w 0x17b406f810b00a6 0x147429d8a5912fe 0x404432cc5890b9a 0x385c38e89571ffa))) (q (q (w 0x33ec363860b2002 0x4546d487e09ffb 0x21444bf81f713d6 0x196645c85cd0cb2) (w 0x1964653864d1ff9 0x182c80f90232002 0x196667d86c70e3a 0xf441e687010849)) (q (w 0x1b1c80e860b0cb2 0x3404e8cfb2012 0x317622c8c5c8cb3 0x20a47fec1e51ec5) (w 0x20fc81488311ffe 0x31743058eeb0e3a 0x19640068a070d8e 0x19648148a07204e)))) (q (q (q (w 0x40960958166a03f 0x1fdc479811512fd 0x255c2e681f7204a 0x23cc544886a91e7) (w 0x25fa479c51d12ae 0x7dc812c5cd1c7e 0x253c7ff88632057 0x23ce31d88f30c8e)) (q (w 0x106a812c1eb2049 0x7dc7b1441b8262 0xd440c38eb6a05b 0x1474086853b1faa) (w 0x409443041878666 0xccc6f5902d030e 0x3ade306871d0a3a 0x23ac4f88fe310b5))) (q (q (w 0x27c47f18026a04b 0x40947ff902b10aa 0x1b1c38e8c5d1d6e 0x1c74479860b1dd6) (w 0x1c7481588d291e7 0x20340e785ee93e3 0x234c2c48bad0656 0x26c2e689f110a6)) (q (w 0x1c744798bc511a6 0x1f8e32387e291e7 0xd6c19f80952031 0x23cc365809b1422) (w 0x40a4006809d203e 0x40ac43248f38cb2 0x256c7b788d71ffe 0x210c5e689510136))))) (q (q (q (q (w 0x3ffc41849f1a052 0xa3c04d883f1052 0xf041e983cd012a 0x27c447983d10842) (w 0x36006871d0cb2 0x22fa32cc64d12d9 0x211444f86591c32 0x1734629489f801a)) (q (w 0x3444f871d12a6 0x227e32c88be801b 0x212446190291c31 0x27641928f6291e7) (w 0x21ac0f58bad0836 0x14742a683631512 0x1b1c38e8957114a 0x23d40f582828837))) (q (q (w 0x26c7ad88dd0836 0x230c42488a512c2 0x1914321863f11e6 0x4cc5d34283801a) (w 0xf4c435441b83d6 0x27c650c887093b3 0x34321864511e5 0x2374544895691e7)) (q (w 0x190c479871d10d6 0x147414183d3079a 0x1b9c574400d801a 0xbd4150428382ea) (w 0x284626f863891e7 0x2e8254eca9d1f31 0x362a574c11507f6 0xcf412d882b1e92)))) (q (q (q (w 0x6e42ec89a49057 0x1bfc53e49a58382 0x2fec5074a7d8af2 0xcdc7554bad97b2) (w 0x395c38a4e19868e 0x1a7c52c84490af6 0x286c7ea8eab0a76 0x18ca224c51d068e)) (q (w 0x32bc23685df1dd2 0xfec62785b30b46 0x1b544b0860b03e6 0x1914326864b2036) (w 0x3aae21b89ae9caf 0x229272bce5712ad 0x112472b4eb78c9a 0x47408c88f50cb2))) (q (q (w 0x41c4bf8115023e 0x3adc322864d0c96 0x3ba632688dc9caf 0x31247b1cfef11e9) (w 0x395e72b8ee90c9a 0x23d273ac6bd1ce9 0x7cc6964f999fe2 0x255c7cc89610c16)) (q (w 0x1934325901b0b9a 0x34b672b8eb70c8a 0x19344ab8da310d5 0x16cc2d18f109f33) (w 0x3c4617989f9065e 0x16cc1978cc30555 0x1944f78a9d0c6e 0x1fdc2ba847500b2)))))))) (q (q (q (q (q (q (q (w 0x3c440df81c101ca 0x26ac2168f990306 0x182c70b81f32002 0x1914137901b12c2) (w 0x34b477486cb0b8a 0x3adc72b85cd12ae 0x3722155c64b0c9a 0x4747fa45758d8e)) (q (w 0xb7c137897f113e 0x27be32688dd1d56 0x7cc21287030bf9 0x25844ab86c70c16) (w 0x17341e683d1203a 0x2a544ec89ef0b8a 0xe541e983cd1766 0x19343228eb70556))) (q (q (w 0x21aa155c26f0c96 0x147454488c31fca 0x3db47b149d991ba 0x276415588c312ae) (w 0x2f344b049d98556 0x3fbc47a8f291056 0x47c7b449ef9186 0x230c7b88956953b)) (q (w 0xaac4f789d89a5b 0xa43d449d9914a 0x3afc25b811d0232 0x286c222853b12fe) (w 0x22ec80e81070c16 0x27be28e88b11156 0x235c66a83f92015 0x5340838f0b1dde)))) (q (q (q (w 0x25e44788f949caf 0x7140ab4f11918e 0x286c51e87a89f2b 0x3f8e08e81191f33) (w 0x7142f785851f2a 0x395c7558f1117b2 0x3c4632186471fde 0x25fc2bc8a9d1501)) (q (w 0x14745e386c70a76 0x164c29d4a819fde 0x3b6c2c9c51d1f32 0x7140ab811d0232) (w 0x3aac7888a8117b2 0x191c32189ef1cae 0x31244564a819fde 0x25e48138bc69caf))) (q (q (w 0x3ca4415895a9e23 0x190c5408e571e22 0x21e2540cfef0c8e 0x21c444c889519aa) (w 0x191c7f78a81055a 0x276615589d90c86 0x2a065598f8b130d 0x3b860a681071dc1)) (q (w 0x3e2e4ef86131435 0x27642e682ab1a59 0x3e566a288d89a5b 0x8341c186570caa) (w 0x306c4fc4ff18a3a 0x7cc1fd842d11e6 0x407445c88ad0d8e 0x3dc447548f39176))))) (q (q (q (q (w 0x3dc67b6894e9837 0x55c08e81190b25 0x71476d8a1b086a 0x3fc44798c1b17b2) (w 0x1714155851d1dc2 0x191c32189d90b9a 0xb6c42845939a5a 0x22fc45c8b5f0202)) (q (w 0x2a8c7548b6291e7 0x409c4ae4b638202 0x23cc5b1838312ca 0x3dc2479c11f041a) (w 0x23cc72b8f111e52 0x34b432186470b26 0x27642e685c50556 0x23ce1fd8eb28b27))) (q (q (w 0x2d8e44c88790daa 0x187a60dc63f1f16 0x306c44a86c71d1a 0x17342e288751dc2) (w 0x329a60dc215041e 0x27642c98c1b0d96 0x183467d4593801a 0x34b61298f8693b3)) (q (w 0x34b446e8f8b178d 0x183432389d913ba 0x182c80949d9952a 0x190c45e8ea99436) (w 0x22ac45d86c71186 0x34b669688ec9dc3 0x2eb2754cea912f1 0x3aa44634bad9e92)))) (q (q (q (w 0x3fbc69686c7175a 0x94c7358288975b 0x231a754c6c71d52 0x34b47548f371eda) (w 0x27745d685cd1fe2 0xe545d989d91dc2 0xf4c54a83c107a2 0x3fbc5b149d9879a)) (q (w 0x335444c4a958c7e 0x261c45288790c86 0x21d460d8a95112a 0xaac4ec82ad10e2) (w 0x342c983cd072a 0xac408c84488557 0x255c78385cd12fe 0x1934322902312da))) (q (q (w 0x164e0a6826f0c96 0x183432185cd13dd 0x164c67d88c31172 0xfec12d80b493b3) (w 0x3c1c7f888f513df 0x5343238bcd12ae 0x3fbc2e68efe952b 0xdca5b1c14d1fe2)) (q (w 0xfe423a843f068a 0x33546df86d504b6 0x190c36388d718ba 0x3c1c7858eef175b) (w 0x23aa696c14d020e 0x1c5431384491e7e 0x4642318fd50d3e 0x25fc2a88c53023a)))))) (q (q (q (q (q (w 0x2542224c3470a3a 0x28d43218115130a 0x1744475895712a6 0x14ec25b84490b9a) (w 0x28d628e83471436 0x2f144638bad11b9 0x2d8c4ec8d2d146a 0x41c2244a358b26)) (q (w 0x2d8c51a8c1b10ea 0x342c989d9152a 0x23d2224c2ab0e3a 0x2d347f78b5f15d2) (w 0x25b44ab89690b9a 0x192c32686451252 0x20ac2e68f628b27 0x2f3467d88a512ae))) (q (q (w 0x1c74006860d0c8e 0xe0a4ecc4490556 0x173445c89531b5a 0x28d60a68fef041a) (w 0x2a564b0864312b5 0x329c7888f291056 0x164c4ec8a351cae 0x1c7400684490d96)) (q (w 0x3622483cd0556 0x242a155c2df1fe9 0x1ec0ed44498c9a 0x1ed42e6873d0faa) (w 0x3b5c0d1872b0e5a 0x147476a810f01f6 0x286c7ef89de80f7 0x61c7ee807b0347)))) (q (q (q (w 0x24143638ed518ba 0x242c32386431206 0x241c47c86eb0a3a 0x20d422488af1192) (w 0x34485407b801a 0x36fc7da8e14830f 0x190c481890504b6 0x1ec47081870c8e)) (q (w 0x112445788350136 0xd1472c407b801a 0x11d421f82ff16be 0x385466a8c5d0daa) (w 0x1b1c4708b071b7e 0x190c4818ff1120a 0x1ec083890b0c8e 0x232443e890711f2))) (q (q (w 0x1ee0068449115e 0x18d20c3c45114d9 0x304415a80950d0e 0x21f435886e50dce) (w 0x21f47ad883483b7 0x387c3844593915e 0x76c3658f1b088a 0x182c1178a6f159e)) (q (w 0x76c0cc894883b7 0x241478d84450b26 0x191c32188af1206 0x1ec365890b0c9a) (w 0x363a0ccc00d0a3a 0x3422441db822a 0xd7c1988f9a8e7b 0x47c50d80f5020a))))) (q (q (q (q (w 0x11143808f2911c2 0x164c3058f1b0c36 0x190c4818905045e 0x1cf4457890b0c8e) (w 0x23e40cc807b0d96 0x3c15a400d801a 0x1ee0e48860801f 0x3eca0ccc13306f5)) (q (w 0x143406a45938482 0x276632488628e7b 0xcb251ac4ff0be5 0x2212536c0d505e6) (w 0x14042f94ae99e56 0x2eb63738f5496c7 0x1c343388f2b001d 0x14ec772853c801f))) (q (q (w 0x16fc3824c1b9ec2 0x17646574d2d8cde 0x395e74f834e9b5b 0x264a72cc07102b5) (w 0x33ac7d785fd16a2 0x3b8626089209d53 0xf1c3848bad0e15 0x3b867708704975b)) (q (w 0x2b3a772c2611f91 0x3be2788c6711e6a 0x16dc5d64f1b8616 0x144c05184d09e6b) (w 0x3cde33784510b7e 0x2ba279fc219069d 0x32427aac60b1e22 0x319636a8f2b18ca)))) (q (q (q (w 0xf6c56782d30349 0x3b9636a8ee49923 0x3b607685730a65 0x14ce1a18a790726) (w 0x2e6a2b9c33d177d 0x4cc7c74a79867a 0x3c3604c8f0c977f 0x4002100c2011ab5)) (q (w 0x1b1c6964f618d9e 0x297e21c8a5e9a5b 0x32a23d4c4350f51 0x2744da4ca98da6) (w 0x2d9e21b8b66936b 0x33ba4e5c4371395 0x41c7964cef803a 0x11e04980469e5b))) (q (q (w 0x2eb2653cca71f41 0x1b1c79a4bad8d8e 0x29de7828a769e6b 0x29a2403c363100d) (w 0x10dc71c4a69886a 0x34263678d089c73 0x39027b1c71d1fe5 0x10dc2324e418ca2)) (q (w 0x3d660048f5888cb 0x3e023c4c0990f11 0x7940d64f7183fa 0x3e363800e835b) (w 0x229a78fc0191e3d 0x8347cd48a794be 0x1b2c1ec89ea9f03 0x272e02789ca9f0f))))))) (q (q (q (q (q (q (w 0x25ea60fc1e3183d 0x7dc4bd4f8f83ca 0x3e6e38e8fe692f7 0x3c7a007c3c7001d) (w 0x17447ba4f1f83c6 0x3e860f68cea9eeb 0x1462488c2311221 0x33ac7a34d059a0a)) (q (w 0x1b546a74f4783da 0x1af41bd4d4f84b6 0x1ae43864faf8d62 0x18dc276868a9f6b) (w 0x97403580bf091e 0x3af438644ed88ea 0x14ca75ec579088a 0xf1479582b50dce))) (q (q (w 0x182c7728e170a67 0x2a827e4c33d0d96 0x1a12550cf2b1732 0x142c00d4b999bee) (w 0x1ccc32d4df78a22 0x3f7e0e481568cb7 0x20a27f3c21b06a5 0x122a7f8c1d103ae)) (q (w 0x1b42454ff380b6 0x1cf605d873c9feb 0x3ffe46b810d10c9 0x34941b7805516cd) (w 0x2fd428e8105023e 0x212451d8ac4a003 0x21c21e4ac591ea 0x3b646a9859b08b2)))) (q (q (q (w 0x210c08088649db3 0xc441858192a017 0x406e1e28ca6a027 0x22f280fcc83150d) (w 0x40963e588bb0c7e 0x147450d8ebd0a75 0x22e432289509d7b 0x40ae3258862a053)) (q (w 0x1914432502d90a2 0x230a818c851205f 0x2d32819c6430c8a 0x255a81ac5cd18a6) (w 0x40e645c90378c9a 0x2ada81dceb710e1 0x1c6c7968ab7880e 0x135426e85f30e2a))) (q (q (w 0x17342a98a5900a6 0x15ec71c503d8a3a 0x154c029900d0b0a 0x173452c903d0a3a) (w 0x164c38d500d8a3a 0x7d62e68a5903ea 0x1c5434f8f2d1835 0x25fc029862716b6)) (q (w 0x14742e68a59207a 0x1734629900c9837 0x4341d29014a01b 0x40f632688f4a02b) (w 0x6bc0bc503f915a 0x67c0d280ad0402 0x5e60f683d90b6e 0x41062d185d90bf9))))) (q (q (q (q (w 0x41047a3864d195d 0x407430581871f42 0x7b467d86c72066 0x29f63638a7c9e8f) (w 0x6564128ba50329 0x65410085df1b59 0x142c6b441958c9a 0x17641c48f268403)) (q (w 0x65446182011dce 0x5e48088f4714fa 0x192c476417983da 0x7d21c4c8ad032b) (w 0x12c43d44a7d87d6 0x1acc3608374974b 0x147453e900c9ad3 0x76c4424dad868e))) (q (q (w 0xa8431c82ff08c6 0x76e30586d504c2 0xfac6ff8f472011 0x3cd478881db207e) (w 0x36b481c85b72076 0x407430590152022 0x33ec36390232066 0x76c00742a1801a)) (q (w 0x16dc81d86710dfa 0x40548088dad2072 0x182c15086c72046 0x34819901d19f6) (w 0x3c6488424801f 0x36b481c85b703ce 0x407430590152022 0x33ec36390232066)))) (q (q (q (w 0x79c0b1400f801a 0x2a346ff81152012 0x40e4007903f07d6 0x408c80a90111b5a) (w 0x407430586c7001a 0x10fa007ccfb2066 0x4547e442a188ea 0x173453e8553207e)) (q (w 0x40ec28e85350a9a 0x3c67d9033203a 0x76c2994425801a 0x1b1c81d85350a9a) (w 0x4074305800f1c2e 0x4002299ccfb2066 0x47c5af86fd8ba6 0x5e48044c919fde))) (q (q (w 0x1c81f83eb1922 0x3d8421290390a66 0x182c0c3800f1c2e 0x227c30686c7203a) (w 0x3428e8cfb2066 0x4542318d8e801f 0x10964ea895082f3 0x19e41bd83e30e35)) (q (w 0x45431c86370d82 0x1b5452c855308c6 0x14bc30b45338b9a 0x126434d84470a72) (w 0x1c6c67b8717069a 0x304c1748dc316b6 0x2fd40878c691906 0xfac5438f8b1daa)))))) (q (q (q (q (q (w 0x14746d6895311d6 0x234a297c0070c4a 0x23b234dc8c714fa 0x1a6c297894f14fa) (w 0x79c7a9452f8a3a 0x4641ca8f3c93ab 0x41c5af8ebd023a 0xd1c363860d0a3a)) (q (w 0x3246313855098d3 0xfac1998ed51ded 0x172c7288b669c2f 0x3fbc08f8d2502b6) (w 0x147407a810503ae 0x3bde365901a9d7b 0x3af4258863f0f51 0x34940ad85f5009e))) (q (q (w 0xdc07a81d7023e 0x3c4628e853b0a72 0x3c12d851d0a65 0x3cd60e981569e4f) (w 0x147453e90351065 0x1bf637e8fee9e8f 0x17cc4e584d512dd 0x16140ae8a5918a6)) (q (w 0x286c0ab85ef0232 0x1734755851d03ae 0x3aae31f886292df 0x1b2c1e28c070569) (w 0xe0c3298990980f 0x191c7bd4fc987d6 0x2f1c5e28ac5958a 0x25bc75e81070202)))) (q (q (q (w 0x281c00686eb0c4a 0x2a565e68a949ef7 0x406e35c86ab0e11 0x197c81ac5d11449) (w 0x3f541d183a5080e 0x47408c8f3d1f32 0x25744b0904396be 0x14f429d84b7086a)) (q (w 0x40d42ce50458a3a 0x3a141bd87d907c6 0x2d9a81ac331022a 0x363c02790478ba6) (w 0xe9481a81590aa6 0x112c5648355066e 0x189437590450c26 0x2a5412d86d51ef6))) (q (q (w 0x14ec25b8435001e 0x14740068a070a7a 0xbfc6618ff49ef7 0x363c231863702b2) (w 0xcf47a68d8b022a 0x14f42228f7b178a 0x281c007851d04b6 0x47c7e44f7b952a)) (q (w 0x9bc7bd8007178e 0x3dee0068a07001e 0x40437583631589 0x2b165038107178a) (w 0x349426d83eb2001 0x2b145e38fc99fde 0x3428e8a071ef6 0x1232562ca950c4a))))) (q (q (q (q (w 0x8fc0228d8902f2 0x26c516828f0592 0x2b140bcca9504b6 0x10fc7ae4f7b801e) (w 0x3d345e1812d026e 0x18940078a191ef6 0x38a5e1cac5152a 0x38e28e8f8b1daa)) (q (w 0x3dee431864710d5 0x2f1c54a851d14f9 0x34ea5e1c00d1786 0x11140754d3b822a) (w 0x34ec075ca1b1b1e 0x2b1404d8bc3175e 0x191c44a4bc3801e 0x9bc2974d3b914a))) (q (q (w 0x3c5628179152a 0x3c4c71f452f801a 0x14bc71fc5e71f02 0x43c0bc8bc70666) (w 0x3c5e2810d01f6 0x2f0c5628a950c4a 0x4540e2816682f3 0xd6c1ca8d8f0822)) (q (w 0xbd46c3898b08c6 0xabc12b828f060a 0x5e43658ef7054a 0x2a54562809b1a76) (w 0x33520bcc00f001a 0x25b460d452f85fe 0x3f8a562d00d0c86 0x25944218b5f03ae)))) (q (q (q (w 0x147429d84b7086a 0x75c51e4bc39436 0x25dc4b6884914d2 0x3c9c2bd8bc30c86) (w 0x14ec25b81790c1a 0x28f60068a1b0a3a 0x96c1988f2b06f5 0x19c408a8fd50daa)) (q (w 0x2d7c08e811912a2 0x254c41f864318d2 0x28f446989571122 0x3c28e8a1b086a) (w 0x210a21ac1790c1a 0x3c9c51ec8d7020e 0x10d47838eff0c86 0x5e43068ac4886b))) (q (q (w 0x340a6809d06c6 0x237432188d6958b 0x10d47938ac51837 0x3bac0ed8cd4886b) (w 0x76e00781790c16 0x2544562c64312ad 0x10d60ed843518d3 0x361e3128dad0019)) (q (w 0x3421a851d0d35 0x14e425886988d37 0x33dc2bc86610932 0x19fc18587090e0e) (w 0x385c80f86e1072a 0x9bc202872507d6 0x254c4ab86c7001e 0x81c6a286d91daa))))))))) (q (q (q (q (q (q (q (q (w 0x147400681790c1a 0x68c76b80fb021e 0x189434d8d8711d6 0x10d400381790d8e) (w 0xfac2e68f648d37 0x3ec087872b0ef2 0x31a428e8ed501c6 0x1c34d8c1b12f2)) (q (w 0x3c137800d086a 0x28942e98f7481c7 0x3e6479e81c9080e 0x2d7c08e81191faa) (w 0x179c0bc860d0dd6 0x147429d84b7068e 0x10d64b6800d1436 0x3c21a8d491091))) (q (q (w 0x10d60ed8c1b01c6 0x5e430686eb2085 0x14ec25b83470bce 0x25940068a1b0a3a) (w 0x4546c4469b8c86 0x210c04d80eb16bf 0x3c21a86430d36 0x10d60ed8c1b01c6)) (q (w 0x190c7ff8efd1085 0x10d4083810d1e2a 0x3c13781db1836 0x1ecc23441db81c6) (w 0x28940298e93086b 0x125c2e8897f0aa2 0xd541a983a30cbe 0x23c425b8dc9042e)))) (q (q (q (w 0x68c29d844511ea 0x179c28e86eb1436 0x4054312800701c6 0x5e430586c703b6) (w 0x275480f41a3801a 0x3c244168ed50b6e 0x38c137851d1dde 0x189400681db000e)) (q (w 0x5e4007860b1dd6 0x68c08780fb020e 0x31745df8f888cbf 0xccc71f469b90aa) (w 0x1894071865f0d36 0x1b1c0ed9015001e 0x3ec00681790c16 0x33ba0d1c1a3021e))) (q (q (w 0x145c440802503da 0x124423a846d022a 0x20c404d8f3b01d6 0x9bc50d8383088a) (w 0x3e8a075cc5d11b2 0x20c40f681670262 0x61c07583eb0dfa 0x182c0d188c718ba)) (q (w 0x5e4363800f0c4a 0x340ed800701c6 0x11343d68eca81d7 0xe41d184b717ea) (w 0x277c522853b1faa 0xccc7458ed51436 0x45454641a38a3a 0x197e4358f071f12))))) (q (q (q (q (w 0x197a34dce3f1085 0x3ec087869b0c86 0xccc6b981a3020e 0x3c0758c1b12f2) (w 0x1c07181790c1a 0x3c72071c00d03b6 0x3c0bc80e31d1a 0x94c704837281d7)) (q (w 0x8543808703180e 0x1b1c30f861d1f7a 0x3ca41eb833d045e 0x76e04d88488347) (w 0x3c28e8ad10345 0x212232fc0e302f2 0x9bc4b683831eb6 0x1a6e0718179001e))) (q (q (w 0x190c4a88f5b1785 0x111430f82150d36 0x197c00389791436 0x1b1c306800d01d6) (w 0x3c0bc80e3045e 0x21e47ad8f468dfb 0x38c441800d11d6 0x1d02381c179001e)) (q (w 0x1c9462883d914fa 0x1c0c2bc822f080a 0x3c74222851d0a72 0x3400780e302f2) (w 0x286476c47038dfa 0x38c007870313ab 0x197441b470382f2 0x25dc78880f5020a)))) (q (q (q (w 0x25b44ab89691092 0x3af4421465d8a3a 0x275432e864312a2 0x220c003870312f2) (w 0x5e4071800d0dfa 0x254716465d801e 0x1adc19f8341087a 0x2cac1ec835f18ba)) (q (w 0x3c7411786c710f2 0x1bf6441860b1dd6 0x1bf4312851d1f91 0x3c0bc80e3001a) (w 0x2e5c056470381d6 0x79c7a883d9034a 0x19741f58ec31052 0x8bc3058a6f1dd6))) (q (q (w 0x147400685390af2 0x3ac37e8f1d088a 0x3174381882d01c6 0x3600781790d8e) (w 0x10cc04780830879 0x3c740068d530b36 0x38c0bc860d001e 0xe0c7ad8842801b)) (q (w 0x85434d864312ca 0x25e450d84450c3e 0x1b1c137865f000e 0x3c0bc80e3045e) (w 0x2b341b640eb801a 0x3494435862b07b2 0x25a4424811f0202 0x25e411786c70a3a)))))) (q (q (q (q (q (w 0x5e407180eb1106 0x3e02219c00d001e 0x47c08283d9159a 0x190c421900b01ea) (w 0x25e411786c70866 0x5e407180eb1106 0x3c4ea800d001e 0x38e2006c0e302f2)) (q (w 0x4640ab400f89ba 0x3ae08e815681c7 0x1edc6f685670aa1 0x4742a941798f66) (w 0x1edc0bc85670867 0x248232ec4ff0b37 0x1154679465f8dca 0x1bf636184088d37))) (q (q (w 0x3b9a381c50f0bf5 0x27f2490c5a70b72 0x20475049778a5a 0x99423a814313ab) (w 0x2e5e7a4888494df 0x115452b8ba91d7d 0x27e25d4c60b0b7a 0xe545e1c42d0646)) (q (w 0x2fc4749840e99df 0x24e439985cd18ae 0xd5267bc00d121e 0x39d26a4c41104ee) (w 0xe543848d738b9a 0x2f5c67b86c91a92 0x3a5c03a81150232 0x2374158815d02ae)))) (q (q (q (w 0x31b477c4bd78c9a 0x1ccc67bc39717e2 0x55c03a8d490232 0x231c47882b102ba) (w 0x1c125ebcbd7000e 0x15e46b9870905b2 0x55c08a8ae90016 0x21c445a88ad0d92)) (q (w 0x2f6a5ebc00d17ae 0x22141ba8d7307a2 0x55c08a86d507f6 0x148c39b8be6910b) (w 0x13fc5b38a590872 0x2f6e2e68c530be6 0x2bc42bc88850891 0x148c52c488597ae))) (q (q (w 0x7bc67783549ae7 0x141c5ed880b005a 0x17cc02585791186 0x38c0ae81570bde) (w 0x22bc3648afd07f6 0x221443888b51156 0x2f5c312800d0a9a 0x3a941558bb2910b)) (q (w 0x203c5b082ab872a 0x21e44788fed0562 0x1c47088ad118e 0x1122442cbd7110a) (w 0xa0c5f14bd783ae 0x205c42e83d3085a 0x19346ea428387f6 0x22241414cef801a))))) (q (q (q (q (w 0x361e1e98bc28507 0x22941fd882510d6 0x3414186c90c9a 0x7540e28bd719de) (w 0x16f46c34bd78396 0x202c42886c907f6 0x2f5c43888b5115e 0x7540eb81c5001a)) (q (w 0x3a945b04bd78396 0x2f5c4708879101e 0x22140eb81d50396 0x84c1088376910b) (w 0x33be2f3872497af 0x2f6c49e4d87910a 0x37265d48cfa9b5b 0x79400686251b5a))) (q (q (w 0xa6c2f94dad87a6 0x1cdc2e684991bab 0x24a44b6857f0b1a 0x2bc46d68bdb10d6) (w 0x5740ab80750232 0x1c526d6c6250562 0x1a7c5128e039c06 0x1e8c1aa83531d46)) (q (w 0x13fc5ed8179005a 0x17bc5c785f30096 0x230c071815d02ae 0x22c445f88ab15fa) (w 0x15346c384051b5a 0x2ea41c44d878c4a 0xe541d2885503c6 0xe2646388ad1a92)))) (q (q (q (w 0x115c1e386fd0a91 0x24f237ec09f034a 0x38260068dad8c9a 0x17b43ea852317cd) (w 0x99423a89d48fab 0x38b60e28dc893ab 0x382271fc33106f5 0x361c67783d31c5a)) (q (w 0x13745b34885910a 0x38262e281bc99df 0x361c44281cb2021 0x3471688b4910b) (w 0x72c42883d310a2 0x196a716c1d7115e 0x38b232dc37d005a 0x20a2442cd87110a))) (q (q (w 0x98471f4d879c8a 0xf445d983511e92 0x4022716c6d5072a 0x33dc6a44885910a) (w 0x243c49c88fd0e66 0x21841d28d4899ef 0x38fe2d785bd1202 0xdd41f1827b081d)) (q (w 0xe5436a87090d7a 0x1b2471f84491a92 0x454006807519ee 0x9ee0ae811d0232) (w 0x346c71fc67119f5 0x103451889ec9c8b 0x16bc722839505b2 0x22d445788b915d2))))))) (q (q (q (q (q (q (w 0x4545eb800d04f6 0x79c6e4427b8daa 0x35241d2864d10d6 0x3467b87250892) (w 0x87434d890293db 0xe546a483551202 0x3403a8cf713da 0x9ec0ae811d0232)) (q (w 0x103478d840e84f7 0x1a6c67d49ed9d26 0x9ec45a88b919ef 0x237213dc885001a) (w 0x1ccc749840f062a 0x2ba415b815d00ea 0x22ac46c88cb1192 0x46408e8bd704f6))) (q (q (w 0x203a13dc6d5022a 0x239c47080770712 0x5740ab827b115a 0x192c49a427b801a) (w 0xa942db8bad0713 0x23f40e48ae910ba 0xa9636a8bd71266 0x1af41bb8e3f071d)) (q (w 0x346c80d87090d76 0xe3e2d786c90daa 0x194c18388591199 0x98438b840b078e) (w 0x86c1ba837707c6 0xd441aa83310d3e 0x72481c838f072a 0x112436a8bd71d2e)))) (q (q (q (w 0x2840d242a5854a 0x2f5c5748825071f 0x40443268d498daa 0x23341f68f7c9b93) (w 0x2164435869f0436 0xf6c1a8835510ce 0x16bc5748dc9072a 0x3a5c0e981c90e4a)) (q (w 0x112436a8bd7038a 0xac444282a51b5a 0x372608a827b001a 0x214c1c7c3db071d) (w 0x7242d78ae9101a 0x233c46488d303a6 0x221408a8bd71b92 0x1b5413d81c5001a))) (q (q (w 0x27c0db80d49b93 0x4f42db87e51d1e 0x145c152885d0286 0x24cc47e88170392) (w 0xac413d81c5110a 0x37240ac807700da 0x16f437e41b7801a 0x224440d88611eee)) (q (w 0xb546ec46fd8d92 0x376475b82b49bb3 0x1c2435e86e70812 0x16bc3648d1b2036) (w 0x265482385549bb3 0xd4471fc6a3066e 0x1bf43128dd9072a 0x37640e484489bb3))))) (q (q (q (q (w 0x71444281b7054a 0x1d403b82b104f6 0x6de0068dc902b2 0xa9636a8bd715d1) (w 0x1f9404f8a6d1831 0xe3c1528143027a 0x72428b885d0b6e 0x3449988fd102e)) (q (w 0x6cc2fd4a6d838a 0x28428b80d50342 0x19242d7869b103a 0x16bc03b806d1a92) (w 0x1a6c4ec41b3854a 0xf6c0d949d990d6 0x72439289d9054a 0x171474041b3838a))) (q (q (w 0x145c48185fb043a 0x240440885af0d36 0xd4c05189d293b3 0x17640d789950342) (w 0x80428b85fb0b8a 0x202400c88a0835f 0x6be2d7869b035e 0x6ba4e9c09f0349)) (q (w 0x1a6c43141af80ee 0x50c09e81ae9a93 0xd4410e83951a92 0x6cc37e8e3f06a6) (w 0x6dc53689d90392 0xac413d81c5110a 0x56403a807700da 0x30320d7c6251b92)))) (q (q (q (w 0x17144c985530a36 0x20342d785170bf6 0x1dc0d788cf11a6 0x344428dc902b2) (w 0x2ba20d7c27b038a 0x6ce2d78871071e 0x5dc0d58b7d01a9 0x1b437ec19d036f)) (q (w 0x4546888159013e 0x16bc40588510366 0x22bc45c81d30392 0x3444281af116a) (w 0x6be81f827b038a 0x177c0d9c0bb0381 0x168c2d98a0284f7 0x55c08a8f6293b3))) (q (q (w 0x1c2c3378cfa94db 0x8c00c87e495d3 0x280c4ea8ae91c5a 0x9ec4ec8e8f0bb2) (w 0xcba13dc3fb0e3a 0x192c49a8c4f055a 0xf4c53d842d1b26 0x205c0e3885d0b6e)) (q (w 0x233c08a83fb04f6 0x71438e800d116a 0x38fc13c835284f7 0x29b413d815900ea) (w 0x233c45a89330562 0x151213cc00d0c4a 0x3eba13dc6c90a56 0x10b438489f904c2)))))) (q (q (q (q (q (w 0x27e64429038865f 0x1c2419782111f5d 0x84c108837a865f 0xcbe36a832f1c5a) (w 0x1b24536c11507f6 0x2072574c71d0b5e 0xd4c10e887f0d36 0x56403b80751c7e)) (q (w 0x1c742d7862515d2 0x1c74754469b8562 0x2d9234dc69b10ff 0x13c5b34ae98e3a) (w 0x26542aa84db16cb 0xe541a886a3066e 0x34440148ae9189f 0x29b431283fb065e))) (q (q (w 0x56436485af0e3a 0x1b2434d88ab14da 0x27e40f9871d0b5e 0x9e60d7888504f2) (w 0x21e400384050555 0xbc421842ab91e2 0x2a740ab42f18856 0x1c7415582f1038a)) (q (w 0x23ac15886c90b5e 0x22b4463887911ce 0x221400681af04f2 0x32fc14541afa012) (w 0x24747728b4484f3 0x1c2480d86bd0c6a 0x18d2155c25b0daa 0x29c7cf432f9986)))) (q (q (q (w 0x67c0d28ef902ea 0x390a218c0290e66 0x21cc0d2870d0086 0xa2234dc5af03ce) (w 0x10647a4870705aa 0x96c6b883710d7a 0xfb478b441997b2 0x148c4c1835118c2)) (q (w 0x315c5c786a30d3a 0x75c442c5cd0a66 0x24e4467893311fa 0x3cc24fcc00d121e) (w 0x29b62de85a70b72 0x15e42de800b10c1 0x3f7c72d840c95d3 0xc146664d118392))) (q (q (w 0x14ca666c41102ba 0x3526464890114b6 0x4540ab84070e2d 0x19e45a282ff1f5e) (w 0x406c36c8635123a 0x96c36a8ae90e12 0x2ba612d89f9074a 0x406c48e8b190555)) (q (w 0x33340eb88610b7a 0xcc435182171a22 0x1b54574835106aa 0x3dda4fcc25b13f2) (w 0xc84772828b0116 0x2244430881b078e 0x344466681d703a6 0xd441aa8331042e))))) (q (q (q (q (w 0x96c36a89f9072a 0x15e455482aa93f3 0x3a4a574c1d70016 0x10342cd8b198622) (w 0x17cc5c784ff0822 0x75c31285cd0016 0x237457483950b37 0x27e446c88cb11a6)) (q (w 0x2f9c710901a93f3 0x19e433f81930c6a 0x148c1a98715057e 0x14cc75186a30d3a) (w 0x23e436a8d490b9a 0x23e64648901120e 0x242c47c83951a91 0x221247cc25b13f2))) (q (q (w 0x173462985330872 0x39ac666488583ae 0xe946bc8d1093f3 0x182c1188aee95d3) (w 0x6bc39288f89a93 0x18dc4c58ade91f3 0x260c38a83e30cf2 0x1b542e685330d3a)) (q (w 0x24cc44288fc8a67 0x3447c86c90eb2 0x2172442c1af04b6 0x3caa47cc5af0b6e) (w 0xe3c3f2837b0046 0xd4c40b89d50662 0x1ccc014802d00e6 0x217449e81e713da)))) (q (q (q (w 0x23e436a890f1272 0x6d435c8d4e93ab 0xb4c16a81a10e1a 0x103c182828b047e) (w 0xdec7df83e30d36 0x6d60f3825b0daa 0x247410b84f104f1 0xcc4360898b06a6)) (q (w 0x6d47bd427984b6 0x23e412d89d51f7e 0xe541d1806d04f2 0x45408c811d13f2) (w 0x2ba4006815702ba 0x20920dac6d504b6 0xcba4eac81d0c8e 0xb4c38680db0d72))) (q (q (w 0x96c36a828b05aa 0x3caa197c099064e 0x3b944ea832f1a76 0x96c36a837b1f7e) (w 0x27567e88634865f 0x96c57488f9065d 0x10fa197c00d0daa 0x9e448e8b750126)) (q (w 0x1b5410986c1068a 0x21ac349871684f3 0x1a4c69d83c68d27 0xe541a8840b0d3e) (w 0x3b947df832f07c6 0x1b5412d8ae906f6 0x3c7c3f2432f84f2 0x2472349c85d102e)))))))) (q (q (q (q (q (q (q (w 0x3524fcc443087e 0x6ac33a8b7d099e 0x1b9c1c9870d02fe 0x2e468c828a8357) (w 0x37940d582b50642 0x27e46a4869b100a 0x6ae09e814304b6 0x1b5410a82ad13a9)) (q (w 0x8a4516439384b6 0x50c09e89f91e56 0x23e40d586928ceb 0x313c33a813d0286) (w 0x56403689f90052 0xcbc08a8143027a 0x96c5748625001a 0x6ae1c982790daa))) (q (q (w 0x6aa197c52f1c29 0x6ae0da81c503a6 0x247427984c70a91 0x3b9436086c31462) (w 0x16bc1ed83c71e56 0xd0c16882b4836b 0x376c0e48d11199a 0xaac1ca81b510a6)) (q (w 0x16bc43a825b0daa 0x214c78f880c836b 0x3f7c0e9888100da 0x2aa40a1813d02b2) (w 0x3efc5e242ab822a 0x264c2638d6689e7 0x1b04361870d1a9e 0x79c2d784f30d7a)))) (q (q (q (w 0x31943618b84898f 0x21d4263870107b6 0x9ec0c044c78b5e 0xc044d285f70386) (w 0x262c48e8b450802 0x96c3608343068a 0x6d426384f30b5e 0x6ac46785af0556)) (q (w 0x191c4814181801a 0x9e44858fbf0357 0x1f9c6a481aa836b 0x242c0da8143027a) (w 0x604464800d11fa 0x205a0c0c885035e 0x3b9408a8f351ee2 0x2ba442e8cbf168a))) (q (q (w 0x18d448e88fd09e2 0x1abc36486c70eb2 0x3444281810d56 0x6060d7825b0daa) (w 0x6d604f81e7036d 0x6de1cc83a90f15 0x70e2068b190821 0x174429186e10ad5)) (q (w 0xe741d7878a84f7 0x38b435784188557 0x7140ab81151ae2 0x2d740ac441997b2) (w 0x384c147806d04f2 0x9e612d86d50832 0x96c13c853311a5 0x1b540c088f31f36))))) (q (q (q (q (w 0x113c7664181835e 0x17ec10084910bb2 0x74c036880f0a2e 0x16bc0ab8159038a) (w 0x3be213cc00d11ce 0xa4e4f681c30526 0x2dd427644198e66 0x366435a852d0ffe)) (q (w 0x2f1c6a4860b022a 0x239c47082790b5e 0x13fc0bc4279801a 0x2e3c47a85cd0526) (w 0x189400585cd0be6 0x55c08e88f1000e 0x238413c88eb03ae 0x9e60d78181118e))) (q (q (w 0x131e38e85e71d9d 0x131a279c157038a 0x131e2f384f3153a 0xd441a982ed0cb5) (w 0x27042928983009e 0x17342a98557132a 0x13ce478800702b2 0x3c34766852b1b31)) (q (w 0x2f1c3058455030e 0x72c40788550b7a 0x3447386c903aa 0x380a297c4c711d6) (w 0x3a8c34f8a250f46 0x13fc1aa835302f2 0x17cc2f78b8f005a 0x57447a85cd17b6)))) (q (q (q (w 0x13cc08c811d0a5e 0x9e420284c711d6 0x60400388c711e2 0x13b20c0c1af0c4a) (w 0x27e213cc143010e 0x281c6a48d990a5a 0x20ec2d7882d04f2 0x6bc0c08833001a)) (q (w 0x13b612d8532898f 0x20ca279c33506a1 0x6bc263883f09da 0x1b046c541818302) (w 0x118c33c83e30c7a 0x154c2ab89c11306 0x2d642a841af8daa 0x131e38d89830cf2))) (q (q (w 0xfbc4838e511045 0x2a344478a4507e2 0xccc4ef836b06da 0x38c4451452f823e) (w 0x361408f89910cf2 0x17de1f5856b823e 0x1894297865b9192 0x320a297c18104de)) (q (w 0x3a2c3c146758a4a 0x93c64187790a4a 0xb472882bf06fa 0xdb44478a4505ce) (w 0x1c19989df1bfe 0x2702349c11f06c6 0x104c48a85938b26 0x21fc46985cd0d37)))))) (q (q (q (q (q (w 0x1c3608f8157038a 0x60413786930a5e 0x31bc349452f8c4a 0x208e08f833313be) (w 0x23e428b8d831595 0x7146a18fdf11a6 0x2216006811f02ae 0x223c411870d1191)) (q (w 0x1dc40688850c4a 0x14bc44788231156 0x280a297c1810c4a 0xfc433a450f8a1e) (w 0x1c6e889150aa6 0x104233ac11f06c6 0x1c361d183550572 0x1a6e2e6811f0d35))) (q (q (w 0x3a7c41c8f9d105d 0x2a3409181210862 0xd8c00381e715ea 0xe5410b8845105a) (w 0xe9441485bd072e 0x399a218c00d1076 0x260c53e48238db2 0x20fc442c3eb0b9a)) (q (w 0x277c5228431106a 0x14bc4188181106a 0x2abc1ca82f08863 0x20ec364882d148a) (w 0x372a178c831001a 0x16bc178488f96a2 0x3441d85e70e3a 0xbc6218852f0302)))) (q (q (q (w 0x7d62e6898303e9 0xdb4218c0550aad 0x1dec7ac498b8246 0xfc43c587870e66) (w 0x88c4c587dd03ea 0x173475187431082 0x277c10b8a45057e 0x1c31282f1107e)) (q (w 0x3441d884506c6 0x60429788310666 0xe541d28d868303 0x2a346718a8685e3) (w 0xbc636482f08a5f 0x264636485bd1fc1 0x1ac435c86d91f2d 0x2696275863c9327))) (q (q (w 0x24aa4eac1e710ad 0x265a495c5af1b6e 0x1b244fe8543124e 0x3ddc7aa49278b7a) (w 0x21842de89271a92 0x3fc49588eb1122 0x325472649278302 0x1ae635c86bd0db2)) (q (w 0x1ae24cbc3170821 0x10f235cc6d918e2 0x116c2568021004a 0x24ac81c445b88be) (w 0x74c4cb46d9924e 0x21dc1ca8789102e 0x176435c8a031a5a 0x24f46d185c50bbe))))) (q (q (q (q (w 0x96c00681e71112 0x21de6d688b48f13 0x23f442e88f90f12 0x3436c88e71266) (w 0xa4a3c4c18101fe 0x17cc5c7865d8cba 0x21ac42c89278016 0x1734629885715a6)) (q (w 0x23d40eb89269257 0x314c276800711c2 0x249e3c485cd0c4a 0x75c5c78c530cb9) (w 0x10044c8465d8b9a 0x27b62e686b9016a 0x14cc10782611759 0x28c62de8cfb0e86))) (q (q (w 0x152409e84570879 0x9844c886bb1cea 0x1b242e689ed04ca 0x28c449549918b7a) (w 0x17ca495c62501fe 0x75c32ec00b0cba 0x24ac00388e111ea 0x1972495c5cd0c4a)) (q (w 0x24aa32ec1d70b9a 0x249e3c48181124e 0x243c47e865d1279 0x18940068789124e) (w 0x9e613c88a08cbb 0x40c08e814f0831 0x213c13c441981e6 0xe4c13c478981fe)))) (q (q (q (w 0x11d435f891c84f3 0x1e241c988a113fa 0x36dc31d88a08727 0x1c9447c839310f2) (w 0x340c080ff0cba 0x197467b87248727 0x9940a18a228f13 0x1e2248ec8a1170a)) (q (w 0x2cdc7a843938726 0x205c1c7c517071e 0x554149873300de 0x23e4079810300da) (w 0x79c4448939121e 0xe3a0aac0ff10ba 0x56c0e988170132 0x79c44488f902aa))) (q (q (w 0x243c20c80ff10ba 0x604006893d1272 0xe3e32688b482ab 0xe4c47e893d02aa) (w 0x55632e800d0e4a 0x155c4e084dd16c9 0x1734079810302a2 0x37b46b98e4682a3)) (q (w 0x1c221c9c7b50fb2 0x3a9420cc5bd1bea 0x101427686c910aa 0x4740a78bda8cbb) (w 0x40423c4c0f30206 0xf4c20c492781fe 0x1b6432e86c9124e 0x10660c080ff02aa))))))) (q (q (w 0x280c27784f50c65 0x67c0d28571099e 0x7fc53d82db2036 0xb6e42e83d311f2) (w 0xa0a277c8891fc9 0x1e240ad8feb038a 0x24f407f800d02a2 0xb6c49984ef116a)) (w 0x239c42e86d507a6 0x3fc312800d0832 0xa8c1550302 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,436899747228819481),(6,16979255381),(7,33551602663466231138934790),(8,441397847553171511),(9,1744450652739608897723787269685252),(11,127008694263955),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(29,135254628819094),(35,138553834414213),(48,67103426624814251550908551),(49,67102725657544451289251975),(61,8264843959344669401113),(74,1040433780048076967),(78,548888),(90,8523251546599468048471),(95,7305698876042572267655),(99,1108003719927685270),(103,1108007568822427798),(105,6494042131851214160008),(113,391830761445163027),(117,391830761445163015),(118,117661972979867),(126,14942159953224739758086),(136,83417800140907063963435015),(146,92919471218821),(165,139102986625237),(168,5192923326016813626155941304377369),(170,5132021616057103316909369535668249),(179,92919471218838),(181,98967322140813),(184,7674777876553801015432),(188,551275048751903001356574278560723528859654),(189,945858738031607955),(192,9335092931777203462164),(195,1139544861513105613),(200,8449491581454282096700),(201,1842030525603495980),(202,125356539822121),(204,9076653868811560468633),(209,9335083933376122888361),(212,454892702778335252),(213,125357211394112),(214,66498041368786706046886039),(215,8523220012051395698710),(217,8191286718314249896081),(218,68007870329103000978653317),(219,14905446628856040898589),(225,14905478176593689411616),(237,92917927378968),(244,88520953921552),(250,1040384846075510839),(256,123709823770784),(258,262474119626695511910847709250),(259,224307217989731),(260,213861857525859),(261,16913375373),(262,5839020087),(273,454892702778163205),(274,10773348923201055662084),(281,99517413433477),(285,810742502202318980),(286,990909027553968293),(287,1026919682631049348),(293,56628540252207),(295,10847144907794660253702),(296,10847144912193109417990),(307,423386197419933721),(308,8486470664935945076903),(309,1035923583082487942),(310,1035927981732978822),(316,9335092956520309514409),(317,50583642497050),(320,8265100717857529208985),(322,1153045214430617760),(329,14905478176593689354272),(330,9445872500153832145056),(333,436896998047211552),(336,1040440926202380420),(337,1806001728584532012),(338,127005875339414),(341,14905446626656480772125),(344,391835709247488007),(345,292768063861006357),(346,102266259734690),(352,77378373722800370482413725),(354,15100993689),(376,5192923331760428754422200556494872),(379,1107986125795221654),(380,113260906021007),(382,8191345248616529993875),(385,8781474434586324025489),(391,152464114477142015958780054190553332850734),(407,1040457420823257257),(419,5704802357),(420,100067639189659),(427,12617949348),(432,9445872482560035274912),(440,104465886920854),(444,1107989974220185750),(449,262469585601320996808448745492),(452,125358553333801),(454,981889732597473426),(455,116559507759188),(456,134154714497229),(457,67793143056390650222056217432847253510),(475,262462633392378466706752110620),(477,307041168527758110209454997532),(479,1153027618351849617),(482,1139514621721690274),(483,1139514621251829917),(495,9298023808193998979227),(516,127005875388591),(521,436896997308817433),(525,1153027619761283225),(530,126459139850336),(536,423386196346060807),(537,423386199231766535),(538,1824013929413140486),(541,563003285440045109),(542,887298196832829572),(543,896305396087570564),(544,950348591616016516),(545,124804368744580),(548,12885426217),(550,1459221259950268420),(553,114362967720069),(557,1031444175731146949),(560,1026937276561686660),(562,262474421489161483201370275844),(564,1468229558850871302),(569,8412683688088800649348),(572,125906363785380),(575,1035945575865442438),(585,76171329655755785862004892),(588,15053020595190753755202),(590,923326993851793540),(592,423386199232012307),(593,932334193106534532),(595,10738671763),(596,986377388634980484),(597,436884901674221593),(598,119860593524899),(610,92919739514929),(611,74357461319966529617059902),(623,9076838540037192007846),(626,968383332164452484),(630,1040432130578718807),(633,32989308690452),(644,277330608654923736974124138512),(647,68010121088617062100770900),(659,14351972260597132320786),(663,727939573918230007726008025128),(665,1040432130377392215),(673,14765695172),(677,138005085651157),(685,122060220711062),(688,123709488226454),(692,14757823148216879308818),(693,1040379346839592985),(695,15100747926),(697,959367338091946117),(698,1139537714687279268),(713,8522819148252306530326),(717,4685516424932527643861370859388953),(737,215421516141055859897210675204),(760,3579091739247529664529),(763,1040379347040919577),(767,454899300049461268),(772,117110136438931),(775,37782953708079925550268453),(782,129757741613220),(785,144296340263207871467024375518977994047492),(790,4501505510174120886311),(795,130857387475110),(797,1040456870329131143),(812,876585),(813,69822550443164904681013273),(815,77380587606841232384024780),(821,563017030409134125),(822,13429734148748914294828),(826,252568180980959708661904621572),(827,138554371571884),(832,67077122302031),(834,13503521126143398363182),(836,16040902862),(837,16040706222),(841,30830818381368988665061396),(845,1040384846075453465),(860,9261305957132572278871),(884,138555311210682),(886,108312969494662),(892,68726725247036),(894,4564086902801737155056666663780485),(897,8302034753246746378385),(901,1153060608667254972),(902,292763115857379348),(903,382838957635182617),(913,68726255427661),(915,1751936540138848260),(916,869298094457880736),(917,1769950938648330244),(918,1787965337157812228),(919,50583239548948),(920,1751958533056086060),(921,1823994134176776196),(922,3318039),(923,1842008532686258180),(924,945855437886111891),(925,19948751844240868136501252),(926,932333093527847048),(927,3318025),(928,8264843990133075779605),(929,127008962683044),(931,3318031),(933,3252501),(934,3318037),(935,127008022667411),(936,134154848739461),(938,3252503),(939,2515281253486273311526558770700316),(940,139104663273524),(941,3350807),(942,722987208486467894123423760388),(945,3318043),(946,68726725025851),(949,3318049),(950,3350817),(952,3219749),(953,3252517),(955,3186983),(957,3252519),(958,3285287),(960,3350823),(961,1769972931565568044),(962,14352044320389790793794),(963,1783483730447679532),(964,279805280065956307777127374869),(965,1819512527466643500),(966,139103322169557),(972,307041168638452088749129302044),(973,68725181653069),(974,7859128224801036189853),(978,3350847),(979,8389255239),(980,3689691126247949647876),(981,3252549),(982,3318085),(984,3252551),(985,3318087),(987,14942340130748496445506),(988,12950091770787864870978),(989,14610298737421724516418),(990,14942268070955837972498),(991,14647120165776485146642),(992,292766964148019217),(993,4132476041012858945552),(994,14942367147398458343440),(995,515041091276020755919761637440),(996,15052948535398095282194),(997,15436906537),(998,3219821),(999,3252585),(1002,555394991147974567026202939902962109530118),(1003,3318109),(1005,7674552683927042113669),(1006,454893802491289620),(1008,756685010740740136),(1009,1026900988382969969),(1010,954843394345042004),(1011,864771401797632064),(1012,277331515939669825596911108140),(1013,1134987379439861884),(1019,80273342496880),(1022,963850593599782998),(1023,819735405523927094),(1024,1035908187637710950),(1027,7932991765037983121540),(1028,657604719426961424),(1033,9003038028203050606742),(1034,1153060604975915181),(1041,1130456838622945335),(1045,76473081355682694657548450),(1051,123314344747336099095494722),(1052,684627416702812184),(1059,563017029469773901),(1062,1153060607123431581),(1069,1008886589873487968),(1076,106114214731926),(1079,968379483134885942),(1081,8744783632612264771741),(1083,14228455508),(1085,1010189298707611369461237751830),(1087,9335065917328144465972),(1088,810728206269186100),(1089,125906363785385),(1090,1040384846075535415),(1091,47833453633555),(1093,33539064520742),(1095,633901772974222057192153088024),(1097,68725315878991),(1099,1026940575633997924),(1101,423386199231766547),(1102,824251651548455047),(1103,1376363),(1104,1139534415078375558),(1105,391851654649405465),(1107,20771337617170997999964174930765987844),(1113,1134992872366907445),(1120,68725584339004),(1126,2150098844208105591415719610859524),(1133,119989023840511190087385094),(1137,10268885125),(1138,2150098844208105591415721020260358),(1145,135252883726499),(1148,1139534415614607388),(1149,125908377272456),(1156,319791311362375687),(1160,125905424138373),(1162,423386197419933718),(1164,1040455772025577638),(1166,9335092956520309514402),(1168,9335047913926496157736),(1170,563003284902903825),(1175,47832447107091),(1181,119989097627488584571437060),(1188,1139514621720789020),(1194,119687567144360528807575596),(1199,19647332235249081842548777),(1203,436884902143926289),(1207,3579060210200840708116),(1209,9298172444026011648160),(1211,139102516387987),(1212,15436529718),(1213,7121258456904046452889),(1214,8389378110),(1215,51682885672982),(1216,563009333223923780),(1217,6308913214),(1218,127005875314838),(1219,382838957366747161),(1220,1098984424098644125),(1221,423386197420032007),(1222,67077591801911),(1223,67077793439806),(1224,5192923326018031250917633181884503),(1225,138004212793406),(1226,51682885394454),(1227,508942496047562769),(1228,34088551882774),(1229,563003285574426644),(1230,846764701413171340),(1231,84122774044758),(1232,134154714497157),(1233,270245118056046617),(1234,74357461319990176701268134),(1235,1134995625105686592),(1236,123705327009928),(1237,106115691282594),(1238,106113140965512),(1239,51682885673030),(1240,689133215487361088),(1241,7932847631706153353351),(1242,15717068780757343856017412),(1243,68311392817365298125914152),(1244,1108012517094514854),(1245,127008023134358),(1246,8389509214),(1247,9335065933273747693721),(1248,60479448473622),(1249,846776246285287571),(1250,1099002018432434381),(1251,8389509182),(1252,1107986124788383891),(1253,3689691127350883926025),(1254,14899929223),(1255,67076518060087),(1256,68725785501751),(1257,8117414157133615865989),(1258,1013415480079679516),(1259,1992356458997481521156),(1260,9335065932723455115348),(1261,16577429685),(1262,869296994543542434),(1263,30240126828564),(1264,14765695181),(1265,35737819283488),(1266,84023517582450822507331602),(1267,262470492037476332793191841836),(1268,118208238657683),(1269,134153036538003),(1271,8523265057398551486551),(1272,10939998248),(1273,106115154387079),(1274,123708011389064),(1275,109407715909714),(1276,69822218352273219801628804),(1277,123707340300424),(1278,139102516822173),(1279,13758939272),(1280,105015844151461),(1281,981901280825409620),(1282,135254360342663),(1283,15302066200),(1284,8523220013705227059332),(1285,1071983718196240553),(1286,8449559153044570308740),(1287,855784546259771542),(1288,1108012517094178982),(1289,9297843613625530097688),(1290,7822144650911939199040),(1291,725165861937872960),(1292,11342733465),(1293,47834460618772),(1294,1031448024155627655),(1295,123709488152726),(1296,6510305342),(1297,116010759012502),(1298,6308741171),(1299,1139534415481462938),(1300,46733808001044),(1301,127005405552775),(1302,1040432130579267720),(1303,10201391128),(1305,1040440376714575934),(1306,508960090515693600),(1307,968374537145335958),(1308,118208439959606),(1309,139100503318685),(1310,8486313005409049944085),(1311,563017029805056029),(1312,563017030140600349),(1313,35738154885152),(1314,32989040254996),(1315,563017030140657693),(1316,14295867549),(1317,87971199107217),(1318,8389361724),(1319,8389492796),(1320,121508719468666),(1321,563017031214440493),(1322,35737819299878),(1323,125909249728676),(1324,53332153090118),(1325,45633759518740),(1326,2271904730338006202848682145497134),(1327,32039670540121858879045636),(1328,106115154362518),(1329,9298258017367942070468),(1330,1135037411916849288),(1331,32989040255012),(1332,32040223973969267557703684),(1333,139102919516317),(1334,1139532216055480348),(1335,127005875118215),(1336,76473634987712128721838227),(1337,34088551882790),(1338,67102467358087024095707278),(1339,1108019661034135702),(1340,125906363785349),(1343,114362363814021),(1344,722987209224346665920328048644),(1345,126455917699124),(1346,8389492828),(1347,35737819324454),(1348,436895898602479645),(1349,53332421533776),(1350,35737819324438),(1351,4612235519708495314993),(1352,1153027619291414685),(1353,508960090515308561),(1354,1884388),(1355,114905475416096),(1356,62128715882575),(1357,414377898519330836),(1359,1062957275205730404),(1360,549700692145365843807141281937),(1361,125906699329705),(1362,184665178586136593),(1363,4612100396326712680473),(1365,563017029805252677),(1366,1098981675453816996),(1367,106113677393944),(1368,8117414171977224265868),(1369,382836208453320729),(1370,9003042535651304448173),(1371,4538191810746502094868),(1372,563009333223923732),(1373,869298644079460514),(1374,851279847053607069),(1375,7084401004151520624668),(1376,563000536661000252),(1377,139102651064477),(1378,15033229408),(1379,134152566751405),(1380,382835108740366361),(1382,1098981675319459891),(1383,1139536614974136484),(1384,108307600261140),(1386,436895898602283028),(1387,109407917236306),(1388,53332153114694),(1389,436900846605959197),(1390,563003286043729945),(1392,122060220457095),(1393,1107989974220185766),(1394,247720521641435143),(1395,1013430876867526816),(1397,6715317457704702353462),(1398,30240126844950),(1399,1031448573777313925),(1400,53332488675360),(1401,238708374114467845),(1402,990895282853224595),(1403,62870636653085369849487502),(1404,68725651243059),(1405,563000534983155732),(1406,963862685744357416),(1407,75566940623001156706558099),(1408,117110270566547),(1409,945856537599066259),(1410,959367336481177747),(1411,8523260544995784310824),(1412,11342708889),(1413,87971198992407),(1414,129757741752484),(1415,990912327162527901),(1416,382838957232504861),(1417,562996686222671901),(1418,1108007568553975958),(1419,563017031214342189),(1421,292766963879641105),(1422,67626274054214),(1423,76171329511625752231428252),(1424,1099004218328064164),(1425,129757741613093),(1426,562985690770677785),(1427,68725181423645),(1428,1153027619626958993),(1429,6715317487940734992405),(1430,562997787881611284),(1431,562997787881611289),(1432,100616052613255),(1433,6752237998240103989380),(1434,562996688168656916),(1436,68727060881502),(1437,9076811512392852299974),(1438,127008694296791),(1439,118210789040275),(1440,869298643609600157),(1441,74356280534697629862477956),(1442,16040648878),(1443,33551491928950896100589612),(1444,122060220211335),(1445,69521019978091384634785926),(1446,32040113311524172215820309),(1447,1153045214430601376),(1448,1153060607928934560),(1449,1153045214095081632),(1450,10738671749),(1451,563017031214735420),(1453,7382720599),(1455,11342651415),(1456,1153027620096721041),(1457,436900846203306001),(1459,3763487110841554223108),(1460,9224227824150620029085),(1461,103366240837765),(1462,1108012517093662791),(1463,990895284665188509),(1464,126458065182804),(1465,1035945576267300947),(1466,1108012517093875847),(1467,118211258417287),(1468,262472003526792244406432153644),(1469,124807187701924),(1471,15235195044),(1472,8781690634858913120422),(1473,10469318684),(1474,139103322153170),(1475,124809335447748),(1476,1013430327111630998),(1477,127008761372838),(1478,127008962699430),(1479,53332622811168),(1480,1867817),(1481,9076622340863510519943),(1482,1040432131183132807),(1483,8523265057398753345686),(1484,12064675088394053337134),(1485,125906229543045),(1486,1108016912255041711),(1487,1040435979809603759),(1488,1040435979809628310),(1489,127007552766087),(1490,3689713644246086500356),(1491,9445602261084432236694),(1492,5132021627240884795634275759423645),(1493,1071978770998018193),(1494,77380587539282836839481501),(1495,15302656096),(1496,262473817100029646078455365636),(1497,1139516821281816738),(1498,562996688168853533),(1499,114362363740231),(1500,77380587570812985120686244),(1501,9297861636269839892500),(1502,117112082825397),(1503,84122774044726),(1504,1098978926540431493),(1505,42540427918928269018182463084981125265),(1506,15302295604),(1507,15302311990),(1508,16913301628),(1509,15302557780),(1510,1884261),(1511,25994340335139282386731012),(1512,7859263343234412232836),(1513,123708011520153),(1514,6752265019837868179496),(1515,135252212474006),(1516,77380587377132908953485472),(1517,279805280065956296231785381892),(1518,436895897662758937),(1519,2150168177918171692144604718940204),(1520,382843355748802580),(1521,869296994543485073),(1522,14647012062339038109700),(1523,123314603042287727034376258),(1524,144131132672245765),(1525,118209446625427),(1526,391848905400557593),(1527,118209647976595),(1528,14905446628855839596585),(1529,7121262956098378498064),(1530,47832917008403),(1531,34088551653395),(1532,118210453495989),(1533,88520819679252),(1534,53332421550148),(1535,53332421115933),(1536,53332421550112),(1537,130307430523052),(1538,15089914069593136472110),(1539,77380587498728999716487330),(1540,88514981232656),(1541,936862535100989575),(1542,139102516822221),(1543,168797668150216573936684183442075429158916),(1544,981897982156210240),(1545,3691388975),(1546,247725470047715335),(1547,67405289081771745413832844),(1548,7674638256169058181253),(1549,15436513332),(1550,7637744768020833730696),(1551,779215654804922503),(1552,508960089911697440),(1553,563003285440167968),(1554,16912310332),(1555,68727060865084),(1556,9298185950420471021628),(1557,8389484636),(1558,14430101639),(1559,118211393142934),(1560,68725651243067),(1561,117112082702469),(1562,68727060865116),(1563,8187682863),(1564,8523395679379461947524),(1565,127008492937429),(1566,134153036554421),(1567,30239858483222),(1568,68725651152941),(1569,68725651284027),(1570,382828510462550021),(1571,144296838723706290810476723457673614475268),(1572,139101174423733),(1573,262470492037476332793527459884),(1574,170161456337575601869779096912309474443270),(1576,9445872497403912167588),(1577,876638),(1578,6308741179),(1579,6308765755),(1580,134702322122836),(1581,130857387704535),(1582,1099005318040723589),(1583,633901773896676362166603358240),(1584,67076719501344),(1585,68723839295520),(1587,1866194634914819644647154707906564),(1588,15436873824),(1589,127008023158934),(1590,35737349513248),(1593,9076766462650871070886),(1594,67076719501374),(1595,7382483003),(1596,563012082741026871),(1597,8043748802220791185540),(1598,508960088569397265),(1599,2271899778577775274351287710793772),(1600,15053047628335000698926),(1601,252559716987521837668862312452),(1602,981902380337037398),(1603,125358687567913),(1604,118211594346631),(1605,959381083598143624),(1606,126459139506230),(1607,50583642480708),(1608,499956189795901522),(1609,959372835784401053),(1611,127008023117960),(1612,53332488609824),(1613,563017030140698653),(1614,14942340134597927993410),(1615,14610298741271156064322),(1616,1004420928095387712),(1617,436895898266763281),(1618,563003286043754525),(1619,1098981675319541929),(1620,8523395679381877997718),(1621,9297978721614351212598),(1622,9445687834975312445456),(1623,119860593524848),(1624,118211795656837),(1625,135254360342735),(1626,74357461319984127709347974),(1627,7932955736241568268438),(1628,13960265861),(1629,604183956852898525418422444114),(1630,122060220588167),(1631,16040706225),(1632,12876304794493026664514),(1633,16040730798),(1634,15033098307),(1635,33853944789819434383802372),(1636,2271899776764091374508365482336317),(1637,7896165820435117408342),(1639,463904850171019311),(1640,463906499438460975),(1641,262463237744553761983627837444),(1642,1040457420286312617),(1643,7674638256168252850309),(1644,2028404386586195586886435954900998),(1645,9076653868811560542377),(1646,454914145603756037),(1647,563017030878896181),(1648,14315177864286972772396),(1650,515044718053547161499015979150),(1651,436900846606229533),(1652,1153045214564835488),(1653,140752589545632),(1654,67102983767830900373586054),(1655,4095636590559383044100),(1656,756688860172288040),(1657,139103322153156),(1658,463909798443147286),(1660,67626274054166),(1661,1867944),(1662,855784546259615879),(1663,87971199066245),(1664,436899197473169440),(1665,7785255666367503343748),(1666,8265082710607388680327),(1667,10738671751),(1668,1031423831812653188),(1669,76473782561666368001245357),(1670,117110606307506),(1671,1099008066954502308),(1673,1008926177124515936),(1674,17614360195764928077432756408097587204),(1675,7121298999747663904913),(1677,9445872506202488479932),(1678,563003285842878496),(1679,563000535318634528),(1680,52232909922324),(1681,9335047910074916995096),(1682,391858252256043033),(1683,563003286044024861),(1684,15301746755),(1685,30240126918694),(1687,562985691106394148),(1688,122060220588179),(1689,35737819299862),(1690,96768366002309),(1691,1031430430090764457),(1692,6510272579),(1693,1867939),(1694,436884901674262557),(1695,436878302859436054),(1696,563003834994450485),(1697,436884899660742676),(1698,549493036112338997),(1699,67074706038837),(1700,1040457422299537541),(1701,1040449725516931225),(1702,562980193548083220),(1704,292768064666312729),(1705,125906229469331),(1706,127008023093384),(1707,15101255815),(1708,954848886466486293),(1709,1013431976714305681),(1710,14765695109),(1711,114362364010649),(1712,122603935637559),(1713,130857387729111),(1714,1099008066954502340),(1715,1139534415078768836),(1716,124807321936022),(1717,87971199107205),(1718,10738671639),(1719,103908211294240),(1720,1040432131183288470),(1722,382841706145816605),(1723,1013431976714674336),(1725,15369674962),(1726,12953264278),(1727,1040449725517054102),(1728,1067474069577007261),(1732,11342651542),(1733,1040435979809603750),(1734,12953395353),(1735,47834460635158),(1736,2150173130585465956269840052797468),(1738,9335178530960543547549),(1739,15369691349),(1740,125908847075538),(1741,125908847091925),(1742,16040845486),(1743,68727060881470),(1744,14647165178680061501444),(1746,4612176961917619044372),(1747,563003285574262839),(1748,87971199107207),(1749,563003286044188704),(1750,14227767337),(1751,139102651064525),(1752,508960090515251217),(1753,117111948681414),(1754,8302025731202339807386),(1755,15369732309),(1756,2150170653798360943369593620054020),(1757,105561505751093),(1758,15369674899),(1759,1040457421293019305),(1760,134155184283795),(1761,35738154885168),(1762,123708817047688),(1763,1062975419295572101),(1766,1040424433662099591),(1767,123709689569415),(1768,423386197889835033),(1769,2535563671855448907461402873487413),(1770,436900846740561952),(1771,9335047858390890127381),(1774,104465886920857),(1775,995412629462950000),(1776,68725986730013),(1777,563017029805056045),(1779,1040455773166313607),(1780,563000534513369133),(1781,391858251249369095),(1783,130618134431408136),(1784,436896996973273110),(1785,119687567288493311217205314),(1787,123709689569413),(1788,9076766473646994022553),(1789,13503521126143398363185),(1790,3468379737510098706453),(1791,391847256133115929),(1792,436896998315450393),(1794,436896997979660305),(1795,869295345141883030),(1796,855771900466610271),(1797,184665178586120209),(1798,1153027620096893081),(1799,134154580041892),(1800,9297848144166145523836),(1802,1071983720276615337),(1803,16617114719989082223797453929216016402),(1804,247613700556247612757293187076),(1805,125908377297060),(1806,45634095079462),(1807,121501739794500),(1809,815248301188522150),(1810,1040429932092973222),(1811,563012082741289047),(1812,68726859505751),(1813,179776997064803),(1815,1108012517094137991),(1817,9003042556543770403012),(1818,1107986125593821337),(1819,463904850171043881),(1820,32040297760945562395926534),(1821,382835107062530056),(1822,100616052613256),(1824,309519165997544756919495245870),(1825,1130537661654278340),(1827,105181121517887267174752284),(1828,123708011389061),(1829,959372835650085017),(1831,815244452427931781),(1832,391843405828792327),(1833,633901772974109457307273543840),(1834,1108020211259728038),(1835,17613609731754312494234035557071208454),(1836,184665178586136583),(1838,436884902143983641),(1839,262473513614020486333089488900),(1840,68726725238869),(1841,135802303979684),(1842,9076838540037124972679),(1843,549492486692151351),(1844,2535576054278599099717986134999084),(1846,100616455266367),(1847,454896551270432809),(1848,144296838723706290810587421937615168020501),(1849,2150098843603716468584700197396484),(1851,122060220833975),(1852,144296340263207871467024375518978463948804),(1853,68723436593188),(1854,34088820334630),(1855,17613609726801645310645872814238875652),(1857,1010196855158174857030877593632),(1858,15089828501747556081668),(1859,68726724976693),(1860,9076667379610442629270),(1861,7181320242),(1862,108307734503444),(1863,9445746397716004733073),(1864,262474118076930293647676858374),(1865,1819512527936544812),(1866,16912310364),(1868,15053097165180512075842),(1869,269902967459890680502558244892),(1870,6308716599),(1871,2150098843603716500108249126813702),(1873,6308732987),(1875,119688268305299409180672066),(1877,125354795393052),(1878,1216014784571498502),(1879,68726725247027),(1880,604186074244249544311061151885),(1881,135252682399907),(1882,238715522013962260),(1884,2662693),(1885,1319609671501783044),(1888,98530332310453589293457414),(1890,981897982156111924),(1891,104465886920839),(1892,1031430429688086685),(1893,14905446628856175190060),(1896,1035947774888738918),(1897,88518202753052),(1898,391858251249393671),(1899,123615875171906914477318165),(1901,106113677393948),(1902,58337644489923968843964578),(1903,1153027619291521184),(1904,77380587633871626778149073),(1905,68009198620786994378416278),(1906,1040432131183337622),(1907,981897982156013608),(1908,12080021545),(1909,1139536614974136489),(1910,6715299436706505596949),(1911,6715425574331791884309),(1912,563009333223759925),(1913,67623992074276),(1914,32040297805993102333558828),(1915,1139510223205376162),(1916,14905446628856040955950),(1917,6198808639032118452264),(1920,563000534983155748),(1921,5756032705080064180249),(1922,16376045731),(1923,810731503327289365),(1924,810733705034899477),(1925,8412526029114077519893),(1927,7637744768020833747080),(1929,88520954478620),(1932,756693258352263196),(1934,1040457421158785193),(1936,144128933447737351),(1937,76472675441733133845897361),(1938,69218308948382454345678912),(1940,1031427681043259561),(1941,105015642783906),(1942,3136189716049103593478),(1943,9335047910077265846336),(1944,981897982155915292),(1945,990879889488969789),(1947,1139536613564719249),(1948,4612109407376003186714),(1949,108864805871769),(1950,2028451434957260099604201764700166),(1951,270245118056177705),(1952,454899300049502253),(1953,1040432130579153043),(1954,1013398437112283152),(1956,869299743725289634),(1957,7674633752568625463432),(1958,1040432131384615062),(1959,508942495712141344),(1960,76472675441738631538278557),(1961,76472675432725934591156271),(1963,10847144917140509089798),(1964,10847144930335655264275),(1965,9335083925128846000281),(1966,59848580340443732211957862),(1967,1040435979809603753),(1968,125909249466501),(1971,314457464821213846812473362702006802759732),(1972,869294794445946934),(1973,104465886945415),(1974,9335065917328345866402),(1975,8449478080004202184840),(1977,9335065917327406284953),(1979,1008906931979452512),(1980,15089819494548301324294),(1981,15302098972),(1982,67077793103919),(1983,100617059377302),(1984,252566065286988412263367589892),(1985,14905532223640260059189),(1986,67074571862063),(1987,139100368904339),(1990,722987208043732520057752944644),(1991,869294245227544733),(1992,815247201072857245),(1993,2150175607069896720337864199553028),(1994,6641377364520427208759),(1998,127004935749767),(2000,140752589545625),(2002,9334903780586948034588),(2003,67074370428967),(2004,19948751938817560292696068),(2005,77379554359464781218594973),(2006,8264843975289668870229),(2008,1035945575193837702),(2009,127004733988935),(2010,9335151509363719110844),(2011,129757741392005),(2012,9298258017366935437508),(2013,3136216737647807332357),(2014,135805055565988),(2015,8523427186985741394070),(2016,91812912316438),(2017,1135007721545826428),(2018,2535563671855448907461402672087084),(2019,508960090381033489),(2021,1153060608197492941),(2022,990912325283455116),(2023,9445602264933594824732),(2025,1040457420286271638),(2026,2028451434957260068077355105665030),(2027,270245116042616837),(2028,307041168638452088749129244700),(2029,96768365985937),(2030,864775251229179968),(2031,292749920375586836),(2035,238718270792957957),(2036,1108012517094449318),(2037,436871705521209361),(2038,436871705521192977),(2039,423386199433338905),(2040,702645111263600673),(2041,936857587298918535),(2043,62870636653088118829883534),(2044,454910297111830548),(2045,423386199232012295),(2046,58337607546889627984175236),(2049,9076838540037124710535),(2050,1108012517093990535),(2051,10200883224),(2052,11275534360),(2055,125359358738473),(2056,11275567132),(2057,15089945617330784911409),(2059,1040435980078080166),(2060,869296994006646920),(2062,15436415078),(2064,125356406538292),(2065,12080971828),(2066,15436906664),(2067,76473081517817778801025186),(2068,126458870956128),(2069,125354794885148),(2070,125355601133596),(2071,126454306512924),(2072,126455112761372),(2073,1376359),(2075,15033172009),(2076,15033761888),(2077,1376419),(2078,12214255657),(2079,12215189558),(2080,1153060607929049248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690333 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224412d81ad14c1 0x21841e985bd2072 0x3fc006893311d6 0x5540a8871d0302) (w 0x21544f790108507 0x10746c042db81fe 0x23cc05a8d951e92 0xf4c2e6825b0d72)) (q (w 0x27f205ac6d50b7a 0x10762a984198a36 0x173446184ef8f12 0x10762e6841c8ae3) (w 0x3a1457883930be5 0x24a420e811d029e 0x1bac05a85710c9a 0x40c07f8625001a))) (q (q (w 0x13bc47a40b58b9a 0x173431282db016a 0x24f44f7838e816b 0x3414180b511ce) (w 0x2d60aa81510302 0x408c0068279119d 0x2a0a8c0b5118e 0x236446e859b031e)) (q (w 0x234c0c088531196 0x55605a88c902a2 0x21d40068991119d 0x2d40a888d3118e) (w 0x47472c415182aa 0x233c48e872482ab 0x2d44638875001a 0x21d47b6415182a2)))) (q (q (q (w 0x63c27688d2831f 0x2d40a888c72046 0x320c20c8dea816b 0xdb41f888fd10ae) (w 0x47c0068dff151a 0x5461998363000e 0x47c0a88a8d0891 0x1894079810301fe)) (q (w 0x54605a81810cb6 0x63e38e88f90bf9 0x152457a845710b5 0x24cc1e985bd0d92) (w 0x7142e2818f10c2 0x146c0ad84130aae 0x12476a804d00aa 0x1c006826f1906))) (q (q (w 0xccc08f836d06c6 0x120c7cdff07e2 0x2144002c21d0432 0xe541e9834f10ce) (w 0x9e61998363000e 0x40e42f3871d1f9d 0x27044c58cee8507 0x9e414185cd0826)) (q (w 0xf8c1f883ef031e 0x3fc199811f1bfe 0x18940c7c0f30206 0x9e60c080b502a2) (w 0x47c48a84310ce9 0xb6e0f9887e8507 0x9e416d869b11a5 0x2f0a05ac0b502a2))))) (q (q (q (q (w 0xf9c5f8415187fa 0x1213cc411081a 0x161b180070666 0x320a16dce511905) (w 0x2a1c09183150616 0x154a1c7ca8d1b86 0x10662e883938a46 0x10763c3877b0a5d)) (q (w 0x20fc2d78db7140d 0x10c600680b51076 0xd3c6098271049d 0x1de408983a50566) (w 0x274393872b0e92 0x9c654383eb0666 0x27439387490225 0xacc01a834e8567))) (q (q (w 0x20b44c842f185e2 0x13be05a800d1076 0x17cc5ff84ff0f6d 0x13fe0e88293171e) (w 0x2fd4411898b05e1 0x13bc419833307d6 0x101439284ff1052 0x20ec422809d0302)) (q (w 0x17342f38831001a 0xbc605a88490862 0x2d421884ed2011 0x128629284a089df) (w 0x27047a88115017d 0x18dc145867905a6 0x6944ee825d010e 0x7941e9819f02ea)))) (q (q (q (w 0xa441c900908ea 0x7941e98af50566 0x20b40c088290b7a 0x2fe05a800d1076) (w 0x2f6c3d7818b0fa9 0x2fc084872b0e6e 0x20cc199898b0942 0x1894178883509de)) (q (w 0x21242e68845013a 0x2d40c088310862 0x6060f18f22817f 0xacc4eb85250aa5) (w 0x9047d98a588317 0x173452a89830e36 0x90c53942d387d6 0xc5c40542f187e2))) (q (q (w 0x4b47a14431862a 0x13fe16280be89df 0x13fc09989852071 0x192c48144ff817e) (w 0x15c622488ae8a5f 0x2fa32dc0b301a9 0x2a343ff456f8ade 0x6c27586328cbb)) (q (w 0x118c2fd84bd0cba 0x7b42a985550b8a 0x1ad467981150b5e 0x14ac29686bf0a36) (w 0x1afc80280bf170a 0x15bc27f8b850d6a 0x6c12089a48cbb 0x3f7425e833306da)))))) (q (q (q (q (q (w 0x118c4df85fb11c2 0x4542a985550b8a 0x1ad467985af03da 0x2e1429586bf0a36) (w 0x15bc05f84ff0cba 0x4c46ae8880897b 0x15bc25e85af0256 0x4241c744bd817e)) (q (w 0x2a3409083a5148a 0xd3c01a838e8adf 0x2a340908333148a 0xe544c98708871f) (w 0x15bc43085bd071e 0x2a1c1f587250482 0x53404e8625080a 0x64a1c7c9570d92))) (q (q (w 0x2fd4250887b05ce 0x3a7c2928121125e 0x291415f83330fba 0x48c60a456f93be) (w 0x15be199856f0cbb 0x134c76a84350aa9 0x2184689851b0556 0x16f42d385b90a8e)) (q (w 0x254c3648d5d08ae 0xaae199836b07e2 0x64c292887b0941 0x22e47378219000a) (w 0xa4155834f024a 0xdac42d83f107de 0x18946be81150256 0x24040f5833312a6)))) (q (q (q (w 0xe3c48081eb1a0e 0x2fc25e88d311d6 0xaa4056400589fe 0xaa60c98c80824b) (w 0x29141a7803504e1 0x3d4c20e42718666 0x22d45e5860b1dd6 0xe8c1cb88891272)) (q (w 0xe9442e893311f2 0x2fd4546812304e2 0x34312814d07d6 0x239c006893d0c9a) (w 0x1446780bf09fe 0x22247b94271801a 0x2fc4998877001a 0x1b1c68742ab801a))) (q (q (w 0x9c415588fc871f 0x2fc0f6800d000a 0x1600680051266 0x1b242d3852b0a81) (w 0xaae019822484e3 0x107635a86c306e5 0xd8221ac11f1fd5 0x14ac362436183d6)) (q (w 0x12f61098215095a 0x18e227fc0ff1a85 0x3fc52246759f82 0x1b663bd87f48d73) (w 0x18f23c4c2030509 0x98e343826308f6 0x218223dc50b0bf1 0x12b4220463d8b7a))))) (q (q (q (q (w 0x1f561f7878a8f5f 0x208e43281cb1085 0x103a2c6c58d0be9 0x14b46814307860e) (w 0x1cda433c54502c2 0x3ac24c850900e6 0x2ffc07f815d01c6 0x3ae2e685f3171e)) (q (w 0x10f2433cd5d10cd 0x219c2a181310256 0x2e64234487b9aba 0x296431782e909ba) (w 0x260c38d8a2506d2 0x17346f883eb0246 0x23ce2de887a90ff 0x75c0e8884110c6))) (q (q (w 0x247644a86c9038a 0x395a183c3ed060d 0xccc32e84a107de 0x197462a8e9e924f) (w 0xccc2508927069e 0xb5c672492798a6 0x2f4672492b81ae 0x73c27e880b17c6)) (q (w 0x2bf42f785ed038a 0x21441e083d11766 0x153443888af1242 0x2f62dc85bd0af2) (w 0xf0641481cf1005 0x25c28d89f70911 0x25247d24921981a 0x264625082b29293)))) (q (q (q (w 0x335c337823b1771 0xc8c05c81ef1256 0x2a4c27e880b08aa 0x21c45d985cd0be6) (w 0xf3405e83d307a2 0xc8c76f40bd915e 0x2f40e281cf1016 0x22bc5d983d310a2)) (q (w 0x212205ec8711186 0x23d45d9841b01d6 0x314c1e988a510d6 0xa6c69c8395124e) (w 0x408c32685cd0be6 0x2122075c3cd017a 0x23d45d981cb0836 0x19341e988a510d6))) (q (q (w 0xe542e68d39124e 0x3ac1e680bd2046 0x33ec05e844919f6 0x3ae7218708817b) (w 0x115436485ef0af2 0x33ec05e841b8b9a 0x6245d490109257 0x3a8c819856f203a)) (q (w 0x7142e6834b124e 0x15be461896d1252 0x23d42b7836111b9 0x2eb21b0c8a51c1a) (w 0x20940a8c5bd02a2 0x21240e581d510d6 0x71436488a506c2 0x3ae36480ea86c3))))))) (q (q (q (q (q (q (w 0x118c6bd851b14b1 0x141c40580970912 0x3ac2bc85ed09fa 0x3ae32685cd08aa) (w 0x75442881511015 0x1b24438882f0396 0xd84075864d038a 0x15c449580bd19f6)) (q (w 0x3a4c14d87c4817b 0xc4c20685f3171e 0xe542e68411061a 0x1fda075c8c312da) (w 0x13a43ed80d500fa 0x6e40bb81970bca 0x4cc5508f2b160a 0x237405c892711ea))) (q (q (w 0x16f442683db175a 0x764424886b104a 0x3ac0e281d703a2 0x24a445288c30b9a) (w 0xe5405e8cfb0a9a 0x12242378ee680fb 0x25c49082710fc2 0x13f422a8dbd1aba)) (q (w 0x10c42f785f30af2 0xe542e6864d0822 0x40cc2cd901c81d7 0x22c445f80eb105e) (w 0xe5405e8cfb0c9a 0x23cc42840eb80fa 0x19343648871105e 0x3ac0e281d703a2)))) (q (q (q (w 0x2ea203ec0bd00fa 0x7140e89011109a 0x1f4819901d0836 0x1f681c8cfb017a) (w 0x104420683111d95 0x3ae281858c817b 0x36520a8ccc10b3d 0x2fa20cbc5bd10e6)) (q (w 0x1d4579429b80ea 0x186437f8db680eb 0x1b24819901d0c16 0x33ec2f3807d08aa) (w 0x1c54176868480fb 0xd8634e89830623 0x15442a980531c71 0x21ac0f088f28837))) (q (q (w 0x2d9a218c6c9114a 0x15fc5f3450388ca 0x6da2b7c5f30bde 0x15fe3db80bd1e9e) (w 0x357a2c6cf2511c1 0x76c47d459b88aa 0x48449d459f829a 0x1a161f287828bcb)) (q (w 0x153e231854f0ce9 0x2f233ac6bf030d 0x1cda05ec7b71df2 0x5c23e2c10301e6) (w 0x40c34941718a1a 0x15426e862f16ce 0x128403e826f1382 0x1dfa3edc11f0aae))))) (q (q (q (q (w 0x1154245484d8f66 0x21c04987f690e7 0x167c27e85f291e7 0x190c3128849152a) (w 0x210a2cfc5cd00fa 0xa842464921817e 0x352404d8dbd08aa 0x24846c6807c8543)) (q (w 0xa8448149278b3e 0x2b5a495c87d0c8e 0x26c3fc848f06c2 0x17bc5c784fd02f2) (w 0x17346ea898b0be6 0x241447083331256 0x248449389071192 0x5e6003807d0b3e))) (q (q (w 0x173408f87db1229 0x53405a8c1b12f2 0x12bc05e417982f2 0x17cc76885cb0b8e) (w 0x13f4246827109ce 0x26c2cd84551e9e 0x235c4b28a9512d2 0x5e4003807d11de)) (q (w 0x1d0c10782a0817b 0x21d41508bc48b3f 0x189443f8c8c8543 0x13f42cd47db8c86) (w 0x1f6c2e6807d0be6 0x21fc41947db82f2 0x1f6e0bc86430fb6 0x2f1a169c33305a5)))) (q (q (q (w 0x5e403e82d30b3e 0xa843ed8921017a 0x1f43ed8921017a 0x2d6c3138a58817b) (w 0xb6c0ad42d38a46 0x40c07983e906da 0x47c19986931332 0xb6e00388ef11ae)) (q (w 0x18ac6cc851b1a49 0x13fc435836d0b7a 0x23d44b0811f0666 0xb6c321863f11ba) (w 0x5e405e814d016a 0x241205ec07d04de 0x295a0bcc8430502 0xb6e11783cd16f6))) (q (q (w 0x18943218a951216 0x189e495890a89ff 0x409c50347db8502 0x5e43ed882d106a) (w 0xb6c54a417989fe 0x1a6c16dc4ff120a 0x5e62f3807d02f2 0xb6c27fc22f0e85)) (q (w 0x1f6c0bc8bc68fb7 0x10fa0bcc0bd00fa 0xbd431b84750256 0x59412b8e4f051e) (w 0x17ca43fc09b1dee 0x93c291878117ce 0x155c2a983e900aa 0x1e0608f8dd1122a)))))) (q (q (q (q (q (w 0x21fc46bc69b140d 0x21fe03e8a951a76 0x155a490ca2f1085 0x47c315c9150c56) (w 0x8547ad89210b9a 0x249e03e822f14ae 0x25944b485cd0f01 0x8547ad8921124e)) (q (w 0x21fc117826f14ae 0x21fc117874300fa 0x13fc5e3478180fa 0x2f40bc878112f2) (w 0x240a05ec00700fa 0x30320bcc9050c7e 0x139c23f80210cea 0x26c2cd8271091a))) (q (q (w 0x21aa23fc4550d92 0x18aa2cdc8650c86 0x63c34946758b9a 0x248408f8675120a) (w 0x25e416d8c1b08fe 0x1f4137854d152a 0x1f46c68626831f 0x63c5e388d7031e)) (q (w 0x1f6c2cf80be85b7 0x63e03e818f05b6 0xb6e54a847f1241 0x74448e86470861) (w 0x63c0eb82db0b3e 0x10c62a6807d017a 0x10c405f84ff140d 0x2f40c781d705b6)))) (q (q (q (w 0x2d6a05ec07d0a9a 0x11020c7c5231922 0x190c48244318036 0x34fc2cd447f9216) (w 0x189e35a8d9889ff 0xd0c2148e890dfe 0x295c5d982b504fe 0x4546b48a0f06e2)) (q (w 0x3d240e580ff02ae 0x189c74446758ce2 0x3d2450782b50686 0x16f41e981ad0b7a) (w 0xb6c33886750b36 0x2a5422a81a31836 0x6b62a6807d017a 0x2e1c08a85bd09fd))) (q (q (w 0x1acc360822b1d12 0x306c36486190c3a 0x13fe54a84550346 0x189e107821514ad) (w 0x153416d81ad09fd 0x1f454a8627017a 0x1c9c4918730835b 0xcdc08e82250ede)) (q (w 0x1c341aa82e3066a 0x1044206835102ae 0x2e1a27fc3a501fe 0x295c27f859b0b7a) (w 0x2f3413780290462 0x2a5422a81a31836 0x6b423f81d7017a 0x19d62a6807d05b6))))) (q (q (q (q (w 0x13fc37fcfd702b9 0x366227fc3a501fe 0x317c1bd47818d86 0x1b246cc86b50d76) (w 0x11023c0c78103ae 0x1f6e6cc852d0286 0x1c945d682530f01 0x166c2de86270bce)) (q (w 0x75c1378bcd09fe 0x68c60d81ad08fe 0x2f42a682db08aa 0x189c3ed807d152a) (w 0x13fc2cd85bd0cea 0x306c0d6847f03ae 0x2f454a84550346 0x9bc5e6854d05b6))) (q (q (w 0xfd480b41a380fa 0x6ac48541ada032 0x2f4276807c85b7 0x8bc05f407d8346) (w 0x8ea05ec7430b3e 0x3f40db41a38082 0x124402e848681fb 0x19d6819901c836f)) (q (w 0x1ad45d9841519b5 0x33d445147818d86 0x47423385568fb7 0x21fe292889a88cf) (w 0x13fa44dc1fd1ab5 0x386c6cc44ff8392 0x235e03e8ac49147 0x1fdc48ecdcf0921)))) (q (q (q (w 0x9c4296823111e6 0x190c22a8d991146 0x19d454a88d70b5e 0x2004043891c91af) (w 0x228c138852d0462 0x16bc54a84551b32 0x1f433a88d712a2 0x228e03e8bae84e3)) (q (w 0x235e35f86b51c5d 0x247612d86d515c5 0x22841088fe90979 0x1aec35f88d7089e) (w 0x1b245c28cf30d6a 0x12f6451827119f6 0x40e2159c0df0565 0x12f413880bd00fa))) (q (q (w 0x1f42d7823c80fb 0x115430c80bd0ce2 0x9c425e860b0e86 0x1cc43c7407d8d92) (w 0x33e473340bd8636 0x201211ec5cd023e 0x1562138c1d103b2 0x51c2ad44bd8d5a)) (q (w 0x191423889648d77 0xf8c0a38374900b 0x1b5c32986570e2e 0x1b0c40285629143) (w 0x51c2e286d71142 0x18c2402c8bf18a6 0x96c2b1896508c6 0x22841b886c30482)))))))) (q (q (q (q (q (q (q (w 0xf8c36b8655100a 0x171432986570e2e 0x251c4788c53028e 0x201652d853a8c63) (w 0x39fa450c10702ad 0x198466f42438486 0x17642d085fa9147 0x1c0e2ef870291af)) (q (w 0x40c1218be506d9 0x298a121c33301e6 0x1c22359c6a70d66 0xe9420849239ade) (w 0x24f418b89230eb2 0x1f442e88fd102e 0x1d662d186e5001a 0x252a491c643126d))) (q (q (w 0x8e42544927932e 0x12040678fbd041e 0x2062495cd570ab6 0x24ac49dc8ff124e) (w 0x7c40e287591dc2 0x69c0be83950bf2 0x7cc0f3817f07ba 0x1c2438282d90bfa)) (q (w 0x24ea0bfc6e50b46 0x1c241ca817f144e 0x79c0f987590dca 0x168c2fe81f1038a) (w 0x23441d2892682ff 0x157447f885f1032 0x1ab43658577034e 0x7c43ac817f0d4e)))) (q (q (q (w 0x71437281e703e6 0x252a0bfc5a30bfa 0x22da0d3c9430c8e 0x191c4a143dd8c9a) (w 0x23f403e88fe8bf3 0x1a8c19b8f3c8e0b 0x249e326894a8eb3 0x5fa495c1f11d1d)) (q (w 0x264e38e893b8bae 0x2696467800d11a1 0x25124dfc6a71ca9 0x191445a49d78c8a) (w 0x2fc006807d126e 0x1f400687e493db 0x27de64388b693df 0x2f64513c927116d))) (q (q (w 0x7cc4c9888d0e3a 0x22245ec88769327 0x7cc4c9800d00fa 0xe2445a49938e3a) (w 0x28be32289368713 0x10a2518c07d1111 0x20ac05f442993ba 0x28c403e893d1246)) (q (w 0x1562415cc4913da 0x1e344fb49ed88d6 0x22221c4c82b0712 0x1f924fbc88d0f1a) (w 0x11ac65e8d311972 0x28c64ec85db0a16 0x1c2c5dc83d10345 0x1444228866f09a2))))) (q (q (q (q (w 0x176c23d41a38e3a 0x1c740d18a0308f7 0x312449889931462 0x289a0d1c3891056) (w 0x68e41581a30f1a 0x16bc5ec87811b31 0x3d2421443898e3a 0x346c38486710dce)) (q (w 0x20ac38e89f70712 0xe2636485af0346 0x1e341c4882b034d 0x32f404984a28713) (w 0x34c4285846b0912 0x19bc38544298bb6 0x1f92385ca0313b2 0x10a422c8cbd1a62))) (q (q (w 0x264c5e5870b0bb6 0x1f92214c71d1112 0x283c0a481411a6a 0x105420f8bb304a6) (w 0x1c744448bd90852 0x20ac0d183891262 0x3db40a38a388347 0x190c4a2438986c6)) (q (w 0x344468f6c882b 0x289a1c4c3890346 0x68e0d18389001a 0x110220fc5db13d9) (w 0x107c65e8d311972 0x176c36b850b08d6 0x1c2e2ed8ce88853 0x32bc2d98fcb12c1)))) (q (q (q (w 0x1e0638e864d0c96 0x3b9c2d98fcb19f5 0x1c7481d84290f02 0x68e0d183891326) (w 0x289c101813b02c5 0x16bc0d18877001a 0xe260d182031612 0x3464286d71bf1)) (q (w 0x10fc2208d671406 0x12b4012801b087a 0x2cc45a88389050a 0x68c10189930e3a) (w 0xe2635f85588347 0x3b9a214c6a70979 0x24ec3858b510f02 0x31ec79d82030e3a))) (q (q (w 0x8401284ad087a 0x1c2c49d8b510036 0x200225ec71d0406 0x17742ac47818c86) (w 0x190c657478d8da6 0x1e34400871d1276 0x1c7449d8c7b0946 0x176c5a4848e9003)) (q (w 0x2004415cdcf0042 0x200638e893b18f6 0x12b443bc1f30e15 0x20044158440895b) (w 0x1c7449d84ad18f6 0x12b40f98b50895b 0x12b6012801b0e3a 0x20063858bfb0ac1)))))) (q (q (q (q (q (w 0x12b638e893b0959 0x20ae2e7867d0e35 0x264e0a481410879 0x55a35cc3b30d71) (w 0x2ec2015c15b0056 0x33740ab815d0096 0x244095880893b3 0x5a40b18d07012e)) (q (w 0x116c2d6854093db 0x27de1d88f3e88b7 0x2bba0c5c9910315 0x12624c8c23916fe) (w 0x17340058b8f0afa 0x75c0c986db18c2 0x12c0178a5e9407 0x55c0ae853f0a76))) (q (q (w 0xc2418585089463 0x296e61f840e8613 0x56c19c804d19a5 0x296c1b5836f0056) (w 0x1b0c2ac4a5f97ee 0x11042ac4a7b8d6e 0x178c0de4a7d887e 0x23a400688e69527)) (q (w 0x2a860e98b1a953b 0x1872554c5c51379 0xd4410b869f1146 0x27e2451c3a706aa) (w 0x96c146889d011e 0x1f449944ef89de 0x85431c489d801a 0x1b4c23889f98422)))) (q (q (q (w 0x1f44d24acb911a 0x8445c049a591a2 0x19e44e34ad3842a 0x2b7e25d8d9095af) (w 0x6623dcc7b90ba9 0xf8c1f587ff0daa 0x7c00c82130046 0x8c3f389c70422)) (q (w 0x66644c801f0032 0x66445489ef1595 0x7c00c80230cf2 0x11c456941999132) (w 0x224408a89a88427 0x22242418ad91b1e 0x192c44a87431f7a 0x83c31a8a190fc2))) (q (q (w 0x84c44682150422 0x226400c8023003e 0x2264108863708c6 0x19144f841998332) (w 0x35da0ccc82d0332 0x43c00942138b6a 0x236a009c33301f6 0x148429d448381f6)) (q (w 0x2d3a3f3c0fb0b6b 0x83c590482d8b5a 0xa9c30d8677042a 0x31da107c215041e) (w 0x135c51842a787de 0x16240758adb0bea 0x236e2c38ab8912b 0x2d4a4f8c5b10a85))))) (q (q (q (q (w 0x12fc2fe4a1983e6 0x83e1078d3a95a7 0x1e32571c5a10bf9 0x74c705478d88e2) (w 0x190c5c5889895d3 0x370a578c2150422 0x2a3e36d83eb151e 0x1ccc29185d10865)) (q (w 0x41c07f80f30b32 0x27e2219c7d70206 0x83c44c86a709be 0xab410a82110c86) (w 0x7c011801913de 0x8460838692841f 0x19841058f330de9 0x83c57887fc842b))) (q (q (w 0x660118019003e 0x287a107c51715cd 0x1b4c3c042ad826a 0x2266531889689bf) (w 0x27e607a81050e65 0x18e431982fb0d15 0x128c21f84430c67 0x137e3c084df0032)) (q (w 0x225a3c0c6471131 0x1e0632387810d9e 0x151a3f1c6cd0fc5 0x643f18441087a) (w 0x1ffc10888388fc7 0x190c2468f5d0136 0x137c642843f087a 0x6424e84a30952)))) (q (q (q (w 0x1f8c3f2864d0fc2 0x110c4f787808423 0x12a426f8c85087a 0x220400c849d0946) (w 0x38cc53142118422 0x122a24ec4870887 0xed437a44a9807a 0x1ff226fc1931c82)) (q (w 0x1ff23c0c12d026e 0x196a3f1c083011e 0x389465347ff8102 0x162c2fa489986b6) (w 0x116022854293df 0xad250fc1fb1839 0x156a578ce890686 0x32d2582c4f109ea))) (q (q (w 0x287c00d4b19a006 0x6a50fc5bb0b52 0x2cea58dc5bb0b52 0x6a23bc6d308ee) (w 0x11602285ad0b42 0x1042180c3010d15 0x2462590c2c7057a 0xd0c7af4b378c16)) (q (w 0xd5259dc25b2032 0x2ef25a4c0ff0766 0xccc6974b4f8a5a 0xbf60f082fc96b3) (w 0xf7e0ce83df0349 0x17ea5aec5d7019d 0x14445324b658b62 0x299622c8fb70922))))))) (q (q (q (q (q (q (w 0xd525bec6d11b81 0x2f425bfc2bb0572 0x341c0b48545007e 0xfe0fc85b113e2) (w 0x27c62c3879b0be9 0x6a28cc4e90a31 0x2525c0cc7b08d6 0x3bac4dc888114e2)) (q (w 0x182c62e8de70da6 0x2f148118c1b0d8e 0x13a425f8ec4812b 0x19f47e244e98ada) (w 0x17845c0855e8adb 0x51c2948daf162a 0x51409f8a7c8abf 0x17a420749b99872))) (q (q (w 0x7f43014a718e36 0x39042cc86f294fb 0x98418144df89be 0xfc41db43039682) (w 0x17344be4b8587de 0x26f45b685509717 0x2e660ba819a96db 0x116e366845b1d89)) (q (w 0x30ec23884e9090d 0x2f1422a8d9b1836 0x2ea6242854289d3 0x3b1204ac0951349) (w 0x298a4d2c50b167a 0x2f1422a86cd0c16 0x2e161f58b84975b 0x1cc065803102b9)))) (q (q (q (w 0x32e0f181be8063 0x2ec629c86111509 0x27622f8c5070be1 0x2ee62c48adb0b9e) (w 0x2a0a5e1c03714d1 0x121a541c6791ac6 0x2f466d784551702 0x11c430582fb0c71)) (q (w 0xbee344868b0da6 0x340a344c0850911 0x27c39e4bd98122 0x2c165828baa97b7) (w 0x35fa188c3110e31 0x5041bb4be988fa 0x15225fdc6d7068a 0x303636684550a5a))) (q (q (w 0xfca60ac6d30ab9 0xbb475189e70756 0x1e8c36d8719137a 0x16a47e647a38f6e) (w 0x2f8c5a08ab0983b 0xfac4b343238646 0x115c4c98c6a92cf 0x2ac609a89ac9327)) (q (w 0x24d261cc5cd1ba9 0xb44ef4c498c7e 0x1ffa579caf30206 0xbe40dc47ff8a26) (w 0x313e1a1817506f6 0x217a268ceb109a1 0x1ea262ac83d01fe 0x317e29e853b096e))))) (q (q (q (q (w 0x3196496807d121d 0x31be36a84751cc9 0x2e821c3c3871879 0xe1e367838701d2) (w 0xe1c362838b1879 0x1b3c19e860b0daa 0x23f41d6885c870f 0x186c16c8aac8717)) (q (w 0x182c13082b5046a 0x9861c380230d9e 0x8d430d82d906bd 0x2e7415a42d98d9e) (w 0xe1c130863505b2 0xcf430586d50046 0x9863058c6e8047 0x18ca00cc0191149))) (q (q (w 0x1b54130843f0946 0x182c7b080230c16 0x2bbc21e40238032 0x8443fb42618c3e) (w 0x1b3c1308239070f 0x1b5423e8e6484c3 0x3d2455d8ab488fb 0x3441e44a38d9e)) (q (w 0x3445b47f79076 0x2c4c42f48a5916a 0x2ad649888d1129a 0x2e7649e8f091775) (w 0x1ba65a282af0dd1 0x2eee28f85811e71 0x1a44270856514b9 0x102c38c871705ca)))) (q (q (q (w 0x337c25d86eb184a 0xb961d38a4d0db6 0xa3c61ec3431401 0x13bc04d8d7106e2) (w 0x10fc21e848c98e3 0x31c612d8c7098ef 0x1bec17184b513cd 0x347c6218411081a)) (q (w 0x31ee1be8e9a8df7 0xb9c34e86f30dee 0x47c6e882670aa6 0x11a44268f569903) (w 0xf3438e8e52909b 0x3fc6f74c8383e6 0xd6c1a08210990f 0x32561ab86cf0472))) (q (q (w 0x329e1b58f5706d9 0x1bd265ac5311101 0x102e1d5840b057a 0xbb64be82ed1379) (w 0x36a660c175037d 0x1b447824ccd8646 0x1e0609d878099a7 0x39da4f5c6d113d5)) (q (w 0x648134cd78bba 0x61e363818699b7 0x31ca107c1f1041d 0xfe42514c738dae) (w 0x26e636989b88947 0x31ea4d2c5111349 0x1544264c7b8ca2 0xaa632982a8909b)))))) (q (q (q (q (q (w 0x296a0fdc1fb0645 0xa7c184432387d2 0xc260498a64853f 0x4a14fc29f061d) (w 0x314c3d14013813a 0x1bee61586fa861f 0x1e8e4748dc311fd 0x31da52dc4510921)) (q (w 0x27747114a6598ba 0x96c48e83f51e92 0x3e7453243f58032 0x4c60988386923b) (w 0x2314532c64d12e9 0x214253838699c7 0x339610189f50122 0x129c674cd07070d))) (q (q (w 0x18e2677cb55094f 0xef444c89db0d56 0x11d412e8a2b2032 0xe1c0438f6f152a) (w 0x7fc21346ab8032 0xdbc59783e31ef6 0x9fc08f800d1792 0x90412b8abb06ae)) (q (w 0x2a541fa8bc70032 0x2cbc7c78f7a84ff 0x346848a071792 0x1aac00e8ce50032) (w 0x2266321896a8d57 0xa347b7827f140d 0x64355822d0126 0x272c6c7427f99ca)))) (q (q (q (w 0x147429d84b702b2 0x6477146ab9436 0x19547ca88f09397 0xe0c47b4a2b8cae) (w 0x33ce003800d1096 0x25fc00184db14d1 0x3ff267acd8f0d56 0xe5410a861d0456)) (q (w 0x4647ea8f3d0d3e 0x11c0ff8cf5023a 0x2f1c42a88c70c1a 0x1c00c800d0706) (w 0x14f425b8579088a 0x28ac6798581165a 0x14ec672826f04fe 0x85430e4cf78a3a))) (q (q (w 0x277c52282170dde 0x20a4418883303fe 0x33cc5968cf7140e 0x14f429d84450af2) (w 0x28ac1378ce5001a 0x350210ac51d04fe 0x14744188ed7040e 0x1bbe78386430c8e)) (q (w 0x293c2bc83951ecd 0x312c7208539056e 0xdbc2e883f114d2 0x2d9c423804900aa) (w 0x136c231869f0672 0x3fbc6928c1b1f02 0x41c08280f5023e 0x3c240ff851d0dde))))) (q (q (q (q (w 0x1bbe78386470c86 0x33de425810711bd 0x28ac10a8eef0dde 0x339428e800d000e) (w 0x39c6c5421584fe 0x96c1978c6f087e 0x643058dbf1fa6 0x3c2c0238a3d065f)) (q (w 0x10fe78386470c86 0x29a2377c1151395 0xcdc26d8d211d16 0x363c355897f0006) (w 0x14f429d84b70dde 0x25aa355c60d0a3a 0x2e742cd8643176a 0x3429a8c1b0d56))) (q (q (w 0x10fc19789210a3a 0x34672827f042a 0x3eac20b819e8d57 0x3940738d8b03fe) (w 0x282412d8f7b070e 0x2f2454a8b2d0c76 0x14ec2bc80190d56 0x339413f8215087e)) (q (w 0x3d22073c51d001a 0x2a545168b3b0452 0x8540738093008e 0x1a4a073c019001a) (w 0xccc1b689df04ea 0x36d210ac11f020e 0x17440b98a691c3e 0x12434f8211108e)))) (q (q (q (w 0x41407a8b671f02 0x363c7f7838309b6 0x408c08f851d1186 0x1834003903f042a) (w 0x404444f903319f6 0x9fe0068ce3165e 0x2de46da85791881 0x9f41c38c3f02e6)) (q (w 0x136c453804900e2 0x47c6c78fef108e 0x1a7c07a810504fe 0xcc41af82170672) (w 0x2cbc80883cb0d9e 0x183400382152046 0x40cc0068ce319f6 0x15ac81f8365113e))) (q (q (w 0x408c33a860b1ec2 0x402467d903f042a 0x3e04073903319ca 0x40fc08f810501ea) (w 0x39c67290092066 0x12dc2c08cf480e3 0x1474038853d0a76 0x4024306903f023e)) (q (w 0x227c0068ce319ca 0x2db2038c0e719f6 0xfec1c381731c12 0x47408c8c5f0052) (w 0x12dc2c08cf5022a 0x286c80881ff0a76 0x31bc8118107164e 0x182c03880230daa))))))))) (q (q (q (q (q (q (q (q (w 0x19d467190090c1a 0x33940738cfb113e 0x228a038c51d001a 0x9fe08380e79d1a) (w 0x408c01185f7207d 0x19d40068ce304fe 0x4421b2c57119f6 0x3a9c71c874b0012)) (q (w 0x14e42c885950b02 0x118c26d849d088a 0x14740068d8f12fe 0xdc70f4111813a) (w 0x402480889b505fa 0x105e25c87a885fb 0x42c2ca85390df2 0x358417e410b875a))) (q (q (w 0x7b46d483870216 0x44408a81210246 0x338c819889f0a3a 0x40242b8860d001a) (w 0x3d84367807106ca 0x408c011903f0c16 0x26ba085c67519f6 0x7e410984630b8a)) (q (w 0x11148088a63093a 0x1b3c0858a1b166a 0x34671851d2046 0x402467d86750c16) (w 0x2c8a085c07106ca 0x14dc7788f010cc2 0x692088c3a7088a 0x4860b583df05a2)))) (q (q (q (w 0x5ae1058d8107bd 0x12040b08b331631 0x11643538973090a 0x4840b5861d0c36) (w 0x39c08885390af2 0xd2c5da901103f2 0x15c41b290090216 0x33ec33a8ce30c16)) (q (w 0x3403880190a3a 0x25d2088cb090217 0x373410841219132 0x21ac1178d531ec2) (w 0x5ae305809b10a6 0xd5447b821709dd 0x21b4459810d148a 0x2d7c2aa420b921a))) (q (q (w 0x14e4222848d08c6 0x42c04d851d0b2a 0x3d1445989968423 0x166c7bd886b02d6) (w 0x5ae0fc81c510ae 0x1b3c1178d531239 0x2f24090820b11be 0x4440fc816b0422)) (q (w 0x3403880190136 0xcc47c041118216 0x41407a816b85b2 0x23dc6798677023e) (w 0x3c74011861b08a2 0x212c13786cf045e 0x182c4ba864312e2 0x82e0068bc90242))))) (q (q (q (q (w 0x8467ea83311f7d 0x155408a811d0232 0x33dc6798dbf08c6 0x484306820b11be) (w 0x212c4b8892d1792 0x82e137800d0a3a 0x47408c821111c1 0x20d467a8215022a)) (q (w 0x39c25b8581120e 0xd1c28e8a1b0a76 0x3efa073c6250c1a 0x20e42aa8345022a) (w 0x182c6df8c6f08c6 0x46470b88328233 0x3ec0238835074e 0x9bc28e80e7020e))) (q (q (w 0xd1c08581110416 0x39e306800d00e2 0x39c23f827f1241 0x1c408581110416) (w 0x1d6408e8cf481cf 0xd4450d84b70c26 0x2a9c4608c2506aa 0xb6c50383a7020e)) (q (w 0x82c006834701ce 0x39e038810b0222 0x45408f8f4d178d 0x145c4104119952a) (w 0x13c0e9848b1c72 0x16040ac815700da 0x286c29d8445096e 0x189416d820b0a3a)))) (q (q (q (w 0x25fc26d8463152a 0x39c5e281191b1e 0x1c40858111140e 0x15e43908e8e8423) (w 0x145c24584450a72 0x191c41282158132 0x85440e427f8b8a 0x56c0e281d304fe)) (q (w 0x41407a8b67009e 0x118c2e284db0422 0x189408c8d8f12fe 0xb6c5038a95178a) (w 0x42c088800d0a3a 0x203a08cc0e700e2 0x74c2fb87211256 0x1644453804f02b6))) (q (q (w 0x14e408280f50af2 0x171421b851d1436 0x346c7897f09b6 0x56c20386f68423) (w 0x154027869f06de 0x3d429b8b671f02 0x3c744638383020a 0x18341378211088a)) (q (w 0x18944bf84db086e 0x13e6c784631b7e 0x41407a816b0ced 0x3c741c1861b08a2) (w 0x23242c686cf045e 0x9bc312860b009e 0x39c08581110416 0x363c23184370232)))))) (q (q (q (q (q (w 0x229a027c00d00e2 0x136c21b85911212 0x3d444189791976 0x363c306851d020a) (w 0x5ae11786cf12fe 0x14ec69084b719e9 0x11fc60d816b1436 0x82c28e897f009e)) (q (w 0x39c038810b0222 0x25e2027c1190c1a 0x3602038cc1b1106 0x14e433b81e70af2) (w 0x186c222845110aa 0x1b3c1178f1d0046 0x47c038860b0a3a 0x34088820b165e))) (q (q (w 0x5ae08c810b01ce 0x1abc1a28c5d070d 0x5ac4638c6f1f7e 0x45408f80710c16) (w 0x464073810b009e 0x20a40f38d80809f 0x14e433b85790b2a 0x3c7430d844508a2)) (q (w 0x20c430586cf045e 0x82c006851d1242 0x464073810b0222 0x8bc1ca8acc80e3) (w 0x23646128e8b0d9e 0x39c08c8071009e 0x13e28e800d0216 0x14e429d8c2b1785)))) (q (q (q (w 0x39e3308d6480e3 0x23047308cc9191d 0x42e28e84950b02 0x63a08ccc911379) (w 0x147408c416b8ba2 0x42c3088c8e831f 0xe1a085c5811cc2 0x5dc0b9820b8036)) (q (w 0x8560b6827a8423 0x81674582050d49 0x1fec24c85d10621 0xb0c533427b9d32) (w 0x137a13fc3b1149e 0x1e143e884990db6 0xbf62c386f685a3 0xd9636e85650ded))) (q (q (w 0x28642ee8df71371 0x3449a4383967a 0x3de2203c94307bf 0x10de0ae815b0236) (w 0x10fe2db83d90349 0x121647e804f11fd 0x187a24ac3b31345 0xdf41b544df88b2)) (q (w 0x28c3ff437f86fe 0x2d0405081a089df 0x2d4a1fec3fd1356 0x24da29bc5dd15a6) (w 0x23ba2b2c00d00fa 0x15944a245718dae 0x17ec2858ed08acb 0x15942db81e714d6))))) (q (q (q (q (w 0x176c2eb8ed08b1b 0x15922c6c5650b1a 0x79c10945d78bba 0x26f22c6c58d0bae) (w 0x10422ebc4d909ae 0x25c0b445db874e 0x8bc1958fda8c27 0x22d231dc675152a)) (q (w 0x2b8a355c8c500fa 0xc5c4f146ef8bb2 0x16c46ae474b83a6 0x1e161098b808eb3) (w 0x1ea60bb85a50aed 0x1f4629585a11b31 0x8bc69b89dd0511 0x208631789c08fff))) (q (q (w 0x2b6461c802f0a05 0x55c071811d02ba 0x17bc2c28d011436 0x25c45a640e38b9a) (w 0x38c02789590b9a 0x38e027895912e2 0x23dc38f82c119c5 0x243443685cd1fde)) (q (w 0x38c0e281d70396 0x38e02789591152 0x17340f58b0b12fd 0x338c04d804f12b2) (w 0xcba071c0e31096 0x221447b825b1222 0x48467180e3121a 0x38e02789591792)))) (q (q (q (w 0x3842160c2310521 0xe5468b432f8122 0x2f242cf81208a07 0x124a2cfc0e3127e) (w 0x14b439c817d02e6 0x182419747398da2 0x338a197c1651b12 0xcbc09a894d0b3e)) (q (w 0x253409a8d88865f 0xcbe197893f01c6 0x36a22cfc6ad1c1d 0xcf451b48398272) (w 0xcbe1978ce29107 0x1264625875b13c9 0x2216351851f0a42 0x27ba0d6c25b0359))) (q (q (w 0x172c2e3849917ce 0x173417648999d06 0x20342838e04913f 0xcac81148a391a2) (w 0x1032451c8311146 0xc2c72e48a78736 0x117622e85428617 0xdec627825f0569)) (q (w 0x124212fc1431e56 0x114a1bdc4590126 0x147429c44538126 0xd2436248b38b0e) (w 0x19cc30e40ed81da 0x2c8452743498456 0x280c2be830f0d8b 0x227c63085ef171e))))))) (q (q (q (q (q (q (w 0x173436d81d718c6 0xc443478a4e9183 0x173436d8e29061e 0x1edc3fc858b0afa) (w 0x232c46c85f318c2 0x173436d862506c6 0x2fc46f858b0afa 0x24262e685ef029a)) (q (w 0x1b6c5428c7b0ded 0x94413e88aa9223 0x1244f9877d02a6 0xaec15f87a10aae) (w 0xedc1f987a71102 0xe541be830f13a6 0x23241b188cb11b2 0x214c580897d038a))) (q (q (w 0xaf4128827c86fb 0x1e843c1877d0586 0x343a128c3f30f3e 0x85c810877d8d9a) (w 0x19b23d0c8ab04fa 0x1f363c887cd0c96 0xc743d082410a65 0x54c12882970f9a)) (q (w 0x1e9c33e8557023a 0xdf452786611c52 0x15f42c58587119e 0x227c4be89110af2) (w 0x17340e581d5101a 0xd8c46089090c4a 0x2fc46f88d91196 0x10b20a9c8ab029a)))) (q (q (q (w 0x21d4451871f0606 0x19e41fd85e70a9a 0x94605f88df1c52 0x94452e84ed02a5) (w 0x25f4488857d0b16 0x20344298e29113e 0x24240e281d50396 0x23642e688c11192)) (q (w 0x237c31283631196 0x28320a9c14d017e 0x298c24d89c5008a 0x1b34305874308aa) (w 0x116455864911aa 0x31bc3748aff1101 0x38546a48dbf0fa2 0x2f1436a86cd0c16))) (q (q (w 0x13c46788dd008a 0x53405f815311a6 0x54e2388a0a808b 0x32a2128c09511bd) (w 0x25423888df1552 0x96c0a98679028e 0x116811804511a2 0x342a0a9c3ed0e61)) (q (w 0x4cc41843038d8e 0x3ba44558c71008a 0x11643a80451062 0xeb418ec6fb0be9) (w 0x115c7d8437d8b1e 0x12d437944ed802a 0xb0225ac58b0bda 0x11460d42c18126))))) (q (q (q (q (w 0x19260c4853e808b 0x20c237dc3e90e61 0xa8402288c70d36 0x13a446888d31836) (w 0x2ec471542a1a046 0x48c1b384690d4a 0x4642a9889312fa 0x231c28e85cd15b2)) (q (w 0x233c2c386db008a 0x25446f88d30542 0x279c0c28bba8233 0x17b426c83f11222) (w 0x274474e89bd12fa 0x232c46c85ef096a 0xbf42c38a85058e 0x61602288c70db6))) (q (q (w 0x312c4f884b90c91 0x23641f583f11222 0x161c54282c71196 0x11446386db05fa) (w 0x1160c285cf0b92 0x237c61a8a8311a9 0x1144e388dd012a 0x233c2c3811911a2)) (q (w 0x234c04a88df0542 0x256442862c808b 0x2e3208cc1d106f9 0x14446d941858482) (w 0x9443758bad008a 0xdec65a841e84a3 0x1b4c6f389a50c66 0x944467804f11a2)))) (q (q (q (w 0x1148118bc50c16 0x14b444042519836 0x233c6a487d108b6 0x11b423a88d1009e) (w 0x1148118bc508e2 0x2122022cc1b04a2 0x312a128c86b0202 0x260c38a83af09b2)) (q (w 0x1a7428f84b1148a 0x17b40868a890a7e 0x267c52542a18b12 0x5d468b436799fe) (w 0x7ac1b3437b8336 0x2d448208c8486cf 0x13660868d4c88b7 0x13a62d185b31909))) (q (q (w 0x2aaa316c3cd0089 0x1a7429d4649896e 0x1e862ca81010dee 0xa4402d8d530fd5) (w 0x34dc4ee89910ffe 0x2f2403e88a9045e 0x45c62347cd80fa 0x20366cb8b908fd7)) (q (w 0x2e42418c589127d 0x1ad453b48538046 0xfa44aa48758d5a 0x1dcc3a6811317ea) (w 0x1d3601a82250eea 0xf7a440c98b0315 0x7ec06943df80fa 0x75c20848859682)))))) (q (q (q (q (q (w 0x178c2f088969147 0x22a60eb840c912f 0x31fa455c5a9161d 0x1c5c27089e71efa) (w 0x2a6462548c192fa 0x264c24648c79306 0x16b422e48c988e2 0x1734449841a9197)) (q (w 0x341c09583868837 0x2534071893e919f 0x18be317841291a3 0x266a469c5870a75) (w 0x235628e8ffb0906 0x1fb437988470cd9 0x1b6c2e689f711aa 0x1fb62c38333013a))) (q (q (w 0x32ba13ec34d04f9 0x24ec2d78daf08f6 0x1acc659447b8e3a 0x366c22a8ddf0b76) (w 0x138c06646b38a52 0x2d1c0ef85d7137a 0x147c2c885871ba6 0xb40198fd50a7e)) (q (w 0xc000803915e6 0x1dac3c88a810632 0x1e1c3c587830ee6 0x41c5598987073e) (w 0xccc24a824b04fe 0x1f441008cae8497 0x312c4ab84af0b62 0x5ac31585cd0ba6)))) (q (q (q (w 0x1acc4a5811f1bfe 0x2a545e6824b127a 0x25a413f892912da 0xccc24a8ed310d6) (w 0x17643d4416b92ea 0x2c5435b8bea8497 0x2c6a18cc13f02e6 0x26846ae86a71966)) (q (w 0x14a44e68319070e 0x5ae137816a8633 0x24f40a5807d1295 0x277c55984e39bae) (w 0x261c27183508c57 0x39e40ab44e38666 0xccc1ce81cb15e6 0x333a359c34d057e))) (q (q (w 0x18a415347a987e2 0x1acc3d48fd91116 0x24a44b6862b09c6 0x32ba359c6eb0666) (w 0xa5649d870b052a 0x24f246ac71d03e6 0x261a46cc07d001a 0x11ec46a893d072a)) (q (w 0x1acc4ab88d91296 0x25a4202816b179a 0x185454f416b8cea 0x85c330853f088a) (w 0x25d42c389df1572 0x23561cf8c308d67 0xd2c05a847b1295 0x1bbc657447b829a))))) (q (q (q (q (w 0x16c430182850a22 0x25d424a886b03fe 0x252a23dc33308f6 0x11ec49e804f0706) (w 0x1e9c2ab43838032 0xfc41f7819304f6 0x47c4be84af04fe 0x177c2ec894b195e)) (q (w 0x25b438e89750bba 0x374a23dc5c51252 0x84c29d8caf09a6 0x2c4c4c3886b03fe) (w 0x30ec28d893d020e 0x1b4c2388b3d0ab2 0x1566199892912da 0x15046e0805f0879))) (q (q (w 0x5dc35481bd037e 0x804657852b0496 0x21ac2d887590426 0x7cc1b5849507c6) (w 0x252c08f804f127a 0x1c7423d89750ab2 0x189419980190706 0xdfc1738fd880bf)) (q (w 0xee20dfc36d06d6 0x2f943cb8c9f1d3a 0x14ec25b8039037e 0xd341998a890a7a) (w 0x72c0df4383857e 0x1d5c4c1443d82ae 0x158c2e28e9d0542 0x31ac49e83830a36)))) (q (q (q (w 0x1b4c238843d022a 0x18ac271894b069a 0x24a44b686eb016a 0x2d60a683330696) (w 0x31ac49e81070d65 0xd3608a811f1296 0x25d46f08ed30855 0x2d41a6836b07c6)) (q (w 0x262a1c1c333080a 0x1ccc30787bd16f2 0x90c112857d0b16 0x1bdc52780f30206) (w 0xe544c38a4514ce 0x1e2c3c387730706 0xdb41b582e707de 0x1c7c36d827f069a))) (q (q (w 0x17c4ab80b512ea 0x24a44b6840502d6 0xd40c5405f8666 0x163c4c58a6706a2) (w 0xbf419985cd0dee 0x59c33a40b58db6 0x252c0f5813518d6 0x1b6c17e893d016a)) (q (w 0x331a05ac9751092 0x17c05a416b8972 0x11547dc8d7a816b 0x29245848cfb0d9a) (w 0x2d41d9886b03ee 0x62e02f884912ea 0x9d43c3848313bd 0x26641b682e7048a)))))))) (q (q (q (q (q (q (w 0x1fb44a542458666 0x58404283870e9e 0x19d412281151ad6 0x21241d9886b03ee) (w 0x24f4325826f00be 0x2d41cf83b10316 0x62e4b6892912ea 0x62c46181db02d1)) (q (w 0x2d41d9886b03ee 0x2d602f884912ea 0xe1a0c5c2491a55 0x76e3a784710d12) (w 0x25843638fb509a1 0x230c0ed89690c82 0x133c26180a91b1a 0xf4c2df81a50992))) (q (q (w 0xd2c086886b03ee 0xa9c34080948153 0x1ea47ec83811116 0x24a44b68405057e) (w 0x60c25788d90dd6 0x26ec35f8632812b 0x2544b486d308e2 0x10140c181bf022a)) (q (w 0x23644a586eb12da 0x4d44dd40958936 0x34520edca890a36 0xccc4cc836d05ce) (w 0x156c2e282a0848b 0x279a173c92912da 0x25a41a6c7a90d02 0x2a2434e851f03b6)))) (q (q (q (w 0xafc04a886b073a 0x12bc05489df148a 0x252c199892912da 0x258204ac84911b2) (w 0x171422380cf1f7a 0xb9c5c082a1069a 0xe44b48245022a 0xafc1ce81db088a)) (q (w 0x1a74290851f042e 0x2a244ef8a450a7e 0x25b400c810d0b12 0x23644a583331252) (w 0x58404283868153 0x2a4c65741db9ad6 0x38dc1f18a6b02e6 0x76c461874f12d2))) (q (q (w 0x23644a5813502ce 0x7dc42480a910d6 0x212404a80a910d6 0x4bc3a88386812b) (w 0x365c54a40a98272 0x2a40edcc6b02cf 0x252c04a893d0d92 0x17c05a884911b2)) (q (w 0x24f426c886a812b 0x19d2054c5a10b4a 0x80c23881690136 0x12042a140b592ae) (w 0x40ca054c0a911ae 0x80c23689691612 0xa862d689e0848b 0x2a412282e7995e))))) (q (q (q (q (w 0x25d4088893d0406 0x255c05a894b11b2 0x15dc07281308153 0x21ec5d486a902c2) (w 0x17ec6ae852b0032 0x2d62ec85a10406 0x4e40978b55070d 0x24f4027894b1712)) (q (w 0x2d64248203016a 0x2a402782ad1295 0x21aa072c9571092 0x8042bc85b1147e) (w 0x25d436d89750406 0x24f41738fa10e3a 0x255c05480b501ca 0x17e02f8849012a))) (q (q (w 0x2d544f48839070d 0x392c3048ce8812b 0x2544a58111127a 0x2a6022820316aa) (w 0xd7c692803d176d 0x142c36d86f7072a 0x14ac2a18caf0af2 0x115c46586c30a36)) (q (w 0x1b4446c89751866 0x27aa05ac04f127a 0x15e436d86f7072a 0x24f405a838716fa) (w 0x11446c804f12ea 0x2d602f80a91092 0x168465784771529 0x1b445be8dbd138a)))) (q (q (q (w 0x1c7414a40e58a62 0x1fc43364111879a 0x1ea4623819319ba 0x14fc29d86490d46) (w 0x2ae43d082c70742 0x21ac12885950db6 0x24f400b8bef12d2 0x24a44b680dd01ca)) (q (w 0x37608889751092 0x1e344b487a9188d 0x14ec351851b0a42 0x2ae43d082c70742) (w 0xe1c014892912da 0x21ac2ca82511092 0x12a2072c93d12ea 0x29ec285835f0dda))) (q (q (w 0x645c08caf0852 0x1694587412f870e 0x3941e58213025e 0xe1c65881110bba) (w 0x11405a894b01ba 0x258205ac05f0152 0x704334805910e6 0x1c5c5ad83e31896)) (q (w 0x2a144358679076a 0x15e42d884fb0dee 0x11bc10085df0182 0x25b46578dcf09a6) (w 0x1b6c027893d1252 0x151206ec8d912ea 0x1b444e280dd0b42 0x17ea072c04f127a)))))) (q (q (q (q (w 0x373c06e85c50b5a 0x39428d852b0aa6 0x252c08f804f127a 0x212402280b51aae) (w 0x2a60f9805f0152 0x1e6c26a81cf0f85 0x17b42f789af0b86 0xdc085892912fe)) (q (w 0x161c28e85391336 0x209205ac8d912ea 0x4542e18a4b039e 0x3764a589571252) (w 0x18ec34f86251f01 0x3e40c4882505fa 0xdc02f8045039e 0x161c28e85391336))) (q (q (w 0x2a44ab88d912ea 0x182c198854e81cb 0x276c67d86751d92 0x39443583cb12f6) (w 0x11400c80dd1b1e 0x147429c899b006e 0x23644ba81eb0b0e 0x2a44ab894b016a)) (q (w 0x3abc7c040dd80be 0x18fc32586111eb2 0x1eec038877f0bca 0x172c06e89f10f6e) (w 0x14e44cd8037016a 0x17c494896d0216 0x25d405489570b0e 0x1c64a5851d11b2)))) (q (q (w 0x1b3c05ac60b0939 0x9447c78cfb0cea 0x363c22284631336 0x1c4424811f0a72) (w 0x11400c85870a3a 0x25d4054895700be 0x2d2038c94b11b2 0x2d667d867508aa)) (q (w 0x32bc05980811e1d 0x5d4051838717c6 0x67c0d289d315ea 0x163c43583cb1156) (w 0x3760f780190af2 0x25b420285cd1901 0x11406e88491296 0x1bb)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1139537711398125655),(3,1491011),(5,436899747228819481),(6,16979255381),(7,33551602663466231138934790),(8,441397847553171511),(9,212951378718396210410770571270),(11,127008694263955),(12,163),(13,119860593524869),(16,119860593524871),(17,127008962437301),(18,119860593524883),(19,702641815212294172),(21,17593863946245),(24,2951623180726640427013),(29,135254628819094),(31,9003024534995280830617),(34,1474612),(35,138553834414213),(39,15100207189),(47,106110388723765),(48,67103426624814251550908551),(49,67102725657544451289251975),(56,963876430646255671),(58,238713322386694149),(61,8264843959344669401113),(62,16980287575),(74,14429716633),(78,548888),(84,123708011053111),(90,1135041260811763880),(94,277330607474187983474303238160),(95,1139537711398584407),(99,1108003719927685270),(101,8191210138978240045198),(103,1108007568822427798),(105,6494042131851214160008),(110,291317100694592529214653026755185627004956),(113,138546787311701),(115,1099005318040944749),(117,508960089374457885),(118,5071211541165059901782640270147739),(126,2150098845719558013830939430526982),(133,563011532180086869),(140,37782510936674313209126941),(144,16913318012),(146,918837137985609860),(165,139102986625237),(168,2515281262251981731506388558430236),(169,14352044306644888666156),(170,391835709717291015),(179,15436800213),(181,4132561619850535206916),(184,932341890627543176),(188,126459139588160),(189,945858738031607955),(191,1153060607929073883),(192,9335043388883439165585),(194,127008962699303),(195,139103590695117),(197,30240126918663),(199,563006584579088469),(200,8449491581454282096700),(201,1842030525603495980),(202,125356539822121),(203,76473782489599975722582173),(204,12886237208),(209,139103321989303),(211,15302574166),(212,454892702778335252),(213,125357211394112),(214,1040437629076971656),(215,8523220012051395698710),(217,8191286718314249896081),(218,68007870329103000978653317),(219,13960249479),(223,2515281253486199497524266913726486),(225,14905478176593689411616),(237,14430150806),(244,88520953921552),(250,1040384846075510839),(253,66498041319243261519470732),(256,123709823770784),(258,2474706541639984282934696663859250),(259,224307217989731),(260,213861857525859),(261,981897982155833478),(262,5839020087),(263,123709823836305),(264,927853683961716870),(265,1013431975707672733),(266,85232664893616318113349650),(273,454892702778163205),(274,10773348923201055662084),(281,99517413433477),(285,810742502202318980),(286,436896996973273113),(287,1026919682631049348),(289,65965089389670053909351535265074847765),(293,1126023616599310493),(295,10847144907794660253702),(296,702645112270397461),(303,40877939499904373259731064315926675591),(304,69219342060625074274320518),(305,9076838540037728886919),(307,423386197419933721),(308,8486470664935945076903),(309,1035923583082487942),(310,1035927981732978822),(312,702640713217089569),(316,14905446628855973748768),(317,1010192925890988672556984795202),(318,18438074320190232779202568),(319,68723168157741),(320,8265100717857529208985),(321,30831076779902308186267652),(322,1153045214430617760),(329,14905478176593689354272),(333,184665178854596613),(335,18611342099260499994968268333807779889),(336,15101239501),(337,1806001728584532012),(338,127005875339414),(339,7382458423),(340,33854018585804027250196524),(341,10773348923201055662093),(344,391835709247488007),(345,25388475337674377253666820),(346,102266259734690),(352,125905893924997),(354,15100993689),(360,170159960956082823346942273597896275738670),(361,56631359135831),(364,1031448571629945005),(365,15302393920),(370,4612145421877625995317),(374,8389378095),(376,30240126918697),(379,1107986125795221654),(380,113260906021007),(381,131407009210574),(382,563017030140862524),(384,16040706191),(385,9335178527112722612397),(387,35737282355232),(388,1135033015279624325),(389,4169401045560502640665),(391,309513422898871268334912380982),(392,13503566162689428013134),(396,122060220833949),(398,2535541388632694783153534759567392),(401,292764215503224854),(407,138550613057660),(419,5704802357),(420,1031437027764445353),(427,12617949348),(432,13503521121195059208270),(434,68725852823612),(435,106113140924502),(440,104465886920854),(444,1107989974220185750),(445,477902286077293923822753423500),(446,309514329593235973809167925277),(447,33539064520726),(451,9798992004),(452,1108010317802823878),(453,7822284264151601283133),(454,981889732597473426),(455,1139540463600836772),(456,134154714497229),(457,51683154124822),(475,262462633392378466706752110620),(477,307041168527758110209454997532),(479,1153027618351849617),(480,5756068777312087449624),(482,1139514621721690274),(483,1139514621251829917),(494,117659019386966),(495,139103522553943),(506,1040437629077069993),(510,544751955003749634081444544657),(515,1139536064413335652),(516,127005875388591),(517,563017027993190445),(521,436896997308817433),(522,126458199416918),(523,4021840605965778468868),(524,6107619350),(525,309517050119137546082376630348),(526,116011228913830),(527,1108009217821393103),(530,126459139850336),(536,65894242622850079749456006),(537,8214613602077204696530230297436181),(538,3579060193706555678737),(539,123615801299356177861386248),(541,563003285440045109),(543,9335065910729732497548),(544,950348591616016516),(545,9298258017367942111428),(548,12885426217),(550,1459221259950268420),(553,114362967990405),(557,77380587521265141942583382),(558,120960574922885),(560,1026937276561686660),(562,262474421489161483201370275844),(563,463922444504342535),(564,1468229558850871302),(569,8412683688088800649348),(571,1040455223410835663),(572,125906363785380),(574,1040455773166428295),(575,15436611648),(578,1013427578131185728),(585,76171329655755785862004892),(586,562979093835128857),(588,15053020595190753755202),(592,51682885427219),(593,8449478085502700003490),(595,10738671748),(596,936857587298902149),(597,436884901674221593),(598,9335065929424517562561),(602,563017030140936269),(606,1139534415212847257),(610,92919739514929),(611,74357461319966529617059902),(616,40546241087151246336802813209816236200),(623,1099004218327728261),(626,968383332164452484),(628,9335065932723589333078),(630,1035945576334688389),(631,923325895078453383),(633,32989308690452),(639,30226355516597670351446041),(641,7121298998646541525053),(644,277330608654923736974124138512),(647,68010121088617062100770900),(652,1008928926104912016),(659,14351972260597132320786),(663,125357210992681),(665,1040432130377392215),(667,1153045214095057056),(673,14765695172),(677,138005085651157),(685,122060220711062),(687,9335160505017161932962),(688,123709488226454),(690,139103657705574),(692,14757823148216879308818),(693,1040379346839592985),(694,20771479621279251839931340023090495532),(695,1010193228122421062063626649629),(696,1112515566226948150),(697,959367338091946117),(698,1139537714687279268),(703,18777495598732707710884520402922766365),(710,1139537164662710374),(713,8522819148252306530326),(717,15436316700),(719,14161453220),(730,50583239294995),(747,8389271631),(749,562985691106377760),(760,4169401061505434361873),(763,1040379347040919577),(764,125358687789142),(767,454899300049461268),(772,117110136438931),(777,10738671761),(782,129757741613220),(785,144296340263207871467024375518977994047492),(787,15369674915),(790,139101174472756),(791,33551491960482140067782681),(792,7181353014),(793,1108012517094441158),(795,130857387475110),(798,9335061429123893952540),(804,68727664648261),(812,876585),(813,7674566190327542120583),(814,391843407506776071),(815,77380587606841232384024780),(821,563017030409134125),(822,13429734148748914294828),(826,1884328),(827,138554371571884),(832,67077122302031),(834,118780872779649556926545964),(837,16040706222),(841,30830818381368988665061396),(845,1040384846075453465),(853,756672912958324776),(860,562980193548083225),(861,122060220711095),(866,562985691576115232),(876,3006759),(884,1135045110847455431),(886,108312969494662),(887,1153045214363558048),(892,68726725247036),(893,117571946960034927953240108),(894,4564086902801737155056666663780485),(895,2213847997219260760069),(897,1013430876330262673),(898,1139528366354497600),(901,1153045214095073440),(902,292763115857379348),(903,382838957635182617),(913,68726255427661),(915,1751936540138848260),(916,869298094457880736),(917,1769950938648330244),(918,1787965337157812228),(919,50583239548948),(920,1751958533056086060),(921,1823994134176776196),(922,3318039),(923,1842008532686258180),(924,9298167936576281297043),(925,19948751844240868136501252),(926,932333093527847048),(927,3318025),(928,8264843990133075779605),(929,127008962683044),(931,3318031),(933,508942495711961105),(934,1182075622925949739403274737050628919176396821),(935,127008022667411),(938,3252503),(940,123709353599109),(941,3350807),(942,722987208486467894123423760388),(945,3318043),(946,68726725025851),(949,3318049),(950,3350817),(952,3219749),(953,3252517),(955,3186983),(957,3252519),(958,1062976521022120100),(960,824242854582845526),(961,1769972931565568044),(962,557140121105158535093331165341),(963,1783483730447679532),(964,9445746396615620960409),(965,1819512527466643500),(972,307041168638452088749129302044),(974,7859128224801036189853),(976,562996686692261913),(977,7896071254737473208368),(978,3350847),(979,8389255239),(980,56628540227631),(981,3252549),(982,3318085),(983,65894242622850078675615876),(984,3252551),(985,3318087),(987,14942340130748496445506),(988,262472306053458114634320543810),(989,14610298737421724516418),(991,14647120165776485146642),(992,292766964148019217),(994,15089733919008555704326),(995,515041091276020755919761637440),(996,15052948535398095282194),(997,15436906537),(998,7859182269645496221783),(999,3252585),(1000,125909182669013),(1002,14905446627756126617644),(1003,3318109),(1005,3800421126440300519446),(1006,454893802491289620),(1008,756685010740740136),(1009,7895967656007152246870),(1010,954843394345042004),(1011,50583239565331),(1012,277331515939669825596911108140),(1013,144296838723706290810476723457673614516228),(1019,1139528367697231896),(1022,963850593599782998),(1023,8449478080004202217634),(1024,9445746393866840514580),(1026,414377898989232148),(1027,7932991765037983121540),(1028,657604719426961424),(1030,14430150697),(1033,9003038028203050606742),(1034,1153060604975915181),(1040,3800452665382661316630),(1041,8486204919017993150497),(1045,62128917176382),(1046,1153045213960839328),(1048,9298113844446847803421),(1051,123314344747336099095494722),(1059,563017029469773901),(1062,3763487110844574400551),(1065,127005875413033),(1069,1008886589873487968),(1075,73752592523240603670225046),(1076,106114214731926),(1079,968379483134885942),(1082,116010759135382),(1083,1153045214095073473),(1087,51682885181459),(1088,1906761929699564254969570930106372),(1089,968374537346662550),(1090,4462608014786254092587878518456456),(1091,47833453633555),(1093,33539064520742),(1095,633901772974222057192153088024),(1097,68725315878991),(1098,279806488991766903662443700244),(1099,1026943325017047140),(1100,1010196855158174857030407831584),(1101,1013431976714281105),(1102,139103254085719),(1103,68725987008559),(1104,382835107532316694),(1105,436884902009765913),(1106,1139528367697362984),(1107,562985691710447648),(1108,436884902144081945),(1109,986405429000274077),(1113,563003285574426692),(1120,170161456398450072011575910210939197538348),(1123,2292174756914044807241926277783596),(1124,8523364153083968110728),(1126,2150098844208105591415719610859524),(1127,87971199115396),(1128,138552828133500),(1129,563003285440184340),(1130,68725651234869),(1132,16979460183),(1133,563009333559468052),(1137,10268885125),(1138,2150098844208105591415721020260358),(1145,92918531563632),(1148,1139534415614607388),(1149,125908377272456),(1162,423386197419933718),(1164,1040455772025577638),(1168,15436283928),(1169,126458065199188),(1170,563003284902903825),(1171,14362001449),(1175,47832447107091),(1181,1153060607929049303),(1188,1139514613868953628),(1199,19647332235249081842548777),(1203,436884901674164241),(1207,3579060210200840708116),(1211,139102516387987),(1212,15436529718),(1214,8389378110),(1215,51682885672982),(1216,563009333223923780),(1218,127005875314838),(1219,382838957366747161),(1220,1098984424098644125),(1221,423386197420032007),(1222,67077591801911),(1223,67077793439806),(1225,8523364153084907806882),(1226,51682885394454),(1228,34088551882774),(1229,563003285574426644),(1230,846764701413171340),(1231,84122774044758),(1232,134154714497157),(1235,1134995625105686592),(1236,123705327009928),(1237,106115691282594),(1238,106113140965512),(1239,51682885673030),(1240,689133215487361088),(1241,7932847631706153353351),(1243,68311392817365298125914152),(1244,1040453574143000708),(1245,127008023134358),(1246,8389509214),(1247,134702926586022),(1248,60479448473622),(1249,846776246285287571),(1250,1099002018432434381),(1251,8389509182),(1252,1107986124788383891),(1254,14899929223),(1255,67076518060087),(1256,68725785501751),(1257,8117414157133615865989),(1258,1013415480079679516),(1259,126458199195689),(1260,262473817100029646079260827668),(1261,16577429685),(1262,869296994543542434),(1263,30240126828564),(1265,35737819283488),(1266,84023517582450822507331602),(1267,262470492037476332793191841836),(1269,117110606307475),(1270,10738671632),(1274,123708011389064),(1275,562979093835259945),(1276,14942245541958624911366),(1277,123707340300424),(1278,139102516822173),(1279,13758939272),(1280,105015844151461),(1282,135254360342663),(1283,15302066200),(1284,8523220013705227059332),(1287,855784546259771542),(1288,1108012517094178982),(1289,9297843613625530097688),(1290,7822144650911939199040),(1291,725165861937872960),(1294,1031448024155627655),(1295,4482939943200919493154118489407621),(1296,6510305342),(1297,116010759012502),(1298,6308741171),(1299,14362673238),(1300,46733808001044),(1303,126458064961577),(1304,262471096758649569834780794900),(1305,1040440376714575934),(1306,508960090515693600),(1308,118208439959606),(1309,139100503318685),(1312,563017030140600349),(1313,35738154885152),(1314,32989040254996),(1315,563017030140657693),(1316,14295867549),(1317,87971199107217),(1318,8389361724),(1319,8389492796),(1320,121508719468666),(1321,563017031214440493),(1322,35737819299878),(1323,125909249728676),(1324,53332153090118),(1325,125908041703560),(1326,2271904730338006202848682145497134),(1327,2150098845719594947859730302967830),(1328,106115154362518),(1329,9298258017367942070468),(1330,16912449577),(1331,32989040255012),(1332,32040223973969267557703684),(1333,139102919516317),(1334,1139532216055480348),(1335,127005875118215),(1336,4058720596511609569328),(1337,34088551882790),(1338,67102467358087024095707278),(1339,1108019661034135702),(1340,125906363785349),(1342,9445746396615687774353),(1343,114362363814021),(1344,722987209224346665920328048644),(1346,8389492828),(1347,35737819324454),(1348,436895898602479645),(1349,53332421533776),(1350,35737819324438),(1351,563012080190849079),(1352,1153027619291414685),(1354,1884388),(1355,114905475416096),(1356,62128715882575),(1357,414377898519330836),(1358,1139528367697477686),(1360,292766963879583761),(1361,125906699329705),(1362,184665178586136593),(1366,1098981675453816996),(1367,106113677393944),(1368,118210453250184),(1369,382836208453320729),(1370,76170222797047273213313074),(1371,4538191810746502094868),(1372,563009333223923732),(1373,869298644079460514),(1374,851279847053607069),(1375,7084401004151520624668),(1376,563000536661000252),(1377,139102651064477),(1378,15033229408),(1379,134152566751405),(1380,382835108740366361),(1381,15503482966),(1383,1139536614974136484),(1384,108307600261140),(1386,436895898602283028),(1387,16040042558),(1388,53332153114694),(1389,436900846605959197),(1390,563003286043729945),(1391,2211045119104011747347490360803356),(1392,122060220457095),(1394,247720521641435143),(1395,1013430876867526816),(1396,292756517445337105),(1397,6715317457704702353462),(1398,30240126844950),(1399,1031448573777313925),(1400,74356059173766546995822742),(1401,247727118711201797),(1402,990895282853224595),(1403,62870636653085369849487502),(1404,68725651243059),(1405,563000534983155732),(1406,963862685744357416),(1407,75566940623001156706558099),(1408,117110270566547),(1409,945856537599066259),(1410,8191322756459667832977),(1411,8523260544995784310824),(1412,11342708889),(1414,129757741752484),(1416,382838957232504861),(1419,563017031214342189),(1420,74357461319984127709347991),(1421,995412629462950021),(1422,67626274054214),(1423,76171329511625752231428252),(1424,59927746158624),(1426,562985690770677785),(1427,68725181423645),(1428,1153027619626958993),(1429,6715317487940734992405),(1432,100616052613255),(1433,6752237998240103989380),(1435,1040457421293019302),(1436,68727060881502),(1438,127008694296791),(1439,118210789040275),(1440,869298643609600157),(1441,74356280534697629862477956),(1442,16040648878),(1444,562979092895604761),(1445,69521019978091384634785926),(1446,32040113311524172215820309),(1447,117111143178387),(1448,1153060607928934560),(1450,10738671749),(1451,563017031214735420),(1452,562985691240636452),(1454,1108009218089869462),(1456,1153027620096721041),(1457,436900846203306001),(1458,8302034749398522790045),(1459,3763487110841554223108),(1460,9224227824150620029085),(1461,103366240837765),(1463,990895284665188509),(1464,126458065182804),(1465,1035945576267300947),(1466,1108012517093875847),(1467,118211258417287),(1468,262472003526792244406432153644),(1469,124807187701924),(1470,120960574726291),(1471,29140346839060),(1472,981902929958592674),(1473,10469318684),(1474,32038858784290777862602780),(1475,124809335447748),(1477,68725987008574),(1478,127008962699430),(1479,53332622811168),(1480,1867817),(1481,9076622340863510519943),(1482,1040432131183132807),(1483,8523265057398753345686),(1484,846779545021554828),(1485,125906229543045),(1487,1040435979809603759),(1488,1040435979809628310),(1489,127007552766087),(1490,3689713644246086500356),(1491,9445602261084432236694),(1492,120960574955657),(1493,1071978770998018193),(1495,15302656096),(1497,1139516821281816738),(1500,262473817284497061527387578388),(1501,563001636575420442),(1502,117112082825397),(1503,84122774044726),(1504,1098978926540431493),(1507,15302311990),(1508,16913301628),(1509,15302557780),(1511,25994340335139282386731012),(1512,76473007681313984837451938),(1513,123708011520153),(1514,6752265019837868179496),(1515,135252212474006),(1516,950348592085876873),(1517,7637672708777528328325),(1518,436895897662758937),(1519,2150168177918171692144604718940204),(1520,382843355748802580),(1522,14647012062339038109700),(1523,123314603042287727034376258),(1524,1040449725516660871),(1525,118209446625427),(1526,391848905400557593),(1527,118209647976595),(1528,14905446628855839596585),(1529,7121262956098378498064),(1530,47832917008403),(1531,34088551653395),(1532,118210453495989),(1533,118209782268051),(1534,53332421550148),(1535,53332421115933),(1536,53332421550112),(1537,130307430523052),(1538,15089914069593136472110),(1539,77380587498728999716487330),(1540,88514981232656),(1541,936862535100989575),(1542,125908847075475),(1543,168797668150216573936684183442075429158916),(1544,981897982156210240),(1545,3691388975),(1546,1040453574143393942),(1547,67405289081771745413832844),(1548,7674638256169058181253),(1550,986405427121201292),(1551,779215654804922503),(1552,508960089911697440),(1553,563003285440167968),(1555,68727060865084),(1556,9298185950420471021628),(1557,8389484636),(1558,14430101639),(1559,118211393142934),(1561,117112082702469),(1562,68727060865116),(1563,8187682863),(1564,53332153065504),(1565,127008492937429),(1566,860288146155643045),(1569,68725651284027),(1570,382828510462550021),(1572,125358553489492),(1573,262470492037476332793527459884),(1574,170161456337575601869779096912309474443270),(1576,9445872497403912167588),(1577,876638),(1578,7895909108658213396501),(1579,6308765755),(1580,134702322122836),(1581,130857387704535),(1584,67076719501344),(1585,68723839295520),(1586,68175560081475),(1587,1866194634914819644647154707906564),(1588,15436873824),(1589,127008023158934),(1590,35737349513248),(1591,127008761110663),(1593,968378385771675814),(1594,67076719501374),(1595,729663413110751364),(1596,563012082741026871),(1598,508960088569397265),(1601,1139534413736353954),(1603,238706724847099912),(1604,118211594346631),(1605,959381083598143624),(1606,126459139506230),(1609,959372835784401053),(1610,1031427680908656753),(1611,127008023117960),(1612,53332488609824),(1613,563017030140698653),(1614,14942340134597927993410),(1615,14610298741271156064322),(1616,1004420928095387712),(1617,436895898266763281),(1618,563003286043754525),(1619,88859811125191751070040070),(1620,8523395679381877997718),(1621,9297978721614351212598),(1622,9445687834975312445456),(1623,119860593524848),(1624,118211795656837),(1625,135254360342735),(1627,7932955736241568268438),(1628,13960265861),(1630,122060220588167),(1631,16040706225),(1632,8191210155471317213326),(1633,16040730798),(1634,15033098307),(1637,7896165820435117408342),(1638,4462645154196358473610754666889352),(1640,463906499438460975),(1641,14295670947),(1642,1040457420286312617),(1643,123709488275639),(1644,2028404386586195586886435954900998),(1645,9335092958717990576297),(1646,454914145603756037),(1647,563017030878896181),(1648,14315177864286972772396),(1649,16912810108),(1650,15101075609),(1651,436900846606229533),(1653,140752589545632),(1654,67102983767830900373586054),(1655,1310873),(1656,756688860172288040),(1661,1867944),(1662,855784546259615879),(1666,8265082710607388680327),(1670,117110606307506),(1673,1008926177124515936),(1675,7121298999747663904913),(1678,563003285842878496),(1680,52232909922324),(1681,9335047910074916995096),(1683,563003286044024861),(1684,15301746755),(1688,122060220588179),(1689,35737819299862),(1692,6510272579),(1694,436884901674262557),(1695,436878302859436054),(1697,436884899660742676),(1698,549493036112338997),(1699,67074706038837),(1701,1040449725516931225),(1704,292768064666312729),(1705,125906229469331),(1706,127008023093384),(1707,15101255815),(1708,954848886466486293),(1709,1013431976714305681),(1710,14765695109),(1713,130857387729111),(1717,87971199107205),(1718,10738671639),(1722,382841706145816605),(1725,15369674962),(1733,1040435979809603750),(1739,15369691349),(1740,125908847075538),(1741,125908847091925),(1742,16040845486),(1743,68727060881470),(1744,14647165178680061501444),(1746,4612176961917619044372),(1747,563003285574262839),(1749,563003286044188704),(1750,14227767337),(1751,139102651064525),(1752,508960090515251217),(1755,15369732309),(1756,2150170653798360943369593620054020),(1757,105561505751093),(1758,15369674899),(1760,134155184283795),(1761,35738154885168),(1762,123708817047688),(1763,1062975419295572101),(1767,123709689569415),(1769,2535563671855448907461402873487413),(1774,104465886920857),(1776,68725986730013),(1777,563017029805056045),(1780,563000534513369133),(1781,391858251249369095),(1785,119687567288493311217205314),(1787,123709689569413),(1789,13503521126143398363185),(1790,3468379737510098706453),(1791,391847256133115929),(1792,436896998315450393),(1795,869295345141883030),(1804,247613700556247612757293187076),(1806,45634095079462),(1811,563012082741289047),(1812,68726859505751),(1818,1107986125593821337),(1820,32040297760945562395926534),(1821,382835107062530056),(1822,100616052613256),(1824,309519165997544756919495245870),(1825,1130537661654278340),(1827,105181121517887267174752284),(1828,123708011389061),(1832,391843405828792327),(1838,436884902143983641),(1839,262473513614020486333089488900),(1841,135802303979684),(1844,2535576054278599099717986134999084),(1846,100616455266367),(1847,454896551270432809),(1848,144296838723706290810587421937615168020501),(1849,2150098843603716468584700197396484),(1853,68723436593188),(1854,34088820334630),(1859,68726724976693),(1861,7181320242),(1864,262474118076930293647676858374),(1865,1819512527936544812),(1866,16912310364),(1870,6308716599),(1877,125354795393052),(1878,1216014784571498502),(1881,135252682399907),(1882,238715522013962260),(1884,2662693),(1885,1319609671501783044),(1888,98530332310453589293457414),(1891,104465886920839),(1893,14905446628856175190060),(1897,88518202753052),(1898,391858251249393671),(1901,106113677393948),(1902,58337644489923968843964578),(1906,1040432131183337622),(1907,981897982156013608),(1910,6715299436706505596949),(1913,67623992074276),(1914,32040297805993102333558828),(1916,14905446628856040955950),(1917,6198808639032118452264),(1921,5756032705080064180249),(1922,16376045731),(1923,810731503327289365),(1924,810733705034899477),(1929,88520954478620),(1932,756693258352263196),(1936,144128933447737351),(1940,1031427681043259561),(1941,105015642783906),(1942,3136189716049103593478),(1943,9335047910077265846336),(1944,981897982155915292),(1947,1139536613564719249),(1952,454899300049502253),(1956,869299743725289634),(1957,7674633752568625463432),(1958,1040432131384615062),(1960,76472675441738631538278557),(1967,1040435979809603753),(1968,125909249466501),(1972,869294794445946934),(1973,104465886945415),(1975,8449478080004202184840),(1979,1008906931979452512),(1980,15089819494548301324294),(1982,67077793103919),(1983,100617059377302),(1985,14905532223640260059189),(1986,67074571862063),(1987,139100368904339),(1990,722987208043732520057752944644),(1991,869294245227544733),(1992,815247201072857245),(1993,2150175607069896720337864199553028),(2003,67074370428967),(2004,19948751938817560292696068),(2006,8264843975289668870229),(2010,9335151509363719110844),(2013,3136216737647807332357),(2017,1135007721545826428),(2019,508960090381033489),(2031,292749920375586836),(2035,238718270792957957),(2038,436871705521192977),(2039,423386199433338905),(2040,702645111263600673),(2041,936857587298918535),(2043,62870636653088118829883534),(2044,454910297111830548),(2051,10200883224),(2055,125359358738473),(2057,15089945617330784911409),(2066,15436906664),(2068,126458870956128),(2069,125354794885148),(2070,125355601133596),(2071,126454306512924),(2072,126455112761372),(2073,1376359),(2075,15033172009),(2078,12214255657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690333 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209406e85cd15b9 0x2124038893d00be 0x255c4a588d912ea 0x3c47c940718152) (w 0x39447c7886b15ba 0x56c0ab802b1186 0x1c40ea8435124a 0x114494896d0032)) (q (w 0x25d4424811f00be 0x2a44ab894b11b2 0x3765aa88ce80e3 0x1c4072c1eb19dd) (w 0x3c60f5809480e3 0x3dbc0a28c6b1529 0x11465888f3070e 0xf3439c40f98032))) (q (q (w 0x230c07c89eb027e 0x2a5207cc045101a 0x14c46a9813f1376 0x8b423983868223) (w 0x4be00c8f6f06ae 0xe541e687a112e9 0x21ac08888f3025e 0x3c442480191f1e)) (q (w 0x1e844354111927a 0xe541e683cb12ea 0x11408888c2825f 0x17c054807101f2) (w 0x17d42908ba48223 0x2b545ee8ae50536 0x4c60e585890202 0x8e43618a05070d)))) (q (q (q (w 0x1b3c4ed835706b6 0x1834098886b17de 0x24f409781111722 0x1c4078884901f2) (w 0x2a44ab805f008a 0x12c408d8db880bf 0x574290851f005e 0x2f7456d81570bea)) (q (w 0x72c2c4810115aa 0x2a626b85f480e3 0x1ffa07ccc9913b1 0x2a52088cf291dba) (w 0x163c57c412f87ea 0xe1a098c4950766 0x4bc67d4189868a 0x9160998868825f))) (q (q (w 0x9946b5818906e9 0xdc412286750daa 0x9161fd81eb0266 0xfec1ba86d50ce9) (w 0xd442818824852b 0xfec00c81071fda 0xd0c19888c312ae 0xa5419e8045052a)) (q (w 0x2e9a14ac2451092 0x31ac2af82690e3e 0xfec1b880190dae 0x2b745a0886a84d3) (w 0x1c7c2e68ba70856 0x255c46c89750032 0x24f4134894b0537 0x9141fd8849052a))))) (q (q (q (q (w 0x1145d0867484d3 0x7bc4128077190e 0x101446182691da6 0x9a6122884907f6) (w 0x11455d8f29025d 0x157c49e42958032 0x2f3c36b80e11512 0x37844ba88d91296)) (q (w 0x321c039806f02ae 0x71447a89290032 0x3b4c07f81ef104a 0xa5647a8295080a) (w 0xa52156c8d912e9 0x1c7a14ac8f51c0e 0xc94213842f07a2 0xa6c4a586d715e2))) (q (q (w 0x9a414a8e070032 0x91442483fb12ae 0x3dbc097426991ea 0x19d214ac01911e6) (w 0xa6e14a88c310a6 0xdec5a0842101a5 0xb9e1df808d013e 0x1cb424c8df316c5)) (q (w 0x56c079806f0e6e 0x7544928d1d02ae 0x4c443582e7104a 0x25b400c829b008a) (w 0xa442483fb1252 0x230a14dc8d912ea 0x4c40228295154a 0x71476981ef104a)))) (q (q (q (w 0xe1c46c89750536 0x51c0a1813d1296 0x9144248269022a 0x9164ab88f5080a) (w 0x13bc0dc8177195d 0x13dc0dc42698166 0x17c12241b9837a 0x1c9c25d8ce0848b)) (q (w 0x293475a8a4f043a 0x3fc1d98b490562 0x145c53f4295808a 0xa6e027893d08ae) (w 0x30cc1fd8ba11695 0x321c0ad8045022a 0x1dc0e380150032 0x1d64435829b104a))) (q (q (w 0xa6e027893d04de 0x2d2419b821b0529 0x1144ba8929092a 0x1344339825e852b) (w 0x373c35a86c30d7e 0x1b3422a8d99195e 0x33ec2d880190fa2 0x8041c3814304d2)) (q (w 0x16c413783fb1602 0x24f414a886b03fe 0x7fe47a81a3009e 0x122212fc0691fe5) (w 0x97c1b8805900ce 0x128c3e884551b9e 0x18241c3864b12c2 0x13c49e826f0032)))))) (q (q (q (q (q (w 0x7fe47a829b03fe 0x32ba134c9bb0ce9 0x2e443e886cd138a 0xa5636b8529083e) (w 0x32e214dc26f0ce9 0x144414d82e788e2 0x32bc0a38560869b 0xd7c59e867486bf)) (q (w 0xe1a1a6c26f069a 0x9a20a4c1490282 0x2b42134c26f0a62 0x32dc1bc825f1e0e) (w 0x171436d871907c6 0x322465e86c30a36 0x32bc2888269070e 0xd340a4856116ba))) (q (q (w 0x252c36b8295127a 0x23d40d1897503fe 0x11441a441ff829a 0x381c5c08af1152a) (w 0x5244c2880716ba 0x2a5212fc0190dae 0xe1c29682699af6 0x64504837104b2)) (q (w 0x252c1fd804f127a 0x3d7c134429584be 0x13c49e834501d2 0xa5412f894b07f6) (w 0x373c24740e99186 0x13c49e85450b42 0x96403389bf083a 0xfec074838711e6)))) (q (q (q (w 0x230c14a825f1296 0x68c1848a9481d3 0x230c0748093035a 0xe1a074c8f503fe) (w 0x2cc40b18e49025a 0x3a442441ad8406 0x17c47a8245035a 0x20ec027883c80bf)) (q (w 0x6b60838a9a81d3 0x7fe42f804f10b9 0x16602d805906e1 0x9164a2804f126d) (w 0x11212fc7a70551 0xb0c1aa42699926 0x338a14ac3b1149e 0xb0e4a688d10f9a))) (q (q (w 0x2172184c32f1095 0x158a1a4c5870b1e 0x2e3c0a8434d9702 0xd7e44e894082a3) (w 0x250a1bdc6d70abd 0x162c734438387be 0x1e0c3cf83f28743 0xefe1cb870e876b)) (q (w 0x9e61838ef904f1 0xf361a880f319b1 0x25021e8c69f19bd 0x327414943df801a) (w 0x10760a28be887eb 0xd42210c3ab0325 0x3442f43d187a2 0x17c485442990ba))))) (q (q (q (q (w 0x10f61fd8ec6886b 0x2152223c1cf1949 0x14c79644639a4e 0x344cd80e280a7) (w 0x11ce2db8a7c88df 0xe4a1bec36506f9 0x2c6c22e43938b8e 0xfa4185445d8036)) (q (w 0xd8c00388990326 0xf94453430b83ae 0x4e028801288f7 0xfac5468a8706a6) (w 0x4c1b444838666 0x32a2009c33306d6 0x2a3454381150482 0xf7e1ef89328913))) (q (q (w 0x30ba24ec33312bd 0x161c61a44a3826a 0x12e65ba8ba2895f 0x32e2261c60b030d) (w 0x142c60844c99bee 0x373c21844cf8a22 0x1eba218c5110a16 0x3bec462401b8036)) (q (w 0xb3405744d1915e 0x82a057c0d901aa 0x156a012c0250042 0x23fa06ac3891632) (w 0x6a105c8fd001a 0x19f472040218042 0xe260e58bb8859b 0x13662d585bf0049)))) (q (q (q (w 0x138e2d385b90049 0x92277c1f30a6d 0x3cc0ab44f78a22 0x2914121878689f7) (w 0xccc1b1800713ee 0x26a40f680dc8a07 0x14de2d88dc081bb 0x84c100821119d9)) (q (w 0xe1a2a7cd57041e 0x72478145599972 0x10c629684308abf 0x11543e88d990922) (w 0x2e042f18b048aef 0x16e61f286fa8b57 0x371a2e1c5bd1ab9 0xf2c02245c7859e))) (q (q (w 0x182624f865e8bcb 0xf2c19f83f716d1 0xfde2d386088797 0x1cb466c86690f75) (w 0x1b7407b81091bd6 0x1bdc52286f90d3a 0x3de19983b31bd2 0x3dc37b84d51639)) (q (w 0x184c41741098766 0x17c456e81c51016 0x6e226ac58f0bde 0x21477387e102e6) (w 0x6e60b08a491ad6 0x144428587d11dcd 0x1aa4721451199f6 0x11ae23584a28c13))))))) (q (q (q (q (q (q (w 0x14fa251c1151375 0x312c187460f8c2a 0x3bc3f0430f92fa 0x1ab4357808502ee) (w 0x113c43381611dce 0x21c46ae854319e2 0x30741e780ac81df 0x58624f81e51156)) (q (w 0x3b9c2958d7b19f5 0x262c71c43cf9492 0xe4c2ab8995115a 0xf8c0dc81150266) (w 0x2bf459c897d096a 0x1294269846b116e 0x230c45f81f7079e 0x190c45e41b98db6))) (q (q (w 0xf3e461813518d6 0x230c1e78afd09a9 0x2d820dcc1b910a2 0x3f1c37b880b072a) (w 0x179c38f86db10e2 0x6e441788c30dd6 0x15e46cd8cfa879f 0x15400743cf879e)) (q (w 0x38a459c84b50726 0x2bf408f82670826 0x1b6c46188bf116e 0x6e441788ad079e) (w 0x19d40a38c6a801f 0x35745ed8b1a80ab 0x2c0453787e1011a 0x202c42888bd1812)))) (q (q (q (w 0x2bf46d88add1672 0x20bc461840500aa 0x17ea007c00f0372 0x1563e88d990862) (w 0x2d20dccd9719f5 0x33ec33a86cd08ea 0x2df411d40b58dd6 0xf433985ad0fc2)) (q (w 0x182c248861914c6 0x144436684550e86 0x2d411dccfb0cea 0x3e375800f1172) (w 0x22da05ac13f0ab5 0x3c35581b98372 0x11c406a400f8a6a 0x358c17d84f50da6))) (q (q (w 0x1f8206accfb0cea 0x21c40a4834d0a62 0x129406a847d1972 0xbec27a84eb0936) (w 0x11c43698d630c16 0x3a4a06accfb0cea 0xc2c456434d8d8a 0x104402283ab0046)) (q (w 0x1a5c67d87650bb6 0xc2e0eb88bf0d2a 0x2bea1e7c0d5116d 0xd040224431874e) (w 0xcd461383cc8683 0xf3636d8b17073e 0x11f64b8807d1271 0xd7c4448c830009))))) (q (q (q (q (w 0x24f226ac07d0a9a 0x3449b85438c86 0x3434d84d48bb7 0x17dc10544d58bb6) (w 0x13562ed854d09aa 0x176e0e480ff0e19 0x104466f82b91de5 0x248a308c3a31642)) (q (w 0x24c449e834b000a 0x60c47c820f0bce 0x2bdc0d883fc8c27 0x143a194c9ab0652) (w 0x10fc02243fd8a2a 0x1c0c01280a30c26 0x17640f8818311f2 0x60c0f888f91ab6))) (q (q (w 0x10fe09c8c6a83e3 0x1121eac3d50089 0x26240224227844e 0xd661ac80448a1f) (w 0x1121aec35d0089 0xde402242338466 0xd6e1ad804486f3 0x1121dec3bd0089)) (q (w 0xd5c02243c98792 0x1456365804486af 0x1122ecc6d10089 0x8b402246138d9e) (w 0xcf619e8044845b 0x11219fc33f0089 0x8bc02243c38786 0x8d611a8044845f)))) (q (q (q (w 0x8fa11cc2390089 0xf64022423f8696 0xf5e1eb804487b3 0x112315ca3b0089) (w 0x29dc022463b955a 0x197e55f80448c83 0x112339cabd0089 0x2ef4022468996d6)) (q (w 0x1a5e40a80448d2b 0x112356cac70089 0xf1402246b3963e 0xbde17b8044878b) (w 0x112362cb9b0089 0x2fbc02246cb96f6 0x1b4662c80448d9f 0x11237ccbf90089))) (q (q (w 0x1e7402246fb98a2 0x1ce665680448e07 0x1123a8cb290089 0x204c02247579546) (w 0x1e3665880448eff 0x11223cc4790089 0xa0402247979aa6 0x15ce2b980448503)) (q (w 0x1123cdce630089 0xd2c784479d94f2 0x1ebe7a680448f3f 0x1123dec9c30089) (w 0x276c02247c39e52 0x1f867c780448f9b 0x1123f6cf050089 0x336c02247f19f22)))))) (q (q (q (q (q (w 0x201e7c380448fff 0x112405cf610089 0x301c022480d9a1a 0x161a580049027) (w 0x2fa40accd30089 0x2d3c02240bf8696 0x214e4f580449073 0x112130c2610089)) (q (w 0xd2c55a42d985b2 0x21a664a804490cf 0x112011c0230089 0xcbc02248739106) (w 0x167e2cf8044865f 0x3b243dcbc10089 0x44402240ed8696 0xc2618480448223))) (q (q (w 0x112161c2c30089 0x21d4022412f825e 0x1161e580448697 0xf2e2258a290445) (w 0xb429e86a31591 0xccc588444b805e 0x13a438e8cea90eb 0x137e30584de89d3)) (q (w 0x1c74274828508b5 0x190c02f428583e6 0x2234088812e88b7 0x13a6323805e8223) (w 0x3df46cf811b1d21 0x220e36d899914e6 0x77c0378643194d 0x1ff244cc15702b2)))) (q (q (q (w 0xbe40b9828b010e 0x1a640e081bd060a 0x134c2eb867d0b8a 0x16446e986f1118e) (w 0x14f429f80c50a3e 0xa4579803903be 0x1dec44c811517ca 0xfc439887870ece)) (q (w 0x179c4a5888307c6 0x7cc4898947080a 0x219c0838b2704de 0x261c1d8839f0666) (w 0x2acc10b828511a2 0x24c44748bd3107a 0x1d9e3f081fe8517 0x1b2c31047e18202))) (q (q (w 0x19842228613045e 0x2a1429f83951286 0x18862ca87a10c8e 0x1c5c4be84e10f71) (w 0x18843b347178db6 0x234444687e11296 0x2f4c41e8931050a 0x2f940ac428b8516)) (q (w 0xa2e1458a268c43 0x1d9e087821b13bd 0x1e860878fbb06a9 0x20f23f0cd210f71) (w 0xa3c3c0806d1c76 0x13a408a89430582 0xa2c18f8e0704a6 0x335420a42c19262))))) (q (q (q (q (w 0x22dc16084e91286 0x1ff2160c28b0c9a 0xf7220ac143027a 0x17c14582c10222) (w 0x16a42dd80248223 0xdb41788e728517 0x40c7f342c18666 0x29cc1f782c086db)) (q (w 0x3da10cc21b0432 0x4242f640f78b1e 0x1bdc32b80f70b96 0xecc1b180070b1e) (w 0x42628584f681ef 0x86e19f83c306b1 0x17413086bf1af5 0x17641c84870922))) (q (q (w 0x2192130c39b0841 0x366c54a42c18c7e 0x1a9c2a243c3967a 0x921eec529083e) (w 0xf0e15083dd0786 0x59a1eec63f12c1 0x1684294802508ee 0x155a0b3c3c30b5a)) (q (w 0xe1a1e1c9150b26 0x124023819f02e6 0xedc3bc8333194e 0x1a640ff82bb0f06) (w 0x15e42598597072a 0x39041688a85149e 0xfbc38985d30ba2 0x2f2c2b583c307e2)))) (q (q (q (w 0x1bac45a890f1272 0x23f40f9811f0bce 0x24c449e8643126e 0x193434d85f71266) (w 0x24f44988643126e 0x2fc50a8b08808f 0x2f2c32688b50ffe 0x101449b85e7127a)) (q (w 0x2b5c6b1441f9262 0x24dc02383eb1796 0xfac5b889c68843 0x108621084778c4a) (w 0x1f454e81a30e09 0x23da259c54d113a 0x24fc4ac894d19ae 0x23f466b870489ef))) (q (q (w 0x59c47445938346 0x23aa2c9c59311ce 0x22444a0893306f6 0x2f222c9c4f70b26) (w 0x23dc671812119aa 0x38a259c5930966 0x261409040e3801a 0x234447b814719c6)) (q (w 0x2ecc21545938a6a 0x68c38e88791ed2 0x1a6e326805e8b53 0x31a22d4c5a91172) (w 0x23ac0a38a6104b6 0x5fc01247139282 0x3da42ee870b16a2 0x1c4c14281a30e3a)))))))) (q (q (q (q (q (q (q (w 0x12cc2c980e30b52 0x32dc229826a82ff 0x133c00d84710d86 0x33c2ad855d0882) (w 0x51c6ab85611a62 0x82c48085dd0dae 0x164c0bf887d11c2 0xfb41f884b30a6a)) (q (w 0x358a00dc3e305be 0x11c435d40cf85f6 0x1adc1ae417f8bba 0x141401844418d4e) (w 0x327c39b831b0162 0x1efc3e4878f0e8a 0x12ec33640318a4e 0x114e63089e68163))) (q (q (w 0x35ea259c79d0f01 0x19c24644cf8b3e 0x8e43fe406782ca 0x36f46bd8bd900ce) (w 0x19e44684cf08aa 0x1d5a2aec02313ad 0x7144f14593872a 0x23a43fe808502be)) (q (w 0x8e419e8341133e 0xe54309835706b6 0x19b611c899e8b53 0x16a62d483151295) (w 0x164e2d48593116d 0x8bc3cb87e30989 0x164c20287a2898b 0x1316262822f08f2)))) (q (q (q (w 0xd7419881151a65 0x12cc336861311d2 0x16a62c98a428967 0x16a425981c51495) (w 0x206418987a28967 0x22dc2c984050966 0x23a2259c363098a 0x131445b84b30aba)) (q (w 0x12cc1b388fe8967 0x13164cf815e86cf 0xd5c11c87fd010a 0x184c28785e50682) (w 0x252a11cc4b311fe 0x16240e785f50a0e 0x8e4287c94110be 0x206403381111262))) (q (q (w 0x8e625988ff06ce 0x19c088850f1261 0x8e40fb83671032 0x2c2033c4b311fe) (w 0xa5c73d8e87043a 0x17bc2e5837c8163 0x22dc45c84d110a2 0x189c5ec88fa8473)) (q (w 0x139c01042979b7a 0x1b3430c848d0982 0x2f6429586bf08aa 0xa5e14b8dbd0c4e) (w 0x16b46e78c0b0049 0x2146cc84550fa2 0xa5c4d08dbd070e 0x139c68243678d9a))))) (q (q (q (q (w 0x26846de838706ce 0xa5c6cc84bf0d9a 0x36f41c38085091a 0x115414b86cd1342) (w 0x141c0e785f486cf 0x2141b38490839f 0x268422a8dbd070e 0x8214bc2970d9a)) (q (w 0x122a010c52d0a56 0x2084141436788ea 0x173408f82670826 0x1042248c10306fb) (w 0x42402e429f853e 0x17622a86270fa2 0x12ce2e6867b1381 0x92260c5cd1381))) (q (q (w 0x8e446244d18a1a 0x22bc42881d11162 0x60c462858f1172 0x38c35542398bce) (w 0xd361a6840c89cf 0x33ec2888455036d 0x59c45b807d0476 0x154c08f83f2836f)) (q (w 0x297413d85230f4a 0x279c5298a5c8477 0x2c8198c570afa 0x22fc3d3800f115e) (w 0x12d444f8e291162 0x1b6c0db88b90b9a 0xc2c52e400b89ce 0x40cc61c85f3117a)))) (q (q (q (w 0x38a445888bf03ae 0x1b6c2e684b5113e 0x3c457427b89ce 0x2964291827b001f) (w 0x2e0db88b90016 0x58a13dc23506b1 0x1f420282391e32 0x20bc2a681b71172)) (q (w 0x1e74812430b8016 0x1c0c5cf830b17aa 0x1f4202823910a2 0x176419e86ad1e56) (w 0x22e4005882f115a 0x8e6438854d036e 0x9a436d8a4710a1 0x20341ca8239115e))) (q (q (w 0x22e427388ad067a 0x369c0074239836e 0x6dc45c84e70472 0x19ac6db88ba8473) (w 0x15e425a88bf17be 0x1b6c1d38a4d0afa 0x6dc45c889f0472 0x3ba134c8b109ce)) (q (w 0x29342bc826909a6 0x78457e800f074e 0x6dc45c84e70a9a 0x2c41788510472) (w 0x22e427382391bc2 0x318c229400b836e 0x10442c5857d057a 0x293466f81d71f0a)))))) (q (q (q (q (q (w 0x17ba007c6db074e 0x349a077c5c90afa 0x1b742fa811909ae 0x6e208cc58f0dee) (w 0xe5c279400b8016 0x6e615c8a66836f 0x8e600580d51149 0x161c542868d0e29)) (q (w 0x35445b804f1172 0x230c11c88c50db6 0x6b206ac00b116a 0x4a11cc1071b4a) (w 0x4242fd4013820e 0x14c40a0856284d3 0x9241db41418dae 0x92608d837f06de))) (q (q (w 0xaf653980511331 0x28c2185c69f1bd1 0x3521bfc53f0962 0x22d206ac3cf0b9a) (w 0x35445c800b009e 0x15e4526400b879e 0x116373804481ab 0x10d21dbc10f0795)) (q (w 0x3408843cb8c9a 0xfdc01243cf8a6a 0x2d442d782970f12 0x107a1f9c71d0406) (w 0xf3c20284350c86 0x18fc20343f387e6 0xfcc36486c7083e 0x1f43fb43cf879e)))) (q (q (q (w 0x223a1e7c3cf107a 0x12f4557893b0e16 0xf3e38e85e7079e 0x12b21f9c71d10ed) (w 0xfce38e83f309de 0xfcc1e784d50221 0x4240f98602879f 0x1b242d7871d07ee)) (q (w 0xf3c2d78db7079e 0x35643cf883a879f 0x1de41f4868487e7 0x2406f8ca71332) (w 0x300c38440098666 0x3e9c53940df8e0e 0x1ccc13c43f787e2 0x8c503441f80ea))) (q (q (w 0x19ac74944539242 0x12f6326800a8963 0x1c9a273c3eb05c9 0x329a277c1170236) (w 0x13bc5768e3b009a 0x1436540876f0eee 0x143e1f8827f0fa9 0x21b2288ccab11cd)) (q (w 0x239a295c3491062 0x13c474452d95d6 0x1432298c8eb11ce 0x3440c450d8666) (w 0x12942e0400d902e 0x19c41e449b8936 0x98461b8c6c894b 0x3bc3db8499069a))))) (q (q (q (q (w 0x98636d81d9124a 0x2a033c067034d 0x3c403342918522 0x3c62f2835680cf) (w 0xd72117c22f0015 0x2b2c63b434d8682 0x162e2e28e9c8abb 0x129a2c9c8b301c5)) (q (w 0x1a240b445a983d6 0x17c22d4c1eb0b52 0x217440b83490b9a 0xa0614084bc8b5f) (w 0xcbc2f280670b5e 0xa0449940678c5a 0x277425e406780ce 0x53455789ab085e))) (q (q (w 0x16a400c83bd0792 0xa042c38a4c8503 0x18b4197839500ce 0x643a885a919ca) (w 0x108c677406780be 0x2a033c5a900ce 0xa3400540838106 0x15343a7855c8503)) (q (w 0x178c2f08d12851b 0xf9c1868192865f 0xc1c602840d0822 0x263427082a8860f) (w 0x3df21dec69f144a 0xb8c466401b8036 0x1044025840d0bb6 0x3fc1d2815d02ae)))) (q (q (q (w 0xace01a82b285c7 0x19ca1e4c999057a 0xcf4759837304a6 0x3fc403d883e87cf) (w 0x2064027881680f7 0xddc35386ac8847 0xcf402c805b1e56 0x206c0e6886080b3)) (q (w 0x110417b87f104e2 0x7140af8089007a 0xb14202814d0332 0x2c0c42d40898266) (w 0x6640af834b00b2 0x292c40d442f829a 0x2242178861039a 0xb1420281c50266))) (q (q (w 0x57c04b8270839b 0x9c609981cd038a 0x292c02c8b031011 0x7640af834b04e2) (w 0x5340cc81c5039a 0x1660448133080a 0x33f2044c3e70ce9 0x110420086ed0286)) (q (w 0x20543818b010a92 0x1ad4353833d0b62 0x27c01e8f4a8333 0x74c3f2881707fa) (w 0x1640e28453009e 0x108a0e6c13d0286 0x74c01e80410dfa 0x4f40e6883d0ffa))))))) (q (q (q (q (q (q (w 0xf602c81c50286 0xf2020ca0f2065 0x19cc795804101aa 0x1ab43f688d1072a) (w 0xcf431587cd0882 0x1ad4358824b0d4e 0x1b5c0cc86d5048a 0x50c5c9865a807b)) (q (w 0xf54050899d0fca 0x66a020c33d0466 0x35604f8689036a 0x3541ca8b571279) (w 0x4f43f286c5126a 0x10479583790286 0x22240f888d10db6 0x2d5c4a54041867a))) (q (q (w 0x1b6c1bc80d5072a 0x8cc4a188d11e56 0x223419e86c50c56 0x1ff402d865a81ab) (w 0x3cac33980a10f7a 0x10541bc837705ee 0x104027888d01aa 0x7142118517067a)) (q (w 0x16422981d3007a 0x102420080888083 0x176440a870306b6 0x10601e833d0082) (w 0x3cac1198b430ab5 0x17743678bd706f2 0xcf401e8041028e 0x200c0eb881a807b)))) (q (q (q (w 0x74c0ec883e8083 0x307c5ca90288113 0x19cc11987bd10b6 0xcf41bc82f71e56) (w 0x1b145d740d59122 0x35619e80d51eee 0x3ddc362887b2049 0x66636a86a7067a)) (q (w 0x40a47bf86730f85 0x35436a8199084a 0x10422981d71122 0xf602c803d0112) (w 0x176406b8a010c75 0x177479881ff014a 0x741c681bb0bbe 0xffc00f8f2b0286))) (q (q (w 0xb247fb401d8166 0x2bc02d83770f36 0x5419e801d093e 0x2cc00f8f2b0286) (w 0xb2c16b80d6802b 0x157c0598517002a 0x3cac03d81c50392 0x114c02c803d003e)) (q (w 0x724817401580b2 0x547b5800b08a6 0xf419e8143172a 0x15cc013401580b2) (w 0x760a3813d03fe 0x1f34013817b07c1 0x1b5c0ff85730d5a 0x741bc86a70d6a))))) (q (q (q (q (w 0x1bac818801d867a 0x8c815401f880a 0x74005801f004f 0x16403d84050dd6) (w 0x7601e81c9002a 0x7e42f807d03fd 0x7c36b814706f1 0xf403d801d10da)) (q (w 0x40b200ec1c900b2 0xf1431d8227046a 0x9aa052c84f0a2a 0x21aa013c00b004e) (w 0x9c3d788651b3e 0xf8c43980a510da 0x9e4278f2b0802 0x7fc00f85d90d65))) (q (q (w 0x7c0a38026803f 0x101419e81c9003a 0x5402c803d00f6 0x2a7200ac05908a6) (w 0x2f7a00ec8e900fa 0x319200fcc6101de 0x38c23e402781c6 0x1662ee832e807b)) (q (w 0x226a020c0890081 0x211c07140898b62 0x2be03e84d4814b 0x152059c4af01c5) (w 0x19443f440558c4e 0x3be08580e281ab 0x2972085c62717a1 0xfac454417b8ca6)))) (q (q (q (w 0x6d604f8a1e8333 0xb320ddc6270aed 0xe9c1e841cd8cfe 0x8ce2e68b4c83ff) (w 0x3e1211ac1ef1999 0x7bc442426b8db6 0x416082844a84e3 0x38a162c439118d)) (q (w 0xc9400542c9964e 0xb5e193800a859b 0x2a114c2290015 0xc7c0054227844e) (w 0xc96195800a863f 0x2a190c3210015 0x26c00540998132 0x23e047800a8137))) (q (q (w 0x2a045c08b0015 0x21c005407f80fe 0x8b6116800a810f 0x2a129c2530015) (w 0x95c005425584aa 0x97612e800a84af 0x2a12dc25b0015 0x8c4005422b8456)) (q (w 0x24e049800a8463 0x2a12cc2590015 0xa1c00542898512 0x2e147800a850f) (w 0xe22137c26f0659 0x45c27d428f8202 0xc3e629830e864f 0x297a195c6511181)))))) (q (q (q (q (q (w 0x103c206832d8576 0xd2e0848486865f 0xde6309822f0c3d 0x12321c4c25b0c71) (w 0xa5c47e438d8136 0x1b541c443d19206 0xf9e12d83708713 0x94c5a043fd87f6)) (q (w 0xfec51c8371084e 0xed21ffc363028e 0x30dc05e4415852a 0xce417483bc817b) (w 0xc721b7c36b06de 0xc762fa84d706ca 0x12d474e84dd0475 0x2e2c44f8e290826))) (q (q (w 0xd9636d85cd1b4e 0xfac4c6866b06dd 0x11c49f436f8db6 0x5640168352808f) (w 0x96c14343bd8206 0x96c23a8b368847 0x25d40908bc90c9a 0x10be3518e18884b)) (q (w 0x10e629e84b70899 0xe1c24f86e915fd 0x1d0c22a823114c6 0x2e3431a88d10d9a) (w 0x193436a8b370c16 0x238a220c9750242 0x11045e4444b8266 0x362c1148f488883)))) (q (q (q (w 0x1bfc17142298502 0x1102171c0ff074a 0xb8a212c25b084a 0x16d439944418392) (w 0xb45e7445393f2 0x2e605c80ca88fb 0x49c3b780030449 0xe5c1d187350e62)) (q (w 0x9341a883531df2 0xccc1b4801306d6 0x49e1d38a448197 0x35a126c5dd1261) (w 0x27d202bc0db00ae 0x1f441d40d7811e 0x2fc2b240db9096 0x1b0426343698a9a))) (q (q (w 0x4541b8837707c6 0x6be36a825b035e 0x20ca24fc083070d 0x12e42ac44af8346) (w 0x358c30582fb09d6 0xd4a25cc4710da6 0x357225ec0f3066e 0x285c0cf44c79636)) (q (w 0x24ca26ac395074e 0x18da26bc1071b2e 0x2bba26ec47504ba 0xd6a27dc60b0462) (w 0x15162ec854514a2 0x8a22acc09b1361 0xc7c11f82b50686 0x96c0058281059a))))) (q (q (q (q (w 0x352c12d8a228453 0x1d3c25c455b8276 0xd5a2afc9510abb 0x9b41404573845a) (w 0x30f4005426d8522 0x11e22bbc37106ee 0x8c41404479845e 0x4dc096885b175e)) (q (w 0x4de562895104b6 0x96c48b8e6d05c9 0xcf471a45a992a2 0x2b144a8825b0daa) (w 0x16d6166800a8b5f 0x96c4488137172e 0x16bc2d4890112a2 0x15341af8959158a))) (q (q (w 0xe1c09689c8826f 0x96c09b8083011e 0x4b656289510daa 0x4de17283fb1201) (w 0xdc41bb83e3067a 0x15341af8959122e 0x403a2d4c9510daa 0x2b144a8812d0046)) (q (w 0x4b6325812c8b5f 0x137a2e0c2971265 0x1abc1a2885b046e 0x994152812d129e) (w 0x2b144a881330b52 0xdd41f18136825b 0x1b5448b8133025a 0xd7c4ac8ac512a2)))) (q (q (q (w 0x3132096c5af0a9a 0x3a741f7839f17ea 0x2dba09bc3330db6 0xeb42bc88611e26) (w 0x9ac37982b5072a 0x64c16c832b05be 0x81424c83310672 0xfac4e7840b0ba2)) (q (w 0x224448b80671202 0x2544305860d12a6 0x224c36d80a5158a 0x4b447585c10a3a) (w 0x8162a6835f12b2 0x3b546a281371de9 0x224c102827f07ee 0x245c30685c10a3a))) (q (q (w 0x23ac56286db12a6 0x15341af8959025a 0x329c08a8558826f 0x1e1c3bd82058c96) (w 0x9fc4a986db07ee 0x253c199891709ce 0x15341af8959026e 0x8de562812d11d6)) (q (w 0x19a43318b790621 0x9960c987fb0db6 0x29c213831f0569 0x69442d83e302ea) (w 0xaf432e8af509aa 0xecc11b88610092 0x1bcc5278579072a 0x253c4a9889104ca))))))))) (q (q (q (q (q (q (q (q (w 0xfdc199827f026e 0x139c48081eb0db6 0xd7c4ac8ac5122e 0x8de09688eb0a9a) (w 0x1e9c2ab81230409 0x1e1c3bd82370ba6 0x9fc09b894f12a6 0x139c36d83f70666)) (q (w 0x256409688eb122e 0x816562854d06be 0x174c5fa82bd1899 0x81474e83ef073e) (w 0x1b6c4a989170666 0xd7c4ac812d11d6 0x19a40bd42058a9a 0xa741cd8765151e))) (q (q (w 0xaa211bc6db131a 0x102c4c68a8f04d6 0xaa2132c3eb0db6 0x174c36d840b0c8e) (w 0xe1c0608d1285b3 0x5d415a80a70156 0x2bd40d2819f02ee 0x18c31b40a79122)) (q (w 0x5d40d8838700c2 0x18653a817302ee 0x66c20184cd0249 0xa40628061037a) (w 0x12643b6873703ba 0x29c2bc8a850cd2 0x103c08a812314ea 0xb7c33f8c1306de)))) (q (q (q (w 0xeb44308f1305b2 0x19e411b8265072a 0x2fd42e285d10ba6 0x24041f589cf131a) (w 0x4dc4a7820500ce 0x2b144a8812d11d6 0x5344a989170db6 0xa62a6835f12b2)) (q (w 0xde01c803713bd 0x154a030c39f09e5 0x39f2031c55509b6 0x29e1868bf11d96) (w 0xa02055c25b166d 0x1a0c4e340c18aee 0x1734233412587da 0xad41138290825b))) (q (q (w 0x9202dc25500b6 0x23ba09bc5b30b46 0x68c47341758346 0xa220bbc8fd079e) (w 0x177c012405b80b6 0x1684084419b8dde 0xb720d8c6010bfa 0x77611580a105ae)) (q (w 0x1b1c338822b0c35 0x20c0478386840b 0xb3c16a8290846f 0xa261a2823684cb) (w 0x14541eb82270c75 0xb560148940859f 0xd6216cd0130931 0xdac1c38331045a))))) (q (q (q (q (w 0xb763678115028a 0x17ba19cc70d0fd5 0x243c1a4838b063a 0x28c05b8024863b) (w 0x212a02bc05701b2 0x22c1c340b7895e 0xe475d875c81b3 0xdae29d853d0b0a)) (q (w 0xe2e2268eb90449 0x7fa1cdc10915cd 0x7721ebc06101aa 0x74418e41dd8ce2) (w 0x37a218ec8fd10ba 0x1d3444086110bd2 0x49c5ac80350666 0x123c2d2878487db))) (q (q (w 0x145c04c889b03fa 0x1b041ac41fd8032 0x198430984038c36 0x23dc038886c88cf) (w 0x12be003895912e2 0x642266c6431295 0x9b20c8cac1088a 0x1342034c28100d2)) (q (w 0x190c4a844d18a26 0xc9404c829089ab 0x119e1ca846689b7 0x20fa075c1cb01d5) (w 0x116414644f385aa 0x974238809b071a 0x3fe41b5453b971a 0x3ec087841686d7)))) (q (q (q (w 0x105e26d880e81f7 0x4ae0b4812b046d 0x260211bc10711b5 0x186c30f8661088a) (w 0x154e305822f0c26 0xde22aac33f06b1 0x2a42bf43798c16 0xd8c003858919ce)) (q (w 0x32420740a99842 0x12643db84371d96 0x75c1b180070a02 0x16e43a440c98a0a) (w 0x2401a81130792 0x34c41c340098442 0xbf2046c08d0102 0x1e1a089c39f0dbe))) (q (q (w 0xd1c3f3872d11aa 0x184c1ea827a8793 0xf562f2886884f7 0xcee19d85210d49) (w 0x14f40d485850899 0x1416226853c8a03 0x14862c3860f11b5 0xb1e37b82c70de5)) (q (w 0x350a2abc0671081 0x1c39989f9022e 0x155c481457786c6 0x168631087868aaf) (w 0xc3618683ab0821 0xfa41f283a70a05 0xfa61d3849c8757 0xccc66883391a85)))))) (q (q (q (q (q (w 0x1fc06c433983ae 0x366c145859a80ff 0x3660908a950262 0xce208cc3ad0231) (w 0x75c5798a45072e 0x24c11882908517 0x215417188e08673 0x74408c42e3800e)) (q (w 0x21540e482e28233 0x12765f28aec85c7 0xe421d5c3ab07d1 0x2ea21c8c5d90a52) (w 0x11c42468487097e 0x98405e43e9889e 0x263431840bd98c6 0x1caa227c6570ca6))) (q (q (w 0x4c3a9853f006e 0xccc04e82bd13ca 0x2adc38d44878fce 0x39bc06a448d8e2a) (w 0x3ed40c344bf93ee 0x2c041c341878cde 0xad41a183748a07 0x922cdc0191e56)) (q (w 0x645358f370b56 0x16362c689508b47 0x9a20eec3db03b9 0x9a62ee81e714d6) (w 0xf6e2ee81350a9d 0x153e48085871219 0xc8406945a591fa 0x25ac2c3893681a7)))) (q (q (q (w 0x16ae509883a8b53 0xf4c68b82af0301 0x22c13842af8032 0x640f289d3013e) (w 0x9c60f283fe8117 0x166a1ffc67f0ad9 0x9c40a382cd063e 0xec43c342718dae)) (q (w 0x41463343b1873e 0x16be39781a88adb 0x322465984c7070d 0x131e29486d71602) (w 0x9201dc03b0049 0x19da2d9c56116ba 0x16e619c861d0b8e 0x26aa15ac0190569))) (q (q (w 0x6454845c18032 0xf1e00c83c68b8f 0xf122e5c0191681 0x6459943c58032) (w 0x17c600c87028bbf 0x3d222fec0191701 0x6479546018032 0x183e00c87f08c07)) (q (w 0x204a308c0191ea1 0x640c0461b8032 0x187e00c89b88303 0x8d20fdc01903f5) (w 0x644c942358032 0xdee00c837a8c43 0xfa194c0190651 0x64272403f8032))))) (q (q (q (q (w 0x189e00c88c889cb 0x16a114c0190451 0x16dc13440198032 0xebc1ce8e5e80b7) (w 0x43443a835307ee 0x26c55842698666 0x994115861c8c77 0x18762e0842a8457)) (q (w 0x34c1e38b990569 0x794166861c81a7 0xce40c443c78b8e 0x28441fc831f173e) (w 0x1b5412d860b18de 0x25f417683b48313 0x1aa42a542ed8ba2 0x182c12d863487f3))) (q (q (w 0x18760ea8f208a97 0x1b6c5268adf0de9 0x140e3ac85028c6b 0x171c1e3831f0b95) (w 0xb3616682b4878f 0x2b633786710159 0x13ec0218609032d 0xa240604043834a)) (q (w 0x65e36a825b06ee 0x27ea0c0c5bd0301 0x37142dc41a58136 0x58a118c4590462) (w 0xa260f0812b8256 0x10f20a8c1510bdd 0x966580838704b2 0x6d21bbc57d11a9)))) (q (q (q (w 0x1fe192808b00fe 0x104c1de839308c9 0x173443f8333023e 0x2c0403f82588117) (w 0x24c043838680ff 0x50e0a18386836b 0x4221c9ccc10569 0x18bc48a443d8496)) (q (w 0x2392232c5cd0982 0x124434944c184d6 0xa74127888a8923 0x1e5439583b90ef2) (w 0x1c0df84ef022e 0x127208bc2bf06c6 0xd8c00387871d22 0x24c401a837c853b))) (q (q (w 0xccc4c38a6706a2 0xee615e8e9086fb 0x2a1c22789e31826 0x12760eb8bed07d6) (w 0x26640b78be50ebd 0x3a741f783850b92 0xd41b180070dc6 0xd4407980ff14ce)) (q (w 0x2a2c293416f8666 0x8943b782090d4a 0x19f42e787148413 0x13be36a854a870b) (w 0x25aa1fec14707f9 0x1f442f45278aca 0x1b4c2b8456590da 0x21740f888168ae3))))))) (q (q (q (q (q (q (w 0x26341e7890683e3 0x195c329863112e2 0xa1614288fe8b73 0xff643283fd10a9) (w 0x243a2e3c27111dd 0x1842d045c9868e 0x172e0bb893e8b43 0x18263878e5f06a9)) (q (w 0xb32142c2851299 0xdcc2138343063e 0xe5461442cd87f6 0xbb408e83cc8687) (w 0xf3636d8b170832 0x109e477877d11d9 0x1fba171c2e311c1 0x3a1c05884bb0866))) (q (q (w 0x2dc1e7884a8163 0x18be4bb8386816f 0x14ca212c42511ed 0x124447b853384b6) (w 0x82232dc54d0a4e 0x293408180f30bd6 0xccc36d8a4514ce 0x125c1b0420984fe)) (q (w 0xc421b0c7bf0ad2 0x2412188c7f5193e 0x171e4a288650b8e 0x17ae3298e2912a5) (w 0x36ec003800f11d5 0xe7c0b7465d880a 0x198e1998e70873f 0x1faa0f8c1f109ed)))) (q (q (q (w 0x256227bc33319a2 0x7447b466d913a 0x19be382890c803b 0x6e61d181b91b85) (w 0x23bc4748d6311d9 0x207c6b1881c8ce3 0x68c4b146739032 0x16344324675929e)) (q (w 0xcdc23e458d92d6 0x11f6025835106aa 0x81433ec5c10725 0x215447681e50c16) (w 0xe741a8468391ee 0x32742b74335866a 0x3ac19a81930f16 0x332075c0ff0396))) (q (q (w 0x25021cec68f0d22 0x172c4994285850a 0x203c0c088e68adf 0x96c12b88f710aa) (w 0xfac1dc8a868b97 0x2cf40848c968773 0x13bc4a1894f0d0b 0x26433946898ce2)) (q (w 0x7c449946738d12 0x13ec606838683e3 0x1a3e02f88fe89f7 0x178c2f08a490049) (w 0x30ec6d780588d23 0x1b047728d9c8d4f 0x24640a386371952 0x23d431bc47104b6))))) (q (q (q (q (w 0x52a354c9691296 0x24f2355c5ef0af2 0x189c48746ad82ce 0x11c459f8347036a) (w 0x189e003891f1226 0x169c4118a970215 0x42e6cd85790b7a 0x14fc2c285e90589)) (q (w 0xdc5798bfd0a7a 0x2252162c1070a1a 0x171c2f4c1070396 0x189c0858937058a) (w 0x5d61e781748d5f 0x254432386af1529 0x25ac21a890502ea 0x1edc1fa8a34879f))) (q (q (w 0x24dc1facc011842 0x42e1498a950216 0xcdc25e80e106d5 0xdae0258105179e) (w 0x16340eb810b12d1 0x189c4b583cf0882 0xc9c0c586228217 0x3ac19a89df15e6)) (q (w 0x3ae19980ff0396 0x2bb41208b8d112d 0x366c0a48bc68317 0x21bc1fe85bd0b86) (w 0x36bc08a8d3f0316 0x5263238c6b1876 0x2f2c0c5c0ab11cd 0xc9e32385e901d6)))) (q (q (q (w 0x95c27c85e30cf9 0x358c17d81e5040a 0x217419ac60b171a 0x191c1628bcb11fa) (w 0xf3e2388149064e 0x95c27c84f50d05 0x358c05582fb136e 0x17a6238860b171a)) (q (w 0x96c1148bfb0369 0xf3c2f482db178e 0x189c2388149064e 0x30ec49f41498c8e) (w 0xbec47b84f5058a 0x2f242388d630156 0x52631386470292 0x15b2193c05f11f9))) (q (q (w 0x34fc0ae804b0b12 0x921e7c0ff0396 0x30ec2f185e107d2 0x42c0a4843487d3) (w 0x12741cb816e8293 0x30ec2e286aa82df 0x62e0c58934893b 0xfd6323829307ea)) (q (w 0x41c450836b02b9 0xfd4354436b83ae 0x75c0b7847107d2 0x52608586270292) (w 0x6c2b1858b0f31 0x45434e851b031a 0x2bcc1de853d0a7e 0x41c4c3850d006e)))))) (q (q (q (q (q (w 0x1b4c19986a70ade 0x2cfc25c401b88e2 0x11c40b388eb175e 0xb6c33a8bc6831b) (w 0x23ac38e880087eb 0x358c17d80ab136e 0x15bc08383f50c16 0x189c323801b031a)) (q (w 0x38ea00dc43508e2 0x14f4036851b0946 0x4240838445192e 0x59c59e856f0696) (w 0x6e238801b12b2 0x122412085c51465 0x103a17dc3eb150e 0x1d7418b876f02a6))) (q (q (w 0x12c0828079085e 0xa4c0ab815d0e7e 0x203a03cc3bf020e 0x54e475885503fa) (w 0x54c12d81471951 0x19cc33c848d0b8a 0x62c083807903a6 0x189c2208647031a)) (q (w 0xbec354847105f6 0x42c0a484710036 0xef40ea8fa88037 0x4544508e3b15da) (w 0x146c49c85630676 0x17144a98e8b1876 0x16e4369833308e2 0x19544b2863118a6)))) (q (q (q (w 0x6e313801b0cae 0x184401286b504c5 0x794455854909f6 0x299c42f83950b7a) (w 0x10d4102821701d6 0x182c261874308aa 0x25144a386270c1a 0x10d2075c6c911fe)) (q (w 0x3ae07589430c8e 0x1a3c32381891285 0x10d2085c8ff11d2 0x46c08b83b7058a) (w 0xdf40388ab3037e 0x42c19980eb1262 0x25344a289470c4e 0x31bc27d40eb8036))) (q (q (w 0x191c354410b8c16 0x24c42de810b1286 0x1104474836b10be 0x251c31380eb02de) (w 0x3ae00d894d128a 0x14dc0da81bb034d 0x2062085c5b70d92 0xa04207809903a6)) (q (w 0xee412082171826 0x251c1f58a871566 0x84405c4117877e 0x74c24688190b8a) (w 0x11b433c807905fe 0x152c637894b1422 0x183430584c3166e 0x1b5412d8107128e))))) (q (q (q (q (w 0x24c408b88e9034e 0x189c220885f0216 0xa144a08945128e 0x6e00d894d01d6) (w 0x2d943ac81610211 0x269c2e285650112 0x1a4c08f83c301fe 0x149c32d866d11a2)) (q (w 0xf9a03cc90d0a9a 0x8a41fd80931f86 0x243403c801d0312 0x1aa03cc54d0a4e) (w 0x6d423a84dd0602 0x140c0f382011f86 0x96c2d887591602 0x2fb4220801d0aca))) (q (q (w 0xf432d866d00f2 0x153429388d1004e 0x6e00d836900d7 0x1e64ef82bf1489) (w 0x3fc49b8ac310c9 0xf3c2e34089820e 0x5d44a8837b126e 0x23bc4b58627120a)) (q (w 0x228c2c640b98a9a 0x2dfc05c83a30bb6 0x2e64b5808900f2 0x95c27c84f50725) (w 0x182c5c68d630c66 0x2f2c075c4710da6 0x23f41f985c103ca 0x1e408382fb07d2)))) (q (q (q (w 0x6c05c8471056e 0x11142ba83f48217 0x8840c583cf17c2 0x45e1d78355042e) (w 0x2f1a0a4c3fd10ad 0x23842e081e501d6 0x180c63940eb856e 0x586300837282a7)) (q (w 0x96c1c486c102a5 0x11c415b814901d6 0x189c05c8471022e 0x191c0c540eb8a9a) (w 0x11c40758107064e 0x1eac3e940eb8172 0x12dc2268d210b3a 0x20145f086790e2a))) (q (q (w 0x62c339869f043e 0x17fc1a8835503ae 0x189c22080b90e1a 0xe8c3e082990a9a) (w 0x3d041988152822f 0x41c0c588e70b96 0xe8c22087c1022e 0xa6415b83e901d6)) (q (w 0x2e4238854d0c4e 0x24fa075c10b0036 0x109403c810707d2 0x2e600d80b901d6) (w 0x8fc34384c30049 0x6d41c3828709ba 0x10c57a831f04ae 0x7941e986111156)))))))) (q (q (q (q (q (q (q (w 0x16f415b81b911fe 0x3ae10b8cca8087 0x41c62a80431261 0x149c05f801b00f2) (w 0x6d411440438172 0x23fc0b08189068a 0x1e647486d504b6 0x2c041c3809f01a5)) (q (w 0x85c2ba409f83c6 0x17fc1aa84451286 0x27c498810717c2 0x217c40c809914de) (w 0xa6415b84410f82 0x23a415b80790746 0x2fc3138043017e 0x6e05c85270036))) (q (q (w 0x2e400d806b1299 0x277c13a82188037 0xd8c00389650112 0x1ae1e5801a8087) (w 0x10c035847105f5 0x178c53640438036 0x6ca035cc3b0296 0x305c04640798bc6)) (q (w 0x28c11a81a103f6 0x1e426c80250a26 0xf4c0a383fb14d6 0x24dc1e7886503ca) (w 0x25447f6881f06f6 0x153400d890502ea 0x22402188ef123e 0xcdc0708500813f)))) (q (q (q (w 0x1eb4025812908a6 0x55c0ae89370e6a 0x75c1bd827900ea 0x22404f84410b1a) (w 0x18c400d891f11de 0x9f2044c54d0086 0x34fc035405180a2 0x1502035cc6b022a)) (q (w 0x1ac353409f8c7a 0xf3c326832680d7 0xaba051c5c90a9a 0x11142ba40b98652) (w 0x6b429f88ed042e 0x2e2069c1070b5e 0x34c2bc8a6b09a2 0x41c7f6880f17e6))) (q (q (w 0x2e6470885511ce 0x33c27c85e30381 0x23439e40d39ac6 0x14ba046c0251942) (w 0xa94050808d0986 0x215c0a38a6b1812 0x23f40838fed1022 0x23605180b90d36)) (q (w 0x200425684c31721 0x41c47088eb0e3a 0x116425484de8143 0x13ac27a8141070e) (w 0x1b1c6b180cf18de 0x68c325894f0c16 0x5fc48040a388e2 0x2342b780a10146))))) (q (q (q (q (w 0x75c24e406b80d6 0x1104310809e811b 0x1b24046891711d6 0x1534318852902ce) (w 0x17bc2828e46811b 0x1b8438885f3171e 0x9dc1038e5d0d4a 0xcdc25e80e10352)) (q (w 0x55c0ae804b083e 0x1eb418380750882 0x1d60eb82790fae 0x18c403a81071b59) (w 0x1ac04685c90a9a 0x27e02180890036 0x83a050c54d03e1 0x28e4ab88250b6e))) (q (q (w 0x11045748b830c9a 0x2342e4854d0c62 0x56c028841e8173 0x1dc0e983131542) (w 0x2e408380f30142 0x2342e48441013e 0x18c400d808900d6 0x21b2021c0430a9a)) (q (w 0x17841c3845d1a7e 0x32cc08a813f12b2 0x31ac0b38c3b083a 0x258a028c6d30a52) (w 0x2acc3ee8219030a 0x24b4028893f020e 0x1a6c00d406b92e2 0xe1a03bc043121a)))) (q (q (q (w 0x145c59f82e714de 0x1d45748959104e 0x14449f810700ee 0x25ac238806b11ee) (w 0x6c021892d12e2 0x2fc493801a8087 0x6a021c0430a4e 0x10d200dc04314ca)) (q (w 0xdec42a40438c86 0x10d4321801a80a3 0x45406384e280d7 0x1b5c2948d3f0296) (w 0x1de13888e680eb 0x13da044c03d0c61 0x2a340dc840d072e 0xd8c003844f07d6))) (q (q (w 0x15340eb808d95e6 0xe1c64488ec813f 0x16f42e189771b36 0x110431f852900a2) (w 0x170c31740a1813e 0x1c03a8c8900a2 0x27c04485290142 0x24f2028c01b00d6)) (q (w 0x1442e4864306d6 0x6c035809f0a9a 0x75c11e808c80a3 0x23603e84cc80eb) (w 0x27e2e4836b1261 0x173461c82d302a1 0x1724220809f01c6 0x1ac03a81d7011a)))))) (q (q (q (q (q (w 0x1d404480510036 0x198a028c06b0036 0xd8c00383a3072e 0x198a035c33319a2) (w 0x103453382b907ca 0x75c145806b0822 0xccc6688363000e 0x1d601e894680d7)) (q (w 0x14602886450035 0x41c2178f8d1591 0x114c07084388113 0x1dbc3ba87270f5a) (w 0x253a044c1070112 0x1ab4634409f89ae 0x6c32180510c4a 0x41402580888143))) (q (q (w 0x226083815702ba 0x2240e980a310d5 0x1534050844f0882 0x190c31f80510086) (w 0x23644a540a18036 0x28600d86430142 0x28e4898167121d 0x9e0138347122e)) (q (w 0x14401386450141 0x189409040278036 0x66a00dc0270036 0x15a013c1b1105a) (w 0x14660c83870102 0x15e43283e910bd 0x2864b283e9128d 0x16845f2804d15d9)))) (q (q (q (w 0x29141d88061053a 0x36403c881e8173 0x332c5398c6b07c6 0x3a440e281d5022a) (w 0x457983bd0446 0x189c37580a10172 0xfdc199829500c2 0x277c10b801b0db6)) (q (w 0x194411b893880f3 0x24dc0698046817f 0x29cc16283e31796 0x3a4408a81c50c9e) (w 0x41de8af30446 0x2fc1d880b90f9e 0xccc52283f700f2 0x18431386db0dd6))) (q (q (w 0x23fa03cc01b052a 0x1c7c02b83e9078e 0x171c2f386eb018f 0x36600d813100f2) (w 0x24c2070c14910bd 0x2a6203bc8fd00ee 0xe4534816b0b9e 0x147c29f85210c92)) (q (w 0x234c2c382370472 0x18c406c80e100ee 0x1b6c098829500f2 0x309c10440798036) (w 0x1bac38f842d072a 0x1a4418c40d98bce 0x206419280d88217 0xaf41f1861d11fe))))) (q (q (q (q (w 0x2bb4026815b038a 0x15c21a810b0236 0x9fc09880a1053a 0x40c36d83f7073e) (w 0x15e00d8079020e 0x36430283610d49 0x134192863902b6 0xf8c57688170482)) (q (w 0xaf408d861d0fe6 0x1e1c369847103ca 0x24c414e87830546 0x2fc1f9893711fa) (w 0x9fc1cf83f700ae 0x41c00d86db0666 0x15e03c80f30206 0x1dc050c0c70b8d))) (q (q (w 0x1e4083805701c2 0x6c09885e70dd6 0x1e6030841480af 0x1eec6138da11cf5) (w 0xe141e6830f076a 0x1b6c25a8d39162e 0x17344be80790206 0x31e2f385eb113e)) (q (w 0x17343d38dfd1871 0x5ec1bb823a81b3 0x12d403c80c701b2 0x173444f8e2912fa) (w 0x15c69c85eb0922 0x15e00d86db0bce 0x36ec0078d390c4d 0x15e00d8057080a)))) (q (q (q (w 0x55a063c1b5050d 0x10c02b40f397ca 0x17242638912822f 0x179c32e800f10b2) (w 0x4c62028dbb0262 0x45c2028dbb00d6 0x2932035c0570036 0x1cb424c83b10afa)) (q (w 0x22c03c81030f8a 0x3c43f897d096a 0x1a042f5889f0b9a 0x179c36d812d1a72) (w 0x45e1858de28117 0x6c02b808b00d5 0xecc35c847c80af 0x1b6c1fb80b880d7))) (q (q (w 0x6ec4a140b9852a 0x4b62e380a118d6 0x1ac05c80e100ee 0x189c37586470112) (w 0x5740368157022a 0x4b2035c5790036 0x1bc435080770c2e 0x2d241aa835301c2)) (q (w 0x2bcc082802d005e 0x454375857900d6 0x6c0ae806d02ae 0x1dc63580ea80d7) (w 0x2f3c07085c7097a 0x3ae08a86270172 0x23fc474807f1031 0x3842e3807718d6))))))) (q (q (q (q (w 0x2240758af300e6 0x1ac5268c350766 0x55c0ae81150096 0x187a025c6270036) (w 0x12c21a406b8992 0x251466b89368097 0x1a2c339867112a2 0x1e43dc82df09a6)) (q (w 0x19942c189c7137a 0x71c5278a4d0d1a 0x2c9c1d986470d72 0xe74542407f8c4e) (w 0x125c2b389bd1d5a 0x77c53987bf0ad2 0x1dac3bd824f0d4a 0xb401982070e8e))) (q (q (w 0x1e1c15180030002 0x2e411181930f16 0x1b6c19989df07ee 0x23a2019c061052a) (w 0x59c3ac88ff04b2 0x14d401980e10142 0x12c03f86270dd6 0x218a044c01b00ae)) (q (w 0x286432885f01a6 0x7040b982f9018d 0xf8c18280a1037a 0x29cc34c85c5018a) (w 0x134c2eb8a9903be 0x93c08a83ff0de2 0x14f46e9876b0ef6 0x1e1c00083bd0a7e)))) (q (q (w 0xcc11182170f16 0x277c1fb80b9006e 0x1b6c3138333148a 0x1fc0e28061052a) (w 0x33415582388067 0x34842ea85d70d32 0x3df40ef89bd05d6 0x1f7c3b48c370cfe)) (w 0x1d6c3aa87710f06 0x4140ac81290ea6 0x1b6c0018001076e 0xc061052a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,766332336755192746056428975441016296545411064070651674629),(2,1139537705760907317),(3,1491011),(4,1182078347511034099534585553670544055584620565),(5,96768164429864),(6,1139528367697166352),(7,37782843009586240235675673),(8,441397847553171511),(9,3173222820734921252885),(10,100609676443681),(11,127008694263955),(12,6862981519123384008744),(13,83571205644313),(14,117659959001142),(15,170161456337580558466008478801594526564384),(16,117112150016204),(17,127008962437172),(18,14631420108),(19,140752589594784),(20,123155570753623),(21,17593863946245),(24,377482864082491331404900584657306482925553001512281084821499688402950),(25,11419241678048069207422217691688663315741673725972),(29,1108003719659225238),(30,8322375767),(31,1099002018432000153),(32,1008889889078911009),(33,843840),(34,1139516821147459636),(35,9298122900023741440025),(37,25257482107897150942998517368093876244),(39,15100207189),(40,65894131807253459079676049),(41,3136266277794537988117),(42,8449622217735689380000),(43,684600473231360025),(44,122609976574048),(45,139103322169501),(46,125909182619700),(47,1581168),(48,68723436593172),(49,47834259382294),(51,12953264180),(52,8486398590298805567528),(53,8523409194030393385158),(56,32040113270980228684161049),(58,14362312811),(59,64078861104570242796273704),(60,309517048717031854299628814356),(61,1008892088639037473),(62,16980287575),(63,11419241678048069207422217691614817788803120570388),(65,84121834545192),(67,9195020328),(68,289945834240734243604129124803567744655380),(69,4612149942521159917593),(70,139102583955559),(71,84121834528808),(73,9195003944),(74,14429716633),(76,9731907624),(77,10268778536),(78,548888),(79,67707778448783671742898197),(81,123700830175299),(82,67076048461901),(83,122105418783585388707782694),(84,2292174757820739180954049361215517),(85,1040457421293019176),(86,9335119980312466137220),(87,139094059835417),(88,170159794599751825648347211022227426451477),(89,508962289740341333),(90,122060220711059),(91,1013416029232005144),(94,1393962651314563480906905926676423795336871968),(95,7821982496036653277209),(96,9076622334266440745000),(100,17614238560736589261707130940143378449),(101,1182079708474388898155156444470049482010329112),(103,127008962699470),(106,33853944789819433645621292),(107,1013416029299187752),(108,4612122915425300455445),(109,684615318920396824),(110,15100747912),(111,77380587633871626777886892),(112,47151870488106330512228380),(113,8322211925),(114,1581209),(115,1099005318040944749),(116,1013427578130858008),(118,5071211541165059901782640269942837),(119,61578758774869),(120,106113879220276),(121,119988322814685248619708420),(123,37782510923150869070675997),(124,262473817284528615862038634516),(125,32946918316157291955658758),(126,2150098845719558013830939430526982),(132,15101280465),(133,14430150813),(136,1013427578131193942),(137,563003285439995957),(139,68725651185709),(140,563003284164976669),(144,16913318012),(146,68726389481519),(147,562985691240636436),(149,10738671656),(151,125357279076404),(152,37782510918652767068659737),(155,139103322218702),(161,100615448576132),(165,139102986625237),(170,391835709717291015),(179,15101255893),(181,4132561619850535206916),(184,932341890627543176),(186,1139537164663005286),(187,1139534415010627648),(188,126459139588160),(189,277332120254960645426268094510),(192,1139527815391322257),(195,9335151505514958528700),(196,1040457420957474856),(197,69823288393999795127500840),(199,563006584579088469),(200,8449347444823514849340),(201,1842030525603495980),(202,125356539822121),(203,1040432129505411112),(204,436884902009823257),(210,123707340300328),(211,15302574166),(213,125357211394112),(214,414377898519330841),(215,1040432125545472040),(218,9799016488),(219,35738087759892),(220,35737819324461),(221,1031448024491663496),(225,14905478176593689411616),(230,37783101327077308130410554),(231,508960090381066257),(237,14430150806),(238,9335083920729994043432),(244,88520953921552),(250,1040384846075510839),(255,563009331411722260),(256,123709823770784),(258,1139536614974136360),(261,1139528367697559616),(262,5839020087),(263,123709823836305),(265,1013431975707672733),(266,85232664893616318113349650),(268,262463237633904821090837110809),(269,1098981124422737972),(274,10773348923201055662084),(275,95118829191208),(276,69823878667337788918505512),(277,1031432078418313256),(278,90718635196456),(279,125905154768936),(280,9298190461168467877928),(281,3911146640624740147221),(289,65965089389670053909351535265074847765),(290,1035951623716372582),(292,17613569171887772042394912835011551239),(293,1126023616599310493),(294,1013432525932642388),(295,10847144907794660253702),(296,702645112270397461),(297,100617059360808),(298,96218475716648),(299,127005338427432),(300,7859182270744202608680),(301,127005875298344),(302,127004801294376),(303,309518863839930868903740555308),(304,37782843009592837372649489),(306,130303738839080),(307,423386197419933721),(308,2474716445160113976925222510764036),(309,68723839303727),(310,8486322019207656554536),(311,864788446912544809),(316,14905446628855503986720),(317,1031422182813835316),(319,68723168157741),(320,91270472073256),(321,30831076779902308186267652),(323,792724804889280552),(324,10537345064),(326,8523364120095464931460),(327,3911164660520807800857),(328,96768030212136),(330,68723033874452),(331,15369674905),(333,1884201),(334,144296672407940112621933042039261132537860),(335,152464114477142015958780054190553467142176),(336,15101239501),(337,1806001728584532012),(339,7382458423),(340,33854018585804027250196524),(342,8322416727),(344,391835709247488007),(345,25388807397082652425232390),(346,12483674284),(350,34088551882759),(352,126454307004444),(353,1135024766794563636),(355,68727664771117),(356,47834460495901),(358,74356059196289492532330536),(359,1139511322648936488),(360,170159960956082823346942273597896275738670),(362,123159664861280),(363,97318390079528),(364,2292174755704676234238833057022001),(365,15302393920),(366,4949440314333206776565684232421416),(369,58035154658964850273067033),(370,4612145421877625995317),(374,309517049713264126168895242284),(376,30240126918697),(379,1107986125392363572),(381,8523364144829711179829),(382,563017030140862524),(385,9335178527112722612397),(388,138546787024920),(390,562985690569449504),(391,309513422898871268334912380972),(392,8032136294269481239043923753140290),(396,122060220833949),(398,7822284264151601389652),(399,106114751782952),(400,97318524297256),(401,292764215503224854),(402,106114751537192),(403,116555749425216),(405,20771662158012111048373215666358403116),(406,17613609744134922034277388468646780950),(407,262463238002880242657853120534),(410,76473081517829874234138664),(412,125905893629992),(414,12282388532),(415,12550823988),(416,12013690932),(417,9298185950425571532884),(420,954848891298914397),(422,134151425646644),(427,12617809972),(428,1098981675118133300),(429,134153036513332),(430,134152365310004),(431,139103255052384),(434,2535578531065556520650690733203481),(435,1040445876286324871),(438,238718270792998917),(439,37783064393052364340650006),(440,104465886920854),(444,1040457421157728296),(447,262471096758663081733174534164),(449,139103523487844),(450,67077793390671),(451,9798992004),(453,30225949706237499448532996),(454,108864805740584),(455,1139540463600836772),(456,118211795853364),(461,1013430877068910752),(463,4612122900030527283225),(464,309518561313305554164122075180),(469,37782842865465004040462361),(476,2150187977402275921291882105503784),(477,307041168527758110209454997532),(480,5756068777312087449624),(481,1040383196808011798),(482,139100905914420),(483,140750441652264),(484,2535563671553217339956758638018564),(485,524329),(488,864775247806234688),(490,8449478066807713439796),(491,2535578529251208416403032958664724),(492,139100905775156),(493,8302025743295558426777),(494,15301738599),(495,1139533865390080096),(499,1040435979809374248),(500,15503909077),(502,1393940871249055980724450162395316547330736152),(505,954848893110493205),(507,67073900716079),(508,16846127317),(511,2535581008456939921866618655162412),(513,9003074083389019815988),(515,1139536064413335652),(516,127005875388591),(517,563017027993190445),(521,436896997308817433),(523,7121262957747646038032),(524,6107619350),(525,309517050119137546082376630348),(526,127008023134343),(528,7821982483390122090521),(529,8523220017553651859496),(530,1135034108012314664),(531,71334482489983820557484086),(532,1139528367697264668),(536,563000535318700052),(537,8214613602077204696530230297436181),(538,917568),(539,123615801299356177861386248),(541,563003285440045109),(542,1126023615995322525),(543,1040449725718012039),(544,3911007016939516305433),(545,9298258017367942111428),(547,563003286043729937),(548,12885426217),(549,12282175621),(551,7181353025),(557,1581159),(560,1026937276561686660),(561,55011880739619910873260086),(562,3800466176180469571606),(563,1031414481936687156),(564,1468229558850871302),(565,14430101657),(567,53332153114644),(569,9445872500154033217681),(571,7821982493836757704759),(572,125906362728488),(573,562985691509088288),(575,15436611648),(577,25995041360971273785868312),(578,1013427578131185728),(579,27808467073957205939494936),(585,76171329655755785862004892),(586,562979093835128857),(589,1008927826794635420),(591,689131016531509288),(592,51682885427219),(594,1031441968183803928),(595,10738671748),(597,436884901674221593),(599,76170591596807562296205337),(600,122106120016593409467228223),(601,508963389251969046),(602,563017030140936269),(604,127008962699410),(607,20771459333908819869865572055300554793),(608,20771337532985030035273861553694343174),(609,139103724937421),(610,720660062146691158),(611,118211795673245),(612,123709689479301),(614,14362140758),(615,125908376911924),(616,14631444625),(618,126458870505568),(620,139103053660317),(621,106113879121960),(623,1099005318040682629),(625,139103053717710),(626,118210855846020),(627,4612145421877625937973),(628,1581157),(630,1035945576334688389),(631,1071983720276615208),(633,123159664394264),(637,8523427207329055031336),(639,30226355516597670351446041),(644,277330608654923736974124138512),(647,14905532219789083598901),(648,9298113876332685008950),(650,16980549684),(652,1008928926104912016),(659,126458199507046),(661,1135023664799686749),(662,7822239228153448603702),(664,963886880704430134),(665,1040432125746798632),(669,1040457422433624104),(673,14227923028),(674,7859258829186941272116),(679,9298167925025503092800),(681,69823915254531130474790952),(682,1098981675722113076),(683,1026875694917255192),(684,689133212802744360),(685,1040449723704746024),(686,127008962699417),(687,8449617710283274109024),(688,123709488226454),(690,963887428715642908),(693,1040379346839592985),(696,135804115271734),(697,103363018915880),(698,1139537714687279268),(699,1002760751408522934170427637764),(703,18777495598732707710884520402922766365),(710,1035896090862026780),(713,53332153114692),(717,1107986125325435030),(719,14161313844),(720,170158797070188605132299327490936994332676),(721,9335083943819738267793),(722,9298167936027263213632),(724,9298194957618987671645),(725,9298113859840010592280),(729,1108009217821343894),(730,869289846979493928),(739,69516998150976970244292636),(740,14227628085),(748,16443416628),(751,824242854582878340),(754,106115556941876),(757,123153691795543),(760,959364588843016244),(763,1040379347040919577),(764,125358687789142),(766,119861197504711),(769,12819292332),(772,144296340648578605091952771336820838531076),(775,95668518756404),(777,16443547700),(781,9445872497402972569652),(782,436862909226819591),(787,459414445488513064),(789,139100503121972),(790,139101174472756),(792,7181353014),(793,1108012517094441158),(794,2535563672762327766641307019608092),(795,127008022913064),(797,118210453250088),(800,1108019661033881652),(812,876585),(814,67706561076247755233861657),(815,7084401000295847854108),(821,563017030409134125),(823,963875881695739968),(827,138554371571884),(832,67077122302031),(834,127008694263944),(836,4827785455074488859687622956990504),(837,16040706222),(841,30830818381368988665061396),(842,117112082825268),(843,1153060604707446836),(845,1581097),(854,123709487448148),(869,124807187562548),(871,118208037281844),(872,134698496589876),(876,3006759),(892,118210453495860),(893,9445872497403912028212),(907,309517049897745089800708833342),(913,68726255427661),(916,869298094457880736),(918,1787965337157812228),(920,1751958533056086060),(921,1823994134176776196),(924,9445687834968802623504),(925,19948751844240868136501252),(928,8264843990133075779605),(929,127008962683044),(933,508942495711961105),(935,127008022667411),(940,123709353599109),(945,3318043),(947,382836208453361669),(953,3252517),(957,3252519),(958,1062976521022120100),(959,9003038026552105418804),(960,824242854582845526),(961,1769972931565568044),(963,1783483730447679532),(965,1819512527466643500),(966,118211795263540),(976,46733271146501),(980,56628540227631),(984,3252551),(985,3318087),(988,262472306053458114634320543810),(989,14610298737421724516418),(995,515041091276020755919761637440),(997,15436906537),(1003,3318109),(1005,3800421126440300519446),(1008,2150173131189781296628164591108116),(1011,50583239565331),(1026,414377898989232148),(1027,139098758209588),(1029,125909249073204),(1045,62128917176382),(1051,123314344747336099095494722),(1062,3763487110844574400551),(1065,117110606028852),(1075,76170222797034074375888946),(1076,1031427677754368052),(1079,968379483134885942),(1081,968374536339898420),(1088,1906761929699564254969570930106372),(1091,47833453633555),(1093,33539064520742),(1097,68725315878991),(1103,68725987008559),(1127,87971199115396),(1128,138552828133500),(1132,16979460183),(1162,423386197419933718),(1168,15436283928),(1169,126458065199188),(1171,14362001449),(1175,47832447107091),(1188,1139514613868953628),(1203,436884901674164241),(1207,3579060210200840708116),(1212,15436529718),(1214,8389378110),(1215,51682885672982),(1219,382838957366747161),(1221,423386197420032007),(1223,67077793439806),(1228,34088551882774),(1229,563003285574426644),(1231,84122774044758),(1238,106113140965512),(1239,51682885673030),(1241,7932847631706153353351),(1246,8389509214),(1251,8389509182),(1254,14899929223),(1256,68725785501751),(1258,1013415480079679516),(1263,30240126828564),(1265,35737819283488),(1270,10738671632),(1274,123708011389064),(1276,14942245541958624911366),(1278,139102516822173),(1279,13758939272),(1283,15302066200),(1290,7822144650911939199040),(1294,1031448024155627655),(1296,6510305342),(1303,126458064961577),(1304,262471096758649569834780794900),(1312,563017030140600349),(1314,32989040254996),(1318,8389361724),(1319,8389492796),(1322,35737819299878),(1323,125909249728676),(1325,125908041703560),(1327,2150098845719594947859730302967830),(1329,9298258017367942070468),(1330,16912449577),(1331,32989040255012),(1333,139102919516317),(1336,4058720596511609569328),(1338,67102467358087024095707278),(1346,8389492828),(1347,35737819324454),(1354,1884388),(1356,62128715882575),(1357,414377898519330836),(1369,382836208453320729),(1372,563009333223923732),(1383,1139536614974136484),(1386,436895898602283028),(1388,53332153114694),(1392,122060220457095),(1394,247720521641435143),(1398,30240126844950),(1402,990895282853224595),(1408,117110270566547),(1411,8523260544995784310824),(1414,129757741752484),(1419,563017031214342189),(1426,562985690770677785),(1427,68725181423645),(1429,6715317487940734992405),(1438,127008694296791),(1442,16040648878),(1444,562979092895604761),(1452,562985691240636452),(1454,1108009218089869462),(1457,436900846203306001),(1459,3763487110841554223108),(1465,1035945576267300947),(1467,118211258417287),(1468,262472003526792244406432153644),(1474,32038858784290777862602780),(1475,124809335447748),(1477,68725987008574),(1478,127008962699430),(1479,53332622811168),(1480,1867817),(1493,1071978770998018193),(1495,15302656096),(1501,563001636575420442),(1503,84122774044726),(1507,15302311990),(1509,15302557780),(1518,436895897662758937),(1520,382843355748802580),(1522,14647012062339038109700),(1523,123314603042287727034376258),(1525,118209446625427),(1526,391848905400557593),(1528,14905446628855839596585),(1531,34088551653395),(1535,53332421115933),(1536,53332421550112),(1540,88514981232656),(1543,168797668150216573936684183442075429158916),(1545,3691388975),(1546,1040453574143393942),(1552,508960089911697440),(1553,563003285440167968),(1555,68727060865084),(1557,8389484636),(1558,14430101639),(1562,68727060865116),(1564,53332153065504),(1569,68725651284027),(1570,382828510462550021),(1572,125358553489492),(1577,876638),(1578,7895909108658213396501),(1579,6308765755),(1581,130857387704535),(1584,67076719501344),(1585,68723839295520),(1588,15436873824),(1589,127008023158934),(1594,67076719501374),(1596,563012082741026871),(1598,508960088569397265),(1605,959381083598143624),(1606,126459139506230),(1613,563017030140698653),(1614,14942340134597927993410),(1615,14610298741271156064322),(1617,436895898266763281),(1618,563003286043754525),(1631,16040706225),(1633,16040730798),(1634,15033098307),(1637,7896165820435117408342),(1646,454914145603756037),(1647,563017030878896181),(1655,1310873),(1681,9335047910074916995096),(1683,563003286044024861),(1684,15301746755),(1694,436884901674262557),(1699,67074706038837),(1704,292768064666312729),(1706,127008023093384),(1710,14765695109),(1713,130857387729111),(1718,10738671639),(1722,382841706145816605),(1739,15369691349),(1743,68727060881470),(1747,563003285574262839),(1749,563003286044188704),(1750,14227767337),(1751,139102651064525),(1755,15369732309),(1757,105561505751093),(1774,104465886920857),(1776,68725986730013),(1781,391858251249369095),(1789,13503521126143398363185),(1791,391847256133115929),(1792,436896998315450393),(1806,45634095079462),(1811,563012082741289047),(1812,68726859505751),(1822,100616052613256),(1824,309519165997544756919495245870),(1838,436884902143983641),(1864,262474118076930293647676858374),(1866,16912310364),(1870,6308716599),(1877,125354795393052),(1888,98530332310453589293457414),(1898,391858251249393671),(1901,106113677393948),(1910,6715299436706505596949),(1929,88520954478620),(1943,9335047910077265846336),(1947,1139536613564719249),(1979,1008906931979452512),(1980,15089819494548301324294),(1985,14905532223640260059189),(2006,8264843975289668870229),(2019,508960090381033489),(2031,292749920375586836),(2039,423386199433338905),(2040,702645111263600673),(2051,10200883224),(2075,15033172009),(2078,12214255657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690333 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8422285910a7d 0x1a2c66184d30916 0x26f403c82df168a 0x189c3448679138e) (w 0xb7c06181c08007 0xf8c03c85c509a6 0x16444e389bd0f72 0x18414a858107fe)) (q (w 0x191c00180870132 0xe2a01bc5c70c4e 0x2a140d6853f0cca 0x1b40ac8115006e) (w 0x1dc00086470006 0x22401980e10b8e 0x15c00d829500fe 0x621a804b038a))) (q (q (w 0x251449b85dd0631 0x5c25c400390ca 0x25041f48932802f 0x934035403392a2) (w 0xde0b38b3d08e2 0xfe4010824b0049 0x862d882a10402 0x217c498804b83ce)) (q (w 0x15c0198003006e 0x6000810701fe 0x2001c75904b1 0x3dda000c4350c86) (w 0xf9c0c482290126 0x254448088eb07f6 0x2c341f3895a806f 0xf9c2984077884e)))) (q (q (q (w 0x56408a8077126e 0xf8c3b98225005a 0x85c36d832b0f76 0x1df4694402d8cc2) (w 0x224c016891f0b92 0x1a8c10b85970cc2 0x2d245268a4f184e 0xbb42a683b3092a)) (q (w 0x13c14a80610d26 0x23bc001886480ef 0x1994449802c80f3 0xd441aa8a4f0d46) (w 0x18414a86930a9a 0x96c36a82cc805b 0x2bd40da81ba80ff 0x1fc42a88ed0b62))) (q (q (w 0x3b6c027802d072a 0x14c2044c69300f2 0x2241ca893700fe 0xbb42a68647005a) (w 0x13c14a80610d26 0x1722016c0771db6 0xb400388590006 0x1c84013400380ee)) (q (w 0xc4ea8485005b 0x1534375803700ee 0x13ea001c4350d26 0x39045d78a850af2) (w 0x106414e85d30092 0x47c1fb83ef0506 0x245c01b89331bfe 0xc081810712a2))))) (q (q (q (q (w 0x218a01bc6db162e 0x1542fd83f9087a 0x146c54281c50af2 0x37ac720864702b6) (w 0xa742e285d3009a 0x11c141841915da 0x37fc08f83f707de 0x15343758333041a)) (q (w 0x6d2024c6db162e 0xf9c0c48229027a 0x8442a804d87f6 0x9a010cedb00f2) (w 0x86010872113aa 0x79c03f81890685 0xfcc49b88fd0a62 0x1bac01b80490042))) (q (q (w 0x3fc08181070a9a 0x6c02b80010006 0x2592000c043086a 0x15e41cd8b3d0c86) (w 0x24e421a81071572 0x7cc328894702ce 0x191c4ae4003920e 0x10d42bc85c500aa)) (q (w 0x13c49c8c2b18a6 0x241c4a981f30006 0x602b801b0002 0x10642a8811d08d1) (w 0xe24b85d10a46 0x166408387a10c11 0x19943d987d70006 0x293c7c18b1709fe)))) (q (q (q (w 0x1b6c1358a4d184e 0x190c2028dbb074e 0xb9421984b08043 0x36dc025885910c6) (w 0x15e436d84051b76 0xe9c5268a4f0976 0x84027893d004f 0x1f640018598806f)) (q (w 0x6dc14a81930f6a 0x10146dd804f006e 0x293452784bb04d6 0x1b42114037874e) (w 0xc1448f821702ba 0x11045a481c905c6 0xdc0c180ff164a 0x10146dd8bed12ae))) (q (q (w 0x6c02b80010042 0x36dc0258eaa806f 0x293449e80438af2 0x8407f804f074e) (w 0xa5431f80d48093 0x293c25d8125036e 0x255a030c3a7149a 0xdc01080610092)) (q (w 0x8600d800100ae 0xde0b3804b18a9 0x79c0a382130b65 0x24c412688e70dae) (w 0xdc024c42110ba 0x4010810701fe 0x18fc01940378036 0x41c01b8941013e)))))) (q (q (q (q (q (w 0xb2019c02100ae 0xde0b3885f03ce 0xd5430a826b0c11 0xa5431881ff17c2) (w 0x1861d389870f42 0x101437580370091 0x18c4220403780c2 0x28c01b83a7148a)) (q (w 0x4019802100c2 0x131c47540378036 0x24cc2208861024e 0xdc4a989171282) (w 0x6c000805700c2 0x249a000c0330042 0x1102010c00102ce 0x291459386310146))) (q (q (w 0xf5a019c3a701fe 0xd54135821d0c9a 0x41c2188591052a 0xcc0248037874e) (w 0x44447f40338796 0x401080328093 0x9cc10c40218036 0xbc455980338b42)) (q (w 0x15e08382950ece 0x250422084c710c1 0xeac32e8131122e 0x1863268435089e) (w 0x1b6c6a3803313bd 0xccc1b6827f05e2 0x193401b84348067 0x10d201bc0611266)))) (q (q (q (w 0x193431885c9001e 0x6c0008061006e 0x15c499400f8042 0xca01bc5c912a6) (w 0xe7c05f87870486 0x1724178827f006e 0x840008061001e 0xe9c260400f8036)) (q (w 0xce14a83d68043 0x12ec0198043004d 0x293466f826b0882 0x1b6c3258435074e) (w 0x24a2013c64d0bce 0x2e42013c0270c9a 0x7cc2bc85c500aa 0x9c6dd8c2b18a6))) (q (q (w 0xac414a8020804f 0x106444986348043 0x9e425f814f0d46 0x12ec01084330162) (w 0x293466f826b0882 0x179c36d8327074e 0xce02789390b92 0xde2e98a991125)) (q (w 0x6c013864d0065 0x10d2013c00f0002 0xa010c5eb0042 0x12d4188817b0f62) (w 0x38a42e6808b01b2 0x844ab86db113e 0x9c662864d0bd6 0x6000801b001e))))) (q (q (q (q (w 0x2012001c4d100a1 0x3e41d83f30b12 0x281a00dc0011091 0x4010c921002e) (w 0x40078828804f 0xce1f48920801f 0xe1a021c001107a 0x17f42f18c2d016a)) (q (w 0x151c2d384e308ae 0x14636485290296 0x9c41f8033001d 0x9a2007c001107a) (w 0x7bc39488330c8e 0x1a7401c8803064a 0x2a6c56a853f039e 0x10c41d83f30b12))) (q (q (w 0xe9441a80b7107e 0x211400783950766 0x3e00088290036 0x177459e847100d5) (w 0x4010883c804f 0x20f431b89208043 0x5b45dd40338002 0x1e2c7208761193a)) (q (w 0xe143f382a30cca 0x44c13f8a8507ee 0x211404e86db0b0e 0xcd450340398002) (w 0x212c23882fb106a 0x20ec01988330072 0x60c010883f0216 0x441e801b001e)))) (q (q (q (w 0x348c0c38024801f 0x3c490401b8d8e 0x63c071400f8002 0x298c2d68db68043) (w 0x1f430584550d9a 0x4007854d01d2 0x20fc4908001140e 0x21c1b340338002)) (q (w 0x298c22184cb09f6 0x182c22a86cd0c32 0x10e0008a070dd6 0xb2401c85331dd9) (w 0x2124021883b1336 0xe600780330002 0xcc01c8e271085 0xce000800f1092))) (q (q (w 0xcc01cc0e301b5 0x401a007c001001e 0x1e02000c00f0002 0x1b5404d80c10896) (w 0x156c4a5400f84b6 0x250a019c9690002 0x191c0008a950ab6 0x26c65f800a8087)) (q (w 0x13bc055805589e2 0x296a02bc00104b6 0x26c5ae85b30212 0x25444a2813b0dae) (w 0x4019804300ae 0x59c26484608067 0x252c4ab8471167a 0x139a021c0010136))))))) (q (q (q (q (q (q (w 0x402bc14d013a 0x10e021896880c3 0x10c000853b1295 0x26c342404392d2) (w 0x191c0008baf1286 0xa5c02b804880d7 0x3b40cf40578002 0x123a036c0250dca)) (q (w 0x11ca03bc46d0a16 0x137c05684810e02 0x67c0ce8575071e 0x7e43638a67042e) (w 0x1b203cc5b70002 0x18cc0768079072a 0x1b1c14b88e90c16 0x1b942db800103f2))) (q (q (w 0x92a036c4c3004a 0x94372806d0d6a 0x130c6ba885f00ee 0x24c40248057129a) (w 0xb5447482970136 0x10c03580010066 0x4021806b0a76 0x35d4030858c80af)) (q (w 0xa5c49b803311de 0x10c323895b0002 0x27d423f403380ae 0x15c4a8809b0066) (w 0x96c6ee40338002 0x139c17288e907c6 0x2514000814d013a 0x15e09981968087)))) (q (q (q (w 0x40f684050059 0xa403e8435005b 0x13c49e80010066 0x18601980010052) (w 0x1f4000802d0051 0x233c2ac402d8066 0x7b40d580d700d7 0xb400080330052)) (q (w 0xa40278bcb00c2 0xa5c016c0330002 0x15427740618002 0x4298818b04b6) (w 0xb9446840558c1a 0x53404e83eb000a 0x13c016806100aa 0xcc2a680010052))) (q (q (w 0x26c118806a800b 0x140bb8a1500ab 0xa4027802d00c2 0x129a002c0330002) (w 0x914276800103da 0xcc014854d000a 0x23a2002c0010136 0xa32007c001001e)) (q (w 0x11c421f838d08ae 0x400780298136 0x7845df8162801f 0x37842bc88551aba) (w 0x14cc00e83a7149a 0x14000800f0a9a 0x3dc1f6400f8c4a 0x49c0048001029a))))) (q (q (q (q (w 0x40a68b5901ee 0xacc1a84009800a 0xb6000814d069e 0x1862b281811031) (w 0x2532035c5291829 0x7642e2806b00c2 0xb84174840f0e36 0xb41cb83b905be)) (q (w 0x6e452a82bd089e 0x144cc81151a7a 0xfac19985350c4a 0x53404e82e5001e) (w 0x3c1f586250002 0x189400283eb03ea 0x534440400f801e 0xd441a780350002))) (q (q (w 0x7dc0b4402d8666 0x7846b68914806b 0x227c13f88571d22 0x1f4000890d01ee) (w 0x3a7462983331316 0x10aa030c0050b9a 0x7ac1f183950e3e 0x179c07b897d005a)) (q (w 0x4aa035c0010b9a 0x3c000806103d6 0x112c2ef40618c4a 0x238436a809b0182) (w 0x40078061160e 0x32940e289ec80db 0x8a401a8855088e 0x142e682970136)))) (q (q (q (w 0x1b400080610c4a 0xd603e8061084a 0x3c000802911fd 0x13a44a1400f806a) (w 0x400782970052 0x29420d400f806a 0x23f447f851d01de 0x53404e86db09ce)) (q (w 0x2d9a014cdbb0002 0x11bc3f38ed5021e 0x169447f851d15b2 0x1b6c273838511fa) (w 0x53404e86eb0052 0x29c2014c5e70002 0xa1c1dc830505d2 0x4c2438217036e))) (q (q (w 0x7d412089310906 0x82c1f581b914aa 0x26c01488d100ea 0x18940028001029a) (w 0xb6a009c333001e 0x4c29d847105f6 0x97c4d740138002 0x1734714806b1d3a)) (q (w 0xfdc13f86eb000a 0xf1c43340298db6 0x1861448000806b 0x11bc2c3810f0791) (w 0x173403583c30246 0x9fc37580130bd6 0x142f386db07ee 0x1bac38f80350c4a)))))) (q (q (q (q (q (w 0x4c00785e70666 0x26b201ac625000a 0x26c2e683c3022a 0x4c31280050002) (w 0x85c26d800c80db 0x4342c48353039e 0x1894002805f0666 0x24c401a88d10026)) (q (w 0x10a2036c00f00da 0xd4468806d00c2 0x4009863b001e 0x238421d88e68027) (w 0x17340078013035e 0x23fa01ac625000a 0xd631280350086 0x401a80570039))) (q (q (w 0x14c4bf40358026 0x10e56c85cd08de 0x1894002804d11ce 0x3e01a8013001e) (w 0xd4007804d11d1 0x11ac01d400f8026 0x11c44ff8035826a 0x3c2b8803b8136)) (q (w 0x3e00086250026 0x25ac48289650011 0x1d8c10a4009801e 0x143c34083a1061e) (w 0x9fc250802d1d3a 0x40a6809d0012 0x173436d87191c52 0x3c14b8a948013)))) (q (q (q (w 0x139c48240138002 0x40a6809d11de 0x8400488e6805b 0x29046dd84b5005a) (w 0x1bac009800f0b9a 0x11dc24240098db6 0x1416a8531009e 0x2600080130012)) (q (w 0x8629380e30a85 0x26009800f0012 0x3b5429c80fb1509 0x2dcc2d480b31336) (w 0x3c4778029126e 0xa637580090026 0x1734375818f00d5 0x1340c788e6809b))) (q (q (w 0x2400985cd0052 0x13c02a8c488053 0xa400282d50406 0x101400980010dd6) (w 0x4c00780210012 0x8602189368013 0xa62e6818f11f9 0xbf418e81e11c79)) (q (w 0x8404d8029074e 0x241b18013001e 0xb52014c6db0002 0x40048029034a) (w 0x10e0f0815e8053 0x30e42f98b8f053d 0x21740e88bff074a 0x4cc62b809b0086))))) (q (q (q (q (w 0x53404e85cd0c86 0x3c29380010012 0x234410580e300ea 0xd7a021c0130052) (w 0xa44688043034a 0xa600080090026 0x4c00780210009 0xa422d800906c6)) (q (w 0x2638f83c6800b 0x3c00284cd1289 0xa5c4fe8862800b 0x3c00085290242) (w 0x113c0654013800a 0x190c009893d0f52 0xccc000814d0c7e 0x142a68d3d07d6))) (q (q (w 0x4d40f081628027 0x469e801310ca 0x482009c005001e 0x16dc1ed4021801e) (w 0x190c010895710d6 0x3c4c002854d0066 0x3c63440218002 0x10e09b820e8053)) (q (w 0x190c0148d750d59 0x84002854d0066 0x11fc00789790026 0x18a44e34013801e) (w 0x3c543802d07d6 0x160438b40138026 0x4c4bc40218b22 0x4e007847f001e)))) (q (q (q (w 0x4c002863b0001 0xd4228822a8027 0x3041298a950b36 0x4ec36b800f0136) (w 0x1600280010026 0x594007c0850001 0x2192009c0010272 0xa64a888ef1a7a)) (q (w 0xb6048874f070d 0x58c0f681e10052 0x1914000813502ca 0x2dda009c0050026) (w 0xa6c002400f801e 0xa40168d548053 0x436b8035001e 0x14326890b0026))) (q (q (w 0x4e6d78050801f 0x3e007869b0009 0x145c882970001 0x1400789268053) (w 0x1432688d9005b 0xce007802911a2 0x136468864d11b1 0x1460148dad0009)) (q (w 0x45c087816b1509 0x1442c3846f0b26 0x14325864d005a 0x13c49e40338066) (w 0xcc16a802d00a3 0xa4002864d0002 0x365c4a64001801e 0xfac1968198800b)))))))) (q (q (q (q (q (q (q (w 0x3e0eb811f0956 0x3c00e80230241 0xa5c4258971125a 0x7600080050a9a) (w 0x744ac81671299 0x190c3a18526803b 0x8bc00e854d12ea 0xb0a00eca650002)) (q (w 0x1400e890d0a9a 0xc7c15a40058002 0x18340468cca803b 0x1403e8d97045e) (w 0x1f46cb89270002 0x42524005800a 0xf42016cd970053 0x1429a860d1b4e))) (q (q (w 0xcc6d388348067 0x592019c02d000a 0xe1c041828700ca 0xcfc1f0845f0596) (w 0xd7401f834d0d2a 0x1bac30983570b3e 0xfe000822f000a 0x210a029c21b0569)) (q (w 0xfac4248d9f0e86 0xcc279803f106a 0xb42a6822f000a 0x198420140338002) (w 0x163c5268a85072a 0x17201fc0010c26 0xfc27980558002 0xcc03380f11052)))) (q (q (q (w 0x14117802d0a9a 0x7344b4402d8002 0xb414b90068067 0xfe6cb894a805b) (w 0x102c63a80bd1cb9 0xd8c00383eb03ae 0x11941b240578db6 0x17608f8363000e)) (q (w 0x2e2c209884d04cd 0x47c01b85cd0966 0x2e1c2dd867680c3 0x1b0400286eb04f6) (w 0x8bc26740658002 0x41a6406b8002 0x1ac326803e80db 0x221c0318ec0807f))) (q (q (w 0x1ec43968525125e 0x18e08f8363000e 0xc3403186590f0d 0xc8c23d802b02aa) (w 0x255a015c005023e 0x75c326886b0096 0xb401f802b0392 0xae03583cb00d6)) (q (w 0xb62f385eb00b9 0x199401fc5971509 0x23840e7841680bb 0x19442a81190b1e) (w 0x115458688f514ae 0x41178007000a 0xac81e802b11d6 0x423c400580aa))))) (q (q (q (q (w 0x14011829b0057 0x119c54240058002 0x9b2031c19100ab 0x29d2032c387011e) (w 0xc2f180bb0642 0x1b3c0f182dd0036 0x20cc30983d914d6 0x2a4414401b8002)) (q (w 0x6a035c8451fe2 0x6e41983eb080a 0x16ac2a98d9f1085 0x200c035801b0612) (w 0x21241f58c7d1442 0x146200dc8331076 0x155415a406b81a2 0xa0434b8255078a))) (q (q (w 0x1d600080830522 0x15cc14082570789 0x1d41c38065011e 0x1aa03ac001069a) (w 0x1a4570848f13fe 0x25403282910502 0x184c1a6853b0136 0x18a034c001045e)) (q (w 0x1a401440638002 0x14014801b0bce 0x2884019401b8002 0xfac3228a85138e) (w 0x157451785871886 0xc248038005000e 0x74443240338002 0x4d418a85a3081e)))) (q (q (q (w 0x259c322881f12d2 0x26ca035c55d07d6 0xbbc17981450102 0xc434869704de) (w 0x1044038a6b07b2 0xfac20781c51fe2 0xcc0358849062a 0x179c20287250036)) (q (w 0x40f400d89270002 0x15417e401b8036 0x179c00288fd0b4a 0x23fa019c0010db6) (w 0x106000883d00ce 0x242c32685e700d1 0x400d804100ce 0xf1c1e085f48083))) (q (q (w 0x142f3871f0b56 0x8bc26d88030a0e 0xa0202ac0011092 0x6d41c382b504aa) (w 0xd0419f82051016 0x15431683590d96 0x156000822f0c26 0x1934020801b106a)) (q (w 0x118a00dc0411092 0x2342020c5cd1b4e 0x1534002861300ea 0xa02034c001045e) (w 0x26c4bc860f04ae 0x8bc0348da70082 0x369c02640418002 0x10481e854d000a)))))) (q (q (q (q (q (w 0x101400d85e70e4a 0x20cc6d380388083 0x100a01cc01b0082 0xa4430982cb04ca) (w 0xca020c001045e 0x38c2a6820b045e 0x4002806711fa 0x241422280e68067)) (q (w 0xcc3228539150a 0x153c071851d0c26 0x19c10585e711fa 0xce00080050a9a) (w 0x20d4424864d00a9 0x6e01c801b0066 0xce7008939001d 0x239c478823312dd))) (q (q (w 0x37ea019c0070066 0xe04153824718c2 0x278c2068bf1014e 0x1fe40eb83eb089e) (w 0x41ec86fa8073 0x2b3c12b861a809b 0x190c49b860b171a 0x24f42f384050e4a)) (q (w 0x8bc0028421127e 0xbd402940558002 0x78c2fe8bab02e2 0x29ac26c85bf03ba) (w 0x404c822f0c26 0x126c067892280a7 0x17bc40b85c500a6 0x179c02a857918fa)))) (q (q (q (w 0x24fc1f5893d03ae 0x24f432680050842 0xc6a02ac0051262 0x10dc12780730cf6) (w 0x20dc3bd872d0f26 0x222c6308c9f193a 0xeec1c08e9d054e 0x415d85870b0a)) (q (w 0x2f9c3c9831a80cf 0xdfc0648f7913f2 0x19c2f785f50b9e 0x1c460982bb0236) (w 0x3004197840d17ee 0x75c1f5844f13c6 0xe2034c05500cf 0x15dc0eb89e3062a))) (q (q (w 0x1540348ae5188a 0x134288403983ae 0x15600285790a5a 0x2cac1ca80530df5) (w 0x203c47b8a310386 0x18c2e285cf193a 0x8bc02a85ef1f8e 0x179c47484050e4a)) (q (w 0x239c47a8c2111e2 0x1c0a680330072 0x400d81d7000a 0xcc01c88f50c9a) (w 0xce002801b000e 0xe6000822f06ad 0x1ce442e8349039d 0x179c49f871f078e))))) (q (q (q (q (w 0xe202ac001127a 0x400280550c5a 0x116000804480d3 0x24f447e864d00d1) (w 0x271a034c033000a 0x2a143338b850d1a 0x24344858071149a 0x42f389070a9e)) (q (w 0xbf41ca803880d7 0x1c7c1e384af0db6 0xcc034806b0bce 0xf2a01cc0070036) (w 0x215a01cc0390066 0x62035c725009a 0xe1a00cc001045e 0xad418f80190672))) (q (q (w 0x1af41a0833f0606 0x16244a4806b06b2 0x8bc2f386130af2 0x178c02940198002) (w 0x1ac42b88111e5e 0x82c48580711f8e 0x8bc00285e7120e 0x18b41ab406b8002)) (q (w 0x4117801900d6 0xcc03480390796 0x7200cc0070036 0x21c19f82910082) (w 0x184c2f283d506b2 0x25e201cc001045e 0x21545ee844506f2 0x238400d88f50072)))) (q (q (q (w 0x1400c88e70066 0x6447a864d0002 0x6e610857e8033 0xd6a019c00106b9) (w 0x41ac40418002 0x1ae000835680d3 0x145203bc0010681 0x42ec40798002)) (q (w 0x206000861280ff 0xcfa041c0010679 0x431640858002 0x22600083d8810f) (w 0x197a045c0010c81 0x4315408d8002 0x24600083c4811f 0x1b3a049c00105ed))) (q (q (w 0x436840958002 0x27e00083ba813b 0x1dfa050c0010be1 0x43c640a38002) (w 0x29e0008806814b 0x214a055c0011709 0x401140ad8002 0x2c600088728047)) (q (w 0xb0a05ac0010611 0x409740b78002 0x2ee00086f88173 0x8ba05ec0010491) (w 0x411640bf8002 0x5600080148183 0x15ca061c001044d 0x416740c58002))))))) (q (q (q (q (q (q (w 0x3260008544818f 0x155a065c0010aa5 0x41c840cd8002 0x1b450e80648003) (w 0x33ba032c0bf0102 0x644ab884903da 0x33e00c895680db 0x271c329802100c5)) (q (w 0x6400380050842 0x1cc18d402187d6 0x1e2c3c187330f22 0xea41cc811b1826) (w 0x35447ef840f02ba 0x16c43582510392 0x2fc0108bf712ea 0x25b40a680070c8a))) (q (q (w 0x1b42a68005127a 0x25a202dc0cf07d6 0x10d4067805b002e 0x252c002805080b7) (w 0x14647a80cf00b6 0x20405f872500e9 0x19142af405b81ca 0x20fc05a805b0032)) (q (w 0x19e46b1405b8032 0x16c6cf89c712a2 0x20fc072890107d6 0x14a02dc01900a2) (w 0x640268f3700b2 0x387429e404d817e 0x1cec143802f0482 0x278c0ae811b060a)))) (q (q (q (w 0x21843a0807b1fbe 0x2fdc40d8099009a 0x24cc00387250e96 0x101405f814d000a) (w 0x6402d83eb00a2 0x2404043806a805f 0xbe00c80bf005e 0xbc026c64d00a1)) (q (w 0x18a017c01912b2 0x8448080391f5a 0x153400c80051266 0x2fc028802f00b6) (w 0xe4480402f809a 0x32c2ca85f710c2 0x13cc4a0893309aa 0x1401783df11a2))) (q (q (w 0x144326801900a2 0xbc0328920805f 0x207a029c02f002e 0x45418b85610086) (w 0x4040e48157081e 0x190c4b5858d126e 0x190c028404387d6 0x24140ba896a80b3)) (q (w 0x64002804300b2 0x10e029802f00a2 0xe4432859500c5 0x8402c8905126e) (w 0x153402880050086 0xbc00b8053017e 0x26c06e4039809a 0x14e00280e90087))))) (q (q (q (q (w 0x24c402980af008d 0x2140344053800a 0xc8416b82b50122 0x26405f8081050e) (w 0x124014874b001a 0x1a2006c005009e 0x263c4a282570122 0x90452a83310d3e)) (q (w 0xfac01088d1001a 0x14c02780490052 0xbc02880050102 0x3602680bf0072) (w 0x64475801712f1 0x640028531001a 0x360158005801a 0x1401189690c8a))) (q (q (w 0x14326800c800b 0x2944e68386800b 0xd435b80a2801b 0x1403f8001026a) (w 0x326c08588288003 0x400980b50db6 0x11c404b89fe802f 0x59200cc6d3006a)) (q (w 0x127c0af40218136 0x4d46d680208047 0x5e4a580171076 0x23f447f80011069) (w 0x31ac0904017802e 0x113c02b832f022a 0x141f581d71722 0x1cc0ae40298026)))) (q (q (q (w 0x2f943c780fd0636 0x297c3c387310236 0x304c22782bb0732 0xae1f589e3081a) (w 0x4c42a811911ed 0x1c01480070216 0x2e440184029802e 0x24da017c00503ae)) (q (w 0x44302860718b6 0x3a746308679005e 0xaec04f86e3054e 0x2fdc6098a210236) (w 0x3974015832f081a 0x24e447383eb0842 0x2e440038029126a 0xa6002801703ae))) (q (q (w 0x181c12786d91bf5 0x3a74630802f0022 0x27c371888b054e 0x304c510811b0576) (w 0xac197840d17ee 0x251c1f580571cba 0x75c01488e91286 0x1400b80071722)) (q (w 0x4c4ac40119216 0x18fc15440179266 0x318c4e889c709c2 0x103460982bb002e) (w 0x144a783eb081e 0x5c085807a802f 0x24cc4a089010002 0x22a000c01111d6)))))) (q (q (q (q (q (w 0x460a386d700fe 0x1034061839500d5 0x24c1ba859b07c6 0x5404181471722) (w 0xa600280178dae 0xae03f80c10065 0xa64a580290001 0xa447e801111fd)) (q (w 0x2941c340018002 0x2f2c0ed8145027e 0x1400085f9000a 0x4609a80208003) (w 0x6440e40219092 0x192c3e589671082 0xea00cc0050042 0x20cc646864b0da6))) (q (q (w 0x66002801911da 0x6481b8011107d 0x71400d81e88033 0x31f4415844f19de) (w 0x6400383eb1442 0x1b9c15a40198002 0x1e416b832101be 0x64503401b800a)) (q (w 0x2ebc0028bc7000a 0x173c5b14019800a 0x2e440338bc68043 0x645d78005000e) (w 0x20d200cc0050002 0x64481864b0022 0x1c9400d4011800a 0x2244088c090006)))) (q (q (q (w 0x303c079400390ae 0x1eec21b806f00e6 0xc0ea8021106e 0x16942c2857b14d6) (w 0x215c04a85350b0e 0x86483890100e2 0x23461a801b1219 0x1f1c190890b0e4a)) (q (w 0x17b40ea84fd1022 0x215c48089030bde 0x2f4396401b800a 0x1c8c16380ab193e) (w 0x337403886db149a 0x2f9430e872c8053 0x29ac0018ca3193e 0x3e407a8029121a))) (q (q (w 0x8400d890319ba 0x1c442b8095036a 0xbe00289071202 0xb1c01480ab17ed) (w 0xa603886db149a 0xa44868a6b0005 0x8400d802f03aa 0x215c04a8903036a)) (q (w 0x14483890100e2 0x6447080111722 0xe0028001000e 0x5e2008c005002e) (w 0x2e4443780b1160e 0x1400183630022 0x3144cf80228007 0x1312008c089014e))))) (q (q (q (q (w 0xbf41ca809b018a 0x78400888d10db6 0x2a44a540118a6a 0x251c008885f03a2) (w 0x192c4a083eb1442 0x447f8943107a 0x19a00bc0050006 0x250448980171722)) (q (w 0x1400188ff0002 0x94c0488040802f 0x1e4063860306e2 0x4442f8119016a) (w 0x244c41e81330106 0x144a089430c96 0x318413085088023 0x161c3918c351846))) (q (q (w 0x217c04788d10db6 0x546008011051e 0x251c4a0801711d2 0xc47f89131286) (w 0x600280010a6a 0xe00280e5140d 0x322a008c0c5070d 0x17842f9802509fa)) (q (w 0x139400685c50bc6 0x124a006c0a5036a 0x3403b8beb02fa 0x4c085886d0396) (w 0x4001809d0a52 0xb02009c0051796 0x5e0028863083a 0x5c1c380770191)))) (q (q (q (w 0x14a436d80a50216 0xe54056800c802f 0x5c2c781cb149a 0xc00986eb00aa) (w 0x360028baf0002 0x34009c0051721 0xe0018000801b 0xa416380ab12f9)) (q (w 0x1c36d858705fa 0x3a54038886306c6 0x1014004852b095e 0x1429a8363000e) (w 0x257403888628013 0x5e0028363000e 0x2a00cc0051529 0x4412e85b5003a))) (q (q (w 0x21c04a8045036a 0x2c27480168017 0xc00080090032 0x2e44764003801a) (w 0x1405d8bc68013 0x145d780010006 0x600281a70026 0x1448189d112c5)) (q (w 0x23646d380b48007 0x19ba005c0011216 0x1c2a6803d001e 0x2c01680e306c6) (w 0x141ee400b8002 0x25a40d788f4801b 0x2c000800d0b9a 0x94c20083708017))))))))) (q (q (q (q (q (w 0x403e8a64801f 0x192c20340118016 0x2c2a6801111a2 0x7a008c0050002) (w 0x1b6c25a889f061a 0x466285eb0b9a 0x4c00a81948027 0x112400280011b4e)) (q (w 0x2582005c00b0022 0x17c0054011800a 0x141c189628017 0x42a686470027) (w 0x369c0d540178016 0x1400b800b0002 0x284204895a8033 0x349c041864310c6))) (q (q (w 0x142e6890311da 0x2c00080190c8e 0x369c47e4019802e 0x6c05980028037) (w 0x36aa001c6eb0b9a 0x240c49a88ed002a 0x191c00280030b9a 0x2c00080170032)) (q (w 0x153403e80b68007 0x33200cc0030002 0x18400284050c8e 0xc000800b0032) (w 0x2200cc00b0c9a 0x64004c647000a 0x30d200cc0030016 0x39420280cd0b56)))) (q (q (q (w 0x24d200dc0050dd6 0x11a00ec0051fde 0x17342a6801d0166 0x5c00d86eb0012) (w 0x400580030032 0x10c000c005175e 0x3a001c0051082 0xac0508b010286)) (q (w 0x1447680098106 0x40138a948017 0x5e002894b001f 0x47c1f587db06dd) (w 0x4200cc011002e 0x19a401f401b8c96 0x400d8042803b 0x9ac5bc81ae803f))) (q (q (w 0x341d6801d12d2 0x24631866b10d6 0x6c00c88f5002a 0x25b4494801f1092) (w 0x24f415686db0022 0x10d400b8001009e 0x3a006c6470013 0x3e00281a7000a)) (q (w 0x4a008c0b91205 0x4e007854d001a 0x344ad856b0005 0x4c0048c79001e) (w 0x24326800507d6 0xb62006c005178e 0x2c9402e8a4d0b06 0x218c6318037075a))))) (q (q (w 0x257449a80030016 0x402780091236 0x541b18013001e 0x243238005001a) (w 0xb42001c0090c9a 0xfc41f7886300ba 0x106401b856b0096 0x24d408f864312b6)) (q (w 0x179c4ae80cd11da 0x3c000804f0012 0x1400380030026 0x42000c0090c8e) (w 0x191c00280010006 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h63 h64 h74 h79 h92 h100 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,Z821,(R u79 Z1596 79),(R Z2486 u108 108)⟩,⟨⟨(R u100 Z174 100),Z3990,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1018,(R u100 Z1845 100),(R u63 Z2823 63)⟩,⟨⟨Z472,Z4070,Z472,Z472⟩,(R u85 Z1171 85),Z2020,Z3199⟩,⟨(R Z669 u69 69),(R u21 Z1456 21),Z2335,Z3506⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3912,(R u65 Z27 65),(R u65 Z27 65)⟩,Z901,Z1647,Z2592⟩,⟨⟨Z287,Z4008,Z287,Z287⟩,(R u21 Z1053 21),(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨Z528,Z4090,Z528,Z528⟩,Z1214,(R u57 Z2074 57),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨Z721,Z1510,Z2356,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3932,(R u65 Z67 65),(R u65 Z67 65)⟩,Z936,(R u101 (R u65 Z1703 65) 101),(R u52 Z2651 52)⟩,⟨⟨(R u79 Z344 79),Z4029,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1082 21),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,(R u121 Z1271 121),(R Z2164 u108 108),Z3359⟩,⟨(R u79 Z775 79),Z1530,Z2377,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,Z980,Z1763,Z2753⟩,⟨⟨(R u1 Z421 1),Z4050,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4144 u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R (R Z1340 u74 74) u92 92),(R Z2221 u108 108),Z3446⟩,⟨(R u79 Z804 79),Z1550,(R u79 Z2421 79),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3899,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z842 1) 21),Z1620,Z2511⟩,⟨⟨Z178,Z3996,Z178,Z178⟩,(R (R Z1037 u92 92) u116 116),(R (R u100 Z1866 100) u108 108),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z476,Z4074,Z476,Z476⟩,Z1190,(R Z2034 u36 36),Z3207⟩,⟨Z683,(R u85 Z1481 85),Z2342,Z3522⟩⟩,⟨⟨⟨Z35,Z3918,Z35,Z35⟩,Z921,(R Z1654 u92 92),(R u52 Z2601 52)⟩,⟨⟨Z291,Z4014,Z291,Z291⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R u121 Z2931 121)⟩,⟨⟨(R Z538 u15 15),(R Z4095 u120 120),(R Z538 u15 15),(R Z538 u15 15)⟩,Z1222,(R u121 Z2093 121),Z3318⟩,⟨(R u79 Z754 79),Z1514,Z2362,Z3632⟩⟩,⟨⟨⟨Z88,(R Z3936 u120 120),Z88,Z88⟩,Z953,Z1730,(R u52 Z2660 52)⟩,⟨⟨Z372,Z4035,Z372,Z372⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u121 Z2978 121)⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,Z1282,(R Z2168 u74 74),Z3412⟩,⟨Z789,Z1537,(R u63 Z2385 63),Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3956,(R u65 Z130 65),(R u65 Z130 65)⟩,Z984,(R Z1788 u36 36),Z2770⟩,⟨⟨(R u65 Z447 65),Z4055,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R Z3155 u127 127)⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R Z4150 u120 120),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3471⟩,⟨(R u79 Z808 79),Z1558,Z2439,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3903,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R u65 Z868 65) 85),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u52 Z2553 52)⟩,⟨⟨(R u100 Z182 100),Z4000,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z1041 u92 92) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2863⟩,⟨⟨Z480,Z4082,Z480,Z480⟩,Z1197,(R u100 Z2048 100),(R u63 Z3227 63)⟩,⟨(R Z692 u142 142),(R u85 Z1490 85),Z2346,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3923,(R u1 Z40 1),(R u1 Z40 1)⟩,Z925,(R Z1658 u92 92),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4020,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1068 85),(R u37 Z1906 37),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z543 79),Z4114,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1235,(R u121 Z2106 121),Z3323⟩,⟨(R u79 Z764 79),Z1518,Z2368,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3943,(R u1 Z102 1),(R u1 Z102 1)⟩,Z962,(R u100 Z1750 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z399,Z4040,Z399,Z399⟩,(R u85 Z1107 85),Z1957,(R u121 Z2982 121)⟩,⟨⟨Z567,Z4134,Z567,Z567⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3422⟩,⟨Z793,Z1541,(R u63 Z2394 63),Z3742⟩⟩,⟨⟨⟨Z149,Z3982,Z149,Z149⟩,Z990,(R u100 Z1799 100),Z2797⟩,⟨⟨Z460,Z4059,Z460,Z460⟩,(R u85 Z1157 85),(R u101 Z1996 101),Z3178⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4158,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3489⟩,⟨(R u79 Z812 79),(R u63 Z1571 63),(R (R Z2459 u64 64) u176 176),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3908,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,Z1640,(R Z2588 u116 116)⟩,⟨⟨(R u100 Z186 100),Z4004,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1048 21),(R u37 (R Z1888 u5 5) 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,Z1204,(R Z2061 u120 120),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z707,Z1503,Z2351,Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3927,(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,(R u37 (R u1 Z1677 1) 37),(R Z2644 u116 116)⟩,⟨⟨(R u79 Z334 79),Z4025,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u121 Z2939 121)⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u79 Z771 79),Z1524,Z2372,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R u100 Z1754 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,(R u85 Z1111 85),(R u37 Z1961 37),Z3105⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4139,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R Z1336 u92 92),(R Z2217 u108 108),Z3428⟩,⟨Z797,Z1545,(R u79 Z2412 79),Z3749⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3986,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u52 Z1005 52),Z1809,Z2806⟩,⟨⟨Z466,Z4065,Z466,Z466⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R (R Z3182 u64 64) u190 190)⟩,⟨Z651,(R Z1392 u92 92),Z2329,Z3500⟩,⟨Z816,Z1584,(R Z2482 u108 108),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z822,(R Z1601 u127 127),(R Z2487 u108 108)⟩,⟨⟨Z175,Z3991,Z175,Z175⟩,Z1021,(R u100 Z1848 100),(R u63 Z2824 63)⟩,⟨⟨Z473,Z4071,Z473,Z473⟩,Z1180,Z2025,Z3204⟩,⟨Z671,(R u21 Z1461 21),Z2339,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,Z903,Z1648,(R Z2593 u116 116)⟩,⟨⟨Z288,(R Z4009 u120 120),Z288,Z288⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨⟨Z532,Z4091,Z532,Z532⟩,Z1216,(R u57 Z2076 57),(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z722 u74 74),Z1511,Z2358,Z3611⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3933,(R u65 Z68 65),(R u65 Z68 65)⟩,Z941,(R u101 (R u65 Z1704 65) 101),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R Z349 u69 69),(R Z4030 u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z555 79),Z4125,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u121 Z1274 121),(R (R Z2165 u74 74) u108 108),Z3375⟩,⟨(R u79 Z776 79),Z1532,Z2379,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3953,(R u65 Z127 65),(R u65 Z127 65)⟩,Z981,Z1765,Z2764⟩,⟨⟨(R Z429 u137 137),Z4051,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1131 21),(R u37 Z1973 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z4146,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,Z1341,Z2222,Z3447⟩,⟨(R u79 Z805 79),Z1553,(R u79 Z2426 79),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3900,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z847 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121)⟩,⟨⟨Z179,Z3997,Z179,Z179⟩,(R Z1038 u116 116),(R (R u100 Z1867 100) u116 116),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z477,(R Z4075 u120 120),Z477,Z477⟩,Z1191,(R u100 Z2042 100),Z3208⟩,⟨Z684,(R u85 Z1482 85),Z2343,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3920,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,(R Z1655 u92 92),(R u52 Z2604 52)⟩,⟨⟨Z293,Z4017,Z293,Z293⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R u121 Z2932 121)⟩,⟨⟨(R u79 Z539 79),(R Z4096 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1225,(R u121 Z2096 121),Z3319⟩,⟨(R u79 Z761 79),Z1515,Z2365,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3938,(R u1 Z90 1),(R u1 Z90 1)⟩,Z954,Z1732,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R Z375 u136 136),Z4036,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R u121 Z2979 121)⟩,⟨⟨Z562,(R Z4129 u120 120),Z562,Z562⟩,Z1288,(R (R Z2169 u74 74) u108 108),Z3415⟩,⟨Z790,Z1538,Z2387,Z3703⟩⟩,⟨⟨⟨Z139,(R Z3957 u120 120),Z139,Z139⟩,Z985,(R u100 Z1796 100),Z2771⟩,⟨⟨(R u65 Z449 65),Z4056,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1143 21),(R u101 Z1987 101),Z3158⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3473⟩,⟨(R u79 Z809 79),(R u63 Z1560 63),Z2450,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z873 65) 85),Z1634,(R u52 Z2557 52)⟩,⟨⟨(R u100 Z183 100),Z4001,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1044 21),(R u37 Z1874 37),(R u52 Z2866 52)⟩,⟨⟨Z481,Z4083,Z481,Z481⟩,Z1199,(R u100 Z2050 100),(R u63 Z3231 63)⟩,⟨(R Z693 u142 142),Z1496,Z2347,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3924,(R u1 Z41 1),(R u1 Z41 1)⟩,Z926,Z1659,(R Z2641 u116 116)⟩,⟨⟨(R u79 Z331 79),Z4021,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1073 85),(R u37 Z1907 37),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z544 79),Z4115,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u57 Z1239 57),Z2112,Z3325⟩,⟨(R u79 Z765 79),Z1519,Z2369,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R u100 Z1751 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,(R u85 Z1108 85),Z1958,(R u121 Z3039 121)⟩,⟨⟨Z570,Z4135,Z570,Z570⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3424⟩,⟨Z794,Z1542,(R u63 Z2399 63),Z3745⟩⟩,⟨⟨⟨Z152,Z3983,Z152,Z152⟩,Z992,(R u100 Z1800 100),Z2798⟩,⟨⟨Z462,Z4060,Z462,Z462⟩,(R u85 Z1158 85),(R u101 Z1997 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z645 79),Z4159,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1389 u92 92),(R u101 Z2320 101),Z3491⟩,⟨(R u79 Z813 79),(R Z1574 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1641,(R Z2589 u116 116)⟩,⟨⟨(R u100 Z187 100),Z4005,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1049 21),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z520,Z4087,Z520,Z520⟩,Z1205,Z2064,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z718 u74 74),Z1504,Z2352,Z3603⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3929,(R u65 Z62 65),(R u65 Z62 65)⟩,Z930,(R u37 (R u1 Z1678 1) 37),(R Z2645 u116 116)⟩,⟨⟨(R u79 Z335 79),Z4026,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z548,Z4119,Z548,Z548⟩,(R u57 Z1251 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3351⟩,⟨(R u79 Z772 79),Z1525,Z2373,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,Z971,Z1755,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4141,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R (R Z1337 u74 74) u92 92),(R Z2218 u108 108),Z3430⟩,⟨(R Z798 u15 15),Z1546,Z2413,Z3752⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3987,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u52 Z1008 52),Z1810,(R u63 Z2811 63)⟩,⟨⟨Z469,Z4066,Z469,Z469⟩,(R u85 Z1168 85),Z2009,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z656 79),Z1393,Z2330,Z3501⟩,⟨Z817,(R u79 Z1585 79),(R Z2483 u108 108),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3896,(R u1 Z6 1),(R u1 Z6 1)⟩,Z830,Z1606,Z2488⟩,⟨⟨(R u100 Z176 100),Z3992,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1027,(R u100 Z1857 100),Z2829⟩,⟨⟨Z474,Z4072,Z474,Z474⟩,Z1182,Z2026,Z3205⟩,⟨Z674,(R Z1470 u157 157),Z2340,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3914 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z906,Z1652,Z2594⟩,⟨⟨Z289,(R Z4010 u120 120),Z289,Z289⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z533 u15 15),Z4092,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1219,(R u57 Z2080 57),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨(R Z723 u74 74),Z1512,Z2359,Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3934,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,Z1712,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,(R u21 Z1084 21),(R u101 Z1936 101),(R u121 Z2945 121)⟩,⟨⟨(R u79 Z556 79),Z4126,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u121 Z1277 121),(R (R Z2166 u74 74) u108 108),Z3385⟩,⟨Z777,Z1533,Z2382,Z3694⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3954,(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,Z1782,Z2767⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4148,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,Z1352,(R u37 Z2278 37),Z3449⟩,⟨(R u79 Z806 79),Z1554,(R Z2429 u127 127),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3901,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R u1 Z849 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541⟩,⟨⟨(R u100 Z180 100),Z3998,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1039 u92 92) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u52 Z2860 52)⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,Z1193,(R u100 Z2044 100),Z3209⟩,⟨Z687,(R u85 Z1487 85),Z2344,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3921,(R u1 Z38 1),(R u1 Z38 1)⟩,Z923,Z1656,Z2607⟩,⟨⟨(R Z296 u69 69),Z4018,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121)⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,(R Z1230 u120 120),(R u121 Z2100 121),Z3321⟩,⟨(R u79 Z762 79),Z1516,Z2366,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3941,(R u1 Z91 1),(R u1 Z91 1)⟩,Z956,(R Z1735 u36 36),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨(R Z376 u136 136),Z4037,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1105 85),(R u101 Z1940 101),(R u121 Z2980 121)⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,Z1305,Z2170,Z3418⟩,⟨Z791,Z1539,(R u63 Z2388 63),Z3704⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,Z988,(R u100 Z1797 100),Z2776⟩,⟨⟨(R u65 Z450 65),Z4057,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1144 21),(R u101 Z1988 101),Z3166⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4154 u120 120),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3475⟩,⟨(R u79 Z810 79),(R u63 Z1562 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z875 65) 85),Z1635,Z2560⟩,⟨⟨Z184,Z4002,Z184,Z184⟩,(R u21 Z1045 21),(R u37 Z1875 37),(R u52 Z2871 52)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,Z1200,Z2052,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z700,Z1500,Z2348,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3925,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,(R u37 (R u1 Z1666 1) 37),(R Z2642 u116 116)⟩,⟨⟨Z332,Z4023,Z332,Z332⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z545 79),Z4116,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u57 Z1242 57),Z2117,Z3326⟩,⟨(R u79 Z766 79),Z1520,Z2370,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3945,(R u1 Z104 1),(R u1 Z104 1)⟩,Z968,(R u100 Z1752 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u121 Z3040 121)⟩,⟨⟨Z576,Z4136,Z576,Z576⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3425⟩,⟨Z795,Z1543,(R Z2404 u15 15),Z3746⟩⟩,⟨⟨⟨Z155,Z3984,Z155,Z155⟩,(R u52 Z993 52),(R u100 Z1801 100),(R Z2802 u120 120)⟩,⟨⟨Z463,(R Z4061 u120 120),Z463,Z463⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z647 79),(R Z4163 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1390 u92 92),(R u101 Z2322 101),Z3495⟩,⟨Z814,Z1580,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,Z898,Z1642,(R Z2590 u116 116)⟩,⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1050 21),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨Z521,Z4088,Z521,Z521⟩,Z1206,(R u57 Z2067 57),Z3306⟩,⟨(R Z719 u74 74),Z1506,Z2353,Z3606⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u101 (R u65 Z1692 65) 101),Z2646⟩,⟨⟨Z336,Z4027,Z336,Z336⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z550 79),(R Z4120 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u121 Z1265 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3352⟩,⟨(R u79 Z773 79),Z1527,Z2374,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3950,(R u65 Z118 65),(R u65 Z118 65)⟩,Z972,Z1756,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z406,(R Z4046 u120 120),Z406,Z406⟩,Z1128,(R u37 Z1970 37),(R u57 Z3111 57)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4142,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R (R Z1338 u74 74) u92 92),(R Z2219 u108 108),Z3441⟩,⟨(R Z799 u15 15),Z1547,(R u79 Z2415 79),Z3756⟩⟩,⟨⟨⟨Z172,Z3988,Z172,Z172⟩,(R (R Z1010 u28 28) u148 148),Z1811,(R u63 Z2814 63)⟩,⟨⟨Z470,Z4068,Z470,Z470⟩,(R u85 Z1169 85),Z2011,Z3186⟩,⟨(R u79 Z657 79),(R u21 Z1449 21),Z2332,Z3503⟩,⟨Z818,(R u79 Z1587 79),(R Z2484 u108 108),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3898,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z836 1) 21),Z1609,(R u57 Z2490 57)⟩,⟨⟨(R u100 Z177 100),Z3995,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1036 u92 92),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2851⟩,⟨⟨Z475,Z4073,Z475,Z475⟩,Z1187,Z2031,Z3206⟩,⟨Z681,(R u85 Z1475 85),Z2341,Z3521⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z920,(R Z1653 u92 92),(R u52 Z2600 52)⟩,⟨⟨Z290,Z4013,Z290,Z290⟩,(R u85 Z1061 85),(R u101 Z1896 101),(R u121 Z2930 121)⟩,⟨⟨(R Z534 u15 15),Z4094,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1220,Z2086,Z3317⟩,⟨(R u79 Z751 79),Z1513,Z2361,Z3613⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3935,(R Z87 u74 74),(R Z87 u74 74)⟩,Z945,Z1729,(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z366,Z4034,Z366,Z366⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u121 Z2977 121)⟩,⟨⟨(R u79 Z557 79),Z4127,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u121 Z1280 121),(R (R Z2167 u74 74) u108 108),Z3388⟩,⟨Z788,Z1536,Z2383,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,Z983,Z1785,Z2768⟩,⟨⟨(R u65 Z446 65),Z4054,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4149,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1353,(R u37 Z2281 37),Z3469⟩,⟨(R u79 Z807 79),(R u63 Z1557 63),Z2435,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3902,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 (R u65 Z862 65) 85),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2548⟩,⟨⟨Z181,Z3999,Z181,Z181⟩,(R (R Z1040 u92 92) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2862⟩,⟨⟨Z479,Z4081,Z479,Z479⟩,Z1196,Z2046,Z3210⟩,⟨Z690,(R u85 Z1488 85),Z2345,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3922,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,(R Z1657 u92 92),Z2613⟩,⟨⟨(R Z298 u69 69),Z4019,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1066 85),Z1905,(R u121 Z2934 121)⟩,⟨⟨Z542,Z4100,Z542,Z542⟩,(R Z1231 u120 120),(R u121 Z2102 121),Z3322⟩,⟨(R u79 Z763 79),Z1517,Z2367,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3942,(R u1 Z92 1),(R u1 Z92 1)⟩,Z959,(R u100 Z1749 100),(R u52 (R Z2670 u36 36) 52)⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u121 Z2981 121)⟩,⟨⟨Z566,Z4133,Z566,Z566⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3420⟩,⟨Z792,Z1540,(R u63 Z2390 63),Z3706⟩⟩,⟨⟨⟨Z146,Z3981,Z146,Z146⟩,Z989,(R u100 Z1798 100),Z2796⟩,⟨⟨(R Z455 u74 74),Z4058,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u85 Z1156 85),(R u101 Z1995 101),Z3168⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4155 u120 120),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3488⟩,⟨(R u79 Z811 79),(R u63 Z1566 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,Z1636,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u100 Z185 100),Z4003,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1046 21),(R u37 Z1879 37),(R u52 Z2878 52)⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,Z1202,(R u100 Z2055 100),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z705,Z1501,Z2349,Z3601⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3926,(R u1 Z44 1),(R u1 Z44 1)⟩,Z928,(R u37 (R u1 Z1672 1) 37),(R Z2643 u116 116)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,Z1076,(R u37 Z1910 37),(R u121 Z2938 121)⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,(R u57 Z1245 57),Z2135,Z3327⟩,⟨(R u79 Z768 79),Z1521,Z2371,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3946,(R u65 Z115 65),(R u65 Z115 65)⟩,Z969,(R u100 Z1753 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R u121 Z3041 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z4137 u120 120),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R (R Z1335 u74 74) u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427⟩,⟨Z796,Z1544,Z2409,Z3747⟩⟩,⟨⟨⟨Z158,Z3985,Z158,Z158⟩,Z1001,Z1808,(R Z2803 u120 120)⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z648 79),(R Z1391 u92 92),Z2325,Z3498⟩,⟨Z815,(R u79 Z1582 79),Z2471,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,Z900,Z1646,(R Z2591 u116 116)⟩,⟨⟨Z284,Z4007,Z284,Z284⟩,(R u21 Z1052 21),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,Z1213,(R u57 Z2070 57),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨(R Z720 u74 74),Z1507,Z2354,Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,Z934,(R u101 (R u65 Z1698 65) 101),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u79 Z343 79),Z4028,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1081 21),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z551 79),Z4122,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u121 Z1268 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3357⟩,⟨(R u79 Z774 79),Z1529,Z2375,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,Z979,Z1758,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,(R u37 Z1971 37),(R u57 Z3112 57)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4143,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,(R Z1339 u74 74),(R Z2220 u108 108),Z3445⟩,⟨(R Z801 u15 15),Z1548,(R u79 Z2417 79),Z3757⟩⟩,⟨⟨⟨Z173,Z3989,Z173,Z173⟩,Z1016,Z1817,(R u63 Z2815 63)⟩,⟨⟨Z471,Z4069,Z471,Z471⟩,(R u85 Z1170 85),Z2019,Z3198⟩,⟨(R u79 Z660 79),(R u21 Z1452 21),Z2333,Z3505⟩,⟨Z819,(R u79 Z1591 79),Z2485,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
