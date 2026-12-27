import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2752736 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819243183) (lf 52232641372183) (lf 1153060609606779068)) (node (lf 114910844690577) (lf 9076653868811560468630) (lf 123709890928845) (lf 3195173)) (node (lf 1286173) (lf 12819325111) (lf 486445941139456036) (lf 3285391)) (node (lf 30239724216359) (lf 6241755205) (lf 131407076245678) (lf 1736788))) (node (node (lf 13221568645) (lf 3288702993) (lf 136904298930391) (lf 9445881521099733975230)) (node (lf 3557007379) (lf 8254906427) (lf 69825364451415) (lf 3211569)) (node (lf 12819112087) (lf 4026925088) (lf 61029808136231) (lf 123154966773776)) (node (lf 127005875298439) (lf 6376005711) (lf 1859763) (lf 139653010145376))) (node (node (lf 11208417415) (lf 12550856883) (lf 6376104027) (lf 3252619)) (node (lf 14429642899) (lf 68723570860085) (lf 14967038159) (lf 3342663)) (node (lf 2214830097) (lf 1468220762757849094) (lf 66527500754985) (lf 138548935098396)) (node (lf 1433773) (lf 1712209) (lf 1153058410315055288) (lf 1433773))) (node (node (lf 86321394720901) (lf 34638307680295) (lf 68725987057749) (lf 3211543)) (node (lf 118757994446984) (lf 103915996946589) (lf 9445746397716005191840) (lf 3293535)) (node (lf 55528894308389) (lf 1044949476048404616) (lf 1639370194458083372) (lf 1474612)) (node (lf 11611185293) (lf 14430150867) (lf 2072701) (lf 11611185293)))) (node (node (node (lf 1106053) (lf 11745419407) (lf 51682885550102) (lf 69827243532351)) (node (lf 7674638256168252833928) (lf 12416639145) (lf 123709890863261) (lf 3326245)) (node (lf 6241394717) (lf 140200551833775) (lf 130307497435301) (lf 3187075)) (node (lf 56628540153895) (lf 6241755149) (lf 1007667) (lf 123159664394326))) (node (node (lf 882795696314450053) (lf 97318457409704) (lf 16711885015) (lf 141304359002361)) (node (lf 5704491013) (lf 12685107355) (lf 140202833862875) (lf 3277117)) (node (lf 12819062927) (lf 1459212463857246212) (lf 495453140528185382) (lf 138548129792016)) (node (lf 1384489) (lf 5302181903) (lf 16712130791) (lf 139653278580836))) (node (node (lf 1122313) (lf 1482805) (lf 16846135515) (lf 3326211)) (node (lf 12282159239) (lf 8389107765) (lf 1843297) (lf 3260747)) (node (lf 1319069) (lf 13893165191) (lf 128108608659625) (lf 116559507521576)) (node (lf 3288703013) (lf 15101206735) (lf 8523849851) (lf 3288703013))) (node (node (lf 918828891648401540) (lf 34088551858214) (lf 68725987057693) (lf 3326231)) (node (lf 118759605141640) (lf 851282596235411612) (lf 1859683) (lf 3195235)) (node (lf 10773348927599370608644) (lf 647245) (lf 130307430383788) (lf 117659958689846)) (node (lf 15906218125) (lf 14430134419) (lf 68727664902236) (lf 15906218125)))) (node (node (node (lf 73733) (lf 16040452239) (lf 9076770979996205891734) (lf 69826371108926)) (node (lf 679955) (lf 136901614280873) (lf 139103053717661) (lf 3309863)) (node (lf 121506572230797) (lf 4228358177) (lf 1062975421309026468) (lf 3309947)) (node (lf 10847144907794660253702) (lf 14832738501) (lf 67076786634802) (lf 136353804124246))) (node (node (lf 2617434119) (lf 3557187603) (lf 16711885013) (lf 141304291885280)) (node (lf 1243039678521819140) (lf 12550824091) (lf 15101321431) (lf 3227973)) (node (lf 14966513807) (lf 15369674949) (lf 9076870068535266394278) (lf 100066027552796)) (node (lf 468400752277372936) (lf 14966989007) (lf 17114783959) (lf 139653412798566))) (node (node (lf 11342520455) (lf 32988906012708) (lf 9224371956933029675162) (lf 3227913)) (node (lf 14429642899) (lf 33538661785629) (lf 53332622934048) (lf 3293521)) (node (lf 1843361) (lf 118211393151111) (lf 16712016101) (lf 126455112319016)) (node (lf 3020201997) (lf 14027432081) (lf 8523833403) (lf 3020201997))) (node (node (lf 11745239183) (lf 105015777091751) (lf 105180088500219139439820828) (lf 3293467)) (node (lf 10537361555) (lf 4228341815) (lf 15436906723) (lf 3178861)) (node (lf 125906229469349) (lf 1695949) (lf 69826438291503) (lf 1490998)) (node (lf 7449485359) (lf 6241820741) (lf 68726725247036) (lf 7449485359)))) (node (node (node (lf 565253) (lf 26941189333009) (lf 14564384981) (lf 141304358756543)) (node (lf 14161207443) (lf 4228358203) (lf 69825498701915) (lf 3244331)) (node (lf 990895282853224602) (lf 4161241136) (lf 61029942616103) (lf 98965710602256)) (node (lf 127005338443943) (lf 14832738445) (lf 2023603) (lf 126458870415456))) (node (node (lf 11208302727) (lf 11289668611578937106450) (lf 1843417) (lf 3187075)) (node (lf 1252030384766599174) (lf 4094124085) (lf 140202699612375) (lf 3211591)) (node (lf 999903581619568782) (lf 1026937276964839556) (lf 9076870067985174806694) (lf 125354795368476)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 16577650871) (lf 139654620758136))) (node (node (lf 1122437) (lf 101167217918116) (lf 53332555816989) (lf 3227925)) (node (lf 118209782145159) (lf 95509714816837451367415836) (lf 123710025113761) (lf 3342685)) (node (lf 1351717) (lf 15638077639) (lf 1117020816129425576) (lf 100067638165556)) (node (lf 12685025453) (lf 5839167571) (lf 16980598971) (lf 12685025453))) (node (node (lf 2951695233922430500872) (lf 9076653869361651925158) (lf 123709890977949) (lf 3244321)) (node (lf 12550627475) (lf 8523341871) (lf 55531981545509) (lf 3342701)) (node (lf 810742502202318980) (lf 1679437) (lf 140203773452495) (lf 117661971955796)) (node (lf 4228243471) (lf 118761551708356) (lf 141304224653501) (lf 4228243471))))) (node (node (node (node (lf 155653) (lf 11879702671) (lf 51682885648454) (lf 1139548160517701820)) (node (lf 7674566190327676371080) (lf 101717107974313) (lf 139103322218709) (lf 3227941)) (node (lf 2214830107) (lf 140200551866551) (lf 468429893160960036) (lf 3309935)) (node (lf 25841275035655) (lf 7315497029) (lf 139654017433774) (lf 136353669906516))) (node (node (lf 11074117765) (lf 3288670225) (lf 15101272279) (lf 9445881521099197104318)) (node (lf 5704491027) (lf 4501284810151336230938) (lf 69825364418639) (lf 3227955)) (node (lf 14966595735) (lf 1613893) (lf 495453140528414790) (lf 125353990062096)) (node (lf 819750800968704134) (lf 7449747535) (lf 1728691) (lf 1867876))) (node (node (lf 13355901063) (lf 12282388627) (lf 8255168603) (lf 3260675)) (node (lf 1237127) (lf 68723570860061) (lf 17114587351) (lf 3162443)) (node (lf 6509830173) (lf 1468229558850871302) (lf 66527500738601) (lf 139648446742556)) (node (lf 1532077) (lf 53331750412305) (lf 1121531562716496056) (lf 1532077))) (node (node (lf 95118293082253) (lf 34638307680279) (lf 53332555767837) (lf 3227927)) (node (lf 118759605141654) (lf 139100905971885) (lf 9445746397716005126304) (lf 3318163)) (node (lf 55528088969221) (lf 1044953874094915720) (lf 1639378441399271468) (lf 138550545711156)) (node (lf 15906218149) (lf 14698586323) (lf 68727732019293) (lf 15906218149)))) (node (node (node (lf 1204357) (lf 16040452263) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 1204243) (lf 136901614297257) (lf 139103322218653) (lf 3162407)) (node (lf 6241624093) (lf 17114325175) (lf 1062977070778040516) (lf 3195259)) (node (lf 56627600613383) (lf 14027432133) (lf 811091) (lf 125358687682646))) (node (node (lf 1543577607) (lf 1466419) (lf 15101272277) (lf 141304359002337)) (node (lf 5704687645) (lf 16845873339) (lf 15101321435) (lf 3277119)) (node (lf 14966546575) (lf 1459221259950268420) (lf 128108608413863) (lf 139647641436176)) (node (lf 26940786663461) (lf 7449862223) (lf 16712130775) (lf 1884262))) (node (node (lf 1188959098322862084) (lf 4094074931) (lf 14967070931) (lf 3350935)) (node (lf 14429642887) (lf 4094009373) (lf 53332690051105) (lf 3293515)) (node (lf 10805813393) (lf 15503909063) (lf 16712016103) (lf 117659019165736)) (node (lf 4094042157) (lf 14027448465) (lf 8389615707) (lf 4094042157))) (node (node (lf 918828892453732493) (lf 34088551858198) (lf 68725718556749) (lf 3162395)) (node (lf 1270046982634954770) (lf 1135011022429913260) (lf 6913040483) (lf 3228003)) (node (lf 99517413531813) (lf 745549) (lf 138554371571884) (lf 123157516910646)) (node (lf 1433647) (lf 14698569875) (lf 68727664902204) (lf 1433647)))) (node (node (node (lf 2483101701) (lf 8781505959783715618958) (lf 9076798002144061472918) (lf 141304358985967)) (node (lf 1812127763) (lf 16711622837) (lf 139103053652125) (lf 3326247)) (node (lf 121508719730829) (lf 4228259873) (lf 1062977070777794724) (lf 3342715)) (node (lf 10847144912193109417990) (lf 15906480325) (lf 2056439) (lf 138552827412566))) (node (node (lf 4764917767) (lf 3959873587) (lf 1777877) (lf 141304291852512)) (node (lf 1237015) (lf 16845856923) (lf 140202833862863) (lf 3293509)) (node (lf 855771900466610318) (lf 14295801989) (lf 8781695141208057757862) (lf 116558702215196)) (node (lf 468400752277356552) (lf 16040730831) (lf 17114783927) (lf 2031736))) (node (node (lf 1122439) (lf 103916265447589) (lf 1810525) (lf 3293449)) (node (lf 118209782145171) (lf 68723570810925) (lf 436900847076114464) (lf 3342673)) (node (lf 10805813393) (lf 127008023044231) (lf 136904835899561) (lf 1376296)) (node (lf 7315234853) (lf 15101206673) (lf 13946306041455445753914) (lf 7315234853))) (node (node (lf 13892722831) (lf 101717107859607) (lf 105181121531399715726917660) (lf 3326235)) (node (lf 12550643867) (lf 8523341883) (lf 1876069) (lf 3195245)) (node (lf 125906229502117) (lf 1794253) (lf 1648386740300070990) (lf 136351656640566)) (node (lf 4228243495) (lf 50583239802948) (lf 141304224768237) (lf 4228243495)))) (node (node (node (lf 4630814725) (lf 3288719377) (lf 136903762043093) (lf 140203773386943)) (node (lf 12013756563) (lf 4094124083) (lf 53332690001999) (lf 3260715)) (node (lf 990895282651873420) (lf 4161241120) (lf 57731273252903) (lf 100065222246416)) (node (lf 127005875314855) (lf 15906480269) (lf 2056403) (lf 1835104))) (node (node (lf 13355786375) (lf 12282405043) (lf 16711950553) (lf 3195139)) (node (lf 1252047976952643590) (lf 4094124061) (lf 14967070935) (lf 3227975)) (node (lf 999903581619536014) (lf 1630279) (lf 1908841) (lf 126454307012636)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 2039929) (lf 139654889193596))) (node (node (lf 11342585993) (lf 103366241173668) (lf 68725718605909) (lf 3277077)) (node (lf 12416376969) (lf 103916399665309) (lf 141302345474257) (lf 3211615)) (node (lf 29140078370853) (lf 15637995657) (lf 1941613) (lf 123157382692916)) (node (lf 11879686285) (lf 6107603027) (lf 17114816731) (lf 11879686285))) (node (node (lf 97316510998665) (lf 9076653869361651925142) (lf 139103053766869) (lf 3277089)) (node (lf 14698111123) (lf 69823216705591) (lf 59930430971973) (lf 3211631)) (node (lf 1026915284316102788) (lf 5436448837) (lf 140203773452463) (lf 123159530176596)) (node (lf 7449600047) (lf 120960574963908) (lf 139104127525053) (lf 7449600047))))) (node (node (node (node (lf 155655) (lf 16040468655) (lf 51682885648406) (lf 1153060608667254972)) (node (lf 7674638256168252850316) (lf 12416639157) (lf 123709890928797) (lf 3260709)) (node (lf 4093878299) (lf 17114325179) (lf 486445941139210276) (lf 3342703)) (node (lf 56628003282983) (lf 5167947789) (lf 1007715) (lf 138552693194836))) (node (node (lf 13221601413) (lf 11215841098488869093392) (lf 16711885015) (lf 9445881518900173848766)) (node (lf 5704687635) (lf 12819341499) (lf 12913288357932669026382) (lf 3277107)) (node (lf 14966841505) (lf 55531042086981) (lf 495453140528414758) (lf 126453501706256)) (node (lf 1035923583082487942) (lf 6375989319) (lf 1126035161941164210) (lf 136354743648356))) (node (node (lf 13356032135) (lf 12550824083) (lf 4501428942933745877018) (lf 3293443)) (node (lf 1499287) (lf 4094074925) (lf 17114587343) (lf 3195211)) (node (lf 6509830161) (lf 14430101703) (lf 136904835916005) (lf 98967321215016)) (node (lf 1532079) (lf 53331750395921) (lf 1153058409375531192) (lf 1532079))) (node (node (lf 112710479126669) (lf 30239992635415) (lf 68725987057741) (lf 3277079)) (node (lf 118759605059720) (lf 139100905971869) (lf 9445746397715736690848) (lf 3342687)) (node (lf 55528894341157) (lf 1044953874766020744) (lf 139104127590605) (lf 139650057355316)) (node (lf 12684992653) (lf 14295916691) (lf 68727731888189) (lf 12684992653)))) (node (node (node (lf 9798992004) (lf 12819226767) (lf 8191327264458147414166) (lf 69827176546366)) (node (lf 188435) (lf 16711622839) (lf 139103053717709) (lf 3211559)) (node (lf 3394471143134332141580) (lf 17114325167) (lf 1062977070778040484) (lf 3219847)) (node (lf 56628540203047) (lf 14832771277) (lf 811059) (lf 126458199326806))) (node (node (lf 2617319431) (lf 3691421747) (lf 136904298930389) (lf 141304358969569)) (node (lf 5704687621) (lf 12819325107) (lf 123710025162959) (lf 3350935)) (node (lf 14966841499) (lf 14295867589) (lf 131407143297191) (lf 92369446043676)) (node (lf 468400752277372964) (lf 6375989263) (lf 16712130743) (lf 136354877866086))) (node (node (lf 1188972292462395396) (lf 3557187621) (lf 14967070875) (lf 3178761)) (node (lf 14429905047) (lf 8389107757) (lf 53332689952801) (lf 3342667)) (node (lf 15100813469) (lf 14430036103) (lf 136904835915945) (lf 123156577386536)) (node (lf 7315267629) (lf 123709085573265) (lf 8389615675) (lf 7315267629))) (node (node (lf 918828892453707908) (lf 30239925518358) (lf 51132995575837) (lf 3195163)) (node (lf 1270064574820999186) (lf 1135011022429847708) (lf 194620404039779) (lf 3309923)) (node (lf 125905692598437) (lf 745551) (lf 1957999) (lf 125356540198966)) (node (lf 3288719399) (lf 981902380739747986) (lf 68727664771132) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 9076798001593970114710) (lf 141304358887647)) (node (lf 3422740499) (lf 16711622825) (lf 1826911) (lf 3162411)) (node (lf 846764701413228684) (lf 4094042145) (lf 1892455) (lf 85771570872336)) (node (lf 100617059377319) (lf 13758931085) (lf 2023651) (lf 139652339056726))) (node (node (lf 4765048839) (lf 3691405331) (lf 16711885013) (lf 141304157634784)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 15101321423) (lf 3342661)) (node (lf 999887088542466190) (lf 15369543813) (lf 9076843046387410583718) (lf 117658213859356)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 16577781975) (lf 2064508))) (node (node (lf 9731907717) (lf 846777897163571364) (lf 53332555817045) (lf 3326217)) (node (lf 14429642887) (lf 68723570810909) (lf 53332622835744) (lf 3178845)) (node (lf 15100813469) (lf 1035945575865442438) (lf 15638241449) (lf 138549740404776)) (node (lf 7315365933) (lf 1008921229322190992) (lf 17114833147) (lf 7315365933))) (node (node (lf 13892968591) (lf 105015642742935) (lf 123709890978005) (lf 3178785)) (node (lf 14698127515) (lf 4228309039) (lf 59930162520133) (lf 3244397)) (node (lf 125905692565637) (lf 1794255) (lf 1648378493358686254) (lf 138550679928886)) (node (lf 3154436111) (lf 990910679573217476) (lf 141304224768221) (lf 3154436111)))) (node (node (node (lf 9463472261) (lf 3288703017) (lf 14564384981) (lf 9445881521099734106334)) (node (lf 14161240211) (lf 8254890043) (lf 69825498701911) (lf 3309867)) (node (lf 990895282853224588) (lf 34088887386144) (lf 61029808365639) (lf 116557896908816)) (node (lf 127004935774343) (lf 1695823) (lf 2056371) (lf 136354475212896))) (node (node (lf 10134610055) (lf 12550840499) (lf 2040025) (lf 3219847)) (node (lf 1237139) (lf 8389107771) (lf 17114587355) (lf 3260743)) (node (lf 999903581216882830) (lf 56630687948871) (lf 66527500755045) (lf 1277980)) (node (lf 483373) (lf 16040714383) (lf 141303956054201) (lf 483373))) (node (node (lf 1187977) (lf 103366442524836) (lf 51133398294557) (lf 3293461)) (node (lf 14564139159) (lf 139100906021045) (lf 9445746397716005191888) (lf 3244383)) (node (lf 55528357437477) (lf 1044953874766020804) (lf 68726792429645) (lf 125356405981236)) (node (lf 15906250925) (lf 6107619411) (lf 17114816699) (lf 15906250925))) (node (node (lf 114908697043081) (lf 9076626847213796245654) (lf 121510733455517) (lf 3293473)) (node (lf 14698373275) (lf 69823216672815) (lf 59930162274341) (lf 3244399)) (node (lf 1026919682631049348) (lf 6241787981) (lf 140203773255855) (lf 125358553464916)) (node (lf 4058562945784431820814) (lf 120960776315076) (lf 1153060609606910172) (lf 4058562945784431820814))))) (node (node (node (node (lf 141838207991812) (lf 12819226791) (lf 47834259308566) (lf 2089087)) (node (lf 7674638256168252850312) (lf 136901614297269) (lf 139103322218701) (lf 3309861)) (node (lf 4093911069) (lf 12819292335) (lf 130307766132933) (lf 3252619)) (node (lf 30239321546759) (lf 7315628109) (lf 1007699) (lf 139652204838996))) (node (node (lf 13221798021) (lf 97318524493969) (lf 1777879) (lf 9408965512754617893054)) (node (lf 3557007365) (lf 12685107379) (lf 123710025195735) (lf 3309875)) (node (lf 14966546583) (lf 55531042021381) (lf 468430992672604198) (lf 1179664)) (node (lf 1035927981531652230) (lf 7449731143) (lf 17114800375) (lf 138553766936676))) (node (node (lf 7305658333200028598407) (lf 837769598330101906) (lf 14967087323) (lf 3318163)) (node (lf 1761431) (lf 4094074909) (lf 9371954918371161194702) (lf 3244363)) (node (lf 1297089471455658000) (lf 15503843527) (lf 15638257893) (lf 100066832859176)) (node (lf 12483674284) (lf 1513254010252525584) (lf 2056315) (lf 12483674284))) (node (node (lf 112711552966797) (lf 34638307581975) (lf 53332555702301) (lf 3293463)) (node (lf 972878685320429704) (lf 139100905906333) (lf 9445746396616225063072) (lf 3162467)) (node (lf 10773348923201055662084) (lf 1044953874766004360) (lf 139104127590573) (lf 116560447045686)) (node (lf 15906349229) (lf 14698602707) (lf 68726792364093) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 9076798002144061571222) (lf 69827176415294)) (node (lf 417811) (lf 12416622761) (lf 121510330736797) (lf 3227943)) (node (lf 103914386186381) (lf 1144019321196298414) (lf 1044961022799544484) (lf 3277179)) (node (lf 56628540137479) (lf 15906513101) (lf 679987) (lf 1753174))) (node (node (lf 4764803079) (lf 3959857203) (lf 15101272277) (lf 141304224751841)) (node (lf 1243022086335774724) (lf 12819325083) (lf 140202833862871) (lf 3178821)) (node (lf 12819030159) (lf 15369609413) (lf 9076870068535266394310) (lf 98966515908636)) (node (lf 468396903785332744) (lf 14027448519) (lf 17114783975) (lf 138553901154406))) (node (node (lf 9731907719) (lf 4094074917) (lf 14698569883) (lf 3211529)) (node (lf 12282159251) (lf 8389107741) (lf 53332622934096) (lf 3211601)) (node (lf 1319057) (lf 15503777927) (lf 15638257833) (lf 125355600674856)) (node (lf 4094009381) (lf 15101206733) (lf 8523833435) (lf 4094009381))) (node (node (lf 9731956871) (lf 34088551759894) (lf 68725718556701) (lf 3244315)) (node (lf 1270064576834265106) (lf 1564735) (lf 15504023779) (lf 3342691)) (node (lf 99517145063557) (lf 181425459019852) (lf 69826438291535) (lf 126456051843126)) (node (lf 4228259887) (lf 1744981) (lf 563017030879117372) (lf 4228259887)))) (node (node (node (lf 303109) (lf 3288719401) (lf 123709622509781) (lf 141304358887615)) (node (lf 12013723795) (lf 1116994424628740264) (lf 53332690034775) (lf 3195179)) (node (lf 990879889489084556) (lf 34088887386144) (lf 61029942616135) (lf 92368640737296)) (node (lf 96218610196615) (lf 15906611405) (lf 2023635) (lf 125359358771296))) (node (node (lf 10134560903) (lf 3959840787) (lf 16711950553) (lf 3162371)) (node (lf 47832446984199) (lf 1548349) (lf 17114603743) (lf 3162439)) (node (lf 999903581619568790) (lf 125908377182341) (lf 9076870068535266164902) (lf 123155772080156)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 16577781943) (lf 2080894))) (node (node (lf 11342520453) (lf 103366442524850) (lf 68725987057755) (lf 3178773)) (node (lf 14429905047) (lf 68723570745373) (lf 53332488618016) (lf 3277149)) (node (lf 15100813457) (lf 14027382981) (lf 16712016041) (lf 139649252048936)) (node (lf 11879686309) (lf 1728595) (lf 16980599003) (lf 11879686309))) (node (node (lf 927837190414786694) (lf 7010591510958326464662) (lf 139103322218715) (lf 3211553)) (node (lf 120407060603027) (lf 8523341879) (lf 59930162520101) (lf 3309933)) (node (lf 125906229436549) (lf 14631420108) (lf 1648386740299874350) (lf 139650191573046)) (node (lf 7449468967) (lf 120960776315090) (lf 141304224653533) (lf 7449468967)))) (node (node (node (lf 11074084997) (lf 26941055115281) (lf 15101272279) (lf 9445881521099734106302)) (node (lf 945853788618670227) (lf 4228341811) (lf 69825498701903) (lf 3326251)) (node (lf 10805797015) (lf 4161142816) (lf 56631493189671) (lf 117657408552976)) (node (lf 127005875364007) (lf 5436465223) (lf 1859795) (lf 138553498501216))) (node (node (lf 11208351879) (lf 12148170899) (lf 1794139) (lf 3227907)) (node (lf 12282159251) (lf 33539064504349) (lf 140202699579599) (lf 3293511)) (node (lf 1318945) (lf 56630687883271) (lf 57731273498665) (lf 136349911810076)) (node (lf 163831125229612) (lf 8781650092566125265038) (lf 1153058410315186392) (lf 163831125229612))) (node (node (lf 1384585) (lf 1499191) (lf 53332555767885) (lf 3326229)) (node (lf 101165808402568) (lf 139100906021021) (lf 8302034753247350751392) (lf 3277151)) (node (lf 29139809902597) (lf 972891882010476680) (lf 68726792429613) (lf 126455917625396)) (node (lf 12684992677) (lf 5839151123) (lf 16846119099) (lf 12684992677))) (node (node (lf 114910844559501) (lf 9076653869361651826838) (lf 139103053766813) (lf 3178789)) (node (lf 981886983818403986) (lf 11732696719070832541742) (lf 486445941139456068) (lf 3260783)) (node (lf 1368103) (lf 7315529805) (lf 139654017630414) (lf 126458065109076)) (node (lf 11879702695) (lf 1761367) (lf 1153060609606910140) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef619e849b0805 0x13c3dfc0550019 0x9dc2cc827e8f83 0x9fe11d827a84ef) (w 0x10123e1c5c90c1d 0x161c1f947c587b2 0x161c30747c78bd2 0x4ec02183be8f93)) (q (w 0x1f2e1008205096a 0x323e6c54f06c1 0x1a23e7c05300b2 0x12fc2054395872a) (w 0x163413647d18b62 0x60413447d38a4e 0x1a640b381bf05fa 0x18fc31c86410cfe))) (q (q (w 0x1da3eac0070c6e 0x111c1bb47d78422 0x45608a81190732 0xe662cc85a10a61) (w 0xdda3ecc58904d5 0x1f7625a87db8956 0xfda3efc58f0809 0x1f8e2fe87e18b36)) (q (w 0x17f23f2c22d04d5 0x16c420747e78baa 0x323f5c0c70fd3 0x104a3f6c0bd0186) (w 0xd14206c40d0b2e 0xccc1fc4413895a 0x1fc631487e68fdf 0x1e0a3f9c15101cd)))) (q (q (q (w 0x1e723fac43d0866 0x1b123fbc43d0872 0x175430047f98e1a 0x175417186008ff7) (w 0x10cc3bd47fd8c56 0x18a42df47ff8872 0x10e421387889003 0x201618582769007)) (q (w 0x201e2d9830b04f5 0x14d2404c5550a15 0xd2c208480b8696 0x203e258840e901b) (w 0xfd2408c5870c15 0x17542ff4813865a 0x205e0b581c6902b 0x1d9a40cc34d0819))) (q (q (w 0xbdc307481b8866 0x207e31587fa903b 0x2e2336c70d0cd9 0x52409948218cc2) (w 0x209633080ba9047 0x7d60fc81f504d1 0x4d20fcc32d07f9 0x10e439b48278292)) (q (w 0x134e24a84d29053 0x1b2a323c6470ccd 0x6fc1b7869d0dc6 0x20ae2d685c08ccf) (w 0x170a416c23f04ad 0xd34006482f8aae 0x6fc325869e9063 0x20ce1f083f68d3f))))) (q (q (q (q (w 0x140a41ac5b304f5 0xb9430048378b1a 0x1fae26187ea9073 0xfda331c7070cc5) (w 0x123c1bb483b8922 0xa243ac483d88fa 0xa143a3483f8e8a 0x1cc241fc83f051e)) (q (w 0xd92420c72d0512 0x19a2421c3630716 0x75c0e346698c96 0xcb424783fc908b) (w 0x12442ea8838908f 0x212e17282569093 0x2062181c303038d 0x12c4206484d894e))) (q (q (w 0x21462e7860e909f 0x9f2429c5d708a1 0x11fc1bb48558b66 0x1a7634e81be90af) (w 0x139242cc5a70b81 0x20e242dc151096e 0x3dc228485d8916 0x1f2420240f787d6)) (q (w 0x21862dc827c90bf 0x32425c23b1095 0x17b2431c0c9017e 0xff2432c46905aa) (w 0x1f3c1968367071a 0x219e1f183e506ee 0x11ec22486270c61 0xfdc1968377088e)))) (q (q (q (w 0x382223c86707f2 0xb24128444980ba 0x189a434c22d10cf 0x21ae26187eb0b36) (w 0x1d9a436c5c90bd9 0x17d42d2486f851a 0x21c617b82688beb 0x38c05f87cf01d1)) (q (w 0x21d61c9856a90e7 0xed443bc44d098d 0x111a43cc13b0266 0x111e296852b068e) (w 0xdda43dc3310a1d 0x1fe437d487d87c6 0x21fe2ba87f986de 0x127443885891039))) (q (q (w 0x220e2ea861c9103 0x1a64442c7070c7d 0x78c2b54887800e 0x71a444c50b0a1e) (w 0x1b1a445c2dd05c6 0x22161b78007110a 0x1c31d863d1041 0x20862ce86268c7b)) (q (w 0x1b1a446c22d04a1 0x1614280488f8e0e 0x224e11d82589123 0x114244ac49d0805) (w 0x142a44bc0f508fe 0x8b413448998aca 0xb7c17381c69137 0x215e249885685bf)))))) (q (q (q (q (q (w 0xc3a44ec1610a05 0xabe09d8135055e 0x27a324c64b0c91 0x162c27f464b847e) (w 0x77c0e3489f87e6 0x9fc12c82570602 0x9042d248a18476 0xfcc191850a9147)) (q (w 0x229e0b081ac914b 0x17a2454c241038d 0xbdc44d48ab8b92 0x22be16485ec915b) (w 0x1e02458c4310b7d 0x17740e348b38862 0x22de4408770916b 0x22ba45cc4bb081d))) (q (q (w 0x18fc00348af8b92 0x3cc09b46418c82 0x22f61ec88949177 0x17a245fc69f0e09) (w 0x22a413d48c18706 0x8ec12a48c3833e 0x231e0cc81c6918b 0x6fa443c887037d)) (q (w 0x161427f46998d32 0x232e363836e9193 0xb6e17082db038d 0xfcc170c5870bd9) (w 0x1e9c31487a8919b 0x234631487b4919f 0x3d422848d38f6e 0x235e2ed84bd11ab)))) (q (q (q (w 0x91a46cc1df04ad 0x3cc15a409b8136 0x2376143827e91b7 0x183a46fc5670a19) (w 0x238e43888e18b12 0x18de31c8637000d 0x102231cc46309a1 0xc2c31348e58166)) (q (w 0x176c25e862691cf 0x23ae264863091d3 0x187a476c5e111a5 0xf6420348ef8baa) (w 0x15d417988be91e3 0x23ce305860f03f6 0x1e3a47ac22d04d9 0x10c42e148b7916e))) (q (q (w 0x23e616485ea91ef 0x17b247dc0f10231 0x1c2433548fd8b12 0x23fe078809e8cd7) (w 0x240e1f289018486 0x16fa482c43d0b85 0x31406f4907887a 0x242e02a80829213)) (q (w 0x16a4295828d1209 0x243e07a8118921b 0x10f42df88b711a5 0x24341a5852b0b52) (w 0x178447548b782fe 0x22fc2ba48eb916e 0x244614a88f6921b 0x244e0d18207088d))))) (q (q (q (q (w 0xace15982b10b49 0x242a439c28d10e5 0xaa4175490b80c2 0x3c402b800c8553) (w 0x101c059813501be 0x81c18581a3052a 0x17b248ac0450676 0x245248bc6270b8e)) (q (w 0x11448b820700ee 0x17c07440778592 0x245e21e8295122b 0x1f3a48cc43d10e5) (w 0x2cc08a80e101e2 0x7040e2840705d6 0x1dc48b89190346 0x16a438a8347087a))) (q (q (w 0x178429680450676 0x50c09f8249116e 0x23a41bb4077828a 0x824103808707a2) (w 0x68a08ac05d03fe 0x10f448b80e9051a 0x16a41a3805d022a 0x1dc08ac52d008a)) (q (w 0x23ac3c783d908c2 0x101a03bc13f116e 0x53c08a42098166 0x88c190411591d6) (w 0x1dc405b840685d7 0x1cf400381491232 0xfcc0558019014a 0xdbc36387070c7e)))) (q (q (q (w 0xf141e184d1092e 0x118419d872709ae 0x1e3c03b811507b2 0x161c2014077916e) (w 0x18fe47b8780822b 0x81c223c4470f01 0x16a414a85bd0346 0x97c03b84c9008a)) (q (w 0x1dc29585a90c7e 0xc2c41088068c7f 0x16a447b8767018a 0x21ba363c52d0a56) (w 0xa3414a85bd1226 0x1142d4863f0d8e 0x18fe03b88eb0992 0x1dc26485a9088d))) (q (q (w 0x18fc21e88eb0c32 0x68c103886a80ef 0x10a42e1828d052a 0x16a44758077008a) (w 0x170a03bc52d0a56 0xa4c3b044478526 0x1de03b87608c33 0x16a403b843d088d)) (q (w 0x172440e40778a56 0x241a363c49d0c7f 0x1de2d4852b00ee 0x111a295c4370b7d) (w 0xc8c1fe48218876 0x21be1f083f890d7 0x4e245bc149122d 0x13bc29a407580ea))))))) (q (q (q (q (q (q (w 0x472474c5a90a8a 0x15ec0e348eb80c6 0xf9c253840a9227 0x10c022827c9233) (w 0x24761db85829237 0x247e2b785710ccd 0x14c2490c58b0a4d 0x152c2e1492389de)) (q (w 0x3a400f8258924b 0x24a61e784e6924f 0x156c2ff492b890e 0x24b602c80e88bff) (w 0x24be2b6833b0a71 0x101a498c0710425 0x3cc08c49219242 0x9d402081a29267))) (q (q (w 0x8044224275840e 0x24d601d8534908b 0x14d249bc5a104a9 0x168412c49398b5e) (w 0x192632480069277 0x1e8a49ec4af0819 0x1c409d493f8a86 0xc0e18483029283)) (q (w 0x9624a1c1c505d9 0x82c13c494582ee 0x9fc103827c928f 0x13ac29249498476) (w 0x25362db827e9297 0x9624a7c34f06c9 0x12bc3f448d991b2 0x254611187268fd3)))) (q (q (q (w 0x22824a9c4eb0a4d 0x1cc1df48a19292 0x255e198817a92ab 0xfda4acc04104f1) (w 0x1724306495b8906 0x1dd4167873092bb 0xdbc44786b092bf 0x314403488f8656)) (q (w 0xc1431049618476 0x18924b1c8b5038e 0x1f5a311c6230b26 0x941ca4625877a) (w 0x104e20f8412872b 0x26a3ebc5ad11b9 0xa144b0409b8562 0x23760a9890a8563))) (q (q (w 0x1f2a461c5b71185 0x191400347cb8406 0x18ee31d80068c8b 0x6fa003c643000d) (w 0x1a5c0df46438d2a 0x6fe34d81be8d2b 0x8e234bc6a30471 0x1a9c11c469b8d4a)) (q (w 0x1a8e361836e8473 0xdba352c6c506dd 0x1b2c1b746a78d92 0xdbe366836e8d87) (w 0x13b2362c6eb09d9 0x1ba427646c98dde 0x1b3637684ec8d97 0x174a276c6e709d9))))) (q (q (q (q (w 0x1c4c2e946e78e1e 0x1bae38585d28dd3 0x1a2a2e9c7110ba5 0x1c2435b468b8e12) (w 0x190e38486428d6f 0x13b2351c7090d45 0x1c3434044ed8e12 0x1bb638686f28d03)) (q (w 0x1a5231dc70d0c75 0x1c3435246958e1a 0x1b2e38686ca8d4b 0x1942375c70d0dd5) (w 0x1c1c32c46518e0e 0x1a0e38386828cb3 0x1ac2347c7070d1d 0x1c1c35d46b18e0e))) (q (q (w 0x1a5e38386968d77 0x1a12362c7070d89 0x1c0437f46858e02 0x1af638086bc8ddf) (w 0x6fa003c701000d 0x1c0435341bf8e02 0x194e37186528d4f 0x19c232ec6e30cb9)) (q (w 0x1b8c33e46718dc6 0x1ace37186b28cfb 0x1b4235fc6e30d7d 0x1b8c37046d18dc6) (w 0x191637186448dc3 0x1a22361c6e30d85 0x1ab433946898d5a 0x1a4e35686928ce7)))) (q (q (q (w 0x197a32ac6ad0ca9 0x230c13b465f8d5a 0x17c42ad85108d5b 0xfe4229859f0dc7) (w 0x58428246f387fa 0x58441b82508dff 0xf94199800c8e03 0x1c1e24183f707fa)) (q (w 0x1c2616382c90e81 0x96446c801f02f5 0x1c362db85348e17 0x12cc1bb470f8336) (w 0x1c4e0f386008e23 0xe4c2cd88378ad2 0x120c3f183f707fa 0x236417682569187))) (q (q (w 0x20d2176c59d0bba 0xb1c19045dd8606 0x7341c186669217 0x324b0c5010a06) (w 0x5bc12c49658192 0x25a629e87aa92cf 0x25ae16482cf0e5d 0x3241bc8370bf9)) (q (w 0x25be1fb896d87ca 0x20724b8c32307f5 0x78c2b449738ba2 0x6140c5888692eb) (w 0x25e62ea862092ef 0x3b2428c49910a1 0x6244a540938126 0x25f611e88da92f7)))))) (q (q (q (q (q (w 0x175c25d83e7112d 0xfa4068809e912f 0x2606078823f12ff 0x13424c1c23504d5) (w 0x261e22a89858932 0x16424c4c4b906ed 0x6fc354498b89ea 0x34400642d985b2)) (q (w 0x261622c89848d53 0x102a4c6c41907ed 0x624293498f8986 0x264e1a4835e9323) (w 0x204a3e8c3450fa1 0x12ec1bb4813891a 0x162413449958982 0x26660c3826c932f))) (q (q (w 0x103240cc0d51031 0x17342f6499b8982 0x189a4cfc2c3133b 0x35400649a18b62) (w 0x26324d2c0d11347 0x7c4306498d87c2 0x7c430849a783de 0x1a9436749a983de)) (q (w 0x1bc42b146cf878e 0x269a4d5c1cd0d46 0x265e0f781ed132e 0x158a4d6c0190a09) (w 0xd141bb49af839a 0xca432486b49363 0x106420749b38032 0xc1c49849b587c2)))) (q (q (q (w 0x26de18589789263 0x149a4d6c1631359 0x7b413749b98b1a 0x7bc13449bb83de) (w 0x26fe2758590937b 0x227a4e0c1cb0be1 0xf1a4e1c55d064a 0xaf44ce49c58da2)) (q (w 0x149e0198526938f 0x27260f881ed1295 0x149a4e5c4eb0a01 0xdec19445278062) (w 0x273e1778268939b 0xe061c083870a09 0x141612d859d0c01 0x27464d7869f0df1))) (q (q (w 0xbcc4e9c5d10c1d 0x275e1c384fe93ab 0x149a4ecc34b0a5d 0xbc434c49db89d6) (w 0x277e2ad85fc93bb 0x127c26a83a30c15 0x2786179831a8747 0x13de2f184f70b21)) (q (w 0x6ba464c8c90bd5 0xe0c1b749e3802e 0x27060e689c093cb 0x279e1f084191019) (w 0x227e1bd837f113d 0x18324f4c4fd0be1 0x124439449eb8ba2 0xdfc33349ed8e2a))))) (q (q (q (q (w 0x278615e89e093df 0x27c610b821d0d39 0xc6a4f9c2f9063d 0x15742f842ff85fe) (w 0xd3406c841093eb 0xaec18d49f78b72 0x27ee4ea866693f3 0xfca082c1050889)) (q (w 0x1c0c2ba43db87b6 0x2cc19d840c93fb 0x11a416785ec93ff 0x127c24c86c29403) (w 0xf8420d83f69407 0x28162b686108837 0x135a503c46109a1 0x11a42684a09878a))) (q (q (w 0x10542cf85349417 0x283e1f087ee941b 0x102a508c34b0819 0xd8a509c3450982) (w 0x68a50ac8430672 0x285e29a852f0416 0xf5250cc3e706ed 0xd9250dc3651086)) (q (w 0xd7250dca1b0762 0x5ea50ec3650042 0x12544714a1f91b2 0x288e10785809443) (w 0x10322ffc2b70bfd 0x3206cc34d01b2 0x17243054a2587d2 0x28a61d98582944f)))) (q (q (q (w 0x1bda1a0c0350681 0x28ae2b0832b0d66 0x1f1a516c1d50032 0x9a23e3c55d064a) (w 0x9b2517c2f5031a 0x156c2f84a31831e 0x28d625c840a9467 0x1614313856d0a49)) (q (w 0x158251bc5ed0b8e 0x1b251cc6430de2 0x1b60428087003a 0x139251dc1430c71) (w 0x28fe25a8a3d8792 0x2162520c62f0b81 0xfb42d248598c5a 0x10ec2d68a409487))) (q (q (w 0x291e24183fc948b 0x203e21180c7101d 0x39249ac0391269 0x103a524c27d0072) (w 0x14c0064a4b819a 0x2f406187be949b 0x53c06180e68f7f 0x2f40064a4f809e)) (q (w 0x294e22984d094a3 0x2956071803701d1 0x143a4abc33312ad 0x1abc1954a579276) (w 0x18943134a598c6e 0x287e50f825894b7 0x14c252dc59d14b5 0x142a03bc52f00ee)))))))) (q (q (q (q (q (q (q (w 0x251a52ec54509de 0x255c1fe4947841e 0x25643eb49578862 0x1da3ebc23b0b5a) (w 0x1de2d4854509de 0xfd2492c4251249 0x20ca4acc42b0662 0x49c08b4833882e)) (q (w 0x125c26841238246 0x27041904a5f88ae 0x13bc2d249c1859a 0x188c108813a94c3) (w 0x299621783f694c7 0x1b9a533c33307f9 0xf4c26f46e7837e 0x29a621c84e087a7))) (q (q (w 0x16bc2bc83470a5d 0xa3c0b8825c94d7 0xf8420e87ea94db 0x29c61e484de94df) (w 0xfe2539c4b30c45 0x78c0bc4a758662 0x20362da880c94ef 0xd8a53cc50907f5)) (q (w 0x12443014a7b8696 0x29fe2b2860294fb 0x382417c295105d 0x38200ec11d003a) (w 0xd142084a8180b2 0x11260a784489507 0x2a160a7805b01bd 0x152c543c5a90b7d)))) (q (q (q (w 0x2a2e216895a9513 0xe461fb839107f1 0xc6a112c6a10449 0x88c18f46a18592) (w 0xd2c2a58842951b 0x2a462a885be951f 0x2a1a549c2f70c19 0xe4c2b44a958a8a)) (q (w 0x10341d88a18952f 0x10941b288430822 0x14d401c80410b56 0x28a651483649433) (w 0x9aa54cc14d09c1 0x16fa54dc22d05ee 0x1f8c52385970a0e 0x187451186208a0f))) (q (q (w 0x62444047e38b4e 0x20be21e882e9103 0x288e12881590de5 0x2a761f084191025) (w 0x2a7e1f0841d1075 0xc7a550c4c11031 0x1f2c0434aa38282 0x2a9602980e08f97)) (q (w 0x2062553c22d0b21 0x137a40cc4b1083e 0xcbc1af4aa9879e 0xcc41fe4aab879e) (w 0x104c4268376955b 0x14c065834d1556 0x21360f4856a869b 0x137a555c3e514e9))))) (q (q (q (q (w 0x129c4294aaf896a 0x2ac617b831890a7 0xe3c1fa859b0bf9 0x79c2b54ab38716) (w 0x2ade2a685c2956b 0x203255cc2c90be1 0x286450b4abb87d2 0x28662a5834b0b56)) (q (w 0x17c3854abd89de 0x2b060ac8512957f 0xc6a561c34706c9 0x10cc5564ac58286) (w 0x2b1e23083f2955b 0x22e2564c43307ed 0xa342e148b987ce 0x2b361f3840e9597))) (q (q (w 0x167c2878a770a15 0x2b3e163831a94ef 0x239a524c0c91491 0x18a42e048e78b66) (w 0x2b4e0cd827c95a3 0x2b2a56ac15101c5 0x2b2e21e85ad0aa2 0xc6255fcabf01c9)) (q (w 0x1a3c0c94ad78542 0x2b6e0f0817895b3 0x95a56ec2a10635 0x5c44494adf8506) (w 0xc144be4ae18506 0x103c1a98a2492fb 0x221a1a9c5b5081a 0x28bc13682f1011a)))) (q (q (q (w 0x8f412a4a2584d2 0x16dc13c4ae382e2 0x24162d4890495cb 0x279a573c5af0a5d) (w 0x16dc45149e78b6a 0xbec17e86669147 0x2bae013817895d3 0x19224aac3cb12a9)) (q (w 0x2332576c0a5015a 0xf9c4294aef88c2 0xf3c1bb485388ee 0xa940e34af18792) (w 0x18042fe81e715e7 0x16c41f38a3495eb 0x2bde2e48864946b 0x37a57cc2d30bd9))) (q (q (w 0x74c51c4afb80ba 0x17b42f5838709ee 0x2dc4cc816695fb 0x1a7434c86450d06) (w 0x2bb422186e895ff 0xf6428f85910f8a 0x2c0e0e985f09603 0x19141b7869d08d6)) (q (w 0x94405680a515da 0x164422183a51602 0x1f141ec88f10a3e 0xb1416486e69603) (w 0x147c2c884431602 0x1b9e3e288f107b2 0x2c0610883bd0b01 0x2c0e1698b0304a1)))))) (q (q (q (q (q (w 0x2dc1368035080d 0x2c1e1cf8342960b 0x217e17b849d10bd 0x2162584c43107ed) (w 0x114c43648598876 0x283e20c8a0e9617 0x1fba586c2cf0635 0x67c4914b0f8866)) (q (w 0x204640884049247 0x962588c4831319 0x10f42e24b138b46 0x237a58bc557162b) (w 0x13bc4ec4b1982e6 0x172424e860a93b3 0x2c762b085ea9637 0x2c7e064805101bd))) (q (q (w 0x822590c33107f5 0xd9a104c3d70676 0x142a591c50b071e 0x7a42b44b25871e) (w 0x10e448a4b278736 0x37a595c2891653 0x1ae41a14b2d80be 0x29161468a44965f)) (q (w 0x382598c4b709c1 0x161c44a4b3380be 0x248a59ac3a3073e 0x90446d49238b6e) (w 0x2ce619d8362966f 0x203255dc0c11575 0xe6c4264b3b884e 0x1f5e14387d6909b)))) (q (q (q (w 0x2aaa568c5a715a1 0x109c55d4aab8866 0x254e29e89529577 0x276a59ec53d1295) (w 0x16a44924b3f8a7a 0x2a3e2128a8e924b 0x2982559c38d1565 0x152c4824a618b52)) (q (w 0x2c7e1448b1e920b 0xbb2383c42b0e0d 0x14f44e542ed8baa 0x1f1e23587c69683) (w 0x14da1a6c4270699 0x25ea299c5330b2a 0x11ac4e145378a7e 0x227e1be889e92f7))) (q (q (w 0x270e22a845f06dd 0x29e244ec4eb1139 0x180430285050b36 0xfea53cc2e50922) (w 0x18142cd81e3152e 0x124417288390a0a 0x1814593811c8a0b 0x23429388869073)) (q (w 0x6b412881ef0532 0x624116889b04da 0x6b40e582508a4f 0x149e0c4822d0a4e) (w 0x149a4e4c9c90359 0x62429f81af0022 0x220a293c16109d6 0xa1c4154b278c56))))) (q (q (q (q (w 0x26de2d989b69057 0x2d0e14c829b04d1 0x1d8c3ba82b10f75 0x1a9436d84a4968b) (w 0x4f40a480fe968f 0x116c1f940ff8276 0x2d263248a5906de 0x2d2e05a823504d9)) (q (w 0x230623588c107e5 0x2d3631b8657015d 0x5a25a7c28f1659 0x15ec3134b518392) (w 0x2d56314888296a7 0x2d5e05a80b71699 0x17b256fc23b15bd 0xc3403a4b59859a))) (q (q (w 0x8340f28af280eb 0x4dc41381170232 0x9a401880ba841b 0x1142064af384d6) (w 0xec2064b5b8082 0x3441a94b5d806e 0x2462005c00b0962 0x183248cc5b50696)) (q (w 0x1b041a14b5f8fb2 0x2d8e31589b696c3 0x2d9641b85670bf9 0x2d9e26a837d09a1) (w 0x2da621a841d0f21 0x6425b5c0b30809 0x1dd25b6c6450d22 0x1a9c36b4b6f8512)))) (q (q (q (w 0x1b5e2a389d88d4f 0x88636782210ccd 0x19324ecc28d1209 0x19143434b718c6e) (w 0x10845204b7382ce 0x2dde24e84d096eb 0x27c25bcc39f1109 0x2dee18d832105e2)) (q (w 0x1492505c1431415 0x103a5bec26d0b1a 0x2dfe1f485b901a6 0x16842cc854f0a61) (w 0x7a40f3811c9703 0x2e1646385329707 0x3824a4c2851291 0x11c25aec0cb16ba))) (q (q (w 0x2dca238c6a30daa 0x23125b9c251002e 0x2345a64b878506 0x126c24b88ca9713) (w 0x2e360f885749717 0x9dc2ee81951151 0x22a614289448bbb 0x2b4a5c7c3030c4d)) (q (w 0x10cc1fe4ad38b6e 0x1aec1a14b918666 0x62444d4b939196 0x2e5e05b8884972b) (w 0x2d825ccc1890361 0xcec4724b618c92 0x2bac28548e58502 0x2d42024aeb8a1a))))))) (q (q (q (q (q (q (w 0x2e7614282589737 0x287e11d8285143d 0x1fca5cfc63d080d 0x31413b4ba1818a) (w 0xfca5d2c2891747 0x10c1aa4ba788a6 0x2eae200826e9753 0x7542804bad92a6)) (q (w 0x26e44384baf839e 0xb3433349b98312 0x20925d9c2bd1763 0x12a412c2350c76) (w 0x2dc4904b7196e2 0x116c2f44921867e 0x31c2064bb58b96 0x2ee610a831e976f))) (q (q (w 0x18f212ac59904a9 0x2eac4714bbb814a 0x2eae0c482f71372 0x247a5dec5c90bd5) (w 0x12742674bbf88ae 0x2f0e1ec83f29783 0x5445e2c0c701c5 0x2f260b08250978f)) (q (w 0x182a5e5c22f04a1 0x6ca5e6c49f0ade 0x23fa5e7c15d043a 0xf945e8c243019e) (w 0x58c193850297a7 0x62c19f895297ab 0x1b5e2da86d697af 0x2f662e584410bd1)))) (q (q (q (w 0x137a5edc2ef0c45 0x3b41514bdd8856 0x2f8634a868c97bf 0x6425f1c2ef0635) (w 0xbcc34e4be197c2 0x50418d4be585f2 0x2fa659f88f097cf 0x2ca25f5c3d91181)) (q (w 0x88c4854bed851e 0x2fc62c2852497df 0x28225f9c1891695 0x2dc3204a0988ca) (w 0x2fde0d5889a97eb 0x63c4904bf98632 0x7cc0fd852497f7 0x2bcc003866497fb))) (q (q (w 0x2ffe0a28a8c95e7 0x6c2600c4271665 0x300e1a1802f006a 0xb2c5f24c05880e) (w 0xcc5c44c078642 0xf643e284031813 0x300c04688f09817 0x232c32f86bb015e)) (q (w 0x58c0d94c0d86de 0x12dc5b14c0f8022 0x30465c9840696c7 0x41e18f81070631) (w 0x972609c3a5080d 0x2dc3244c1585b6 0x306652c83f2982f 0xdbc195844107b5))))) (q (q (q (q (w 0xac4784c1b8d6a 0x62e0c5833f0362 0x275e19289d707e5 0x11ca60ec5770a49) (w 0xe9c51346a78d4e 0x2fa619f8be8983f 0x100a610c36d08e5 0x2e344f54b07960e)) (q (w 0x1a645f284a31847 0x1bf46118698984b 0x275c2c2860c8dfb 0x308e382836f171a) (w 0x1bec2c689d70d49 0x27ac2e885750546 0x308c339869f01da 0x116c2e585ec81db))) (q (q (w 0x3b60768b468ce7 0x13441cf84551195 0xf6426a840316ce 0x309e2af85ea9847) (w 0x2212614c32507e5 0x8e2615c1891696 0x7b40c9429f853e 0x6ba616c1af0366)) (q (w 0x1b542394c2f806a 0x1b562e68b1c88e7 0x116c35186670de2 0x30c62e685ea963b) (w 0x11ce3518b1d08e5 0x2d8236ac2bd0da9 0xbdc5d5826f030e 0x30ce1ec8407074a)))) (q (q (q (w 0x6245cc8b51035d 0x30d63228b610d0e 0x30de0d78b510361 0xbdc5af852104dd) (w 0x18ec5b086db094a 0x16cc3d84c39874a 0xc7a61dc27d0b6e 0x30f64f88c07980e)) (q (w 0x1d8c3ad8b630ec9 0x2fac1b74c3f8eb2 0x310625084a30b92 0x27f61a186bf13f9) (w 0x38a613c2cd184d 0x31160a88c438872 0x5740d64c47850a 0x26fe4df83429893))) (q (q (w 0x16bc2bd830d11dd 0x2d040d5894a9897 0x216a2bbc9ab0aee 0x17f421c8837071e) (w 0x13cc3db862b0baa 0x4ec580862690b7 0x212e142884a989b 0x1daa502ca050a65)) (q (w 0xa1442a4c4f8562 0x314633180b890ab 0x11ca629c6470171 0x11ce22d8667057a) (w 0x1b5637686d50d29 0x24e2376c4390891 0x199a49cc54709de 0x1a6262ac33d030a)))))) (q (q (q (q (q (w 0x312434c4ad995b2 0x2e4c38185769893 0x1dda2bbc2170d86 0x1dc262bc7431096) (w 0xa7456b4c598562 0x6ac2804ad78ba6 0x8cc15182690b0a 0x316e4f88313062a)) (q (w 0xc6414ec29d0b21 0x99c13284f90d3a 0x316c0d881b30302 0x1eaa2b1cbcf0ac6) (w 0x24e63db87a31272 0x22125e7c1a10a69 0x2216054845d08da 0x6ca4f1c01113c5))) (q (q (w 0x2e3262dc011002e 0x302c62d821d117e 0x238c1d381f7110a 0x2345d582f70c22) (w 0x1f141ec84030066 0xa143ba48bf93aa 0x316c62989f098bb 0x314e31e8033011a)) (q (w 0xcc04689d5117e 0x317e3e283d90806 0x1dac398862b10b9 0x8ec42a485d8baa) (w 0x217662b885d18c3 0x31863ba8c610f75 0xcf428f8bd508e5 0x5fc142823b1876)))) (q (q (q (w 0x2174630877108d6 0x6bc10b821d02fe 0x302c008801718b6 0xf6420187c50166) (w 0x30ee054863c90bb 0x100c019808d10ba 0x1e6a42ec7c507b2 0x1edc39e82e5103e)) (q (w 0x2cc3768726903f 0x302c62d82230f36 0x4245bd4c638f8a 0x2a43228c658216) (w 0x57419e86c898cf 0x6b42c888850d32 0xbd413182670ba6 0x4241ec831705e2))) (q (q (w 0x1924237845d0216 0x23405486450c82 0x23463342638066 0x1f141ec84030066) (w 0xc5e62f885d18c6 0x318419ecc5918ad 0x86434c445d8166 0x2eee0568bba8433)) (q (w 0x1a644f882c51561 0x314a62fc6410c8a 0x314e4ea808d0066 0xe9c630c01916c1) (w 0x2eac45f861107e6 0xcc0468c5305ee 0x22fe3e283d90806 0x183c1d385cf06dd))))) (q (q (q (q (w 0x60462f4c538c22 0x100c01989d5115a 0x29405687c507b2 0x56c3ea4c5f917e) (w 0x2eea3eac161045a 0xf642018c678066 0x317c635c7c518d3 0x1bc02348bf917e)) (q (w 0x30ee0468c3a98bf 0xa662e882990c1d 0x232a636c5b30501 0x862637c46b08b6) (w 0x2dc40d74219843e 0x190434c821903da 0x87e1608bca8433 0x17ba18bc3170ec1))) (q (q (w 0x3082161c5cd0586 0x8640d64bcb86d2 0x23431e497792ee 0xf6420180331843) (w 0x1bb438c4c718f8a 0xfcc111885d0eb6 0x22fc638801918b6 0x31ac3e283d90166)) (q (w 0x6b40c0869890bb 0x28960c48a2498e3 0x30661b48bcb1831 0xb1415c89f118e1) (w 0x3062639c22d04a2 0x289260cc6490db2 0x30645b0822d02b6 0x86263ac3d90156)))) (q (q (q (w 0x6b412881cb1686 0x30645b0818918ea 0x2d0e05583d9045a 0x2d0c63ac16118e5) (w 0x1a625a1c6410c8a 0x164418c82a105ea 0x28940a386cd0446 0x31cc164815b16f6)) (q (w 0xf6463bc679045a 0x31d405586410c8a 0x2b432086451686 0x4325a1c0b7016a) (w 0x30d40778b710282 0xfcc52c836906d6 0x190433783d904c6 0xc62077c0b7016a))) (q (q (w 0x73c077410d84ce 0x29640d68699070a 0xfcc13382f505e2 0x19041ec8263020e) (w 0xf6420180b7016a 0x2962077c7c51816 0xc5c61a83f306d2 0x2dc05a822316e2)) (q (w 0xf642018b4301de 0x3be45f885d0f8a 0xf6433985cb0209 0xbc4624410588de) (w 0x1904083826705ea 0x2d0c60580ef039f 0x2d405b83d90806 0x158a131c85d0f8a))))))))) (q (q (q (q (q (q (q (q (w 0xbc415d831b0206 0x191411189f116e2 0x3bc19286490df2 0xf642018b431816) (w 0x21743e280b5016e 0x31941f9410384c6 0x2d0c60586450206 0x2d405b83d90806)) (q (w 0x73a081c85d0f8a 0x302c3e280b5016e 0x40c237899f13e2 0x2d4605864501de) (w 0xf642018b43016e 0x318a077c85d0f8a 0x100c5a180ef0152 0x3be1ec885d0f8a))) (q (q (w 0x31cc0d8824f0219 0x308c0a2863d16e2 0x23405686450c82 0x1f141ec84030066) (w 0x9445fb863c8207 0x308c11782b90626 0x2b4322864113e2 0xf642018033011a)) (q (w 0x40e07787c50206 0x1d8422e81891271 0x6bc201817f0676 0x1f146058011002e) (w 0x118c23088bf07b2 0x302a086c10301de 0xfcc26880190286 0x6460441cf87b2)))) (q (q (q (w 0xf643e283f30806 0x40c08681ce84c7 0xc5426a410d81de 0x64c13380930546) (w 0xe7c378866b0d16 0xcc4d589af13a2 0x161427581cd03da 0x2f544d681af0b1a)) (q (w 0x302c0088017181e 0x3bc22a845f08c6 0x100c3e28103021a 0x73c077409387b2) (w 0x2de2049c1030126 0x98c2678327020a 0x24c23087c707e6 0x1f1404684030066))) (q (q (w 0x40c08680ef07b2 0x3be315879a8127 0x15ec1bb82df14fd 0x189c07a83bd1602) (w 0xc2c0a481370276 0x1e8c3b8873d0b66 0x3143b841038baa 0xbc61741038206)) (q (w 0x124c033811c820b 0xef416f81c706ee 0x3d40798b010af6 0x52409b813b0c4e) (w 0x1cf42d980c50616 0x2ac24a85d50ee2 0x43601581ae80cf 0x19e04980670f69))))) (q (q (q (q (w 0x41420380310219 0x19e03387b6820b 0x51a086c0ad111d 0x2f9418c831b0446) (w 0x29c20c9c15b049e 0xa8e1bc83770872 0x2ac39e8155021a 0xa8c353410d8f36)) (q (w 0x83407a810d07e6 0x1cf4062848b02aa 0x2ac24a879b0ee2 0x24c24e84a10946) (w 0x4363da83d900ce 0x19241b783811851 0x58408280ad014a 0x19c25084a3021a))) (q (q (w 0x2b6a033c09307b2 0x122c270410d8046 0xc5e1d28b9e8547 0x223a22ec22f12ed) (w 0x306425245638936 0x16440c984430dca 0x31cc0ad8a250d92 0x19043228aed0156)) (q (w 0x2c1405286370cea 0x64e05683d9045a 0x1b242c882a10dd1 0xa86116889b0a52) (w 0x64e03381930125 0xa8413381ab0631 0x28941a18573080e 0x1914639815b049e)))) (q (q (q (w 0x125c24e87050d82 0x2943208aed0936 0xf641168b05015a 0x64e03380930326) (w 0x294322864118e5 0x2b4582819302c2 0x19e1ec8067045a 0x6c437882170c85)) (q (w 0x101c01580310ac2 0x29620c9c88f074a 0xfc42f782a18706 0x934082824b0b12) (w 0x92e05280ad07b2 0x414320831718dd 0xc5e05280ad07b2 0xf64126824b07e6))) (q (q (w 0x17c41c185608497 0x93637c82c91606 0x9322b9c4430b21 0x19ae1f8824b15da) (w 0x19cc2f883830325 0x93c0c9c3d9138e 0xfc4335810502b6 0x24c03380ad07b2)) (q (w 0xe9405c84068cd7 0x1c1b786650cdf 0x29405683d915da 0x11ac10b8b1c800f) (w 0xc645f284a48ccb 0x1b0c35286db0cca 0x1996235844108c2 0x19f4355814705fd)))))) (q (q (q (q (q (w 0x1bd217fc69d037e 0x164433ac5610d8a 0x85c17f85cd1862 0xc40d885290446) (w 0xeac25184070056 0x11841ec8665074a 0x19d42f542ff88d6 0xbfc00346658b22)) (q (w 0x11ac18b815b049e 0x92c33583f30882 0xf6403380ab0126 0x16442af845c8497) (w 0x101c5b084eb1682 0x1c31e836d0886 0x25ec08280ad014a 0x24c1ec824b02c2))) (q (q (w 0x624294400780ce 0x2ac2308c768497 0x2c1405286410c8a 0x93e05683d9045a) (w 0x2bb4127824d07e5 0xf641168b0500ce 0x7bc44d424d800e 0x191434e8181114e)) (q (w 0x94405282c105a6 0x2b4582824d02c2 0xf640338007045a 0x88c0a08c06800f) (w 0xcac359868680cf 0xac0188c37049b 0x93e00083a5080e 0x315a17fc001111e)))) (q (q (q (w 0x6444741038206 0xdb60628c44862f 0x11763b8879b050a 0x1d82294c0a31109) (w 0x31741b6445d88ba 0x19ae3b187750f3e 0xcf222ec00708b9 0xc5c1bd84d70286)) (q (w 0xfc424b849d0936 0x114c2318102867b 0x12541ec833d07e6 0x12745a28761093a) (w 0x40e003809308ba 0x2c9a19ec6090b21 0x1eac44585af0af6 0x3bc3cd85d50c02))) (q (q (w 0xeac12580ef8f6e 0x19d605a898288bb 0x6ba19ec235067a 0x2d2c324801b002a) (w 0xbe0178c368037 0xbc203468b830e 0x1a0431d80b7030e 0x1aae1ce8376805f)) (q (w 0x1d82359c56702f1 0x6241a146f1800e 0x1a2c00d86b70deb 0x306c19586890d5e) (w 0x2962345c01906d6 0x1a2c203808d016e 0x1c04983d906d6 0x1bd4203468b8032))))) (q (q (q (q (w 0x1af400280b51696 0x129436d86df005e 0x1c04983d90d16 0x23452c468b8032) (w 0xda41d2824f080e 0x40c1ec80190d16 0x3072345c093000e 0x9b4137858d05ea)) (q (w 0x1b7c37780ef0312 0x12541d28401094a 0x207a077c44108a6 0x129436d802f0152) (w 0x101c046844108a6 0x11741ec83f301de 0x1a2c1f9845301de 0x1c081849507b2))) (q (q (w 0x30ca077c6f10126 0x309222ec2f70cea 0x19140838217043a 0x117405b8b570c82) (w 0xf6400c802f0df6 0x1a2e5d582f70cea 0x1bec62d821d0d29 0x6042948575169a)) (q (w 0x9bc5af8233030e 0xc6a2bac2f704d6 0xc6a085c10b0212 0x6fc16c867b028e) (w 0x1bf436285910ba2 0x85c10e822304ca 0x4400b8c5b035e 0xfcc2ba810b16ae)))) (q (q (q (w 0xbdc33a8bab0d16 0x1ed20d7c3d90946 0x1c08181af01de 0x15e41bb40ef8126) (w 0x16420d7c5af164e 0x178407745d18466 0x2d2c4f180ae81df 0xdbc1bd84d68cf7)) (q (w 0x645a686490286 0x135c1898c028ddf 0xbfc203826f06f6 0x1ae437780b7030e) (w 0x40c00383d9005e 0x24c24b849b0bc2 0xc4e00c83f101de 0x2cbc36586eb0b21))) (q (q (w 0x23c33a840705e2 0xf641898005016a 0x127424d85e10206 0xc4e04980ef092e) (w 0x164214ec2330539 0x27c42e9831f04c2 0x1b345bd867b053a 0x117c4e186c30cbe)) (q (w 0xc4c1f984630996 0x125c24d800707b2 0x178408180ef093a 0xdec52c429d8126) (w 0x118c0a183f309ae 0x2d2c49089e3169a 0x40c077829d0312 0x3be00383d90bc2))))))) (q (q (q (q (q (q (w 0xa7632d868502d1 0x1a6a189c1d302d1 0x1a1427685910536 0x2f6433983130cfe) (w 0x6408183170886 0x1c1278105000a 0x164214dc3d90126 0xcac04786af09da)) (q (w 0xf6418b84431692 0xa6c00c81030126 0x13b46108c1289db 0xf6400c80930536) (w 0xc40158c368537 0x2d4460184ed880e 0xd0c203469b820a 0x1af434d8c210d5f))) (q (q (w 0x129436d86df0d02 0xda41b583831156 0x1c04983d90536 0x40e00c83f10206) (w 0x1a8c34283a509d9 0x405786570cb6 0xe945c9429b800a 0x1a6e610840709db)) (q (w 0x1a4435286470cdd 0x4400b8c2d0d1a 0x191e14d869b0006 0x19be52a8a5101c5) (w 0x98462d8b8d0c19 0x1c0c19e8591169a 0x19ec36186c5030e 0x11bc2358c6f0cbe)))) (q (q (q (w 0x1c1ec8c410b92 0x1742130c0930882 0x1a145a8433d8b9a 0x2d3432d81050316) (w 0x62e00383d9015e 0xe941278c21080d 0x313c3d0424f86d2 0xac43a145d18eb6)) (q (w 0x614601465b8e62 0x193434a86b70cf7 0x308402584070c9e 0x1a1608281ad0366) (w 0x12c203867b0361 0x19740578005011a 0x1a1c35b86430ca6 0xc5434281690cfe))) (q (q (w 0x17c40a18145059a 0xc5c1bd838309ae 0x24c24b849b000e 0x2b1c00c8461138e) (w 0x27040c9465387b2 0x28c0a182cf0dde 0x24c24b849b000e 0xf64563801908c2)) (q (w 0x19ee5f9818a8327 0x19d413781870ddd 0x158e24b85628d0b 0xe0c26b83110be1) (w 0x2d5c342856306f6 0x2b1c00c86530326 0xf6424d849708c2 0x29620c9c0070126))))) (q (q (q (q (w 0x19cc2f8838305fe 0x2a423782cf07e6 0x1c04983d90146 0x5a40c281ac85ff) (w 0x27c42f882cd0d2a 0x1b6c37083830d02 0x24c08184a5168e 0x644e38193000e)) (q (w 0x2ba0b4c3d907e6 0xa760028105053a 0x1a7c18982170359 0x164460d851f0d12) (w 0x2340478b59080e 0x62c1b5844317b2 0x1c049810302d2 0x644e382ff0326))) (q (q (w 0x6412783d907e6 0x1c04983d907e6 0x101c1d28b468207 0x1c1ec8b8902d3) (w 0x11ac04984410326 0x2e436a8660849f 0x87423983a5080e 0x93c0018c5b042e)) (q (w 0x40c220846b0536 0x64c003809307b2 0x99c0d6400385fe 0x19fc4f88313020e) (w 0xe9431b8645080e 0x1b6c2c484a5160a 0xbc33985ed0be2 0x2a4237899f059e)))) (q (q (q (w 0x1c04983d90146 0x1292017c0030326 0x1a6436f86c50ae6 0x23c5a58181037e) (w 0x101c1d2829d169a 0xe0c5a3410396ae 0x40c16686730be2 0xe9433d89c70326)) (q (w 0xfcc00c8b57080e 0xf64001802f000e 0x2d5c0b441038126 0xc0c9800707b2) (w 0x11ac0498441005e 0x1b142c841bf8206 0x93e15e85e50d32 0x17340a3867d13e1))) (q (q (w 0x99c12786650636 0x11cc1d2840704ca 0x85c10e82230312 0x11ac0df8c5b13c6) (w 0x24c1ec802f0206 0x6b2001c0030326 0x2f9411182cd15fa 0x257402582f905e6)) (q (w 0x164428f851d186e 0x62c5c4808f080e 0x191c25186c30536 0x128417f85c917d6) (w 0x195434483d9000e 0xbe04980031882 0x316c10b821d08e5 0xf6418b83f3005e)))))) (q (q (q (q (q (w 0x24c25184a10326 0xbfc00185c917d6 0x2eac13083f2805f 0xc251802f0d16) (w 0xe003809307b2 0x1a72017c1470641 0xc5c1f9410385ea 0xc07787b48317)) (q (w 0x6c401584068007 0x64e62a89c881df 0x101c1d28b930cce 0x13f42af81051712) (w 0x19cc2f685f10b9a 0xc9c4bd80070126 0x6fe00183d907e6 0x4142c8808f1699))) (q (q (w 0x110c5ec84fd09ea 0x7dc0f9895c849f 0x9862e489a7035a 0x5c5ea84eb1859) (w 0x4605780010022 0x164411b81930d39 0x13ac28085e30abe 0x9962f1898a8327)) (q (w 0x6c40fd8bff0095 0x1a7c00281851296 0x27c416680af181a 0xc9c0df86510cb2) (w 0x2e2c1b786c3138e 0x126c24b8461158e 0x25ec003809307b2 0x2340b4404b8006)))) (q (q (q (w 0xe940c180ee830b 0x1974351864313e2 0x3be0578b4d0cae 0x6142e4898b1155) (w 0xb3412780ef011e 0xfcc4e381bf064e 0x25ec003809307b2 0x2d1a0c1c04b0006)) (q (w 0x10e407041858882 0x1dc46238760837f 0xe9420385d10166 0x24c00383d9030a) (w 0xc0c1804b12f6 0x64c27b84fe8097 0x1a3c008418589d6 0x64c5c940118cb2))) (q (q (w 0x17aa0c9c0050d86 0x101c04a82651766 0x64e2e482610326 0x8dc04a891f1821) (w 0x13e45f285910c1a 0x17241ec819302ba 0xc4bd84a30d86 0x25600280930882)) (q (w 0x23c20381851725 0xf640028095011a 0xc4bd84a30d86 0x24c02581830882) (w 0x12c25188cb0022 0x1c04981830882 0x1a62025c00312f6 0x190408381ad03e6))))) (q (q (q (q (w 0x13f42af81050432 0xfcc2f880a30152 0x12c23782cf133e 0x2d1a025c00307b2) (w 0x624276409595d2 0x1405a8b4b080e 0xc025897b07b2 0x3b20c2c0930882)) (q (w 0x25ec04983d9012a 0x31c204ac0030096 0x157c19e80ed8432 0x3b20c9c64109ea) (w 0xb5c2f740ed8c82 0xb0c28080ed0b0a 0xb3c4f481050326 0xfcc0c180a30152))) (q (q (w 0x60e001804b07b2 0x64e27e81050325 0x17ac15e82cd01d9 0x3b608285010b0a) (w 0xeac0c082f503f9 0x31bc34c89f1075a 0x5a210cc6410c8a 0xcf410c80b708ba)) (q (w 0x64c076815d09f2 0x12c4bd83d9064e 0x24c22084610006 0x1a52076c183030a) (w 0x51c33b866d17be 0xe9420382670636 0x278c10b8223012a 0x16342758b4d181e)))) (q (q (q (w 0x11840038503020a 0x61423780930882 0x178c02583d901da 0x60c2f380030abe) (w 0x13dc11980ee812b 0x1c2af8095002e 0x11bc049844112f6 0x12c1ec8183030a)) (q (w 0xb34077404b8006 0x12c46489ad057a 0x1104237818501da 0x1c04983d90306) (w 0x2e72025c00312f6 0x30ac35740958476 0x1a72076c005016a 0x9bc0ae8c0303de))) (q (q (w 0x4145eb84070466 0x190405b8b05030e 0x2e2c36186bb01da 0x15a2076c49b092e) (w 0x474301839b1706 0x196c077c5d505ca 0x2b5c2c8415d98ae 0x23c2bb8b9309d6)) (q (w 0x1b0c61086ef080e 0x174c15d8adc82d3 0x1a5c14f89f88307 0x13e40a181830b22) (w 0x5a40028105015e 0xc945c586c30cb2 0x1c1ec83f3064e 0x127424d804b0006)))))))) (q (q (q (q (q (q (q (w 0x5720b4c093092e 0x118c3b0865b0292 0x1c5a2816908a6 0x1274025800309e6) (w 0xc94076415d8126 0x24c1ec83f3064e 0x26b20b4c15d0006 0x1bdc0768c0f135e)) (q (w 0x5740b4845f0d86 0x24c1ec849b092e 0x2d12076c04b0006 0x15a20aec04b000e) (w 0x1ff426e85fd079e 0x2afa0b4c62b0baa 0x8ec1428183818a 0x28fc1bb41858eee))) (q (q (w 0x11dc243843902a2 0x18ac0b4c1690327 0x1c2e88439030a 0x3b42798093092a) (w 0x1c61f815d0006 0x1c820aec0ed0096 0x1c2c03380df029e 0x212c14280c50e6e)) (q (w 0x6160d4876b0476 0x190405188290305 0xa1412c8159020a 0x13cc3b8823b1096) (w 0xc9425188cb064e 0x57433584a107e6 0x12c076800307b2 0x420c1c093000e)))) (q (q (q (w 0x164033800d0116 0x1124070871900a6 0x1d6406281510872 0x232c36181830eb6) (w 0xc940ae84a10946 0x1c04983d907e6 0x19aa008c0ed0006 0x19e076804b000e)) (q (w 0x1cdc23686c30309 0x24220c1c76b1096 0x1dc4142823b0e16 0xc279818302a2) (w 0x128c008844101da 0x19c0ae81a90126 0xdda008c0070ec2 0x12c3da40678792))) (q (q (w 0x60e076879a82bb 0xa8a0c2caf109bd 0xa10cc1510872 0x8de0c1815d10b6) (w 0x93e23b848706ed 0xe740c1815d046e 0xf641f98325168e 0x8de04980ed0006)) (q (w 0x6242b68bdb1759 0x29a2130c4950a6e 0x6bc3d542658c56 0x9840a88265090e) (w 0x8dc21f87b70c56 0x5740088093092a 0x20da0c1c1830006 0x54427181af871e))))) (q (q (q (q (w 0x1edc2ea862b0bfa 0x60c22980ed0f36 0x125400184f302ba 0x2e5c22e415d8126) (w 0x12840018327064a 0xbdc33a80930946 0xe020c1c01102ba 0x42c3538b57002e)) (q (w 0x19d40c183f30aea 0x128425182f71756 0xf64076801102ba 0x12c00180070126) (w 0x28c19f86408007 0x25ec46584070152 0x8b4582400787b2 0x1b8a025caed0023))) (q (q (w 0x5c412e893b056e 0x3b618585dc8127 0x1674310410b818a 0x16cc062830b100e) (w 0x2a1452d813a82bb 0x2c7c062830b100e 0xdac25241838b66 0xc945c5423786d2)) (q (w 0xa6e18681c684c3 0x26ea025c3d90095 0x19d418f8641016e 0x270434e429d85ea) (w 0xa8e14e829f938e 0x17c2161c7550e8e 0xc5c2c885d30abe 0xc440c8851f0d3a)))) (q (q (q (w 0x19d45a582f505e2 0x1a3c0578005046a 0x126c5c586c30cb2 0xb5e0a18019092e) (w 0x59a17fc0610051 0x944581868309fa 0x17b41c185891716 0x1d543a282c90be2)) (q (w 0xc840f7831a8627 0xc9e1648317853e 0x1d8a19ec7590eea 0xcf4025829d053e) (w 0xa7e1ec83f30032 0x5fc0cd8a370ebd 0xc2c0a4880512d6 0x16cc3b18183018a))) (q (q (w 0x1d040a48182867b 0xa7c19e80ab064e 0x13345c5836f0d86 0x125c24d849506f6) (w 0xf641f980190626 0xb5c203433f8006 0xe0602582d796ae 0xeb63ac8ab90ee9)) (q (w 0x2fac2f883110fb1 0x643b18b57079f 0x10fe1ec83f30706 0xb0c16bc14305ad) (w 0x125c24d8b8b0d86 0x2d5c3ec42c38032 0x135c2f881430622 0xb0c1bd838317d6)))))) (q (q (q (q (q (w 0xa1441f87550587 0xfcc00c8249051e 0x16ec31a431187b2 0xb0c3a3445d8992) (w 0x1254001875502ba 0x11741ec83f30032 0x11ce16b82a28587 0xfcc00c82a30f69)) (q (w 0x1b0c3b882d707b2 0x125c24d80031716 0x9241ec83f30032 0x1dd4049876c85af) (w 0xfcc1c183ce890f 0x155452b43cf87b2 0x138e3d384cd82e2 0x2d3c0598487079e))) (q (q (w 0xc941bd84d7027e 0xf641f9832305ae 0xb0e15882490586 0x1dc216bc58904a1) (w 0x126c1b783818702 0xf641f98019092e 0xbc437344ed8286 0x1f941368c6105ea)) (q (w 0x2a1405984f9880e 0x441168ab90e52 0xe0c1d6843f014a 0x135c0a1814509da) (w 0xb0c189849b067e 0xc1ec83f30032 0x57622e849502ba 0xe02161c0030621)))) (q (q (q (w 0xdbc361829f0286 0x125c24d80031716 0xb0c1ec83f30032 0x2941ec84f8853f) (w 0x2ae43da433f845a 0x135c1d68143087e 0xb0c14f837b0706 0xa7e0ae83d907e6)) (q (w 0x126c5c586c308e5 0x1ea2161c019092e 0xc4416183250126 0xf641f983230492) (w 0x2ae2049c7bb0eae 0x24c3b2804b13ca 0xc14f87bb0eee 0x126c24b83d907e6))) (q (q (w 0x1c59f86ee8127 0x5243d887430146 0x3143d48b4f15a6 0x2d140ae875715c2) (w 0xc124823b050a 0x126c24b83d907e6 0x1caa14fc09304be 0xc9c54282c3828a)) (q (w 0x5743dd8765018a 0x6414f83130126 0xc4600183d907e6 0x1d9436183831571) (w 0xa240ae83110f76 0x64049829f0626 0xf6424d849707e6 0x31143a640938006))))) (q (q (q (q (w 0x4fc5a7415d8006 0x191418b815d053f 0x2345ab80b7059e 0x9241d284070166) (w 0xc461ec83f30032 0xd432182f504dd 0xc4e0578b4d0cae 0x13d428f869f0d91)) (q (w 0x19d45a5859105ea 0x2d5c2038313011e 0x2f643398b59059e 0xc44189cb470886) (w 0x92404989c70ee2 0xc461ec83f30032 0x1d54193c1511651 0xc9c3cf43818006))) (q (q (w 0x24c00183110eaa 0x1b7437082a28623 0xb3c5ab84a5079e 0xdac1b480190be2) (w 0xa8e1ec83f30706 0xc8c124848709c6 0xf3e1ec83f3064a 0xf3c3aa82a30e8d)) (q (w 0x24c00183110492 0x50437687168623 0x2dc1678645062e 0x101c059808d16ae) (w 0xfcc00c8003074a 0xa3c3a6831307b2 0x9240498003107e 0xc441ec83f30032)))) (q (q (q (w 0x16842874311938e 0x5c42aa82b704b6 0xa8c3b685f10e8e 0xc18883250706) (w 0xfcc19182490126 0x1dba188c7b507b2 0xeac28985230a92 0x13f45a3876d074a)) (q (w 0x16242c2825102b2 0xb242ad85ed0ce6 0xc3a38759075a 0xc441f983230126) (w 0x13f45b943cf87b2 0x2ae41648b0304a2 0xfcc0528011045a 0x16c0df443f87b2))) (q (q (w 0x191418b81410e32 0x2d5c05b8151059e 0xe9420380b3011a 0xc4c001874507b2) (w 0xc1e7843f0eb6 0xf641f980190126 0xa8a0dfc311138e 0x6fc1c183ad1572)) (q (w 0xf6418883f30126 0xa8e21c8b32837f 0x9445b981c90631 0xc5e05982a28627) (w 0x2d1c1d283ad880e 0xc3aa83cf87b2 0x117637282370f3e 0xbd4239c51f0321))))))) (q (q (q (q (q (q (w 0x121e200826b04da 0x138e15c82c50d39 0x110c2c884870759 0x19140aa869108ba) (w 0x12c008822d0e82 0x1d8c3cf80ab014a 0xc0df87550eea 0xc441f980190126)) (q (w 0xc943d141bf87b2 0xeb6167872c8623 0xc22ec2b10ead 0x1c3d544ed837e) (w 0xd8c0aa854f0e7a 0xc8c21c805f1652 0x10043cd83d907e6 0x13b4049833b074a))) (q (q (w 0x1eaa003c1bf050a 0x2b4c42a817f12a6 0x8ec00384070166 0x6fc14283d909da) (w 0xac43d440078f6e 0x6fc2768ae1000e 0x13b60aa8b28800f 0x17b427cc2b704ad)) (q (w 0x1c221823b050a 0xb5c2f64007837e 0xb242a4c4fd0a3b 0x1d422b1c7611572) (w 0x56429185130a8e 0x2d1c12883a50756 0x17b433985890b0a 0x2ae4164855b0706)))) (q (q (q (w 0x158c19187450e9e 0x24c1ec83f3000e 0xcf43b245738006 0x15cc1448007092a) (w 0x9340b3433d837e 0x17b42c48b0304a2 0xcf455c82c90706 0xfcc00c80070ac6)) (q (w 0x1602003c00307b2 0x9e44a383710336 0x7941818b8f00d6 0x340b7802904ba) (w 0x55c0aa80bf05da 0x16cc5948a4901ca 0xc8c02f84390476 0xfcc14280030eaa))) (q (q (w 0x1e7c3dd849507b2 0x1ae0df8093000e 0x2dbc3a081550305 0x1e7c03587630156) (w 0x97c00387550f76 0x12540018093037e 0xbc42e98590800f 0x23c33a8407090e)) (q (w 0x1ae0578b57000a 0x2ebc19081c912c1 0x2c142c682330cce 0x50c051829d0dde) (w 0x1784001874700d6 0x1b0c00c8249000e 0x1a3c32c84970936 0xf641f983251716))))) (q (q (q (q (w 0x5644b083208127 0x8cc12b8259056e 0x1bbc582822b0b1a 0x1ac0a180a3053a) (w 0x1c12485e10006 0x125c24d86c30032 0xc945c5868f0cb2 0xa3c3b883d907e6)) (q (w 0xc3a940938126 0x135c1bd888e837f 0xb9453641e58286 0x7943d1873d049b) (w 0xfcc00c8093037e 0x1c1ec849b092e 0x18ac21c81688127 0x125400187570e9a))) (q (q (w 0xc9a0b4c093000e 0x5a4049879b051e 0x13ac281416989e6 0x16641868978853b) (w 0x5c453682591116 0xcf6580813a85db 0x71c2d783050c46 0xc34531450392c6)) (q (w 0x15ce18686228ac7 0xbb449d85f90a21 0xbb6147817114da 0xa3c17683270f2d) (w 0xbb426687a885db 0xc8c24a81bf051e 0xf64049816907e6 0xc1c5d24093800e)))) (q (q (q (w 0x95c445845d032a 0x24c142823b0006 0x1942b44093800e 0x5a608e860300c6) (w 0x2cc06e8b39080d 0x16bc1868b5281bb 0x1a3c025806a85db 0x2e2c361836f0cb2)) (q (w 0x117624b849b07b2 0x178400181010622 0x1dc41ec83f30032 0xcec3e64311800e) (w 0x2fa41e084070ebe 0x1bbc26b805f016e 0x12c0a180a30e8a 0xc192836f08ba))) (q (q (w 0x6419180070bc2 0x126c1ec809307e6 0x2ac39c40a3892e 0x1dc418880a30eba) (w 0x2cc19f40a38126 0x1d1438b8afb0022 0x4fc2dd83d9052e 0xd240064311828a)) (q (w 0xf2c039836111ba 0xd8607880f506ee 0x209c23f807306ed 0x17c2aa8361041a) (w 0x4419f80b30e4e 0x4fc0a283110ec2 0x11741bc837b09ae 0x178424a80030202)))))) (q (q (q (q (w 0xf641f980190646 0x1c04987710936 0x79439743118146 0x2ac39e41e58032) (w 0x13cc18881e5067f 0xfcc24d84970146 0x1cc2051c3d90126 0x1dac055862b0432)) (q (w 0x1c04984950eb2 0x18ac10c41e58146 0x1d32188c75b0433 0xa8c3cd42198432) (w 0xe941b0c4070166 0x1644243836088bb 0x86422e8b470886 0x8dc00384950006))) (q (q (w 0x1914348804b0dca 0x2941f980190022 0x794116814907b2 0x24c24a83110146) (w 0xdda0f2c0a3000e 0x28fc270892b08ee 0x1d6c315843902a2 0x1c0f2833f092a)) (q (w 0x188a003c0a30126 0x158c28140a38ada 0x5240a8873683cb 0x1e00387b6846f) (w 0x2ac188c1490e79 0x110e144818286c3 0xc3b083610ea6 0x53c38a4361892a)))) (q (q (q (w 0x2cac3a9445d8292 0x24c1b08006890f 0x86610c872c86c3 0xa2406281491659) (w 0x1d5c3b280ab0e86 0xc049800706c2 0x34007806a800f 0x3e5a780bd0186)) (q (w 0x1d543a087750292 0x3bc536875280d7 0x1cb2049c31105ca 0xc440498731001e) (w 0x114c00183d900d6 0x1104361846308c2 0x270c32f869308be 0x2d12007c49b000e))) (q (w 0x3c12f865b1096 0x3e003846108c6 0x1ae3aa8bed0f3d 0x1cda049c24d01dd) (w 0x24c077c28f064e 0x2d1c235806b0432 0x110422984950006 0x1ae0078237000e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(3,38085627898353250938314837),(5,1040455223477985427),(7,42372813793779918144474425034116079668),(8,391858251249393671),(13,1012666387416795292665098059782),(14,66498889919009148548333701),(23,10625756965009499586576),(37,1842020082055045173),(51,123709689569484),(53,347118090598645089439460666873287086080028),(54,515044718053547161499015979150),(58,9408839390520346411162),(59,1121527164602982497),(74,12282405028),(77,100067639189659),(81,1153061707239112815),(108,999917878961954951),(110,70124929494574339596148818),(118,9408668240540165546134),(119,815244451756376092),(123,9224371956933029240979),(127,67103426624814250410000526),(129,1819488887966720044),(130,3837314625581896466439),(131,4161142813),(133,1148519072331563177),(134,98967322140813),(138,67626274054214),(145,1004423673720004748),(174,455612714876011970437040496725),(180,626473226154834526316784754833),(193,9408839377876499636384),(194,8302034753247485034656),(197,30226540096645993136242764),(201,140754468741341),(215,77380587633867778487451857),(223,756671264831758421),(231,3579091739247999885364),(242,9445881505701604622486),(250,30239925592079),(252,120960776315085),(260,116011832631383),(262,8191345248616530002070),(271,68723436593188),(272,27203819665191653647720494),(274,14462468055461750177808),(283,10805313564),(284,14905230450026009223186),(293,4058752127206894788649),(295,139103322218702),(298,1112492474403037348),(304,119687382821052574121762885),(305,3468402264857574277148),(306,9408979012007554154656),(314,105014636109975),(315,855785096552431766),(319,9076653869361651949718),(332,69825297096763),(333,140200551858348),(334,468430992873914404),(335,99517144940577),(336,4021840605965778468868),(337,123706400833686),(340,1135011022027194523),(343,76774980719648480066453646),(344,17114259637),(345,1108009767241474203),(353,1143993478645817377),(363,67623992074276),(364,37478951172067865758367772),(365,103915996954781),(367,139100905914525),(368,68725651431484),(373,32988100558865),(374,1148555359436914863),(383,7231862353554427674757),(385,140200551833772),(393,247606748421128088847904817158),(395,123706400833559),(414,8818579617206003564694),(415,10469679157),(416,1468220762757849127),(422,125909182636167),(425,8523395679932774531204),(438,15101001911),(439,224306412503116),(448,623989788666145313446578282581),(456,118761551708365),(458,108313439240333),(460,1071984270166614182),(465,572024229395554336),(470,756690507694317608),(487,37387965504852673334563523043271549004),(489,8302034753247350358161),(493,50583642480708),(518,999917878962077846),(521,123709488226454),(525,136903963369685),(543,37782326455726624783900712),(545,1148539963052466336),(547,1121531562716496053),(548,14496743569),(558,10804756496),(568,29017651170518961356374044),(569,88859700516782703827542022),(579,123707340357672),(617,1004356049392238624),(625,222105442885678),(630,123707407540381),(635,37782953708079925550268453),(636,101167217918013),(642,9445872501803636400285),(643,5192923331458787924176897320853715),(654,563000534983155748),(659,463926290647785513),(660,418881499824365574),(661,1153058410315186401),(665,1071984270166769830),(667,495452590638030889),(676,37782953708079374922121269),(689,9445881505701805949078),(697,1153061708313116847),(762,77682819070750989487849650),(767,1153060609605869629),(780,16711622708),(785,1153061708313116862),(786,131401304367238),(795,213856219611140),(796,436900846605959197),(797,216055242866692),(798,243207025469734916),(799,69827377741879),(800,218254266122244),(801,213858904293420),(802,222652312633348),(804,224851335888900),(805,945855437886111891),(812,3252501),(814,3318037),(815,3350805),(817,3252503),(819,3320765255823988736044),(820,3350807),(821,1134975282261180468),(823,118759605141636),(824,3318043),(825,68725584339004),(826,47832917008403),(833,3252517),(842,216057927548972),(844,217707194990636),(846,222105241501740),(847,224854020571180),(848,68723637919776),(850,216060075294796),(851,37480242601799905253621788),(852,118207634522244),(853,14631403599),(854,8523251547150365327510),(855,98531217826241567279726598),(856,3252549),(857,76473302878739515617616004),(863,3318087),(865,222657145061452),(867,572025878663061559),(868,224307217989731),(871,405368501919383568),(872,3318097),(875,130857387729111),(884,15053110685878018850874),(886,15100723345),(889,69218973125751846554542140),(895,3984965149812410720297),(896,3837377668281373466665),(899,139103322153094),(900,138548934582325),(901,8412544059460740776073),(902,8560329705973257527462),(903,8560329705973257527465),(904,1148541615004664012),(905,9445872513899875238061),(990,463924093772251215),(991,10134626441),(992,9799082121),(993,69827377741886),(994,51682885672982),(996,69825297276990),(997,4564057206446336809721012212007047),(999,1196169),(1000,1148536666665402575),(1001,3837386676579804168214),(1002,2576009637333004807194080471728132),(1003,1121500773102297223),(1005,123710025089228),(1006,15101321420),(1007,51682885394454),(1008,138003475005653),(1009,77380661420850670529659086),(1010,34088551882774),(1011,1153061709319864540),(1012,9408852906269715611798),(1013,140202229817554),(1014,1237124),(1015,118761551708293),(1016,1148557009912430812),(1017,1013428675763421320),(1018,14563606612),(1019,14563606624),(1020,201766424133708),(1021,1153061709319733436),(1022,9408979012007419617453),(1023,14563410004),(1024,9408979025203304399064),(1025,14563410006),(1026,1148519072331514006),(1027,1148519072331612310),(1028,1062975421309026473),(1029,9076843046387410722982),(1030,1040450275608510614),(1031,135255031472338),(1032,572017632124526614),(1033,1139529467276443853),(1034,1153061709319864508),(1035,837769048171552933),(1036,15101255815),(1037,119309226115126),(1038,69827176415287),(1040,1121531562716569781),(1041,855770251199168654),(1042,3173087706696638316548),(1045,1153058408301519029),(1046,103366442524819),(1047,16712122537),(1048,118210855846020),(1049,123709823836373),(1050,9408695262688423854230),(1051,9445872513899271258316),(1052,77380587534779238151618717),(1053,1139529467276443805),(1054,121510330744989),(1056,833251696594714652),(1057,1044953874564694152),(1058,105015844151461),(1059,118761551667357),(1060,9445881522746786488477),(1062,16913375373),(1063,1013428677844189334),(1064,69825498669118),(1065,1139534415481462938),(1067,139103053660317),(1068,140204444491960),(1071,572010484828921878),(1072,7932928714643804045462),(1073,12282159236),(1074,563017030140600349),(1075,68723033915428),(1076,68723168157732),(1077,120960776314949),(1078,69827377725500),(1079,118761685950660),(1080,69822679760934),(1081,136903694672032),(1082,138554371514540),(1083,9371954918370892693659),(1084,628941247698974383220416757902),(1085,1044961022799683748),(1086,117112150016204),(1087,4095636601008770613294),(1088,4685936918815998140457),(1089,9445881522749001547998),(1091,2140029502323630850052),(1092,9298203974172413624516),(1093,139100905971886),(1094,32989040255012),(1095,3689754181594427990020),(1096,554002134774620196),(1097,101167352160420),(1098,572010484829143110),(1099,139102919516317),(1100,9335097462319832735940),(1101,34088551882790),(1102,3837386693623106936873),(1103,468429892288651341),(1104,1107986675685302422),(1105,9224412492627606724791),(1106,71335183677961888196108370),(1107,3837377660034230853670),(1108,1031424932129947781),(1109,69827377856604),(1110,69822679785510),(1111,69827377725493),(1112,1153058410315186389),(1113,16711884884),(1114,140204578291884),(1115,16711491741),(1116,1108005919353659542),(1117,8191210155471317213334),(1118,572010484829167686),(1120,563017029335531597),(1121,9445872501804441993429),(1122,846777897297813668),(1123,1040433780048076967),(1124,4612172464368527114300),(1125,217709342736460),(1126,563000536661000252),(1127,9482747975546707083364),(1128,141304358969468),(1129,141303955308668),(1130,9224371956933029675165),(1131,1148538865957093533),(1132,101167217918125),(1133,9224227824150620029085),(1134,936835043887792261),(1135,9335097462319832473764),(1136,69825297104947),(1137,572008833883758630),(1138,609126650398519927660924878935),(1139,1148555359906676919),(1140,1121523316177813670),(1141,8117414164280642871441),(1142,141304224751742),(1143,9445881522749001547966),(1144,47834460635158),(1145,4686022489958167199788),(1146,30240126844950),(1147,1121531562716471480),(1148,68727664902197),(1149,990895282853224595),(1150,68725651243059),(1151,945853788819996819),(1152,945856537599066259),(1153,959367336481177747),(1154,16711999672),(1155,140754200477928),(1156,101167351988360),(1157,29140279623709),(1158,4095636594410358423596),(1159,990912327162527901),(1160,1121531562716471465),(1161,1148549312122667180),(1162,118759605215392),(1163,16711491744),(1164,1040455223679320279),(1165,9076694401758298259591),(1166,139654017376430),(1167,38387490413869084560539692),(1169,8781695141208258961583),(1170,136904701567160),(1171,7969822201691711471749),(1172,9445746396616225038496),(1173,9445872500154570481824),(1174,118759605141637),(1175,9076838540034976899143),(1176,8781474434586324025489),(1177,990895284665188509),(1178,9076843046387410083975),(1179,1022420481855627428),(1182,9408852906269715513494),(1183,125352446599209),(1184,8191210148874247389329),(1185,1135011021691650204),(1186,1031425481885761669),(1188,1107986125795221654),(1189,495453140528439334),(1190,8523251547150365401238),(1191,8560329700476370092167),(1192,9664077865),(1194,1071978770998018193),(1195,9187469457734910673061),(1196,1031448024491663570),(1197,1139534415280120018),(1198,69827377872958),(1199,1135007172124975158),(1200,2109620692289712716710386317246500),(1201,9445881518899099713708),(1202,100615448576132),(1203,828761849185247365),(1204,126451958227045),(1206,117112149426308),(1207,990910679572594820),(1208,120960574963781),(1209,69825297080375),(1210,130307430383781),(1212,9445881522749001416894),(1214,9408965480865357799581),(1215,118209446625427),(1216,118209647976595),(1218,572010485097168925),(1219,572010485097603104),(1220,1148540514956067020),(1222,14765711573),(1223,9408947481861890392262),(1224,3837386691973973729321),(1225,7969930302377627287687),(1226,14967038156),(1227,69822679752751),(1228,247725470047715335),(1229,972895730905170070),(1230,68725651243067),(1232,9408965508355497582782),(1233,118207634620548),(1234,14429642884),(1235,69827176046639),(1236,69825296998447),(1240,119861197504711),(1241,378344154771636230),(1242,1108007568553975958),(1243,1153061709319749815),(1244,4685941425713019543593),(1246,247725470584791078),(1247,807173781578177826368549961734),(1248,68725651120160),(1249,1837521980522930254),(1250,1824002384541089808),(1251,8389361723),(1253,486445941273698340),(1254,1459212464192790532),(1255,105007051849766),(1257,69825297104955),(1258,8523595835),(1259,3837377684775725842509),(1260,16711999671),(1261,468430992873545735),(1262,1783460090746355756),(1263,1153060609606778989),(1264,69827377455136),(1265,57177356419077),(1267,127008023158934),(1269,69826370846779),(1270,8154420226473410658320),(1271,32946549363266367393218604),(1272,222105241526313),(1273,69822209974304),(1274,563005484933161020),(1275,972895731106373767),(1277,38386863166017186210103340),(1278,4095636594411230838790),(1279,999917878961037335),(1280,68727664812061),(1281,1824027674583752780),(1282,70126220825214540153864254),(1283,563003286044188704),(1284,563003284902903825),(1285,68725987065885),(1286,609136625549340423124380074134),(1287,14430150789),(1288,1040453574210543766),(1289,1108004270019068111),(1290,70126110225840184721735812),(1291,609136625549358428175966994566),(1292,9187519004480523124904),(1293,70125962683414991460237448),(1294,1044953874766020741),(1295,1026921332502495364),(1296,1004372540053184550),(1297,567041827846159105529970335794),(1299,69827377872990),(1300,76775608134150059854250120),(1301,4021840609817492029444),(1302,490947340065611837),(1303,56628540227631),(1304,463901001544548359),(1305,130300517253180),(1306,1148538315999994054),(1308,4021840609816753848364),(1309,53332622876701),(1310,9445746397715736682656),(1311,1153045214162182304),(1312,9335174032859279851704),(1313,619044376919506660841263349906),(1314,139104932864183),(1315,1139534415280120004),(1316,9076770962951963558023),(1317,9076798002144061571255),(1318,9799016580),(1319,118759605018759),(1320,10134536324),(1321,121502545199136),(1322,118759605141639),(1324,3689691126247949647876),(1326,1121526065091354820),(1327,563003285842878496),(1328,9224493560170953719986),(1330,123709823819986),(1331,120960776315013),(1333,1148545463832297679),(1334,125906699329705),(1335,17114521813),(1336,8302034753247350743200),(1337,9445881514501254799550),(1338,125908578640082),(1339,70126147096801536703266948),(1340,9445872502353392214173),(1341,8560329700476840345736),(1342,9335178530960543547549),(1344,118757994446981),(1345,9076770979996205965462),(1347,1153058409375654104),(1348,140754200355032),(1349,1139547610023633106),(1350,34087612186641),(1351,1121523315238346888),(1352,1153058410315161816),(1353,69827176546359),(1354,1153058409308528856),(1355,130307430326444),(1356,9445746397716005191837),(1357,69822679785494),(1358,139102651064525),(1359,139102651064477),(1360,118761685901447),(1361,34088081924113),(1362,118757994446983),(1363,549493036112338997),(1364,8302034753247350726816),(1365,15369674899),(1366,15369732309),(1367,8302025743848535875744),(1368,69823015346224),(1369,9445872495206566863053),(1370,138554371571901),(1371,9187586561223779877033),(1372,68726725247029),(1373,15503909011),(1374,9187519006129790566568),(1375,8412688176298285482134),(1376,1062977070777794597),(1377,8560329700476370673800),(1378,53330475188253),(1380,14765695186),(1381,16711983287),(1382,9076798003793396162710),(1383,34088417493021),(1384,1148557009912266936),(1385,8523224525002509721750),(1386,123709555146902),(1388,30829748465705265861550086),(1389,810740302977540228),(1391,103366375415977),(1392,125906363785385),(1393,8449455565305607004329),(1394,8523251547150365376678),(1395,9408911461862038323398),(1396,38386715538020300621275180),(1397,71335183677961894102401192),(1398,224855832567814),(1399,563003285440069692),(1400,15101280465),(1401,25994192765705135744663556),(1402,9445872513898734149806),(1403,572025878662783005),(1404,563017029805056045),(1405,101165808402577),(1407,16617114660564635238629881849370001412),(1408,16040902799),(1409,563000534513369133),(1410,391858251249369095),(1411,98531217857769513719308294),(1412,136903963353298),(1413,121504558719036),(1414,68723637747741),(1415,14295908485),(1416,139103322169557),(1417,116010826244260),(1418,140754200363192),(1419,140754199969961),(1420,9335097462319832539309),(1421,572025879535558743),(1424,125908847075538),(1425,70126147164366527908053128),(1426,8560320698774741164228),(1427,9408979023553500029150),(1428,123707407540384),(1430,101166412464278),(1432,9445881507354093748384),(1434,4685909891720273322016),(1435,9224227824150620070045),(1436,1044953873960206407),(1437,127008023134358),(1438,544996034964398118),(1440,544994935452770340),(1443,4649011904371877331020),(1445,47832447107091),(1447,99517145022614),(1450,9408979025203304448222),(1451,3209981195394148917252),(1453,999917878961823879),(1454,999917878961766535),(1455,572017629976780822),(1456,3763487110841554223108),(1457,140204712927415),(1458,9445872513898734256301),(1459,53332622811168),(1460,119311306784854),(1461,83019436843090),(1462,30829305680793252013326340),(1463,1135008822265348150),(1465,247606143699950350403966746630),(1466,9335174032859279843512),(1467,572010485164728352),(1469,1819487238497837088),(1470,4058752127205888016406),(1471,999917878961954963),(1472,1071983716921057446),(1473,1067474069577007261),(1474,71939646596761015184359593),(1475,846777347407683748),(1476,234202575329607684),(1478,1648378493358686257),(1479,77078245480485829779841196),(1480,14765695109),(1481,3763541157889266212870),(1482,463904850171043881),(1484,3837386668332997222408),(1485,423386199232012307),(1488,1013428675763691656),(1489,104465954168998),(1490,104465886945446),(1491,121501739794500),(1492,1035945575865442455),(1493,4685941425714160394281),(1495,468429893160902701),(1496,37782252628212985899728942),(1498,68726725238869),(1499,122060287959238),(1500,11878776864),(1501,382835658697400326),(1502,69827377856572),(1503,2576175538225075449395465706487852),(1504,572010485164728400),(1505,50583374045252),(1506,118761685713056),(1507,123709555400888),(1508,454896551270432809),(1509,12839492374438441771036),(1510,572024229798355023),(1511,74357498236005667501957255),(1512,115461003124883),(1513,117110270566547),(1518,8302034753247149424800),(1520,30829748429675369062522886),(1521,12818284576),(1522,222109872152620),(1523,34088887230481),(1525,563017029469773901),(1526,123707206213792),(1527,238713322386726929),(1528,554003234286264358),(1530,14647106637931078631428),(1532,2287666511357753499685),(1533,468430991934283783),(1534,468430992672546863),(1535,53330475032593),(1536,118208842694806),(1538,6612323053149434420283905973493782),(1546,828761848916770973),(1547,15089828495700107870212),(1551,572025878461669447),(1552,29688357502980),(1553,14610258207224705490976),(1555,68727664844845),(1564,1947346557761475209648865485570052),(1565,382835657086787590),(1566,14905541200598582689821),(1568,15053115190025522962517),(1569,123707407466646),(1573,1153061709319823535),(1574,631424986976103888759909777558),(1576,1787958740423688198),(1577,15053115172981817532478),(1580,17114243126),(1583,7305658333200229924999),(1587,382845004613591063),(1588,3468379745757845430295),(1589,423386199433330741),(1590,9408695262138332397718),(1591,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752736,get4 s2752736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x612049cb4f0e99 0x8340c2c0f50872 0x2cc22984950433 0xc04983a511e2) (w 0xe9447880b3046e 0x24c077872c8127 0x3c003806b0006 0x18ac3fe81e480d7)) (q (w 0xe02077c7550127 0x2cc077828f0126 0x12541ec83a5080e 0x10e43f940938006) (w 0x1e6c0a88092849b 0x1ac237846d168e 0x3c003844108a6 0x1ae05988f0801f))) (q (q (w 0x1d82049c05f0499 0xb7c3fd400f801e 0x66c580424d8c56 0x1c230879a8623) (w 0x2dbc0c18754864f 0x3cc0e343618eaa 0xb7c08e811900c6 0x270c02587708703)) (q (w 0x117e00780070936 0x189a1b0c14906c1 0xc2c402813b0622 0x17542d980c50292) (w 0x117c1b087530512 0x126c4e1804b0006 0x3c24a8327000e 0xc4600384630e7a)))) (q (q (q (w 0x2c042c0837501fd 0x7040e1819b0486 0x42c40288070c4e 0x16cc2ea80c50616) (w 0x1d3424a876b0512 0xc9c188879f0006 0x129457686e481ff 0x12c36c410b8882)) (q (w 0xf64008810b1796 0xc4407f80ab0217 0x3fe0078007064e 0x8da188c67f02cd) (w 0x11041e743278992 0x1d1c07f83270992 0xf3e003846b0006 0xf3c132c2650ee9))) (q (q (w 0x3fc1938453092a 0x61409b43cf800e 0x2cc22984950616 0xf645a383a5080e) (w 0x3fc19384c90882 0x616003846b079e 0xd821e9c43907a5 0xc1e7818516c6)) (q (w 0x60a0c2c0ff092a 0x1cb43988327092a 0x3fc0c280031082 0x6160a880fe8307) (w 0xc3aa8b630e8d 0xd84221826486c3 0x12540c1846f030a 0x60e07f800708a6))))) (q (q (q (q (w 0x97c2dd829702b9 0x61627b88c882bb 0x2cc11b82a302b9 0x11ac5a383a5080e) (w 0x132412480070882 0x3c0c183d901fe 0x996239859082bb 0x1324003815d0215)) (q (w 0x2ac007818301fe 0x5c45c34007801e 0xc1c18081c6801f 0x1e00387b681ff) (w 0xf1a085c0f50419 0x2bb41bd839f0da6 0x133c1f981cf028a 0xf64201803309a2))) (q (q (w 0x5245a7415d8f8a 0x2cc3a987610307 0x1cf400387c50006 0x73e003815d08c6) (w 0x1c0ae84610f69 0x47411382de8603 0x89e1e880650112 0x89c1bb84bd0215)) (q (w 0x51402f80b30e4e 0x270c611839d027e 0x2d40568aed0c82 0x1f14019845318d2) (w 0x5740e783d90806 0x1cf40df8301000e 0x42e003815d08c6 0x5763ad8ae10f2d)))) (q (q (q (w 0x9a20e7c0f10419 0x30ec17a810703da 0x162452c855f0d32 0x19042f885ed0706) (w 0x23413180a9059e 0x100c01983f3138e 0x1cda083c7c507b2 0x310a0c1c74d0306)) (q (w 0x836059846f046e 0xa3c39684b70431 0xc0c18237041a 0x11bc22987c50166) (w 0xdda083c761020e 0x83625e8183898a 0x12dc0a8819301dd 0x24a077c7550c56))) (q (q (w 0x1f1405980ef051e 0x42c08380030f36 0x54415140ef800e 0x1d6c3e280b3020f) (w 0x42c00180ef0e8a 0x25943ba40ef800e 0x72403c802e8327 0xea45b9804d03a2)) (q (w 0xfc46378185073e 0x2eec116843f04a2 0x18ec320864f0cee 0x2ac164808d015a) (w 0xbe019800307b2 0x616162816504a1 0x7465b982b90d39 0x932113c10b0f35)))))) (q (q (q (q (q (w 0x51a131c48b0ac6 0x12dc131407980f2 0xa8c3aa872d0c56 0x2cc00180ab046e) (w 0x1f141ec8403005e 0x42c0778227000e 0xbe4958376800f 0x3be16f8933038d)) (q (w 0x153c56985a10e1d 0x1e00387b68217 0x9920a3c1f30321 0x9ac136860905fa) (w 0x73e05e81ce844f 0xd0a131c1f70321 0x9960c886910d7e 0x9bc29081f7006a))) (q (q (w 0x128c1ec840716be 0xc06001800705ee 0x9921b0c4391549 0x238c1d3852103ee) (w 0xcc00182f70c22 0x1c3e283d90806 0x1644047823884cb 0x223c4e388ab09ea)) (q (w 0x1b0c2e4801907e2 0x8e62e48beb07b2 0x5721cecb290ed5 0x23c4df415d9652) (w 0xa741a1408f800a 0x23c0578001002e 0x101c147839d02ba 0x128c35286b90b92)))) (q (q (q (w 0x23e24e82370942 0x2e4000c001015d 0xfcc237808f011a 0x12840df83d90472) (w 0x197c2e48beb0946 0x23e0038c410cd2 0x2be3b581510739 0x222c0ca80ff1749)) (q (w 0xa3c11d8adf11b2 0x1274047866b015e 0x23e0df828f000e 0x2be0548237169d) (w 0xc6a049c0930f2d 0x24c53682b7053e 0xdbc29483f3064a 0xf64057864916ae))) (q (q (w 0x127405b80b3051e 0xc0417b8675037e 0x1c25084a3011e 0x2cc057863c811f) (w 0x2341ec84030066 0x24e04781bf0f8a 0x2cb409f8c511845 0xcc059808d0126)) (q (w 0x23c3e283d90806 0x275a049c1bf051e 0x99404940af89d6 0x37a047c761011e) (w 0x17c06280ab046e 0xa24003849d011e 0x18345c683188127 0x24e04987708173))))) (q (q (q (q (w 0x2ac22982190e59 0x1d34062815107e6 0xc1ec80930e8e 0x1c24e8495011e) (w 0x3fc45d81c682bb 0x22bc1f8815c837f 0x8620aec007011e 0x1d54055872d0916)) (q (w 0x1d340a880c502ba 0x125424e80930e8e 0x24e04780070006 0x294056864118dd) (w 0x2b4443415d87e6 0x31ac0474219814a 0x55415140938126 0x164428f83428473))) (q (q (w 0x9ac34886090d7e 0x128c200822704da 0x7d403c831e844f 0x74203cc2f7132e) (w 0x2bc0e8c313058a 0x1a3402680790322 0xdf41c486790c9a 0x190431b863b0c8a)) (q (w 0x22b40ae80ad0d4e 0xfc411680ab05ee 0x101c05a84a30942 0x1c1168011044e) (w 0x24c1ec808f0006 0x226c1318610815f 0x1c24e80ae82bb 0x742057c09304ca)))) (q (q (q (w 0xdec11682f700f2 0xdbc0268325070a 0xc24e84a10946 0x12c05583f3000e) (w 0x193432086790c8a 0x29400880ad0c6e 0x23c04983d9015e 0x2b52001c09304ca)) (q (w 0x3144504007818a 0x1e648e8530809b 0x23e0aa843b01c5 0x2e0413b820f1239) (w 0x24e0cd810b15a6 0x237a057c46116ed 0x22d44be410b82da 0x12d41bb4191838e))) (q (q (w 0x89e24e87c483a3 0x71a131c567038d 0x222c571893711be 0x15540db81bb03fe) (w 0x642132c17100be 0x21d4286419185b6 0xce41b343018a1e 0x20bc2cc8258864b)) (q (w 0xdc41d783248673 0x5440744325942a 0xe1601a8b6086fb 0x1f0a1c4c5a9156d) (w 0x8f440b439d85f2 0x9aa11ec25704ba 0xcbc55a43a98456 0x12241bb43cf8a1a))))))) (q (q (q (q (q (q (w 0x15f431343d188f2 0x169c31685be8803 0x110e2458a98887f 0x117e3cd88590f6d) (w 0xd52236c33b0805 0x11ce1b18367075e 0x121a252c56d0a65 0x16542874327864e)) (q (w 0xf1e0a283c6890f 0x1f1413683a50709 0x22ba1c2c3d9080e 0x246c00644b588c2) (w 0x69e0ff81a6899b 0x133a1dcc3b906bd 0xc1c14044f5960e 0x13de05f827c860f))) (q (q (w 0x2c5a281c4b71531 0x63c443451f852a 0x129619d84a4831f 0x2b9412089130731) (w 0x1844290815c8a53 0x1f6a0aec8ad117a 0x40a2b1c443147e 0x122c126410385e2)) (q (w 0x15d62b38814849b 0x18022bbc43b09c9 0x2ac3a1459185be 0x26c0788a428ba3) (w 0x17760af87d48ba7 0x241a2f1c2f71729 0x14022f2c5a90a96 0x25e2280c4eb02c2)))) (q (q (q (w 0x179e2ea861f0776 0x17be21e85510b89 0x14aa304c54b0a55 0x15d44b1452b8aa2) (w 0x15d64bc830d1116 0x47230fc8db038d 0x143c28580230bee 0x191e05b84048047)) (q (w 0x2bb45b0836918a5 0xcd40114649815a 0x142c359850e8047 0xcd40bb850e8c9b) (w 0x194602085348c9f 0xf6427a8aed0d81 0x194e49f875289eb 0x2ce232ac57b0a61))) (q (q (w 0xd1c299465b866a 0x71c46386548cbf 0xcbc44c46558b5e 0xbdc32488948cc3) (w 0x2d41ec849d0c8e 0x2cdc0e34649844e 0x1926324876e8ccb 0x18f2334c53f1395)) (q (w 0xbdc18d463d820a 0x2bac0ef850c8cd7 0x2bac0eb850c8cdb 0x175c23f86028cef) (w 0x12960bf84a48cf3 0x38214dc3050535 0x7456d4305818a 0xa342e0467b823a))))) (q (q (q (q (w 0x19fe21e867d8b5a 0x19fc3b846498c92 0x1924340c5e30cff 0x178c33e876a8c93) (w 0x192632487990fee 0x19fc2f382ef1729 0x1eac3db85a706ee 0x192423f84930bca)) (q (w 0x49408b45e78bca 0x19264778b55025a 0x175429f89df0a01 0x179c2f287b70f56) (w 0x48c2e988228d0b 0x1f8c324861b1602 0x20dc1b883730736 0x17542d3867d0bfa))) (q (q (w 0xfbc34287a9087a 0x179c2f284f107fe 0xe6e34087aa8247 0x48e19f85e50246) (w 0x139a2f3c5a90c11 0x24ac3ed44e7829a 0x10dc0a68443147e 0x48e055873d0246)) (q (w 0x1d4a221c495136d 0x80c11441238246 0x1352101c0890106 0x31407346098786) (w 0x138c18e461b851a 0x1c9c4a88181028a 0x2cc3228449115a 0x1dc417b82270c8e)))) (q (q (q (w 0x29405683d913b2 0x1dc218ec43d093a 0xc743d585e310e6 0x1e6c39e843d0292) (w 0x48c47680ab0c5e 0x8344db41238ea6 0x98e2ec8262841b 0x180c2b380ff0cc9)) (q (w 0x191e47f800c863b 0x524070805900a6 0x101c32d800c8c93 0x2cc05e80db0186) (w 0x16fc2cb85990c92 0x1d0c2a885ef087a 0x154448345bf87b2 0x124c2fe46498b4e))) (q (q (w 0x19242df44938aca 0x178446981230156 0x1d4c2f2839a8b7f 0x19262ee82508737) (w 0x1c9a1cdc39b0b7d 0x89c059844917fe 0x2b2c21e877105ee 0xe6c317879b0ea6)) (q (w 0x48e3b081230b7e 0xb7c30082630c09 0x6be0d785fc84c7 0x98a183c19f060d) (w 0x15ec491439b8916 0x17e41738aea8b7f 0x31419e88e68cb7 0x56c128433d8616)))))) (q (q (q (q (q (w 0x237c0f0811c8ccb 0x237c1ca467d85ce 0x474070867b00ba 0x19ee09187b2872b) (w 0xfb2183c5b7060d 0xad404ec09d089e 0x246215ac2411146 0x16ac5ba43ed883e)) (q (w 0x1a0611d88a8889f 0x1d2342c53f1139 0xa3c2764075898a 0xf4e0ab83d289db) (w 0x2e3a344c5411731 0x16d4506468b8b66 0x99614782648d1f 0x372280c53f0a01))) (q (q (w 0xb9441640dd81b6 0x14240f18a968d27 0x167430185a307f6 0xb9412e849104ae) (w 0x141653c85048a13 0xc7234bc423178d 0x18bc2f3431d85be 0x1a6e14989048bcf)) (q (w 0x1a8e149843d15a1 0x1e6a352c4b70ae9 0xa4c58a46a78bce 0x174e07a85d28d67) (w 0xbe0a88a3f005d 0x16762c9859d0501 0x3fc0e385d90569 0xc1c58c85d99116)))) (q (q (q (w 0xc1e2a3823b09de 0x6fe07f8941037d 0x255235bca7106ed 0x28f235dc4c50af2) (w 0x13409144b38966 0x1eaa35ec5ad051a 0x1edc3b887531102 0x1af4091879b0d36)) (q (w 0x1a8c33d46bd8f66 0x16fa33dc7b30d7a 0x13bc15a81c70a8e 0xc3420046a38606) (w 0x1540704401898a 0x1664385837c8d7b 0x19ec149843b1482 0xa4c2f7437d8246))) (q (q (w 0x48c33d862f06fa 0xdf62e887648247 0x1eca226c44d022d 0xd1c35d41238246) (w 0x19ee2d388008bdf 0x147c31488b706f9 0x89c11b437d8246 0x2cc48b80ab06fa)) (q (w 0x48c14a805f01ca 0x28521bec761087a 0xce40b783251752 0x1a6c02f826501ca) (w 0xffc2ab8291087a 0x1ecc1be812307de 0x8f6445823c8247 0x2252192c5410ea5))))) (q (q (q (q (w 0xf6424e840518ce 0x238c25286108673 0xdda1bec49d112a 0xb7c35185670cf2) (w 0x29ac19f85bf0baa 0x13bc33083ef07fe 0xc943d586530a76 0x129609180030ec2)) (q (w 0x67c24a846d0a69 0x14ec1ec839b09c2 0x16dc27781230006 0x218c1ca439b8916) (w 0x122c29d80230c9a 0x2ac39e81550736 0xce43cd843909de 0x129412f87610f6e))) (q (q (w 0x194c19287ab050a 0xe6c32d81230006 0x10e4055873d02aa 0x12943db83390f36) (w 0x14ec12f82850ec2 0x194c19287ab09de 0x2b9a011c1230006 0xbb42bd849508da)) (q (w 0xa5c58c83d90322 0x1eac27785bb0046 0x175429d8653064a 0xe5609180030f6e) (w 0xe841bd8497111d 0xfcc26b86390032 0xe6e39e84630286 0x194c27983d9072a)))) (q (q (q (w 0x1a921cac1230006 0xe5428fc79b0c56 0xc943d587b70b5e 0x8c2dd82970ca6) (w 0x1bb21cac1230006 0x47403483d3024e 0x544172848b0232 0x11dc25584e080d3)) (q (w 0xbe21c8151005e 0x16fe22985f71149 0x18e639389511545 0xf4e31c87dd07a5) (w 0x1d4a1e4c3c9155d 0x1cf401785bf07a6 0xdf43cd806980d2 0x2c643b8839505ee))) (q (q (w 0x198401182970c9e 0x194c19287ab09de 0xc29d85bb07b2 0xbdc1be40238246) (w 0x16542d0827a872b 0x125422984f487a7 0x194c625896304c6 0x1cf419287ab0b5e)) (q (w 0x193609180030156 0x19342df85f90231 0xf64008853b0ace 0x17543b885d30292) (w 0x1eac27785af094a 0x2ac39e8653064a 0xffc09180030ec2 0x77c33c44a587de)))))))) (q (q (q (q (q (q (q (w 0x12942868aeb06ee 0x1d8433080ab0e7a 0x1eac277853b14d6 0x48c0018653064a) (w 0x1cf4625824c894b 0xc19287ab0156 0x12943cd862b0246 0xe5419c424d8ec2)) (q (w 0x1296001853b07b2 0x83c19d806b0d59 0x16dc0cf89230a6a 0x1ae27780030a76) (w 0x1edc252802f0f35 0x1d8419287ab049a 0xc72017c1230006 0x8c2b385f300d6))) (q (q (w 0x1cf4252879b0916 0x1edc01787610156 0xc943d58653049a 0x2baa017c1230006) (w 0x14ec0a6802f0cfa 0x1edc252879b0916 0x13bc12680ab0e7a 0x194c3b083250f56)) (q (w 0x310a017c1230006 0x1dc454d80b3029a 0x1cf4252879b005e 0x1d8412687b70156) (w 0xc19287ab0046 0xd3c006402f8246 0x1a4c0c8857b15ce 0x13cc01183d90736)))) (q (q (q (w 0x194c277864f1632 0xc943d587b70a76 0x147c0918003005e 0xc943d587b70b5e) (w 0xbc09180030ca6 0x1dc405983068323 0xffc24e8395080a 0x1eac29d83d907de)) (q (w 0xbc0018653064a 0x1762126c1230322 0x8c1f783ff00d6 0x1eac277802f1632) (w 0xc29d8653064a 0xbdc03440238246 0x9343cd80230ee2 0xbc58c864f0322))) (q (q (w 0xc943d584ef0cc2 0xc29d83d90ca6 0x14f43d840238246 0xbbc308402f8f52) (w 0x14cc2d0856d0502 0x101419d80b30a6a 0x1a624e85b7112a 0xc4a035c5170805)) (q (w 0x64617b822d0022 0x1952126c9690f45 0xc0c57285a10482 0x10e459c43078336) (w 0x1294059879b11e2 0x9c18387b70126 0x6dc0dc81d702fa 0x93429d819b0512))))) (q (q (q (q (w 0x24e001876100be 0xf641f9826109e9 0x114c47580ee82fb 0xc7c0a2872702fa) (w 0x2db40f581ed05be 0xcfc08181491136 0x191432081a9030a 0x14543cd83d90022)) (q (w 0x8b405680a5049a 0x1d8401180930ee2 0x3be3d181230006 0x13241c28237062d) (w 0x24c3b8822d01de 0x1d8405580a5015a 0xc12685150046 0x2cc14f40938246))) (q (q (w 0x95c15b88f10642 0x8145c28b810676 0x7140cc81b9042a 0x24c147823d0382) (w 0xc29d824d00be 0x1eda049c0230246 0xbbc5dc40ef8672 0x5b409f83d30376)) (q (w 0xa240768b2d0216 0x14ec049805f018a 0x3bc01181230006 0x3b63cd876104be) (w 0x3be0de82b916e5 0xdac22a832b07b5 0x13a4553410b8dd2 0x5641b5850f0dd2)))) (q (q (q (w 0x644128832314b2 0x28bc4e184e307e6 0xc29d83d90f7a 0x1914279822d01de) (w 0x5720bec0a5015a 0x2a9c08582f7093a 0x1ad4346817d0d92 0x2b402580ef0c76)) (q (w 0x8b400884f3014a 0x1d843b8879b07b2 0x6a409185e101da 0xc9a025c0930046) (w 0x8c0d487610156 0x2cc54d40ed8096 0x3be39e87b70472 0x122c21c862b0a05))) (q (q (w 0x1dc4055873d01de 0x3b402580230ec2 0x24c13280228097 0x12e3c080238096) (w 0x255a049c3e511fd 0x22c428581e30bee 0xdda076c33110f6 0x1eda077c47b091a)) (q (w 0x1c4c3f3410b8886 0x2b3c3b2415d8baa 0x27ca0bec2ef0616 0x151c43d4191842e) (w 0xec4043419989de 0x71a0dec0730276 0x127452942058402 0x14cc1cc88e48473)))))) (q (q (q (q (q (w 0x1f2430582ef0ada 0x16dc24e80690b0e 0xaec165869c80d3 0xf742e7844484c3) (w 0xb4434e42658942 0x1684572429f857e 0xcec2b682ef0a72 0x101420488110f92)) (q (w 0x1f241be42bf8b6e 0xd420442d1893a 0x1642183c0b704da 0x56c57f43138922) (w 0xecc1bb415b82c2 0xc6c17989f0862f 0x8b40ad431d8642 0x1754625831282b7))) (q (q (w 0xc9e1ee84048627 0xdf631b86570161 0xe021cac3df1735 0xf7c20243818296) (w 0x226a1ccc37d1842 0x199a1cdc2fd0302 0x24bc20143d388ce 0xddc1de804687bb)) (q (w 0x14c06481a10a72 0xf8c383834f065a 0x16dc4ad8a470b3e 0x6863cd80230ffe) (w 0xcb63e483dd0c21 0x2b540d08107052d 0xe2c18b4107885e 0x41c06187068343)))) (q (q (q (w 0xc5e05b8998820f 0x1c02083c1070f35 0x29c322438b90d6 0x1a9c08343bd8142) (w 0xa7a083c0230f02 0x124441c429f877a 0xf761168bc8877b 0xfd21efc2311365)) (q (w 0x9b2221c47b07c6 0x1bfa222c22d0312 0x21dc09d445592e2 0x6f603881bd0266) (w 0x1ad431189cd09a5 0x2fec29b801b0ada 0x6245a0816309fe 0x2bd200dc4eb0a7a))) (q (q (w 0x2f220b1c5d5061a 0x129611685010bfe 0x2a2a269c4331025 0x13a621684830a0e) (w 0x191227ac2fb0d39 0x8c400c89f1020a 0x2f24380858f045e 0x242c281c54302c2)) (q (w 0x2dea283c143058e 0x85c18f451784c2 0x30f228fc51705ea 0x3229bc9850d86) (w 0xf945264591809e 0x10cc5c883f701c2 0x173e5c887ed0b7f 0x2cf22e9cb91143d))))) (q (q (q (q (w 0x9822ecc6690356 0x88c5ff832117fa 0x9860a186c30d9e 0x9841bd837f09fd) (w 0x27f2130c54309d6 0x225429081f7074e 0x1f2430888e104d2 0x127442f82f7016e)) (q (w 0x17ce24885ce8a43 0x19222ffc1490b7d 0x8b418b839505f6 0xc5c4e985dc8c17) (w 0x8b41ca860b04a2 0x182e2be86228bbb 0x8c43ef80190c79 0x1c040b08bc90b1e))) (q (q (w 0x11b41af42318bba 0x134c219805d07ae 0x1e8c281876088db 0x18de19087530a07) (w 0xc844a883c108d9 0x17543f388370726 0xadc26a87530f6e 0x15b42ec87aa88db)) (q (w 0x1f9c3118c4b0ab6 0x1d4c3d187b71116 0xbbc31b846d092a 0x11b615b83210636) (w 0x11b42ecc13f0b9d 0xddc305888a88db 0x12543a985030f6e 0xc8418d84d105de)))) (q (q (q (w 0x50c39e460b856e 0x124423d848d0c16 0x1cf2236c46d08a6 0x140c29b860b8a0a) (w 0x13545b38b350ea6 0x140e24e89d50642 0x50c09f85f30e59 0x14143b046378a06)) (q (w 0x1e8c39e82310c77 0x127428181430c6e 0x8c632982b708da 0x188400d85af0f55) (w 0x1cc0a780848037 0x1dc400d82ef0c72 0x7a424a810b0782 0x134426b873d03ba))) (q (q (w 0x124423d856906ee 0x18042ad839708a6 0x1e8c3db85d5102a 0x1cf200dc7530046) (w 0x6c09f8143077a 0x14dc30587608037 0x166c32987a308aa 0x2cd430286010ab6)) (q (w 0x134426a8b6708a6 0x6c24e89d50ea6 0x31442f8730810b 0x10cc02e80e10166) (w 0x5142ec849113da 0x6c042813f0286 0xdf200dc5e10462 0x8b418b81891696))))))) (q (q (q (q (q (q (w 0xdf2042c18913c6 0x53c0364231872a 0x10cc02e836680db 0xef61eb8b6a872f) (w 0x1eaa22acaad0035 0x294c22a446d864a 0x2cc0a781e488ab 0x6241908b7d12a2)) (q (w 0x16bc2b687ab064a 0x5740b186210c46 0x56a0aec5d50ea6 0x94417880a1014e) (w 0x8b419082170636 0x15ca0b1c73d0ee2 0x58c3b0888b0afa 0x124423d848d06ee))) (q (q (w 0x1254085877102ba 0x1edc3a982b708aa 0xc9404287708217 0x124c3b087ab041a) (w 0x50c39e88490626 0x2162ea87530046 0x42a0aec18916f9 0x21600d87b7010a)) (q (w 0x2d9c5f28b351389 0x874111831b09aa 0x1d4c15b849d0642 0x23742c880828217) (w 0x3d408784c70762 0x6fc07f89030266 0x1c42ee8771018a 0x141417382630ec2)))) (q (q (q (w 0x51439e87270922 0x1274085813f0286 0xffc3a980850c0e 0x1b2042c2b70036) (w 0x1b610a895100e6 0x165c085c43314e9 0x1b448587610aea 0x12541e0873d0286)) (q (w 0x159c3a984d709a2 0x159423d837708a6 0x124439e8143102a 0x1b63db85d50c02) (w 0x31429b85ff0e79 0x13442298b6713aa 0x20743b884d5166a 0x114c300849d0b8e))) (q (q (w 0x1b424e875309a2 0x1cf200dc01b010a 0x1b609f81430be6 0x5242e7401b8036) (w 0x6c3cd40858922 0x136142804c8037 0x10cc1fb83bd0b7d 0x2f241ef870082c7)) (q (w 0x79602780de837f 0x2b22106c395182d 0x98e1cf840307ae 0x2ffc3b882f50a2d) (w 0x2d9c36186cf0ba6 0x134422c845309aa 0x98c28387610286 0x134422984d50ea6))))) (q (q (q (q (w 0x5240b142638286 0x58e131873d0922 0x147c131cc590ec1 0x50c26b84670d86) (w 0xc5c05986ae85cf 0x16342c584330892 0xdec39384ff04c2 0x1afc36183c506fe)) (q (w 0x141c0a182630a3e 0x141c31982e70a86 0x1d4c264801b0b76 0x58e0b184970936) (w 0x58c130c0850e79 0x13441e384ce82c7 0x58e0b187a285cf 0x4ea189c54706cd))) (q (q (w 0x31643b8817d018a 0x1b0c039814f0a3e 0x5f63a983770e4e 0xdee24b845909a1) (w 0x100c19d8a4d06bd 0xf045c88b2107ae 0xcc426884d508a6 0x98a1decaab0866)) (q (w 0x1b0c111851f1216 0xfe20bec75302fa 0x1741af84490412 0xf040be83c50e4e) (w 0x2ab4229848d09ae 0xcc4219844306f6 0xef424d849d092a 0x6c2dd863302c6)))) (q (q (q (w 0x58a0bec2610992 0x165c2004209955a 0x20c53a81db0452 0xf2c02e8433010e) (w 0x82407789ed00e6 0x16ec2f086330baa 0x4fc0b184c90036 0x6e0be81450286)) (q (w 0x221a041c2851141 0x5c0f781c905e2 0x8b412883210636 0x1d84147823c82c7) (w 0x58c163826082fb 0x58e1ca822d060e 0xa3c4b780c301c9 0x17c3b084331722))) (q (q (w 0x1344229801b03b7 0x324072416382c6 0x10cc064cb9112de 0x114c3b8805f0512) (w 0x314072420989a2 0x1dc402f82890866 0x6c0b182088453 0x854190416380da)) (q (w 0x10cc2aa83668413 0x2fd211ec05f0662 0xbc434a43bd816a 0xf7e1e58ac2878f) (w 0xbd417881c90d3d 0x119c18d825106de 0x984116890b058e 0x135c0b184970936)))))) (q (q (q (q (q (w 0x1a541e282248807 0xbd417881c90442 0x242c163831b04a2 0x6a42018261045a) (w 0x58c24b849b0036 0x16644b3406d80da 0x2f40618401001a 0x11ec24680e506ee)) (q (w 0x1d840ed817d051e 0x6c219805f0baa 0x58c24e87b700da 0x1a4200dc01b0452) (w 0xf8c46b406d8d7e 0x6e00d879a82c7 0x1a6432283bd1461 0x173a0bec2f10206))) (q (q (w 0x6e00d848302a2 0x76e301897504b5 0xdf2112c5f90cd9 0xcdc2884229811a) (w 0xa7c5e443c582ee 0x10061638250853f 0x100e0a181450e29 0x76a221c1431215)) (q (w 0x166c2d18a7d0726 0xb942de883b07fa 0x29420edc4910a12 0x293c07480e300aa) (w 0xedc2c04393829e 0x167420a820b0a5a 0x16cc31086230b36 0x12bc20f840a882b)))) (q (q (q (w 0x119e02c80e488ab 0x6b2241c4610bd9 0x6344a544c78026 0x14bc02281a289ff) (w 0x193c00641a38a62 0x140e40c8359035e 0x11dc2eb8959035d 0x2d9428182e88a0b)) (q (w 0x2b3420685950c02 0x214c08f80fb01fa 0x13840a685d706e6 0x1412281c47709ba) (w 0x1e42283c78307c6 0x137428380230a06 0x16ac3c7450388ee 0x175c23b81af0a56))) (q (q (w 0x165c28287808a0f 0x141c09181af0a56 0x11dc26e85d70a06 0x8c00d87808247) (w 0x121c0bb800c8a07 0x10341ab8359159a 0x140c0d7878f1032 0x47c07d84dd0246)) (q (w 0x13840a680fd05d2 0x11dc30085fd03ce 0x214c3c740fb8bae 0x3ee091850301f6) (w 0xc3a07ec14117dd 0x114140411f841e 0x6be1a2840a8247 0x2baa174cbf10c19))))) (q (q (q (q (w 0x6ba0f0c50d03c2 0x320d7c4ad083e 0x167c29c4359943a 0x2c9a23bc5b50816) (w 0x129c07d45058b62 0x11562d884548a0f 0x29420b1c47d02c5 0x3a40718a5500b2)) (q (w 0x14ae16986648a2f 0xdba118c2310731 0x86c367439988ae 0x1da401187668437) (w 0x14de2a2850e8a5b 0x14e6011801b0ef5 0x14122b2c4bf1311 0xbdc5af4505895e))) (q (q (w 0x12262448aa88ad3 0x8b405280ad15e5 0x38c60082968ae7 0x160624089288aeb) (w 0xd0629283410a45 0x1382292c48507f9 0x11d4270458b871a 0x16f624288328b3b)) (q (w 0x16fe21180c7109d 0xfea2e3c54b142d 0x16a42e343fb88a6 0xfd621883f48b8f) (w 0x16b411d85f51055 0x149621785248b9f 0xd761ae8b251111 0x174e21b862d1661)))) (q (q (q (w 0xbaa2ecc8fd1791 0x13a446142eb828a 0x9c1fe44e9885a 0x29d41988a7687fb) (w 0x17ce3288a168bbb 0x7560ea81cd0641 0x4720e7c149039d 0xc8208bc1170552)) (q (w 0x2b32154c2cf0282 0x13bc29b45f5894e 0x17e621484468a6f 0x1eea2fec47d07ed) (w 0xb2416387431076 0xbfe19b82fe8bff 0x21e40de81ff18bd 0x12145ee41bd80de))) (q (q (w 0x164189835483ff 0xb3c33543138012 0xfdc010896c8c03 0x12142928a5501d2) (w 0xec41ea460382aa 0x9ec2d1880e87ab 0x2372302c0cd05de 0xee602c83cb0772)) (q (w 0x26d425d89b10821 0x182e06b83e1153a 0x27a1a9c9a506a5 0x16e45254633848a) (w 0x2b3231cc4270c6f 0x18f62d58429018e 0x14d2324c0c70891 0xd2c27785470416))))))))) (q (q (q (q (q (q (q (q (w 0x14d62bf85830b6a 0x16e412180d304f9 0x15fe2da840e81a7 0x2ec207cc0f912fd) (w 0x183c51381fb0532 0x11f446a41fb8b92 0x2bd410788828533 0x160a326c5d50c42)) (q (w 0x7641024651841e 0x5419441d9854a 0x16dc1a78bce802b 0xc0c3288530840b) (w 0x16dc15a825704e2 0x9cc32543298476 0xa02139c23b04ae 0x16dc0cf8923041e))) (q (q (w 0xedc1528328833f 0x13bc2db870d0502 0xf942cd81c30476 0x95a194c09907d2) (w 0x9c611d82a504e2 0x253416e82530601 0x166c0e184ef056a 0x26604c83e907ca)) (q (w 0x26413883290a61 0x1c3204cc4ef0b6e 0x2642d288b500f2 0x7142db84ef0476) (w 0xacc15582730386 0x13bc2db80990b4a 0xb3c39940798476 0x14340f3825a8133)))) (q (q (q (w 0x33c0cf417382e6 0x13bc03c8173038e 0x13bc10240798476 0x13bc3278079001a) (w 0x13dc26640798a8e 0x5ce11d8681050a 0x67e3a480230e95 0x21fa0e1c33f0f01)) (q (w 0x18340f883ab0882 0x23e41c383190c1e 0x79e164886d0b92 0xaa2102c2411089) (w 0x10cc23342418446 0x9c6189817884a7 0xc6c2f881ef13dd 0x7be4e089c70642))) (q (q (w 0x1b61a1806d028d 0x1fe2139c58910e1 0x21b42f580b9070e 0x17242f684410b92) (w 0x2e64ae87c30756 0x9b20f2c0c303c9 0x17aa0a3c26b028e 0x7361668319039a)) (q (w 0xaa60a8843b0c35 0xace17b82cf0631 0x17e215ac0f30271 0x12ec31e42dd8b56) (w 0x3e612280f88603 0xa6218cc62f09d1 0xd4036429987c6 0x1b62138574806b))))) (q (q (q (q (w 0x210dc21b0441 0x31bc5c98659000a 0xfcc235846f08b6 0xcec1d2835d0646) (w 0xf6401188f10f8a 0x2e9a000c0030a76 0x1cf45c481cf0032 0xfcc15085f0839f)) (q (w 0x2a616780a908de 0x125425b863f0f6d 0xd8400680a9039e 0x2cc05a80b702a2) (w 0x1ed419283d90002 0x193c21c84f30046 0x1e43b8853b09de 0xc23686530ec2))) (q (q (w 0x14742ad8ac08003 0xb2419183f11572 0x45c0ef811c8153 0x2e0c08b411d821a) (w 0x114c08e850d109a 0x1cf40aa80a907e6 0x13bc00082490156 0xf64329846d0f6a)) (q (w 0x601180030a76 0x29405680111871 0x1f141ec87610ee2 0x1f1419183f30882) (w 0xa2405980dd11e2 0xf642648b290546 0x427680030a76 0x2ac5f6876081bb)))) (q (q (q (w 0x54406e80010e7a 0x37601187b48003 0x19cc5da8a2d07b5 0x289a08bc36b08b6) (w 0x13ec1ed406b80d6 0xc22d8bb5022e 0x3ae0758264822f 0xb4c5de81d31119)) (q (w 0x73e0e08942823b 0x74e2e584410bd9 0x77e257862b0c99 0x6b2110c0230ef9) (w 0xcd42874265937a 0x151c40542a38a8e 0x2a32192c5b509de 0x146c1c243298282))) (q (q (w 0xa4614883888687 0xd86011801b0efd 0x158a1b5c5b90edd 0xd843d6862f085a) (w 0xe163c680230efe 0xe1426c80fb00cd 0x1eb4216862f1566 0x1e34011877f06c2)) (q (w 0x10b4245862f09ce 0x8c3bf83610f5a 0x3ee25880678f1a 0x122c0a688970d6d) (w 0x129c1bb438580ce 0xe160338385095a 0xe1407d814d0911 0x3ec20f806681f7)))))) (q (q (q (q (q (w 0x3ee1d28c1e80cf 0x16721c2c2930b81 0xebc1bb43898956 0x15040c487d287b7) (w 0x116e24489b08883 0x114607a847908a1 0x11ae1f1847512b1 0x31c236c4271421)) (q (w 0x109c32444798986 0x23c428d80348913 0xc05a8b4b0cea 0x2d6517817c806b) (w 0x18c20bec43d0c35 0x2bc450e44a78b4e 0xf8c23a8a648977 0x136626281bc899b))) (q (q (w 0x21820f2c14f03c9 0xfa43f444e78476 0xc82274c4230182 0x2ef210ec21d059a) (w 0xe72276c55f175e 0xe3c138439d893a 0x2974444835d03c6 0x11845e142718a6e)) (q (w 0x13de17b8ac486bb 0x26e04e809b0b49 0x1be41b785611769 0x146e0ea8bbc813b) (w 0x135a298c5d50c69 0x11a416781ef83de 0x133c1bf85e88a6f 0x1a7c04e437f88ca)))) (q (q (q (w 0x158617a8642813b 0x15044dc89ff04dd 0x3822b1c2f70312 0x31c1a9829700ae) (w 0x107c22d45758d2e 0x9960c0826488b7 0x1832291c3a50a45 0x9ce17b818904e6)) (q (w 0x16762d785db0c41 0xa5a041c5970105 0x169607080e300b6 0x2c433a82f513b9) (w 0x59c34386830cba 0xc1c1184167802e 0x88600d82208463 0x71c1bb84d90019))) (q (q (w 0x4ec07980f501e2 0x18c3f6814b1046 0x1b1c3d4430780ca 0x3fc14d84d98eda) (w 0xf8c153809e8b83 0x1bc1bb81c7001a 0xa9e099807300e2 0xddc14c82ab038d)) (q (w 0x18c039813100e2 0x2f4c4b2413180ca 0x58e0b181828533 0xa643b680b310bd) (w 0x4c409c81630f52 0x52c0318061054e 0x1e2a0c1c065021e 0x1f743cb8183134a))))) (q (q (q (q (w 0x52c15381310272 0x43c030806500c6 0x60e36387a68263 0x13c04342a78442) (w 0xf9400683770762 0xa9c3d28b0907c6 0x1f743cb89950f16 0x1fb409a404f80e2)) (q (w 0x1ea4038804f054f 0x764152876d061e 0x44c09880ff0536 0x194031814b021e) (w 0x1f41df404f80c2 0x81c107804700fb 0x3541bb813b06a2 0x23ec08c800d01ea))) (q (q (w 0x1c402780610296 0x4d2087c065132a 0x26540878111134a 0x1c403080650296) (w 0x4c6363876c821f 0x4d403a829909b1 0x4443d383770f2e 0x1d6248847d090a)) (q (w 0xefa088c3cd0f95 0x1ea42be821300fe 0xa9603087ec80ff 0x21a01dc03b00f9) (w 0x80401d8047075e 0xa9409d8207041e 0x46400680f506ee 0x1940a5807511f6)))) (q (q (q (w 0x1e2c038804f00c2 0x8041834075821e 0x243a03ec07100c2 0xe4109420f88fa) (w 0x4b409381bd00f6 0x24c4098412780e2 0x21a03dc07b0072 0x12443d3807b00fa)) (q (w 0x1e2c03881270232 0x1e5c0b187a9021e 0xddc1d883bb0fba 0x1940a5804f041e) (w 0x12440c1407b80ea 0x345e988fb0eda 0x1f743d4879700f6 0x43c3c5807502c6))) (q (q (w 0x13c03080650296 0xa6c262813880eb 0x1e2c07c89a280f7 0x4d407f876d0d8e) (w 0x4c203ec0f3056a 0xa6409840f981fe 0x26543c580f90266 0x1e5c03d87a900fa)) (q (w 0x46424884850f4e 0x18c03a81c701e6 0x83c1bb807300c2 0x13e032814b009e) (w 0x4cc18380f10b21 0x1944ca87dd0296 0x18ca03ac0610fda 0xddc0e3800d0896))))))) (q (q (q (q (q (q (w 0x1cc038806f0256 0x1843f6806500c6 0x1ec2e0807480f7 0x1e5c01187a700c6) (w 0x1e2c027877d0fba 0x236a03ac065132a 0x177c07b82450226 0x1bc1bb81c7001a)) (q (w 0x194031807300e2 0x1fa03dc07500c2 0x1e2c0888797044e 0x35401b80430082) (w 0x71c0598377001a 0xad409d80f501e2 0x18c0a5807b0272 0x13c3be806100ca))) (q (q (w 0x1fb4023404f80ea 0x80401d8087075e 0x3fc0e3811f040e 0x1fb4157403b8536) (w 0xa6c07f803b038a 0xddc07a82a68077 0x184032814b0076 0xee031804f00ea)) (q (w 0xec00680f1054d 0xee03a80610296 0x341f582ad013d 0x1bc0948377038e) (w 0xec097807300e2 0x18c0328061009e 0x11e5fc888c8077 0x2ba2027c4ab08a1)))) (q (q (q (w 0x172408e87c306fe 0x6344cb81fc80c3 0x18e17e81f50ae2 0x28aa032c2c11339) (w 0x17c427e806f8706 0x2b41f98b030a3a 0x8b423084830b0e 0x9b40f9818e80e3)) (q (w 0x2b32039c22d0fca 0x7e203ac5b10972 0x38a03dc4390902 0x182a03ec0cd084e) (w 0x140c3da407f8832 0x11401c835e810f 0xd1425683be813f 0x1e54000878681ab))) (q (q (w 0xe401b827681e7 0x1184234873281eb 0x3e61b0878c81ef 0x1fa087c5390f11) (w 0x8843c5407f8b72 0xa741c180148223 0x11945df40159682 0x160c0e08aea8227)) (q (w 0x644271831c8233 0x49e2128a7a823f 0x4a631784210a0d 0x286a095c4a90b39) (w 0x167c205841101b6 0x10a42d48a190696 0x4be166869e825b 0x4c639980230e69))))) (q (q (q (q (w 0x4ce21b828d000d 0x176209ac3930e4d 0x1f0a09cc38b08a6 0x27643b8413b893a) (w 0x58e2cf880c8297 0x5f602e814f02f9 0x28a20c1ca0b0e61 0x23a42e3820b0072)) (q (w 0xe6277814b04be 0xc9a0c6c1d30a6d 0x52448a418f892e 0xfbc14887610386) (w 0x1e020dec43d052a 0x15342d481bd1222 0x14cc0d08364837b 0x5c32241a186c6))) (q (q (w 0x9440c28103016e 0x8b444d826d1696 0x70604d813c816f 0x15ca0e3c86d0f6d) (w 0x2a6c45681f58062 0x7d413441f985ee 0x1a3a0fac22d04d6 0x2a6c45680b302fe)) (q (w 0x68c48e803883fb 0x13bc0a5825f0b52 0xbdc3db41a38a8a 0x162c2bb42018296) (w 0x15e453942078876 0x5441038376841f 0x18b4095820f096e 0x4ae100879b05de)))) (q (q (q (w 0x11a100c69b0ec1 0x1ed40a582078592 0x1d4c095879b0bce 0xea4493420f837a) (w 0x2cc05e80c3001a 0xacc39e40c381c6 0x30c0ab815512a2 0x1d84149845f0ea6)) (q (w 0x1ed421d814b041e 0x6f4095879b0bce 0x99418b829e8187 0x9c2095c161045a) (w 0x13bc2d4854b088e 0x4b402e8126841f 0x52c12f854b124a 0x49e06184c9037a))) (q (q (w 0x2a3c2cf80db0821 0x97c2d48a190696 0x266a06dc4290296 0x10945434213818e) (w 0xf8c2fe42218a96 0x80c0ee8676844f 0x10f402e84470112 0x6f42d484ef0a8a)) (q (w 0x382044c14f0f46 0x17419981dd8fda 0x10d40a7854b072e 0x91617b82068407) (w 0x10f4223884d03c1 0x6f42a284ef0b52 0x1df4055820083c3 0x78401d87390406)))))) (q (q (q (q (q (w 0x253a01dc5e10112 0x2f409e4089926a 0x184c30b809b001a 0x97c0cc86310c2a) (w 0x1dc27784c90296 0x10f42238a890186 0x94209ec5a90a8a 0x224312813d02b2)) (q (w 0x111c3b0822d0592 0x17840a585a9087a 0x30c03b854509de 0x10f419a8312827b) (w 0x4f40048a17068e 0x97c2d484ef0a8a 0xec3d181bd0296 0x185c01f81c08077))) (q (q (w 0x171c2f986150c26 0xcc41ab863111d2 0x10f41078a89088e 0x13bc2a280770766) (w 0x97c2d4803b0f46 0x30c26481bd0296 0xf743a9403b8bc2 0x23e201fc7610592)) (q (w 0xa4c01f413d9122 0x52c01d81bd120a 0x167c4c786308077 0x109450c834b0442) (w 0x6f40a5825f0b52 0xec2f080c30992 0x10940b18a188077 0x179201fc14b04be)))) (q (q (q (w 0x19ec3da4163919e 0x10f42a2803b0383 0x58e303803b02c6 0x13bc2d484470231) (w 0x198431841198a8a 0x2a5401c83b706ee 0x13240de84ef00ee 0x10f43d1854b0186)) (q (w 0x3b444441e182c6 0xc7a076c3730662 0x208c22489510806 0xbdc5308247012e) (w 0x26c328819f0f6e 0xdd40a5825f0bae 0x1ed40d18211038a 0x13bc2a2844701da))) (q (q (w 0x58c01d85a903c2 0x1e8c03b81bd087a 0x100409840978186 0xa8c0ac810d0236) (w 0x17dc04b83eb001a 0x175c08c82250136 0x1d8411680ed0f6a 0x2a2401c8447069e)) (q (w 0x6f412f85a9087a 0xdd40b1814b0076 0x1dc2a284ef03c2 0x1e8c55e80c30f46) (w 0xe60de814b04be 0x1cd203bc6290c99 0x100413040978922 0x8b40de875302c2))))) (q (q (q (q (w 0x10c422387610296 0x1ed401c85a90a96 0x31c01f409b8076 0xee01d87b4807f) (w 0x54c0b482b704a1 0x3b623f85d7045a 0x4b4025c04b0f1d 0x170c04d80c30992)) (q (w 0x6f40a5825f0b52 0xdda061c03b0a96 0x13cc076804b01b6 0x1741ef80390136) (w 0x16a401d85c30186 0x12e0de814b0a96 0x94205847f0899 0x49c2cf8a1506ee))) (q (q (w 0x67c50c834b01b6 0x13cc0a9804b02c2 0x1741ef809b0072 0x16a401d85c30186) (w 0x152c0de814b04be 0x26c01f819e804b 0x4c2025c03b037a 0x12c0b08401007e)) (q (w 0xec04d81bd004a 0x80401c814b045a 0xeb43aa4025887a 0xdc02081a08073) (w 0x174c25983d0806f 0x21b201dc4370c5a 0xfe16786010212 0x1772020c2f10ac1)))) (q (q (q (w 0x1f3c22384730012 0x10f401283f90b2e 0x12e55583310aa2 0x232a04dc33308e5) (w 0x2c143208b730aba 0x161c2e580a1014e 0xb5458185ed0be2 0xe7c08a40c3845a)) (q (w 0x36e16a80c30bda 0x2fac2f484fb0315 0xd0c13640ed87b2 0x23c400c80ed0b12) (w 0x1184001835d006a 0x3b612b8760806b 0x1032086c3450425 0x146c5f241158d52))) (q (q (w 0x46e31683848233 0x22e41bb89b11335 0x4b60a786bc824f 0x2922098c23f0ec1) (w 0x115c268414b851a 0x23e40e482d682c7 0x5a616281d50642 0x1d820c5c0cb13cd)) (q (w 0x9643b0416b82d6 0x68613f8760833f 0x1d820d1c2870ec1 0x9743b041bd84b6) (w 0x7561478760838b 0x1d820b7c16f0ec1 0xa143b041e18506 0x80e11d87608403)))))))) (q (q (q (q (q (q (q (w 0x1d820b8c1710ec1 0x92414b417782ee 0x5e61248178841f 0x1d82108c2e50ec1) (w 0x23143b0421385c6 0x89645087608443 0x1d8211dc2db0ec1 0x111c3b0423f9042)) (q (w 0x95e1588760848f 0x1d8212cc8d90ec1 0x25143b0425b9116 0x9964c0876084bb) (w 0x1d82136c7d70ec1 0x224c3b04271957e 0x95612a876084ff 0x1d82141c9490ec1))) (q (q (w 0x3c3b042858d02 0xa1e60a8760801f 0x1d82147c5090ec1 0x92408342918d66) (w 0xa4e1e28760820f 0x1d8214bc4f90ec1 0x92403641db83b6 0xa6616e876080db)) (q (w 0x1d8214ec5cf0ec1 0x5cc3b0404d809a 0x1e603c876082e7 0x1d8214fc4e70ec1) (w 0x2543b042a39626 0xa961248574812b 0x1692041c0830ec1 0xe143b042498492)))) (q (q (q (w 0x46e08d8760854f 0xaae3c180250efd 0x16bc31385310c45 0x30e23480c2855b) (w 0x30c24d80db099d 0x8c3c640c388d2 0x93c0ef40db8556 0x77e28285b10af2)) (q (w 0x4ba127c42f0c05 0x130c5db412f857a 0x11dc13a86268557 0x103453585790a9e) (w 0x16d4205859f0b36 0x10643e842758696 0x8040d042af87c2 0xddc06884128343))) (q (q (w 0x346419848108ea 0xabc3b885690f6d 0x3401e80d50ada 0x2cc2dc83f90666) (w 0xddc5788413035e 0x120423a83e1083e 0x264201ec0d11066 0xa92068c2690b1a)) (q (w 0x35621180250962 0x6be31b80cd0105 0x342134c599033d 0x28c12540d18312) (w 0x382051c0d105de 0x32e02984270196 0xb2416380970f25 0xa961638734812f))))) (q (q (q (q (w 0xc42158c2f705d1 0x2a457742b38082 0x4c404940a98592 0xad62fd856a8127) (w 0x9bc01982350175 0x6242a080d110e2 0xbdc34c890d0cc6 0x2ee10780e48067)) (q (w 0x2ec090820f01d1 0x14440f480288177 0x1a2c05d402982ea 0x14743da40bb8c4e) (w 0x6c2b5851102b2 0x12143cf41218f1e 0x6c44a82c90e12 0x1edc2298121012e))) (q (q (w 0xdc419d83d70f66 0x167c01480bb155a 0xedc1a483b5001a 0xcc41af83670aa2) (w 0xf8455587cf047a 0x25e21985970b36 0x5dc14982b50379 0x345568029012e)) (q (w 0x167c2d183710692 0x2aac3e7843306be 0x126c0c640298662 0x1d3401c872d09a2) (w 0x74c36140398e96 0x134428f82cf0936 0x1e3c3b8879b0e7a 0x3843da813f0072)))) (q (q (q (w 0x1ec229848f091a 0x8f42cb8173155a 0x27c1f1837706f2 0xf8401483550086) (w 0xcc41af83670a8e 0xe655587cf0866 0x1c241078be30501 0x123407080e5027e)) (q (w 0x15442d18597091e 0xf841aa8043013e 0xcc41af83670a8e 0xddc01c87cf0866) (w 0x8f455583e30052 0x11641e94029955a 0xd8c1c783da8073 0x10cc19885551012))) (q (q (w 0x2aac3e783e30b3e 0x2f0416140978052 0x114c1e0879b09ae 0x2ffc38f409f8f1e) (w 0x18d400d810f0e96 0x27c30e862705de 0xecc1e583b10f66 0x2ab41c6804b06ee)) (q (w 0xf840148af1012e 0xa62cb859b07c6 0x1204578899306ed 0x14c590833108d6) (w 0xa43f78aab001a 0xa4085404b8866 0x10e02181228053 0xc6a04bca330a25)))))) (q (q (q (q (q (w 0x12640b1409f8232 0x42e57884dc8177 0x49a03bc5a700ed 0x2232087c427018e) (w 0x108c31b41198392 0x161435c83408243 0x48e4f5860d0d2a 0xc644d80310fc9)) (q (w 0x892093c5891605 0x1b1c06e41638402 0x994065800c82e7 0x31c0a484271502) (w 0x2ae42a48aee82eb 0xd20bbc4610592 0x3745ab87c50936 0x6360188be0806b))) (q (q (w 0x1f9434682f5078d 0x8b4002808d028e 0xff44318082800b 0x1d4a046c09514ca) (w 0xbdc0f3400f801e 0xbf408e84f4828f 0x1e1c011879483d3 0x8f60548786846b)) (q (w 0x1dac3b380010ed1 0xa4e1a584548503 0x27c09789a713e5 0x282405d86c306de) (w 0x1d4a04fc5c9028a 0x230404e412f8376 0x5c60b88752813b 0xa0a098c131033d)))) (q (q (q (w 0xd7406e419f819a 0xad62a080028377 0x1db2028c0510ea5 0x6dc3a942c18052) (w 0xb0e55d800c836f 0x243209ec1610279 0xb6e54982d78756 0x8a216ec58911c2)) (q (w 0xb8e0188229802e 0x8041b642e58fca 0x3d412c80fe85d3 0x50439b42fd8406) (w 0xa0c14384030e42 0x37c02a801f04d2 0x3141748201027e 0xbf4480800c80ab))) (q (q (w 0x80406f808304d3 0x1c841008afa8507 0x15414187370282 0xa0e174813f018a) (w 0x4fc06f805d0805 0x9a410080c50506 0x80409f80df0106 0x1e3a02ac055018a)) (q (w 0x6c29642698002 0x2ec4fd42838ed2 0x109c08640bb8746 0x36e07c80da821b) (w 0x1602057c0af01b9 0x10ec08d42e98856 0x9d625f82748237 0x18ea17eca0701b9))))) (q (q (q (q (w 0x109c5e241db83b6 0x52e2d6814a860f 0x13fa14bc2c9052d 0x45c06e430f8ae2) (w 0xab601282ac822f 0x1d4a0adc15f02b5 0xc462e28295852a 0x1d4a0b5c16b0ea5)) (q (w 0x155c3a943138aa6 0xc9e2aa8752863b 0x1d4a1a0c54f0ea5 0x16c3a9428b8516) (w 0x17e02f875280b7 0x1d4a02bc0570ea5 0xa243a9416f82de 0x7860f087528513))) (q (q (w 0x1d4a0cac1950ea5 0x6743a94197832e 0x66e0cd8752833b 0x1d4a0b6c16d0ea5) (w 0x6d43a941d583aa 0x6e60dc8752836b 0x5ea0d2c1a90349 0x6a40bc417b8352)) (q (w 0xd0e0d4855882f3 0xca0d4c1a9041d 0x78c0bc40338466 0xd8a0bcc50f0a16) (w 0x4e20f1c42700be 0x11a41be420f8592 0x412048c09105c2 0x41612881bf0b1e)))) (q (q (q (w 0x9bc11981f705b9 0x74c0f741bf84d6 0x6fa0e9c4d70742 0x172417b8a93184e) (w 0xa240628252837f 0xa2402f81b684a7 0xc342bd82ac85bb 0xb862308ab8855b)) (q (w 0x38c07081a900bd 0x24219809a861b 0xbbc2d0832c8013 0xafc059827704fa) (w 0x39a04dc5b70336 0x2241ac40e780b6 0x151c27785350766 0x2261a585b50dae))) (q (q (w 0x83a15fc83d14cd 0xc240d2420f8a86 0x2aec12180d3106a 0x16402f8053001a) (w 0x2f42069c0cd01ca 0x31c186424387d2 0xcb65ad81a48613 0x3206cc0d90349)) (q (w 0x52e2d183e50296 0x268219ec4c30679 0x26442b6858d139e 0x222125c1890496) (w 0xc742e143459576 0xd261f48830868f 0x5e2145c28b068d 0x8443741798b3e))))))) (q (q (q (q (q (w 0x4bc0d381b6869f 0x9f410281b8834f 0x5c413f420584ee 0xd4617b80b884ff) (w 0xd5620383a50809 0x6da1abc31d11ed 0x7640da4205840a 0x15c44ae41b584f2)) (q (w 0x10c414541d985f2 0x5e41fa42798b5a 0x1a220bcc5510662 0xe240e842f98446) (w 0x138423a8af083a3 0x1432198c42b09ca 0x320b6c56702da 0x882028c05100ae))) (q (q (w 0x5ae0f0821302d6 0x84e3b380030ed1 0x130c18580d70829 0x2640e984d08443) (w 0x78413f409981ee 0x9fe2b689a081ef 0x34a1acc59b0815 0x34e3b884270512)) (q (w 0x34c12f84270611 0x34e19f81490b76 0x434063807506ed 0x2cc0394075884e) (w 0xcfe0a4806c8613 0x1e3a069c0d30f01 0x2a406e435d8006 0x14ec126879b0f1e)))) (q (q (q (w 0x11840e9435d86ba 0xd7217ec0dd05fa 0x34e069826901a6 0x26639981430131) (w 0x5a60b484cb1605 0x1e02134c55d1571 0x5a411840d381a6 0x21a400b822d02ce)) (q (w 0x1fac233834882cf 0x75421380c70556 0x4fc15b820882d3 0x75418381c5025e) (w 0x34c0b441c580be 0x6ba0b4c0030f1e 0x65411d41af895e 0xc9c0b8800f036a))) (q (q (w 0x712007c1e10406 0x5a412681710a76 0x65c0d341b581a6 0x17c0ea8287036e) (w 0x716011878e832f 0x9340b8853b032d 0x65c2d9800e832f 0xc8c04b400f849a)) (q (w 0x1cf423782cf119a 0x5c40e287b5001e 0x5a429d80d3049a 0x6401a400f836a) (w 0x1e0201ac1170376 0x50c1bd400f801e 0x6dc02281a6812f 0x78c19a82c2808b))))) (q (q (q (w 0xc940ce834b0682 0x9d4421837681a7 0xd0402f8427146a 0x187a0b4c00f0696) (w 0xab414d85a305be 0x215c1bb88d7097a 0x1cd42ea816d0cc2 0x2a453580dd0f6a)) (q (w 0x2ac007834109de 0xa820b6c1690f36 0xb8400880a5015a 0x1e2c06e83d90376) (w 0x5dc043878e832f 0x1e6c0b68771032e 0xc0c294416d82d2 0xa2416e81b903ae))) (q (w 0x5b40cd834100be 0x3743c7416d801e 0xfa401b800c832f 0xd2c149893d0976) (w 0xd043c7841f07da 0x5b401bc001001e 0x2db 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,66527433515093),(2,3763383518156265160723),(3,123709555146935),(4,8560325195777566638213),(5,1040455223477985427),(7,1148544363044741160),(8,391858251249393671),(10,802221719300356454291347898377),(13,139102516093015),(14,66498889919009148548333701),(17,16979255381),(18,2040039),(20,1876181),(23,9371981942711529709673),(24,34088551882759),(25,21103948879496264838885171773047144489),(26,299610809168303986316922912796),(27,9408852904064383098920),(28,29319882571365127322697757),(29,1148554809277939869),(30,15101255893),(31,69827377422365),(32,213859239911468),(33,9076694405056833142919),(34,574473698805677192465142054952),(35,279256165937225769),(37,15369773269),(38,16510279732),(39,1126023616599310493),(40,9799016488),(42,12281348129),(43,9195003944),(45,9731907624),(47,1122344),(48,314474552489441285133971152949),(49,572013781216280623),(50,68725651234869),(51,1139537164662710374),(52,70126220757660545743331415),(53,38388006931717495716503634),(54,9150553434546119032885),(55,490947339595644932),(56,4612122914324514005045),(57,255033179546553311831286497284),(58,17114521804),(59,1148557009912316124),(60,127008962437172),(61,15101239501),(62,118209849516192),(63,139102651064503),(65,116010758881332),(66,16980287645),(67,8322490455),(68,9371986446866953461906),(70,8302025743848871223348),(71,1121520014622695574),(72,37782510909655463820836868),(73,959353042360229940),(74,12282265652),(75,53332421566493),(76,954848891298914388),(77,69822255308792517060386856),(78,2535603288052326241976796079046700),(79,572025878662987793),(81,633902377325937933076073472041),(84,8560320643241886785589),(87,572010484829167648),(90,255041944553902433571421962244),(91,3726634149045950914598),(92,572025878998401084),(93,2576175541549400078886664677982240),(97,37782510923150869070675997),(100,8117540287062052626568),(101,14429716615),(104,3837386676580274069545),(105,127008962699304),(106,8523409190179686318133),(108,569519521424225352752196542505),(109,1139537163924963430),(110,8322211925),(115,7969822190144960208936),(117,698236568946338024480699547666),(118,103366442500148),(119,139103053717710),(121,9371959417022582866041),(122,855785096552194183),(123,125906362728488),(124,1139537163924217958),(125,69827377619015),(126,29139809837073),(127,12819292332),(129,222105577119788),(130,2109620688964945342835172097466404),(131,1139537705760907317),(133,9445746397716005208280),(134,1761487),(135,16510542028),(136,1139536064412590180),(137,314474553005990655443782287404),(138,8191327264457341583492),(139,66526561099861),(140,270246217769164845),(141,1148554810687758388),(142,572025875844210733),(143,1819524072003149856),(144,1013431976379170999),(145,2576138397908276654113774499119148),(147,563017579560869933),(148,1139547610023682263),(149,31435797944126655579889693),(150,118757323317381),(151,8560118009300698333224),(152,101166076813364),(153,16711950519),(154,14497021968),(156,534854476883333206077973372969),(157,572025878663061566),(158,4612172464368526991401),(163,572025878998343733),(165,9187451443339018559620),(173,215419098289421144135301373970),(174,4058752127205888040982),(177,135252212367412),(179,2535548817783977116504578010185756),(180,1148536116707532840),(181,1139511322648936488),(182,9408794307239032037416),(183,90718635196456),(184,125905154768936),(185,572010484829167671),(186,14429691956),(187,563005485268770869),(188,75264081870705449968771113),(189,1026915284114505769),(190,16711606417),(193,6715317473098133651510),(194,55528894382125),(197,127008023158919),(198,2068959301668795535373010177687591),(199,53332421566486),(200,69822142816288),(201,9297839136966555172918),(202,100617059360808),(203,14362312789),(204,127008962683044),(205,127005875298344),(207,1108003718115483700),(208,1107989974219931700),(209,136901614297140),(210,1035923583015108649),(211,574473698252265853157117050920),(212,1116994424627699753),(215,9408852906269715390516),(219,8560118003803140194344),(220,8560118009300832550952),(222,103366039732276),(223,4686036000757518884886),(224,1148554809748160636),(225,14228357173),(227,139646366089276),(230,68727664525357),(231,138551150108828),(232,77379554494590914934702240),(233,4612122919824219668512),(234,12415565864),(236,69827377815599),(237,9335174022962869411892),(238,118757994332292),(239,1148557008704381143),(240,101717106917416),(241,1044953324339101736),(242,12349218951),(243,572025878998401077),(244,14905541237433698803765),(247,37782510945688110338900000),(250,387356301359243317),(252,572004437380751413),(253,38388006882170751916015677),(254,574474001885821943895132921909),(255,8302034749398522790045),(256,12416639028),(257,12282388532),(258,609136623815170812868958421032),(259,562984041973194793),(262,15089860038491833032708),(263,65289853135181856356343849),(264,139100905775156),(265,7896161326732369788982),(268,3136207730449156767750),(269,3320778767723590533169),(270,68722496970784),(271,68723436593188),(272,140754602877111),(274,1107986675685048372),(275,120411020501149),(276,378322711543472134),(280,28412966872745219692134404),(282,1144053407936053374),(283,10805313564),(284,995365343147515936),(285,103915527053364),(286,628943666104074446298487201845),(287,1121531562716569652),(288,68722228437009),(289,118209782194323),(290,572025875844210729),(291,1121531562716495924),(292,74961370629289954537250869),(293,5172633486054134205238603736866857),(295,123709353820317),(297,117110270369832),(298,1112492474402897972),(299,17114259508),(300,101167016550452),(301,139100905914420),(302,1031425481684066356),(304,16980287516),(305,17113202740),(306,118208037281844),(308,563005484933161013),(310,1121500773101920308),(312,8412688176298083926068),(313,572017632728244265),(315,855785096552431766),(316,136903493345320),(319,9408965499558934593647),(320,7896161326732369723446),(321,1139528365683712054),(322,125906363392052),(324,12416639016),(325,1121531561642483752),(327,1139527816062410804),(328,140754200363060),(330,16711622696),(331,101167016157245),(332,136904768675892),(334,626472923849597165360798687284),(335,7932928714642998607924),(337,116010826104884),(338,963856087936114741),(339,1153058410315055156),(340,136904298651784),(343,140202162692303),(344,4685968447862754172966),(345,30225470027841188217004036),(346,544992185599828009),(351,972894631326097541),(352,117110202990646),(353,127008022511748),(360,70126220505421030774784055),(363,4095636603756207259692),(364,37478951172067865758367772),(365,314473645979548500905083387948),(368,563009333559468085),(369,25389729855899471700000791),(370,3099332257800228479004),(371,12396648918379894784076),(372,1153045213960839328),(373,53330340814865),(374,1148555359436914863),(380,4464575966838652018696),(382,436896998315491360),(383,69218862224589580804358277),(384,16711901399),(386,118759538032776),(387,14429913248),(388,373889023844109959390608637956),(390,9150557938145746403381),(391,4685941425715099918383),(392,1153058409375531048),(393,136904835899432),(395,391843407506776071),(396,139104932864213),(398,16712015912),(403,15638241320),(404,34087612162065),(406,69521425955105633276846121),(408,1153045214564884640),(412,4685909891720541552693),(414,9408965503956981047456),(415,9150553434545917706293),(416,15638257704),(417,1117020816129425449),(418,1144041314314813655),(419,1121531561642491944),(422,125909182636167),(423,972895731307323525),(424,572025878998384695),(425,1040453574210543748),(426,47834259382294),(427,1121531561441165352),(428,9261373532570816012486),(437,1112515566226948150),(447,563017030140936269),(448,1139531663682019473),(453,544758907138607916221928480809),(456,118761551708365),(457,14497022097),(458,51682885427219),(460,15053106167432971141196),(461,571987392802971689),(462,572025878663061551),(476,7969925792728068792453),(478,1787976884513071108),(484,1013430876934627488),(487,76170886956420411942215844),(490,1008928926104912016),(494,454896551404675113),(509,117112082825309),(513,85771571437601),(518,999917878962077846),(525,136903963369685),(543,1148554809748234456),(544,4464575975085928947734),(545,53329871110173),(546,463901001746030614),(548,14496743569),(551,1139547610023649464),(554,1148541614467727558),(557,68010268689594547740868765),(558,10804756496),(566,127008492937366),(568,29017651170518961356374044),(572,17114652887),(577,563017030140862524),(579,1112516666678870180),(580,1761425),(585,9445872513899338244253),(594,633901773896041289189075361833),(595,1157563659411448032),(602,572025878663045173),(611,3837138962656239099909),(614,15101288661),(617,139102516822221),(628,140202833797267),(630,4686036001857030864941),(635,572010483016982557),(640,486445391383273513),(641,16979533911),(651,14497022112),(656,69825498636343),(657,4058752127208774164559),(658,123709353918621),(659,463926290647785513),(661,562979093835259945),(662,1139528367697477686),(689,549710667369640007405794680873),(690,140202699579596),(703,8523395679932775022742),(734,123709488275613),(735,15101255878),(744,1144000075715485749),(748,4612140932571314167849),(753,572013781216305193),(759,140203236384913),(762,9076811514592278274198),(767,76774759498350972927189045),(768,572025875844038685),(770,9076811512391107272767),(772,436900846203306001),(780,16711622708),(796,122060220809399),(799,69827377741879),(800,218254266122244),(802,222652312633348),(803,7748434238013413834884),(815,1071984270166843558),(819,3320765255823988736044),(821,69823015346208),(823,118759605141636),(824,3318043),(829,1148557009912398040),(831,17181909046),(834,463926291520200745),(843,15101255864),(844,217707194990636),(846,222105241501740),(847,224854020571180),(848,68723637919776),(853,14631403599),(856,3252549),(863,3318087),(865,222657145061452),(867,572025878663061559),(872,3318097),(889,69218973125751846554542140),(900,138548934582325),(904,1148541615004664012),(991,10134626441),(992,9799082121),(993,69827377741886),(996,69825297276990),(999,1196169),(1008,138003475005653),(1010,34088551882774),(1012,9408852906269715611798),(1013,140202229817554),(1014,1237124),(1016,1148557009912430812),(1018,14563606612),(1023,14563410004),(1025,14563410006),(1027,1148519072331612310),(1037,119309226115126),(1042,3173087706696638316548),(1053,1139529467276443805),(1054,121510330744989),(1057,1044953874564694152),(1059,118761551667357),(1064,69825498669118),(1073,12282159236),(1074,563017030140600349),(1075,68723033915428),(1076,68723168157732),(1078,69827377725500),(1080,69822679760934),(1081,136903694672032),(1086,117112150016204),(1092,9298203974172413624516),(1094,32989040255012),(1095,3689754181594427990020),(1098,572010484829143110),(1099,139102919516317),(1103,468429892288651341),(1107,3837377660034230853670),(1110,69822679785510),(1113,16711884884),(1116,1108005919353659542),(1126,563000536661000252),(1128,141304358969468),(1145,4686022489958167199788),(1146,30240126844950),(1147,1121531562716471480),(1148,68727664902197),(1156,101167351988360),(1157,29140279623709),(1158,4095636594410358423596),(1167,38387490413869084560539692),(1174,118759605141637),(1183,125352446599209),(1192,9664077865),(1198,69827377872958),(1199,1135007172124975158),(1200,2109620692289712716710386317246500),(1209,69825297080375),(1219,572010485097603104),(1222,14765711573),(1226,14967038156),(1236,69825296998447),(1240,119861197504711),(1244,4685941425713019543593),(1251,8389361723),(1257,69825297104955),(1258,8523595835),(1261,468430992873545735),(1264,69827377455136),(1265,57177356419077),(1267,127008023158934),(1274,563005484933161020),(1275,972895731106373767),(1280,68727664812061),(1281,1824027674583752780),(1282,70126220825214540153864254),(1284,563003284902903825),(1285,68725987065885),(1287,14430150789),(1289,1108004270019068111),(1296,1004372540053184550),(1297,567041827846159105529970335794),(1299,69827377872990),(1303,56628540227631),(1308,4021840609816753848364),(1309,53332622876701),(1314,139104932864183),(1321,121502545199136),(1322,118759605141639),(1327,563003285842878496),(1331,120960776315013),(1335,17114521813),(1344,118757994446981),(1345,9076770979996205965462),(1352,1153058410315161816),(1353,69827176546359),(1357,69822679785494),(1358,139102651064525),(1359,139102651064477),(1360,118761685901447),(1368,69823015346224),(1373,15503909011),(1378,53330475188253),(1381,16711983287),(1388,30829748465705265861550086),(1394,8523251547150365376678),(1400,15101280465),(1401,25994192765705135744663556),(1403,572025878662783005),(1404,563017029805056045),(1409,563000534513369133),(1413,121504558719036),(1414,68723637747741),(1415,14295908485),(1416,139103322169557),(1421,572025879535558743),(1425,70126147164366527908053128),(1437,127008023134358),(1453,999917878961823879),(1454,999917878961766535),(1460,119311306784854),(1467,572010485164728352),(1471,999917878961954963),(1480,14765695109),(1482,463904850171043881),(1488,1013428675763691656),(1489,104465954168998),(1493,4685941425714160394281),(1502,69827377856572),(1507,123709555400888),(1508,454896551270432809),(1510,572024229798355023),(1512,115461003124883),(1513,117110270566547),(1522,222109872152620),(1523,34088887230481),(1527,238713322386726929),(1535,53330475032593),(1538,6612323053149434420283905973493782),(1555,68727664844845),(1574,631424986976103888759909777558),(1590,9408695262138332397718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752736 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2f607480bd00a1 0x2b920cec169032d 0x80c0f0819b0616 0x50c16782fc836b) (w 0x6d43b8878f006a 0x5a40b6800f033a 0x195a01ac0370f36 0x5c05882e50082)) (q (w 0x59c0b28005006f 0x1e02002c0c310d2 0x52419e4035806a 0x10605587710e7a) (w 0x2c6011878f0baa 0x16ec31a82210ee1 0x1eac15a878e82cb 0x2c6058803502ca))) (q (q (w 0xbbc05981491899 0x2e5422285b10986 0xd43d5878f0e7a 0x8c2ea80b10156) (w 0x5a6164807082cb 0x1e6c0b280b10f6a 0x166c19d824a8163 0x5962d8840f081a)) (q (w 0x189c636820b0349 0x166c02040438086 0x10625787710242 0x1114090c0b302c9) (w 0x150425784230082 0x1e3c3d580b1006a 0x10a020c0b10002 0x11b402040438b46)))) (q (q (q (w 0x1a62020c4c3018e 0x196052864100ca 0x1e6c29d80a9127d 0x1e3c000800301ba) (w 0x9fa020c0350082 0x624137815d05de 0xcec2cd8454814b 0x2cc2578441014a)) (q (w 0x8ea058c4af02ca 0x168c00f81bd05da 0x343f480e10b36 0x13a4257842316ba) (w 0x104131401f818e 0x150409080a482bb 0x175421384c3014b 0x29419d83588243))) (q (q (w 0x130c2a085b10146 0x16ec0908635084e 0xd40ae84790f56 0x28c21181ae8147) (w 0x107c05840a58082 0x7a058c7ab0a82 0x2943b880b102aa 0x7e01a80410146)) (q (w 0x1c9c090c0c70259 0xd4c00f873d0482 0x77c3da84af0846 0x28c05287710162) (w 0x83435a401f806a 0x223c195849b06aa 0xc8c444801906f2 0x1e43b8811707e6))))) (q (q (q (q (w 0x24fc23087ab09de 0x1e6c29d85410a86 0xc06e83d90046 0x10400f878f0002) (w 0x10c2064019806a 0x7e06685b10c72 0x99c1de84c70361 0x6600c8780806b)) (q (w 0x106581806f05c1 0x14aa021c0cd0341 0x584082406f845a 0x1b0c24d86088147) (w 0x40c34c8035031e 0x2ffc50482bd05ea 0x51410e822305d6 0x2961728868806b))) (q (q (w 0x74a058ca6f0031 0x50c1678a0b08d2 0xf8420e8390820b 0x1e7c54f8736822f) (w 0x142096c2c9058e 0x28e2078c13701e2 0x170a09bc52b1792 0xc7421285ab052a)) (q (w 0x24320b2c7b302bb 0x114c20d416d83e2 0x6742308780833b 0x106c3c0419d8f66) (w 0x18a424985648343 0x1eaa03bc5d500ee 0x6d63d981af804a 0x6ee3d984530341)))) (q (q (q (w 0x1dc2ad85010f45 0x1ed422987b70fe2 0x7161f8868480ef 0x2b2c0e9c5e30ee1) (w 0x1cf403b81c50f46 0x6740b281bb08c6 0x1e6203bc1b50f66 0x1dc3cd406780ce)) (q (w 0x16fc180845a82cb 0x5960b281550962 0x18bc21084b10215 0x1e6c22987b50252) (w 0x42c237873c8217 0x59403b84530342 0x42e01e878080ef 0xf9c2fa8593009d))) (q (q (w 0x12c406384df15e2 0x1de03b87b28253 0x32073c15701cd 0x2f4c4fb8a13057e) (w 0x59620c83e10b72 0xdda0cec4db06cd 0x166c00f404f809e 0x109c261830b0fd6)) (q (w 0x6861448696803f 0x8b405080a715e5 0x6d6163886c814f 0x13da0ddcaa10019) (w 0xa541a341c5858e 0x1f3c1978b2283af 0x1fac03a859f07d2 0x2b2c0e987b680eb)))))) (q (q (q (q (q (w 0x154403a815d035e 0x1cf203ac7b3084a 0x5f40a489510886 0x178c3b8828d00fa) (w 0x6d439e417d82ba 0x1f452281550f6a 0x1e6c2f18771051a 0x5740d787b702fa)) (q (w 0x129203ec0770f66 0x17620bec5d50c52 0x5740be87b50592 0x5f400f877082fb) (w 0x6bc3d1815d004a 0x1ecc03b807500fa 0x1d6144809a803f 0x38203bc4910701))) (q (q (w 0x1734500407d8f9e 0xccc1dc409b8cce 0x1020bec3770fda 0x2b416488cd02ee) (w 0x3c4070404188c2 0x5de2bc865e81e3 0x1e2178289000d 0x2e82028c0bf00a1)) (q (w 0xc320d7c43900be 0x50430041b58fda 0xa5421a80e88283 0x7c3c7405b80b6) (w 0x1edc0e2877083a7 0x70618e81c083bf 0x1e8a0f0c0290f4d 0x19ec548853b0256)))) (q (q (q (w 0x7042d387b511a2 0x1dc43d980dd0fea 0x1c9a095c1d303be 0xb1c146839305d6) (w 0x3743c087f504f2 0x4ae0e9812b0f66 0x70621e831d0621 0x71e23482d5038d)) (q (w 0xc7414a88f70385 0x70a0e9c7b30b4e 0x1dc429387a30052 0x4ac0e381d30f56) (w 0xa2a0e1c7b3004a 0x1e8c2ec843d0b5a 0x11a416a87b31596 0x1e6c39e81c30256))) (q (q (w 0x8c18c87808257 0x1ecc00f87b50f1e 0x4fc02d41c38256 0x1edc0a086010e4e) (w 0x2ac3c0405b887e 0x10dc3b8805b0283 0x1ecc18e81c30256 0x16c02f82a880b7)) (q (w 0x2da02dc12b0f66 0x1e3c3b887a30312 0x9400f804b0f56 0x70c16a812b0f66) (w 0x1ecc099814100b6 0x5e2025c73d0256 0x524439405b94ce 0x1ed41308780816f))))) (q (q (q (q (w 0x1e3c06e804b0202 0x14fc09c401f803e 0x2de05b87708257 0xa540e084a706ad) (w 0xb2401487a30256 0x1ecc01287ab1166 0x4ae1f7801f0bc2 0xe2a099c295049d)) (q (w 0x4cc02d87a30a7e 0x10b424287ab0592 0x12c3d980250256 0x5a405b405b803e) (w 0x1ecc3cd8781087a 0x16e02d801f0096 0x1eda05bc2950a2d 0x10ec05b403b8076))) (q (q (w 0x218c04740b782aa 0x55421d828d125a 0x23c1228770811f 0x1ecc025801f016e) (w 0x16c0aa803b00b6 0x1eba00fc7b30096 0x6c39a403b81f2 0x16d41b5404b8e82)) (q (w 0x1ec4058878c80b7 0x1da40588776811f 0x1eec0588792816f 0x1a60cd806881f3) (w 0x4ae169855f1779 0x4ce3c480b10f41 0x2ac20a0c2830ee9 0x9aa08cc2c50232)))) (q (q (q (w 0x8b417d821f05c6 0xc40fc822882d3 0xbdc54d803f111a 0x19c39d403f8592) (w 0x63445640678f5e 0x2c43db417985ee 0x1254502418d8f1e 0xbdc45681fd02fe)) (q (w 0x7060c6801e82ff 0xf740ac81990f4d 0x16142914199911a 0xbdc54981230c22) (w 0x1e8401e87868247 0xba40e841c38162 0x1cd20e3c42b0662 0x1e1a0e8c7430162))) (q (q (w 0x11941cc41d38032 0x49e0938af883bf 0x13a005c00b0111 0x1ec1e487e110fa) (w 0x1d9a027c4850856 0x13a044c769007a 0x53639e804f829a 0x28a0f8c04f0e71)) (q (w 0x150c09e85d9070e 0x45209ec2c9003e 0xccc4d884c11542 0x26341fc847b01de) (w 0x5fa077c3e10832 0x48a08ac3410696 0xf6403541238232 0x2a035c0dd0006))))))) (q (q (q (q (q (q (w 0x2a74077400b883e 0x814129886282ff 0x66c2db828900be 0x3560aa80d483fb) (w 0x29e17b8031014d 0x1dc405380d50e79 0x1e3c00f818d0342 0x6862dc860481ab)) (q (w 0x79c03382c717cd 0x33407387250342 0x19a073c4230512 0x39c3b7803f014e) (w 0x1e3c06a801f011e 0x66c5d140678f36 0x79c3b482ef0512 0x1dc2047c78d028e))) (q (q (w 0x43c0879b000e 0x35600f80670f36 0x19c0a381070f69 0xccc0ce40d581aa) (w 0x71c0ee842f1722 0x40e9842f02a2 0x17c033879b003e 0x19e3d580d50682)) (q (w 0x1da206ac0c50409 0xb0a073c34103fa 0xd2c0c581e30666 0x1c22073c0e70682) (w 0x2e440bb8321107a 0x4fc43187b7042a 0x16dc07482050372 0x6c3b882890336)))) (q (q (q (w 0x17c219801f01ce 0x5240da41778682 0x2bdc22987311722 0x1a40a082c910da) (w 0xffc219834102ee 0x145403385bb01ce 0x140334069803e 0x39e1148250800b)) (q (w 0x7c02580770e3d 0x10741f0857e80ef 0x5dc03b879282ef 0xc7c3088145092a) (w 0x5e40f581ed03ee 0x21c401880e70572 0x1f9405981c50232 0x8b41f7851500ce))) (q (q (w 0x14540a3806905ee 0x143da407780d2 0x1a428a83ef028b 0x5e600f81c10036) (w 0x5e417b82d100ee 0x145403380690682 0x94400b823080d3 0x1043c34077845a)) (q (w 0x10600f822d0032 0x7c0bcc0190f6d 0x7e43bc418b828e 0x1ed411a82f705a2) (w 0x145403383410316 0x62e00f80690032 0x17440cec0c7067d 0x97c00c85bb0f0e))))) (q (q (q (q (w 0x68600f80690316 0x4560d081150315 0x45403a84b50ecd 0x1454033849d00d2) (w 0x66c2db80d480cf 0x643bb80d58512 0x17c00f8069022a 0x19c3da418b8682)) (q (w 0x14543da808f0316 0x35429640678316 0x45402f834100ce 0xce43b3406780d2) (w 0xd2c421810e80d3 0x16c213805f0682 0x16e28a811500ce 0x1a7c36181df04d1))) (q (q (w 0xbc4081849b092e 0x61416480a500ee 0x30c1168a2f02ce 0xc22002c3ef000a) (w 0x4241868127138e 0x28412f85bb027e 0x72405a4067803e 0x28403383210d42)) (q (w 0x8b44468017029a 0x6c0a282c90866 0x143cd83ef003e 0x63400f801b0f6a) (w 0x1440714005803e 0x1c3cd405181d2 0x160028770800f 0x10cc0f784530191)))) (q (q (q (w 0xf0c22e40678592 0x297c033849b09aa 0x14409f805f020a 0x1e00382890866) (w 0x6c3da4005800a 0x14033c01f00a3 0x42423840058382 0xc6c1c384a30942)) (q (w 0xb245de886d0f86 0x19c4075408f85ee 0x7a45e6811303f6 0x4741ca807712e6) (w 0x17243078b1b028a 0x44c43640a5893a 0xb0416489d50256 0x2c6c1bf80a50ede))) (q (q (w 0xfbc02d849d10ca 0x2d600f85c90036 0x1405a83ef011d 0x7c00d87b50ee2) (w 0x163c78067000e 0x1ddc06e80410f35 0x14007878701e6 0x1dba003c01f00b6)) (q (w 0x2943b34041828e 0x21941bf804100d6 0x7c002805b093a 0x1e00385c90bc2) (w 0x1e6c033c0010f01 0x1e00f8005000e 0x1c035c0dd0f01 0x2a40174007800a)))))) (q (q (q (q (q (w 0xc06e879b0a76 0x14007878701e6 0x2422007c01f00b6 0xb2424180990292) (w 0x1c144800500be 0x1e6a002c00f0b92 0x1c1448005035e 0x163c7801f010e)) (q (w 0x414003c19d03a1 0x7c00283ff0b76 0xacc4ed8644801f 0xbc40e4869d00e6) (w 0x50c56280a10642 0x3c07c8a9f03a2 0x5c3d8822d145e 0xf8420e85ff111a))) (q (q (w 0xffc05b805b0162 0xfbc0e1801f000a 0x1c6a007c01f000a 0x27c06381490492) (w 0x1040828bcd0e62 0x10742dd85c9007e 0x141ff800f00b6 0xcfc3a04017803e)) (q (w 0x2cc1ff80a70b76 0x3c00f80051536 0xbc54f873c805f 0x141ff800f014e) (w 0x134c077402f802e 0xf8400b802f0eea 0x2243b54017800a 0x39c01e812c805f)))) (q (q (q (w 0xbdc0538a9b0062 0x141ff83ef045a 0x141ff8017005e 0x1e12007c00f07de) (w 0x1417b83ff03ea 0xddc1bc891e802f 0x39c44b82b9021a 0x18c09181f50e66)) (q (w 0x4641ff80a7045a 0xbdc42880311536 0x7d43bf402f800a 0x3c17b8017005e) (w 0x1dc400283ff00b6 0x1e1c0558006802f 0x2c41ff85bb002e 0x1e00f800f000a))) (q (q (w 0x5e25a803f0ecd 0x5c3c38071016d 0x2c41ff80070592 0x1e00f800f000a) (w 0x2cc00bc5bb00d9 0x29c00382371536 0x1dc400283ff003e 0x12c417780f0805f)) (q (w 0x7440aa81f5018e 0x2dc09980ab0846 0x3c003802f0f0e 0x7c00280b107fe) (w 0xa441d8738800f 0x3e00283e10f6a 0x109c00781f50f01 0x71417b801f0a7a))))) (q (q (q (q (w 0x1cea007c00507fe 0x16ec0e2800f033a 0x1c00f800500b6 0x1cf42458128801f) (w 0xffc40187b50f36 0x42a017c237000a 0xbc002879b0156 0x2572007c771001e)) (q (w 0x7a017c2f70a32 0xbc0204017802e 0x3c003805b115a 0x141ff818d0ee2) (w 0x17c0724007803e 0x334144800f884e 0x160028007005f 0x1439885e30e75))) (q (q (w 0x16ec0d480e4800f 0xc60638005003e 0x5e0608149002d 0x71416382eb0e35) (w 0x2aec00b8007000a 0x164029800d00ba 0xbe439540078062 0x2aec00387b1016e)) (q (w 0x17402c8053001a 0x2c41ff80310092 0x1dea003c01f000a 0x11c4f382b90432) (w 0xbdc06381870f32 0x464456839b0bc6 0xffc003876b0266 0x1e213801f000a)))) (q (q (q (w 0xbac391820f0e51 0x1fc0b284890e12 0x1c00f80050052 0x32c121800c802f) (w 0xc606681491502 0x1438e8bef0e65 0x1b0c1e18714807b 0xf4055898709aa)) (q (w 0xc4201811f1406 0xde400280cd0892 0x5c00385b9021e 0x1c8407e8736802f) (w 0x33400284490062 0x1e1a00bc017000e 0xc4003403d8156 0x2a0c1c883768063))) (q (q (w 0xf406685b907c2 0x22e4058803103a2 0x33400b801f07fe 0x1e21380070b72) (w 0x38a00bc0fd0009 0x31c21185bb0352 0x7c002800702a2 0x2dfc0a8807c8063)) (q (w 0xc42588423018e 0x149c3d34007800e 0x442018c0050f5e 0x14018803b0a4e) (w 0xf72018c007003e 0x1e4c3c58085054a 0xee0148007000a 0x1c2401ec1490a2d)))))))) (q (q (q (q (q (q (q (w 0xc401d801b0332 0x7c00284330052 0x50400285bb0352 0xfa018c01f000e) (w 0x3201dc0310d8e 0xdc04587c105fe 0x5640f2810503a2 0xf74446871f0f16)) (q (w 0xfbc00382c905d6 0xde002801f00de 0x23d404881ab1809 0x57c35f849b088a) (w 0x41408180770452 0x1bc10382c910ce 0xdc002822d062e 0x16ec0d483ef0076))) (q (q (w 0xde00f8031000a 0xfbc002813d0581 0xc401b80070ed2 0x54419b866e806f) (w 0xb24107878b1446 0x10bc00f8005000e 0x1bcc39c403b845a 0x3a400680210a4a)) (q (w 0x22c050823714aa 0xbc4446815902b6 0x81c164820f05ea 0x1e6c217801f000a) (w 0x142dd81a90076 0xdc3cd801f0062 0x9243df80e88043 0x1cc400b871b02ae)))) (q (q (q (w 0x1e6c2178021049e 0x142dd81a9006e 0x3ec0304021803e 0x278c133818f0812) (w 0x5a41ca86990c82 0xe6c57b813b093a 0x14116831700de 0xde01481f08063)) (q (w 0x225201dc0070f1d 0x18443e4890d074e 0x4642f182f712e6 0x8d41cd803b093a) (w 0x84c00c80050f6a 0x7c00380210f36 0x6401f87948083 0x1c01082130082))) (q (q (w 0xc43c34047803e 0x1e6c02080470006 0x1c01082130032 0x41c01d4031803e) (w 0x143da85e301b6 0xc407984c90426 0x1c00f80210032 0x3cc01f82128083)) (q (w 0x7c01080190062 0x23a01fc041000e 0x3cc020803f0006 0x84c00c80310992) (w 0x8600f80070042 0xc619983b9057d 0x10cc02e80e110c6 0x2b643588014807f))))) (q (q (q (q (w 0xae40f9802d0d32 0x2ffc45381b3058a 0x8412f822305d6 0x58400f803b0006) (w 0xc40c94015800a 0x10cc02e80e1017e 0x54394815304be 0x843cd80290f4e)) (q (w 0x1c025803b0036 0x1c025804f003e 0x4f43914015803e 0xb2417580030052) (w 0x5400f80050076 0xfc010402d8f36 0x12016c02d02a6 0x7c01d8003027a))) (q (q (w 0xb401487388063 0xda016c0150062 0x1400f842f041e 0x258200ac02d002a) (w 0x2f241b4858d045e 0x78410b81610146 0xb1c0a181051216 0x6c0028003012e)) (q (w 0x1e6c00f803b002a 0x55c02e8304805b 0xec00d80170e52 0x8400f842f002a) (w 0xa43d14017805a 0x1400b82d50272 0x1e04016842f002a 0xe00f803b0006)))) (q (q (q (w 0x7c0018029127d 0x140c01d4015800a 0x1de200bc01f0f6a 0x86001853b0152) (w 0x1a2016c007002a 0xb400a8005048a 0xc29d823d002e 0x5c00f80150032)) (q (w 0xa0412280f2805b 0x1c00b802d0f36 0x7c00a8019000a 0xe742308064805b) (w 0x1ed408e80110f36 0x1db41ec8001015a 0x1df4088878b0f52 0x140018543005a))) (q (q (w 0x1c00f80150032 0x5401080168023 0x275409b4021800e 0x22542c782c911f2) (w 0xdfc2b6852f0676 0xe7458d84ef0b6e 0x1e1c3bf85c9093a 0x4400185410a76)) (q (w 0x5400c8005002e 0x14ec0548021003e 0xea00bc0170006 0x5400b879b00ce) (w 0xce43cd4017803e 0x1df43c587a90002 0x64008825f002e 0x1c0018543002a)))))) (q (q (q (q (q (w 0x158a001c01f000a 0x3340b14005892a 0x460018092800f 0x6b411581590379) (w 0x5b4486818110e2 0x2e40e682b7057a 0xbdc2e4895d1756 0x42c3c740158006)) (q (w 0x278416d863e802f 0x2c2a00fc5c90322 0x178405b83f712be 0xc2dc80068043) (w 0xb600180f6800f 0xa9a018c1050e79 0x20f201bc0030c62 0xf841fb82650376))) (q (q (w 0x9b4006403b8006 0x80c1858807019e 0x69a01fc0030346 0x752020c00d00ae) (w 0x2041ea40478006 0x1145ad83651086 0xc1c020812f036e 0x4c4069832700be)) (q (w 0x1324213800302e2 0x1f0a022c78f008e 0x158a002c2f7000a 0x12617b81891442) (w 0x2c32025c00302e9 0x1243d5404f8286 0xa400c8427068a 0x11401480190f6e)))) (q (q (q (w 0x1163d987710f1e 0x1143b885210f6d 0x1163d980290032 0x1e3a02bc0290f01) (w 0x15443c080dd0532 0x16602280030052 0x10f431885a7048d 0x11426485510522)) (q (w 0x11600180590bc2 0x3b202cc951063d 0xc0de405b8006 0x18e001820280c3) (w 0x892032c0030421 0xc11f40678006 0x1b6001825680d3 0x96a037c00304b1))) (q (q (w 0xc16c40718006 0x1de001825c80e7 0x95203ec00304e1 0xc142407f8006) (w 0x21600181da8103 0xa72044c0030531 0xc026408b8006 0x1e60018078809b)) (q (w 0xa8a047c003053d 0xc04a40918006 0x20e00180828127 0xa9a04ac003051d) (w 0xc10040978006 0x27e00181a28133 0x1862050c0030235 0xc0b840a38006))))) (q (q (q (q (w 0x29e001816e814b 0x23202ac00300a9 0xc0cf408d8006 0x2ae00181308153) (w 0x10a056c00302d5 0xd3402040038006 0x29402380ab064e 0x1454022878f0f36)) (q (w 0x10e02b80dd0083 0x1243d980a3089d 0x10c3cd878f0846 0x15c06e87b5008a) (w 0x1ecc2d380a08087 0x1e6c0c687b70143 0x15c02280dd0086 0x21c40e680328087))) (q (q (w 0xbdc13985710ade 0x6400080f30b92 0x8cc04e40ab8312 0x76407d81cd0b1e) (w 0x6244dc82f710e2 0x121a04ec5410b92 0x1a42ca807f079e 0x1a602380a50626)) (q (w 0x1a43d980010081 0x1e6c02185e100ae 0x2743db4041808a 0x1a601484f30032) (w 0x10ec03fc1510a2d 0x1a43d9809d8146 0x114021879b0082 0x1143cd404180ae)))) (q (q (q (w 0xaf416682d68087 0x11605c87c312ba 0x16642cb87ed0c8d 0x12c400e835280d3) (w 0x1940aa8423018e 0x2c3c7401d8916 0x943d980190002 0x15c02080430f56)) (q (w 0x1e0a005c7710052 0x4841a9404183a6 0xb6016800a8087 0x1ee2032c0070015) (w 0x2c03c87b1056a 0xa60148041005a 0x19a020c0650f1d 0x9dc0d281cf00d2))) (q (q (w 0x1bc06f80ff01ea 0x1e6c431815100b6 0xb403c8063015e 0x264040802300aa) (w 0x1b401440238016 0x10400580570046 0xb600c87b28053 0x8e020802300ad)) (q (w 0x8c3db8077007d 0x2c0318029013e 0x2cec01d873a8017 0x31c20e83e1141e) (w 0x2804023841d000a 0x8e0bf87b50b92 0x31c087859900f9 0xa60058117083a))))))) (q (q (q (q (q (q (w 0xd3c07040238046 0x1ed401081490076 0x8c20e80c702fe 0x342011c78107c2) (w 0x10343d6833b0a7e 0xa44ca804702ee 0xbdc5b48117018e 0x8c3b987830f4a)) (q (w 0x1e62011c78f0016 0x5dc19d85431372 0xa44ca840d008e 0x1e5c08b841d018e) (w 0x1dec3ce87890016 0x8e00380230ed6 0x9dc0ca807100b5 0xa2403180ad01fe))) (q (q (w 0x8e011878e8077 0xc7c24f889f0435 0x13dc15d8a3b09ae 0xbdc42884630286) (w 0xfc025873c807f 0x1dc400580230f46 0x31c023800e807f 0x1e6c005803f127e)) (q (w 0xfe0e58072801f 0xfa007c00f0f65 0x275451d87c31352 0x9ec177831f0636) (w 0x1542dc806301ae 0x364047403f8132 0x264054842708da 0xfc24a80418b72)))) (q (q (q (w 0x3c011802f01ae 0x1e3a007c78f0f36 0x162011c00f02ba 0x1cf40a182f7029e) (w 0x8c02580a3060e 0x494020402f801e 0xbc3b880cd0006 0x16ac01180a3060e)) (q (w 0xac2007c79b001e 0xd6c07240238312 0x3e007878e805f 0x218c01d403f8a42) (w 0x21c3c1877304a6 0xfc00787b501ba 0x44c36882e68077 0x15bc276837f17ca))) (q (q (w 0x13ac3e18a2705e6 0x1062e4849d0a7a 0x1dc2025c00b0f46 0x12c24e87ab00ea) (w 0xfc007803b0f66 0xfdc2cb83568077 0x22cc0a18239052a 0xa543da80950e7a)) (q (w 0x3c1ff803b032e 0x3c1ff81970f02 0xfc363800e807f 0x15e318867e8097) (w 0xec01f85e10096 0xe4268403b8c0e 0x19ac2b8856f0596 0xbdc29f802313a6))))) (q (q (q (q (w 0x6c3d940238286 0x294c5c84039801e 0x1e0401c87b4807f 0x23ca01cc00f01ba) (w 0x309c11388470d56 0x12743b6881b0082 0x2c36383ef0b92 0xe7410e80ba8083)) (q (w 0x12e24e85c906fe 0x12c02a80410305 0x106007849d0d8e 0x9c1fd85970099) (w 0x24c037817b16ee 0x1dcc03180550132 0x2c00780410d8e 0x3a013c0390076))) (q (q (w 0x150c10940418096 0x1b1c02080550eda 0x106005800f07fe 0x20c06f8bd10f9d) (w 0x1cfc04c8149018a 0x1e0c0b98a0b0ee6 0x9c007849d0082 0x212013c03b0072)) (q (w 0x2c3d140398016 0x244037817a8083 0x2c5c883f70b46 0x1dc40a5808a8097) (w 0x12c01f87ab0046 0x94278849d0146 0x1cf400581430862 0x3c3da80410072)))) (q (q (q (w 0x15a011c0270076 0x9624e86070c7e 0x8c2f08027001e 0x1ac2f080248047) (w 0x3e00780270046 0x22011c0870f65 0x3c3cd40098686 0x9605e80e2801f)) (q (w 0x1e3a013cb110f1d 0x21c2014c0470052 0xeac0c4830f0066 0x309c17b87c312ba) (w 0xce02085c90a86 0x21c40ac822b00c1 0xc5415b8181035a 0xcc00f80b9008a))) (q (q (w 0x17240148543184e 0x3c17b80270f6a 0x9c3da40298082 0xf8420b8020804f) (w 0x863b485bd0ed2 0x26404682971615 0x9c0108063085e 0x2f1a010c00f0052)) (q (w 0x9e0078423008e 0xca439384b10085 0x1243d5801d0e7a 0x9c17b800f0846) (w 0x1dc200ec78f0f6a 0x1e3c7801d000e 0x13240a888030a2d 0x9e023801d801e)))))) (q (q (q (q (q (w 0x21c4009802b1049 0x4e0c081b1035a 0x1402281bf042e 0x1042a1800705ee) (w 0x125428a832c800b 0x9f417787c3008a 0x2640c880030152 0x18c02a85b9019a)) (q (w 0x143b8800f0846 0x9c003800f0846 0x6fc18a80128007 0x2ac1a88045003e) (w 0x1724613800f05ee 0x1040138543000e 0x1601080030ef2 0x1414080990039))) (q (q (w 0x8400784c90006 0x1ecc05186968007 0xe001878f001e 0x160a8842f0049) (w 0x150c31f84a30029 0x1fa003c0030082 0x12009c099085e 0x1e040118007008e)) (q (w 0xc00787b30002 0x140098770800b 0x3c3d980010f02 0x27400740018006) (w 0x24458740018002 0x10cc07287ed014e 0x40c6400380be 0x1ecc000817900a2)))) (q (q (q (w 0x1e41e898c800b 0x282a000c0010f6d 0xc00c400f8936 0x1a001c001008e) (w 0xc3d94007855e 0x169c21e81d68007 0x25a001c0030002 0x16ec2d388d10fea)) (q (w 0x32002c001000a 0x2a0407080530022 0x36080845d0866 0x89c423817d0e4d) (w 0x150c2198035001a 0x10400387b30f1e 0x13a003c0030f02 0x904001400d85ea))) (q (q (w 0x1c018879a8023 0x1dc43cd8001000a 0x1cf40088134800f 0x16ec3fa80a3007a) (w 0x40368005000e 0x2bc438881fe800b 0x1e0aa84cd00f6 0x1fb2008c0170009)) (q (w 0x17422485ef0012 0x1ed439e82410e4e 0x1ec1bb80110036 0x13243ff8007099a) (w 0x405885bb000a 0x14050800b0006 0xfbc002c7810002 0x1c0168000800f))))) (q (q (w 0x3c4fa809a800f 0x297c230821d001a 0x140a180dd059e 0xbc20640038006) (w 0x28c0448429018e 0x600084c3000e 0x10f401e80030e79 0x1c051878f0f36)) (q (w 0xda001c0410002 0x10f43b885ad00da 0x1c00081970bc2 0x1a000c0050006) (w 0x1013a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h32 h44 h56 h58 h59 h64 h76 h79 h100 h120 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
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
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752736 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1157 85),Z2188,(R Z3207 u122 122)⟩,⟨Z399,Z1393,Z2366,Z3489⟩,⟨Z671,(R u79 Z1591 79),(R (R Z2563 u58 58) u178 178),Z3823⟩,⟨Z941,(R u37 Z1910 37),(R (R Z2855 u117 117) u120 120),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1196 32),Z2255,Z3260⟩,⟨(R u10 Z465 10),(R u21 Z1462 21),Z2394,Z3546⟩,⟨(R u79 Z756 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2613,Z3909⟩,⟨Z982,(R u37 Z1960 37),(R u121 Z2943 121),Z4140⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1274 121),(R u37 Z2278 37),Z3322⟩,⟨(R u76 Z542 76),Z1507,(R u79 Z2426 79),Z3651⟩,⟨(R u32 Z791 32),(R (R Z1787 u33 33) u36 36),Z2656,Z3959⟩,⟨(R u85 Z1060 85),Z2011,(R Z3101 u122 122),(R u85 Z1060 85)⟩⟩,⟨⟨Z284,Z1352,Z2341,Z3424⟩,⟨(R u76 (R Z613 u74 74) 76),Z1543,Z2484,Z3755⟩,⟨Z898,(R u100 Z1867 100),(R (R Z2776 u53 53) u56 56),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),Z3158,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227⟩,⟨Z405,(R u76 Z1428 76),Z2370,Z3496⟩,⟨(R u10 Z684 10),Z1597,Z2586,Z3866⟩,⟨Z945,(R u37 Z1914 37),(R u57 Z2925 57),Z4124⟩⟩,⟨⟨(R Z87 u74 74),(R (R Z1230 u96 96) u120 120),(R u76 Z2259 76),Z3291⟩,⟨(R u10 Z477 10),(R u85 Z1481 85),Z2411,Z3602⟩,⟨(R u79 Z764 79),(R (R Z1734 u33 33) u36 36),(R (R Z2619 u59 59) u179 179),Z3916⟩,⟨Z989,(R u37 Z1971 37),(R u121 Z3027 121),Z4147⟩⟩,⟨⟨Z141,Z1288,(R u101 Z2310 101),Z3327⟩,⟨(R u76 Z546 76),(R u32 Z1513 32),Z2435,Z3666⟩,⟨(R u79 (R u76 Z804 76) 79),(R u100 Z1798 100),Z2677,Z4023⟩,⟨(R u21 Z1077 21),(R u100 Z2042 100),(R u57 Z3106 57),(R u21 Z1077 21)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2345,Z3430⟩,⟨(R u76 (R Z617 u74 74) 76),(R Z1547 u96 96),Z2488,Z3767⟩,⟨(R Z908 u17 17),(R u37 Z1873 37),(R (R Z2802 u117 117) u120 120),Z4055⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1171 85),Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u10 (R u1 Z415 1) 10),Z1435,Z2374,Z3505⟩,⟨Z706,(R u32 Z1609 32),(R Z2592 u122 122),Z3871⟩,⟨(R Z959 u17 17),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4130⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),(R u100 Z2263 100),(R (R Z3314 u96 96) u120 120)⟩,⟨(R (R u10 Z481 10) u12 12),(R u85 Z1490 85),(R u79 Z2415 79),Z3635⟩,⟨(R u79 Z768 79),(R u100 Z1752 100),Z2642,Z3945⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1986 101),(R u121 Z3037 121),Z4153⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,Z3353⟩,⟨(R u79 Z551 79),Z1517,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩,⟨(R u79 (R u76 Z810 76) 79),Z1809,(R u100 Z2687 100),Z4027⟩,⟨(R u21 Z1082 21),(R u100 Z2050 100),(R u57 Z3118 57),(R u21 Z1082 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1372,Z2351,Z3447⟩,⟨(R u79 Z645 79),(R u32 Z1554 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3810⟩,⟨Z924,(R u101 Z1889 101),Z2824,(R (R Z4061 u56 56) u120 120)⟩,⟨(R u21 Z1133 21),(R u10 Z2135 10),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1188,(R u100 Z2251 100),Z3247⟩,⟨(R u65 Z447 65),(R u21 Z1449 21),Z2385,Z3521⟩,⟨(R Z720 u74 74),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2601,Z3901⟩,⟨Z969,(R u101 Z1940 101),(R u121 Z2938 121),Z4134⟩⟩,⟨⟨(R u65 Z117 65),(R Z1256 u17 17),(R u100 (R u76 Z2267 76) 100),Z3318⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1501 32),Z2420,Z3644⟩,⟨(R u79 Z774 79),(R Z1763 u97 97),Z2646,Z3953⟩,⟨Z1040,(R u101 Z1997 101),(R u121 Z3041 121),Z4166⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z1338 u74 74) u122 122),Z2333,Z3415⟩,⟨Z558,Z1525,Z2470,Z3749⟩,⟨Z883,(R u100 Z1850 100),(R Z2695 u120 120),Z4034⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),(R u121 Z3138 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z376 u136 136),Z1389,Z2359,Z3471⟩,⟨(R u79 Z656 79),(R u32 Z1562 32),Z2551,Z3817⟩,⟨(R Z930 u81 81),Z1905,Z2849,Z4114⟩,⟨(R u21 Z1143 21),(R (R Z2167 u74 74) u122 122),Z3199,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1158 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨Z401,Z1422,Z2367,Z3491⟩,⟨(R u10 Z672 10),Z1592,(R (R Z2565 u58 58) u178 178),Z3824⟩,⟨Z942,(R u37 Z1911 37),(R (R Z2856 u117 117) u120 120),Z4121⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1199 32),(R u76 Z2256 76),Z3261⟩,⟨(R u10 Z466 10),(R Z1470 u157 157),Z2399,Z3557⟩,⟨(R u79 Z757 79),Z1712,(R (R Z2615 u59 59) u179 179),Z3910⟩,⟨(R Z983 u81 81),(R u37 Z1961 37),(R u121 Z2944 121),(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1277 121),(R u37 Z2290 37),Z3323⟩,⟨(R u79 (R u76 Z543 76) 79),Z1510,(R u79 Z2427 79),Z3661⟩,⟨(R u32 Z793 32),(R (R Z1788 u33 33) u36 36),Z2662,Z3960⟩,⟨(R u85 Z1062 85),Z2020,(R Z3102 u122 122),(R u85 Z1062 85)⟩⟩,⟨⟨Z287,Z1353,Z2342,Z3425⟩,⟨(R u76 (R Z614 u74 74) 76),Z1544,Z2485,Z3756⟩,⟨Z899,(R u100 Z1868 100),(R (R Z2777 u53 53) u56 56),Z4048⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),Z3166,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z406,Z1429,Z2371,Z3498⟩,⟨(R u10 Z690 10),(R u79 Z1598 79),(R Z2588 u122 122),Z3867⟩,⟨Z946,(R u101 Z1932 101),(R u57 Z2926 57),Z4125⟩⟩,⟨⟨(R u1 Z90 1),Z1235,(R u100 Z2260 100),Z3293⟩,⟨(R u10 Z478 10),(R u85 Z1482 85),(R u79 Z2412 79),Z3610⟩,⟨(R u79 Z765 79),(R (R Z1735 u33 33) u36 36),Z2630,Z3917⟩,⟨Z990,(R u37 Z1972 37),(R u121 Z3028 121),(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u10 Z1294 10),(R u101 Z2313 101),Z3328⟩,⟨(R u76 Z547 76),(R u32 Z1514 32),Z2439,Z3668⟩,⟨(R u79 Z805 79),(R u100 Z1799 100),(R u100 Z2681 100),Z4024⟩,⟨(R u21 Z1078 21),(R u100 Z2044 100),(R u57 Z3111 57),(R u21 Z1078 21)⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2346,Z3441⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1548 u96 96),(R u57 Z2490 57),Z3769⟩,⟨Z920,(R u37 Z1875 37),(R (R Z2803 u117 117) u120 120),Z4056⟩,⟨Z1129,(R u121 Z2109 121),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1180,Z2221,Z3239⟩,⟨(R u1 Z417 1),(R u76 Z1436 76),Z2375,Z3506⟩,⟨Z717,(R u32 Z1614 32),(R Z2593 u122 122),Z3872⟩,⟨(R Z962 u17 17),(R u101 Z1937 101),(R u121 Z2935 121),Z4131⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1248 57),(R u100 (R u76 Z2264 76) 100),(R (R Z3315 u96 96) u120 120)⟩,⟨Z512,(R u85 Z1493 85),Z2416,Z3639⟩,⟨(R u79 Z771 79),(R u100 Z1753 100),Z2643,Z3950⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1987 101),(R u121 Z3038 121),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1325,Z2329,Z3357⟩,⟨Z554,Z1518,(R (R Z2459 u64 64) u176 176),Z3696⟩,⟨(R u76 Z814 76),Z1811,Z2688,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u21 Z1083 21),(R u100 Z2055 100),(R Z3129 u53 53),(R u21 Z1083 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1375,Z2353,Z3449⟩,⟨(R u79 Z647 79),(R u32 Z1557 32),Z2541,Z3811⟩,⟨Z927,(R u101 Z1891 101),(R (R Z2827 u53 53) u56 56),Z4062⟩,⟨(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3186,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1190 32),Z2252,Z3257⟩,⟨(R u65 Z449 65),(R u21 Z1452 21),Z2387,Z3522⟩,⟨(R Z722 u74 74),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2604,Z3902⟩,⟨Z971,(R u101 Z1941 101),(R u121 Z2940 121),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1265 121),(R u76 Z2268 76),Z3319⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1503 32),(R u79 Z2421 79),Z3645⟩,⟨(R u79 Z775 79),Z1765,Z2647,Z3954⟩,⟨Z1041,(R u101 Z1998 101),Z3052,Z4167⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1339 u74 74) u122 122),Z2335,Z3417⟩,⟨(R u76 Z599 76),Z1532,Z2475,Z3752⟩,⟨Z894,(R u100 Z1854 100),Z2753,Z4041⟩,⟨(R u85 Z1105 85),(R u57 Z2070 57),(R u121 Z3143 121),(R u85 Z1105 85)⟩⟩,⟨⟨Z391,Z1390,Z2361,Z3472⟩,⟨(R u79 Z657 79),Z1566,Z2553,Z3820⟩,⟨(R Z932 u81 81),(R u37 Z1906 37),Z2850,Z4115⟩,⟨(R u21 Z1144 21),(R (R Z2168 u74 74) u122 122),Z3204,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨Z403,(R u76 Z1423 76),Z2368,Z3493⟩,⟨(R u10 Z677 10),(R u79 Z1595 79),(R (R Z2567 u58 58) u178 178),Z3825⟩,⟨Z943,(R u37 Z1912 37),(R u57 Z2923 57),Z4122⟩⟩,⟨⟨(R u65 Z68 65),(R Z1205 u56 56),(R u100 Z2257 100),Z3262⟩,⟨(R u10 Z469 10),(R u85 Z1475 85),(R Z2406 u15 15),Z3559⟩,⟨(R u79 Z760 79),Z1729,(R (R Z2616 u59 59) u179 179),Z3911⟩,⟨(R Z985 u81 81),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122),Z4145⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),(R Z2299 u173 173),Z3325⟩,⟨(R u79 (R u76 Z544 76) 79),(R u32 Z1511 32),(R u79 Z2428 79),Z3663⟩,⟨(R u32 Z797 32),(R u100 Z1796 100),Z2675,Z4017⟩,⟨(R u85 Z1066 85),Z2026,(R Z3104 u122 122),(R u85 Z1066 85)⟩⟩,⟨⟨Z288,Z1355,Z2343,Z3427⟩,⟨(R u76 (R Z615 u74 74) 76),Z1545,Z2486,Z3757⟩,⟨Z901,(R u100 Z1869 100),Z2796,Z4049⟩,⟨(R u85 Z1110 85),(R u121 Z2100 121),Z3168,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1169 85),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u76 Z1430 76),Z2372,Z3500⟩,⟨(R Z695 u142 142),(R u79 Z1599 79),(R Z2589 u122 122),Z3868⟩,⟨Z954,(R u101 Z1933 101),(R u57 Z2927 57),Z4126⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1239 57),Z2261,Z3296⟩,⟨(R u10 Z479 10),(R u85 Z1484 85),Z2413,Z3613⟩,⟨(R u79 Z766 79),(R u100 Z1749 100),Z2639,Z3943⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1973 37),(R u121 Z3029 121),Z4151⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u10 Z1296 10),(R u101 Z2317 101),Z3351⟩,⟨(R u76 Z548 76),(R u32 Z1515 32),Z2444,Z3670⟩,⟨(R u79 Z807 79),(R u100 Z1800 100),Z2682,Z4025⟩,⟨(R u21 Z1080 21),Z2046,(R u57 Z3112 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2347,Z3443⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1550 u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3773⟩,⟨Z922,(R u37 Z1879 37),Z2806,Z4057⟩,⟨(R u21 Z1130 21),(R Z2112 u97 97),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,Z2222,Z3245⟩,⟨(R u1 Z420 1),(R u76 Z1440 76),Z2382,Z3517⟩,⟨(R Z718 u74 74),(R u32 Z1620 32),Z2594,Z3896⟩,⟨Z967,(R u101 Z1938 101),(R u121 Z2936 121),Z4132⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1251 57),(R u76 Z2265 76),(R (R Z3316 u96 96) u120 120)⟩,⟨Z528,Z1496,(R u79 Z2417 79),Z3641⟩,⟨(R u79 Z772 79),(R u100 Z1754 100),Z2644,Z3951⟩,⟨Z1037,(R u101 Z1995 101),(R u121 Z3039 121),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1336 u122 122),Z2330,Z3359⟩,⟨(R u79 Z556 79),Z1519,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u76 Z816 76),(R Z1817 u97 97),(R u100 Z2689 100),Z4032⟩,⟨(R u21 Z1085 21),(R Z2061 u120 120),(R u121 Z3132 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z346 79),Z1384,Z2356,Z3469⟩,⟨(R u79 Z648 79),(R u32 Z1558 32),Z2547,Z3813⟩,⟨Z928,(R u101 Z1895 101),(R (R Z2829 u53 53) u56 56),Z4063⟩,⟨(R u21 Z1141 21),(R Z2164 u122 122),Z3187,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1193 32),(R u76 Z2253 76),Z3258⟩,⟨(R u65 Z450 65),(R u21 Z1456 21),Z2388,Z3524⟩,⟨(R Z723 u74 74),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2606,Z3907⟩,⟨Z972,Z1958,(R u121 Z2941 121),Z4138⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1268 121),(R u100 (R u76 Z2269 76) 100),Z3320⟩,⟨(R u79 (R u76 Z539 76) 79),(R u32 Z1504 32),(R u79 Z2424 79),Z3647⟩,⟨(R u79 Z776 79),Z1782,Z2649,(R (R Z3957 u56 56) u120 120)⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),Z3097,(R u21 Z1046 21)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z1340 u74 74) u122 122),Z2336,Z3418⟩,⟨(R u76 Z601 76),Z1533,Z2482,Z3753⟩,⟨Z896,(R u100 Z1865 100),Z2770,Z4042⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R u121 Z3144 121),(R u85 Z1106 85)⟩⟩,⟨⟨Z392,Z1391,Z2362,Z3473⟩,⟨(R u79 Z660 79),Z1571,Z2560,Z3821⟩,⟨(R Z934 u81 81),(R u37 Z1907 37),Z2852,Z4116⟩,⟨(R Z1154 u151 151),(R (R Z2169 u74 74) u122 122),(R Z3205 u122 122),(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨Z404,Z1424,Z2369,Z3495⟩,⟨(R u10 Z683 10),(R u79 Z1596 79),Z2579,Z3854⟩,⟨Z944,(R u37 Z1913 37),(R u57 Z2924 57),Z4123⟩⟩,⟨⟨(R u65 Z71 65),Z1214,(R u100 (R u76 Z2258 76) 100),Z3263⟩,⟨(R u10 Z476 10),(R u85 Z1478 85),Z2409,Z3560⟩,⟨(R u79 Z763 79),Z1732,(R (R Z2618 u59 59) u179 179),(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z988 u81 81),(R u37 Z1970 37),(R u121 Z3026 121),Z4146⟩⟩,⟨⟨Z139,(R Z1282 u81 81),(R u101 Z2304 101),Z3326⟩,⟨(R u79 (R u76 Z545 76) 79),(R u32 Z1512 32),Z2429,Z3665⟩,⟨(R (R Z799 u12 12) u15 15),(R u100 Z1797 100),(R u100 Z2676 100),Z4018⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2034 u36 36) u56 56),Z3105,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z293,Z1358,Z2344,Z3428⟩,⟨(R u76 Z616 76),Z1546,Z2487,Z3765⟩,⟨(R Z906 u17 17),(R u100 Z1870 100),Z2797,Z4054⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3178,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u76 Z1434 76),Z2373,Z3501⟩,⟨Z705,(R Z1601 u96 96),(R Z2591 u122 122),Z3870⟩,⟨Z956,(R u101 Z1934 101),(R u57 Z2928 57),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1242 57),(R u76 Z2262 76),Z3302⟩,⟨(R (R u10 Z480 10) u12 12),(R u85 Z1487 85),Z2414,Z3632⟩,⟨(R u79 Z767 79),(R u100 Z1750 100),Z2641,Z3944⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1985 101),(R u121 Z3036 121),Z4152⟩⟩,⟨⟨(R u76 Z172 76),(R u10 Z1305 10),(R u101 Z2320 101),Z3352⟩,⟨(R u79 Z550 79),(R u32 Z1516 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u79 (R u76 Z808 76) 79),(R u100 Z1801 100),(R u100 Z2683 100),Z4026⟩,⟨(R u21 Z1081 21),(R u100 Z2048 100),(R u57 Z3117 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2348,Z3445⟩,⟨(R (R Z644 u5 5) u15 15),Z1553,(R u121 Z2516 121),Z3774⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2823,Z4058⟩,⟨(R u21 Z1131 21),Z2117,(R (R Z3183 u58 58) u190 190),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u32 Z1187 32),Z2250,Z3246⟩,⟨(R u65 Z446 65),(R Z1442 u96 96),Z2383,Z3519⟩,⟨(R Z719 u74 74),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2600,Z3900⟩,⟨Z968,(R u101 Z1939 101),(R u121 Z2937 121),Z4133⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1254 57),(R u100 Z2266 100),Z3317⟩,⟨Z532,Z1500,(R u79 Z2418 79),Z3642⟩,⟨(R u79 Z773 79),Z1758,Z2645,Z3952⟩,⟨Z1039,(R u101 Z1996 101),(R u121 Z3040 121),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1337 u74 74) u122 122),Z2332,Z3412⟩,⟨(R u79 Z557 79),Z1520,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u76 Z821 76),(R u100 Z1845 100),(R u100 Z2693 100),Z4033⟩,⟨(R u85 Z1103 85),Z2064,(R u121 Z3137 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1388,Z2358,Z3470⟩,⟨Z651,(R u32 Z1560 32),Z2548,Z3816⟩,⟨Z929,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2830 u53 53) u56 56),Z4064⟩,⟨(R u21 Z1142 21),(R (R Z2166 u74 74) u122 122),Z3198,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1194,(R u100 Z2254 100),Z3259⟩,⟨(R Z455 u74 74),(R u21 Z1458 21),Z2390,Z3525⟩,⟨(R u79 Z751 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2610,Z3908⟩,⟨Z980,(R u37 Z1959 37),(R u121 Z2942 121),Z4139⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1271 121),Z2276,Z3321⟩,⟨(R u76 Z541 76),Z1506,Z2425,Z3649⟩,⟨Z777,Z1785,Z2651,Z3958⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2009,(R Z3099 u122 122),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1341,Z2340,Z3420⟩,⟨(R u76 (R Z612 u74 74) 76),Z1536,Z2483,Z3754⟩,⟨Z897,(R u100 Z1866 100),Z2771,Z4043⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R u121 Z3150 121),(R u85 Z1107 85)⟩⟩,⟨⟨Z395,Z1392,Z2365,Z3488⟩,⟨(R Z669 u69 69),(R Z1579 u15 15),(R (R Z2562 u58 58) u178 178),Z3822⟩,⟨Z936,(R u37 Z1908 37),(R (R Z2853 u117 117) u120 120),Z4117⟩,⟨(R u85 Z1156 85),Z2170,(R Z3206 u122 122),(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
