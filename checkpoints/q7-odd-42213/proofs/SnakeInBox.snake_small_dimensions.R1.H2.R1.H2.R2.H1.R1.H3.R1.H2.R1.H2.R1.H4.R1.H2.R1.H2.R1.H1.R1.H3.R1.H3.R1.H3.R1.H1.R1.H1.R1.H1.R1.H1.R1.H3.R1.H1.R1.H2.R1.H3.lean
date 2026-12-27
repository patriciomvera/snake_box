import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293535) (lf 57349) (lf 57349)) (lf 127554490237064) (lf 1695823) (lf 62129722662989)) (node (node (lf 13892706439) (lf 126456051843126) (lf 13892706439) (lf 13892706439)) (lf 16174686381) (lf 972894631594852500) (lf 9445818464107210014896)) (node (lf 10256777027746147745798) (lf 16845856923) (lf 68725987057741) (lf 141304224653501)) (node (lf 999903581216882830) (lf 141300197744817) (lf 9445746396616225063072) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 3020201997) (lf 13893165199) (lf 139104127590605)) (node (node (lf 3025491222364862709779) (lf 1753174) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12550856883) (lf 122609976533143) (lf 2056419)) (node (lf 14429905047) (lf 68723570810925) (lf 1135030266232520908) (lf 141304358985967)) (node (lf 15100813457) (lf 1459212463857246212) (lf 486444291670442020) (lf 3227941))) (node (node (node (lf 2582715319200744800263) (lf 139647641436176) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 4228243495) (lf 132506252353681) (lf 132507192058063)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 99517749035156) (lf 136904298930329) (lf 16577650871)) (node (lf 720660063086346376) (lf 69823350956087) (lf 15101321435) (lf 141304358969585)) (node (lf 15369281669) (lf 118211393151111) (lf 495453140528414758) (lf 3244337))) (node (node (node (lf 84122371432581) (lf 1474612) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622097) (lf 14698602707) (lf 62129856716849)) (node (node (lf 117110136316053) (lf 138553766936676) (lf 117110136316053) (lf 117110136316053)) (lf 1107986125593821334) (lf 14832853147) (lf 17114833147)) (node (lf 414348759649124364) (lf 12819325111) (lf 53332690051153) (lf 9482770506747171700960)) (node (lf 12282290311) (lf 6241787981) (lf 66527500755045) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (lf 483375) (lf 6375989319) (lf 62129722466349)) (node (node (lf 114909770817673) (lf 139650191573046) (lf 114909770817673) (lf 114909770817673)) (lf 16174817457) (lf 52232641470535) (lf 9445818463007429755056)) (node (lf 118207768879251) (lf 4362575931) (lf 6241820749) (lf 1153060609606910140)) (node (lf 6509830169) (lf 141300197728417) (lf 15504023779) (lf 3293453))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 1712209) (lf 1135039063399170220)) (node (node (lf 14161191059) (lf 1966192) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 9076770979996205891734) (lf 1859763)) (node (lf 18143619751945) (lf 139101174472891) (lf 53332690034775) (lf 141304358756543)) (node (lf 123708011454609) (lf 125907840311429) (lf 128108474179749) (lf 3211559))) (node (node (node (lf 13355835527) (lf 1245208) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 1080987069898670224) (lf 132507191861423)) (node (node (lf 29138736029701) (lf 136353804124246) (lf 29138736029701) (lf 29138736029701)) (lf 34638307680295) (lf 1117015867454570648) (lf 1153058410315186392)) (node (lf 972865490711117960) (lf 11732417495893935570990) (lf 140202833862863) (lf 141304358904001)) (node (lf 125906229436549) (lf 117661570228358) (lf 128108608413863) (lf 3244351))) (node (node (node (lf 684626317392527492) (lf 125356405981236) (lf 684626317392527492) (lf 684626317392527492)) (lf 62126769446957) (lf 51132995510293) (lf 508967238012370992)) (node (node (lf 954862087250813074) (lf 138553901154406) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094124059) (lf 16846119067) (lf 17114816699)) (node (lf 10805797015) (lf 140200551833775) (lf 53332622934048) (lf 9482761497348356702400)) (node (lf 127005875298439) (lf 7315628109) (lf 136904835916005) (lf 3244363)))) (node (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (lf 1532079) (lf 7449731087) (lf 13429788193594314162220)) (node (node (lf 7674638256168252850316) (lf 123158187999296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 51682885648454) (lf 811091)) (node (lf 100615582834823) (lf 8389107771) (lf 139103322218715) (lf 2089087)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 59930162520101) (lf 3227927))) (node (node (node (lf 7231862348606289805445) (lf 116557896908816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 32988906012708) (lf 136903762043093) (lf 16712130791)) (node (lf 17593863946248) (lf 139101174472877) (lf 69825498701903) (lf 9445881521099733975230)) (node (lf 55528894275589) (lf 125358554259588) (lf 1062975421309026468) (lf 3162411))) (node (node (node (lf 7305658333200028598407) (lf 125354526933016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 6107603027) (lf 140203773255855)) (node (node (lf 5704425477) (lf 126458870415456) (lf 5704425477) (lf 5704425477)) (lf 34088551858198) (lf 6241869907) (lf 140754200363224)) (node (lf 14698373275) (lf 12953575611) (lf 14967070935) (lf 141304224751809)) (node (lf 56628540203047) (lf 745551) (lf 9076870068535266394310) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 138550545711156) (lf 95117487743109) (lf 95117487743109)) (lf 12953460911) (lf 50583239688212) (lf 132507192107217)) (node (node (lf 30238247673875) (lf 139654083887216) (lf 30238247673875) (lf 30238247673875)) (lf 8254906427) (lf 68725987057755) (lf 68727732019293)) (node (lf 14966595735) (lf 35738356260897) (lf 141302345441489) (lf 3227907)) (node (lf 15637815463) (lf 15906513101) (lf 16712016103) (lf 3211601)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 16040730831) (lf 132507057823917)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 11289668611578937106450) (lf 119311441748167) (lf 2056439)) (node (lf 14429642899) (lf 4362575917) (lf 139103322218701) (lf 69827176546398)) (node (lf 10805780625) (lf 1613893) (lf 59930162274341) (lf 3244315))) (node (node (node (lf 4764803079) (lf 126453501706256) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 12396716465226540220432) (lf 69826438291503)) (node (node (lf 29138736029715) (lf 131955623329876) (lf 29138736029715) (lf 29138736029715)) (lf 32988905898004) (lf 136903762043033) (lf 17114783959)) (node (lf 119307817394327) (lf 1564735) (lf 12913288357932669026382) (lf 141304359002361)) (node (lf 11611185285) (lf 1468229559387799623) (lf 61029808365639) (lf 3309867))) (node (node (node (lf 1188959098322862084) (lf 138548666662936) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040583343) (lf 12470404365078758055954) (lf 1974385)) (node (node (lf 117108257235091) (lf 139653010145376) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 6376087579) (lf 8389615675)) (node (lf 4093911061) (lf 140200686117047) (lf 17114587351) (lf 141303956250849)) (node (lf 1324114368627269638) (lf 1794255) (lf 9076870068535266164902) (lf 3342661))) (node (node (node (lf 9731956871) (lf 116560447045686) (lf 9731956871) (lf 9731956871)) (lf 132504104607919) (lf 121510599237781) (lf 132507057856721)) (node (lf 47832447000599) (lf 12819325107) (lf 8389369947) (lf 68727664771132)) (node (lf 999887088542466190) (lf 35738289045536) (lf 8302034753247350751392) (lf 3318163)) (node (lf 15637717129) (lf 13758931085) (lf 16712081641) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 127555161342088) (lf 5436465223) (lf 62129722662957)) (node (node (lf 13892968591) (lf 131953610063926) (lf 13892968591) (lf 13892968591)) (lf 106114751766673) (lf 990909030104334484) (lf 8892402629997261095088)) (node (lf 10256777044238822162438) (lf 9224227824150620029082) (lf 6510321741) (lf 141304224522429)) (node (lf 1318945) (lf 141300197744801) (lf 1859683) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 16040845519) (lf 139104127590573)) (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 9076798002144061571270) (lf 2056403)) (node (lf 118209782145159) (lf 8389107765) (lf 1135028616763703500) (lf 141304358953199)) (node (lf 15101075617) (lf 1459221259950268420) (lf 486445941139210276) (lf 3309861))) (node (node (node (lf 10134560903) (lf 98966247473176) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 1080987069898670284) (lf 132507192058031)) (node (node (lf 1677893637) (lf 125358687682646) (lf 1677893637) (lf 1677893637)) (lf 846776247694688404) (lf 1117015867454570708) (lf 9372063017957162926262)) (node (lf 972865490711134356) (lf 69823350956079) (lf 123710025162959) (lf 141304358969569)) (node (lf 99517413499013) (lf 127007486173319) (lf 468430992672604198) (lf 3227955))) (node (node (node (lf 9731907717) (lf 116560312827956) (lf 9731907717) (lf 9731907717)) (lf 62126769446959) (lf 14430134419) (lf 62129722695761)) (node (node (lf 117110136283269) (lf 139653278580836) (lf 117110136283269) (lf 117110136283269)) (lf 1107989974220062870) (lf 14967070931) (lf 16980599003)) (node (lf 414364153214615572) (lf 140200551866551) (lf 53332690051105) (lf 9482770506747171700928)) (node (lf 15503646887) (lf 7315529805) (lf 66528037642343) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (lf 163831125229612) (lf 7449731143) (lf 68726792429645)) (node (node (lf 6493974569610265067656) (lf 1572928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16174686353) (lf 52232641470487) (lf 1007715)) (node (lf 10268893319) (lf 68723839311931) (lf 8389369941) (lf 1153060609606779068)) (node (lf 4362346513) (lf 141300197630113) (lf 15436906723) (lf 3162383))) (node (node (node (lf 11074183301) (lf 98965710602256) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 62128917192783) (lf 1957999)) (node (node (lf 12013723795) (lf 2031736) (lf 12013723795) (lf 12013723795)) (lf 33538661834789) (lf 9076798002144061472918) (lf 1728691)) (node (lf 144128933447761928) (lf 139100906021045) (lf 69825498701915) (lf 140204578824383)) (node (lf 1351717) (lf 125908377182341) (lf 1062977070778040516) (lf 3227943))) (node (node (node (lf 11208417415) (lf 116558433779736) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431820814) (lf 1080987069898653840) (lf 140203773452495)) (node (node (lf 46730922074117) (lf 138552827412566) (lf 46730922074117) (lf 46730922074117)) (lf 34638307680279) (lf 1117015867454554264) (lf 140754200477928)) (node (lf 1270064576834265106) (lf 11732696719620923932718) (lf 15101321423) (lf 141304358772929)) (node (lf 1026919682631049348) (lf 126457663250566) (lf 131407143526599) (lf 3277119))) (node (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 50583239802948) (lf 508966138500743216)) (node (node (lf 954862087049461892) (lf 139653412798566) (lf 954862087049461892) (lf 954862087049461892)) (lf 8254890043) (lf 9224371956933029675162) (lf 16846119099)) (node (lf 10805797007) (lf 17114325175) (lf 53332622835744) (lf 3162371)) (node (lf 1035927981531652230) (lf 7315496973) (lf 15638257893) (lf 3293515)))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 12483674284) (lf 4058707078566841466894) (lf 13429788191944442740780)) (node (node (lf 7674638256168252850312) (lf 125357211287616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 51682885648406) (lf 811059)) (node (lf 118207768879239) (lf 35738221977645) (lf 139103053766869) (lf 69827243663423)) (node (lf 53328528744465) (lf 9445602264933595480224) (lf 55531981545509) (lf 3277079))) (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 53331750395921) (lf 69826572574799)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012692) (lf 119311441764505) (lf 16712130775)) (node (lf 17593863929864) (lf 139100905971885) (lf 69825364451415) (lf 9445881521099197104318)) (node (lf 1315079681447600132) (lf 1630279) (lf 1062977070777794724) (lf 3195179))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 5704933395) (lf 1144046262788341934)) (node (node (lf 5704687637) (lf 131956428636256) (lf 5704687637) (lf 5704687637)) (lf 30239925518358) (lf 8255152219) (lf 2056315)) (node (lf 119859250946194) (lf 140200686117051) (lf 17114587355) (lf 141304224686305)) (node (lf 56628540137479) (lf 181425459019852) (lf 9076870068535266394278) (lf 3178821))) (node (node (node (lf 94567664820356) (lf 139650057355316) (lf 94567664820356) (lf 94567664820356)) (lf 11879702673) (lf 121510330785941) (lf 132507192107185)) (node (node (lf 47830433718291) (lf 138555109113976) (lf 47830433718291) (lf 47830433718291)) (lf 12819341499) (lf 6510321755) (lf 68726792364093)) (node (lf 14966841505) (lf 35738289143856) (lf 123709622460577) (lf 3252619)) (node (lf 15637733513) (lf 14027432077) (lf 136905372803301) (lf 3293521)))) (node (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (lf 3288702989) (lf 14027448463) (lf 139104396091597)) (node (node (lf 3422724115) (lf 138551351017536) (lf 3422724115) (lf 3422724115)) (lf 12282405043) (lf 122610110881991) (lf 2023651)) (node (lf 118209782145171) (lf 68723839311917) (lf 139103053717709) (lf 69827176546366)) (node (lf 12953329817) (lf 55531042086981) (lf 486445941139456068) (lf 3326235))) (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 132506252353743) (lf 13503521126143398363182)) (node (node (lf 46730922074131) (lf 136353669906516) (lf 46730922074131) (lf 46730922074131)) (lf 103915996881045) (lf 136904298930389) (lf 17114783927)) (node (lf 119307817394325) (lf 35738356244535) (lf 12913288357382577635406) (lf 141304359002353)) (node (lf 15369347237) (lf 1468220762757849094) (lf 56631493189671) (lf 3326251))) (node (node (node (lf 84122371432583) (lf 139648178307096) (lf 84122371432583) (lf 84122371432583)) (lf 16040452239) (lf 14430150867) (lf 62129856946281)) (node (node (lf 117110136283283) (lf 126459138850916) (lf 117110136283283) (lf 117110136283283)) (lf 855784546461073558) (lf 4501428942933745877018) (lf 8523833435)) (node (lf 6241394709) (lf 12953575599) (lf 17114587343) (lf 141303956250817)) (node (lf 12282355879) (lf 14631420108) (lf 9076870067985174806694) (lf 3162439))) (node (node (node (lf 11745239183) (lf 117659958689846) (lf 11745239183) (lf 11745239183)) (lf 132503030849681) (lf 119311307415701) (lf 141303419347121)) (node (lf 47832446984211) (lf 12819325083) (lf 53332555767885) (lf 68726725247036)) (node (lf 999903581619568790) (lf 35738154827808) (lf 9445746397716005191840) (lf 3326211)) (node (lf 96768164659336) (lf 15906611405) (lf 1117024664621465828) (lf 3293523))))) (node (node (node (node (node (lf 141838207991812) (lf 3342687) (lf 141838207991812) (lf 141838207991812)) (lf 127555161325704) (lf 6376005711) (lf 68727060930637)) (node (node (lf 927837190414786694) (lf 136351656640566) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607917) (lf 990910679573102740) (lf 9445818464107209818288)) (node (lf 10268893331) (lf 1548349) (lf 8389402717) (lf 139104127525053)) (node (lf 2214797329) (lf 106115557105825) (lf 6913040483) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 16040714383) (lf 1135039063399366828)) (node (node (lf 10403094675) (lf 1867876) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 8191327264458147414166) (lf 2056371)) (node (lf 1253401) (lf 8389107757) (lf 1135030266232471756) (lf 141304358887647)) (node (lf 106113677861009) (lf 125908377247941) (lf 130307766132933) (lf 3326245))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 1008921229322190992) (lf 140203907735759)) (node (node (lf 3556974613) (lf 126458199326806) (lf 3556974613) (lf 3556974613)) (lf 103366241058964) (lf 1008925627905638552) (lf 2039929)) (node (lf 972861642219094152) (lf 69823216705591) (lf 140202833862871) (lf 141304358969537)) (node (lf 125906229502117) (lf 127008023044231) (lf 495453140528185382) (lf 3309875))) (node (node (node (lf 10268778629) (lf 117659824472116) (lf 10268778629) (lf 10268778629)) (lf 62125695688721) (lf 981902380739747986) (lf 508967238281003088)) (node (node (lf 810731505810817156) (lf 131956831289446) (lf 810731505810817156) (lf 810731505810817156)) (lf 9076653868811560468630) (lf 16846151899) (lf 16980598971)) (node (lf 414364153214615564) (lf 17114325179) (lf 53332689952801) (lf 9482770506746634698944)) (node (lf 15503515783) (lf 6241755205) (lf 66528037642341) (lf 3162443)))) (node (node (node (node (lf 9798992004) (lf 3342691) (lf 9798992004) (lf 9798992004)) (lf 1433773) (lf 5302181903) (lf 68726792429613)) (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 47834326425623) (lf 1007699)) (node (lf 12282175639) (lf 4094124085) (lf 8389369933) (lf 1139548160517701820)) (node (lf 6509830161) (lf 869299194305052832) (lf 1876069) (lf 3162391))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 53331750412305) (lf 69826572574823)) (node (node (lf 14161207443) (lf 2064508) (lf 14161207443) (lf 14161207443)) (lf 29140480991253) (lf 9076798001593970114710) (lf 1126035161941164210)) (node (lf 17593863946260) (lf 106115557138605) (lf 53332690001999) (lf 9445881521099734106334)) (node (lf 29140078338053) (lf 116561924366468) (lf 1062977070778040484) (lf 3260711))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 1728595) (lf 140203773452463)) (node (node (lf 46732801155093) (lf 139652339056726) (lf 46732801155093) (lf 46732801155093)) (lf 34638307581975) (lf 1794139) (lf 140754200477912)) (node (lf 12550627475) (lf 11732696719070832541742) (lf 17114603743) (lf 141304224751857)) (node (lf 1368103) (lf 647245) (lf 127008828350631) (lf 3309887))) (node (node (node (lf 5167521805) (lf 131953475846196) (lf 5167521805) (lf 5167521805)) (lf 11215908654132681342992) (lf 50583239802900) (lf 132507192107241)) (node (node (lf 954862087250813060) (lf 136355548954736) (lf 954862087250813060) (lf 954862087250813060)) (lf 4228341811) (lf 1810525) (lf 1144052860663316666)) (node (lf 12819112091) (lf 17114325167) (lf 53332488618016) (lf 3187075)) (node (lf 11879637157) (lf 14027432133) (lf 136905372803303) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 14027448519) (lf 139104396091621)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 47834259308566) (lf 679987)) (node (lf 118209782161559) (lf 4362575925) (lf 123709890928845) (lf 69827243532351)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 59930430971973) (lf 3293463))) (node (node (node (lf 1543577607) (lf 123154966773776) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 62128917192721) (lf 69826572574767)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 136904298930391) (lf 16712130743)) (node (lf 88520954929301) (lf 864795044787683500) (lf 69825364418639) (lf 9445881518900173848766)) (node (lf 1315106069726666756) (lf 56630687948871) (lf 1892455) (lf 3244331))) (node (node (node (lf 13745036271623) (lf 131951596797976) (lf 13745036271623) (lf 13745036271623)) (lf 11745419407) (lf 6107619411) (lf 1080995317645164718)) (node (node (lf 46732801122309) (lf 136354475212896) (lf 46732801122309) (lf 46732801122309)) (lf 34088551759894) (lf 6376087635) (lf 8523849851)) (node (lf 4093911067) (lf 106115691372719) (lf 140202699579599) (lf 141304224686273)) (node (lf 1324087980348203014) (lf 1695949) (lf 8781695141208057757862) (lf 3227973))) (node (node (node (lf 112161729912964) (lf 105565330604086) (lf 112161729912964) (lf 112161729912964)) (lf 16174686383) (lf 117112149942421) (lf 141303419363505)) (node (node (lf 30238247673863) (lf 139654620758136) (lf 30238247673863) (lf 30238247673863)) (lf 12685107355) (lf 68725718605909) (lf 68727664902236)) (node (lf 12819030159) (lf 35738289143840) (lf 141302345441441) (lf 3260675)) (node (lf 11879620745) (lf 14832738501) (lf 16175145189) (lf 3342673)))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 14966972615) (lf 139104396091565)) (node (node (lf 3422740499) (lf 139650862661696) (lf 3422740499) (lf 3422740499)) (lf 12550840499) (lf 122610110881943) (lf 2023635)) (node (lf 12282159239) (lf 8389140541) (lf 1008927827197329612) (lf 69827176415294)) (node (lf 15100813465) (lf 46734412128261) (lf 486445941139456036) (lf 3178789))) (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 123709085573265) (lf 13503584176538181550126)) (node (node (lf 3556941843) (lf 138552693194836) (lf 3556941843) (lf 3556941843)) (lf 103366241173668) (lf 123709622493337) (lf 16577781975)) (node (lf 119307280490633) (lf 69823350956091) (lf 123710025195735) (lf 141304359002337)) (node (lf 12148056197) (lf 1468229558850871302) (lf 61029808136231) (lf 3178801))) (node (node (node (lf 9731907719) (lf 100067638165556) (lf 9731907719) (lf 9731907719)) (lf 8781505959783715618958) (lf 14698586323) (lf 62129856946257)) (node (node (lf 99516071190661) (lf 131956697071716) (lf 99516071190661) (lf 99516071190661)) (lf 1107989974220161190) (lf 14967087323) (lf 8523833403)) (node (lf 6241624097) (lf 140200686117039) (lf 9371954918371161194702) (lf 141303956119745)) (node (lf 11745419399) (lf 1679437) (lf 1908841) (lf 3211591))) (node (node (node (lf 13892722831) (lf 123157516910646) (lf 13892722831) (lf 13892722831)) (lf 12953460909) (lf 990910679573217476) (lf 132507057660081)) (node (lf 47832446984199) (lf 16845889723) (lf 68725987057749) (lf 141304224768189)) (node (lf 999903581619568782) (lf 106115691421857) (lf 9445746397716005126304) (lf 3350935)) (node (lf 127555161342116) (lf 14832738445) (lf 1941613) (lf 3342675))))) (node (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (lf 385069) (lf 7449747535) (lf 68727060930605)) (node (node (lf 44533509398537) (lf 138550679928886) (lf 44533509398537) (lf 44533509398537)) (lf 12953460881) (lf 1761367) (lf 9445818464106941382832)) (node (lf 100615582834835) (lf 35738222026805) (lf 68725718556749) (lf 1153060609606910172)) (node (lf 4362346521) (lf 141300197728433) (lf 194620404039779) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3342715) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 8781650092566125265038) (lf 1080994217999302828)) (node (node (lf 12013707411) (lf 1884262) (lf 12013707411) (lf 12013707411)) (lf 837769598330101906) (lf 9076798002144061571222) (lf 1859795)) (node (lf 18143619768341) (lf 106115557187765) (lf 1826911) (lf 141304358887615)) (node (lf 123708011454617) (lf 117111747289221) (lf 130307766132901) (lf 3162407))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 1080978823360118928) (lf 140203907735727)) (node (node (lf 5704458261) (lf 131955757547606) (lf 5704458261) (lf 5704458261)) (lf 1499191) (lf 1117012018962530456) (lf 141303956185305)) (node (lf 972865490711134344) (lf 69823216672815) (lf 15101321431) (lf 141304358904033)) (node (lf 125905692565637) (lf 126458200178887) (lf 131407277777095) (lf 3211583))) (node (node (node (lf 10268844169) (lf 123157382692916) (lf 10268844169) (lf 10268844169)) (lf 35737416605713) (lf 1744981) (lf 508967238281003056)) (node (node (lf 954846693886673028) (lf 136354877866086) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228358203) (lf 14967070875) (lf 17114816731)) (node (lf 414364153214566412) (lf 12819292335) (lf 53332622934096) (lf 9482770504547611443392)) (node (lf 127005875364007) (lf 7315497029) (lf 132506789404901) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 7449862223) (lf 13429734148748914294828)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 52232641372183) (lf 1007667)) (node (lf 14429659287) (lf 68723570860085) (lf 123709890978005) (lf 1153060608667254972)) (node (lf 6510092321) (lf 1153027620231151792) (lf 59930162520133) (lf 3211543))) (node (node (node (lf 13221798021) (lf 1179664) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 62127843434513) (lf 62129856897103)) (node (node (lf 12013756563) (lf 2080894) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 123709622509781) (lf 17114800375)) (node (lf 13745371906056) (lf 139101174472885) (lf 69825498701911) (lf 9445881521099734106302)) (node (lf 55528894341157) (lf 125358017388676) (lf 1044961022799544484) (lf 3309863))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 5839167571) (lf 131407143362735)) (node (node (lf 3556941829) (lf 125359358771296) (lf 3556941829) (lf 3556941829)) (lf 34088551858214) (lf 6376104027) (lf 136905708339416)) (node (lf 14698111123) (lf 106115691405495) (lf 140202699612375) (lf 141304224751841)) (node (lf 30239724199943) (lf 745549) (lf 131407143297191) (lf 3326271))) (node (node (node (lf 9887797121270329483268) (lf 136351522422836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11216124826914795126800) (lf 46734747664404) (lf 141303419363565)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 4228341787) (lf 53332555817045) (lf 2072701)) (node (lf 12819112087) (lf 1581121) (lf 123710025179297) (lf 3195139)) (node (lf 11208532105) (lf 14832771277) (lf 16175145191) (lf 3178833)))) (node (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 14966989007) (lf 132507057823949)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 51682885550102) (lf 67076786634802)) (node (lf 12282159251) (lf 68723839311925) (lf 139103322218709) (lf 69826438225983)) (node (lf 53330676293649) (lf 1153027620096835744) (lf 57731139018789) (lf 3326231))) (node (node (node (lf 2617319431) (lf 125353990062096) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 12396644407632502292496) (lf 69826438291535)) (node (node (lf 1677893651) (lf 126458065109076) (lf 1677893651) (lf 1677893651)) (lf 270245118056103956) (lf 123709622509721) (lf 17114783975)) (node (lf 119307280507029) (lf 1135012671898730668) (lf 12913153249393756520526) (lf 9408965512754617893054)) (node (lf 12148121765) (lf 56630687883271) (lf 61029942616135) (lf 3260715))) (node (node (node (lf 13745036271621) (lf 136349643374616) (lf 13745036271621) (lf 13745036271621)) (lf 16040452263) (lf 5839151123) (lf 1144046262788145326)) (node (node (lf 99516071190675) (lf 138553498501216) (lf 99516071190675) (lf 99516071190675)) (lf 100617327796375) (lf 8255168603) (lf 8389615707)) (node (lf 6241624091) (lf 12953575607) (lf 14967038159) (lf 141304224555201)) (node (lf 1324114369164197927) (lf 1794253) (lf 9076843046387410583718) (lf 3293509))) (node (node (node (lf 1216014783430656015) (lf 1490998) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 106114751783057) (lf 121510599237829) (lf 141303419347177)) (node (node (lf 47830433718279) (lf 139654889193596) (lf 47830433718279) (lf 47830433718279)) (lf 16845873339) (lf 6241869909) (lf 68727664902204)) (node (lf 855771900466610318) (lf 292768064666468384) (lf 9445746397716005191888) (lf 3293443)) (node (lf 15637815461) (lf 15906480325) (lf 16712016101) (lf 3162451)))) (node (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 16040714439) (lf 132507057627309)) (node (node (lf 5570224147) (lf 1736788) (lf 5570224147) (lf 5570224147)) (lf 12148170899) (lf 119311441649815) (lf 2023603)) (node (lf 14429642887) (lf 4094074925) (lf 1135030266232520916) (lf 69826371108926)) (node (lf 12953329809) (lf 55531042021381) (lf 468429893160960036) (lf 3195173))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 5704425491) (lf 139652204838996) (lf 5704425491) (lf 5704425491)) (lf 103366241173652) (lf 136903762026649) (lf 16577781943)) (node (lf 119307817394313) (lf 35738356211759) (lf 140202833862875) (lf 141304359002305)) (node (lf 15369412773) (lf 127008023109831) (lf 495453140528414790) (lf 3211569))) (node (node (node (lf 10268778631) (lf 105565196386356) (lf 10268778631) (lf 10268778631)) (lf 1450033) (lf 14295916691) (lf 62129856946225)) (node (node (lf 117108257235077) (lf 136354743648356) (lf 117108257235077) (lf 117108257235077)) (lf 1107989974220161174) (lf 16846135515) (lf 13946306041455445753914)) (node (lf 270233571573268492) (lf 17114341567) (lf 1843297) (lf 141303419248833)) (node (lf 15503581351) (lf 5436448837) (lf 62129454243941) (lf 3227975))) (node (node (node (lf 11745222791) (lf 125356540198966) (lf 11745222791) (lf 11745222791)) (lf 11879686289) (lf 990910679573217428) (lf 9445818464107210014928)) (node (lf 10256632912558071889926) (lf 12550824091) (lf 6510321749) (lf 139105067180221)) (node (lf 999903581619536014) (lf 141300197744829) (lf 9445746397715736690848) (lf 3178761)) (node (lf 1044931881714614408) (lf 8707854109071898083468) (lf 68727060930661) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23e61da852d0921 0x23ee44085e31105 0xb6e16d869f05c5 0x1c72171c29b05bd) (w 0x113c24948fd8daa 0x2406346846a91ff 0xd7410949038dea 0x1a3438e490586a6)) (q (w 0x24263a58580920f 0xa3c485c0cd0565 0x1ae42aa84a2921b 0x2446066812c921f) (w 0x1db4489c79d0369 0x21248ac0050ed6 0x1aa42e9491784b6 0x3e409649198d3e))) (q (q (w 0x2476316871a9237 0xb0c0df81b70c4d 0x247e355847507ee 0x248634e86a30e59) (w 0x11fc30a802d075d 0x1174371870708fa 0x249634782d09247 0xb42493c6950925)) (q (w 0x1b843834929851e 0x24b6227846c9257 0x43c497c6b9094d 0x24ce06e800c9263) (w 0x42c006493581ae 0x12aa49cc105126f 0xaca252c4a50d3a 0x1a5418a84ab818a)))) (q (q (q (w 0x1eb640e87ac9277 0x226a49ec7391255 0x51a49fc8d70346 0xd6c1094941833a) (w 0x66c0a3435b86a2 0x25162c285be9287 0x22ac4a3c4bf113d 0x228a4a5c8491293)) (q (w 0x253e455894d8982 0x1cfc38549519092 0x38423f49538dc2 0x1d1439c889a92ab) (w 0x23dc3a8889c92af 0x1854495495792ae 0x226c44e88971126 0x256e41287e692b3))) (q (q (w 0x254a4aec6e10e15 0xccc385495f865e 0x84a4b0c73d0dc2 0x12f444f496386da) (w 0x12dc45049659146 0x250c44849679146 0x1cc24b4c147033a 0x1a44248496b86be)) (q (w 0x23d439f889892db 0x22224abc95711e6 0xb6a4b7c35f06ae 0xdac16f497186d6) (w 0x1b0416f49738d76 0x22744b9887492eb 0x25e636a871892ef 0x12444bdc68d0e31))))) (q (q (q (q (w 0x25fe227846e92fb 0x1c224c0c6d50e35 0xa6c4b949838dc2 0x261e0db8212930b) (w 0x1b544c4c3410e39 0x26360f280509317 0xc0a4c7c73d12b9 0x178446749918dca)) (q (w 0x265613e82129327 0xb3a4cbc28f0569 0xe5a121c2470486 0x1c641a642478512) (w 0x22ba4ccc68f0522 0x2676456899b8e72 0x227c4cfc0e110c1 0x268e30a870e9343))) (q (q (w 0x1c223bcc7790f29 0x6fc15e47958d4a 0x1ee440187ea934b 0x84a4d3c20b07a6) (w 0x1acc36649a98c8e 0x22ac4d6c8a11357 0x26c60f082e0935f 0xafa4d9c6b50d99)) (q (w 0x324dac0db053e 0x10444be49b781b6 0xa241c7440d881a 0x25f619c82de8823) (w 0xe524dcc32f0e15 0x1eea4ddc19b06be 0x11fa3ddc20b0efa 0x1aec16f49bd88b6)))) (q (q (q (w 0x27060f082da937f 0xd7c0bf49c386ae 0x6dc482838e938b 0xa8c16f49c7865e) (w 0x272e0f080509393 0x24c24e6c6e50425 0x20843c849318ab2 0x273e316871e8f23)) (q (w 0x84a3cbc77d0f2d 0x12e445049d1844e 0x21424eac8ab13a7 0x17624ebc8550bca) (w 0xb6a4ecc1e30d7e 0xd8c10949db83b6 0x1abc39c86ca86c7 0x277e27e885893bb))) (q (q (w 0x8124f0c35705bd 0x151c25249e38512 0x279e36d871c93cb 0x27a634e86ab05c1) (w 0x5024f5c6e309d5 0x14642bb49ed8336 0x27c635d82e093df 0x82a4f9c69508dd)) (q (w 0x1abc36647b98f72 0x6742a6857e93eb 0x27e63af868693ef 0x27ee13e81b70409) (w 0x1a224fec2890729 0x280630e89ff8502 0x27160d1854d1389 0x32501c9070925)))))) (q (q (q (q (q (w 0x59a502c1130212 0x41c0064a078a0a 0x282e4448a098222 0x1be2506c3bf1141) (w 0x22ba507c5050646 0x38c4db4a118ab2 0x3250ac8611427 0x286606f8a1781b2)) (q (w 0xb3a50dc6d50df1 0xfdc3144a1d8682 0x139e273855c943f 0x28860bf8177083a) (w 0xaca375c6eb0d59 0x256c40c4a238d2a 0x2622512c63b07a6 0x28a650e8a278d1e))) (q (q (w 0x1b843964a2b8a5e 0x28be4108770945b 0x28c611682330409 0x1bb43564a338c52) (w 0xcac1998212946b 0x1451787e8946f 0x261c1604a2f87a6 0x28ee14782b09473)) (q (w 0x167251ec8210fd1 0xa6c1604a3f8d16 0x290e29784909483 0xde2522c29d0425) (w 0x18842d64a478682 0x292e37286ac9493 0xb3a526c693059d 0x1df43bd4a4f851e)))) (q (q (q (w 0x1df614f80b28ef7 0x16bc116867b143d 0x287e0df85ad040a 0x294623586910b35) (w 0xafc1b0822f0425 0x294e14d82e30582 0x1c7252ac2a10d59 0x84a52bc3390da6)) (q (w 0x113c2484a598542 0x297636a86f494b7 0x11b252fc341149d 0x298e27f8a6181a6) (w 0xf22532c1950ad1 0x17fc4414a67883a 0x187c1ed4a6990fe 0x187e3438681082a))) (q (q (w 0x1724535c6b10d95 0x1a1c116867e94db 0x126e24d872c94df 0x21e2538c4b10d91) (w 0x1ba41094a7383c6 0x14bc07c849694eb 0x29e630386f694ef 0x15aa53dca2b10ed)) (q (w 0x10a42b64a7d886a 0x2a062fe86f494ff 0x1dcc3dac7b50415 0x12541c0050ee2) (w 0x11b23b8c7730ee2 0x22a23b9c2b50d2a 0x1baa542c8a50bfe 0xc5c37c46eb88c2))))) (q (q (q (q (w 0x2a263dd881e950f 0x1dba545c0ef0259 0x18ec0028819104a 0x262438d80f50a62) (w 0xf9c37a481985aa 0x1c6c11f83789313 0x1b5423680cb1032 0x3c432c819509fa)) (q (w 0x734167869505aa 0x1c44377836f0eca 0x78c43b48198abe 0x2a3e0f1885c951b) (w 0x20662da88191519 0x79c548ca5905bd 0xb8c24f86ce9527 0xce41a0886110ee))) (q (q (w 0x17243588a871032 0x11c240cc4fd0daa 0xa6c15e4a95816a 0x2a6617e86ac952f) (w 0x84a54dc29f0019 0x20644244a9d83be 0xce438d481994da 0x2a7e12f865f071a)) (q (w 0x16aa550c0cd132d 0x2a0627e86d51502 0x13f443080cd08e1 0x2292540ca810732) (w 0x17fc37a4aa3873e 0x2a9e45288a9154b 0xa1c1c64aa98daa 0x13f43ad8aa89557)))) (q (q (q (w 0x17245408aa99116 0x29b442488190b9a 0x2ab61fb83ac9503 0x16b42d78aaf804a) (w 0x1724558c1bf143e 0x29b437784670b9a 0x1bbc5584a819502 0x6ac1cc85ae9563)) (q (w 0x2ad634782b29567 0x2ade5438317019a 0xc5c55cc28f0565 0x33444588771577) (w 0x1d144574abd90c2 0x2ac40f18abd157f 0x21242e685c91502 0x222a540ca6d08ce))) (q (q (w 0x1a3437a4ab18e8a 0x1a3c37a4abd88da 0x2af627e8abc9583 0x2b0e45488a50bfe) (w 0x22ba562c68b0b35 0xf4a561cac30e82 0xc9c10947e98fd2 0x2b0c40c8aa8958f)) (q (w 0x2a6a40cca8114da 0x2a0616282bf037a 0x28e635282f71471 0x11ac54dc68d0df1) (w 0x212406388189553 0x1b8424d86c89033 0x172435888af115a 0x11c224dc99d0b9e))))))) (q (q (q (q (q (q (w 0xac15f499d89fe 0x2b2611782be9587 0x6dc14f8a4b0425 0x21dc55088609497) (w 0x1ac40068a4b1543 0x78c0d585cd009e 0x6f45504a4b83be 0x1b3c24c81e31496)) (q (w 0x21242e486b10356 0x2a8606682b49497 0x1b2a565c74d0d95 0x1bf43564acd8ea2) (w 0x287443b46fd857a 0x1bf4146888b039a 0x2be05782a68dfb 0x21dc50e828f10c1))) (q (q (w 0x1b3c24c86fd1116 0x2b340f185cd039a 0x16237ec6b10b92 0x143b5876d0efe) (w 0x2b3e21a882e8eff 0x1bf2568c55107b5 0x1b2c40c849b1496 0x16b224dc5c90d62)) (q (w 0x1a3c38e46fd8c46 0x1db43b580049497 0x1db61ab838c8ed7 0x126e40c849b1159) (w 0x125240cc4ff08d9 0x2b43564ad381f2 0x2b5e182838c95ab 0x15a256cc4ff0ad1)))) (q (q (q (w 0x14bc52d4adb8312 0x2b7e077849695bb 0x15a2570c6d51549 0x13143674ae389fa) (w 0x119c2e4855f0d62 0x223c50e88cc95cb 0x2ba6293856895cf 0x11aa24dc49b15c9)) (q (w 0x297c43d4ae58732 0x21cc5158a8e95d7 0x2a3e05a812c9457 0xb4a576c6e10e5d) (w 0x126c44f4aef851e 0x223c575886495e3 0x11fa579c52f039a 0xf6a57ac0b509da))) (q (q (w 0x11fc1fa8af78a26 0x146c57b4af98902 0x34016847d15f7 0x116c2538af90146) (w 0x13c35883bf0962 0x78c293875115e6 0x2bcc514887695e7 0x2bc43a8888b039a)) (q (w 0x29b44cd8a6d03c6 0x77c51b8a809337 0x266c0278a131453 0x94006499b95e2) (w 0x814355829f0906 0x2a040db82290582 0x117c0064af39426 0x284c16086ad037a))))) (q (q (q (q (w 0xf642908af3148a 0x28e425883c907aa 0x1ac40ef8a810d9e 0x13c50985cd0b92) (w 0x125434a82d29427 0x157c4cd8a12948b 0x2bce1d585ae9427 0x227a57cc6950929)) (q (w 0x1cda24dc49b1426 0x3240994a1386d6 0x2bfe25886ce95fb 0x2bc657885c90d62) (w 0x29dc506804f0791 0x2bc61d9884915e2 0x21da580c4210791 0x1a3c37c4af195e2))) (q (q (w 0x2912582c2b31607 0xc5c2554b0781f2 0x212443b8b09851e 0x2afc445899b115a) (w 0xd5c510499b95e2 0x117c15186ac95e3 0x2c361b287369617 0x2182587ca750426)) (q (w 0x126e24d81e31336 0x29b24cdc1e310e9 0xc7437d449b8936 0x1ce4515885e9623) (w 0x73443888650ea2 0x172435886cf0972 0x24d45144a2b8936 0x28ac456849b009e)))) (q (q (q (w 0x28a62e486b10d96 0x1b3a058c0b108c9 0x12e43674a2b897e 0x126c2e486b11627) (w 0x2bac0e68a7a962b 0x2c540f18a29039a 0x1b2c3a8888a94f7 0x29ee2e486b114f6)) (q (w 0x22fc575c44f14c5 0x126c2e486b11456 0x1b2c39c88cd1452 0x17243588b1514f6) (w 0x19449c4a29915a 0x23c253dc1430292 0xaca58bc89d0eb6 0x2c6e1918b1981a6))) (q (q (w 0x1ab258ec0a502f1 0xbec05786ed0162 0x2b9a058ca2102f2 0xf6421080b10336) (w 0x12e443d83c9051e 0x1bbc2af804f039a 0x299c36784670552 0x18ea376c04f1626)) (q (w 0x78c3764a219512 0x17241d986b115ba 0x1bb6514849b0b9a 0x60c0c78af11119) (w 0xf2421085050ad2 0x1ac451586cf0972 0x126c2af85c9009e 0x297c4464ae79452)))))) (q (q (q (q (q (w 0xf6421080b10336 0x1b3c43c84b90792 0x157c02781cd1456 0x2c4c1e440b18552) (w 0x2b9c058841d009e 0x126c2e685c90d62 0x2c63768a290dde 0x28aa573c45b094d)) (q (w 0x2bc624d85c90d62 0x14bc5788b131161 0x172435886ed0162 0xa9c51a40b18936) (w 0xc0417f86ac8ddb 0x5f417c8a988603 0x41423286ed0602 0xf241ec8421021a))) (q (q (w 0x2bc436784b90272 0x17342e4804f0d62 0xaa451486ef0936 0x128453341398162) (w 0x2c60588139009e 0x4e630383210ded 0x22241478b1b117d 0x1ac40588a2b03c6)) (q (w 0x2c6514849b0b92 0xbe61e9895b0ffd 0x8ac58744a18a76 0x19c049808d049a) (w 0x14ee3748b0c8457 0x8aa376c0650019 0x107420a84210332 0x2c42e7804f0792)))) (q (q (q (w 0xdda115c6b10936 0x10d42b6495b84d6 0x28a427e882f146b 0x9ac4164a999152) (w 0x63c1158a9895e3 0x1d1444580b10e82 0x28ac446422b8162 0x1d1424d85c90d62)) (q (w 0x2c0254cc22b0162 0x1a342484b01809e 0x2c3e135837a961b 0x291258fc1991062) (w 0xce458f817f01de 0x28ac45c818f149e 0x2c0418b83b3039a 0x1d0424d85c90d62))) (q (q (w 0x28a454c822b0162 0x1ac45158a728163 0x8ac058849b0b92 0x2c451588b08163) (w 0x8ac24d85c90d62 0x1ac4589804f14ce 0x54a058c49b0b92 0x8ae0bf817d020a)) (q (w 0x19c10282310115 0x28d4415819904fe 0x149c29d82131602 0x21b40ef818f15c6) (w 0xecc56e88730e82 0x218c51484fd0b9e 0x1ac42e4849b1456 0x8c60588b1510ca))))) (q (q (q (q (w 0x217c3a28a4310e5 0x2194431844f0462 0x28ac58a80b10766 0x2c635885c90936) (w 0x8c6027837f1501 0x414232830102a5 0x66c118817d02fe 0x157c32c87650463)) (q (w 0xf6449a8a2b0dde 0x13c1e48421083a 0xc045218b168603 0x8c2180c3b3089e) (w 0x2b1a118c04f126a 0x8c4447482b865a 0xf6451585cd0602 0x2c41e48421083a))) (q (q (w 0x2c5424d86b10b92 0xcda118ca29009e 0xa7c3764301845e 0x218e16082050b9b) (w 0x2a02118cab10461 0x8aa533c04f126a 0x299c193838906fe 0xf645158231111a)) (q (w 0x2c41e48421083a 0x2c5424d86b10b92 0x28ac44f422b809e 0x1ac42e4849b0463) (w 0x29ce4e986ce94cf 0x1d045398add115d 0x8bc114886294e7 0x1d9439b82f30426)))) (q (q (q (w 0x299c0ef8a3914e6 0x1074115836f1502 0x2c5405889350792 0x172402783b30d62) (w 0x1bbc24d855f0b9e 0x6342b440b19452 0x29b2117c5050457 0x130436840b18162)) (q (w 0x172626086ce8937 0xdea431c45b0901 0xb7a514c31d030e 0x142c37c4a67821a) (w 0x29ce285892c94db 0x1a442df4a8181a6 0x9dc4154a99892a 0x29ca558c3950722))) (q (q (w 0xa0c4824ac7818e 0x26aa580c391072e 0x89c15e49ab896a 0x2c5611687090d4a) (w 0x1c6258bc07b0125 0x142c2364b1f8c5a 0x2c8e25d86cc9643 0x17b4592c7590d95)) (q (w 0x1d744d54b278d62 0x2ca62a184a29357 0x2b0e14d8ac3152d 0x1b0408d84630951) (w 0x2cb608d800c9657 0x2cbe1cb82270589 0x15be256856f0951 0x1702598c54d0e61)))))))) (q (q (q (q (q (q (q (w 0x1b545364b338b0a 0x25de077897694db 0x2cd6026804f05c1 0x195a59bc1ab0589) (w 0x18e44d34b39883e 0x1a442e14b3b8c6e 0x2cfe2c485d2967b 0x2cca5a0c045028d)) (q (w 0x8c1604b438c5a 0xe525a2c0dd0292 0x1a2c2df4b4784f2 0x2d2e21d857e9693) (w 0x15fa5a6c5470afd 0x1bda5a7c43b0a86 0xecc2ed4b518bfe 0x50a5aac62b16a7))) (q (q (w 0xc025abc1470042 0xc0616082bf05e6 0xd6c5acc24d0729 0xd6a5adc32d1056) (w 0x2d761c883970506 0xd6c13b807b04b9 0x2d74196882b16b6 0xd54142821296b7)) (q (w 0x2d7e1c88397069e 0x84a59ecb3d0929 0xd6416e4b61869e 0x12bc5734b638d76) (w 0x2d9e30a870896cb 0x175a4e8c24f13a1 0xa744e84b69808e 0x2dae1cb82bf058a)))) (q (q (q (w 0x168a5b6c0e10901 0x1aa415e4b6f966e 0x2dce35482c096e3 0x125bac45b16d9) (w 0x9e4415477b8ef6 0x2de60f482e096ef 0xe5c1ca83551055 0xd8e1b4836296f7)) (q (w 0x1bea5bec211066d 0x7241604b7f8a16 0x2e0e12b82dc9703 0x1aec37083690e5e) (w 0xb8c12982e0970b 0x1b941098b878536 0x1afc1714b898d32 0x2b2656482c09717))) (q (q (w 0xb6a5c6c545125d 0x199a5c7c1cd0672 0xc1459b4b918c5a 0x2e4e19c82dc966f) (w 0x170a5cac36305c5 0x2e1c5294b978b0a 0x2e5635d8b9494a7 0xb8a5ccc30514d9)) (q (w 0x28da5cdc3590d76 0x1cba5cec29b170a 0x2a43564b9f94ea 0x68c1ad83949743) (w 0x2c00380e69747 0x2e9e02582dc974b 0x29d25d4c51708fd 0xca41094bab84a2))))) (q (q (q (q (w 0x34c5904bad8662 0x2ec62c485d0975f 0xb6a5d9c0250901 0x191c53a4bb586ae) (w 0x23a25dbc7350e62 0xc744564bb9863a 0xf4c51e87d49777 0x181451ec3a30fab)) (q (w 0x4344b94bbd8bfe 0x2ddc5af4bbf8536 0xa141cb4b7b96f6 0xd943984bc1865a) (w 0xe425e1ca750426 0x1cd25b5c32f16d6 0x245a399c7330d32 0x1ad41714735884a))) (q (q (w 0x29c63598a70922f 0x1b2a057c2ff015d 0x1acc57f42ff8d6a 0x2dd62598b7495ff) (w 0x270a5e2c69f057d 0x1ad453349c3823a 0x2c561998b1494cf 0x25da549c6bf1525)) (q (w 0x67c5ae497781f2 0x2d0e2ef8b4296bb 0x2d6a206c5350819 0xa3c4cc4b5b833e) (w 0x1dde3bb80049333 0x123b7c76f0009 0x1ec410540058eea 0x1ec63d9820a8eeb)))) (q (q (q (w 0xa62105c7b70415 0x1f1414c47b38f86 0x1ede3f283d28533 0xf4a3e1c7e707a5) (w 0x1fb41e947c58fd6 0x1f963fd845887a7 0x11623f3c7f908b1 0x1fdc22c47eb8ffa)) (q (w 0x1fb6406858688b3 0x161a3fbc8090b0d 0x201c2c347f99016 0x1b7e41386de8b0f) (w 0x1e323c5c8230f15 0x208c3d3478d9046 0x1f6e41187da8f4f 0x1dd23fdc823102d))) (q (q (w 0x208c3db47759046 0x116641184588f6f 0x1e7a2c3c8230b0d 0x20943b7479f904a) (w 0x1ec641287b08edf 0x1fda3e1c8250f85 0x20843c147f7904a 0x1e8641087a08f07)) (q (w 0x1f7a3d5c8210f55 0x20843d947df9042 0x1640e80048f67 0x1e22105c81d0415) (w 0x200c3eb47899006 0x1f8640187e08faf 0x20023f9c8030fe5 0x200c3bb47fd9006)))))) (q (q (q (q (q (w 0x1f1640187c48eef 0x1f3a3f2c8030fc9 0x1f443d247cf8fa2 0x1e6e3e8879a8f4b) (w 0xb6a3c2c7d10f09 0xf5c49147d19526 0x200e2fb8a1e9003 0x16c2403c6930569)) (q (w 0x2a0a404c6fb0bfa 0x175a405c2930522 0x205e0f1880d8d7e 0x19fa40ec30105b9) (w 0x1c2a410c617087e 0x20963138823846a 0x1ba45648337057d 0xa7c16048278d4a))) (q (q (w 0xd8c4df4923837e 0x2a4e18a837a943f 0x167c10e83e7134d 0x18fc3404bc78b3a) (w 0x9ac1bc4bc98bde 0x2f360de82c09797 0x17944344bcf8536 0x17944414bd190da)) (q (w 0x17944524bd390fe 0x23842f288ee97ab 0x22d42f288b897af 0x17842f288e497b3) (w 0x2f760f0800c97b7 0x15da412c8250e0d 0xfdc4124bdf8876 0x145c49586e108fa)))) (q (q (q (w 0x18fc2f7891897c3 0x18fc0f185d297c7 0x2eae1148baa97cb 0xe443988be78e66) (w 0x1ae42ac835f072a 0x9dc1418b6097d3 0xe525b0c3970722 0x2eb413b8beb86aa)) (q (w 0xe642414bed96c2 0x2fc601582bc97df 0x1bd25f9c7d30741 0x28ba5fac59d0d16) (w 0x189a5fbc45308a2 0xaf45fcc3fb0466 0x1a6434f87090e16 0x27ce4f982b297f7))) (q (q (w 0x1c3c385822d1399 0x1acc25886cc939b 0x2ffe370873097fb 0x9de14182770425) (w 0x279a141c0f10ee1 0x10c41e949e78a56 0x18043324c018856 0x118c08c80b29807)) (q (w 0x301e0028792980b 0x30263e288130c25 0x3c4605c29705a1 0xa6c09089e0981b) (w 0x14ac2b449e18d82 0x2ffa608c4ef181f 0x153c1ed4c138d72 0x305e34a82d0982b))))) (q (q (q (q (w 0x1c2a60cc58f0d2d 0xd7c6094c1b8dca 0x303a60ec73f0ab2 0xc641bd4c0f89e6) (w 0x30861fd870a983f 0x2b42611c0e308fd 0x2dc3bb45578aae 0x161431685be95a3)) (q (w 0x309e34782ce984b 0x1992614c73f17fd 0x10c42b64c2b8bfa 0x30be2078664985b) (w 0x15b2141c0f50505 0x1b545a84c3189fa 0x17fc27e8bf49867 0xd2c10587ca986b))) (q (q (w 0xe4a61bc2e70697 0x1b6437c4c398672 0x1cda61ec3111877 0x47c0064c3f8d72) (w 0x48c5964c418232 0x8f411f871a965b 0x8f411f871e9887 0x311e39f8982988b)) (q (w 0x8743db880f0c21 0x8ec6138c429893 0x1edc3f74c27847a 0x87430847ef8872) (w 0xe843bd87d88c23 0xa6c15f4c4b8036 0x313e39d8a2c989b 0x304a628c36b17fd)))) (q (q (q (w 0xcb45db4c538e76 0x31563a48359071e 0x315e11e823b05a9 0x1bea62cc5850d2d) (w 0xe6c5284c5b8432 0xc2c61d4c5d8c16 0x317e2ac889c9877 0x2cca630c03d0b85)) (q (w 0x1672631c23f0476 0xe6c5fb4c658b0a 0x16fa633c46d08e2 0x3132634c409081e) (w 0xec6304c6b865e 0x31b63b887c098c3 0x23da637c3df0741 0x18fc3434c718ab2))) (q (q (w 0x31d62c2859a98e7 0xe3a63bc32f152d 0x1d544414c7986b2 0x168a63dc88710ea) (w 0x1dc263ec3e507d2 0x1c6a63fc7e9016e 0x1a943854c818692 0x32161978c838586)) (q (w 0x1844643c7bb1029 0xcf436e871c8c23 0x1cec39f88969913 0x22743aa88f09917) (w 0x1d2447b4c8d9916 0x323664688ef1136 0x3182647c63f0e65 0x116c2414c918b0a))))))) (q (q (q (q (q (q (w 0x15ac20387189927 0xcf41ba4c958a62 0x326656286f6992f 0x27e05d809f08d9) (w 0x316a64dc3e707a5 0x18fc3b44c5b843a 0x1c7264ec7310e6e 0x4841724c9f8672)) (q (w 0x328e29384a49943 0x129a652c1ab0b45 0xf8c5284ca78d56 0xecc6514a5187be) (w 0x23dc638896a9947 0x32a636e871a92d7 0x32ae24083f50a41 0x260a656c6451459))) (q (q (w 0x2572657c3330c3a 0xf8c481495d8e76 0x204c3074cb187be 0xc6c5414cb38f8a) (w 0x325e1858c96996b 0x174a65bc34306f1 0x32ba65cc64303ce 0xa145db4cbb8e76)) (q (w 0x1d2435d835918aa 0x32f63e5834c98ab 0x1cc265fc6a10e6d 0x1cec6578cc186c6) (w 0x116c2564cc38dc2 0x331e64489a6998b 0xb42664c45108d5 0x24145db4a27944e)))) (q (q (q (w 0x24145cf4ccb8e92 0x2e7e3a4828504f2 0xeba666c3b30949 0x333e23f848107ea) (w 0x1bd2668c00901b6 0x2f0a669c46b0b2a 0x32bc6098a2d04b2 0x28dc30e870899ab)) (q (w 0xdb45db4cd78426 0x336e18e86f899b3 0x14ac3e24cdd8a0a 0x14ac3f44cdf8a62) (w 0x12c423f4ce18a62 0x4844b94ce388b6 0x339e39c898299cb 0x15a2674c63d0ccd))) (q (q (w 0x9644154ceb89da 0x67c5ae8b5b1562 0x33b6219856c96b7 0x84a677c5050ad1) (w 0x241213cc28504f2 0x1a941604285995e 0x2d6e5ad882e995f 0x1bd2678c3df0b35)) (q (w 0xd045134cf38dae 0x2fc65f882be944f 0x28b467ac2590ca9 0x30846734c139826) (w 0x33e6231800c99ef 0x33ee30d851b1255 0x33f6323836d0e5d 0x33fe35787410d91))))) (q (q (q (q (w 0x84a680cc6306f1 0x14ec681c28104ea 0xfdc1d74d058d06 0x31a6634856a9a0f) (w 0xeea682c63f1a09 0x1f5c4094d09807e 0x6c685c60f0746 0x7fa686c46d044a)) (q (w 0x7441674d0f83d6 0x74c1694d11867e 0x1ee43da87770506 0x101c20185be9a27) (w 0x3412634cc691a2b 0xa3434b4d058bde 0x3466133837a9a2f 0x1bea68dc1db05b9))) (q (q (w 0x153c2514d1d8bfa 0x348608c800c9a3f 0x2f92691c2230365 0x32c2384be58bde) (w 0x18ac2e04d25873e 0x1be4369868b0e6e 0x34a618b86f69a4f 0x171c695c41f0795)) (q (w 0x34b628783da8b8f 0x34c623e8d2f8a2a 0x34ce35984b90d99 0x147e29283d70a3d) (w 0x3fa292c18919dd 0x1d23c9c0050f26 0x7e0488093003e 0x25e203ac18f15b1)))) (q (q (q (w 0x195439740918c5a 0x34de3a786cc9a6b 0x199a69cc74313e9 0xcb45974d3b8bfe) (w 0x2daa597c74b120a 0x1aec5764d3d8eae 0x35063a987069a7f 0x1c1a6a1c5170909)) (q (w 0x9e45f54d458c2a 0x2d7e5af8329175a 0x2e7a5bcc6bf16f1 0xf2a5cfc6b70c7e) (w 0x129c2548543008e 0x2da60228b689a8f 0x27d26a4c4c11a71 0x1140a249f58e8a))) (q (q (w 0x17fc37d4d4b85c2 0x4542534d4d862e 0xe3c3398c469a9f 0x35465768647175a) (w 0x2d7a6a9c73f15d9 0x1840a44b5f8eaa 0x355e3a886cc9aab 0x3566253841d0795)) (q (w 0x356e35984630952 0x16c0cc810b028d 0x357e48283909abb 0x10c0a44d619782) (w 0x1b546694d638286 0x35965b985ae99a7 0x359e3b587d30745 0x1c326b4c7350e6d)))))) (q (q (q (q (q (w 0x1b744d34d6b8c46 0x1c7c38e840b0c6a 0x1a946b44d6d8922 0x18640e285ac9ad3) (w 0x174405885d29adf 0x35c62c485ac8163 0x35ce3a085f30d95 0x12a25c1c2591705)) (q (w 0x2e9c48b4d7588b6 0x35426bbc29b0d6a 0x1d445fe4d51850a 0x103620684129af3) (w 0x2ffa209c3d50a39 0x2e0c53a4d7b8d5e 0x35f61b187330e62 0x6026bfc7450e61))) (q (q (w 0x145c3874d8182a6 0x2fb60d48bec9b07 0x36162c285df0b39 0x361e27885290ad1) (w 0x316e18d8c5b06f5 0x362626784d508d9 0x11fa6c5c5890d59 0x15b26c6c47d005a)) (q (w 0x3140964d8f8312 0x4b26c9c1891b23 0x31c48d4d95832a 0x3666063899c9b2f) (w 0x366e285831d1435 0x26e26cec52f00e9 0x191c3994d9f8ea2 0x368e12d817e9b43)))) (q (q (q (w 0x12f44aa4da58e66 0x369e0df82c492ab 0x1adc6d4c63f0e59 0x116c25989309b57) (w 0x36b621485789263 0x1cca682c6b71a09 0x106c0bf4daf8a92 0x36c635e84a88837)) (q (w 0x1d246d9c2891375 0x36de0cd81429b6b 0x120a6dcc19b0291 0x156c3994dbb8756) (w 0xcc43844dbd8c8a 0x6d26dfc6230dc2 0x1b8467e4dc18f42 0x37160cd83909b87))) (q (q (w 0x371e253841d0951 0x372635984b1094d 0x5026e5c36d02fd 0x35ea6e6c19900ce) (w 0xfd42404d7b8e72 0x32ac23f4dcf88fe 0x37461df890e9957 0x1b426e9c31706e9)) (q (w 0x129a6eac4c10eba 0x189a6ebc4a3009a 0xf042524dd987ee 0x116c2588dd69bb7) (w 0xc5c4864ddd8d66 0x378608f84ac9bbf 0x1acc25a87590d91 0x379630a85ac9bc7))))) (q (q (q (q (w 0x33d63968cf50e61 0x14bc4c54de78d5e 0x37ae02f82029bd3 0x29f26f6c3150565) (w 0xf042564def8326 0x37c61ad838c8783 0x375a6f9c3230565 0x15ea6fac6990d46)) (q (w 0xdd26fbc757034e 0x42c0a04df9830e 0x37ce1478df29bf7 0x1a226fec62d1301) (w 0x6fc1604dff8512 0xa7c23180b29c03 0xdea059c10901ae 0x93c3424e038316))) (q (q (w 0x376e0898dda9c0b 0x27aa703c5890b5d 0x1d5c4dc49eb8a7a 0x382e1a083729c13) (w 0x383629f86e709d5 0x383e20b84190e65 0xfc423e86a30e0d 0x6742bf4e1187da)) (q (w 0x38560d3857e9c27 0x29e270bc19d0b01 0xd041684a798636 0x386e07c8e19851e) (w 0x375a70ec2350c51 0x17c43674e1f88c2 0x1c0401682c49c43 0x16bc2d68a49075a)))) (q (q (q (w 0x1a02711c1bf15fe 0xa3c2554e258832 0x370e39d8dc29c4f 0x16ca66ac73b19a9) (w 0x19243404e298356 0x38b60c783749c57 0x11aa717c3cb0945 0x12cc4de4e3189fa)) (q (w 0x43c0a249bd81c2 0x11842a884a69c67 0x38d623084a68aa3 0xdd271bc2a305c1) (w 0x78c1004e39862a 0x352e0888d4a9c77 0x1c1a71ec7531345 0x38fe37086150e76))) (q (q (w 0x1b32509c6bb1425 0xd6416d4e418e72 0x391628b847c9c87 0x391e28b873d1255) (w 0xb02724c1e305c1 0x6740a14e4b81c2 0x9401681449c9b 0x394635a8a2a9c9f)) (q (w 0xaca573c6c115cd 0x17b45654e53851a 0x6fc06b82c09cab 0x32b62a48cac9caf) (w 0x290272cc14d0605 0x11ec2d74e5b837e 0x397e49382d29cbb 0x129425383c519f1))))))))) (q (q (q (q (q (q (q (q (w 0x1e44c64cf98d7a 0x94432b498d878a 0x6fc14e82bc9cc3 0x399613889949cc7) (w 0x399e0ef82750405 0x1252734c6bf05b9 0x1adc2e84e6b889e 0xfa426783d29cdb)) (q (w 0x295635f8a549cdf 0x39c631f86b70bb1 0x39ce1a28347134d 0x16fc2e1824503a9) (w 0x39de2c488169ceb 0x2fa63a581a317d1 0x39e606080d50ef5 0x1df273dc4fd1551))) (q (q (w 0x2c723bec45f01b6 0x11844f54b1d8146 0xbec0a949eb8a22 0x34fe1b18d3e9cfb) (w 0x1c1c11a82f30425 0x43416d4e7f8e16 0xac01081fa9d03 0x202e40582b29d07)) (q (w 0x347e35c84611a3d 0x283a0bcce7d02f1 0xc8437c4e7d8daa 0x3a1e26181429d0b) (w 0xa3c149801d0f25 0x3a2623482b30572 0x3a2e08a84b70949 0x1ed273bc5eb1ced)))) (q (q (q (w 0x88c37d4dc19b82 0x96c21286549d1b 0xc8474682b084b7 0xb4c01f84949d1b) (w 0x100c1de4e8f81fa 0xd042978a029d23 0x2d40cc81409d27 0x2e8617e8ba09d2b)) (q (w 0x346a74bc2291d05 0x12fc5b64e9986aa 0x3a760718bcc9d37 0x31ba4d8c1231361) (w 0xc741ba47d58faa 0x124a74fc18718df 0x3a8e39b8ea18a4e 0x206a59fc1e7167d))) (q (q (w 0x25ec249481b8fbe 0x3a9635582c092f7 0x3a9e28c86270e11 0x2bb2754c1c50df9) (w 0x1c32755c63f0d6e 0xdec27685fd060a 0x10d40cb856d0cd6 0x1744c64ead84d6)) (q (w 0x1ab42e584ac931b 0x17e43a086ca8b97 0x1cdc35184ac9d5f 0x3ace25a8d389d63) (w 0x3ad635787430d95 0x28ae515869f1c95 0x3ade36a852f0e31 0x24b275cc7450d95))))) (q (q (q (q (w 0x66c6f84ebb89fa 0x3af61938e629be3 0x2d1a75fc1850265 0x35845e0882b120a) (w 0x27f61ac89fc968f 0x35862e9841f0791 0x444760c05f0281 0x3b162f782029d87)) (q (w 0xb72763c62b0cc9 0x1ad43674ec98542 0x30b627d8c2c9d97 0x3b3602c87851801) (w 0x2eb2767c4c51d95 0x9cc58b4ed18c8e 0x3b4e20b8580962f 0x290a76ac52f14c9))) (q (q (w 0x3b5e64a84030d1a 0x15aa59fc6bf167d 0xd646a94ed98852 0x2d544bd4edb8d76) (w 0xb7407786a9092e 0x2d5629786bf05b6 0x3b763a085ed0d95 0x1a2276fc0650291)) (q (w 0x2ea2770c61b087e 0x3722771c45b095e 0x1cfc6df4dc988b6 0x3aae39d8eaa9b7f) (w 0x3ae2720c6af1c81 0x1adc76e4eb98d5e 0x2e5e2f08b969dbb 0x3242772c5e11665)))) (q (q (q (w 0x1ac40584c918bc2 0x2f9635b8be48163 0x35fa708c3ef1c21 0x1b044d84d7f8d5e) (w 0x263608f898c9363 0x2002733c5ef1ccd 0x177c61248018a26 0x209e3708826984b)) (q (w 0x356a632c5e118c9 0x1b8467b4d5b8016 0x2566646895899ef 0x2f824e3c73f138d) (w 0x1aec6614be18e7a 0x304e35c8c129987 0xa125a3c749168d 0x1d5c5f642858e92))) (q (q (w 0x35f635d8d7c97db 0x388a2e5c6bd0b95 0x1adc64e4e238bee 0x35463a48d50993b) (w 0x112622583d50891 0x3a6074800901d9 0x3b62ea869b0bb1 0x395a225c6af1ae5)) (q (w 0x117c66845d5853e 0x334639c8cf68bb3 0x294262ec50718b9 0x141c6584a5187c2) (w 0x335635c8cd49963 0x33de41b85e11071 0xf4a6b9c1b718ed 0x2b4272bc4ef09f6)))))) (q (q (q (q (q (w 0x6c415a4ad18186 0x3ba639e8a2c9dcf 0x2f0a775c4ed08d9 0x17e45654eed9b86) (w 0x3bc62c586ac9ddf 0x1c3a3f9c7f31025 0x17e417f481387ee 0x3bd6263857a9de7)) (q (w 0x2822628c6bb18a1 0x31b41374ef781ba 0x8f452685c098db 0x16a41d74a4d847e) (w 0x322d4cdcf005e 0x3e40974ef980be 0x1b8435d86ac9df7 0x1874199870e9dfb))) (q (q (w 0x144428c83da9dff 0x221c5df88f69e03 0x124a781c87110b2 0x1c0754f0581e6) (w 0xed45174f078016 0x23fc24880f31e13 0x1f0c3ff85389e17 0x141c4c4846a9e1b)) (q (w 0x1be400d8cb49e1f 0x355265ac46d08d6 0x35c0a14d5581ba 0x69c0a44f118212) (w 0x39941ca4f13897a 0x3c5e2828a1a9e2b 0xf6a78cc8af115a 0x1cdc78dc55b0aa6)))) (q (q (q (w 0x3c6619783051e32 0x399478ec25703f5 0xe9c78c4f1f9056 0x3c7c352869f0062) (w 0xcb474e835b053a 0x5f278cc1bd058a 0x1374270882b04aa 0xa424183fd0a42)) (q (w 0x3c541c381fb1e32 0x3a741ad829d0d56 0x6f4162832d065e 0x38403288a30336) (w 0x956290848282fb 0x22a21fec5050df5 0x41400644e197aa 0x3c7e0be89389e33))) (q (q (w 0x1754006805f13d9 0x3c8678f817d01c2 0xe140fd81dd1055 0xa7c006805f0282) (w 0x3c8e0be80e10582 0x3c9678f80e113d9 0x1ab212ac3af04a9 0x1bea390c7230e42)) (q (w 0xc144568723950a 0x15746d14f27865e 0x3c9c2aec7490d06 0xe5427683fb07de) (w 0x14144564da387aa 0xfdc1f6855d1e4e 0x9541ea8da30906 0x1df40a7835b072a))))) (q (q (q (q (w 0x7e402f800d08be 0x20ac7328f25027e 0xc9c78f8f211e46 0x5f4070832d065e) (w 0x193439b414f8966 0x6dc1388df084ab 0x84c070814f058a 0xb140db82bf053a)) (q (w 0x7ea0a7c0e1029e 0x28fc5a8455d83ba 0x53e0a788a28efb 0x3251fc1f91b71) (w 0x5226d1c17d1bd6 0x368a1c2c38503ea 0x53c1c281bf0bb2 0x1574109438581c2))) (q (q (w 0xa7c006805f1cca 0xb14160832d064e 0x36e22aec17d01c2 0x15740a780e103de) (w 0x340cd8d6283df 0x5f407082bf053e 0x28fc1c2417d829e 0x53c2ae81ef02fa)) (q (w 0x10d4454414f81c2 0x7be769857a82fb 0xe1626884d50acd 0x157611d82450cd1) (w 0x2d8a51fc35f1661 0x8746044da383c6 0x1f9a6dcc6650cd2 0x64468c44d589aa)))) (q (q (q (w 0xb3c01d81008fcf 0x248c2ec410185a2 0x13c2524d1981b6 0x11c2524deb8096) (w 0x14cc38c4ed38086 0x249438d4f1f8db6 0x3c8e3f183bc9e43 0x269a792c39d08dd)) (q (w 0x242a793c5330a6a 0x1cf46284f298522 0x15ac1f085689e57 0x1acc3a686c89e5b) (w 0x3cbe18b8a1a8d93 0x22e2798c5f71d95 0x3bca799c855097e 0x1ebc0ec4f358e9a))) (q (q (w 0x17844404f378eee 0x1ebc0ea4f3990fe 0x99c4d34f3b8eee 0x15ac7968f3d8fde) (w 0x216435a8aca9e7f 0x17e44544f41908a 0x3d1648c82e09e87 0x16240f185eb0ba5)) (q (w 0x3d2673c83d29e8f 0xb847a5c1db0425 0x3d3634c86a50dca 0x22227a7c7770f45) (w 0x3d4617f86cb0d5e 0x3d4e3da87ab03a9 0x34da7aac5350e3d 0x14bc38f4f57896a))))))) (q (q (q (q (q (q (w 0x3d6e02f81469eb3 0x33ba7aeca09001a 0x108c1ed4f5f831e 0xa142084f6189ba) (w 0xf6a142c32f0e7e 0x354c5ff864b09ba 0x257c1fd873f0d6e 0x2ffa7b1c32f188e)) (q (w 0xfec39f8d531ec2 0x3d861978c4712be 0x11ac47c84311479 0x3442c681830ada) (w 0x94449686270726 0x214c42a8655041a 0x212c22783db099a 0xf6c2888513109e))) (q (q (w 0x23e61fd84ed065e 0x3d9616986930b81 0x189c7b3cebd0425 0x23e4328838f045a) (w 0xcbc62383fb0e7e 0xa144af86b9109a 0xf6a47ccf631ec2 0x23e439984dd0ab6)) (q (w 0x311c4af83fb0e7e 0x293a47cc35f065e 0x129a7b0c1d1068e 0x3d8e23186c10236) (w 0x354a409c3f51025 0x8c0fe4ed19da2 0x1a943834f698406 0x3db654e80ec9ed7)))) (q (q (q (w 0x1292573c11515cd 0x24527b7ccf90796 0x3dc615882b30032 0x18cc38c84050cc9) (w 0x83410883349ee7 0x5410b880a9eeb 0x4b409982b901ee 0x7941e285d69eef)) (q (w 0x1fa27bdc6bd1ef3 0x29627bec52d0a52 0xb6c16f8a5983b6 0x296450f4f7f8d6a) (w 0x34c5824f8185b6 0x3745c04f838a16 0x3e1e1b187369f0b 0x39227c4c3151631))) (q (q (w 0x38c2414e498d7e 0xa3c07c82d09f17 0x3e3e35f8f469f1b 0x265a7c8c0470791) (w 0x179c2e94f93816a 0x3e5e2f585ac9f2b 0x3e662e9804f0ba1 0x3e6e3f487df0779)) (q (w 0x2fc26f0c3c51bc1 0x4541704f9d8d3e 0x34ee3168d3a9f3f 0x269a666cccd0b89) (w 0x37c7894fa18c0e 0x3e961d980ec9f47 0x3c8a7d3c0f91cbd 0xecc56f4f238ef6))))) (q (q (q (q (w 0x1a545694adf85ca 0x115c34b4fa985a6 0x3eb607d84929f57 0x15b26a9c6b71aa5) (w 0x4441e44faf89da 0x2d060258b409f63 0x3ece08480d90289 0x3ed629780f9144d)) (q (w 0xb3a7dbc405145d 0x305c5694fb99496 0x116c6c64fbb81f2 0x27a42534fbd8a2e) (w 0x3f0608689409f7f 0x16727e1c29b05b9 0xb6a7e2c21f044a 0x177c69d4fc78242))) (q (q (w 0x3f2627e8ab69a77 0x2cf61db80fd1679 0x1bd27e5c19506f1 0xb6a7e6c6d709ea) (w 0x27a42564fcf822a 0x1a7c15e4fd18242 0x3f5602783ca9fa7 0x1bda7ebc631134d)) (q (w 0xd046fe4fd98daa 0x3f760d582b89fb7 0x159a7efc3571f8d 0x18044d34fe18a5e) (w 0x2d5c67c4fe38c06 0xf2a7f2c19d021e 0x2e46894fe78092 0x3fae1ab83949fd3)))) (q (q (q (w 0x3b9a7f6c2830f69 0x348c2cd4fef8192 0xa441584ff18b3e 0x14c431b87189fe7) (w 0x3fde27a8cc89feb 0x19aa7fcc0cd13e5 0xb727fdc60114a2 0x133c37a4ffd839a)) (q (w 0x49c4964fff8dae 0x13c4600500191fe 0x1dea801c5690ad6 0x1bda802c0f301ee) (w 0xac2803c6d9061e 0x8644d350098b32 0xc6c1348372a017 0x19a410e8664a01b))) (q (q (w 0x40461cc897ea01f 0x1dea809c1951ba5 0x4cc07980f7002e 0xe401b8fa8a02b) (w 0x1ec43d4501781f2 0x406e19c8374a033 0x199280ec7e700b1 0xf8630286f507c2)) (q (w 0x2d9280fc5ff0cc9 0x40640ec50218242 0x40863609020a033 0x408e1a1833d0f71) (w 0x2d263168b491239 0x3c3a812cc911cd5 0x102c1e94f0f889e 0x40a60e682d4a04f)))))) (q (q (q (q (q (w 0x1702815c74b1375 0x18b458f902d8d16 0x40c627889a6a05f 0x51a676c50119d9) (w 0x74c59e50338986 0x90412485c0967b 0x40de06f8144a06b 0x502603cc070201)) (q (w 0x1a54531503980ca 0x1014334503b9f12 0x6445e5503d881e 0x410618c9022a07f) (w 0xdca795c54d1e55 0x1dea821c37902b2 0x1cf45ff504581fa 0x41261db8494a08f))) (q (q (w 0x1a5a825d0050ef6 0x102c4bc504d89a6 0x414629a8491209f 0x162812c3b72049) (w 0x61c09950538322 0x3a467488490a0ab 0x1be282bc36b1d55 0x1bda82cc4f50dae)) (q (w 0x3cac44e505b8c1a 0xa6282ec89110ea 0xd5c171505f85da 0x23a4443889b0d7e) (w 0x31dc01580e6a0c3 0x401472b506398d6 0x11b42b1852d025a 0x61402c4e57889e)))) (q (q (q (w 0x405c1e9878520cb 0x3bec6c483e5073e 0x1024236846f1236 0x3e447f844f15a6) (w 0x39cc7e2905aa0cf 0xa6c4f84fc58a66 0x41ae36c86f6a0d3 0x221a836c32f0ed9)) (q (w 0xd0438d506f976a 0x3b1e7638736a0e3 0x28f2839c0171acd 0x12540978409002e) (w 0x41de00b8132a0eb 0x11bc2368e570ac6 0x362483a4e57889e 0x11b423783e511fe))) (q (q (w 0x16f416a5079889e 0x1bcc15c507b9e42 0x1afc35d88eaa0fb 0x3cac439507f85c2) (w 0x420642e887110ce 0xd22841c15d0571 0x25e447e82e70492 0x1ddc14c50859436)) (q (w 0x1b5478783d2a10f 0x15b2844c5330a6a 0x6bc15c508b832a 0x134c813508d8626) (w 0x1ddc811871d0e3e 0xe7c8469005204f 0x3dc07983e5019a 0x414e01c9052a11f))))) (q (q (q (q (w 0x401424a812f025a 0xe483250918f0a 0x401424a812f025a 0xf9429a83d30f0a) (w 0x11bc1cf8d8908da 0xd22832c44f019a 0x424e12483d30f9e 0xef282dc31b20b5)) (q (w 0x1dec3ef809d18b2 0x1b5420583d30fd2 0x211262cc03d12f2 0x1d1c77a50959e56) (w 0x21dc79588aea12f 0x426e5df8876a133 0x3c7c1de85b90d2d 0xf6a1e8c3d109a6))) (q (q (w 0xc2c835509d8a7e 0xcbc3ab8396a13f 0x428481588f6a143 0x1dec813502b834e) (w 0x428e1758696a04f 0x216a852c40b1f35 0x23e6421885911f2 0x273a853c35905bd)) (q (w 0x175a5c7d02f171e 0x295c1c850a983d2 0x327c16f4a578e16 0x84a64fc6990da6) (w 0xb7c1a7c34f06aa 0x320c2fe8ca4a157 0x14245174c838e1e 0x1992652c0d109ee)))) (q (q (q (w 0xf4a856c4030816 0x1c7420590af8db6 0x190c2ed50b18e3e 0x42d61ab8390a167) (w 0x16c285bc6350e3d 0x3443c950b98c46 0x211285ec0992177 0x1f1285fc84318d6)) (q (w 0x292c38c905f0816 0xb9c38e505f8d1e 0x162473650c18dba 0x238a861c5e70c7e) (w 0x431643f88cf1e56 0xb92853c6bb214d 0x13d43f450c78d76 0xc3c7f950c98a0e))) (q (q (w 0x11bc1f28d669fe7 0xbac36f50cb88da 0x257c46b42eb89a6 0x234a269c8d910ce) (w 0x21f2866c73d0e76 0x1d5444850cf98a2 0x433c46c50d18ea6 0x1aec1ac8c28a19f)) (q (w 0x43563ab88d8a1a7 0x435e39f873d1121 0x435686b90d51139 0xe3286ccc5110e9) (w 0x3ec05050db845a 0x162431f8f948143 0xd643984f958d6e 0x31dc43350dd8d76)))))))) (q (q (q (q (q (q (q (w 0x437e46b887d1122 0x14d446b90d5219d 0x1e8a870c5270a5a 0x2e52871c3a30fae) (w 0x1b8486e50e59412 0x439e439885d10be 0x3292874c6a10b55 0x1cfc8734ca5817e)) (q (w 0x16aa873c87310be 0x3ec60550eb8bce 0x69c59783909817 0x43ae2c490ea965f) (w 0x63c1e983df0ad9 0x428a876c01b0ef6 0xb2434b50a3852a 0x43be04c87928593))) (q (q (w 0x20aa878cf190285 0x69c597839504a2 0x6c51e42518e96 0x66c0d1884e965f) (w 0x9461288732a1e7 0xb6a5bdc75f16f5 0x102478650f5823a 0x43e619f87b8a1ef)) (q (w 0x2fd459bcb370df5 0x1bc63788c18a1f7 0x224260ccb831f0d 0x439c43844d389a6) (w 0x425684a885aa1cf 0x1b844b086bb1981 0x216442289618e7a 0x3306421884f10b6)))) (q (q (q (w 0x19c4399836d146d 0x6742be83f1104a 0x1b8439e8707131e 0xe6c82583d2a1fb) (w 0x3494236846b0176 0x87c0d950ff889e 0x44062ff8c350df6 0x113c881c0c708d9)) (q (w 0x1044323882aa20b 0x440442a87490e66 0xe7c1cd87e90f42 0x216c42c835f1c62) (w 0x395a883c2a9108e 0x14b42949107018e 0x251272bc527089e 0xe6c7868409081e))) (q (q (w 0x39a2883c44f08d6 0xa247f5510986d6 0xe44138882a9fd7 0xd7c3a583952217) (w 0x216c42790f3221b 0x1d24469510f908e 0x440c88751118e96 0x1dc272bc44f1cae)) (q (w 0x125406880bf076e 0x113c62e846d0fd2 0x445615786faa227 0xa3c1cd8e8f1e91) (w 0x21644218e311d76 0x2ebc4214f49889e 0x113c881844f10b2 0x3342364e579cae))))) (q (q (q (q (w 0x445e439885b2207 0x8e430686d90f75 0xc1441586fb0df2 0x42c00681bd058a) (w 0xf4c0cd8e87020a 0x121c2338e310736 0x44662af86c5089e 0x44646468db311dd)) (q (w 0x1e8488088aca233 0x11ac1cf839b1efa 0xaa422780b52232 0x24b472b85290a5a) (w 0x446e5a388d2a233 0x446c128c35f04a1 0x446e09290f32222 0x442a87dc5ff21f5))) (q (q (w 0x235c815835f0e96 0x494879911b21f6 0x40ac05a892ca057 0x40ae72b85272232) (w 0x22a2885c28f1d1d 0x34c43651198e92 0x446688c8db39b66 0x17fc61a91152201)) (q (w 0xe6c7be87a1115a 0x113c88c846b073e 0x4406496902b1cae 0x30ba6d9d1111b65) (w 0x17fc7ff8f0d080a 0x36cc235839b115a 0x395c880902b089e 0x39e2617c88b125a)))) (q (q (q (w 0x2f045d14db3a216 0x22ba72bc75f0512 0xcb44824c2f985e 0x44061ca83972057) (w 0x9c413e882b1abd 0x31c42a4d5fa202 0x44466168a3ca203 0x6c5de81590df5)) (q (w 0x14a42969111177b 0x44562278e310036 0x35960df85f51ac9 0x44046b280c710a1) (w 0x113c7188399222a 0x31c42c5101816a 0x30bc227846d2202 0x4456063910ea203))) (q (q (w 0x216a88cc0c7109d 0x440488a511b818e 0x44560ed882aa203 0x210a880d1011259) (w 0x447e063911d81a6 0x2412880d1012239 0x44761c8839704fa 0x16b2880c0c72201)) (q (w 0x17d4890c1bb0c32 0x4406880892ca247 0x3a1c0fd810b0dd9 0x1cdc3a5838904ae) (w 0x1a7c35289050e62 0x3994160832d1056 0x175475e81bf1b4e 0x1bb6293848711ba)))))) (q (q (q (q (q (w 0x113c2358bbd11c1 0x1a942fe8ec6977b 0xb042d8837f0d3e 0x2ef40df8da716e6) (w 0x44440c185651abe 0x14a423583990036 0x2d4293844f0a5a 0x9463a58250977b)) (q (w 0xc1423583991011 0x235c0df8da716e6 0x9442278bbd119e 0x1bb2128c527016a) (w 0x1b1423382511b6a 0x3a347b84251816a 0x2ef606988608ddb 0x9468808c2f04a2))) (q (q (w 0x17d40dd86190b65 0x2dcc1828808985f 0x24b412888ae9013 0x202640482c484a3) (w 0x2022128c2511115 0xdac7c04809837e 0x1cc2880c10d1d8f 0x4341b589730d4a)) (q (w 0x35a40bf51118d76 0x4341b589731b9a 0x14e26b4c6bb1d86 0x23e229cc3cd079e) (w 0x24b406986ef018e 0xa747324ec384a2 0xcbc16282bf138e 0x44961948e64938f)))) (q (q (q (w 0x1cfc0cd89bb223a 0x9461288ec3224f 0xcc419489051e29 0x812761c73f223a) (w 0x3a9a894cdf10376 0x39944e68ebd0dca 0x42841238271162a 0x39945f54ea7865e)) (q (w 0x2fae85a8329175a 0x9464458251115d 0x368267eccfd1785 0x428651b8da186da) (w 0x32ec67e869f057e 0x3bb431350b58dc2 0x1c2c34f81b707f6 0x369c15f82c51306))) (q (q (w 0x5e40bf4eed8dc2 0x2202040c10b0102 0x2fd487f85fd1a0a 0x5e6443884510fe) (w 0x1a9414e89a90e6d 0x217406688449a0b 0xa840b48302a1ff 0x214a7c0cf810426)) (q (w 0x33473c8851204a 0xdbc64e88612257 0x2ec825512d8d8a 0x44be227884310d6) (w 0x1dc26d9c44f1b65 0x2ec1418131202e 0x44c687f8db31086 0xde43b880fd18ad))))) (q (q (q (q (w 0x1ee2899c33f1816 0x44de456913598b6 0x1b143b48d05057d 0x1eea682cbc506de) (w 0x1dc410c8e8f052a 0xce4605837906ea 0x3df41e991331a0a 0x157c29383df0aca)) (q (w 0x113c23585290a5a 0x44e684588489a0b 0x18ac4538b331479 0x31340bc513b8e6e) (w 0x6dc89c84291a0a 0x149c1628d650356 0xe6405a85290a5a 0x24b4227846b0036))) (q (q (w 0x157c362836f0ed2 0x3df489883d282f3 0x14a429683df0aca 0xa3c3764d058036) (w 0x210c18b910b0182 0x341484588591e92 0x24b4294852d21fe 0x29d2376c44f08d6)) (q (w 0x163489686a51a36 0xf4c35d801b147a 0x44ac8974d0587be 0x30bc89686a117ca) (w 0xe641ef83d31a0a 0xdbc36287690036 0x149c376836b2272 0x113c23585290a5a)))) (q (q (q (w 0x44da5f2c55f125a 0x6c89983750676 0x11ac1ef87c5125a 0x28e489d4d05889e) (w 0xb740e681db03c6 0x406c35d829b07be 0x15947be8d0510ee 0x5e489c830507be)) (q (w 0x14a4296852717ca 0x113c235801b016a 0x30ec89a4179925a 0x22b2682d13317cb) (w 0x6c43b913317ca 0x31866308e749acb 0x3df43e28bbf1ac9 0x14a429683df0aca))) (q (q (w 0x5e4227846b125a 0x3d2630686fa9ceb 0x39d4895c18f0ad9 0x16640da4e7584a2) (w 0xdec11e8374a25b 0x44d618b913197ca 0x21c289bc85d110e 0x44dc6d9913317ca)) (q (w 0x24b4227846b0036 0x78c693886a97cb 0xdac4b8831d039a 0x349e35d8871021a) (w 0xf4c3e28be52076 0x149c1ef85651efa 0x113c23585290a5a 0x44de18b86fa97cb))))))) (q (q (q (q (q (q (w 0x3c3c37d83711249 0x2f965f2912aa273 0x5e612881791cea 0x4c43bd80390929) (w 0x113c0ca80bb200a 0x34160c78d049ceb 0x1f1473a8859108a 0x14a42968f7d07a6)) (q (w 0x44ae227846b0036 0x422c42c880910a1 0x44ee1cc839b07be 0x44ac14d8ac91af9) (w 0x11ac05a85272276 0x5e4128892d089e 0x113c6b2846aa257 0x3df43e2818f125a))) (q (q (w 0x359612885290a5a 0x44ee443880910fd 0x113c23583e72271 0x3a1c077913b115a) (w 0xe6c1ef856d0306 0x1b1424384671aca 0xe6449680b50abe 0x44ac227825108d6)) (q (w 0xac26b2d12b177e 0x2f94376512b8d1e 0x2162376c2511aca 0x2f9673a912f150e) (w 0xf7c787908b10b1 0xb740f18be507a6 0xdac39886a50da6 0x24b4227846b0036)))) (q (q (q (w 0x359437691110d76 0x944294852d0a4e 0x2a1c421417982f2 0xf7c1e946ed90b2) (w 0x11ac00d908b1cea 0x3412543c92d089e 0x14a42968f7d0f8a 0x20244714be58036)) (q (w 0xe6405a8be50736 0x202647b844f08d6 0x21cc6d98c9b226d 0x5e447b88891012) (w 0x14a4227846b125a 0x43b2404c2510a5a 0x23ac05f91131922 0x396c08688e31c92))) (q (q (w 0xa6c781817910b6 0x11ac49680b50552 0x14b42948a87089e 0x2f9640482c704a2) (w 0x44d46e681971081 0x216c47b8873021a 0x14a454380b502f2 0x24b45f288090a5a)) (q (w 0xf9c89b480984a2 0x202447b88730f8a 0x14a42358be502f2 0x5e6128844f0a5a) (w 0x102443b8ad31091 0x202622781791e1a 0x202426b8cdb04a1 0x19c4174809915a))))) (q (q (q (q (w 0x62c0c18a878282 0x3f418e87772262 0x102424a80ef0132 0x113c235801b016a) (w 0xc7482c4be5925a 0x94443b8be51e1a 0x202640488ad02f2 0x113c23583e71621)) (q (w 0x20261288809115a 0xdca5f2c5eb1c0d 0x326e1588f71042e 0x1ee266dc5bb03b1) (w 0x23aa682c3070626 0x1f641d1910712e6 0x125407790051c92 0x6c0bc8f0d0812))) (q (q (w 0xa6c496844f08d6 0x199446e4d659012 0x35f47c387470c56 0x1aec18282c5036e) (w 0x238c46786fb0da6 0xe6c1ef83e71e1e 0x149c72d88491aca 0x11ac49680b502f2)) (q (w 0x3596404829b089e 0x444c4138da9114d 0x123c45188a90e8e 0x5e41b785270812) (w 0x94449680b521f6 0x229a6d4c8090d76 0x39244f881cd172e 0xa6c6d4849501de)))) (q (q (q (w 0x2e5e4578809089e 0x396c5cb8bbf11c5 0x3594404892d016a 0x359618282be972f) (w 0x4746d4c1170019 0x2d46b286f89b67 0x2e5c26b829b125a 0x3344334b979012)) (q (w 0xc5c8044d65909e 0x1bb4421868f226e 0x78c5f182e49ceb 0x3bc436886b06d6) (w 0x103c24a901f128a 0x3347868409080a 0x11ac0bc839b1cea 0x445c35d8251125a))) (q (q (w 0x2f8e404844f172e 0x16fc2d985eb10a5 0xac4204840f0356 0x44dc18b8f0d0bfa) (w 0x210c428868f0d16 0x11ac1cc81790dda 0x2f8c5cb844f04a2 0x125407b8d669ceb)) (q (w 0x39d405d8f0d0812 0x113c235801b02f2 0x14e273acbe3125a 0x39dc8978539900a) (w 0x401429c50098766 0x210c4349009092a 0x2f8c73a83e7226e 0x11ac00d880902f2)))))) (q (q (q (q (q (w 0x2e5c128892d089e 0x14e6066886082f3 0x24b40bc84d70dda 0x1be20bccb9704a2) (w 0x2f8e2cc86eda256 0x39d64309137062e 0x2e5c2938d2710e5 0x5e6404817904a2)) (q (w 0x3a3415890e30369 0xc5c1f386f90d1e 0x2e5c73a8179226e 0x113c496846b0036) (w 0x1ed20bcc8ad04a2 0x6ac11c859d0c06 0xa5415f82c1146e 0x409434b8771051a))) (q (q (w 0x2122404c44f0b0a 0x18542d94b97a20a 0x18841ed4d278bea 0x402639d90b49ceb) (w 0xc140d58bc706f5 0x1a4c14a82bf0582 0x44cc8768e8f051a 0x6c05a818f017e)) (q (w 0x3df4294852d125a 0x113c128846b0736 0x407c84d8888a03f 0xf7c51e501f972e) (w 0x6c80f818f0ada 0x14b4294892d08d6 0x20d280fc251089e 0x234c6e6903d04d6)))) (q (q (q (w 0x438e78090fca117 0x1adc39d8cbb19f9 0x1b8487188d12116 0x234a67ec4010a4e) (w 0x33f445750e3a16a 0x103c24a894501de 0x33f62c6844f0812 0x22a435b8809114d)) (q (w 0x1cf4370836d1662 0x1cf47768a37216a 0x22bc05f80b51146 0x21dc67e8f0d09ae) (w 0x5e41288527016a 0x2e5c1cd839f203e 0x16142cf40bf925a 0x113c05f846a84a3))) (q (q (w 0x1a7c1b68bfe817f 0x369c404c2c1146e 0x96c0bf4cfd837e 0x1adc1b28733203f) (w 0x3692876cbc30426 0x1c042d84da586da 0x6fc6d38cfd16e6 0x2d429388af114a)) (q (w 0x2fc236846b0732 0x306205fc179089e 0x3a0260cc6e10d76 0xafc51b81db06ce) (w 0xa6c49680b519fb 0x2fe0bc8b97017e 0x5e642a80cd10d9 0x43ee43480cd10a1))))) (q (q (q (q (w 0x95635b836d04a9 0x113c05f8bbd08d9 0x43b66d290ec817f 0x43f62b684351051) (w 0x2572882c0d31259 0x28da850c73b2142 0xa6c6268ac91832 0x340f082dc9833)) (q (w 0x444e27f80bea20f 0x43dc88bc44f15a5 0x142c284888710b2 0x30aa87bc0bf099e) (w 0x1c1c4418405081e 0x142439e90a11e1a 0x1b84267852710fa 0x44be05f84ed21ee))) (q (q (w 0x1cf442a8c2b0e0d 0x103c88b884f2142 0x14247868409080a 0x133c2768527225e) (w 0x444c87b86e1017e 0x1e46e58a36a1ef 0x20d4386800d0332 0x9ac2fe80d701ba)) (q (w 0x3bc81e86652116 0x428437088d31cd6 0x102429388d709a6 0x28da6e5c40f080a) (w 0x1b8439e870b1b4a 0x102424a80ef115a 0x372c0ce8527089e 0x13b428585091e1a)))) (q (q (q (w 0x43dc88980bf099e 0x372e18583749b4b 0x2f922d1c5ff0b45 0x1714468508b837e) (w 0x103c16e81cd03c6 0x1aec786836b0812 0xa6c05f84cf0a12 0x439287bd1131b4a)) (q (w 0x39aa872c1b7037a 0x25cc0778f0d0812 0xa6c05f8507099e 0x445e1b18d1a9cd7) (w 0x39ae6d291131cd5 0x44be09680ef12e5 0x44ba898c29b0306 0x44c4886889b030e))) (q (q (w 0xb1c66080c71e56 0x25847814cc18536 0x43dc7358cc1024a 0x149c05f84ed2226) (w 0x25864308da5058e 0x96a660c2730115 0x4444e04da583c6 0x39ae81c800c9383)) (q (w 0x3c0e05f84fd1145 0x40e683380f920f1 0xc5454982631eed 0x433c87090cd030e) (w 0x40e446b85271e1a 0x213c6b2846f07ca 0x2fc267844f2226 0x3dde78189610552)))))))))) (q (q (q (q (q (q (w 0x32833c27f0115 0x43de44d90e19386 0x360632a83d91b01 0x78c151912f84b6) (w 0x25cc39b820d041e 0xdac880873b12e2 0x1aec37090cf021a 0x235c7bb852710fa)) (q (w 0x2242867cf032226 0x433c1478f89224e 0x3c0c7bb911311ae 0x88c4894f0392c2) (w 0x7437b876b0b32 0x3fe415982b90d1e 0x3dde06680f701e6 0x417284ad09510b1))) (q (q (w 0x433e2af893f0346 0x30a439986b704b5 0x21d41af873d138a 0x36943995113910e) (w 0xdac3a58bb5138a 0x434c82e49c59136 0x433c84b9113138a 0x98454949c58abe)) (q (w 0x884405806f1b4b 0x1e1c3cc814b02be 0x3ca415c801d0ee2 0x3cc4e28315030e) (w 0x102424a80ef01ee 0x119c84a846f1e1a 0x149c362844f090e 0x3c0c2af84cf09da)))) (q (q (q (w 0x1424285896101a6 0x1d2c8884221817e 0x25cc05a8e528f0f 0x3c0a6b4c10d1ad2) (w 0x221a84bc221033a 0x226a867c8751d86 0x157c867878720ba 0x142c1108f030a4e)) (q (w 0x21da3c3d097017e 0x425c3c383151ad2 0x8864b085270442 0x6d23c3ccdb0d2d) (w 0x1b7c3ce86970b26 0xc7c050877b0ed6 0x11bc00e830d02ae 0x34c28589970566))) (q (q (w 0x2584110910b051e 0x28605f84cf089e 0x84a05fc1bf152d 0x22ba0abc36706c2) (w 0x3bc47f40a18142 0x1b7e47c88468443 0x1e4a3b5cb9b12ed 0x15a400d803d2002)) (q (w 0x24b404c846b0922 0x28427f844f11fe 0x9c413e8f8092c3 0x43ba66dc359071e) (w 0x3e447f4d6981aa 0x25847c0c8491e07 0x60c74349618142 0x119c49680b50ad2))))) (q (q (q (q (w 0x3bc2af86c5090e 0xbac34b500191fe 0x22b2175c77b0b26 0x258480084fd224e) (w 0x191c34245938142 0xfbc1958a371a06 0x1b8430d87070e12 0x164e2c9888a92c3)) (q (w 0xad41598ee705d5 0x6dc54b42eb88de 0x77403f8050a003 0x425e78d90a0a0bb) (w 0x34d2889c73b12c2 0x444435281e30ab6 0x1aec1b5897312e2 0x44c60cb8a7c9a6b))) (q (q (w 0x44ce248803d1ad1 0x164e05080750b25 0x44d64338e5b119d 0x23fa89cc0c71089) (w 0xa6c3b5513b8142 0x68c886476b81de 0x44f643e887510ba 0x447c0638b9b108d)) (q (w 0x2e6c3b58846a27f 0x44fc496476b81de 0x164c89d80ef227a 0x1dac2859080a277) (w 0x28489d88ff227a 0x443c421476b8b26 0x164c050876b1e06 0x443e0d3910c8ed7)))) (q (q (q (w 0x24b405a910d1d0d 0x66c362848708ce 0x443647f80ef1116 0x257c887850b11ad) (w 0x28dc385510f89da 0x4434887888aa277 0x218405085930ed6 0xdde63183768ed7)) (q (w 0x23fc077898510ed 0x2847c088610142 0x11b409290bc930b 0x8ec1674f81889e) (w 0x1ed47c0833f2086 0xf9c3478d670c1a 0xc743b886fb0df2 0x11ac61d809901a2))) (q (q (w 0x113c248803d08da 0xaf2306c50b11fe 0xa6c5ca90e50666 0x438c4b08f1a9f03) (w 0x1ed285ed0cd11a6 0x2f2c19f833b183e 0x60c41a90bd04d6 0x6c7438dcd0ee2)) (q (w 0x3f4236846b016a 0x3bc7c0887d01f6 0x121c23388d711fe 0x43b260fc6c5089e) (w 0x15340ce8eed0666 0x1cf42a690b50e7a 0x11b405a88ad1f03 0x113c60f88ff01de)))))) (q (q (q (q (w 0x164c3b589850c1a 0x417260fc8610142 0x3bc0068a3700be 0x42d62769112a0bb) (w 0x3e0406b80dd20b9 0x12441d988ad131e 0x113c45188ff01de 0x164c3b589850c1a)) (q (w 0x218460f84ed0142 0x1dae18b8f768c1b 0x233a4c2c01d2195 0x228a60fc8d11cee) (w 0x166486545938b26 0x1a3c149801d0dee 0x113c15982b908de 0xad417589849eef))) (q (q (w 0xac24c2c46f08da 0x26fa7c0c313035e 0x25de077897712de 0x271282eca810c19) (w 0x417407784870a9a 0x113c233846d09da 0x34c05088ff0d8a 0x26124e2c60d0b26)) (q (w 0x23fc07d911f175e 0x113c4e2828f2216 0x261630682a90142 0xc5c3b58d691eed) (w 0x3346b4476b807a 0x12446b4c03d138b 0x28447f844f1eef 0x42542c950bd8c1a)))) (q (q (w 0x28447f84910ed6 0x1dae3068985089e 0x1e043dc8da500b1 0x41cc3b78777211a) (w 0xa4415c8133003a 0xf47c48315030e 0x11bc23683e50922 0x1dac47f80f3089e)) (w 0x2843068985217a 0x36961478f888ed7 0x1dae3b5860d130a 0x4c2c0d30c19)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(15,62871669684270893737582734),(58,53332622876737),(64,67103426701361150625464455),(72,572025879736934494),(79,414377896640176147),(80,4649124499310699536469),(87,100067639189659),(88,9187550532977523703905),(89,968373436022988947),(95,125906699346101),(116,116560313385109),(118,1071984270166769830),(128,84023517582450822507331602),(156,563017031214342189),(167,1008923427472842905),(171,12819292332),(188,8855247886883912065045),(190,131947905556497),(247,9445746396616225054880),(261,220455974060076),(272,83019436843093),(277,53332622934033),(279,68725987065873),(280,1121531562715979860),(289,30239925592079),(291,1153054008711544992),(296,468430992873914404),(298,1148555359436914863),(301,131957436235919),(315,106115355779217),(316,132504104681649),(321,1787959290313760772),(322,1148557009375207605),(332,14905230450026009223186),(356,4501446951832817950759),(365,104465886920854),(369,1107989974220185750),(373,171522918010841304290395776262076853534726),(380,192970331111500),(383,140754200363191),(384,9298023809293577765012),(421,4648867771589467684908),(423,106115691372716),(429,12953575596),(433,140200551833772),(443,257522661737749244834262409248),(450,53332421533776),(480,74357129229057803783684231),(488,6612379995671306050116424070217734),(489,224306412503116),(496,4612235519711716900941),(510,68726725287996),(518,38387453479846891496267846),(520,1153054008711561404),(521,1008927827197329615),(525,8191295734861366821014),(548,131956429430928),(549,140204444623077),(556,14351972260597132320786),(589,1153058409375604889),(592,4649007398023202455628),(594,999917878962077846),(597,32988906012697),(617,67707963033333395198836788),(618,14757823148216879308818),(624,131956697145449),(627,9371954918370892693659),(655,138553499295956),(658,68725987065881),(668,98961750958101),(669,1148553160883421371),(680,1108005919353659542),(683,14967038156),(686,508963937866604583),(695,74357239909522245437104278),(707,213861857525859),(713,77077285709297712248840277),(721,4612194982366663966756),(724,70427898945374174525563028),(739,131407277514886),(740,1121531562716569753),(741,619042261483807790925434208406),(742,815249949113524358),(746,125906229338259),(748,1026939476591943827),(774,77073670124931920050167860),(776,307042983687456031321362907180),(783,633898146676441616215547707565),(868,9335174030110970544343),(879,5608377720134768689176),(885,9076816018191838306482),(886,563000534983155748),(888,37782953708079925550424114),(894,9335097462319832473764),(912,9482775003198496850098),(913,1080989263283847228),(921,1153061708313116862),(922,131401304367238),(949,77074629378151098073407573),(950,869298094457880736),(951,216055242866692),(952,218254266122244),(953,414377898519330836),(954,213858904293420),(955,222652312633348),(956,3318039),(957,224851335888900),(958,37783101313563761207377956),(959,81073589989720068),(961,3252489),(962,3350793),(963,727945618362887658983301373958),(964,3318029),(965,3186959),(966,3186967),(968,3252503),(969,1992356458997280194564),(970,1153060608666992819),(971,3350807),(973,3350811),(975,3219749),(976,3252517),(978,3350821),(979,3186983),(981,3252519),(982,3285287),(984,216057927548972),(985,14646976032994075500562),(986,217707194990636),(987,213861052039244),(988,222105241501740),(989,224854020571180),(993,216060075294796),(994,222657145061452),(999,3350847),(1000,1040435979809554582),(1002,27203930359167995506892804),(1003,3318085),(1005,3187015),(1007,3252551),(1008,3318087),(1010,14942268070955837972498),(1011,292766964148019217),(1012,217709342736460),(1013,15052948535398095282194),(1014,224307217989731),(1015,4132476041012858945552),(1017,2990417),(1019,216060880781411),(1020,222108194734179),(1021,3187055),(1022,3318111),(1024,9445872508950864920789),(1025,77682782190775290553606280),(1027,54429382639636),(1028,633902378470167537688545362068),(1029,18135842856281024290144260),(1030,8560329705973257527462),(1033,1153060606586691772),(1035,1044962122311188663),(1036,53332018872340),(1037,3006791),(1038,623996135822111940797428711572),(1040,77380144857964065217847501),(1041,9445872513899875238061),(1042,77380587633869427754893516),(1043,1148555906575147156),(1045,106115557138606),(1073,972895731307806868),(1148,7121127828872801714200),(1149,8855473083358559150134),(1150,69827377741886),(1151,51682885672982),(1152,67626139820100),(1153,563009333223923780),(1154,140200686117036),(1155,69825297276990),(1156,77077323026176458423279776),(1157,382838957232504857),(1158,382838957366747161),(1159,9408812373322977894598),(1160,382835107532316694),(1161,1747451633954234372),(1162,3689546993467687747588),(1163,1121500773102297238),(1164,1071984270166614182),(1165,391843406298685460),(1166,572024230469492798),(1167,72544293892951421138469045),(1168,1153061708313116883),(1169,125906229297299),(1170,67624126308374),(1171,51682885394454),(1172,34088551882774),(1173,1153061709319864540),(1174,50583374045204),(1175,9408839395470833500310),(1176,140202162692249),(1177,815235655194001542),(1178,99516071190662),(1179,84122774159492),(1180,10268893316),(1181,45634095063065),(1182,1148557009912430812),(1183,1134995625105686592),(1184,1013428673683046536),(1185,972883632652992648),(1186,495453140528439366),(1187,136903761535060),(1188,119307280253012),(1189,119305065365528),(1190,136903761535072),(1191,119307280253024),(1192,119305065463832),(1193,1148557007965921468),(1194,8302025742199402438809),(1195,1157494381789249600),(1196,66498004196050639363276864),(1197,4169256928723025002513),(1198,1148557009375428796),(1199,1148557007965921461),(1200,9445881522748665733301),(1201,140200551858348),(1202,119307280056404),(1203,119307280056406),(1204,7969682573058013659200),(1205,633901471665230462959920070780),(1206,54432134520902),(1207,106115690905654),(1208,140200014823574),(1209,140200014921878),(1210,968378385771675798),(1211,5172467588787402351493090816237591),(1212,69827377872990),(1213,572017632124526614),(1214,1107986125593690175),(1215,47834460618772),(1216,69827377872958),(1217,1153061709319864508),(1218,77073670124931920050167829),(1219,102266729513125),(1220,563017029805252677),(1221,572025878461554743),(1222,127008022601863),(1223,1148557008301686972),(1224,9334908288592877338778),(1225,8412724170455587283040),(1226,106115355779246),(1227,30240126828564),(1228,96113661366432238636785710),(1229,1040437078246555702),(1230,53332018757652),(1231,117108257234996),(1232,84122639433780),(1233,9445872508951536042172),(1234,125906699329714),(1235,3320765255823988736044),(1236,1148550412171165868),(1237,136904298913985),(1238,140754200232022),(1239,140751984853078),(1240,118209782366343),(1241,140754200232119),(1242,117110606307475),(1243,959366236432547972),(1244,9445872513898734166197),(1245,1153061705292841113),(1246,990910129817165977),(1247,1148522370866495638),(1248,104465886814343),(1249,12953510023),(1250,3136189716049103593478),(1251,1148557006153883796),(1252,1107989974219931795),(1253,7305734894393693896839),(1254,9445872497403912134830),(1255,572019281996005438),(1256,105015844151461),(1257,136903761535062),(1258,119307280253014),(1259,8855464059666629992472),(1260,1071984270166769847),(1261,104465886994582),(1262,140204713124072),(1263,9297843613625530097688),(1264,118210453495989),(1265,1085495066498465928),(1266,1013428677844189334),(1267,69825498669118),(1268,116010759012502),(1269,1139534415481462938),(1270,869278850789572744),(1271,77380587521269540660576461),(1272,1148518522240155798),(1273,382843355748802580),(1274,140204444418241),(1275,9445881507353825247385),(1276,72846562326919316090921136),(1277,1044941228570157192),(1278,9445881516148374560928),(1279,9445818463007429755053),(1280,9445872508951737270445),(1281,572008835561537558),(1282,118207768879236),(1283,4612122900578739322892),(1284,100615582834820),(1285,9371635123209427206198),(1286,127007486173270),(1287,68727664812085),(1288,14967038078),(1289,1148555359906676919),(1290,117107988676660),(1291,959350843269759108),(1292,117108257235078),(1293,69827377725500),(1294,571992890495352870),(1295,1148518522240204950),(1296,33854018585804027250196524),(1297,45633759518740),(1298,33854018585810625662386222),(1299,572008834085085206),(1300,68723839205401),(1301,9187523500931043066009),(1302,9445881522749001547998),(1303,3320765255821304053764),(1304,130307698565256),(1305,9298240007367881752712),(1306,508960090381090833),(1307,139100905971886),(1308,1130507422466949268),(1309,32989040255012),(1310,3689754181594427990020),(1311,9445881521099733999809),(1312,100617461989524),(1313,572010484829143110),(1314,391851654179504150),(1315,571992890495336480),(1316,9335097462319832735908),(1317,69825297104947),(1318,3837386668333064380454),(1319,34088551882790),(1320,468429892288651341),(1321,1107986125795016852),(1322,9224412492627606724791),(1323,633901772789642016568768454750),(1324,100617327837351),(1325,51682885673030),(1326,69827377856604),(1327,571992890495377446),(1328,50583239802933),(1329,53332018872373),(1330,436900847075991577),(1331,1121500773102272665),(1332,8855464076159572877366),(1333,140754200363239),(1334,69827377668156),(1335,9445818464106941382829),(1336,1153058409375523029),(1337,68725315903508),(1338,140204578291884),(1339,4685909891719534927897),(1340,563017031214440493),(1341,118757994471572),(1342,508960090515308561),(1343,114905475416096),(1344,68725315903541),(1345,2140029502323630850052),(1346,131956697178221),(1347,720660063086346256),(1348,201764276387884),(1349,83015275585556),(1350,15503515702),(1351,81915763957782),(1352,9076653868811292082326),(1353,35737685065760),(1354,81919790981188),(1355,103366375415972),(1356,4058752127208035762198),(1357,68725651431484),(1358,127006076666023),(1359,477901680581208801499799199793),(1360,382835108740366361),(1361,125350030385157),(1362,563017031214735452),(1363,1080989263284093020),(1364,563000536661000252),(1365,869299194304921745),(1366,130306356584580),(1367,130306356584585),(1368,9445602264933125587089),(1369,1044961022798503973),(1370,67623992074260),(1371,4612100396326712680473),(1372,32989040254996),(1373,562985691240636436),(1374,563009333559468052),(1375,141303955857534),(1376,68726725247027),(1377,103366375415941),(1378,554002134774620228),(1379,68725315903513),(1380,99517749108884),(1381,1139547611433148648),(1382,1139547611433074881),(1383,79172421296209),(1384,222652782518278),(1385,391858252256043033),(1386,9224480046619869503635),(1387,869299193499615293),(1388,53332622876704),(1389,53332622934041),(1390,572010484829167686),(1391,609126650398519927660924878935),(1392,572025879736918108),(1393,563003286044188704),(1394,108308070047826),(1395,8191327264458348617881),(1396,122602056810528),(1397,53332153114677),(1398,9445881522749001547966),(1399,30240126844950),(1400,6715263423303387627569),(1401,8560320698775009263749),(1402,972894631594008597),(1403,1139532216055480524),(1404,47833453846550),(1405,139103053717710),(1406,238708374114467845),(1407,136904768676053),(1408,9445881489759759761553),(1409,68725651243059),(1410,563000534983155732),(1411,391851654179504153),(1412,562985691240636441),(1413,9224480046622218576019),(1414,67626274054214),(1415,508942496047562769),(1416,68726725247041),(1417,1121531562716487833),(1418,1153060604975915181),(1419,936844940499099784),(1420,46733271146546),(1421,68725181423666),(1422,999887088206897294),(1423,572024230469492830),(1424,68725181661204),(1425,1153058410315129045),(1426,1121531563320606945),(1427,136905372786913),(1428,74357239914028594649227462),(1429,972895730301067411),(1430,118209782145156),(1431,3689754181594427990037),(1432,9445881521099733999806),(1433,495453140528439334),(1434,1107994922022486151),(1435,6678387956154433765413),(1436,1144046262788087982),(1437,38387490413869084560539692),(1438,468430991934283783),(1439,8781695141208258961583),(1440,972869339471618183),(1441,572019281996062758),(1442,7969808689242353901701),(1443,1148550409084117152),(1444,4685981958661636407358),(1445,77380144799411771631329440),(1446,9445746394417134698656),(1447,77380144799408473029337248),(1448,563017031214735420),(1449,9076870067985174544455),(1450,69822476669742844266422359),(1451,972865490711134341),(1452,9445602264932722991264),(1453,140750441848848),(1454,140750441906321),(1455,1139543209829392544),(1456,9445602263833748177041),(1457,1148524020133937318),(1458,9076811516241478590614),(1459,9445872513900143747260),(1460,9076843046387410083975),(1461,9445872482560035258516),(1462,7969952822025031950489),(1463,56826191909834379527757892),(1464,124807187701924),(1465,124806717800596),(1466,968391031027835033),(1467,1085473625753428145),(1468,1040432131183132807),(1469,8892344059559316725920),(1470,1135012671898640556),(1471,68726725189692),(1472,1031423832416747653),(1473,1108016912255041711),(1474,9445881522744773197999),(1475,1107986125795221654),(1476,9335183005420965167254),(1477,1040435979809628310),(1478,9408852906269715611798),(1479,55313890842610679671480414),(1480,4685981960860727042096),(1481,1107986125593821247),(1482,1148518522441531542),(1483,83569058439253),(1484,103912372674645),(1485,1148524020133961878),(1486,9445881522745175892149),(1487,1148550411634352305),(1488,74357276694911356073320595),(1489,1153045212618424492),(1490,116558434312327),(1491,9076653868811560345735),(1492,9335065929974743187604),(1493,1148555909729329329),(1494,139101174472878),(1495,68725181661237),(1496,9076870068535266418886),(1497,7969952822021810364549),(1498,106115154362518),(1499,77380661402831873436532908),(1500,1135033556780195901),(1501,16911966269),(1502,12080291861),(1503,140200014946457),(1504,9445818439364506919072),(1505,9445881518899099713708),(1506,135802303979668),(1507,2109620692289712716710386317246500),(1508,9445881516151260635312),(1509,508942496181780497),(1510,99517748904069),(1511,100617461858437),(1512,8855464075059792781364),(1513,8855464076159304409142),(1514,125352446664809),(1515,9298240002412830990441),(1516,8855464092651978825812),(1517,1080990362527146085),(1518,100616522317956),(1519,77380144799411771899838671),(1520,631425893449098665299034153170),(1521,37782953708079374922121269),(1522,127008962543780),(1523,77380661425339424065429681),(1524,140202833797313),(1525,1153060605781270688),(1526,1139534413736370321),(1527,990909030103941189),(1528,103366241173637),(1529,1747442840008957956),(1530,4612172464368527310884),(1531,3136320334185749331972),(1532,1080994217999442085),(1533,77380587620358628872519861),(1534,140754200223957),(1535,9445881522749001416894),(1536,1837530776884428881),(1537,4169459613798752714829),(1538,968371786755506323),(1539,212944427136656475319624056836),(1540,37480722248671019093557292),(1541,47832917008403),(1542,34088551653395),(1543,69825498669088),(1544,572010485097603104),(1545,633902378470248625024578281678),(1546,1148540514956067020),(1547,45633893752854),(1548,9408979010355669147796),(1549,1153060607593251003),(1550,140204712845505),(1551,8265033158360258347104),(1552,9445872513899875115196),(1553,8117540287063797440645),(1554,572019281996062790),(1555,69822679752751),(1556,9408979023552426025150),(1557,1067415241476603984),(1558,508960089911697440),(1559,132506520682669),(1560,563003285440167968),(1561,572025879736918076),(1562,37783101295547713162223652),(1563,4648867771589669011500),(1564,9445602263833278414911),(1565,68725651284027),(1566,8389361723),(1567,9408965508355497582782),(1568,14429642884),(1569,69827176046639),(1570,69825296998447),(1571,1148557009039663292),(1572,37480832969667857997201457),(1573,3099395315889445421062),(1574,103366375415956),(1575,9408979023553701462238),(1576,1153061709319749815),(1577,9408979020803647135934),(1578,9408924967160811806901),(1579,30239858483222),(1580,21104029984378296954341960026960355332),(1581,563000535318634528),(1582,563007134804648013),(1583,1004420927289540672),(1584,88859885128367218314625047),(1585,468430992873758767),(1586,544994935452770340),(1587,30528771529027799841030148),(1588,3837386691975785865248),(1589,1139516820879220884),(1590,277313379838514083846355468292),(1591,68723839320096),(1592,1135029716073300092),(1593,77380661380308928101482672),(1594,486445941273698372),(1595,1139516820879220900),(1596,9445881489759759950000),(1597,9482446177196128600118),(1598,468429892825489444),(1599,27203708975691972105781252),(1600,787368252881775604444546121774),(1601,5192923322692562900758818080989252),(1602,77380587498735597255950484),(1603,200664764760108),(1604,69825297129531),(1605,1157565308946219072),(1606,1157494381789184064),(1607,9445881516150925017278),(1608,544992186538844167),(1609,990910129817288852),(1610,572024229395554336),(1611,572025876515348512),(1612,4612172464368527114300),(1613,247607655189311302961954177030),(1614,5172638446277990141194655717916862),(1615,9261089781600605954142),(1616,9076766462650871070886),(1617,972895727079120967),(1618,418881499824300038),(1619,9076798002144061317270),(1620,69826370846779),(1621,76170591758970140204089492),(1622,77380661434359820882550991),(1623,138000857333908),(1624,68725181653069),(1625,33853944789827131569438764),(1626,20771662115917615945649282286008549382),(1627,571992890025566240),(1628,74357830281905344559374511),(1629,1148557009375109293),(1630,14757962747159199006766),(1631,9408947493957323702462),(1632,6457081081462845964424),(1633,9408979020803646873781),(1634,9076798001594171441302),(1635,314465183056012789434441646124),(1636,50583642480708),(1637,9408947495606255362220),(1638,549710667369743584149977751590),(1639,8412688192243149996164),(1640,1148557009912176828),(1641,38388006931716396070641746),(1642,9408979020803647135925),(1643,77380587633869974691815598),(1644,77380661402831873436410028),(1645,77380661420819881385189537),(1646,68727664812097),(1647,1824027674583752780),(1648,1783495277937418316),(1649,1121517267924459668),(1650,140202162446514),(1651,1148557009912430780),(1652,7423673909982550660257605573017646),(1653,121502545199136),(1654,563003284902903825),(1655,68725987065888),(1656,3984965149814424215629),(1657,68726725247067),(1658,633902378359595187678180262094),(1659,8486529173794392449040),(1660,8523395679932774531204),(1661,9445881522748665798861),(1662,9334876759546590863508),(1663,1148554810352271576),(1664,31435871794158843363450912),(1665,16174760113),(1666,1819489987679658030),(1667,130307430326404),(1668,1468220762757849127),(1669,33853944789819434383802372),(1670,2271899776764091374508365482336317),(1671,574473698178451860763951825030),(1672,463906499438460975),(1673,2089231806845254059076751080964100),(1674,468430992672694351),(1675,98414478770258),(1676,118761551470739),(1677,1107989974220161199),(1678,130300517253180),(1679,1148538315999994054),(1680,118207634522244),(1681,1315111018065862660),(1682,454914145603756037),(1683,1139543212245418148),(1684,563017030878896181),(1685,131407076188294),(1686,1013431426489106636),(1687,123709890928846),(1688,8302007727800893161668),(1689,140754200223897),(1690,77380661375778386613575830),(1691,1139547611433017560),(1692,140204444491992),(1693,4686036006804967432240),(1694,9335065917328211574932),(1695,9445881522748464226476),(1696,9335178533710866424028),(1697,9335065929974743072916),(1698,9445872513900143747292),(1699,609136020865042665328319053961),(1700,140204444491929),(1701,74356907723996135383269511),(1702,4612194980716792520757),(1703,74357129233564152391721113),(1704,9408979023553701093557),(1705,9408979019154983493822),(1706,7969808679346279424133),(1707,1139547611432943809),(1708,609136020532996765652402487430),(1709,9187514495383337353363),(1710,118757524643975),(1711,1153061705292882080),(1712,609136625549358436973200851078),(1713,972865490711117959),(1714,8264952076524132671509),(1715,3689691126247949647876),(1716,3136266277794537988117),(1717,9335178527112722612397),(1718,2576145822525718206518734099038252),(1719,8892375604550803300525),(1720,1062977070912282788),(1721,1139516820879220909),(1722,9076770979996407218326),(1723,1121500773102297223),(1724,1139547609352544449),(1725,1148557009912316094),(1726,9445881505702342967468),(1727,9408965514402811355326),(1728,39881687938962269401209586782160699534),(1729,9445872506202488479932),(1730,508966138433806372),(1731,563003285842878496),(1732,52232909922324),(1733,9224480049372071608498),(1734,990910679573217413),(1735,53332488618009),(1736,29139205824534),(1737,53329870921750),(1738,436884899660742676),(1739,391859900516663321),(1740,53332018757657),(1741,69827377668161),(1742,572010484829167681),(1743,9335178538107838931125),(1744,1153061708514443439),(1745,1148544911525994674),(1746,46733606707253),(1747,125906699329684),(1748,100615448477828),(1749,9445881521099398504670),(1750,8302034753247350358097),(1751,9445881514501254799550),(1752,8523368657784919343254),(1753,12282159236),(1754,140203907358873),(1755,972883632652992660),(1756,2515298598550983041090666382344268),(1757,8449599694789078581381),(1758,1153061708514320574),(1759,1148557008569901229),(1760,3689610048812018343940),(1761,1148557009711145135),(1762,1153027620231151769),(1763,9076770979996205965462),(1764,1121518367436087446),(1765,562985691710447648),(1766,84122707067025),(1767,972894631594926228),(1768,9408879927867479834831),(1769,562985691710398496),(1770,1121523865665151129),(1771,9076798002144061571207),(1772,1080994217999245484),(1773,8191327264457945718919),(1774,1121518367436087431),(1775,4612068860133533720601),(1776,9076838537839242788999),(1777,1121528813937500375),(1778,9335137996365948010660),(1779,633902378359608698477062373582),(1780,4686035998007800373303),(1781,999917878961823879),(1782,35737685082132),(1783,508960090515251217),(1784,869298093988085913),(1785,68723168157716),(1786,1130525566757953671),(1787,76472860125378542650794137),(1788,35738289143833),(1789,720660062952030343),(1790,572025879736934462),(1791,9445818463007429755073),(1792,125906229543060),(1793,35738154827793),(1794,77380144857966262831538351),(1795,1044962122512498852),(1796,9335178524913699397813),(1797,571992890830938160),(1798,9408852908469007302810),(1799,1153061706366836926),(1800,9445872495206566863053),(1801,9445746397715736690841),(1802,77379554490087314971697305),(1803,9445746396616225063065),(1804,571992890495377430),(1805,4685864843627626668057),(1806,1135039063399170237),(1807,9076798003793396162695),(1808,136905708331224),(1809,77682819084263437972988085),(1810,77380144848956864620781744),(1811,32989040255001),(1812,1062977070777794597),(1813,77380144848956864486310063),(1814,53330676531260),(1815,609136020754362200886062203014),(1816,563003285440184388),(1817,972895727280881800),(1818,9076798003793396162710),(1819,1107986124788383891),(1820,35738289086496),(1821,1044962119425228936),(1822,9335137994716412084412),(1823,1148557009375502556),(1824,140204713124056),(1825,1148524020133838998),(1826,9335065929974743187652),(1827,1148557009039925461),(1828,127005875388566),(1829,959366238378950809),(1830,1013428673683046548),(1831,972885831676248197),(1832,1121523864859762841),(1833,98410317651988),(1834,1139547611433148647),(1835,1085491218207908000),(1836,9224227824150620029075),(1837,125906363785364),(1838,70126147164367078200475797),(1839,423386197419933718),(1840,1144046262788145329),(1841,125906699378869),(1842,12953534641),(1843,132506654728328),(1844,1040435979809603750),(1845,5903647236803349594246),(1846,9408911461862038323398),(1847,1837528577726980174),(1848,9408924972660920205478),(1849,38386715538020300621275180),(1850,1139541013222342862),(1851,127008962560183),(1852,1842018980395655174),(1853,563003285440069692),(1854,69827377766453),(1855,9445872513898734149806),(1856,104465886920857),(1857,96768164536453),(1858,563017029805056045),(1859,614085967227608350223638904980),(1860,230282539526668469289428901894),(1861,8302034750497363517593),(1862,563000534513369133),(1863,391858251249369095),(1864,98531217857769513719308294),(1865,4685909891719199383574),(1866,689133216091668501),(1867,851275448470118533),(1868,1107991623487602863),(1869,9187437930889862357145),(1870,117110136520837),(1871,68723839320089),(1872,122601385639958),(1873,631424986976139899957829845014),(1874,116010624778388),(1875,9445872500153026781344),(1876,9335097462319832539309),(1877,1148557009375518910),(1878,76473781971626089083576337),(1879,140204444664049),(1880,631423777755100336306609701014),(1881,140204444491991),(1882,140204444549345),(1883,572025879535558743),(1884,140204444549313),(1885,563003285574426644),(1886,125907034923189),(1887,13745237663752),(1888,720660063086346375),(1889,140204712665248),(1890,1085494515601817736),(1891,140200014872726),(1892,1107989974488637606),(1893,136904768684215),(1894,279803768650400330518922051588),(1895,75264192569184845861150872),(1896,77078356160951919358492861),(1897,999917878961578119),(1898,4685909894469454929945),(1899,4685909891720273322016),(1900,114905475432480),(1901,1148557009173881015),(1902,140204444623079),(1903,972865490711117957),(1904,77380587593332632860598448),(1905,1139534415213011092),(1906,544996034964398118),(1907,454892702778163205),(1908,9408979023553500029150),(1909,121501739794452),(1910,77380661434346623185887380),(1911,139104933036273),(1912,9224480048822248685746),(1913,140754200436919),(1914,5192910944804581875748044407046296),(1915,824258247880007829),(1916,84122438541444),(1917,391843405828882440),(1918,9408979012556504359090),(1919,9445872508950931742893),(1920,139103322218702),(1921,423386199433338905),(1922,423386199231766547),(1923,116560313360519),(1924,255042852133805447216663412740),(1925,17115717215089039464917264092310323204),(1926,4649011904371877331020),(1927,563017029469773901),(1928,7969961813278951940243),(1929,8301994206003069091976),(1930,1153027620231135392),(1931,69827377766460),(1932,84122774061188),(1933,17114587340),(1934,1076457079710187656),(1935,69826371084375),(1936,572017629976780822),(1937,3763487110841554223108),(1938,382851053470777349),(1939,38386900045993434027507756),(1940,382838957635182617),(1941,140204712927415),(1942,53332622811168),(1943,572025878327337013),(1944,136904567357623),(1945,9187559531922454118424),(1946,139104932995255),(1947,3763342978061292322820),(1948,8486529194685113376822),(1949,1992455546985175367684),(1950,2271852729299684337512623165022254),(1951,18611159567480307527262083928360861728),(1952,75264524646572878884945944),(1953,16712015984),(1954,74357719601440899416244374),(1955,1108016365720871095),(1956,563005484933021741),(1957,102266863714471),(1958,1139548706716352662),(1959,161079661477892),(1960,1153058409374793782),(1961,2140065532221906542598),(1962,572017631654699070),(1963,1139547611433017559),(1964,572017632325853246),(1965,972865490711134343),(1966,7969817686545534173316),(1967,68725987065921),(1968,572013781216305199),(1969,999917878961954963),(1970,4058752127205888016406),(1971,1031430429688053932),(1972,127555161342085),(1973,1153060608667254963),(1974,8781695141206178611372),(1975,67103352950438941372235908),(1976,30225359338372845508116486),(1977,4686022496006420889679),(1978,105565801316527),(1979,232759024658543927256024277013),(1980,9076843046387410722951),(1981,1044962122311327879),(1982,1783478785128718412),(1983,1121500773102223510),(1984,454899300049502253),(1985,68725181481013),(1986,1031423832416788613),(1987,77078245480485829779841196),(1988,46733606690866),(1989,8117526774614708363397),(1990,391847256133115929),(1991,130857387729079),(1992,117661570228361),(1993,81917307691044),(1994,1148550411634647206),(1995,1062976521022226596),(1996,9076870068535266394247),(1997,3763541157889266212870),(1998,135802303979653),(1999,9076766458802244731033),(2000,309519165997544756920166334510),(2001,8301994206003068993669),(2002,1071984270166507591),(2003,423386197419933721),(2004,3210048751038498021398),(2005,549493036447842323),(2006,423386199232012307),(2007,121502545084448),(2008,7896134314484615553175),(2009,7969961830870668173448),(2010,4685909891719199383577),(2011,28715308994614063085436932),(2012,572008833883758630),(2013,391851654649405465),(2014,9335065929974877429893),(2015,74357129233564150579642518),(2016,1013428675696337032),(2017,1107989974220185766),(2018,1416267481562991595131506756624639025998192695),(2019,118210252169382),(2020,4612122914324849532953),(2021,436884902143983641),(2022,68726725238869),(2023,968378385771577497),(2024,9076798001593164685478),(2025,135802303979684),(2026,126457663250599),(2027,279808000370424894123485380652),(2028,69827377856572),(2029,4686036006804967137335),(2030,90713736257556),(2031,118210453495974),(2032,572010485164728400),(2033,34156176249234388490338350),(2034,8523409194030259167385),(2035,126457663250575),(2036,17114986961677228093904426061900455940),(2037,1153054008711504032),(2038,17531453733450004876681220),(2039,454892702778204165),(2040,88255422209552704338296836),(2041,68723436593188),(2042,572024229798355023),(2043,68725584339012),(2044,382843355748802585),(2045,4169432590550647283760),(2046,1107989974220161063),(2047,68726725271643),(2048,103366375415981),(2049,15053106176229332729888),(2050,1842020078028251140),(2051,68726724976693),(2052,9408979020803646857364),(2053,27203708975711765798461486),(2054,563012080190865453),(2055,508967238012370989),(2056,108307734503444),(2057,4612122903329531928601),(2058,123615875099830626728206356),(2059,391843405828792327),(2060,3763397025106856566790),(2061,105007723020320),(2062,653651988001061487443703808004),(2063,72544367756494956485935254),(2064,1013431976379195575),(2065,1819524072808636460),(2066,4464575992130507022343),(2067,21103401209868102256751613842127110148),(2068,91813382119446),(2069,1148524020670898357),(2070,554003234286264358),(2071,4685981958661636603942),(2072,309514329703916443748513726508),(2073,614085967227608350223638904968),(2074,468430992672546863),(2075,7969952790685863182469),(2076,391859900516605972),(2077,53332018733109),(2078,508963938873499696),(2079,508942496181723153),(2080,1819524072808636477),(2081,35738289045525),(2082,15089828495700107870212),(2083,9408979023552627589310),(2084,463918595878076423),(2085,123616465476733266517180420),(2086,441403896880578610),(2087,572025878461669447),(2088,572025877991931983),(2089,79791723824976111685672964),(2090,35735805788168),(2091,1148557009375518903),(2092,68725584339004),(2093,563017030409134125),(2094,77073670142955665549353045),(2095,2576098779594782961546606078746642),(2096,76169005032684441536299062),(2097,76472380379407893694447762),(2098,38387121442957164687040537),(2099,6383294105168007757960),(2100,1148518522441482390),(2101,68726724984891),(2102,9334921796642577711264),(2103,9298028299147228971062),(2104,572024230267854903),(2105,3689691126247949672454),(2106,16617276999079299553541270503644381204),(2107,310765968152494085),(2108,3689740674640413638676),(2109,4685936904520669257750),(2110,4612176961917619044372),(2111,6752310062980900307046),(2112,6641395388264651079732),(2113,418863904819781652),(2114,96114288695359378257608758),(2115,17531416866987303042596868),(2116,15053115190025522962517),(2117,127008962543797),(2118,454899300049461268),(2119,1416234809803246058619917554695154723790725143),(2120,123615875158395563825856516),(2121,274849892430330134443007098934),(2123,9408979020803512828085),(2124,139103321440310),(2125,140199880499254),(2126,1148541615004565708),(2127,68726725025851),(2128,9408979020803647176885),(2129,441397847553171511),(2130,4095636601008636354566),(2131,1148524020133937302),(2132,74357498236005667501957255),(2133,9076667379610442629270),(2134,508966138500735047),(2135,1837538475210555468),(2136,15053115172981817532478),(2137,74357830277398994273820838),(2138,1148557009375109213),(2139,572019281391763503),(2140,9335083949869669654692),(2141,25691666023269867444125702),(2143,76471679218466258032164888),(2144,69825297096763),(2145,1148550411634647238),(2146,9335079391288017813558),(2147,9408695262138332397718),(2148,1783494178157273166),(2149,30226281806164425760096260),(2151,9408659220693304999990),(2152,1157564208629153856),(2153,1148557008100139191),(2154,1157564200911634496),(2155,1157565308946088000),(2156,77380661434346623453364278),(2157,8744625990132632494240),(2158,9445881521098123124919),(2159,67705896988974545163960372),(2160,106115154198660),(2163,67102024384000181699788852),(2164,1130533264413204676),(2165,1085497268072390852),(2167,1992356458997481521156),(2168,7969714099905478312068),(2169,106113677393944),(2170,104465886920839),(2171,9297983252154631028800),(2172,14905261980171605827628),(2173,8412526029114077519893),(2174,45944494316609227370790936),(2175,6715425574331791884309),(2176,140200014872729),(2177,414377900465627161),(2178,50583374045237),(2179,9076653868811560304772),(2180,1148544910854865062),(2181,391858251249393671),(2184,1153061707239055513),(2186,869298644213735591),(2187,9408947463717465219244),(2188,1008889885857849365),(2189,1143997876692230165),(2190,1153061705292939424),(2191,98966247743509),(2192,1085495068914892973),(2193,132506520928429),(2194,139101174472881),(2195,140204712665241),(2196,70126147015732345095528584),(2197,67623992074276),(2198,10773389469341865779204),(2199,4868370109736605151514842136494226),(2200,508960090515578897),(2201,1906761930002791852081350944415765),(2202,8264965585124260053044),(2203,563009333223759925),(2204,819738700769837077),(2205,9445872513898734067886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5284ac2a31c91 0x222c3a5835904fa 0x433c47f80ef1d8e 0xbac48a50bd833a) (w 0x11b4237801d043e 0x23fc07d89970566 0x417485e828f2216 0x1834050844f130a)) (q (w 0x3a222c9c76b0b26 0x3924453476b862a 0x1dc43f48877076a 0xa3414982b9003a) (w 0x3bc7c4831509ee 0x28447f8491007a 0x2614237846d07ca 0x41763068593089e))) (q (q (w 0xbac00e83131229 0xa3c07d89970566 0x2614236846f20ba 0x23fc248803d1502) (w 0x284227860d0b26 0xe7c51740a1915e 0x164e14d8e4885d7 0x183619f826306f1)) (q (w 0x261672486a9102d 0x417642390bf10b1 0x3cb4802840307a5 0x49c065856b1822) (w 0x56450d50bd8a5e 0x56629784fd15c6 0x20a40c18a7d10a9 0x14402e838d0eaa)))) (q (q (q (w 0xd6c1c7807f03ba 0x6f47328213001a 0xb1414e829f036e 0x56442c832f057e) (w 0x2d485e8843108e 0xecc29788ff01de 0x206422780a11486 0x11a45b7405d889e)) (q (w 0x17fc5a88aa5060a 0x396c72b885110aa 0x2d4427884521e6 0x28402e86d5158e) (w 0x566802908880ff 0x1fe03f8ac7108d 0x6ac55284690b45 0x2d46d382c510a2))) (q (q (w 0x43cc72b88551732 0x2b1c5b7c6d5109e 0x224a563c0a100ba 0x1a4c16a8fc51c02) (w 0x1dec747803f051a 0x3e456980bb0196 0x1fc8448ac7108e 0x3c3c29a844f016a)) (q (w 0x3203fc0a10daa 0x1fc5394ac78146 0x43cc69e407f90c2 0x2d4063884f10b2) (w 0x380406388469c03 0x3f160d1887c9c03 0x24fc63590bd9236 0x3a9a85fc18321e6))))) (q (q (q (q (w 0x213c42c8ea78eae 0x21f463588d6a19b 0x42ac08b90f6a19f 0x6f469e88870536) (w 0x34f61628bc5036e 0x41bc08b8bcd21ed 0x20ac44381db0536 0x40e48678d3d065e)) (q (w 0x3d2a5e6d0bf219a 0x3d341ad8bb50606 0x35cc83180a3014a 0x42f419784670536) (w 0x34f60c190f3127e 0x3473280a51321 0xa6c836832f037a 0x235c86f89c306ae))) (q (q (w 0x3a9c443499190fa 0x3b947ce8ffc9e97 0x3e6c04b862d01ce 0x4ac24a80550ef6) (w 0xe7c1e98185200a 0xa1c41f846f1ff6 0x23bc1ab876d04be 0x119c7538b7b11c2)) (q (w 0x28429a8533089e 0x25e05f829b219a 0x41bc74180a321ed 0xc9c4158e6503b6) (w 0x26447a58ea7012e 0x1fc7008bcd1a7a 0x34f4866903900ba 0x17403f8e01179a)))) (q (q (q (w 0x20fe6d982da812f 0x313451b81db06ce 0x78487a4e01979e 0x25e04b888a9d07) (w 0x21727cec0c71085 0x68c7ce903917d6 0x217c42188710eae 0x1fc02e809710ce)) (q (w 0x1c541a3878680ff 0x421204bc2d105a6 0x32c3b887c92192 0x23fc01e809916de) (w 0x124436a87190816 0x2dba3c3c44f0142 0x1e1e05087871e06 0x1f2605a80c720b9))) (q (q (w 0x21c678190f32199 0x1fc02e87870f92 0x1a5c2dc87f88f0f 0x430483582ed0de2) (w 0x3e6a378c6d50e32 0x424a3e4c6970b72 0x113c24887190816 0x1fe416587c88ff3)) (q (w 0xf420587c50de2 0x13d423784910e32 0x23f449688ff0a0e 0xb2e050844f0daa) (w 0x41845da81cd205d 0x3a9c47788ff01de 0x34f44c88f4b16f6 0xb2c02e80a1179a)))))) (q (q (q (q (q (w 0xb2c438807f0f0e 0x17603f805d0f0e 0x76c05283030425 0xc0e74182db001a) (w 0x2fc40db81571e9a 0x1e1e700829b152e 0x1f2651b815713b5 0x3bc3c387f98666)) (q (w 0x31c165889b11fe 0x1744238f0310ea 0x68c5f5405d80fe 0x174430407f8eae) (w 0x6dc08690aa80bb 0x1e1e14d82c5178a 0x27b2438c9391d0d 0x6dc6f881f51272))) (q (q (w 0x2845cc82c5037a 0x27b675388ac9323 0x119c16281bd10e2 0x26440cd86c5090e) (w 0x2dbe19788ac90e3 0x2d4438c99110e2 0x130c4b4499194e6 0x119c006805f0216)) (q (w 0x28429786c5090e 0x21c643880dd01ae 0x21c44c8819b13d9 0x17c6fd487180ba) (w 0x2184438888a9323 0x2dee13e835a90e3 0x2e8a5e6cdc5072e 0xcc41948ba39cca)))) (q (q (q (w 0x37ee3ab8bcd1a7b 0xe327a5c19b00b9 0x2e647cec2c503ea 0x23fc19c80ef0282) (w 0x21c47a580a111fa 0xd6c7ce4b9980ba 0xb140db80ef0282 0x3d2c5cc8b6f11fe)) (q (w 0x40ca5b7c05d10e2 0x121c23388ff01de 0x27b4006805f0d8a 0x77402f81fa93db) (w 0x37416589ec9733 0x3d2c5b780b501ae 0x2184445887100ba 0x1ebc3f083bc80bb))) (q (q (w 0x91401f82cb83b2 0x125479082d50b7a 0x9141654871889e 0x1c7c7dc840b0b7a) (w 0x113c248803d0682 0x4242165c0a111fe 0x27b62278469073e 0x31345648db30f91)) (q (w 0x32c3bd47c9979e 0x27b483a4b6f8176 0x1a5c04d8298979f 0x28f461d8a5d0b1e) (w 0x1f1436a801b08d2 0x166c00c8d228137 0x214442985850b3e 0x163e285846a8533))))) (q (q (q (q (w 0x14d4299844f0136 0x28402e86d51e1e 0x36a44ed4d2394e6 0x1f2442c4f4b9d06) (w 0x3e7606387c98536 0x24b41f28bcf07a5 0x28429a853308de 0x21dc3e48f9d089e)) (q (w 0x41da5e7c05d1a46 0xf4c8488ffb830e 0x3ff6496846f07ca 0x422404d87a50531) (w 0x3c3c29a8533089e 0x26e05086d500ba 0x28404d80cb02b1 0x2f3c07785931cb6))) (q (q (w 0x3ff204dca7310ee 0x21dc04d87c9018e 0x14d4299805d089e 0x14d4438409b8142) (w 0x21220acc0a10682 0x26c02e815901f2 0x28c3fc80be8137 0x3c1cf80e710a2)) (q (w 0x4054096429988ce 0xf941e98849030e 0x11bc29a8533125a 0x26c050844f016a) (w 0x18d438d409b80ba 0x21dc14d8cfc8ff3 0x26c6918871915a 0x2a5c0db8156979f)))) (q (q (q (w 0x348e51b89c119fb 0x3ff60f285eb0401 0x348a67eca3719f9 0x22b400689c106ce) (w 0x35c06e8a7310ee 0x26c5e78d23816a 0x60c4c88e6a979f 0x17546d3830506ea)) (q (w 0x3294235839b114a 0x113c068877b07a6 0x32068c0fd01de 0xc141ba81831322) (w 0xe7c45285d51b4e 0xf941e9877b001e 0x113c068892d08de 0x56407e83411816))) (q (q (w 0x14d404d8bcf00ba 0x229a068c0a10a66 0x349c7fe88a91692 0xe644568aa3037e) (w 0x1dec285800d00be 0x24b423783e507a6 0x34405a80d701ba 0x564605848f01fa)) (q (w 0x14d404d8bcf0682 0x28402e844f0a66 0x1e448648cb48137 0x1b5447e80ff0686) (w 0x113c248803d1912 0x21f2068c0a111fe 0xf485d40ffa26a 0x264092844f0922))))))) (q (q (q (q (q (q (w 0x396c43b415991fe 0x562652c8a5179f 0x13d462c41598136 0x1244652839f10e2) (w 0x24b423783e5089e 0x26c47f844f02b2 0x40120accd230142 0x34427a83d30196)) (q (w 0x26423586d51e1e 0x28447f844f08de 0x113c24889790816 0x2d47ce40d18142) (w 0x56489c844f08de 0x26c068844f08de 0x11a465a40d180ba 0x27482f40998132))) (q (q (w 0x13d47cd85b90d2e 0xd0c2058099125a 0x1b5447e89791e1e 0x113c248803d1912) (w 0x266050805d11fe 0x6c01e80c721dd 0x34447f844f0922 0x276c51b409d8136)) (q (w 0x42c462685b98672 0x124446d88e913da 0x164c72d83e5089e 0x21c605088ff01de) (w 0x421c78587e307a1 0x1f244388ffb2122 0x113c248803d1912 0x26c04c815911fe)))) (q (q (q (w 0x17404e892d07ca 0x381a1e8c0d10142 0xf4443b47c9837e 0x415414c885887a3) (w 0x407482a4299802e 0x409c3c987810632 0x113c248803d0ede 0xf4414c88768f27)) (q (w 0x24b41f2879302b2 0x26c47f8099013a 0x26606880a100ba 0x23fc04c80f31091) (w 0x26c165809b02b2 0x3d1a02ec86100ba 0x26635f8e771672 0x235c469819b16bd))) (q (q (w 0x6746fd409b9122 0x34603f888a813b 0x113c0acc0d308dd 0x211a165c05d0533) (w 0x15f21e8c85900fe 0x226a3c9c7530876 0x229a438c75f0ea6 0x392451e8771204a)) (q (w 0xae41468293003a 0x11a402e83151f12 0x22b406883e50fd2 0xb2c29a810d0a16) (w 0xdca068c0a10a66 0x42348118f271886 0x344882805c925b 0x27b6540805c81a3))))) (q (q (q (q (w 0x1dec51e902511a1 0xa34149801d1c92 0xf4c18a8f890572 0x3b9400783a2947b) (w 0x294468800d0c5a 0x2ed40bd81cd03c6 0x28f404d889106ae 0x3c1c3db87d30142)) (q (w 0x121c362810d1d0e 0x26e02e82a908ce 0x26c0cd8a3d1121 0x149c02e846907ca) (w 0x14bc08685350a66 0x3444f691050142 0x26e43b82cb00ba 0xae4111801d2259))) (q (q (w 0x199a052c3170dee 0x24b41d140d18c6a 0xae43478291003a 0x11a402e83151f12) (w 0xf943db87d30f8a 0x5ee05085330a6a 0x5c00e908315f9 0x1748329079200a)) (q (w 0x14cc1f283d308d2 0x213a1d1c0a10a6a 0x14bc0bd83a307a2 0x27b404d82cb0142) (w 0x113c881884882f7 0x5ee02e809b02f6 0x5ec42283a32205 0xb2c02e844f0136)))) (q (q (q (w 0x3543b890c88137 0x5ee237846b0182 0x1f1c37880a50691 0x43243e187c50f42) (w 0x1b54787846909ea 0x25e4205817b0492 0x2962278491007a 0x430406080d51505)) (q (w 0x29450d846d1d0a 0x12444bc803d0492 0x113c36a88fd11fe 0x29604d805d0142) (w 0x11ba0bdc5ef1309 0x17422788ff1eee 0x185487442cb8136 0xae21d1cd450bea))) (q (q (w 0x432c099801d06e2 0x113c84780f320e6 0xf4601e83e508d2 0x292a378c54b07b5) (w 0xf47c4876b07a2 0x113c248805d0142 0x3faa1e8c09b11fe 0x157c477893f10e2)) (q (w 0xd223b5c88b00fe 0x1b74438c7b10f8e 0x1c6438f8c45043a 0x100c20590ad0cd2) (w 0x13dc3b58b8f1f36 0x3bc248803d07a2 0x26c050844f11fe 0x29616583e5014a)))))) (q (q (q (q (q (w 0xb2e7b481cb03f9 0x27421e8c1b50569 0x298c451436186c2 0x29402e84f7889e) (w 0x1dae3d587e8814b 0x29443b492d83aa 0x26c89988fe814b 0x294227846d2206)) (q (w 0x16ec1de409b80ba 0x1ebc38a87e10d2e 0x123c04b82d305a2 0x7451740978a6a) (w 0x29623782b507ca 0x25c24a80fb01a6 0x442c14785330a6a 0x26c02e80a1089e))) (q (q (w 0x1ed41a390b0927f 0x7410f877b0ee2 0xf9474482b52182 0x3ec0ac898588d2) (w 0x49449f8a5b11fe 0x284227910b051e 0x2920acc09b00ba 0x25c24a80fb223e)) (q (w 0xaa405085330a6a 0x26c227910b051e 0x261414c409780ba 0x3c0c52d88ff01f6) (w 0x442c1478159012e 0x26c02e80a1089e 0x26e29788a2812f 0x174227809714c1)))) (q (q (q (w 0x25e13c839280bb 0x2072050c10d1c99 0x253c05040a58536 0x1ad40868a5282b3) (w 0x5660ac88d510ce 0x9e62f88d610bad 0x215a14ccb390ba5 0x6f46d9481d818e)) (q (w 0x24fe35a8a4114a6 0x14bc0ac911f103a 0x3ad20acc05d016a 0xf6432a49858bee) (w 0x1196356873708ca 0x27b647a8bbf1039 0xb1c5298a0b2235 0x2b542324a0b816a))) (q (q (w 0x1d045c181e30b16 0xd8c6be8f87014a 0x282c4138c19172a 0x1ad45208ac9037a) (w 0x119c14d8e5b13da 0xdbc05a805d090e 0x1cd46c040a58a4e 0x78c35282a30e6e)) (q (w 0x276c1078dcd0e82 0x4348888e81137e 0x1ad41b591011d06 0x2944378873223e) (w 0x17405a852702b2 0x56602e88aa814b 0x56435a822114a5 0x1dda052c0a5016a))))) (q (q (q (q (w 0x294430420f81ee 0x1ab4056800c814b 0x44543c342218b16 0x22641ab881d1d02) (w 0x218405a893f016a 0x1cd674c882a88cb 0x29602e80a508c9 0x55a232cb2111e5)) (q (w 0x8823c3c29b1592 0x8860ed81e31472 0x6f43c38d7705ba 0xa6c72d8a41057e) (w 0x55a3c3c1590d6a 0x22b240ec2d91d2e 0x76c51b886f9b36 0x39c561881d05ba))) (q (q (w 0x119c3c380a31dee 0x1e1e0ac86b50536 0x162c0548b890d59 0x2a5c05f80e7036e) (w 0x24d44378a371586 0x2e1c17081e114a6 0xa6c23387870b26 0x22ba3c3c1590d6a)) (q (w 0x2b2416e893f86c6 0x1ad411086b50536 0x6f414d82bf1cb6 0x24fc6bb42219482) (w 0x88614d8ac90442 0x39a499c0a31265 0x20760518933103a 0x2074499cac30019)))) (q (q (q (w 0x28c35a829b05ba 0x24fe53988ac903b 0x88440e81db146e 0x119c0ac8787014a) (w 0x1e1c11080a31266 0x444073481d82b2 0x20744f6c0a3000e 0x1e1c0ac84670442)) (q (w 0xafc51b83008443 0x245c1b588ae903b 0x84c5d0800c9417 0x2a5c05f81b70b16) (w 0x8845054a2f9586 0x1192110c1590f0e 0x418c232478798d6 0x28c4f6800d01ba))) (q (q (w 0x17444c878708ce 0xd3c4ed4465889e 0xc0a505c32d1056 0x6dc855834f0d32) (w 0x11945058bf1152e 0x17422788990f0e 0xd3c68d43038536 0xa6c15f8ac91056)) (q (w 0xa6c39a44658d6a 0x28c4f689330e6b 0x1ad4233888b08ca 0x2c8444d44658606) (w 0x2074517844f146e 0x7845c389170b26 0xa6c18186b505c2 0x1cd480090aa8f0f)))))))) (q (q (q (q (q (q (q (w 0xc0c35a84650f0e 0x2184052829b0442 0x8867c88202814b 0x2ce420f82130502) (w 0x17c448c881704b2 0xb8415086a905b6 0x17c453543038d6a 0x1e1e0dd86fc88cb)) (q (w 0x174a499c52f11fd 0x102456949ed8c86 0x9d41024a0b9e1a 0x28e62a58792945f) (w 0x209438383f10af9 0x28f6370873d0a9a 0x1c1413a86490d09 0x1d4c6a24a5b946e))) (q (q (w 0x18542fa85ac94e7 0x2dc437e82129587 0x8141268a371cc6 0x202416246fd8402) (w 0x17c08589409013 0x17e43ac86d095ab 0x2e8628586f49707 0x22bc60cca850daa)) (q (w 0x13045c18d490b1a 0x2b5656a800c98b3 0x371262ccc591159 0x31640ac4ca586b6) (w 0x2b165628aa498b3 0x50265ac4fd0df1 0x173616089910b9a 0x2a147a1805f13c5)))) (q (q (q (w 0x37437a800d0bfe 0x1b542c685cd01ae 0x8ac41745cd8336 0x1d6c542422b9b9a) (w 0x8ac15d86f5179a 0x3674445819b0b9a 0x13fc297893301de 0x16340ac86d51146)) (q (w 0xb1418286fa8457 0x3abc54284ff0b9b 0x2c8268dc58d0d5e 0x6ac61a4d23816a) (w 0x3abc4548d231a36 0x8ac45788a30d5e 0x8ae62c8159089e 0x22b262cc0651df1))) (q (q (w 0x1d6c314422b8456 0x8d41fb86cb066e 0x16bc2d6869f053a 0x17dc6d38b730582) (w 0x25a268dc8a5037e 0x238c02f8d9b0216 0x2ab42d64d61801a 0x172434d85af1afb)) (q (w 0x13046a48d610bee 0x11b22e4c4670abe 0x17244518d6189fa 0x346c05a80d701ba) (w 0x17260ac822b089e 0x8ac2e481bf1149 0x130469b422b915a 0x346e1a089ce8b93))))) (q (q (q (q (w 0x14bc44588a9114e 0x202269bc8771146 0x13fc0c7873915d2 0x34dc451888b115e) (w 0xb1419785f90be2 0x3606160869f0b92 0x77c100805f04f1 0x369c69b88ae9b4f)) (q (w 0x360456586cb0e72 0x28dc197869f0b92 0x121c1628b730582 0x1c1c1f88e169597) (w 0x130456a4d81904a 0x113c40c88a295ab 0x37456a80b51b4f 0x339a565cacb01ae))) (q (q (w 0x35ea6e2ccd10c4e 0x13fc0c7836d15d2 0x34dc4578dc5146e 0x228c56581b71116) (w 0x2daa69bceef0b92 0x8ac69b87510336 0x15a25b5c0a502b2 0x36744574d378a5e)) (q (w 0x1d4439c88a31116 0x17245b585f10d96 0x5222e4c1590456 0x1d3c36881f9033a) (w 0x22bc6ce88a3129a 0x1abc5e2832f1116 0x5641158acb0b92 0x1d4465245c9814a)))) (q (q (q (w 0x22bc4518d9d1116 0x2b547778dc5129b 0x2dac357894c96d7 0x172406b82bb15aa) (w 0x8ac56581bd036e 0x1bf22e4c0a502b2 0x253662c86fd837e 0x17242fb8acb8baa)) (q (w 0x41c2115c22b02b2 0x3f6c44545c98c5a 0x229c45688a915ab 0x2dae3ac875d10ee) (w 0x1b2c2fc8c191159 0x2dae0ac80a516d6 0x1d744568d9b1115 0x5645b585f114d6))) (q (q (w 0x2c962fc8b2496d7 0x1a94598833905a1 0x2f1607c82c1051a 0x113c47f8fff1415) (w 0x11bc1cd80f90abe 0x2a142278bc5016a 0x22bc3a18849115a 0x22ba505c877164a)) (q (w 0x282c4524bc59d6a 0x8ac0ac80a516d6 0x228c07c89329417 0x11b405a85cc96d7) (w 0x22b44518a8509fa 0x131436785f9089e 0x56424384671416 0x2d449f45cd8456)))))) (q (q (q (q (q (w 0x17362e6869f0582 0x2fd249fcc4301a1 0x2b4a505c5a308d2 0x3e4096812f20a6) (w 0x43243c1846f073e 0x262c29a8a0b0dea 0x17c4535875d1116 0x113c36a8d85114e)) (q (w 0x17c46c288a69417 0x2a1450588af1d6a 0x21dc42488ad1152 0x6ac1158159014a) (w 0x56459288a50b9a 0x412c14b86969417 0x23fc1da853307a6 0x1b5407c844f15a6))) (q (q (w 0x16142cf839b073e 0x212445688af114e 0x6ac11580a510ee 0x282c35886af0b9a) (w 0x22a214bc8a502b2 0x22bc3578eaf186a 0x22b445180f91266 0x56405288771092)) (q (w 0x8ac14b85cd0356 0x1d343684297914a 0x68c75345cd8bf2 0x29ae3588e209417) (w 0x361260cc1871235 0x282c4454ca58356 0x282e43b80c71832 0x228c7208933115d)))) (q (q (q (w 0x212407c8a0b098a 0x294243846710ee 0xa5e14b822b02b2 0x11944018aaf0b59) (w 0x6fc2fb85890f92 0xfdc59286288f93 0x16bc2d6869f046a 0x17dc5b982c1058a)) (q (w 0xb45564933837e 0x22ba505c5af0b5a 0x222c43b88ad1fb6 0x1b2c3ae88a71152) (w 0x24cc505869b164a 0x1f240df85f7130a 0x282c16047c988ce 0x1f224c2c69b0d3e))) (q (q (w 0x1b3c36584c50e9e 0xa5c2fb81bf130a 0x564052848708ce 0xa744c340a58456) (w 0x4c2115c2bf058a 0xed424b4297a02e 0x1a6436547c98a5a 0x17024c3c7511b3e)) (q (w 0x3e82556c63103a2 0x2944304aaf8c0a 0x2c96122871a814b 0x199a6cbc1871b2d) (w 0x2f0a6cfc66b080e 0x13045c14cd999b2 0x296e21d8a5a9bf7 0x25362ea85f51299))))) (q (q (q (q (w 0x191c10182530e65 0x3bb41958a371a06 0x385e26e851c9c0f 0x3aba710c1bf1fa5) (w 0x18741ad4e638d5e 0xcbc735c38f0e12 0x3bbc44582890d32 0x271c09d911c9d0f)) (q (w 0x340c110413b865e 0x5ec1508919083e 0x34a2110c1e31c92 0x342744c317156a) (w 0x18ac0764e9784c6 0x3abe0f183029d33 0x37f2772cef91281 0x96c39b4eed8672))) (q (q (w 0x78c13c4ef782fe 0x3c1e4a88eca84f3 0x3dfa785c01d13e5 0x1a6c2d74f4382ae) (w 0x3dde2f888a69e8f 0x2462797c4fd1e5d 0x78c72482db0e4e 0x3e7659a800c9eff)) (q (w 0x7aa7d0c5f11efd 0x3fee1028201049a 0x30da7fec5f70d9d 0x407616990158482) (w 0x292643cc870c1d 0x14bc45750259502 0x409681288aca04f 0x3b2251ac1931469)))) (q (q (q (w 0xf6a1c0ce650702 0x83469a4ec98876 0x3a442b350339d8e 0x3e4621d8f909d23) (w 0x9e2829c43f0b01 0x212213cc11d0d6a 0x243443b50559bf6 0x417e2fb82fea0bb)) (q (w 0x299a830c0f910ed 0x276c69a4a6786d6 0x34d6457836b021a 0x1b32831c5f70d95) (w 0x3ddc368506592a2 0x41b623288a6a0d7 0x22ba837c62d1d6d 0x17dc36850738896))) (q (q (w 0x41e64a888a520eb 0x3a62784c3b71e11 0x742374e998766 0x2f2a841c2b52196) (w 0xe6c1754bcb832e 0xbae7c4829308de 0x421605280cd089e 0x292843c7772045)) (q (w 0x1a3c38c4f899f12 0x113c17586331f12 0x23fc07b80a5019a 0x4234811871c9f13) (w 0x113c237839f0eee 0x1b6c07b80f3019a 0x3e2605288ff1f12 0x2bb2844c33b21f1))))))) (q (q (q (q (q (q (w 0x423e35b864d06da 0xca478ac35b1e29 0x42460cd8bcd0662 0x424e53986a11585) (w 0x2b0a855c6231305 0x40cc4b981bb0d52 0xf6a819c10d2202 0x42c621d90ad887e)) (q (w 0x336a85dc0150571 0x228a66dcbeb0dc2 0x40940ac90bd8e9e 0x5643a8888b1b3a) (w 0x409439c88af204a 0x173445450bf82b2 0x433e06980a4a19b 0x17409289512199))) (q (q (w 0x4336424902502b2 0x22a286fc2ff10ed 0x433470d88771e6a 0x2bac8128159014a) (w 0x26cc43b50cd814a 0x437a872c95121c7 0x3dc8244f779eee 0x113c82f88a5210a)) (q (w 0x14cc29a90bf02b2 0x42161348f52a093 0x21da876c33d0686 0x3ddc02e90e52092) (w 0x22927bbc159217e 0x42fc0ac905f1f12 0x43947bb8877219a 0x3dde85f815900ba)))) (q (q (q (w 0x3dda4e5c0791395 0xbac83c4f779b3a 0x14cc70c80f901fa 0x56402e844f0a6a) (w 0x3ddc05290cf217e 0x25444e7906a85d7 0x56402e82eb1e06 0x3ddc1a090cd217e)) (q (w 0x14bc68d906c85d7 0x5648668f7705d6 0x34d426242eba17e 0x439479a89b30abe) (w 0x174243846710ee 0xbac85f902502b2 0x26cc84c84c49a6b 0x21dc092848708ce))) (q (q (w 0x40940ac90bf05d6 0x1abc83249b39a6a 0x113c531805d115e 0x29417590bf02b2) (w 0x2ffc19c8f8c9a6b 0x3c0c29388af0d5e 0x29417589b31a6a 0x56685f8159204a)) (q (w 0x3992175d0911115 0x2dec1c849b38dca 0x34d6227881896f7 0x34f45bdcb7b072d) (w 0x3dde4518d3d8346 0x294575888b217e 0x2dee0d18b7a9f13 0x2732812c0070759))))) (q (q (q (q (w 0x1241e449cd849e 0x124c0778b8ea093 0x41966df8904a0bf 0x1b84397842317fd) (w 0xe541948276a0d7 0x2d861ab819f16c2 0x2f0a836c25705b5 0x2ffc1b68a372156)) (q (w 0x42ae30e8904a0f3 0x222c7c485dd1599 0x433e4a886d0a19b 0x157c24384670989) (w 0x177417587510da2 0x1b1486787511f12 0xbae3a88f890bba 0x3a1e1978e8717f5))) (q (q (w 0x494227911f1031 0x3a1e3a88e86a19f 0x4334175858d219e 0x433c3a88f76a19f) (w 0x269619789a49eef 0xce41c881831235 0xa3c1598f8d060a 0x1d4435a8877019a)) (q (w 0x21a2175d0cd05d6 0x26944304e879d0e 0x3ddc175869f1d0e 0x22ac175c88b219a) (w 0x3aac8558680934b 0xe3a743cb9f0c7e 0x39e43f14f7784e2 0x42ae227846d1d22)))) (q (q (q (w 0x102c38c86d30e15 0x13b427d84ef1f36 0x290c47f803d2156 0x2122866c44f0a5e) (w 0x399410150cfa122 0x354e3268d52a1cb 0x43be46985e5119d 0x7f2879c64d0ba5)) (q (w 0x6fc3c38e65153a 0x13da87bc5891d7a 0x138227bc8610eae 0x1d544d284f721ee) (w 0x229c7c485dd219e 0x433c3aa88a889ef 0x13dc4d2805d0bc6 0xa6614c85d689ef))) (q (q (w 0x78c6b9834f1cd1 0x24146a94f898536 0x1c326a9cbad0662 0x35cc1a750cf8c4e) (w 0x440e3458b1ea1f3 0x2fac4ed81831515 0x13bc8528718a20b 0x11b43478a43073a)) (q (w 0x113c4bf90832196 0x25e1ad8096873b 0x1a2575caeb10c1 0x8841018f690086) (w 0x2a3443b88a317da 0x4942438f03114e 0x2fb6144805d0bba 0x268c34485111d91)))))) (q (q (q (q (q (w 0x228c77088a50c2a 0x17741448bed0bc2 0x3c0c44149a380ba 0x268e4d188d300fe) (w 0x3bfc1ad4aeb95d6 0x91c0c1856909da 0x23725f6c289071e 0x220c05f8f8917b6)) (q (w 0x2fb602e8bed1e06 0x234a852c0f91f89 0x2fb44d150cb96f6 0xd547bb49a395d6) (w 0x43ec87f886b0132 0x21721aac125019a 0x60c0964aeba19a 0x25fc83b8d6697db))) (q (q (w 0x2fb407b80f31eef 0x2fac0c1856909f6 0x1794781835515d6 0x1c4432c805d0bc6) (w 0x13b48528a5695d7 0x295e227846d11fe 0x113c7bb850908d9 0x60c09680f701e6)) (q (w 0x2bac52b850997d6 0x178c32c871106aa 0xd56781805d0bca 0x177447d90f717a5) (w 0x2fc7c488da94af 0x178c32c835514ae 0x268c781805d0bca 0x21ac743887286ab)))) (q (q (q (w 0x2bae4b7838e9347 0x21da5f6c1831871 0x30e64578cdb1e06 0x30e2743ccdb115d) (w 0x165c4bf435586aa 0x218461cc05d132e 0xd6c7648a009eef 0x68c77a83930a22)) (q (w 0x119c45182891dc2 0x1742ee8125090e 0x432c1aa852f0a4e 0x21f2500c3550a5e) (w 0x31c81c850916f6 0x1742f283550a5e 0x31c81c43559402 0x3a1c43b450989ee))) (q (q (w 0x13dc4d283550a12 0x76c16542eb85d6 0xb2c7bb88768597 0x1742ee858d1cca) (w 0xb2c43f4355818e 0x10c04480688a13 0x2d7c4ed82031ed2 0x21dc344834f03b6)) (q (w 0x49481c85090c2a 0x226063805d0bba 0x25fc1cc8fdd17c9 0x4412500c05d11f6) (w 0x280442e4b7b869e 0x1774781850916f6 0x3f740fe4b7b80ba 0x1742ee8a0103b6))))) (q (q (q (q (w 0x3fc03f885c9403 0x14bc81c85091402 0xd54732808916f6 0xc1402e85dd175a) (w 0x49407483290662 0x22619780c708ce 0x16342ee89a317a1 0x3994165905d0bc2)) (q (w 0x3a602e85dd0b1a 0xc14197890d10c1 0x1a0432388ae81ff 0x354c47d42cb8c2a) (w 0xa8c5c243559112 0x10c15c800d10e6 0x80c4ed8f690356 0xd541a781db03fa))) (q (q (w 0x3fc73285090596 0x1742ee8bad01d2 0x31c1948331060a 0x26941758089065e) (w 0x78c5aa408989ee 0x5e481c8c7b06ae 0x4942f28bdb11a6 0x14bc6b240e980ba)) (q (w 0x3fe09290391e06 0x16dc1ce8c1f10f9 0xecc841868f0e32 0x23fc24880f701e6) (w 0x218404d805d089e 0x1bbc07480ff0a72 0x1d5c3aa89a509ee 0x3c0c63d409b8112)))) (q (q (q (w 0x2f6c4698f890a5e 0x17427b86ef0bca 0x2243ab8755134a 0x178c46d40e98136) (w 0x2fc7c480ff91ba 0x26c0748b6b14ae 0x1d544d2805d09ee 0x22ba074c0890eae)) (q (w 0x22604481798e7e 0x22404d832f01d1 0x84c54e90f28113 0x224445409b8d6e) (w 0x3a6276846a8113 0x1c3c165c61d0425 0x1c2c35086e51972 0x1874114868085d7))) (q (q (w 0xe7635f8f4486ab 0x34fa27bc6490cfd 0x73474c45098cda 0x142630e85088a73) (w 0x35c233fc36512c5 0x195457648db8bce 0x258e2938c50921b 0xac24d1c10d028d)) (q (w 0xf8c60449a59332 0x295e14889a69403 0x24325aac3f11049 0xbcc19a490da0d6) (w 0x2dee835909c96d7 0x34125aacb550e0d 0x18bc7eb4b8584c6 0x43480f8a1297a3))))))))) (q (q (q (q (q (q (q (q (w 0xf0c2eb4be586d6 0x307e14d8e9c8787 0x2b9a6b2c6b31ead 0xa6c7c24ae78966) (w 0x3a1e2578fbc9ae3 0x28fa656c73d1959 0x12cc7d94a3f8e96 0x32e635f8cb89dc3)) (q (w 0x184266ac55919a9 0x178c5c84611843a 0x3d1635d8f869723 0x3efa7abc6c11fa1) (w 0x1d244fe4f778d82 0x258639d896093fb 0x3f92284c6770a11 0x2c0404f858a8e))) (q (q (w 0x2f360cd8bcc8103 0x29327c3c5eb21ed 0x1a9464f4a4d83a2 0x25de1638976993f) (w 0x336a7d9c3451951 0x17bc1104cdb8e7e 0x296e3a98a5a8443 0x1b442d28d8d075d)) (q (w 0x12ec34e847d07ee 0x2c8c34c85170e0e 0xc8c7c145a58e9e 0x3e1625b8f849f07) (w 0x395a040c3d90101 0x1d5c69e4e578346 0x25de38889769a7b 0x395209dc73f0275)))) (q (q (q (w 0xd9466b4e558d62 0x3efe370836d1f7b 0x19a27e8c54d20f1 0x3d3c0d94a019402) (w 0x3f5e4ee88ae9e9f 0x17740ac4fdd8bee 0x3f5e0448fd702b3 0x1c2c38786e50595)) (q (w 0x119c76788768597 0x2240928159090e 0x3f963a790de9d9f 0x3b3e04481591d9e) (w 0x22280fc3ad0b65 0x3c1c43e50399b3a 0x5647f28ecf2072 0x1b42767cfd70112))) (q (q (w 0x222783c951217a 0x40e47834d979b2e 0x5647678fd71b2e 0x14446c04d978112) (w 0x1a941724d818dc6 0x365c4554ecf8d32 0xe64874870c9b2f 0x206c31d4f0789da)) (q (w 0x3f5e2a690a09037 0x1b848478fbd1d55 0x30844c14fbd8e76 0x3f960c3812c9843) (w 0x18f2800ca372001 0x31c424463d9512 0x8ae51b822a9513 0x113c4bf8f0708d9))))) (q (q (q (q (w 0x3c1e6cb805d0bba 0x1c7c4e283711569 0x100c205856b0e32 0x14bc2498a43007a) (w 0x13bc7cd49c5889e 0x124c01e90ab09f6 0x14bc52189c5089e 0x14e438f44ef889e)) (q (w 0x13ee2978a431f72 0x3a630a80e90e19 0xc544bf8ab30571 0x271602e85dd01a6) (w 0xb7a55ac34109f5 0x13ba82ec69b0d52 0x1742ee844f156a 0x41de82b88ae89df))) (q (q (w 0x187e681861f0135 0x36ac1b28e6d0aa6 0x1b8439d8eab0c7e 0x365c02e85dd115e) (w 0x84c30e8bc8a0f3 0x3aac6e183651a06 0x41e434d88af0e76 0x238c2f088eaa0f3)) (q (w 0x42ae2f088a6a107 0x229485ecd9700ba 0x264c46850cba0f2 0x16d427788a29327) (w 0xb9419c871ea19b 0x175c07686a90c56 0x290c24983b301de 0x219c86fc52f0d7e)))) (q (q (q (w 0x78c02e85dd089e 0x39bc2d050cda19a 0xf4c345839b08d6 0x1c7c7aa871b055e) (w 0x309c1228e0b1e3e 0x302c06a8e791e6e 0xd0452f8c392216 0x16d422784ef10fa)) (q (w 0x217455a886689df 0x233c55a887e8b43 0x177422785a109de 0x22486590cd00ba) (w 0xc1417544ef9b2e 0x11b42cb84ed0572 0x1742ee844f12fe 0x1d4c0698d970d7e))) (q (q (w 0x30e2175c4ef10c2 0x365c175887701a6 0x43411042eb90c2 0x42f417588a489df) (w 0x271404442eb914a 0x29fc34445978b12 0x349a2d0c37b04be 0xc141cc82b90356)) (q (w 0x18542278f0708de 0x16de2db8490938b 0x21841758bbd1389 0x108c27183da85d7) (w 0x1cec66189611a7e 0x162c8418efd1976 0x3c8a271c29b20ee 0x2b4c098852d202e)))))) (q (q (q (q (q (w 0x32c0ca8f0301f2 0x359a4b0c44f0176 0xe44b083df0bc2 0x3e456981310ada) (w 0x6c02e80bb032a 0x2586227846d08d6 0x271642885e110a5 0x149c67b80671c0d)) (q (w 0x10a42b68567032e 0x8ac13a86470d0e 0x11b405a8961138a 0x1cec4c98f39216a) (w 0x113c27190792106 0x365c044805d0bba 0x113c86f44e385d6 0x78c6cb805d0bba))) (q (q (w 0x21da4b0c4e31146 0x1742ee844f156a 0x25844518d970112 0x40e44c9496189c6) (w 0x25842718d9700ba 0x25fc6e1911a89c7 0x253434d80e9146e 0x2b0c3508d270732)) (q (w 0x138c175844f037e 0x25fc6ce911881d3 0x6fc693839901d2 0xbac04484e3129a) (w 0x28dc60d82128113 0x138e85588a481d3 0x399c7b68f910d0d 0x190e10882750c86)))) (q (q (q (w 0x3bac77f896181d2 0x1d4c2ee844f090e 0x365c02e82eb0112 0x8ac106864292ff) (w 0x121c271897f016a 0xbac6cb805d0bba 0xf6a321c0890ea6 0x14643508b6714b6)) (q (w 0x6fc8498ac30a22 0xbac04487530c86 0x3fe5ed80fe8113 0x172175c6a10e15) (w 0x14660448d9709c2 0x21aa04cc2590131 0x22a2321c86d0bc6 0x178c453497f8112))) (q (q (w 0x22a24bfc97f1327 0x165c28c49939326 0x38622cbc8611b2e 0x178c4544a5b81de) (w 0x1742cb899294ff 0x422a044cd970112 0x31c28c80892022 0x1742ee8acb1092)) (q (w 0x25fc04485191b2e 0x4b2044cd9700ba 0x3dc096451981e6 0xae40d8880a8b2f) (w 0x10f42bc497fa11a 0x2ad61ac906a887b 0x1212561cd5312a5 0x14bc64f402b8056))))) (q (q (q (q (w 0x1b84411892a9597 0x2ef676b856a9047 0x140c3bd852f07a6 0x30025edcc8d09e6) (w 0x306e2b38e9108aa 0x30e63a9873b11b1 0x408c1ba8b8506f1 0x327e03e817e970b)) (q (w 0x1f40bf84170125 0x18841d285b080fb 0x88c10b866a9977 0xe444e683969987) (w 0x33de2f882fe939b 0xc0e0f18fa10605 0x7f47b482330395 0x82e1058cbc8397))) (q (q (w 0x32f6545901b05c9 0x3e5a127c24f0425 0x1d442324d278b12 0xa340c38cbc9acf) (w 0x1afc65ec3150566 0x9a48114d9d83c6 0x381e0e08af29b87 0x246456f4e678b12)) (q (w 0x1c6419c862b01da 0x14bc86f868d120e 0x6e471d4adf8d7e 0x47408b800d02ae) (w 0x26604c8f8e9c77 0x36764458d9d10c1 0x25fa683cd070e19 0xdc44bf4e6f9a0a)))) (q (q (q (w 0x83a748c3431cf3 0x3b9c1b8812d01e6 0xc643dc420f8566 0x370c1bd4eeb8612) (w 0x1b6c26d4dc386ea 0x1ee226dc53308aa 0x341a781c30d063e 0xc143b64d07860a)) (q (w 0xe040fd81ab0572 0x4bc0c1805317d6 0x3bc5da476d825a 0x21840f186bf0eda) (w 0x354e6a98cda8edb 0x167a3b6c76d1b39 0x81c6824d9d802e 0x21da5c2cb851b86))) (q (q (w 0xaca3b6c8490eda 0x1aa47344dc38522 0xecc31583390bb6 0x124c24b897b120e) (w 0x2d4c24845db8d7e 0x2d4e38f89070c56 0x3c843158fa51f75 0x3c1e07c902901f2)) (q (w 0x405c10f82e72031 0xb4c77d8ab90482 0x3e414789971f1a 0x397c29c897a9eab) (w 0x3d54430453994ee 0xdea3b6c5b50eda 0x3db618982b9042e 0x14e629780f90a71))))))) (q (q (q (q (q (q (w 0x2bea3b6c76d1091 0x241c27d4f91a0d6 0xfc24b44fb8a5e 0xf6a7cbc0fd05a6) (w 0x3143b64fa5874a 0x2b7e0f18ade8edb 0x199a808c19506e9 0x1db4430502987c6)) (q (w 0x17c418182fe8edb 0x40e653e882e8607 0x97283bcd671115 0x77c139807b06da) (w 0x18ac50942738c9a 0x42d617a8334a0f3 0xebc01480250119 0x3f41318f36811b))) (q (q (w 0x382e70c8e0b14be 0x76285ec76d1091 0x1dbc3d49043184e 0x3eb2865ca5f0682) (w 0x3a645214fad88ae 0x2874483871f039a 0x392274cc3410a5e 0x37c18a8a091ca6)) (q (w 0x4252729d0bd016a 0x2f43bb5095820e 0x394c05090bca19b 0x228c85e808912ca) (w 0x26468382b29ca7 0xb6c722828d0d4a 0x1afc0f189e905c2 0x37c05a84bd0a2e)))) (q (q (q (w 0x352a4f4d0bd021a 0x32683c4bd0d7e 0x117c3558d071c9e 0x43425e8d431752) (w 0x2ed24f4d0bd13d2 0x2244683c10d03c6 0x218485e8e5313d2 0x36406f8ee493d3)) (q (w 0x12f4722ce4d097a 0x1d5c4e64e4da17a 0x36406f8936939b 0x340128148926f) (w 0x2ea422f8d43033a 0x42c85e84bd126e 0x2ae2726ce4d217a 0x33c7054e53862a))) (q (q (w 0x386407d83151572 0x3ee46c88d30b6a 0x286408589651eb5 0x2244b24e0b8336) (w 0x2247058db692cb 0x3b7c0064ee592ca 0x66c4b28ee5020a 0x264404488911c16)) (q (w 0x3ec448819b1c16 0x224726886710fa 0x42b207dc9e9217a 0x145c2c081ef1002) (w 0x6744b2c753097a 0x382e85e80fb13d3 0x13be24384ef2179 0x432a726c1e31d01))))) (q (q (q (q (w 0xa3c55c82b10032 0x386460580fd062a 0x13bc43e85b50682 0x1b9430e809689df) (w 0x1dda04bc70b0e1e 0x2242772c0bd019e 0x42f427790d12122 0x13be07d8e0b11b2)) (q (w 0x13bc43389e92179 0x3b9478140fb81f6 0x3b961a084fa89df 0x3b9a55ac6bb1569) (w 0x4344b850ad819e 0x24340b889daa197 0xd7c35d8beb21a6 0xb4c18f9014a1bf))) (q (q (w 0x43ce062891aa1d3 0x62487990df1105 0x254a87bc855112e 0x19145d683db0a26) (w 0x3c6c39950fb8c8e 0x43ee67d835f21f6 0x208c38581510669 0xf6c34e851309d6)) (q (w 0x33ec78d8dbd0e62 0x43ec44550ff8dc2 0x442e07c8d92a20b 0x43cc4448a8b13b5) (w 0x2eb41ad80c50312 0x43cc575510d8662 0xa2442d910d0312 0x139c0bf4aeba122)))) (q (q (q (w 0x1f603d807d02ee 0xbac07486992165 0x5de19789b91dfe 0xbae197858d17f5) (w 0xbac46e8dbf1ecd 0x156c83587330ca2 0x257c289851b07b6 0xbae1af90fb10da)) (q (w 0xd6c35281b70579 0xcbc14484111cd6 0xbae175887309cf 0x335c1ed83651b79) (w 0xcc44828ed086cb 0x187411486849b7f 0xdb473f4e6b882e 0x1a845b34ed18dc2))) (q (q (w 0xe8c3718fa49ecf 0xfdc24243a39a8a 0x24ae370892b104a 0x28b24b2c1a712c9) (w 0x191435d8d3f1cd6 0x351629f8daa9a7f 0x1a8c1978bef1905 0x2eb41654bef9372)) (q (w 0x3e345f6812c8597 0x2bec1d14bed81f2 0x340c71582129907 0x185435086e50f0e) (w 0x38ac5d64e6b8bea 0xc142554e2b8512 0x36ba887c70b2167 0x77c076511186ba)))))) (q (q (q (q (q (w 0xf2435686c30bde 0x240038583054e 0x120c1cc83af0b36 0x17f418282b3016a) (w 0x1b8c22e8d410e16 0x1b0e108851707ae 0xf6c30d843f0d09 0x72a342c2890d86)) (q (w 0x145c3718d410cda 0xacc06288488397 0xf6c30d8d83060a 0xa3c34282570396) (w 0xb2c4b28289090e 0x72e16387110a2e 0x68c04b83051c4d 0x259443081cb10a2))) (q (q (w 0x25e03f88770a2e 0x84a0e5cfc51471 0x14fc70682f51b42 0x405c3bb466d88ba) (w 0x263a342c0b90192 0xf6c28b88230cda 0x1cca336c8af19f6 0x1914411854916d6)) (q (w 0x1ee2361c517131e 0x4c419f833b0d0a 0x3e47c68f81025a 0x1b0c4574685851e) (w 0x1aac74e83ae8d87 0x12f44aa80e11a86 0x3f5c45749658a2e 0xcd2361c5170d86)))) (q (q (q (w 0x350438582f50c3a 0x145c371845d09d6 0xcd673583a285eb 0x437c4278e2710f9) (w 0x2b0c4a983052122 0x23643778afb09a6 0x43a415944d39122 0x213c06280f91f1a)) (q (w 0x2ad443e828f2122 0x388251cc8d91122 0x69c4844d41865e 0x3844954909897a) (w 0x37da495c517097a 0x188428b84bd213a 0x255485a4d839c8e 0x145c4c7845d1c1a))) (q (q (w 0x360470883da9bef 0x145c25e81a70b02 0x12f40d381ee8b03 0x3606328911083df) (w 0x383c490895516d5 0x152425e85770832 0x24246c18b549c1b 0x312a484c6e10a2e)) (q (w 0x22455c8b3d017a 0x383e03f88449b07 0x383c2c28d830b35 0x23e44eb8ac310a6) (w 0x17f438886ef10a2 0x20941ee898f060a 0x23e672386e10a2e 0xc144ebce2710c1))))) (q (q (q (q (w 0x360e28b895f131e 0x166c82587d90741 0x1a4c34a82930362 0x31415982b9218a) (w 0x2b0c03f88810112 0xc1472385fd0e22 0x145c41283dd131e 0x217447c8d830dc2)) (q (w 0x145c4af8d8300fe 0x2b0c07f47d991f2 0x275a3ecc5170fb2 0x2124869887712be) (w 0x24243ec8e750a7e 0x145c723898f060a 0x23e603f88888fb3 0x26e40df86a50579))) (q (q (w 0x36045d64909865e 0x2fb24ebc517131e 0x12f44fb4bed818a 0x2d5628b86e116aa) (w 0x1a742268ea117fd 0x2ae419c80b50906 0x1cca6c1c0f91f1a 0x383e7ba8b6b0caa)) (q (w 0x1602710c0a301c9 0x1b420f7c51703de 0x3dd44864581897e 0x145c4c7882316d6) (w 0xa246df8c789cd7 0x3bfc0744c798d76 0x39d61a287b89b7f 0x42846d0851306c9)))) (q (q (q (w 0x33ec370886b1e36 0x144c2a990a086cb 0x3a867df8dbd07b6 0x3d4a7dfc1a516bd) (w 0x3f5e34a8fc59f02 0x7a175c65905d5 0x15b200fc20d04f6 0x3bac1bd427b8a06)) (q (w 0x1fbc02b877aa097 0x4cc28c859707a6 0x15ac7968c0f018a 0x33ec75045198a5e) (w 0x102c40d83bc8b2f 0xb3c52185bd048a 0x3f4483871f1496 0x206e2978e930682))) (q (q (w 0x25fc30882ad18c9 0xc643f342ad86f6 0x3b5c3f789a70c23 0x32242b58f2d181e) (w 0x62448d497f8a5e 0x215453e88289d27 0x20a60c688289d43 0x273c58f82f10691)) (q (w 0x42760868bb49daf 0x428658f868d20bd 0x309482f848d12f5 0x9a4844505f8c5a) (w 0x3f2a869c37b06ea 0x41060c7837b2082 0x30c099801102bd 0x43a6218827a82bf)))))))) (q (q (q (q (q (q (q (w 0x3e5a822cfad2089 0x3eb43bd9045124e 0x10c42818566a08b 0x18bc1da8944a223) (w 0x7e03d801ea227 0x3b5a88ac52f1779 0x3b5e81789cf0482 0x18ee38c82490c75)) (q (w 0x1244249803d1f35 0x44660bc888a9f37 0x446e29484f30ad1 0x35b26ddc44d1b75) (w 0x2e2288ec9e7120e 0x1a6614d8699174e 0xbaa5d3c75521f5 0x1d5484842eb8eaa))) (q (q (w 0x5740ad8ab8a23f 0x3002896c56702bb 0x44ce2b5856909e6 0x2f6a0bcc1792121) (w 0x3425edc8dd215a 0x6b47818c09184e 0x33c85689971572 0x303c89987c5208a)) (q (w 0x6b67968bbd051e 0x3eb41b7856917b6 0x3c7a5edc28f1f2e 0x300460d8f038c5a) (w 0x229260dc5670fc6 0x57460d9045215a 0x2f6c454828f1f2e 0x42440bc911f0dde)))) (q (q (q (w 0x2f6e2af814f10c2 0x76c60dcbad0719 0xe8432e859aa26b 0x1a3434890ad0e32) (w 0x1edc3e98f9b0d2a 0x417c796856b181e 0x2ef44548877114a 0x19c03e8c1a8fa7)) (q (w 0x4341ab807d850e 0x1bbc63d818d1076 0x306e0c1836f0abe 0x78c817807d1071) (w 0x4341ab8bb5039a 0x1c442af8487031a 0x1f4c60d88770306 0x1c4404484872122))) (q (q (w 0x21845ed911f02f2 0x2a0a03ec55f029e 0x6411e82170676 0x2ae4158837b06ea) (w 0x1b844574179851e 0x222c0bc83050e16 0x13b47d6828f1f2e 0x425c43041798ad2)) (q (w 0x1f40bc88af19f6 0x22ba0bcc56909da 0x222a0bcc1790e76 0x20e603e87d3831e) (w 0x206c445417982f2 0x5e632c807d02f2 0x2ed64448eab1101 0x31942cd81b10fa9))))) (q (q (q (q (w 0x19642c28c691892 0x440439d88228b37 0x3b1a3eac87f11c6 0x78c475873b1046) (w 0x166c5da8e81021a 0x2a4c1ba83390faa 0x224377911b062a 0x15ac03e81791116)) (q (w 0x63c2b484ed1e5a 0x21822cdc07d1116 0x166c45787d5a136 0x8f479e417982f2) (w 0x303c18a8a9306ea 0x2ef432c888b1912 0x412a2cdcf2d0ad6 0x38411582391e7a))) (q (q (w 0x196460787c510c2 0x32242b58f2d177a 0x5e403e859b1116 0x222a0bcc07d0fa6) (w 0x1834775459b80fa 0x2f6e3e28bb5a1a6 0x446c4548c1b8856 0x166c624cf2d0ad6)) (q (w 0x4346e6459b82f2 0xaca63dc877105e 0x9a463d80b514ae 0xc545498375047a) (w 0x295c4d08c7a94af 0x446c454842b086a 0x15ac796859b1116 0x20e40bc807d0112)))) (q (q (q (w 0x5e63aa8dfe80fb 0x44a410181df1759 0x18540bc888a8b37 0x6b488c48398bea) (w 0x22a437788612122 0x20e4445855f029e 0x295e03e856b0852 0x196471f881b115d)) (q (w 0x13b452b8c491bff 0x217a52bc07d0ad2 0x20e488f8429225a 0x295c0c7807d129a) (w 0x3e5e0ae88609d03 0x37c419c82152239 0xa1c58b8bad071a 0x20bc88888af00ce))) (q (q (w 0x159c21488a91d86 0x3a043e9814f1f2e 0x157c52b8183031a 0x295e6ff88388fa7) (w 0x3bc5048dbb0925 0x6ec1a74b178282 0x340f089c103f6 0xa1c58b80df01b2)) (q (w 0x5f44178067034a 0x20e621488391116 0x3418a901b1381 0x2c5e06f80d91342) (w 0x38fc3e29023115d 0x31ec0be842d04ce 0x2184549831506ea 0x2242798b171cb6)))))) (q (q (q (q (q (w 0x1f4c43b88391e5a 0x1f42b5856909da 0x31ec4e18a1880fb 0x63c0c688771116) (w 0x35b203ec7d300fa 0xce41ad8907042a 0x10647d783a284cf 0xa240bc86810852)) (q (w 0x1f4e30a85f50eaa 0x17ac03382870b35 0x21840a7888a8b37 0x21844d08bce9073) (w 0x1cec76890fe9adb 0x1a7485a84ea9b77 0xce46de8bff07b6 0x2574411830506ea))) (q (q (w 0xdbc370873b19f6 0x3bac8694dff8552 0x2272768c7c51d03 0x14bc3778c8d220a) (w 0xc142d04f978cb2 0x38fc39d8b6709da 0x43622d0c6150dc2 0x3e6e293873b174e)) (q (w 0x222a6ddcba71b75 0x85c3dd504ba24e 0xac41e9833f0676 0x2a4c18a850306ea) (w 0x1f4294852d051e 0xf6a82fc56d2096 0x33ec1ba83391b7a 0x37fc28983150e76)))) (q (q (q (w 0x37fe825807d0a4e 0x18343e28d0521a5 0x417c6ff88a90862 0x412c03e85290a5a) (w 0x40226ffd04b031e 0x402604488611342 0x8ac11c90e91da1 0x22445488611342)) (q (w 0x417e8748bda9da3 0x14b429390091da1 0x37fc825807d0a52 0x14bc457904b031e) (w 0x3ab463d4dff80fa 0x314439d88a9162e 0x37fc82586e110ee 0x63c044807d0a4e))) (q (q (w 0x1f429788af2096 0x3e3419c90fe80fb 0x323487b90fb108e 0xaa485e87110dde) (w 0x1f48798848962f 0x31ee0c4884898a3 0x37fe06480b90ef5 0x314603e8c7b18a1)) (q (w 0x125c20184f318fd 0x3b462b585691e5a 0x3b447be843304f5 0x1dc43b7878100b2) (w 0x405c13dc013016e 0x3e409684338262 0x314436f81890f03 0x1b7e388807d0dde))))) (q (q (q (q (w 0x2122628c07d1091 0x446c82f4ed1832a 0x3e42198d94a013 0x1b7c0c786df18a2) (w 0x1f4c85688508867 0x6b41e98855208a 0x3cb45de86ef181e 0x1f4219885b0a5e)) (q (w 0x1d5427341ad851e 0xa1c133838c89cf 0x139c42a8ea1033e 0x6b4421832f181e) (w 0x216c29788471e5a 0x6b63c0807d0866 0x2274133cc8d15d5 0x3247aa46df8dde))) (q (q (w 0xfc20585bd1e46 0x227413388f0807f 0x3eb4377803f12f6 0x314201fc0f9092e) (w 0x22ba0d6c1ad0312 0x6b462882679f6a 0x345c86341ad8866 0x28da219c1cd0b76)) (q (w 0x1aec14d8333222e 0x1f4e1b18e688f03 0x276c0f089b70455 0x36a2421cc1f05b6) (w 0x210e60f88431d06 0x122634884890b7d 0x43da575ce83136d 0x323685e8c8b1b76)))) (q (q (q (w 0x4c422b80c90efd 0x125c1db8493025a 0x10cc5e885c09a2f 0x1a3c3498291063e) (w 0x1dfc00a82b50572 0x123406284f30266 0xdac07980f701de 0x11543b58c608867)) (q (w 0x345c21984910d22 0x3234215843510ee 0x15ac2b48f2d09da 0x10ce03e8c51035a) (w 0x217c39f8c7921bd 0x42f40d6843310ba 0x32463f443380fa 0x3cb4249812d08aa))) (q (q (w 0x14665de85188ed7 0x2ef662884330dbe 0x10cc5de851911e1 0x3c7c3e14bbd98a2) (w 0x2f4676b862d0f8e 0xa1c0cf910d0719 0x2f4444e896f1082 0x3cb45de842b086a)) (q (w 0x10cc62881ad0ad6 0x42f4453443390c2 0x21da219c43300fa 0xe43b54bbd835a) (w 0x345c0988497085a 0x15c784442d8ad6 0x31488d81330fde 0xe413d476b876a))))))) (q (q (w 0x9ee098812d092e 0x3cb421680f30ed5 0x6c46ce442d8ad6 0x10b4628476b95fa) (w 0xacc3e78998885b 0x44cc33082632022 0x15ac5498315018a 0x314449d8491085a)) (w 0x1f146229040885b 0x4454796911b12fe 0x1277 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(15,8892267504412428337297),(21,8117540287062857785477),(31,345768923898910241232844417977607789010969),(46,66527433515093),(58,53332622876737),(62,76472417092717965990436951),(63,139103321989303),(64,999912927468396679),(68,16979255381),(70,68916446482411162749247630),(72,572025879736934494),(75,23386847579162216418976864971320956206972878520407),(76,9372026980363983642807),(77,9408884439714182414508),(78,139103321989273),(79,414377896640176147),(80,1013428675696337044),(82,57180443811892),(87,100067639189659),(88,9187550532977523703905),(89,968373436022988947),(95,125906699346101),(104,4685981960860726591535),(116,9445872497403442348204),(118,1071984270166769830),(125,76776124638478873618284631),(127,1080990369707925609),(128,84023517582450822507331602),(156,563017031214342189),(157,9408979007607561167001),(167,1008923427472842905),(171,12819292332),(172,128098943803457),(174,51130982113313),(175,270233571573309445),(187,5192923329041010049393839501123750),(188,9335137998565172445377),(189,1085494517078352022),(190,131947905556497),(214,76472416948593431595900983),(229,5132046384833003023617717185544246),(247,633901773527669425848630911129),(261,4648863265240792809516),(263,8214625979663397105617850123624468),(272,1085494518152093846),(277,139100369043604),(279,68725987065873),(280,1121531562715979860),(289,30239925592079),(291,1153054008711544992),(295,105015844151468),(296,468430992873914404),(298,1148555359436914863),(301,131957436235919),(307,9371382886441425494041),(313,140203236122769),(315,106115355779217),(316,9187519004480456024215),(317,3579091736495529336854),(321,1787959290313760772),(322,1148557009375207605),(331,3209981184398831304711),(332,628947897750361596845895303334),(342,92798869805978623660165851463767483666292798952570886),(356,4501446951832817950759),(357,9445872508950931841198),(365,104465886920854),(369,1107989974220185750),(373,9335137985918170808372),(378,5192923329040788697483700455604404),(380,192970331111500),(383,140754200363191),(384,9298023809293577765012),(385,1121523315171057814),(410,77380587638373577205186773),(421,4648867771589467684908),(423,106115691372716),(426,77380587593335931865112749),(429,12953575596),(432,105015642824869),(433,140200551833772),(434,633902378470253128623600746548),(443,257522661737749244834262409248),(448,9482734445510197125286),(450,53332421533776),(462,8781695141205171814550),(465,77380587593330983257678030),(480,74357129229057803783684231),(481,74357498236005668105797767),(488,88255274419400942658158596),(489,224306412503116),(496,4612235519711716900941),(510,68726725287996),(518,38387453479846891496267846),(520,1153054008711561404),(521,1008927827197329615),(525,8191295734861366821014),(534,344401148473806583113493593791924810457120),(537,42041155965638530272523108720436576288),(542,68010268698602297288294545),(548,131956429430928),(549,140204444623077),(556,14351972260597132320786),(562,17181909223),(580,4058752127208572772435),(589,1153058409375604889),(592,4649007398023202455628),(594,999917878962077846),(597,32988906012697),(617,5192923328738520308552346431651904),(618,14757823148216879308818),(621,572007736318550042),(624,131956697145449),(625,126459139006569),(627,139104395731125),(631,274748717414916102),(635,77380144848956864553672879),(637,70126220505421030774784055),(644,9408979020804653916343),(652,314470623480527535938208006169),(655,138553499295956),(658,68725987065881),(668,70126220505421030774726681),(669,1148553160883421371),(680,1108005919353659542),(683,14967038156),(686,508963937866604583),(695,74357239909522245437104278),(704,1153058409375506585),(707,213861857525859),(711,68725181661252),(713,127005875413142),(715,9445881522748665798837),(717,9335092958717990346897),(720,631425893486010170035998826528),(721,4612194982366663966756),(722,139104932864213),(724,70427898945374174525563028),(731,4095650118955552137298),(732,9334903782244068016191),(739,131407277514886),(740,4686022496006085025847),(741,619042261483807790925434208406),(742,139104932995288),(746,125906229338259),(748,1026939476591943827),(749,69822218338743175975985174),(774,508942495712141344),(776,35737148006417),(783,42540468476325277691030001389921689786),(797,906210496653181138927253831743),(798,38085258954455229361668140),(801,8855473082259047522356),(822,77380587593328783764603006),(831,17114325164),(834,30528586971502428029190169),(844,76473819211934844157526151),(865,633901773564549396599695474814),(868,9335174030110970544343),(879,5152358509829832405846173784997941),(885,9076816018191838306482),(886,563000534983155748),(888,123710025187532),(894,1139538264442970248),(912,9482775003198496850098),(913,1080989263283847228),(921,1153061708313116862),(922,1107991623890297013),(949,31435797993665150559920133),(950,9335092931777203462169),(951,216055242866692),(952,218254266122244),(953,414377898519330836),(954,213858904293420),(955,222652312633348),(956,3318039),(957,224851335888900),(958,37783101313563761207377956),(959,81073589989720068),(960,1148557005885464757),(961,3252489),(962,3350793),(963,1139538264443338925),(964,3318029),(965,3186959),(966,3186967),(968,3252503),(969,76473450434700800018735264),(970,1153060608666992819),(971,3350807),(973,3350811),(975,3219749),(976,3252517),(978,3350821),(979,3186983),(981,3252519),(982,3285287),(984,216057927548972),(985,14646976032994075500562),(986,217707194990636),(987,213861052039244),(988,222105241501740),(989,224854020571180),(993,216060075294796),(994,222657145061452),(996,463924093772226582),(999,3350847),(1000,1040435979809554582),(1001,9408879909723054637222),(1002,140198000640052),(1003,3318085),(1004,348491518001450539732610600796708817076311),(1005,3187015),(1007,3252551),(1008,3318087),(1010,14942268070955837972498),(1011,292766964148019217),(1012,217709342736460),(1013,15052948535398095282194),(1014,224307217989731),(1015,4132476041012858945552),(1017,2990417),(1019,216060880781411),(1020,572024230469156911),(1021,3187055),(1022,3318111),(1024,9445872508950864920789),(1025,77682782190775290553606280),(1027,54429382639636),(1028,77380661434346622715986068),(1029,18135842856281024290144260),(1030,8560329705973257527462),(1033,1153060606586691772),(1035,1044962122311188663),(1036,53332018872340),(1037,4685977451212644556855),(1038,7084410011351044702356),(1040,77380144857964065217847501),(1041,1153061709319733421),(1042,77380587633869427754893516),(1043,1148555906575147156),(1044,684626314707345432),(1045,106115557138606),(1052,1008923424787529780),(1055,104465886920836),(1057,1139527816465277109),(1073,972895731307806868),(1079,138546988621889),(1080,2361467000100808409132),(1133,1085497268072390820),(1148,9372085523858188124214),(1149,8855473083358559150134),(1150,69827377741886),(1151,51682885672982),(1152,67626139820100),(1153,563009333223923780),(1154,140200686117036),(1155,69825297276990),(1156,9445872502353862074549),(1157,382838957232504857),(1158,633902378470275652120437309614),(1159,9408812373322977894598),(1160,382835107532316694),(1161,1747451633954234372),(1162,3689546993467687747588),(1163,1121500773102297238),(1164,1071984270166614182),(1165,391843406298685460),(1166,572024230469492798),(1167,72544293892951421138469045),(1168,1153061708313116883),(1169,125906229297299),(1170,67624126308374),(1171,51682885394454),(1172,34088551882774),(1173,5192928284428276727195795161784473),(1174,27203708975707916702375942),(1175,9408839395470833500310),(1176,140202162692249),(1177,9298280535366011625620),(1178,99516071190662),(1179,117108257251477),(1180,10268893316),(1181,314470623480527535939013312537),(1182,1148557009912430812),(1183,4686022496006420889647),(1184,1013428673683046536),(1185,972883632652992648),(1186,495453140528439366),(1187,136903761535060),(1188,119307280253012),(1189,119305065365528),(1190,1139543212245295257),(1191,119307280253024),(1192,119305065463832),(1193,1148557007965921468),(1194,8302025742199402438809),(1195,1157494381789249600),(1196,66498004196050639363276864),(1197,4169256928723025002513),(1198,1148557009375428796),(1199,1148557007965921461),(1200,42540427911504256962039218507670266028),(1201,1153061709319430239),(1202,76472970819349934694113433),(1203,119307280056406),(1204,7969682573058013659200),(1205,633901471665230462959920070780),(1206,54432134520902),(1207,106115690905654),(1208,140200014823574),(1209,140200014921878),(1210,968378385771675798),(1211,77075773310452154306338839),(1212,69827377872990),(1213,572017632124526614),(1214,1107986125593690175),(1216,69827377872958),(1217,1153061709319864508),(1218,9113736533434378395812),(1219,9335174025162362724533),(1220,563017029805252677),(1221,572025878461554743),(1222,127008022601863),(1223,1148557008301686972),(1224,87971199090823),(1225,131956831363177),(1226,106115355779246),(1227,30240126828564),(1229,1040437078246555702),(1230,53332018757652),(1231,117108257234996),(1232,84122639433780),(1233,972878135564640392),(1234,787363113913812902760973451300),(1235,3320765255823988736044),(1236,1148550412171165868),(1237,136904298913985),(1238,140754200232022),(1239,140751984853078),(1240,118209782366343),(1241,139105066819761),(1242,117110606307475),(1243,959366236432547972),(1244,9445872513898734166197),(1245,1153061705292841113),(1246,990910129817165977),(1247,1148522370866495638),(1248,104465886814343),(1249,12953510023),(1250,8486529178192438960152),(1251,1148557006153883796),(1252,1107989974219931795),(1253,7305734894393895223431),(1254,9335065932172424085664),(1255,572019281996005438),(1256,105015844151461),(1257,136903761535062),(1258,119307280253014),(1259,77380661434348274131263681),(1260,1071984270166769847),(1261,104465886994582),(1262,140204713124072),(1263,9297843613625530097688),(1264,118210453495989),(1265,1085495066498465928),(1266,1013428677844189334),(1267,69825498669118),(1268,1139543211977121945),(1269,1139534415481462938),(1270,74357830281905344559308966),(1271,77380587521269540660576461),(1272,1148518522240155798),(1273,382843355748802580),(1274,140204444418241),(1275,9445881507353825247385),(1276,72846562326919316090921136),(1277,1044941228570157192),(1278,1148550409084133536),(1279,9445818463007429755053),(1280,20605326119331164377508251374140653612),(1281,572008835561537558),(1282,118207768879236),(1283,4612122900578739322892),(1284,100615582834820),(1285,8560320698774942154901),(1286,127007486173270),(1287,68727664812085),(1288,14967038078),(1289,1148555359906676919),(1290,117107988676660),(1291,959350843269759108),(1292,117108257235078),(1293,69827377725500),(1294,571992890495352870),(1295,1148518522240204950),(1296,33854018585804027250196524),(1297,45633759518740),(1298,33854018585810625662386222),(1299,572008834085085206),(1300,68723839205401),(1301,9187523500931043066009),(1302,9445881522749001547998),(1303,1085495065290506376),(1304,130307698565256),(1305,9298240007367881752712),(1306,508960090381033489),(1307,139100905971886),(1308,5192923323902189448921680269803573),(1309,32989040255012),(1310,77078356133923176916418720),(1311,1148555360443572417),(1312,100617461989524),(1313,572010484829143110),(1314,391851654179504150),(1315,571992890495336480),(1316,9335097462319832735908),(1317,69825297104947),(1318,468430989786751023),(1319,34088551882790),(1320,468429892288651341),(1321,1107986125795016852),(1322,9224412492627606724791),(1323,626470506108633892539448614967),(1324,100617327837351),(1325,680113367083835445),(1326,69827377856604),(1327,571992890495377446),(1328,50583239802933),(1329,53332018872373),(1330,436900847075991577),(1331,1148554806459515033),(1332,8855464076159572877366),(1333,16711999704),(1334,69827377668156),(1335,9445818464106941382829),(1336,1153058409375523029),(1337,9335178533710396661980),(1338,140204578291884),(1339,4685909891719534927897),(1340,563017031214440493),(1341,118757994471572),(1342,508960090515308561),(1343,131949516365927),(1344,68725315903541),(1345,2140029502323630850052),(1346,131956697178221),(1347,720660063086346256),(1348,10201243669),(1349,83015275585556),(1350,15503515702),(1351,81915763957782),(1352,9076653868811292082326),(1353,35737685065760),(1354,81919790981188),(1355,103366375415972),(1356,4058752127208035762198),(1357,68725651431484),(1358,127006076666023),(1359,477901680581208801499799199793),(1360,382835108740366361),(1361,125350030385157),(1362,563017031214735452),(1363,1080989263284093020),(1364,563000536661000252),(1365,869299194304921745),(1366,4169432591651031146543),(1367,37783101318059662709833774),(1368,9445602264933125587089),(1369,1044961022798503973),(1370,9445881522746383933623),(1371,4612100396326712680473),(1372,32989040254996),(1373,562985691240636436),(1374,563009333559468052),(1375,141303955857534),(1376,68726725247027),(1377,1148557008704340161),(1378,37783101313563761207640132),(1379,83023128215684),(1380,99517749108884),(1381,9261089766205899415639),(1382,1139547611433074881),(1383,79172421296209),(1384,222652782518278),(1385,391858252256043033),(1386,7084121750184204754999),(1387,869299193499615293),(1388,53332622876704),(1389,53332622934041),(1390,572010484829167686),(1391,8560329682328992096343),(1392,572025879736918108),(1393,563003286044188704),(1394,108308070047826),(1395,999917329071923353),(1396,122602056810528),(1397,7859168759946931249284),(1398,9445881522749001547966),(1399,30240126844950),(1400,6715263423303387627569),(1401,8560320698775009263749),(1402,972894631594008597),(1403,1139532216055480524),(1404,47833453846550),(1405,139103053717710),(1406,238708374114467845),(1407,136904768676053),(1408,9445881489759759761553),(1409,68725651243059),(1410,563000534983155732),(1411,391851654179504153),(1412,562985691240636441),(1413,9224480046622218576019),(1414,67626274054214),(1415,508942496047562769),(1416,68726725247041),(1417,1121531562716487833),(1418,1153060604975915181),(1419,42374274342682317370651031224522825781),(1420,46733271146546),(1421,68725181423666),(1422,999887088206897294),(1423,572024230469492830),(1424,68725181661204),(1425,1153058410315129045),(1426,572024227046481959),(1427,136905372786913),(1428,74357239914028594649227462),(1429,972895730301067411),(1430,118209782145156),(1431,3689754181594427990037),(1432,9445881521099733999806),(1433,495453140528439334),(1434,1107994922022486151),(1435,6678387956154433765413),(1436,1144046262788087982),(1437,38387490413869084560539692),(1438,468430991934283783),(1439,8781695141208258961583),(1440,972869339471618183),(1441,572019281996062758),(1442,7969808689242353901701),(1443,1148550409084117152),(1444,4685981958661636407358),(1445,77380144799411771631329440),(1446,9445746394417134698656),(1447,77380144799408473029337248),(1448,563017031214735420),(1449,609136323133165828765366542398),(1450,633902378470248623925267964057),(1451,972865490711134341),(1452,9445602264932722991264),(1453,140750441848848),(1454,140750441906321),(1455,1139543209829392544),(1456,1153060605781270673),(1457,1148524020133937318),(1458,9076811516241478590614),(1459,9445872513900143747260),(1460,9076843046387410083975),(1461,864796144500637868),(1462,7969952822025031950489),(1463,1842018978516606982),(1464,124807187701924),(1465,124806717800596),(1466,968391031027835033),(1467,1085473625753428145),(1468,1040432131183132807),(1469,633902378470275643873630453950),(1470,1135012671898640556),(1471,68726725189692),(1472,1031423832416747653),(1473,136905372737752),(1474,14905541230836763238432),(1475,1107986125795221654),(1476,9335183005420965167254),(1477,1040435979809628310),(1478,9408852906269715611798),(1479,55313890842610679671480414),(1480,4686017992406793510960),(1481,1107986125593821247),(1482,1148518522441531542),(1483,83569058439253),(1484,792729752691744903),(1485,1148524020133961878),(1486,9445881522745175892149),(1487,1148550411634352305),(1488,68727664902229),(1489,1153045212618506412),(1490,116558434312327),(1491,1148557009375371457),(1492,9335065929974743187604),(1493,1148555909729329329),(1494,139101174472878),(1495,68725181661237),(1496,9076870068535266418886),(1497,7969952822021810364549),(1498,1819516376227176480),(1499,77380661402831873436532908),(1500,1135033556780195901),(1501,16911966269),(1502,76472417223322355184181335),(1503,140200014946457),(1504,9445818439364506919072),(1505,9445881518899099713708),(1506,136904768757886),(1507,2109620692289712716710386317246500),(1508,9445881516151260635312),(1509,508960088569397265),(1510,140750441906329),(1511,125906229297206),(1513,8855464076159304409142),(1514,125352446664809),(1515,9298240002412830990441),(1516,8855464092651978825812),(1517,34155475169369098644021280),(1518,100616522317956),(1519,77380144799411771899838671),(1520,631425893449098665299034153170),(1521,37782953708079374922121269),(1522,631424986754742959874925396121),(1523,77380661425339424065429681),(1524,140202833797313),(1525,1153060605781270688),(1526,633883637721679559687687020569),(1527,5192923322693485292023843981688933),(1528,103366241173637),(1529,1747442840008957956),(1530,4612172464368527310884),(1531,3136320334185749331972),(1532,1080994217999442085),(1533,77380587620358628872519861),(1534,140754200223957),(1535,9445881522749001416894),(1536,1837530776884428881),(1537,4169459613798752714829),(1538,968371786755506323),(1539,212944427136656475319624056836),(1540,37480722248671019093557292),(1541,47832917008403),(1542,34088551653395),(1543,69825498669088),(1544,572010485097603104),(1545,633902378470248625024578281678),(1546,1148540514956067020),(1547,45633893752854),(1548,391848905400328212),(1549,279803768650400363508029382688),(1550,140204712845505),(1551,117110270763141),(1552,9445881522749269713084),(1553,8117540287063797440645),(1554,572019281996062790),(1555,69822679752751),(1556,9408979023552426025150),(1557,1067415241476603984),(1558,508960089911697440),(1559,132506520682669),(1560,563003285440167968),(1561,572025879736918076),(1562,37783101295547713162223652),(1563,4648867771589669011500),(1564,1157564208629399648),(1565,68725651284027),(1566,8389361723),(1567,9408965508355497582782),(1568,14429642884),(1569,69827176046639),(1570,69825296998447),(1571,1148557009039663292),(1572,72539128268614248226545696),(1573,3099395315889445421062),(1574,103366375415956),(1575,9408979023553701462238),(1576,76472416948593431595900952),(1577,9408979020803647135934),(1578,9408924967160811806901),(1579,30239858483222),(1580,10268852361),(1581,563000535318634528),(1582,563007134804648013),(1583,1004420927289540672),(1584,88859885128367218314625047),(1585,468430992873758767),(1586,544994935452770340),(1587,30528771529027799841030148),(1588,3837386691975785865248),(1589,1139516820879220884),(1590,277313379838514083846355468292),(1591,68723839320096),(1592,1135029716073300092),(1593,77380661380308928101482672),(1594,486445941273698372),(1595,1139516820879220900),(1596,9445881522748665634999),(1597,10201341985),(1598,468429892825489444),(1600,787368252881775604444546121774),(1601,9445872508951535984846),(1602,77380587498735597255950484),(1603,33853944789819433645621292),(1604,69825297129531),(1605,1157565308946219072),(1607,9445881516150925017278),(1608,544992186538844167),(1609,990910129817288852),(1610,572024229395554336),(1611,572025876515348512),(1612,4612172464368527114300),(1613,247607655189311302961954177030),(1614,5172638446277990141194655717916862),(1615,8191286718314249896081),(1616,9076766462650871070886),(1617,972895727079120967),(1618,743156068171702373),(1619,9076798002144061317270),(1620,69826370846779),(1621,76170591758970140204089492),(1622,9408979023553701355727),(1623,138000857333908),(1624,68725181653069),(1625,33853944789827131569438764),(1626,563017030140862524),(1627,571992890025566240),(1628,8892375605650314944687),(1629,9335083949870810767524),(1630,74355690162263947768700948),(1631,9408947493957323702462),(1632,6457081081462845964424),(1633,508963937866588197),(1634,9076798001594171441302),(1635,314465183056012789434441646124),(1636,50583642480708),(1637,9408947495606255362220),(1638,549710667369743584149977751590),(1639,8412688192243149996164),(1640,1148557009912176828),(1641,38388006931716396070641746),(1642,1148557009375387829),(1643,77380587633869974691815598),(1644,9445881518900375175340),(1645,1148557006153941175),(1646,68727664812097),(1647,1824027674583752780),(1648,1783495277937418316),(1649,1121517267924459668),(1650,140202162446514),(1651,1148557009912430780),(1652,7423673909982550660257605573017646),(1653,121502545199136),(1654,563003284902903825),(1655,68725987065888),(1656,3984965149814424215629),(1657,68726725247067),(1658,633902378359595187678180262094),(1659,140754200354999),(1660,8523395679932774531204),(1661,9445881522748665798861),(1662,1139515721367593134),(1663,1148554810352271576),(1664,31435871794158843363450912),(1665,16174760113),(1666,1819489987679658030),(1667,127006546518169),(1668,1468220762757849127),(1669,33853944789819434383802372),(1670,2271899776764091374508365482336317),(1671,574473698178451860763951825030),(1672,463906499438460975),(1673,2089231806845254059076751080964100),(1674,468430992672694351),(1676,118761551470739),(1677,4685981958111276572727),(1678,130300517253180),(1679,1148538315999994054),(1680,118207634522244),(1681,81922005573714),(1682,454914145603756037),(1683,129757876101284),(1684,563017030878896181),(1685,131407076188294),(1686,1013431426489106636),(1687,123709890928846),(1688,8302007727800893161668),(1689,140754200223897),(1690,53332153114644),(1691,572010485164728352),(1692,140204444491992),(1693,4686036006804967432240),(1694,16980385985),(1695,77380661434357069821485239),(1696,1139546510780276917),(1697,9335065929974743072916),(1698,77380661420846272550281435),(1699,609136020865042665328319053961),(1700,140204444491929),(1701,74356907723996135383269511),(1702,4612194980716792520757),(1703,74357129233564152391721113),(1704,9408979023553701093557),(1705,1148557008704118967),(1706,7969808679346279424133),(1707,1139547611432943809),(1708,609136020532996765652402487430),(1709,9187514495383337353363),(1710,118757524643975),(1711,1153061705292882080),(1712,563003285440184340),(1713,972865490711117959),(1714,139104932864215),(1715,139104932913345),(1716,3136266277794537988117),(1717,9335178527112722612397),(1718,1031408432944955444),(1719,8892375604550803300525),(1720,1031424932129742981),(1721,1139516820879220909),(1722,9076770979996407218326),(1723,1121500773102297223),(1724,1139547609352544449),(1725,1148557009912316094),(1726,70126147164364328347664516),(1727,9408965514402811355326),(1728,9445881507353221144751),(1729,348491518001401018503634001441841593360409),(1730,508966138433806372),(1731,563003285842878496),(1732,52232909922324),(1733,9224480049372071608498),(1734,990910679573217413),(1735,53332488618009),(1736,29139205824534),(1737,53329870921750),(1738,436884899660742676),(1739,139096274690133),(1740,53332018757657),(1741,69827377668161),(1742,3837377684772436910085),(1743,508966138500735024),(1744,1153061708514443439),(1745,1148544911525994674),(1746,46733606707253),(1747,123151141478420),(1748,100615448477828),(1749,9445881521099398504670),(1750,8302034753247350358097),(1751,9445881514501254799550),(1752,8523368657784919343254),(1753,12282159236),(1754,140203907358873),(1755,972883632652992660),(1756,2515298598550983041090666382344268),(1758,1153061708514320574),(1759,9445872508950931742894),(1760,3689610048812018343940),(1761,32989308690452),(1762,77078356174462170833584300),(1763,9076770979996205965462),(1764,1121518367436087446),(1765,562985691710447648),(1766,84122707067025),(1767,972894631594926228),(1768,9408879927867479834831),(1769,562985691710398496),(1770,1121523865665151129),(1771,9076798002144061571207),(1772,1080994217999245484),(1773,8191327264457945718919),(1774,1121518367436087431),(1775,4612068860133533720601),(1776,9076838537839242788999),(1777,1121528813937500375),(1778,9335137996365948010660),(1779,633902378359608698477062373582),(1780,4686035998007800373303),(1781,999917878961823879),(1782,35737685082132),(1783,508960090515251217),(1784,869298093988085913),(1785,68723168157716),(1786,1130525566757953671),(1787,631425892895655804092420554905),(1788,35738289143833),(1789,136905372737689),(1790,572025879736934462),(1791,1842001386330562566),(1792,139100503318676),(1793,35738154827793),(1794,77380144857966262831538351),(1795,1044961022799683717),(1796,9335178524913699397813),(1797,628950013038472994024095219799),(1798,42540468436705755566625186876199633049),(1799,42540468473846979391772521423254749356),(1800,9445872495206566863053),(1801,9445746397715736690841),(1802,77379554490087314971697305),(1803,1008928926910283980),(1804,571992890495377430),(1805,4685864843627626668057),(1806,1135039063399170237),(1807,9076798003793396162695),(1808,810731505945059460),(1809,77682819084263437972988085),(1810,77380144848956864620781744),(1811,32989040255001),(1812,1062977070777794597),(1813,633901773564598946640957022397),(1814,53330676531260),(1815,609136020754362200886062203014),(1816,563003285440184388),(1817,972895727280881800),(1818,9076798003793396162710),(1819,1107986124788383891),(1820,35738289086496),(1821,8560329686730797146248),(1822,9335137994716412084412),(1823,1148557009375502556),(1824,140204713124056),(1825,1148524020133838998),(1826,1013428677709602966),(1827,1148557009039925461),(1828,127005875388566),(1829,959366238378950809),(1830,127006345191577),(1831,972885831676248197),(1832,1121523864859762841),(1833,35737819324436),(1834,139104932995303),(1835,132506252222645),(1836,9224227824150620029075),(1837,125906363785364),(1838,70126147164367078200475797),(1839,423386197419933718),(1840,1144046262788145329),(1841,17114800369),(1842,12953534641),(1843,1044962122512638085),(1844,1040435979809603750),(1845,42540468506038256780661758275484123316),(1846,9408911461862038323398),(1847,122105234316143551899140102),(1848,9408924972660920205478),(1849,38386715538020300621275180),(1850,14905541203348301398060),(1851,127008962560183),(1852,250083535304744022612348403718),(1853,563003285440069692),(1854,69827377766453),(1855,9445872513898734149806),(1856,14905478154053029838880),(1857,12752183431),(1858,563017029805056045),(1859,1139534415213011077),(1860,563009331411722260),(1861,8302034750497363517593),(1862,563000534513369133),(1863,391858251249369095),(1864,314467297753792344709077827590),(1865,436896996301938708),(1866,689133216091668501),(1867,4685981960860726730799),(1868,574473998380409084107232305202),(1869,9187437930889862357145),(1870,117110136520837),(1871,68723839320089),(1873,631424986976139899957829845014),(1874,116010624778388),(1875,1139534413736353952),(1876,9335097462319832539309),(1877,1148557009375518910),(1878,76473781971626089083576337),(1879,9372067512759623278742),(1880,631423777755100336306609701014),(1881,140204444491991),(1882,140204444549345),(1883,572025879535558743),(1884,140204444549313),(1885,563003285574426644),(1886,125907034923189),(1887,13745237663752),(1888,720660063086346375),(1889,140204712665248),(1890,1085494515601817736),(1891,140200014872726),(1892,1085491219885859020),(1893,136904768684215),(1894,279803768650400330518922051588),(1895,1130507972356915350),(1896,83569393803297),(1897,999917878961578119),(1898,4685909894469454929945),(1899,787368252549707210962902712374),(1900,114905475432480),(1901,1148557009173881015),(1902,140204444623079),(1903,972865490711117957),(1904,968391028141875336),(1905,1139534415213011092),(1906,70126220505421030774808631),(1907,454892702778163205),(1908,9408979023553500029150),(1909,222105711386670),(1910,860257356205662311),(1911,139104933036273),(1912,9224480048822248685746),(1913,140754200436919),(1914,5192910944804581875748044407046296),(1915,5172633493308612027649046307143830),(1916,84122438541444),(1917,391843405828882440),(1918,9408979012556504359090),(1919,9445872508950931742893),(1920,139103322218702),(1921,572019281995980887),(1922,423386199231766547),(1923,70126220505415531538866201),(1924,31133160660864922755940356),(1925,3136216737647807332357),(1926,4649011904371877331020),(1927,563017029469773901),(1928,7969961813278951940243),(1929,8301994206003069091976),(1930,1153027619962585248),(1931,69827377766460),(1932,84122774061188),(1933,17114587340),(1934,1076457079710187656),(1935,69826371084375),(1936,572017629976780822),(1938,382851053470777349),(1939,38386900045993434027507756),(1940,382838957635182617),(1941,140204712927415),(1942,53332622811168),(1943,4686035998007666155573),(1944,136904567357623),(1945,9187559531922454118424),(1946,139104932995255),(1947,3763342978061292322820),(1948,8486529194685113376822),(1949,1992455546985175367684),(1950,2271852729299684337512623165022254),(1951,18611159567480307527262083928360861728),(1952,75264524646572878884945944),(1953,136901479989398),(1954,9408965508355497320620),(1955,1112516666678870180),(1956,563005484933021741),(1957,104465886994564),(1958,1139548706716352662),(1959,1918659562391570792452),(1960,1153058409374793782),(1961,2140065532221906542598),(1962,3763527634444456501268),(1963,999917328065290406),(1964,572017632325853246),(1965,972865490711134343),(1966,7969817686545534173316),(1967,68725987065921),(1968,572013781216305199),(1969,999917878961954963),(1970,4058752127205888016406),(1971,9445872508951536099516),(1972,127555161342085),(1973,1153060608667254963),(1974,292763115857379348),(1975,67103352950438941372235908),(1976,30225359338372845508116486),(1977,4686022496006420889679),(1978,105565801316527),(1979,8191327264456335212694),(1980,9076843046387410722951),(1981,1044962122311327879),(1982,1783478785128718412),(1983,9482774999350541475990),(1984,454899300049502253),(1985,8389304373),(1986,127008694263961),(1987,1139537714687254709),(1988,1139537712271253685),(1989,8117526774614708363397),(1990,391847256133115929),(1991,130857387729079),(1992,77380661434359819540275390),(1993,81917307691044),(1994,1148550411634647206),(1995,626470505518211920368147030080),(1996,9076870068535266394247),(1997,77078356138418521481150518),(1998,9076694401208206639236),(1999,9076766458802244731033),(2000,9482775008696390312086),(2001,8301994206003068993669),(2002,1031444175731146949),(2003,423386197419933721),(2004,3210048751038498021398),(2005,549493036447842323),(2007,121502545084448),(2008,7896134314484615553175),(2009,69826370822199),(2010,4685909891719199383577),(2011,28715308994614063085436932),(2012,572008833883758630),(2013,391851654649405465),(2014,1148557009375518901),(2015,9335137974922383663249),(2016,1013428675696337032),(2017,1107989974220185766),(2018,2048684319705342683744764059508742),(2019,118210252169382),(2020,4612122914324849532953),(2021,436884902143983641),(2022,68726725238869),(2023,968378385771577497),(2024,77380661434359820077244597),(2025,135802303979684),(2026,126457663250599),(2027,2048728887662524720218100054941702),(2028,69827377856572),(2029,4686036006804967137335),(2030,139104932896894),(2031,118210453495974),(2032,572010485164728400),(2033,34156176249234388490338350),(2034,35735805804564),(2035,126457663250575),(2036,17114986961677228093904426061900455940),(2037,1153054008711504032),(2038,17531453733450004876681220),(2039,454892702778204165),(2040,88255422209552704338296836),(2041,68723436593188),(2042,572024229798355023),(2043,68725584339012),(2044,382843355748802585),(2045,8560325178182092259462),(2046,136905708314840),(2047,68726725271643),(2048,1139511323186806957),(2049,15053106176229332729888),(2050,1842020078028251140),(2051,68726724976693),(2052,34155733464319626735706144),(2053,27203708975711765798461486),(2054,563012080190865453),(2055,508967238012370989),(2056,436884902144081945),(2057,4612122903329531928601),(2058,4648867771589668995111),(2059,391843405828792327),(2060,3763397025106856566790),(2061,105007723020320),(2062,311980235037594166445973274646),(2063,71335183677954199131553924),(2064,1013431976379195575),(2065,1819524072808636460),(2066,116561924366471),(2067,139644487065687),(2068,4169459613797410512944),(2069,1148524020670898357),(2070,554003234286264358),(2071,4685981958661636603942),(2072,309514329703916443748513726508),(2073,9445881522747860246681),(2074,468430992672546863),(2075,7969952790685863182469),(2076,648580475258650656),(2077,53332018733109),(2078,508963938873499696),(2079,508942496181723153),(2081,35738289045525),(2083,9408979023552627589310),(2084,117661570228367),(2086,441403896880578610),(2087,572025878461669447),(2088,572025877991931983),(2089,77380144799410672119685280),(2090,136905372737560),(2091,1148557009375518903),(2092,68725584339004),(2093,563017030409134125),(2094,124807321936022),(2095,34155733477830425617817632),(2096,100061396803607),(2097,140754200477925),(2098,1148557008569901247),(2099,6383294105168007757960),(2100,1148518522441482390),(2101,9445881522749001294014),(2102,1076464776828543126),(2103,4686036006804967399511),(2104,572024230267854903),(2105,136905372770430),(2106,140754200338648),(2107,139104932913216),(2108,1148555358832615535),(2109,4685936904520669257750),(2110,4612176961917619044372),(2111,6752310062980900307046),(2112,6641395388264651079732),(2113,9371981942711529709673),(2114,279794096063130213722599251974),(2115,38385793133245025526792196),(2116,1819489987813892140),(2117,127008962543797),(2118,454899300049461268),(2119,1153061709319823535),(2121,9335137994716412084388),(2122,127005875183763),(2124,139103321440310),(2126,106115154362521),(2127,68726725025851),(2128,55313042229327946379411543),(2129,441397847553171511),(2130,58337386136381010359820311),(2131,1148524020133937302),(2132,74357498236005667501957255),(2133,126451958227045),(2134,55528894382085),(2135,1837538475210555468),(2136,132506252427473),(2137,103907406004249),(2139,572019281391763503),(2140,9335083949869669654692),(2141,270245116042616837),(2142,1139537711398584407),(2143,141294224203861),(2144,69825297096763),(2145,1148550411634647238),(2146,9335079391288017813558),(2147,9408695262138332397718),(2148,1783494178157273166),(2149,140200014823577),(2150,1823986987552522244),(2151,626473226597592430477972045996),(2152,1157564208629153856),(2153,14905478154053365456928),(2154,1157564200911634496),(2155,1157565308946088000),(2157,8744625990132632494240),(2158,9445881521098123124919),(2160,106115154198660),(2161,140754200231990),(2162,1044941228905644168),(2163,67102024384000181699788852),(2164,62128917159968),(2165,1085497268072390852),(2166,314470924531251189147431657478),(2167,8855464099249048592480),(2168,7969714099905478312068),(2169,391843407708028953),(2170,104465886920839),(2172,1139516821416108213),(2174,45944494316609227370790936),(2177,572019281996046430),(2179,9076653868811560304772),(2180,1148544910854865062),(2181,436896996302168089),(2183,77380587633858420893171737),(2185,4169432591651232735311),(2186,572010484829118496),(2189,53332421566496),(2191,139104395731097),(2192,1085495068914892973),(2193,132506520928429),(2194,139101174472881),(2195,140204712665241),(2197,67623992074276),(2199,4868370109736605151514842136494226),(2200,508960090515578897),(2201,1837530776884461600),(2202,76471679389622293513953440),(2203,563009333223759925),(2205,9445872513898734067886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229c219842d10c1 0x220a216c07d217a 0x3182219cc8b12c6 0x123c8028015100e) (w 0x1eac062812d0266 0x14a42968f7d07a6 0x10cc403d0e90f57 0x10ce62881ad1f36)) (q (w 0x201c36fc6df11e1 0x6b437790e70866 0x10b4297852718a2 0x6b428187aa8867) (w 0x31b23d5cc51085a 0xa4c07b8087002a 0x4b40998f6d047a 0x31480882b90566))) (q (q (w 0x1eac2b68a93062a 0x972043cc510866 0x21a041c6490106 0x6b4628842d100e) (w 0x1f485e88a710c2 0x21d4142888280fb 0x11cc2c58efc810f 0x1e0415f80bf0e16)) (q (w 0x1b8464580870536 0xa161d985c4810f 0x1aec5c390011729 0x1f413d80ef177a) (w 0x139c441442d98a2 0x10ce03e81ad10ea 0x43e4208c7550821 0x1f44458473865e)))) (q (q (q (w 0x1c342fe859c8c93 0x237400685850d32 0x31dc05f80db0356 0xcbc6358d7321f2) (w 0x15a42768649112e 0x10ce03e8433183e 0x222489987cf1dad 0x19262168433035a)) (q (w 0x238c01c8d9d0efd 0x115c850812b092e 0x4ae21a84930d22 0x4ac0778bdd05b5) (w 0x2fc05a80db0356 0xcbc63590f918ee 0x1f460f842d18a2 0x428444e412b8ad6))) (q (q (w 0x192421684330256 0xc142dc90108257 0x19ec5ee82028867 0x1c3402987670cee) (w 0x6dc5c481330e16 0x313454b80b501b6 0x157c3628c1f0866 0x13b40778bbd06de)) (q (w 0x10b4095856904f6 0x2fea095c07d18a2 0xcbc4b78bff1a82 0xdac575442d8e7e) (w 0x10b443a8c1f1c02 0x26da043c0870cb2 0x307c216ce011386 0x149c0438889113a))))) (q (q (q (q (w 0x6dc5458a1e810f 0x1e046268a97016a 0x1f45de85b98536 0x55c741464998a2) (w 0x2a5c06d81b7001a 0x36cc2198677989a 0x21c3248889183e 0x31440d6812b0a5e)) (q (w 0x2272043c5b500fa 0x6dc3e9412b8bb6 0x336c54b88951336 0x2252324c29b0f02) (w 0x1f40438c1f085a 0x3e24077812a885b 0x1924216859303c6 0x4ae03e8087035a))) (q (q (w 0x23942c980ef04f5 0x10b63c0895c835b 0x3bc2c9893b11d5 0x13b40d6842d04f6) (w 0x2b2c38541ad8ad2 0x3bc2c9843311d6 0x19642dc876704f6 0xdbc2b484ed035a)) (q (w 0x31442af86c50256 0x4ae03e8bbd010e 0x23ac0d6cdb30b25 0x307c095852f0b72) (w 0x21c03e8c51177a 0x212203ecc510312 0x29fc043c88b223e 0x42f4429412b80fa)))) (q (q (q (w 0x10b6095912704f7 0x22a4219d11f04f5 0x166c81c45b98256 0x16e44c9807d09c2) (w 0x4ac219827b00fa 0x4ae445842d204e 0x2e9c32190f311f5 0x4ac092876d00fa)) (q (w 0x178c36f887284f7 0xfc72f442d80fa 0xfe07c807d0bc6 0x10b4430852f0a31) (w 0x9ec095807d0bc6 0x21ac0628f5484f7 0x4943b6827b1102 0x2c5c01f427b8256))) (q (q (w 0x21d42f188971f2e 0x1db413d885f112a 0xfe03e812b024a 0x1f42ee85a109c5) (w 0x3b64343412b807e 0xce4293837904be 0x4ac31f8eab1b56 0xfc03e85dd0e76)) (q (w 0x264c03e412b8dc2 0x21dc624803e84f7 0x10ce270807c885b 0x14b4454900910ed) (w 0x4ae095803f085a 0x16d4841881b1e71 0x295c43b442d8bc6 0x15ac2b4842909da)))))) (q (q (q (q (q (w 0x1f401f842d204e 0x10b6095807d14fe 0x17741478e99115d 0x138c28cc87700fa) (w 0x168601f812b00fa 0x16e6440881b11d5 0x21dc14783150561 0x18542dc88db0356)) (q (w 0x10b4095803f0b42 0x3b9443545a18cb2 0x17742d0885d10e6 0x10b4095803f00fa) (w 0x4ac28c803e885b 0xfe430842d04f6 0x2122095c73b0b2d 0x1f42da84e3129a))) (q (q (w 0x99c273888a885b 0x21dc01f812b085a 0x157c41c884884cf 0x2252216c03f0552) (w 0x177429c451989ce 0xbac44e459780fa 0xbae15485190b2e 0x10b417584e710e9)) (q (w 0x4ae133803f0256 0xaa47de873b06c9 0xd9632c85b885d7 0x1f42ee8ee5115d) (w 0x99c01f82eb06ca 0x222a095c8770256 0x1bf2133c9931f0e 0x177442485d51df2)))) (q (q (q (w 0xa7448f86ac85d7 0x1b8435b809b0656 0xbac29c88af0137 0x16247338ea90b5a) (w 0x10cc0df827b2116 0x4ac43b807d0bba 0x138c03e403f807e 0xfc0c480868257)) (q (w 0x9ec043c03f031e 0x1f404384e085d7 0x6342cd882e86cb 0xd9413390bd1116) (w 0x21c01f807d05d6 0x111201fc03f031e 0x1a0420c83a30a36 0xa243aa81791f7e))) (q (q (w 0x157c095888b0c2a 0x21e01f807d0bba 0x2004708841907b5 0xa243aa81790d02) (w 0x1b14264888b0c2a 0x16dc78f42678bba 0x99c09542eb88aa 0x1f42af8487010e)) (q (w 0x3da4144888a810f 0x17741108111001a 0x6b2110d09503c6 0x121c11090bd183e) (w 0x21e01f808700fa 0x40ca0d6c0c51979 0xbac79f42218e76 0xc541bd8c451912))))) (q (q (q (q (w 0x63c88a88a71ada 0x224457852f0cb2 0x21c0958221058e 0xf6a110c07d007e) (w 0x260c67d88011a7e 0x2692133c6150e76 0x1f3c34182170c56 0x10a412f8c452046)) (q (w 0xdec1ba83d30f8a 0x446c88a856b1e5a 0x22bc297818f062a 0x218411084c904ce) (w 0x17742af86c5090e 0x1854043803f00fa 0x76c0fe40878256 0xcac51b8d030443))) (q (q (w 0x4ac04381bf017e 0x21e01f807d0bba 0x1f42ee8adf115d 0x21e01f808720ae) (w 0xae414980f71229 0x314159812d1eda 0x42ec099412b862a 0xc54062812b04cf)) (q (w 0x9ee043827a8257 0x262175c0870865 0x164c85e89c106c6 0x107c3c383c9009a) (w 0xbac7c78e770b12 0x177401f808704f6 0xdd201fc48700fa 0x37dc1ed407d8682)))) (q (q (q (w 0x208c31080879c1a 0x26628b8e47131e 0x39aa13dcad11dd5 0x1cf45f0892b0d3a) (w 0x1fc481f843685d7 0x18043e287c32046 0xd9633386690c06 0x228a04cc099108d)) (q (w 0x27a4424442d807e 0x1d5c0f74433885a 0x212421684331116 0xa3c8598bec83df) (w 0x23e463c8876888b 0x20a28cc289088a 0xce41658097039a 0xa3c07c8f8d05a6))) (q (q (w 0xaa414485170d8a 0x25c03f81ca8107 0xaa428b803f0d8a 0x2182041c5190106) (w 0x138c04180979cae 0xfc868842d03de 0x26cc88740839116 0xa3c3ab8517088a)) (q (w 0x111603f88768397 0x60c54741cb8396 0x3e44308ea717de 0x3228cc7570a2e) (w 0x35cc70480db0d32 0x218463590f9183e 0x145c0e5851910ee 0xb220e5c8a5085a))))))) (q (q (q (q (q (q (w 0x1dba164cf210e2a 0x75434b87a90526 0x7ba28cd0350e2a 0x20e04180ff0396) (w 0x19942ae86011259 0x20e041888a8397 0x22ba29cc48f1e41 0x14e44e745978682)) (q (w 0x22bc454862d184a 0xdbc4f482eb0b2e 0x14e621684bd0106 0x165e345848f0b7d) (w 0xd04790871b0e3e 0xbac46e88e30c5a 0xdbc25e853913d2 0x383a29cc083085a))) (q (q (w 0x208c2a6882507aa 0x145c370873d131e 0x85c00e8f4e8b37 0xc146c28c7506e6) (w 0x145c723898f0bfa 0x14e629c88488b43 0x3be217ac75305e9 0x2845ab814701b2)) (q (w 0x16e60ce85b7821a 0xbac4448603897a 0x10b4041836f097a 0xbae42484330a72) (w 0x190e5ab8a170285 0x21dc0ce810d1382 0x72a324c339097a 0x3c7c1db85271b5a)))) (q (q (q (w 0x273c889819d1666 0x180c441862d184a 0x72e28b84bd0c92 0x12f40e585b910fd) (w 0x3f8c1348b908397 0x2ccc78f83b71ea6 0xcf43168c252226 0x72c42445b98686)) (q (w 0x10b429c843305d6 0x3fc4f489c48397 0x3eea0e5c42d0396 0x3e41a082eba0f6) (w 0xedc3478fc48867 0xcf459989450e32 0x32447eb45398686 0x12462de84970922))) (q (q (w 0x14647a980c92119 0x2ccc4a28489076e 0xd0c19e85850e2e 0x32440798a828a33) (w 0x292c50186391f02 0x38e2324c71f1912 0x3fbc3244681830e 0xd9c67e46499496)) (q (w 0x1b0c33646999086 0x20c216875306de 0x115c7c090868cdb 0xab2361c493124e) (w 0x49c2cf8c6507ce 0x408c6828e6f035e 0x3cc24687770d2e 0x12442e183b70d86))))) (q (q (q (q (w 0x161421985390e26 0x3a420d7c343067a 0x6bc000876b0192 0x6be2c284330a32) (w 0x122c09642ad8cb2 0x1b4c15582af0d2e 0xc14183870b178e 0x16141bc837518c6)) (q (w 0x10fc17a83da8557 0xaac0c187930afa 0x192429385350a66 0xaa43a9851706de) (w 0x3a2155c6ef055a 0x55c43b8c1f1e96 0x1d4c4308eff10ee 0x19b421982ab0a2e))) (q (q (w 0x22940e58083085a 0x3243bb42ab89c6 0x3e0415990890172 0x2cf4342828f06e2) (w 0x115c0798ea2855b 0x25141db8f3a855f 0xbb434b42f59666 0x1fa41a6845505e2)) (q (w 0x1600287710f96 0xbb607b83b7092d 0xabc1ed83dd0009 0xce4392855b0aa6) (w 0x1646c887d0d76 0xbd2157c4571e09 0x40d446c800520f2 0x39e2002c87d0b0a)))) (q (q (q (w 0x141a6c76b0192 0x40d488982ed055e 0x83a002c2ad0b0a 0xbd2107c2930172) (w 0x7543d7820f069a 0x40d45998945076e 0x149c002420f8b0a 0x83c3158aed0e6e)) (q (w 0x1b84156887d0d76 0x3a02002c33911b2 0x83e0c38fe515a2 0x441a156c0f9167a) (w 0x1aec14d8c1f1616 0x1443382ad10fa 0x1b842c28339206a 0xab2002c03f11b2))) (q (q (w 0x219a176c585155a 0xbb443e86810d32 0x1601f88d3000a 0x161481a82ad1151) (w 0xaac07f80830396 0x20c1b7859a85db 0x1445782a90556 0x162c04182ab01fe)) (q (w 0x1e0443642f58396 0x684578434d9106 0x1e040c38a3d06f6 0xd3418286ef2102) (w 0xd3601f8517131e 0xd34444884310e5 0x1419c82ed05ea 0x72c15580ff0b16)))))) (q (q (q (q (q (w 0x168445442ed8106 0xd364578c0d167a 0x263c1b8c3051bf1 0xc1433b43dd8a2e) (w 0x115e60f818706ea 0xd341ee888910e6 0x162c00282ed05ea 0xaac07f80830396)) (q (w 0x1cf46c190c4800b 0x145c471898f060a 0x21fa176c03f119e 0x3a45ce8239055a) (w 0x189c1fb82ed10d2 0x391c39e898f046a 0x233c46e88e30a2e 0xaac07f803f000a))) (q (q (w 0x6ba002c0830396 0x3d4a074c4330b72 0x1a3c7c0836518c6 0x24745998ca9076e) (w 0x14cc454862d184a 0x1bbc07486490a6a 0x22a2074c433007e 0x21b20d7c4330b72)) (q (w 0x4212176c88308ae 0x32a41db836518c6 0x444c6128f1f1666 0x3a40d782ed0c5a) (w 0x4aa074c433007e 0x3a4452412b830e 0x72c15580ff000a 0xedc54c40058106)))) (q (q (q (w 0x38ac4ac408381ee 0x1bbc28b8e3d0746 0x196430a85f50b1a 0x320c7158c4681d3) (w 0x17d4074889111b2 0x320a074cc390c2a 0x3fe61c88d91b7a 0x6be28b833514e5)) (q (w 0x260c322835516d5 0x6bc46c8c8301fe 0x185461c80e906de 0x134a074c2a90bea) (w 0xfc86a80e91472 0x72e4eb87d881ff 0xe5204cc03f0132 0x216c0d389cd224a))) (q (q (w 0x3fc28b8099113a 0x3fe01f90d501d2 0xaae448906511b1 0x26444e809d10b5) (w 0x3a486a80ff0556 0x3e946a14099807e 0x1cf425e8e0d1bee 0x391c3118517131e)) (q (w 0xc1455c80b51092 0x3a628b836f131e 0x145c4c7873d010d 0x21e72386230c42) (w 0x211435d8b7b0e61 0x391c39e8621010e 0xd8c42240ff8dc2 0x21c31180e901fe))))) (q (q (q (q (w 0x10b4457836f1c8e 0x171204cc0050132 0x222a074ca99059a 0x2762168849013a) (w 0x273a07fc753035d 0x22a4316891d0b2e 0x21da0d7c3411c32 0x12f40d7819d0b6e)) (q (w 0x10b407f809d0132 0x18245c84099800a 0x3d4c3d482690f86 0x264424409d83aa) (w 0x264c07f88a28133 0x6fc7528954835f 0x26404488611342 0x10b428b803f035e))) (q (q (w 0x1d5c4844099800a 0x26604c8848835f 0x222a0eace251905 0x22bc07f803f0396) (w 0x22a2155c03f21aa 0x122416442f581fe 0x18b4074897b0b76 0xa3c7c682d305ea)) (q (w 0x3a621682ab01f2 0x10b407484451115 0x222c0d7886081d3 0x264216851701d2) (w 0x10b407f8993000a 0x280474b40e9800a 0x4aa103c20704c6 0xd0c04e412b8b1a)))) (q (q (q (w 0x3a409580048557 0x744156412b8132 0x3e407f88a91eca 0x18c415642c9885a) (w 0x10b407f88a90592 0xb265e78860855b 0xab621682ad2131 0xce460f8aeb1cb5)) (q (w 0xbb6176888310da 0x27217ac0b51fc9 0x123c103902f1912 0x2763168f1f076a) (w 0x247429a833d0555 0x17142df868b2206 0x3c7c16482f5013a 0x10cc176862d0106))) (q (q (w 0x1634377812b055a 0x3a4002842d01fe 0x10b407f89930132 0x1cf45aa4005800a) (w 0x1600288a68133 0x3c1a04ec297041d 0x26470540e98682 0x1485e803f13d2)) (q (w 0x204c2414099885a 0x1c3c11986a30c4e 0x1d5c1978c851c12 0x6746b1412b8a2e) (w 0x17646a183a7001a 0x8446df420792ca 0x3da40238068841f 0xa2487281770352)))))))) (q (q (q (q (q (q (q (w 0x83c54e888b1d4e 0x142f787531dfe 0x49404c842d0a2e 0x4294547417783de) (w 0x3e24753812b0306 0x10b4002803f1116 0x4ae0bb81ef0132 0x145c77f85ef12c1)) (q (w 0x10b400284870ea6 0x38410341778132 0x2642168849097a 0x5de0bb88a883df) (w 0x27607c81870139 0x98c8214207867e 0x5dc04e82071fca 0x2760f780f90256))) (q (q (w 0x21dc0ab86bf1f85 0x5de199832b153a 0x2740bb8c4d10ed 0x21da04ec099000a) (w 0x30647f280ef0b26 0x140f7809d016a 0x3ea04cc12b0132 0x1401f90bd010e)) (q (w 0x1cfc0e540878132 0x1401f80fb010e 0xfe216809901fe 0x347d281e50785) (w 0x350c34e845f08ba 0x17ac73385891752 0xb22043c4bd01c2 0x222c043884901d2)))) (q (q (q (w 0x22bc28b81af0552 0x3fc0df85ad0136 0x422c2f58787085a 0x1404c8589007e) (w 0x3ee12f837a813b 0x4ae0c3830503fa 0x4ac05f80e910ed 0x27406d800d03ca)) (q (w 0x2124445809b115e 0x422c0d785ad010e 0x399c3c3803f037e 0x10b428b85eb01fe) (w 0x1600280990b12 0xfe13787750f79 0x1c72043c0611e31 0xac204cc6dd068a))) (q (q (w 0x1ea40d887b1060e 0x3f47c081d91e6e 0xa3c5278c0b05a2 0x27620f86548137) (w 0x3b3c25682570b9e 0x1aec39887330d46 0x17c47d08f5081fb 0x4ae7ea82da81ff)) (q (w 0x189a0bbc0e31701 0x33442d382330a12 0xbfc5ce8a9719ce 0x116c25784a2835f) (w 0x72e25c8e408363 0x3ddc19c85270e3d 0x118c6a341ef85b6 0x83e3208bb0840f))))) (q (q (q (q (w 0xb7a119c3cb0959 0x11b214bc3390242 0x152c21e42ab9446 0x152c20d8578855b) (w 0x3454202896c8593 0xbd63af8fea85db 0x190424f8b350791 0xcd62e985d705c2)) (q (w 0x304a1a6c25316b1 0x200422343558e7a 0x22821b2c3d707b2 0xf6422386790d92) (w 0x1b8c288870707ae 0x365c1b2889e8747 0x6842bb88ab0746 0x227a1b2c5110af6))) (q (q (w 0xf0e04483a3800a 0x84a1eecb0f118d 0x129435e8fd504ba 0x19c445083d91c6a) (w 0x5b40b584470cfa 0xf5c1ec815102d2 0x15ec0d083650786 0x1c1c38582350aee)) (q (w 0x22820a8c6e30a22 0xd941e1815113d6 0x2234002888e82a3 0x5b60d08ef482d3) (w 0x2eb212ec04f05c9 0xf6a1b2c37d13b6 0x14f40a8437d882a 0x14c4319871e82a3)))) (q (q (q (w 0x192c1df8e6c8787 0x106e1918e2687af 0x4b2216c10f1b6d 0x2c1a009c1310026) (w 0x3c9a0e9c1d3076e 0x1ed2219c31b0616 0x411a21ecc5b1876 0x319a223c6b90a8a)) (q (w 0x34940968133006a 0x1c34370876688af 0x21c41744838e1e 0x21e0a481431ac6) (w 0x3962244c35712e9 0x3e52245c6e50652 0x2bca246d0c3009e 0x2fda248c1c916e6))) (q (q (w 0x11c42368035002e 0x170a269c12d0266 0x324409880370072 0x98413187ee8a13) (w 0x146662b83788a23 0x4c414a80371505 0x146416882d50026 0x1aac2514539981a)) (q (w 0x22443c45938d3e 0x174447459790f6 0x184a0b4c1690b37 0x300a2cfc7bb102a) (w 0x17a42d745a18862 0x1f4412c839c8b4f 0x2aba2dbc20d03ce 0x141461e86f90dae)))))) (q (q (q (q (q (w 0xbd60d182f48b73 0x18267b4828102ad 0x28ca310c4b51705 0x144594623804a) (w 0xc5c15846278112 0x19262fc89e28c63 0xa247328ebd0bf5 0xdca336c1fb0402)) (q (w 0x185446d4671862e 0xbe617c85368cef 0x166424284ed0df5 0x373c1d746798732) (w 0x1b8439d8b66875f 0x30406a8c068cfb 0x10244d34685851e 0x10842128eb08d33))) (q (q (w 0x11b2212c17f0d72 0x8ca060c0c108a6 0x1cc439986a30c8a 0x10541e542338d72) (w 0x1ec43df826c8d87 0x170468485be8d93 0x1b7e2788cf28b83 0x15ea371c54516c9)) (q (w 0x143c2bd46e587de 0x142c54d8b208dfb 0x1c5609089f08e1f 0x1c96135819106f5) (w 0x27923abc037025d 0x12b23b3c4b7021e 0x12bc23e476b8ab2 0x1e063a28bfc8edb)))) (q (q (q (w 0x1ccc1ca8bab0721 0x1eae25d8d388f27 0x1f2e19180c51609 0xc44192893f134d) (w 0x2023e9c50d09f2 0x39b22a5c54b033a 0x1a8437386e90c3e 0x1d1c6d5863f0bde)) (q (w 0x8341ae83368c3f 0x18cc4bc435d85e6 0x12c5b147d9a07a 0x2d423f8c29b1736) (w 0x1b5452e8f730fa6 0x38415f47d38bfe 0x161481a83769003 0x161481a8d0086ef))) (q (q (w 0xade58182b6900f 0x204e04484fd11ed 0xebe25f83af1d35 0x83a40dc5010ad9) (w 0x16a4240420f877e 0xae017802a8b53 0x36ca017c6170b55 0x14541be45ab9ed2)) (q (w 0xdf62bd857f0a1e 0x12a426e841d1f49 0x12a635e845b19f2 0x208e35e83bf1651) (w 0xdea412c51520a5 0x24a241cc225043a 0x2dc62548438672 0xc9430386fa90bb))))) (q (q (q (q (w 0x18c614786308c0f 0x380a42fd01d05a1 0x17cc3684867863a 0x16242d348698eb2) (w 0x21ae1978e1c8b4f 0x3dba436c31d00f9 0x36462c48738a8e 0x391246dc1470286)) (q (w 0x3408588dd8982 0x522085c0df01b2 0x2374082819d18b2 0x31ca082c4c10216) (w 0x32c42b6410b8e8e 0x17d434448dd89fa 0xf541ec852091f3 0xe5c18286f68a43))) (q (q (w 0x1b542ff8d3b04be 0x143e2878ec891f7 0x84a24dc5f70935 0x1b6c58f490984b2) (w 0x1f743ef87c319c2 0x16dc59c839c8f87 0x484724491f893e 0x24ae6208cf8924f)) (q (w 0x23ea072c00701c9 0x8d448448fb8346 0x242617986890d0e 0x188a496c10f0959) (w 0x7042d685af07ee 0x24ee0cf83948c47 0x24fe2ff85df18e9 0x23f24a6c7c30b81)))) (q (q (q (w 0x151430f49558a5e 0x129c27286ac92b3 0x1ab2053c0a3014e 0x120426f84a90156) (w 0x1af422d80a708fe 0x1af410740a78b12 0x2600480a6841f 0x29e68f8e1f0795)) (q (w 0x120609086c10959 0xf22254c6c11a9d 0x36aa246d0c3091a 0x248448744df8e92) (w 0x41aa20cc419082a 0x139639f86b920ca 0xb5e35582d70959 0xd52490c92520e1))) (q (q (w 0x1ae462743558a8a 0x83a322c6450aaa 0x18ec38e420f8bce 0x24960ca837a8c77) (w 0x1f24aec3c51b61 0x46c1704961832a 0x2eca4b1c6c10546 0x194502496581be)) (q (w 0x25d62fc8a7092db 0x25fe6ee8ac71b91 0x30122abc3a50aad 0xc6c1a4414d829a) (w 0x25e412490c1134e 0x1f143e686d50e3a 0x39600580e48f9b 0x260e29e854307b5))))))) (q (q (q (q (q (q (w 0xde21b2c365071d 0x14e44b089998432 0x33d24d2c1950682 0x1d2464749b38dce) (w 0x270639d8cfa936f 0x1cc473f82591459 0x25fc67149c38dc2 0x271622d84b11b1a)) (q (w 0x3d124e6c73b1385 0x47c1e049a99352 0x275e12c86568783 0xfe601483f90759) (w 0xbb24edc10f1285 0x8a412742ed8806 0x27960fd824f85e6 0x2bf40648015132d))) (q (q (w 0xe8600b83a093d3 0x79c59f825905c9 0xbcc15f49eb8d7e 0x2b45c549f18536) (w 0x2e2a054c0a913e2 0xbdc17e8c4d0146 0x162435f80a90d5a 0xc7444640a98536)) (q (w 0xb0c06d8a0a815b 0x84c0e285ad046a 0x2a414d858903ce 0xa6c05182e093e3) (w 0xb0a051c6bf13e2 0x8d60e285ad046a 0x8d4109811713d5 0xa6c2c480a90146)))) (q (q (q (w 0x7245058b808147 0x175c0f4800c8153 0x162435f80a91f3a 0x8d2054c0a30536) (w 0xa6c2c481c51416 0x3e9401783da93e3 0xb9417e86ad08ba 0xa6c2e783c9009a)) (q (w 0x162465c8d6f0426 0xbe32086bf0152 0x39da17ecaf30019 0x72417e402f805e) (w 0x174c0f482fd801a 0x1afc05480a30b12 0x8d423a85ae9403 0x1cac1b186ad038a))) (q (q (w 0x1344f582e51672 0x162417e81e9101a 0x1afc05480a30536 0xbe500802f1402) (w 0x2a62c480a305f9 0x7a635f83c52151 0x79c4f686ff0c51 0x1bac23082130d5a)) (q (w 0x282c1d482c307b6 0x340e485af0b5a 0x28c14d86bf13e2 0xefc2c481e90152) (w 0x42e2017c02f1cee 0x17ac01740a3838a 0x219458d88ca805f 0x2c6c45640a99162))))) (q (q (q (q (w 0x22446441c9913e 0x133c51241e79176 0x1c6c11f865f081e 0x34a41f483730e3a) (w 0x8d618b8a1b0daa 0x269a172c2a113a1 0xdd437d823d07c6 0xbf662d8c3b06f6)) (q (w 0xde01c80371489 0x21a1d4c0c51d7d 0x1ae437140879296 0xdcc10e86f688c3) (w 0x9244bc44758636 0x13044d1465f91fa 0xc741b946e3833a 0x1cfc55a46ff8682))) (q (q (w 0x1cae2f58e668e3b 0x34ca406c74b1b01 0x1acc58948658ea2 0x27462a390209347) (w 0x26420a6c2a50299 0x38c24849918336 0x122609084888923 0x10621a8c3510915)) (q (w 0x1b0465044198aaa 0xb2e3aa82ca8917 0x10920d7c739035d 0x93c48444258ab6) (w 0xebe07083ae8ab7 0x21a28cc33f0a31 0x1afc19a4087824a 0x1f4e2f287d2866b)))) (q (q (q (w 0x1422288c5111e79 0x63c82f45098bc2 0x1bb42fe8e289213 0xc5c1cc8469226e) (w 0x11ac597846c88d3 0x3f346868cc888d7 0x113c1e784f520b2 0x1d1c3738d448ddb)) (q (w 0x27c61b18bb693d7 0x27c23f3c31b0fcd 0x165466449f18d76 0x17427a8fcd0dda) (w 0x28062a6861e8ddb 0x174a235ccd308d5 0x1adc3508a75049a 0x27ac8588a6e9407))) (q (q (w 0x28163a385dd0c7e 0x10fc1d680250409 0x186461781bb0d12 0x177450284e30502) (w 0x15344f84a058e8e 0x119c02e8a050e8e 0x1d1c33f87329447 0x1742338a050a9a)) (q (w 0x119c502867e9467 0x34c4cb4a3980ba 0x28f60d581bf10c2 0x187c511887709c6) (w 0x343a522c05d0a9a 0xeb40128673000e 0x1a6c5228f470b5a 0x1d1c2ee8a39176e)))))) (q (q (q (q (q (w 0x153430f84e31446 0x191c02e8467140a 0x67426340079466 0x121c362857d0aee) (w 0x15340038747087e 0x28f42d944c788ce 0x1c30b84c707ea 0x153430f84e310ee)) (q (w 0x1e02e85dd1446 0x21841facbaf1159 0x264c044844f2116 0x1e02e800709c2) (w 0x224456844f0b1d 0x422a003c0070732 0x13847c1886115ca 0x224456850b1326))) (q (q (w 0x35f2263c44f00ba 0x15f62c4908b037e 0x21822c7c0891159 0x142c235402f805e) (w 0x3c3c26386590dda 0x1c45790510daa 0x113c044805d115a 0xf4c299863a800f)) (q (w 0x28ea235d0af103e 0x131e1908fd90446 0x1b2a299c20d16f9 0x1be230fc5f90eb6) (w 0x22d231dc6d7099e 0x1bb646186738112 0xb722cec2170b39 0x1c447481f869e)))) (q (q (q (w 0x3b7a45ac899111a 0x101c5104a0581ba 0x159c59d82490cba 0x20ba32ec8fd12f2) (w 0xc8c2554a23831a 0x28ce089800c8957 0xeba51cc0dd0589 0x29424d889f1d3a)) (q (w 0x1a7c34e86c5135e 0x130436885dd0d9a 0xecc3b343af90c2 0x268c2fb88a5184a) (w 0x29ac45380a51142 0x22a46a488af0982 0x6fc4c2449b8eb2 0x17742ef86cf114a))) (q (q (w 0x1d64454889f0936 0x13044308a6b114e 0x2eec61988a48937 0x222c24d80e11266) (w 0x22b43ac88a90eba 0x21846a488af0e9e 0x15146eb43af875e 0x17cc6f1449b8d72)) (q (w 0x22b42858b968be7 0x2d32499c1250112 0x21ca372c5470dca 0x6745ab8147008e) (w 0x21ce0878767096e 0x28f60448005116d 0x413a522cd8905f1 0x10144bc4a578812))))) (q (q (q (q (w 0x448c1094a71880e 0x752539c6a90542 0x177430a81790eaa 0x5e64c9828909c6) (w 0x75612082490b89 0x15fa120c5410df9 0x221a2a0c57b07de 0x9ac523457f93a2)) (q (w 0x39940fe41918322 0x3bca37ec1bf1d7a 0x78c19a4a7f8eb6 0x1b9c2a98730866b) (w 0x2a0e09284c48aa7 0x265a01bc035006d 0x31ca277ca3b09de 0x3df48994a8b8e92))) (q (q (w 0x38b23bdc7710ef6 0x8c7524a938672 0x2e32011c0e112ca 0x38625b810908c6) (w 0x15c13783c31211 0x1ddc56887bd0266 0x279c6138eeb0eea 0xc6407a80f1148e)) (q (w 0x6544b089a50612 0x178463a49098682 0x17fc65282c092c3 0xf4c600881a92cb) (w 0x14a6801852d0a52 0x136c2b481551435 0x197a0aac52f09e2 0x9ac43344db8a5e)))) (q (q (q (w 0x197e3db8bf284d7 0x3f2a3dbc1951861 0x2be4168481b84c6 0x3fc24f8e7690cf) (w 0x3f3207fc711058e 0x269640a83d30c1e 0x5ea54cc8391fb1 0x3da40068123078a)) (q (w 0x17bc0f1828912c6 0x2ab6767873682f7 0x295255ac5051b1d 0x1cda52ac21314ea) (w 0x1da22e7c4ad0b9e 0xbf42b64ac78dc2 0x18ac0e68aac85fb 0x2ab635d85bf0b86))) (q (q (w 0x14042b383e30de9 0x2b7e19f87749597 0x2a2a572c52b155d 0x1092545c2890bde) (w 0x7aa212c10f06be 0x2bae0fe8205008a 0x1b224d9c3d91365 0x1b263328669043a)) (q (w 0x3f9a576c0d91b6d 0x101c73944218842 0x2ae44838719063e 0x11c4346845107be) (w 0x13fc2b380d314c6 0x110c20b8080880f 0x16c049808b07e6 0x2ddc1ca407980f2))))))))) (q (q (q (q (q (q (q (q (w 0x812040c75b0722 0x15245a5408b98b2 0xe460c384568127 0x16fa1f9c82b10c1) (w 0x3af443044178812 0x20ae197886088af 0x22b24c4c3e51311 0x3c46894af1800a)) (q (w 0x197e00d865e95e7 0x2be62c485e71add 0x2bf635b86e70e61 0x2c1e5b88e5d0589) (w 0x27ba587c4ff1179 0x1433949ef8ea6 0x2c4e17b82128ce7 0x98e4d382631965))) (q (q (w 0x21824aec11312b9 0xa6c7254827904e 0x9de13b893a962f 0x1be249dc61f1151) (w 0x1b540cd8247060a 0x1d6c49d86af115e 0x22445684fd1152 0x251c362894f13aa)) (q (w 0x251e2fc86d09277 0x24ec454894f8eb6 0x187e359861e9277 0xcbc12349d5898a) (w 0x2f041ad8080848f 0x16f453b40818eb6 0x218404088a89637 0x26ce2a789b28103)))) (q (q (q (w 0xce435989551141 0x398c1ca86cb115e 0x22a43ad82890bf2 0x1acc88588a0872b) (w 0xa0c6704b219dde 0xe5459088ac9653 0x22a40408a7f10ee 0xfd21cac93b1092)) (q (w 0x227c4508089089e 0x22a45c184bb096a 0x2061ca88a30102 0xc8c55c8ef310ed) (w 0x7aa1cac0c50eb6 0x7f41c7804504a6 0xacc0d583050c92 0x359c43b828f056a))) (q (q (w 0x1d6c1ca88ad1e6a 0xe5606285f90512 0x2122324c52f15c5 0x261a1cac93b072a) (w 0x29fe69b84ed0bf2 0x60c53f8cef1159 0x29fe25d88a30a5e 0x253c53f81a30989)) (q (w 0x398c457494f890e 0x2041ca8861129e 0x2ff44ea40819276 0x1b1445089af1356) (w 0x22a449d80810eb6 0xe560d58f928103 0x18e40e88a4d0495 0xa0a3adc3470486))))) (q (q (q (q (w 0x309c125493b93d2 0x90c31c81d10497 0x22445c494f868e 0xf9c68549af800a) (w 0xf7c07a8fb693ab 0x4cc2298451002e 0x366456c812d0ada 0x62427f80c71032)) (q (w 0x2066202856c88a7 0x311c4af8bf90589 0x1414581432f865e 0x3eaa526c4ab0646) (w 0x329c2444a7f8526 0x2c0e2a289f095c7 0x1dca590c3231fb1 0x1c45f4773819a))) (q (q (w 0x10c16d4b2f919a 0x1c45b4b3f808a 0xbd44544b4b918a 0x2d564f0886085eb) (w 0x2d661828f17115d 0x22b44fe8289071a 0x22a40cd835716be 0x21824fec2f51146)) (q (w 0xd945f54b5f99ae 0x4b4077828906cb 0x3141ab81890eaa 0x228c424847310c2) (w 0x88e11182b888e7 0x21225b1c3211fb2 0x11cc4568b65949a 0xbd445188a913fa)))) (q (q (q (w 0x31540b88b9a96cf 0x27844504b6b968e 0x14145b588af1a6e 0x22b45b388610312) (w 0x228c4fe884908e6 0x183a239c2f51152 0x10e61f184390fe6 0x55452e8acb0cb9)) (q (w 0x1b5450d83250622 0x70c51c41558a0a 0x197651e88c48387 0x4ba313c6271181) (w 0x19cc46147f38206 0x9441f383a08ce7 0x17a42be425198ca 0x32e453983348743))) (q (q (w 0x3dc219ac5890bd2 0xc0a1f3c2b30172 0x3fc48f427984f2 0x78c7988e7704f2) (w 0x3cc207fc5e90b12 0x42f43b24303866a 0x14fc57e43359182 0x247e04488c08a7f)) (q (w 0x3fe43b830301fd 0x1aa440b849f04f1 0x3dfc39382dd04f3 0xbfc76581e30d62) (w 0x9e416d43038be2 0x3b2c0f186b105ba 0x78c7ab42798be2 0x96459c89d70846)))))) (q (q (q (q (q (w 0x2282211c30304f2 0x27f63b289e1a17a 0xaf423c8227219d 0x13143b289fd0456) (w 0x93c1b082bc844f 0x96459c88170d52 0x8ae2f882790606 0x97c13c83390ce1)) (q (w 0x17c417f874f115a 0x8ac445836190c2 0x1ac41c0824f044e 0xf5476582ff03c6) (w 0x205c35486a113ae 0xc0c13c82591672 0x16ac21185f101fe 0x205c3548e4903c6))) (q (q (w 0xc0c13c82591672 0x1aa4724810d0be2 0xc0c12c8b39102e 0x213207fc2790be2) (w 0x1d9419a90bd1f96 0x84564888b06c2 0x45c71d81571f3a 0xbfc0f1825f0702)) (q (w 0x9e424f810d0672 0x89e35885f11d96 0x78c1138f691b51 0x24641b5804d0be2) (w 0x9e407f89d9073a 0x119207fc5f103c6 0x3fc43b42278e8a 0x8ae66f8b8481ff)))) (q (q (q (w 0x43d212cc31b0f75 0x17fc3be430386ae 0x9e43048db2866b 0x228c59380fe84f3) (w 0xe0667b887686c3 0x3b21cec9e11159 0x32076c641077e 0x2c40f486751ed2)) (q (w 0xe041b080ff0bda 0x249c354887712c6 0x17b413c8eae8163 0x78c07f83810e82) (w 0x21dc0f180b110ee 0x2246ef88ac8163 0x9e60ef89ec81ff 0x422c71180251005))) (q (q (w 0x162435886cb0afa 0x36c16143618bd2 0x17fc5624381853e 0xe9470e8b068847) (w 0x127e2c485ad0b4e 0x14a43dd833f1035 0x3e46ca457d832a 0x16ae76e88a88b4f)) (q (w 0xc6c2d5826906f5 0xcec6e5431b832a 0x2c40ca857d0bd3 0x22b476e88a90636) (w 0x22bc2f8888b13ba 0xe8218dc8af044e 0xe862f885890c46 0x21222becdcf1a59))))) (q (q (q (q (w 0x8c635885f10462 0x119485f86631fc1 0x89c45786d50dea 0x22b4450823109fa) (w 0x228a232c0811ace 0x11942f888491baa 0x1b144a88a6a88cb 0x182650d88ae8bdb)) (q (w 0x2c1455484691149 0x17fc311c4fd062e 0x16ac18b84fd0df6 0x17c418b8a1b115e) (w 0x1c8a2d5c23109fa 0x286c4578edd0742 0x8c427e86ef08ce 0xc742f685ab10c2))) (q (q (w 0x1a12232c4651116 0x274c53545ab8076 0x8c423288ad0112 0x157c2628a6a88cb) (w 0x11942f6823108ce 0x17c44d188488463 0x16ac16742318462 0x22ca232c28f05a2)) (q (w 0x192c6d745ab923e 0x19065198cf88bdb 0x1906320810919f1 0x198e580902b1561) (w 0x17fc64c86790669 0x35746aa90f0866b 0x2cdc61a46718332 0x39ea33ac4fd0bfe)))) (q (q (q (w 0x1ce44e14679860a 0x38c0158ea48d0b 0x22444746f59846 0xd0460b477d911a) (w 0x29ac25a88a29007 0x247e2838aa49037 0x206c45089330461 0x1554516481b913e)) (q (w 0x12ec45149278c96 0x1dc240dca6b1036 0x5f441d49d3981a 0x20ee34a8a1c82fb) (w 0x29ac0df849f0741 0x22821d0c5f110c2 0x2c425888ad1bd2 0x22bc44f881b14d6))) (q (q (w 0x22a43588edd1dde 0x22a224fc0811116 0x2eec50d46b19caa 0x13f44548edd115e) (w 0x206c24f86b1115a 0x2aba24fc0811116 0x141469b46b18c66 0x2a9a4ecc18913af)) (q (w 0x206c36a83a10a0a 0x2786377849f0cb2 0x1bea4f6c4b11141 0x28ce54289fd9776) (w 0x22bc11385051116 0x1bbc32c83a113c2 0x227a113c81b093e 0x2ca440143a193da))))))) (q (q (q (q (q (q (w 0x11c423685690736 0x206c0ca81251512 0x22bc0588d671116 0x17c41188d2513ba) (w 0xd844528227115a 0x22821b0c46710c2 0x17c6456849f8112 0x206a1b0c361044e)) (q (w 0x29ac1b083a10636 0x3b5483b431b8462 0xd841d088ad0636 0x89c40d8a6b0462) (w 0x14bc513888a8637 0x13fc1d0436181f2 0xd84535831b1036 0x206c11880b11ace))) (q (q (w 0x1b84847913a86c3 0x22b41b088af0e72 0x2184113831b09da 0xc6e18a8e26844f) (w 0x89a1b0cafb1585 0x222c05882310636 0x20444548039ace 0x89c20d80b09037)) (q (w 0x2c640188ad0462 0x4b2113c1cd1ce1 0xc5c03e42318172 0x27866f4888a9007) (w 0x113c04483f50149 0x227c69c84b51142 0x1d0c75a85dd1646 0x56c15940a58d5e)))) (q (q (q (w 0xc74147886d1436 0xfd624f889e82b7 0x227a3a1c5a51aca 0x227a436c8af1b36) (w 0x254425a88a11266 0x254625d855f0d8a 0x2e82513c5ff1741 0x16344a88b83150a)) (q (w 0x227c04488ad0daa 0x432251cc0a5115e 0x24420485c10fbe 0x309431685df15c2) (w 0x1d643a788a9115a 0x26b405888a70b0a 0x28e44a880a5115e 0xecc612474f913e))) (q (q (w 0xf5429185768fbf 0x21b4445452387b2 0x1d0c36888ad0eba 0x22942fb8951014a) (w 0x172445447438e9e 0x2c445389511706 0x1d0c2d288ad0daa 0x35da2e4c0a5115e)) (q (w 0x21dc60f800d1dda 0x2c44538d190b92 0x2e0c45480a5115e 0x1d0c2d288ad12a2) (w 0x3cc45a888a48b93 0xc5c36a8e1b10ee 0x22844e888768e9f 0x1724430874f1fb6))))) (q (q (q (q (w 0x2e0c45480b1114e 0x1d0c2d288ad12a2 0x22922e4c0a5115e 0x222c3ae907511f6) (w 0x169445488ad0b92 0x22bc05888a71706 0x2963a18951014a 0x1d0c05281051091)) (q (w 0x220c392882c814b 0xede1db90ec820b 0x3fd457085011299 0x18b436a85df0b0a) (w 0x1c962278e308b93 0x21823a1c33b15bd 0x3e9423e474f99aa 0x20b62978ada88fb))) (q (q (w 0x1554487841f1459 0x182c3f4486d8d72 0x33c74787711ee2 0x1bec34686d7017a) (w 0xc8c74686f91572 0x14b42b346d7851e 0x100c586490f8856 0x100e19186d70df2)) (q (w 0x1ee24a6cbf110c1 0x2a64811495195a2 0x24861a08920935b 0x1cba4f7c43f13dd) (w 0x336251cc6471c0a 0x25944304a3d8ab2 0x29ae18b8b0492cb 0x29a48bc91710c1)))) (q (q (q (w 0x2182053c3d90a9e 0x13c42b4429f853e 0x2a6630586fa94e7 0x2a9631a8c430cd1) (w 0xc3c1488c3307cd 0x290a553c6d50272 0x290e7ac89070b7a 0x2ac60c380c51ed9)) (q (w 0xdec69482172255 0x218210bc3131072 0xaa415341b7836e 0xaf615e8860854f) (w 0x2182160c2c110c1 0xafc43042e385c6 0xc9e1938860857f 0x2182196c32d10c1))) (q (q (w 0xb1443042c38586 0x3ae15480ea858b 0x218206bc0d710c1 0x37443040db81b6) (w 0x38e071886081bb 0x21820dec1bd10c1 0xa74430429b8536 0xcae1958860853b)) (q (w 0x21820dfc1bf10c1 0xaec43041c5838a 0xcce19988608577 0x218241cc9fb10c1) (w 0x294c43049fb952e 0x2906520886094a7 0x2182057c2a9015d 0x2db44304a97977e)))))) (q (q (q (q (q (w 0x2b165ba88609587 0x218256fcb1510c1 0xc044304ac99592 0x28de51b88608603) (w 0x2182580cb8710c1 0x2e044304b05968a 0x2c565b88860961b 0x2182593cb7310c1)) (q (w 0x248c4304b2997f6 0x2cde63b88609247 0x21822ecc5d910c1 0x3544430495f92be) (w 0x2d9e6bb8860968b 0x21825adcb5b10c1 0x26e44304b47968e 0x2ce05988609373))) (q (q (w 0x218249ac93510c1 0x175443049bd937a 0x28ae51588608bab 0x21820a7c14f10c1) (w 0x34644304b6b9e22 0x2dc660f886096db 0x21825b9cf8b10c1 0x35c44304b759fa6)) (q (w 0x2dee1548f7496ef 0x21825bed06910c1 0x207443047358e6a 0x2fe05f8860903b) (w 0x21825c0cd5f10c1 0x261c43049c7938e 0x4ee09d8860930f 0x21824c2c98510c1)))) (q (q (q (w 0x3f4443048099012 0x139e27388609707 0x2182248c49110c1 0x6bc430466d8cda) (w 0x2e1e1548e20835f 0x2182400c80110c1 0x26d4430486b90d6 0x1fc63f88860936b)) (q (w 0x392054c2a90151 0x5dc43040e58552 0x28e051886082ef 0x2182502ca0510c1) (w 0x32bc43046fd8dfa 0x2e2e75288609713 0x2182011c02310c1 0x91c4304b17962e))) (q (q (w 0x2c1e5838860848f 0x21821c0c38110c1 0xaa41ce41c38386 0xe7657c88608553) (w 0x2182197c32f10c1 0x19c443046638cc6 0x19d633a88608ce3 0x2a8237ac6f510c1)) (q (w 0x5c00a846f0d2a 0x2a8625b80a690c3 0xbe257cc28f1631 0x1b5438d88fd081e) (w 0x35478582b89633 0x1a241f685b281ab 0x436c31446898c2e 0x28760e88a1c971b))))) (q (q (q (q (w 0x341468d8c2d19bd 0x310c805490b9216 0x3dcc3338fff05ce 0xf844bc89811fb2) (w 0x2b1c3994b918daa 0x1b5a563c6b70e6e 0x100c2b346d78a0a 0x100e28286d70a5a)) (q (w 0x1b5e374829d0d59 0x2e56257845b08f9 0x33125cbcb270b5d 0xc2c12c4b9b8d72) (w 0xc2e7968cc684b3 0x1cda2cec21d0b39 0x1cb21c1c72d0706 0x153e35c86e70a9e))) (q (q (w 0x22f446b857f1195 0x22b422288a28aff 0xd0c1a3888b088b 0x2e7634f82c08e5b) (w 0x183a5a6c4151699 0xc5c37c8d2907d2 0x2e9e5ce86cc9743 0x16a25d4c28d0581)) (q (w 0x244a34ecba70d3a 0x11a473d47438e86 0x11a627e8a6b062e 0x9261228249149d) (w 0xc7e186831f1fd9 0x71c2d882370061 0x71e34786f68063 0xf6a11bc323110d)))) (q (q (q (w 0x13412e445d88ba 0x18640e285b284bb 0x16c634d8cbe838b 0x1f32489cd1d0b65) (w 0x13dc51b47cd9596 0x14bc4bd44f78e06 0x14bc316897a8e07 0x556297815492f7)) (q (w 0xdd2535caaf1721 0x3e41a449ad935a 0x11ac22a87cf0926 0x14ac539446b944a) (w 0x1a1635786848f9f 0xdca3e1c7c30775 0x8961348667044a 0x12a21b9c343216d))) (q (q (w 0x41f43b944a9896e 0x3342324773819a 0x26664cc837488cb 0x1ec434587dd0b81) (w 0x5fa512cca90e36 0x73c5274aaf8842 0xec49441cf868e 0x1a3c746403b949e)) (q (w 0x2eae1a08e2c974f 0xf7e23883df09a5 0x39ea54aca950585 0x13f418b913717c6) (w 0x1bce3798470975f 0x26cc60984130d09 0x104e35980b10e72 0x22aa5d8c0051141)))))))) (q (q (q (q (q (q (q (w 0x27a448a4bb3814a 0x2efe0de82c4977b 0x1e25e0c03b1e6d 0x2dec3854bc78332) (w 0x28f2486c6e1121a 0x2c945274a3d8d72 0x14d42064b25868e 0x2472206ca710c6e)) (q (w 0x1be231bc62d205a 0x2a7437e491d95ea 0x8d237ec5eb08ae 0x131c73a4a718682) (w 0x20e437e4af5868e 0x141458746fd8bd6 0x22fc04488cc961f 0x122e0ab848a96f7))) (q (q (w 0x2f3e21a818d0ad9 0x21f443c800710f5 0x20c4044883297a3 0xf541ec851c97c3) (w 0x1476615893c87b3 0x24f65b38da9122d 0x6541478a1d1215 0x40c00180589217)) (q (w 0x1ee03d8cc0943b 0x32da5b3c199193d 0xf4c4d682591886 0x65c67687cf0f8a) (w 0x37421641978daa 0xcbe5a2832e84b3 0x9623e2c7451a65 0xafa12cc8a112ce)))) (q (q (q (w 0x259c5b547cf9056 0x66c4508259001a 0x66c0898f5a84b3 0x257c1fd8c46935b) (w 0x12dc7ad43fb9056 0x96408988a3034e 0xa7c16042599142 0xcb40e14b4581ae)) (q (w 0x5f6567817c8387 0x1f3a123c755048d 0x38d25f1c0d7053e 0x4d41ec83db1c2e) (w 0x3b0c09d895f07f6 0x4ee35c814f138e 0xfcc1c38f1d0e6d 0x2efc4828b89093a))) (q (q (w 0x70c0de80651dbe 0x1ae40848113001a 0x19441e541c39702 0x1ae439b84ad0c9a) (w 0x13a421283da87f7 0x18941ff855907f6 0xcb41f9837f00e6 0x2cc231855f0892)) (q (w 0x24141c64073801a 0x1cc16281b703ea 0x19c00689230762 0x70c0a0805f00ca) (w 0x53c5c0813b0a3e 0x172c2c540738abe 0x1ba414e86b90dae 0x3dec12d80508387))))) (q (q (q (q (w 0x1cdc0e186a70932 0x7b40fb86e90d72 0x115c2ac829d057a 0x2e62028c38d1cca) (w 0x1441f982bb070e 0x44c02f814706be 0x1cc06e80d7001a 0x5f42b640519702)) (q (w 0x70e0d2818300e7 0x4ec456850500a2 0x228412c8db50abe 0x3745ac8bbe80a3) (w 0xcc5518bf68277 0x11c436a8c5d1fea 0x2294453800d08da 0x2d406b89a1115e))) (q (q (w 0x17d43048305058a 0x14409d89e30bde 0x37c209dc2590a0a 0x7b62828609060a) (w 0xa2409d81f5836e 0x37c209dc25900a2 0x6fc2718a9d064e 0x177441c82050406)) (q (w 0x22b209dc2890276 0xb1209dc13b09ce 0x7d606b828903ea 0xa240fa832d03d9) (w 0x964028800d115a 0x91c09d806500be 0x44c760413b8336 0x2f8c4158bbf001a)))) (q (q (q (w 0x7d627f889e83db 0x70c0fbc55f029e 0x1e614380788387 0x3403c8a2300e5) (w 0x2f8c0e181ed01ba 0x2f32039c1f70abe 0x1d840fb8609060a 0x1cc45686c50abe)) (q (w 0x96445080510276 0x1ce2e488a680a3 0x22ac45788a50162 0x3be203cc25900a2) (w 0x276c5b5813b96ae 0x23b425c819b021e 0x1e602888a100f2 0x12e40e1c6b31ff9))) (q (q (w 0x2f341a683f283db 0x316437e866d0336 0x17540df81ed0ec2 0x9642af86ef00f2) (w 0x219445540799142 0x22840288079115a 0x1e430f88aa80f3 0x2c0203cc0511142)) (q (w 0x1f1445541f7822a 0x14602888a100f2 0xafa03cc7250b1d 0xa7c72c42478d4a) (w 0xd6c6f8800d1cca 0x91c0db8bbf1322 0x8c77c4259858a 0x8e78984bd16da)))))) (q (q (q (q (q (w 0x8c44f80071155 0x2e8a011c0510eba 0x8c12c8327065a 0x96e1938e648047) (w 0x141437d890f0b71 0xc9c1968f148577 0x3c5a15fc19b04b2 0x96441588ad060a)) (q (w 0x36dc5028f1886ff 0x264412c82bf0712 0x144243814f0986 0xdfc15f8abf0046) (w 0x29aa011c0231146 0x37f47d98535068e 0x178c36a8b1f1e06 0x178c02e414f8c5a))) (q (q (w 0xafe4d0802284b3 0x113c2c78d230045 0x229a011c051057e 0x29445140518162) (w 0x13f45308022814b 0x35fa15fc44f014a 0x1421bfc7450f26 0x356c09d4389a0de)) (q (w 0x2c40cd810f13b6 0x4246ad413b8972 0x2282084c4b90162 0xafe15f813b8276) (w 0x227c15f858f0275 0xafe48e8ab88277 0x12fc0a489371285 0x2bb21d8c19b0276)))) (q (q (q (w 0x17c032800d1272 0x4ee09d84bf0762 0x12345cf84150d0d 0x179c3a490c30c7e) (w 0xf5c35084de8763 0x17bc1f883db0aaa 0x153c5cf8bc91516 0x3ea21f8c63f0e92)) (q (w 0x17442e983b3039a 0xecc11343fb81f2 0xce47dd82d5044f 0x18fc07c83fb0b62) (w 0xb9c65443fb8d6e 0x3c407a877e85cf 0x28821ffc12d0266 0x1a3c5259071081e))) (q (q (w 0x113e39687f8884b 0xdd4558823d1015 0x4cc096837b006a 0x1c3a22bc0c5062a) (w 0x56475a40c7818e 0x212a0acc00710ae 0x2134006815916e2 0x213c090811d022e)) (q (w 0x1aec1b582e3031e 0x213a08bc187152e 0x20c20acc18f030e 0x1236419883d000e) (w 0x1ad440e899f0316 0x2cfc022836705c2 0x21cc086829b00b6 0x123202dc54b06de))))) (q (q (q (q (w 0x1b8c4cf818b1396 0x21cc1e3805b0282 0x60c14d854b16f2 0x3734246405b821a) (w 0x12f426084b70316 0x43402d89350142 0x63c0c5883480b7 0x60c06e814100c2)) (q (w 0x20d2030c10d00b6 0x16c086818b1b9a 0x22cc2d5886e8143 0x267c06b800d1362) (w 0x45c14d88d90142 0x26c202dc06100b6 0x63c02d40618536 0x16c0c3884880b7))) (q (q (w 0x2860db89fa80b7 0xc146194117946e 0x3474388a286cf 0x30821e3c45b1bae) (w 0x142cb448d8dc2 0x18ec539449990f6 0x137e3a68974893b 0x139e35c810f0ed5)) (q (w 0xb5a152c2a506a1 0x1ae44d942d78d3e 0x13a6324858e86a3 0x29a28fc6b7124d) (w 0x68415640a78d72 0x14d6536858e855b 0x207a2aac0b11bcd 0x1d1c58145978536)))) (q (q (q (w 0x16e635c8aa08b57 0x163a2e5c6b51a95 0x2c464e45d19b36 0x187e39e8b828bab) (w 0x1ac2312c0b1158d 0x1adc2e746498c6a 0x13de38284f68b9f 0x42821dac3b50819)) (q (w 0x874131440d8bc6 0x98e0658860843b 0x287a284c5850a11 0x2c4c12346518536) (w 0x8c2123c6a51592 0x6fc2d7423181e2 0x3fe2343c5f50cdb 0x3343b985990de6))) (q (q (w 0x1ac65b188708d3f 0x8ce1af89b70465 0x109201fcc43007d 0xb4416a8295048a) (w 0x101431d82fc848b 0x1b4c37c42958ada 0x201c3b8843c85a3 0x102c23542fd8a12)) (q (w 0x3adc53b8acb0132 0x14bc6f4895509b6 0x416c122440b8daa 0x91636a834120e2) (w 0x32409780150569 0xa040dd81fe884b 0x1944b1800c83ff 0x11ae3608f9e887b))))))) (q (q (q (q (q (q (w 0x1c413f80630129 0xc54133845689b7 0x2c2c5ee4267818a 0x115e35a905d05b6) (w 0x21231dc18704cd 0xf14006817f09b6 0x12042ba841f0ae2 0x2cc439b8a55094e)) (q (w 0x1aac15182550baa 0x1afc8638ecf0d52 0x1892042c1e306d6 0x269a1e2c36d0c9a) (w 0x14042988561154a 0x108449645618daa 0x156477b817f0d46 0x7cc71b800c8ae3))) (q (q (w 0x16ca0f9c06500be 0x1db22bac617074a 0x14541d288a108b6 0xf2402687d08daf) (w 0x23e2026c817069e 0x10fc30b82890ebe 0x10fe0f0883e8793 0x3e456985bb15dd)) (q (w 0x3640a145bb8d22 0x1a460328fa28c2f 0x3d7230bc1070c2d 0x1442546e38d22) (w 0x1aa45a946f390b2 0x3bc16d82e10672 0x176e35f81e30bb6 0x7f237cc0190369)))) (q (q (q (w 0x48c16d41c18382 0x371c095412383c2 0x4ae360845b1aea 0x1bee6c68a1708fd) (w 0xe601c803d025d 0x251a01ec1e308d5 0x21b457d412f8e82 0x235c44890d712a6)) (q (w 0x116c1828323062a 0x257457d86fa8dfb 0x4aa37dc45b1ba2 0x172c006412b822a) (w 0x175222fc6ab08be 0x1abc36745cb8672 0x6f458b47058bee 0x1c9603290368e1f))) (q (q (w 0x1d8608881e11c85 0x1dae55c80b50669 0x1daa3b6cd591ae9 0x21f439588cf21de) (w 0x51400688d7022a 0x1bf450c8ee10df6 0xeac43146fb91a6 0x1dc602f89688dfb)) (q (w 0x7bc29381cd1999 0x12920f7c62d171e 0x328c5a44773955e 0xeac5624793939e) (w 0x267c34e86d08f8b 0x10747ea469d8d9a 0x1f460df8a2a883b 0x16a2405c0dd177d))))) (q (q (q (q (w 0x3b2c4cf8b1708be 0x1acc3ef8d7488bf 0x1db622d876c8b53 0x11e02180471ae9) (w 0x1f423efc9230bb1 0xb9410147d18bee 0x812101c2db05c2 0x6fc52042e58502)) (q (w 0x207e0f18ec4903b 0x265a41ac2a3214d 0x370a00dc01d0036 0x1024249430f861e) (w 0x41c41a4495892a 0x7e45a2800c906b 0x8020fcc05f00ca 0x93c0fe48398406))) (q (q (w 0x18e44c0483d85ba 0x40d434c483f8686 0x2cec38d894512f2 0x234234cc6d50b0a) (w 0x234c46c889107e2 0xd3e0db834e90c3 0xd64159828d137d 0x213c0908305018a)) (q (w 0x219635c87351b6a 0x21f420d832d1479 0x235c6da884f10ca 0x21be1af838e90cb) (w 0x28e2432c8650512 0x12343838a3707de 0x129230dc6e10c36 0x1c1e1e58b9b0996)))) (q (q (q (w 0x11410981b70409 0x1240c048f983ba 0x47c3748b9b02a6 0x25ac638835f0aa6) (w 0x8ca005c6b90016 0x3d8a024c0ef18e2 0x10f40068b2b083a 0x4fe02f8065027e)) (q (w 0x73439280ef15dd 0x12cc77081fb001a 0x11e402381fa82a7 0x343858b5f03ba) (w 0xaf407186a5053a 0x20ac1c08b75058a 0x17bc13c40478512 0x8ce28f83608303))) (q (q (w 0x223213cc54317bd 0x3c044e143619a7a 0x151435c851f083b 0x147e7b38de4887b) (w 0x13de2fa81bf09ee 0x154e2fa861913fd 0x10ec291472593e2 0x17d40df85b28a47)) (q (w 0x151424d8e2e920b 0x179c410490f8d72 0x42c5378a029043 0x19344ca410b8c7e) (w 0x1cc439983930dd2 0x19360d486628727 0xdf440682470705 0x243c24d841f142a)))))) (q (q (q (q (w 0x1ae422d84af0362 0x107c48742478a8a 0x116c25781b10e66 0x15f423f437d8a8a) (w 0x14fc1ed4383942a 0x1a9451f453f8bda 0x1a22f6c6b71b46 0x23e40fe466383ba)) (q (w 0x203625e8e148dd3 0x2034412850f0af5 0xf6a287c4bd034e 0x1b963728241169e) (w 0x12f40d386170dc5 0x1b8e25786e48c2f 0x1cd41c7834f13f5 0x904378434f8512))) (q (q (w 0x12f4120c50f104a 0x15645f2450f834e 0x12b41d985c28dcb 0x41742358729039a) (w 0x1ae435486a70b06 0x118c77e45c3822a 0x1b8437246f18546 0x1b9643b86c50ed2)) (q (w 0x284c09185c705ad 0x15641b5897119ca 0x45436287690dc2 0x80c0dc8bdc8b8f) (w 0x1c340be8fae8407 0x80c102822904fe 0x28c435c86e10de2 0x1da44c985c31d8e)))) (q (q (w 0x171c45181150d8a 0x1b94453813f0306 0x7cc0a3413f90ee 0xa8c62c41f3821a) (w 0x4344b981470407 0x40ec75688b88b87 0x12642e1819917c2 0x4fc31381690986)) (w 0x1b143b486e11326 0x27f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(3,123703179010133),(4,69823915677937673894011027),(5,5192928284125122867516860558983292),(9,17593863946245),(13,37936842579973),(15,8892267504412428337297),(17,12953264180),(21,990910679572848773),(23,127008962437172),(24,69219341984059481622904965),(27,47832446869511),(28,39034340671495),(29,34088551882759),(30,1040449723704950937),(31,38387896282753508818911248),(35,633901773564504360602482016308),(36,42540468503560864622312592533909110807),(38,574474002033391397287658709164),(40,2039910),(45,100609676443681),(46,66527433515093),(48,118209782014004),(57,69517920663847982378786902),(58,53332622876737),(60,53332153114692),(61,788217905451991176),(62,571992890830938144),(63,139103321989303),(64,16711688304),(65,4058752127208035393543),(66,631425590885575341218035327126),(67,5903647235701958410256),(68,16979255381),(69,1044931881580306578),(70,68916446482411162749247630),(72,572025879736934494),(73,77380661380305078804144288),(75,132506252222516),(76,69825297080375),(77,252570296601189082355875618862),(78,1080995317645107374),(79,414377896640176147),(80,103366375350324),(81,9335083949869669654580),(82,2039904),(83,1148544363515281623),(84,9298122900023875641394),(86,954868682508107837),(87,100067571884085),(88,2040039),(89,968358592548855860),(95,125906699345972),(96,50583239565331),(99,68725181480985),(104,4685981960860726591535),(106,46733271146501),(107,84122639949876),(109,117107988783156),(110,84122639835188),(112,1148541614467260563),(113,117107988668468),(114,83572884037685),(116,70126220505415531740192793),(117,954845044417790005),(118,8892375605649576943782),(125,97311141625888),(126,633902377990552206066352316566),(127,3210116310531607797785),(128,84023517582450822507331602),(130,72542264440274665255387161),(132,136903627317395),(133,633902378396466153429483135184),(139,1139511322717036596),(145,118210252169351),(149,69521204589672050697101465),(151,140204444623064),(156,563017031214342189),(157,16711688345),(159,349852647205438209635938264645433911853109),(166,118210050556051),(167,38388007003780587916550199),(168,9445872500154771898583),(169,4361245480440631997371145244827701),(170,69827377766487),(171,12819292332),(172,123155503390753),(173,572025876515315765),(174,51130982113313),(175,270233571573309445),(182,5192910944804581875748044406980753),(187,1031441424602669108),(188,9335088446322269692009),(189,1085494518219284663),(190,131951059804241),(192,1108018014988288175),(200,4685981937217938071569),(203,4686035998007196393489),(214,9076622334260735811609),(215,1148557009911996468),(216,9076811516241478590662),(219,11611185204),(222,11074052148),(223,15369281588),(224,1044961019443855493),(225,136904567357655),(226,8892375604548789968948),(227,68726724984883),(228,138552692613170),(229,1148557009912258713),(231,571987392802971655),(233,463918594066161671),(234,468430990793498671),(243,1139547059529613432),(244,8560329705974398378119),(246,136904567349401),(247,534855083486272505822936105063),(249,9076847541737814753433),(250,14227873885),(251,9076766458802043297844),(252,128103373414452),(255,8892375604547246407816),(257,100617327681673),(259,609136020865042665324292497545),(261,4648863265240792809516),(263,1085494519158989007),(267,562985691106353184),(270,269901155030468521481835331633),(272,1044935730676490404),(273,490925348289355796),(274,4169459613796336648237),(275,9408924972660919164967),(277,314470925711986937148620578848),(279,68725987065873),(280,247727118711201811),(281,77380661434351572800413889),(282,4686036000755103023157),(283,1135007165749575733),(288,633898146196754209955879583897),(289,30239925592079),(290,314474553042879642188718202902),(291,633902377621630835392586981428),(292,61026586763311),(293,38387453335714109019439118),(295,12819341489),(296,802221719300356454291347898377),(298,1148555359436914863),(300,544997684231725141),(301,106115557105716),(302,9076694405056833142919),(305,382835107062423557),(307,35737684934681),(309,68727060570129),(313,140203236122769),(315,1153027620231135377),(316,77380144799410672119767247),(317,2398351474449956642822),(321,1787959290313760772),(322,896276805966422054),(330,37782510959200007860224032),(331,1108003718115508287),(332,628947897750361596845895303334),(333,12282388532),(334,12550823988),(335,12013690932),(338,139101174456467),(339,837769598262722613),(340,1040449171868319797),(341,414377898989232148),(342,1013430876934627473),(343,51682885181459),(347,4612100382582011887636),(349,4612194978517433679918),(350,103366039732276),(351,534854480019374285745644036149),(352,97867541938228),(353,846774597487591476),(354,103365100077108),(356,68010194893606654997430422),(357,1139543211641413806),(360,137997098647612),(363,8191322751510859112615),(365,104465886920854),(369,1107989974219931700),(370,1085495065156288648),(371,69826370838587),(373,38387195193890916597440534),(374,468430991934496847),(378,123708011634800),(380,3542202753600629358668),(382,170161290143531123540902925155333061099524),(383,140754200363191),(384,9298023809293376192564),(385,106115154362503),(389,2576106208444461033808192818479136),(391,68723436593172),(397,35737819324441),(399,18438148129687273660932100),(403,106115557187636),(405,139100906020916),(406,106115557072948),(407,77078356160944772532568116),(409,139100905906228),(410,534854477731978015660810477628),(421,4648867771589467684908),(422,1153027619224346784),(423,9445840983751728226356),(424,9445881515601102069975),(426,77078356133924276428005582),(429,12953575596),(430,1148556456263917743),(432,1139534415010627648),(433,140200551833772),(434,77380587377136758183821462),(435,851250156950921317),(440,103908211408921),(441,572019281391788079),(443,31435871794158843229233184),(446,633902378211949169247122006206),(447,9408960995957830828192),(448,959370085729984564),(449,68010047306144916779876404),(450,53332421533776),(452,9187050574587093590103),(456,30528771529027802861084692),(457,5192928282312324474437675840405664),(458,90719708962869),(462,1085494519158644788),(464,136903760986196),(465,139096341798996),(468,29138735996936),(471,136904298405940),(472,9408924972111030304961),(474,572025879065714767),(475,21103786600412696970201225015891206183),(480,9076798001593970188423),(481,572019281593229374),(482,77077876478042664596930735),(483,626472017007635983251549601888),(484,1085493419378843841),(488,88255274419400942658158596),(489,224306412503116),(491,9408884439714182652111),(492,123160135106767),(494,72543444770686604279021585),(495,27808430162463454560198676),(496,4612235519711716900941),(499,30225359338372845508173830),(504,1148550411634532545),(505,106115557081140),(506,16980295892),(508,14228693133),(509,631422266376505425373113540633),(510,68726725287996),(511,2029285977041364189188),(513,563003285574180917),(515,4685909895568832258101),(517,314474553042879639991171342361),(518,55313042265361691200700503),(520,1139543209829449916),(521,631425893781194101271981383892),(523,4058752127208774164559),(524,9445881502405955821775),(525,68723168157721),(526,77380661434359819808784590),(528,15436669071),(529,4612194982366664163396),(530,238718269719232517),(534,972895729965277332),(537,314474552415622775944287592494),(540,33853944789822183766851600),(542,9445881522747994808535),(543,104465886666884),(546,106111194366006),(547,1148557008301646014),(548,131956429430928),(549,140204444623077),(551,4686031508153813434415),(553,53332018651161),(555,75567051163834217292546180),(556,14351972260597132320786),(558,117112150016204),(559,75263602223817844864352308),(560,1148541614467752086),(562,3173222820734921252885),(564,70126146709437536547643445),(565,968374537145335961),(569,12953510000),(570,563017027993190445),(574,69219120722233432773116110),(576,999917328870719671),(577,626472622134718654160500687036),(580,118210453495986),(581,968374537145385126),(582,1153061709319610556),(584,1044961021926613044),(586,47834259382294),(588,1139528365683712054),(589,9408852906269715611783),(590,563003285842657312),(591,16980295765),(592,4649007398023202455628),(594,999917878962077846),(596,8302034750498168823961),(597,68723033915417),(611,572025875844210733),(617,27808430148951556166459412),(618,14757823148216879308818),(621,936843840987472005),(623,1139547611097391317),(624,131956697145449),(625,126459139006569),(626,9408979014206107541697),(627,1148536116573946009),(628,572010484829167648),(631,247727119650816006),(635,633901773564567415396318699572),(637,70126220505421030774784055),(644,4464575992126815543303),(647,9445818456958840610969),(648,277325772619590373231521382449),(652,292764215503224854),(654,631425893781103968249021530192),(655,77380587593332633128894628),(656,138553499295951),(657,633901471333094497890808266959),(658,68725987065881),(660,15053106176229332672544),(665,138551351550127),(666,69824827531324),(668,19647332212725034982252566),(669,1148553160883421371),(671,9445881510652964077758),(672,9445746397715736666272),(677,123708950913159),(679,1153061708313092311),(680,1108005919353659542),(681,1153054011127627949),(682,77380661420850671200747726),(683,1031446924644491461),(685,9445818460806795747517),(686,508963937866604583),(688,21104030014091880470053096371689832492),(695,74357239909522245437104278),(696,5172623587974540012731840551133334),(698,8892375604549931081892),(702,68010231787098102293971092),(703,9297717512285738139702),(704,1153058409375506585),(707,213861857525859),(711,8322211925),(713,999917878962077875),(715,9076667379610039926836),(717,7896071221203576725568),(718,468429893160804397),(719,37480722248663321169739820),(720,4169459613798752854093),(721,4612194982366663966756),(722,139104932864213),(723,3579060199205053341716),(724,5050854846393859012713111079411813),(725,9408924968811555643564),(728,1148548762098712766),(731,1044962119425319062),(732,9408875429215923265689),(733,3800475183379724541977),(736,98531513050719486512644174),(740,38388006967746293205311574),(741,631425591586592153365460287551),(742,139104932995288),(743,5172633488774476053746941877870742),(744,69824827531329),(746,631425591586592153365460287678),(748,1026939476591665204),(749,1040432127760121943),(756,562985691509088288),(758,1148544913673560247),(760,14362312789),(761,1121528813736173783),(769,123709353812121),(771,68727060791341),(772,139646366089276),(774,508942495712141344),(776,35737148006417),(779,1013427027100229785),(781,77380661434359820882386996),(783,9408979023552896049204),(784,136905372737751),(785,70122309674080214276644917),(786,631421964366411451708906930366),(792,562985691240636452),(795,4685981958661636341798),(797,4362510361),(798,38085258954455229361668140),(800,8523395679932774555780),(801,7969952794534355320966),(802,1148557009375387855),(804,38388006967750691788636218),(806,9445881507352281227316),(808,1148518521837371444),(814,1139537163924217958),(815,3320792278522472734741),(817,6457112610508662448260),(822,1044961022799544372),(824,972861642084851764),(825,1139536064412590180),(826,366468034729768109083302993972),(827,1139543212379906212),(828,851249055560015940),(830,1148557009375502524),(831,17114325164),(832,35738289086489),(834,1148557009912316124),(835,1085493419445878836),(836,77380144830940816575168676),(840,1013427027099984005),(844,2576175536109455283082613892792364),(846,9445854480808056922164),(847,4612176966317813178393),(856,2576175524018721153735848651767828),(865,126457864577158),(868,279807698175818434919547650064),(875,1031448024021835862),(879,68726725288027),(881,9445818456958974992544),(884,8560127016499953066036),(885,9076816018191838306482),(886,1139536064413335652),(889,5608368711287790272536),(890,990910679572586548),(892,1315106069726666773),(893,23295358748843218734010182178806658113385119088693),(894,8449581681490282053765),(895,572025876515315760),(897,572017632325853206),(898,140204444524760),(899,42374172972746025171570090558960615558),(903,959367336212602932),(906,1148536114761842854),(910,1148557007093506231),(912,9482775003198496850098),(913,1080989263283847228),(914,77380661380307278230061239),(917,127008962683013),(918,572025328839942191),(921,1153061708313116862),(922,1107991623890296884),(929,30225543850852327656562692),(935,1148557009375387700),(939,175654130839355399),(941,4685941425712012869679),(944,1148524020133732487),(947,123709488152729),(949,4381527874628597679117423983648821),(950,74357424381469331945603206),(951,216055242866692),(952,7969682573057946550336),(953,69521425955105634350530710),(954,213858904293420),(955,222652312633348),(956,3318039),(957,279803768539697356875224891396),(958,1139528367697559616),(959,81073589989720068),(960,1148554808607285441),(961,3252489),(962,3350793),(963,1139538264443338925),(964,3318029),(965,3186959),(966,3186967),(968,3252503),(969,534855082268683806469490794558),(970,1153060608666992819),(971,3350807),(973,3350811),(975,3219749),(976,3252517),(978,3350821),(979,3186983),(981,140204444491989),(982,3285287),(984,216057927548972),(985,14646976032994075500562),(986,217707194990636),(987,4612122914325856264217),(988,222105241501740),(989,224854020571180),(993,2576145825246059550562883025297414),(994,8449577176787116400692),(996,463924093772226582),(997,68725651185689),(998,2576175541549400078894363406999606),(999,1139516820543406132),(1000,1121522215592075316),(1001,572025880273887333),(1002,140198000640052),(1003,3318085),(1004,4686036006805034360880),(1005,3187015),(1007,972894627433701428),(1008,3318087),(1010,14942268070955837972498),(1011,562985690569318417),(1012,217709342736460),(1013,15052948535398095282194),(1014,224307217989731),(1015,4132476041012858945552),(1016,1148524020133584948),(1017,688320655740154108318809391110),(1019,216060880781411),(1020,572024230469156911),(1021,3187055),(1022,3318111),(1024,959370086669557812),(1025,4686035980413466746912),(1027,3837386693622905561120),(1028,77380661434346621575004212),(1029,103364361756724),(1033,9371513496330056687701),(1035,1044962122311188663),(1036,436901396831920160),(1037,16711024704),(1038,125906363514932),(1039,1085494516071661704),(1040,77380144857963515462033613),(1041,8523409190731657134287),(1043,1148555906574876724),(1044,684626314707345432),(1045,139101174472756),(1046,572010485164728345),(1050,1148524020133732499),(1052,9076843019995104592008),(1053,572002786771132454),(1054,74357498046830842310082724),(1055,572025879065534511),(1057,105007051874326),(1070,3099395315889713881094),(1071,38083524775852071021019158),(1072,67707778565886061436469312),(1073,972895731307806868),(1074,633902378433359637177781723232),(1075,391851654649405462),(1076,1121528813736173784),(1077,8855504620655411175476),(1078,77380661434343326463181007),(1079,1153061705292939440),(1080,2361467000100808409132),(1081,123709488218265),(1114,9150598488138068787264),(1133,972894628239057046),(1134,563003285440143392),(1149,633893309312483261971052683365),(1150,69827377741886),(1151,51682885672982),(1152,67626139820100),(1153,563009333223923780),(1154,1085497267937902644),(1155,69825297276990),(1156,572010483352526873),(1157,2576145825246059546052135162912793),(1158,42540468506038256780661755525295751221),(1159,77077507516135194125549774),(1160,382835107532316694),(1161,70126147029229946415054908),(1162,3689546993467687747588),(1163,1121500773102043188),(1164,1071984270166614182),(1165,391843406298685460),(1167,4612235519711112765517),(1168,572017630178107414),(1170,436884902009765913),(1172,34088551882774),(1173,1040453574210543748),(1175,9408839395470833500310),(1176,140202162692249),(1177,5839167513),(1178,84122639843380),(1180,10268893316),(1181,14646962521644095184919),(1182,1121500773101895732),(1183,563012082741321796),(1184,1013428673683046536),(1186,495453140528439366),(1188,119307280253012),(1189,119305065365528),(1190,103366039478324),(1191,572013781216280623),(1192,2140029502324100734982),(1195,1157494381789249600),(1196,1148550411634614487),(1197,4169256928723025002513),(1198,8523368657784918974599),(1199,1148557007965921332),(1200,544994935452770372),(1201,118209782268051),(1202,53802659772108899043024948),(1203,119307280056406),(1206,118207768879241),(1207,106115690905654),(1208,140200014823574),(1211,77075773310452154306338839),(1212,69827377872990),(1213,4685981958111478079510),(1214,1107986125593690175),(1215,9187478466036428349572),(1216,69827377872958),(1217,123710025162956),(1218,9113736533434378256436),(1219,9335174025162362724404),(1220,68727664648261),(1221,572025878461554743),(1222,127008022601863),(1223,1148557008301686972),(1225,131956831363177),(1227,30240126828564),(1228,35738289020960),(1229,1040437078246555702),(1230,53332018757652),(1231,117108257234996),(1233,136904768675993),(1234,1010196855121254340687550840876),(1235,3320765255823988736044),(1236,77078245457959033134047404),(1237,136904298913985),(1238,972895729965277319),(1239,1139542655241158743),(1242,117110606028852),(1244,9445872513898734166068),(1245,1153061705292841113),(1246,990910129816936500),(1247,1148522370866495638),(1248,1148557009375371469),(1249,9445881522749001416924),(1250,1121518367771648213),(1252,1107989974219931795),(1254,9408979023553701331164),(1255,572019281996005438),(1256,123709488275639),(1257,14646994047940528488452),(1258,4132561619850535206916),(1259,572025878663061536),(1260,572025878663061529),(1262,140204713124072),(1263,9297843613625530097688),(1264,7084121750183130882103),(1266,860291443818004616),(1267,69825498669118),(1268,247727118711201797),(1269,1148550411634614491),(1270,136903762026582),(1271,9335137992517187469517),(1272,9445881516150320717996),(1273,382843355748802580),(1274,140204444418241),(1275,9445881507353825247385),(1276,72846562326919316090921136),(1277,103366375276596),(1278,1134975832822612033),(1280,140203907670241),(1283,4612122900578739322892),(1284,100615582834820),(1285,8560320698774942154901),(1286,127007486173270),(1287,68727664812085),(1288,14967038078),(1289,1148555359906676919),(1290,117107988676660),(1292,117108257235078),(1293,69827377725500),(1294,688374454119849186072822095878),(1295,1148518522240204950),(1296,33854018585804027250196524),(1298,2576138397908276654113774499119148),(1299,563017031214735445),(1300,68723839205401),(1302,9445881522749001547998),(1303,1085495065290506376),(1304,130307698565256),(1305,9298240002412897861697),(1306,508960090381033489),(1307,139100905914420),(1309,32989040255012),(1310,1153061708514386092),(1311,1148555360443572417),(1313,38387195238944507204976679),(1314,29017724939481407440912404),(1315,571992890495336480),(1316,9335097462319832735908),(1318,68725986730009),(1319,34088551882790),(1320,468429892288651341),(1321,1107986123714625588),(1323,69827377619015),(1324,100617327837351),(1325,680113367083835445),(1326,69827377856604),(1327,571992890495377446),(1329,53332018872373),(1330,436900847075991577),(1331,1148554806459515033),(1332,8855464076159572877366),(1336,4686036000755102965813),(1337,563003286044237856),(1338,140204578291884),(1340,563017031214440493),(1341,118757994471572),(1342,508960090515308561),(1343,549493036447866899),(1344,68725315903541),(1345,1008925627905638425),(1346,131956697178221),(1347,720660063086346256),(1348,10201243669),(1350,15503515702),(1351,81915763957782),(1352,9076653868811292082326),(1353,105009870544956),(1354,56826081301418733940015156),(1356,563005484933161020),(1357,68725651431484),(1359,477901680581208801499799199793),(1363,38388006967722100727685126),(1364,563000536661000252),(1365,869299194304921745),(1366,5172564151739347282571593406758982),(1369,1044961022798503973),(1370,68725986951193),(1371,4612100396326712680473),(1372,32989040254996),(1373,562985691240636436),(1374,563009333559468052),(1376,68726725247027),(1377,7969952822025031721012),(1378,968391031027605556),(1381,563017030140936269),(1382,1139547611433074881),(1383,79172421296209),(1384,222652782518278),(1385,391858252256043033),(1386,7084121750184204754999),(1387,869299193499615293),(1388,53332622876704),(1389,53332622934041),(1390,572010484829167686),(1391,1153060604707446836),(1392,572025879736918108),(1393,74357129233564151250870422),(1394,2576175538829759720132764454305838),(1395,999917329071923353),(1396,122602056810528),(1397,8560325178182897877156),(1399,30240126844950),(1400,117106310848599),(1401,2089231806845254059076751081005060),(1402,14905541237433698803765),(1403,1139532216055480524),(1404,46733271162933),(1405,139103053717710),(1406,9445881510652762874046),(1407,136904768676053),(1408,1107986125392363572),(1410,7969795168547397214260),(1411,70126147123832480853164084),(1412,562985691240636441),(1413,9224480046622218576019),(1414,1031422181135917108),(1415,138552692973661),(1416,68726725247041),(1418,124807187562548),(1419,959367336950964276),(1420,38388006891177951707627582),(1421,314470321470447071964445335577),(1422,999887088206897294),(1424,69827377856565),(1425,1153058410315129045),(1426,572024226576769071),(1427,124805576818740),(1428,77380587620358628872519732),(1430,118209782145156),(1431,9371959417022582866041),(1432,9445881521099733999806),(1433,495453140528439334),(1434,1107994922022486151),(1435,1139516820879081524),(1436,1144046262788087982),(1438,468430991934283783),(1439,104465886683271),(1440,972869339471618183),(1441,572019281996062758),(1442,90170222338100),(1443,1148550409083945012),(1445,8486515701484524347494),(1446,77379554463065167384600736),(1448,563017031214735420),(1450,118210453495860),(1451,972865490711134341),(1453,140750440792080),(1454,140750441906321),(1456,1153060605781270673),(1457,572025875709927444),(1458,83571273113653),(1459,8191286718313780134033),(1460,9076843046387410083975),(1461,7969961801733610037300),(1463,1842018978516606982),(1465,8117526774614707970100),(1466,135802303840308),(1467,1031424930250530868),(1469,1144053407936053374),(1470,1148518521434718260),(1471,68726725189692),(1474,14905541230836763238432),(1475,684630166488514613),(1476,137999716352052),(1477,116009483796532),(1478,623994324093684067677576331424),(1479,55313890842610679671480414),(1480,4686036006805437251688),(1481,1107986125593821247),(1482,69219305198682468769243342),(1483,8560320682279046381620),(1485,9408839394920943370390),(1486,135800693096500),(1488,901258132033129809411611992108),(1490,116558434312327),(1491,563017579560869933),(1492,90169886015539),(1493,572010483352567863),(1494,139101174472878),(1495,4612140935321771057205),(1496,139102583955577),(1497,1843320),(1498,1819516376227176480),(1499,77380661402831873436532908),(1500,1135033556780195901),(1501,16911966269),(1502,2028377149789379024248067114287110),(1504,252558508393802167011315433476),(1505,9445881518899099713708),(1506,136904768757886),(1507,8855446058464407855239),(1509,508960088569397265),(1511,62128917282833),(1512,7896161326732369723446),(1513,8855464076159304409142),(1514,125352446664809),(1515,9298240002412830990441),(1516,8855464092651978825812),(1517,34155475169369098644021280),(1518,100616522317956),(1523,77380661425339424065429681),(1524,140202833797313),(1530,4612172464368527310884),(1534,140754200223957),(1535,9445881522749001416894),(1536,1837530776884428881),(1539,212944427136656475319624056836),(1540,37480722248671019093557292),(1541,47832917008403),(1542,34088551653395),(1543,69825498669088),(1544,572010485097603104),(1545,633902378470248625024578281678),(1546,1148540514956067020),(1549,279803768650400363508029382688),(1550,140204712845505),(1554,572019281996062790),(1555,69822679752751),(1556,9408979023552426025150),(1558,508960089911697440),(1561,572025879736918076),(1563,4648867771589669011500),(1565,68725651284027),(1567,9408965508355497582782),(1569,69827176046639),(1577,9408979020803647135934),(1580,10268852361),(1581,563000535318634528),(1583,1004420927289540672),(1588,3837386691975785865248),(1591,68723839320096),(1594,486445941273698372),(1597,10201341985),(1598,468429892825489444),(1600,787368252881775604444546121774),(1603,33853944789819433645621292),(1609,990910129817288852),(1610,572024229395554336),(1611,572025876515348512),(1613,247607655189311302961954177030),(1618,743156068171702373),(1621,76170591758970140204089492),(1622,9408979023553701355727),(1626,563017030140862524),(1629,9335083949870810767524),(1633,508963937866588197),(1637,9408947495606255362220),(1639,8412688192243149996164),(1640,1148557009912176828),(1646,68727664812097),(1647,1824027674583752780),(1648,1783495277937418316),(1649,1121517267924459668),(1650,140202162446514),(1652,7423673909982550660257605573017646),(1653,121502545199136),(1654,563003284902903825),(1655,68725987065888),(1656,3984965149814424215629),(1663,1148554810352271576),(1665,16174760113),(1667,127006546518169),(1672,463906499438460975),(1673,2089231806845254059076751080964100),(1680,118207634522244),(1683,129757876101284),(1684,563017030878896181),(1685,131407076188294),(1687,123709890928846),(1688,8302007727800893161668),(1690,53332153114644),(1691,572010485164728352),(1693,4686036006804967432240),(1694,16980385985),(1700,140204444491929),(1702,4612194980716792520757),(1705,1148557008704118967),(1707,1139547611432943809),(1712,563003285440184340),(1714,139104932864215),(1716,3136266277794537988117),(1717,9335178527112722612397),(1724,1139547609352544449),(1725,1148557009912316094),(1731,563003285842878496),(1732,52232909922324),(1733,9224480049372071608498),(1734,990910679573217413),(1736,29139205824534),(1737,53329870921750),(1738,436884899660742676),(1740,53332018757657),(1741,69827377668161),(1743,508966138500735024),(1744,1153061708514443439),(1745,1148544911525994674),(1746,46733606707253),(1747,123151141478420),(1749,9445881521099398504670),(1753,12282159236),(1754,140203907358873),(1756,2515298598550983041090666382344268),(1760,3689610048812018343940),(1762,77078356174462170833584300),(1763,9076770979996205965462),(1767,972894631594926228),(1768,9408879927867479834831),(1769,562985691710398496),(1771,9076798002144061571207),(1772,1080994217999245484),(1773,8191327264457945718919),(1776,9076838537839242788999),(1778,9335137996365948010660),(1780,4686035998007800373303),(1781,999917878961823879),(1782,35737685082132),(1783,508960090515251217),(1785,68723168157716),(1786,1130525566757953671),(1788,35738289143833),(1789,136905372737689),(1790,572025879736934462),(1791,1842001386330562566),(1793,35738154827793),(1795,1044961022799683717),(1801,9445746397715736690841),(1803,1008928926910283980),(1805,4685864843627626668057),(1806,1135039063399170237),(1807,9076798003793396162695),(1811,32989040255001),(1817,972895727280881800),(1820,35738289086496),(1823,1148557009375502556),(1824,140204713124056),(1830,127006345191577),(1831,972885831676248197),(1832,1121523864859762841),(1833,35737819324436),(1839,423386197419933718),(1840,1144046262788145329),(1841,17114800369),(1842,12953534641),(1844,1040435979809603750),(1849,38386715538020300621275180),(1851,127008962560183),(1854,69827377766453),(1856,14905478154053029838880),(1858,563017029805056045),(1860,563009331411722260),(1861,8302034750497363517593),(1865,436896996301938708),(1866,689133216091668501),(1871,68723839320089),(1878,76473781971626089083576337),(1881,140204444491991),(1882,140204444549345),(1884,140204444549313),(1885,563003285574426644),(1891,140200014872726),(1894,279803768650400330518922051588),(1895,1130507972356915350),(1896,83569393803297),(1897,999917878961578119),(1898,4685909894469454929945),(1901,1148557009173881015),(1905,1139534415213011092),(1907,454892702778163205),(1908,9408979023553500029150),(1909,222105711386670),(1910,860257356205662311),(1911,139104933036273),(1912,9224480048822248685746),(1915,5172633493308612027649046307143830),(1917,391843405828882440),(1920,139103322218702),(1921,572019281995980887),(1923,70126220505415531538866201),(1924,31133160660864922755940356),(1926,4649011904371877331020),(1933,17114587340),(1934,1076457079710187656),(1936,572017629976780822),(1938,382851053470777349),(1939,38386900045993434027507756),(1940,382838957635182617),(1941,140204712927415),(1942,53332622811168),(1943,4686035998007666155573),(1944,136904567357623),(1945,9187559531922454118424),(1946,139104932995255),(1947,3763342978061292322820),(1952,75264524646572878884945944),(1953,136901479989398),(1954,9408965508355497320620),(1955,1112516666678870180),(1956,563005484933021741),(1958,1139548706716352662),(1962,3763527634444456501268),(1966,7969817686545534173316),(1967,68725987065921),(1968,572013781216305199),(1973,1153060608667254963),(1974,292763115857379348),(1975,67103352950438941372235908),(1976,30225359338372845508116486),(1977,4686022496006420889679),(1980,9076843046387410722951),(1985,8389304373),(1986,127008694263961),(1990,391847256133115929),(1991,130857387729079),(1992,77380661434359819540275390),(1996,9076870068535266394247),(2002,1031444175731146949),(2003,423386197419933721),(2008,7896134314484615553175),(2009,69826370822199),(2010,4685909891719199383577),(2012,572008833883758630),(2013,391851654649405465),(2016,1013428675696337032),(2019,118210252169382),(2020,4612122914324849532953),(2021,436884902143983641),(2022,68726725238869),(2023,968378385771577497),(2028,69827377856572),(2030,139104932896894),(2031,118210453495974),(2034,35735805804564),(2036,17114986961677228093904426061900455940),(2040,88255422209552704338296836),(2041,68723436593188),(2042,572024229798355023),(2043,68725584339012),(2044,382843355748802585),(2045,8560325178182092259462),(2046,136905708314840),(2051,68726724976693),(2054,563012080190865453),(2055,508967238012370989),(2056,436884902144081945),(2057,4612122903329531928601),(2058,4648867771589668995111),(2059,391843405828792327),(2060,3763397025106856566790),(2061,105007723020320),(2063,71335183677954199131553924),(2065,1819524072808636460),(2066,116561924366471),(2068,4169459613797410512944),(2072,309514329703916443748513726508),(2074,468430992672546863),(2077,53332018733109),(2078,508963938873499696),(2084,117661570228367),(2086,441403896880578610),(2090,136905372737560),(2093,563017030409134125),(2094,124807321936022),(2096,100061396803607),(2097,140754200477925),(2099,6383294105168007757960),(2102,1076464776828543126),(2103,4686036006804967399511),(2104,572024230267854903),(2105,136905372770430),(2111,6752310062980900307046),(2113,9371981942711529709673),(2121,9335137994716412084388),(2126,106115154362521),(2127,68726725025851),(2128,55313042229327946379411543),(2129,441397847553171511),(2133,126451958227045),(2134,55528894382085),(2149,140200014823577),(2150,1823986987552522244),(2153,14905478154053365456928),(2158,9445881521098123124919),(2160,106115154198660),(2161,140754200231990),(2164,62128917159968),(2165,1085497268072390852),(2174,45944494316609227370790936),(2180,1148544910854865062),(2181,436896996302168089),(2186,572010484829118496),(2189,53332421566496),(2191,139104395731097),(2192,1085495068914892973),(2199,4868370109736605151514842136494226),(2200,508960090515578897),(2201,1837530776884461600),(2202,76471679389622293513953440),(2203,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45458081170ca1 0x35c52941178d72 0x2c147ae4107820e 0x3745ee41698536) (w 0x1aec0838a5316fa 0x171e0de82c08b87 0x170c0888135001a 0x1aec261810702d2)) (q (w 0x4fc43b829b022e 0x1c1a088c6c50ed2 0x1294355841f04ba 0x15641b584a71426) (w 0x132c37081178d76 0x1b143b481210d8a 0x1da41fa811110ee 0xccc05041118d8a))) (q (q (w 0x4fe02e88a08143 0x223212ec993113e 0x48407e43338b36 0x44407ec55906d6) (w 0x227a088c25d10ee 0x976451888b2076 0x3209fc993027d 0x37406b827f178e)) (q (w 0x66477b81410cfe 0x20bc0338a11021e 0x22a438886e11d5a 0x264c02e88a10d72) (w 0x15a418e829484ff 0x129627e818f07eb 0x97444f827f115a 0x212212ec8a31116)))) (q (q (q (w 0x44412e827f88a6 0x269c20489448223 0x199480783e90b3e 0xcec19f87370c56) (w 0x97626785270672 0x128a088c111113d 0x1ccc3518df51a56 0x228a251c6b90e62)) (q (w 0x19c10241118222 0x33ac7b544c38516 0x1cec62989bf0a4e 0xdd418287088b37) (w 0x3b1c30e859b0672 0x21dc39d86e1022a 0x15a22cdc05d1142 0x22b418b84fd052a))) (q (q (w 0x166e08887d50b36 0x189e0da87a11021 0x1c922cdc18f0b35 0x1d42b685270852) (w 0x138c39d8e3f09da 0x4d40b4465190ee 0x20742e18107026e 0x11a445641078d76)) (q (w 0x21dc08385dd0ca2 0x4442cd818f09c6 0x36943a788a0820f 0xfd209bc05d026b) (w 0x4dc456816989fa 0x19e209bc1070222 0x6fc5cb82c50732 0xe6448243f58bea))))) (q (q (q (q (w 0x63c09b459b8bfa 0x4d60448134826f 0x2d455e859b08e1 0x22b427e846907ea) (w 0x4dc2ee84e3026a 0xf6a083c111020e 0x1ae432280a70c36 0x40ec45081358e76)) (q (w 0x17436284cb0222 0x3db45794137820e 0x32c17e89d487eb 0x134c7fb8fcd0176) (w 0x101445388490942 0x237462d856d0ad2 0x2ee27e805d0cb2 0x28f433f866f187d))) (q (q (w 0x19b448281c50d42 0x2ea065c5f50ab2 0x4dc38888ad1da2 0x2eda05dc1070222) (w 0x154c2ad80750a4e 0x19f432283db07de 0x138c2ee873b1c7e 0x163c45080a70d72)) (q (w 0x138c2ee8469115a 0x8f41778c86826f 0xdec0b1821b07d6 0x2d455e8a0706ea) (w 0x16c05f881d060a 0x58e27e84e32156 0x1aac3538a0b0585 0x1eec28c80ef094e)))) (q (q (q (w 0x101414a89a5060a 0x237462d856d0a4e 0x56427e8c3b0ad2 0x4d4456816310ee) (w 0x42ac2ee86590d72 0x1b142658137037e 0x10e4560413589c6 0xde4130823b059e)) (q (w 0x10144d287bb067e 0x15a446e8c5b0ada 0x21dc76884fd1876 0x4d424f88ad02c6) (w 0x132c05d90ab026e 0x44432c86c5020e 0x41e268904c8177 0x228c44580bb113d))) (q (q (w 0x60c19c8e388177 0x4543558147137e 0x12dc2a288870952 0x27da088c0e118b2) (w 0x4d639e83550832 0x4d2088c4b70222 0x36940884135896e 0x44600388a11116)) (q (w 0x222c08886811091 0x228445684470672 0x44605d8f83000e 0x37e209ac1351159) (w 0x3209bc4470672 0x43c4398b571bb6 0x157c4b380e1033a 0x22b2070c8a10a8a)))))) (q (q (q (q (q (w 0x3844248137018e 0x2ec00388a11116 0x222c18e813481c3 0x22945448390826b) (w 0x263c30f840109da 0x2eec42486b906aa 0x22840708305026a 0x2ec00381111116)) (q (w 0x32b420e40e1913e 0x1d1c2a286b9115a 0x1c45080bb01c2 0x2cd41e541118176) (w 0x12a474585230d56 0x189c5d04135896e 0x3a2434f89d4826f 0x21240668ff901aa))) (q (q (w 0x21dc2d58135042a 0x19642a286b915f2 0x1bbc05d80e10e8e 0x1c4508111062e) (w 0x1d3c45640d58176 0xdd206ac0d501c2 0xf6c2a081831776 0x16e425185230672)) (q (w 0x15140708747096e 0x38606a86ef0176 0x1bbc4248bbb018d 0x1c45080e101aa) (w 0x2ee445889f0176 0x66c1af810f0ae1 0x216206ac0bb0d72 0x1a9408b40e1983a)))) (q (q (q (w 0x2ec43b84890242 0x44636280d50996 0x228a08bcc1d1159 0x354088813584fe) (w 0x44605d8db501ab 0x58e1af85590945 0x1d2436281110996 0x2ea06ac0bb01aa)) (q (w 0x407a06ac0d517d2 0xcb443741118c32 0x35606a889e838b 0x6ac045413f827e) (w 0xc8c43b82b7106a 0x228c27e80d30806 0x1742ee858f0512 0x21240668da68117))) (q (q (w 0x2ec09f88a10116 0x227a045c89f01aa 0x8ee450821b800e 0x4c2045c0d50116) (w 0x60c029887701f2 0x2d1c1028985069e 0x17742718849037e 0xa243a488a100ba)) (q (w 0x22c01180d5027e 0x4b2045c89f0176 0x1da407e40bb9276 0xcec1348fe881ab) (w 0xa3c80889251572 0x3f60ca89e90c1a 0x4fe1878c871d11 0xb744a681db146d))))) (q (q (q (q (w 0x28450f8363165a 0x5a2130c6b90536 0xc74063416980b6 0xb960db82e4856f) (w 0x16b41cc86a91529 0x3582177c5fd0b66 0x244a17ec4fd1536 0xc74196caa90732)) (q (w 0x594134806e869f 0x63c874892502be 0xffc008816080df 0xa3468940118266) (w 0x2d405b80c30586 0xc1418c83090022 0x1834740878900de 0x63c88d4011831e))) (q (q (w 0x57e16c89e480df 0x13e100804f1ff5 0x13941a8848d07b5 0x96446041658e7e) (w 0x1c450426991a2 0x596415816485b3 0xbba1a8c82921f9 0x1cd405f42ef860a)) (q (w 0xc846e043558d76 0xe4655c8997061e 0x222a1f5c18921d1 0x139a1f7c8a32076) (w 0x369444543ff8d4e 0x28341ff441990ee 0x22b21ffc48707ae 0x1cf421e44399f92)))) (q (q (q (w 0x2160908084887b 0x212223cc59028d 0x106404585451e56 0xfbc00388a107de) (w 0x78c48c8714810b 0xd640f18fc687df 0x1066042808b10ee 0x722042c1170109)) (q (w 0x106414780850dde 0x21da042cf830be2 0x1c04162411784c2 0x16240df85ad1416) (w 0x21408b88ac8833 0xf614d803c822f 0x282c1fb8e1d0589 0x17ac0df85ad0b5e))) (q (q (w 0xf443b44698b12 0x5a60b4888a807b 0x21240b482b71121 0x214045803d10ee) (w 0xe64481403d822e 0x6fc2d685af0bfa 0x153c1ed41178b12 0x5a6322873b0c36)) (q (w 0x282c109829d0581 0x16241ce81bf0302 0x3054404448d8bde 0x10641eb8a0b1492) (w 0x10662c485eb037e 0x2f6c6c4810f1d29 0x127e2b68c2d080a 0x28dc109829d0579))))))) (q (q (q (q (q (q (w 0x1d4033849e8953 0x3ab40fa882f031e 0x106427086e11152 0x228c445808b010a) (w 0xf409a803d115a 0x1d440c8bda807b 0x45a09acc2d09fe 0x17fc4fe41178bd6)) (q (w 0x22a427e86ef114a 0x13f4042808b022e 0xf6451803d1116 0x1adc31f81691159) (w 0x60435082548833 0xc1414a42558d6e 0x63c09e8569058a 0xb9437480651ede))) (q (q (w 0x9546818213036e 0x43c2ac83ff0a76 0x1adc31f84fd0bde 0x3f2c53a85ca827b) (w 0x1a0c12f828104ea 0x10142508fcd0bfa 0x15a446e84290a4e 0x18fc38881950f6e)) (q (w 0x2122172c4fd0bde 0x5a424382e5027a 0x222c20c86b70c7e 0x228c045803d010a) (w 0x442209ec5f1007b 0x1654588416983c6 0x13f402e8079114a 0x21427e81171142)))) (q (q (q (w 0x222c09e808b007a 0xa6c6d1403d9146 0xfdc43582c480f3 0x6fc2d685af1416) (w 0x21da09ec5890bd6 0x1e401182e584fe 0x228c0458085007a 0x151439e841c807b)) (q (w 0xf421e88ac80f3 0xadc44540858116 0x22c0428f851092 0xf400388a1007a) (w 0x2145f482d8810b 0x15aa01ec89f007a 0x43a45ed842b0a5a 0xfba042c18f00de))) (q (q (w 0xe4a1f7c5ef0c7e 0xd7c51f89bb17ce 0xe4e3a586b70a9a 0x3d121ffc3f71c39) (w 0xda6106836920da 0x26fc61f809d05ad 0x276352836905b6 0x1a944b886ab0b9d)) (q (w 0x10da20ccce50242 0x2c54505441d9b3e 0x10f614e86ea886f 0x219224fc11505c5) (w 0x8c42844d18e92 0x20841ed44d39126 0x139e31f874713d6 0x128c25380ef1085))))) (q (q (q (q (w 0x148e01e845b0d72 0x36522a0c9310079 0x6541478d1107ea 0xc4c18389e91fd2) (w 0x212407e8d11032a 0xa3c45488a3114e 0x150443b888b01fb 0x15ac12e856c860f)) (q (w 0x13640df801084bb 0x13cc2c28569114a 0x9742158bdb0b82 0x18ac8748e810fc2) (w 0x121c19c833f0e6e 0x3ab40ca86ef0d72 0x2292008c8a90dc2 0x19fc1f28d6b12c2))) (q (q (w 0x18ac3178c3f0942 0x133c24185fd0cca 0x1b142b5856d09da 0x22a437084870e22) (w 0xf6c2668bda84bb 0x28a189c8a9083e 0x30fc33f8d6b08ee 0x160c0df8cbb0626)) (q (w 0x19844a285bf114a 0xecc12e842b0862 0x14e4077892f095a 0x40447e58999060a) (w 0x229c42481950022 0x1b8422d86b91152 0x1da443b8307007a 0x15644c985410d8a)))) (q (q (q (w 0x1bda12ec88b1146 0x3bc29c421d843a 0x4420f89991736 0x1ae401e8c13145a) (w 0x21dc5088195114e 0x15b2008c7111326 0x2eec24e43078a0a 0x29e43dd83071802)) (q (w 0xce419d87310da6 0x18343888a110d72 0x4042183c8a9115a 0x65400883071776) (w 0x97443b884901fa 0x4644588a30a82 0xf407ecae71091 0x4ae259812a84bb))) (q (q (w 0x976008855904b9 0x654008826704c1 0x4436280d504ba 0x2732008c88b1146) (w 0x1ae44e0864515ee 0x9762a0884881ab 0xc747af85050529 0x22b406a803c84c3)) (q (w 0x982183c011052b 0x228c12e8307032a 0xc4e39f8c12860f 0x91a1f2c3cb0901) (w 0xc6c44342478e96 0x13b43e543f59136 0x21d418b8105055a 0xafc18b9014820b)))))) (q (q (q (q (q (w 0xce461f86d30272 0x1c44082892915de 0x3ba41fa846101de 0x243c35c81b1083e) (w 0x97400884af08b6 0xc6c4414105807a 0x274412e8105112e 0x232082c011007a)) (q (w 0x341d588370342 0x22b449f826b0232 0x218c1cc88a71116 0x41450a88a9095e) (w 0x108420a841f1dd2 0x243c24d81b107aa 0x1ae40088461095e 0x22b2008c03d08b6))) (q (q (w 0x974046c8a3149a 0xa9a082c0110626 0x107c35684ad0156 0x30a4516858b06a6) (w 0x1ae437084e50e7e 0xf4082808d08b6 0x25ba046c25d0022 0x12bc3a584a30a46)) (q (w 0x4401e8711011a 0x1ae404e82de811b 0x23400883590242 0xcbc23c886c811b) (w 0x59439f83131386 0x127204ec45b0d72 0x1284143819f15ae 0x28d42b6882f0856)))) (q (q (q (w 0x624292850521d2 0x22a445188ad06be 0x440468247013a 0xf4388848704ba) (w 0x2366c980e08023 0x19046e88afb1b19 0x21d204ec45b0966 0xc6c44540ab84ce)) (q (w 0x21240c480ab01c3 0x228c008803d013a 0x2ae0c78260813b 0x21644278105908e) (w 0x1d0c3698b5082cb 0x32410b81b18baa 0xc5c55d81950672 0x22b444586312026))) (q (q (w 0x440b288771152 0x24a2123c09d0a82 0x6c2130cdd3024e 0x2f0c10a82610672) (w 0xc5c55d80c9078a 0x224443e88d70c62 0x15040b2824711a6 0x2743b480110d72)) (q (w 0x1cfc119409d8d8a 0x29a411b83fc82cb 0x2bf41ed41b1910e 0x54c1d383390716) (w 0x13b401584851252 0x5940be81b10ada 0x129c0778dd112ba 0x60c39586b908b6))))) (q (q (q (q (w 0x37c0328149034a 0xf425980110c82 0x257432080650df6 0x4401e845b0966) (w 0xe542d7402b813a 0x37e2f58fa51926 0x4401e81651159 0xac04e8849149a)) (q (w 0x213c20d88d682a7 0x594015815310fa 0xae01e8011013a 0x1b9c27580af1b15) (w 0xf422d86b901be 0x1ae403c409d8b12 0x2743b5885080f3 0x21544238d2f062e))) (q (q (w 0x12bc411807910b2 0xf4015801108b6 0x21dc070854110ee 0x34c41f6857680f3) (w 0x1e43a5853f0a2a 0x208c43b89290672 0x3bc008845b095e 0x1e601e802b08c2)) (q (w 0x1cac1ed80090019 0x208c03c84e10dae 0x121c01584af0936 0x2601e801108b6) (w 0x6b2015c03d01fa 0x2401581e30d72 0x7ea015c88b0022 0xd6420c407980a6)))) (q (q (q (w 0x2600480110056 0x5341c081b70425 0x5ac047402b81b6 0x3ab4417408f89b6) (w 0x13ac04788a91146 0x37641ed8443045a 0x2dcc1d38029004a 0x120c015800d0e56)) (q (w 0x1b141e28de1146e 0x24008845b0d72 0x222c01e8afb0dc2 0x228c05588ac8053) (w 0x419a014c0291116 0x34224806300e2 0x5d433f8119084e 0x12b432583c102de))) (q (q (w 0x192c31286b9077e 0xf4008845b0052 0x9cc1f9838c8053 0xae1af8287033e) (w 0x5945678ab51159 0x44004802b007a 0x22a4014825d1146 0x126c41183828053)) (q (w 0x32015c45b095e 0x1b9c6c5829f1ef2 0x16241eb85af1f4a 0x1774270872b037e) (w 0x44004802b0052 0x2601e845b0d72 0x232008c3071115 0xf4388800b0092)))))))) (q (q (q (q (q (q (q (w 0x1cc43698a0f0e92 0xf406a893106be 0x134400486b90e92 0xf400480d50022) (w 0xa5452681048017 0x2401e893107e2 0xa0c57740298016 0xcec0e687b50057)) (q (w 0x6413081fd067e 0xc5c3188ab90356 0x21f446b8861109e 0x340c10982150052) (w 0x17bc49882550a76 0x1c4400585b50c7e 0x2406a86590d72 0x7146654029807a))) (q (q (w 0x1ae400882890e92 0x222a008c0290012 0xfc445680298156 0xf400480d50022) (w 0x381c59640119146 0x76c4d485b11d9e 0x1262fa82110c8e 0x18ac39085830b7d)) (q (w 0x29d410987370542 0x1ae41b189f10092 0x12601e800908b6 0x4374191850505a1) (w 0x122031c8470e92 0x161447085f52242 0x3544748aad0b06 0x12041d9836b0012)))) (q (q (q (w 0x12601e845b0242 0x4dc2c88aad114d 0xc3c36c90070032 0x8f410b820b1fe6) (w 0x1c4418b837b06ea 0x1c60c1836b058e 0x19640388a4d00c5 0x5fc1d98ae70012)) (q (w 0xf422d84810842 0x228c024812106d6 0x4400483ef0022 0xce480988a28093) (w 0x22b444588490b62 0x18fc1f881e30ba6 0x1ae402485dd0016 0x44573800901aa))) (q (q (w 0x2854529400b807a 0x3407185c68093 0xa6c03080490236 0x1ae401e80110016) (w 0x25640b7837c8017 0x2c3a384610dc6 0x156401e86b90012 0x2cb44e4800c8013)) (q (w 0x12cc4cf8dce8017 0x40ec45f401188b6 0x13fc45f4049913a 0x78c1ab8fce80c7) (w 0x59c174814a80e3 0xa1c04a806b02c2 0x222c03381990f36 0x8ac41784291802))))) (q (q (q (q (w 0x2b645e7856d0182 0x30b460881f501a6 0x227c45788a91092 0x1b04571406b8012) (w 0x3384445828310ee 0x49426585270456 0x24457855f0d8a 0x15aa046c0ef1152)) (q (w 0xd40468a7d1d9a 0x30b4608813304c6 0x22bc45480cd1222 0x1ae0358009113e) (w 0x502046c3570245 0x65c01f408f822a 0x447c172403f992e 0x1a546f6888b08e6))) (q (q (w 0x34c7c188ad14c6 0x1ae0358659113e 0x2761a382490e3d 0x1e3c238801b0edd) (w 0xa3c01d810108ca 0x44d47e740af8182 0x2274420896f050e 0x63c0c688f710b6)) (q (w 0x244448f830312 0x2d9c1f240c18306 0xd5c046882f089a 0x634531810f00e2) (w 0x149c43b88491116 0x25f2038c06b031e 0x11b407589070546 0x23c04a80b5004e)))) (q (q (q (w 0xa1c360811500ce 0x2124445818d105e 0x21dc27f85670852 0x63c060818300e2) (w 0x9e035818900d6 0x2aaa033c18f00d5 0x2bc42083050672 0x18c024818d15f2)) (q (w 0x1260c18009090e 0x63488f86c91151 0xd1c1a287170392 0x222c1478565015e) (w 0x9c033804903ea 0x124203848700d6 0x624424806b004e 0x22ba024c89f00d6))) (q (q (w 0x78c7ef40678012 0x11c4559899680d7 0x13842c484ff01a6 0x22b2038c5dd1326) (w 0x1c4424888b223e 0x9c0338e7d1b4a 0x227c01384530092 0xb6c10a8a58804f)) (q (w 0x1acc777404985be 0x23e352870c80e3 0x2bfa04ac23f1441 0x3943b640af8bee) (w 0x394c43b40c1970e 0x51c0b9812b01a7 0x36462c800d0226 0x338c6c680b50182)))))) (q (q (q (q (q (w 0x7d422d89c50962 0x13b445580b10d66 0x3562fc8afe8183 0x12619c80492045) (w 0x228a06cc1571521 0x296c3c940df8c42 0x76c06c40e18682 0x39682e82db0f0e)) (q (w 0x30645580c10149 0x27bc0a8827907b5 0x13f444d40eb8ea6 0x196440d40fd9122) (w 0x2232082c0c10203 0x355c44540fd81fa 0x46635980c10962 0x7d2091c4870741))) (q (q (w 0x22b208cc8a30232 0x2c445488a70122 0x46427689c50a4e 0x277c4254105820a) (w 0x5061328668826f 0x4640828b0f1145 0x227462f8684820b 0x2ff460e80628233)) (q (w 0x1bbc4ab84ed0232 0x317c4e240638182 0x22ba08cc4ed01fa 0x18c08c8b0f0f02) (w 0x18e45181050182 0x76c1098bad1ad5 0x122416d86a50542 0x324a082c3570242)))) (q (q (q (w 0x23c5188021004a 0x76c2fd8bad01b2 0x23416d800b03c6 0x2e1ab81210912) (w 0x2a031c0631155 0x1af46f0400b8d82 0x14f42a18b94811b 0x3473081c0811f)) (q (w 0x7a44b185d3077e 0x1b042c481e3102e 0x26ac45541198bd6 0x3044458063028f) (w 0x5244b6814280c7 0x90c2ae824a8183 0x414005414d868e 0x4841ab83648017))) (q (q (w 0x31418a82aa820b 0x1de404f810282a3 0x4cc4888b85006a 0x3aa04fc0cd032a) (w 0x3ae2578517011e 0x54e4d68a190859 0x371c2a88afb08f9 0x33c603416588b6)) (q (w 0x227a067c28f017a 0xb6a0b3c8a304fe 0x4841ab810503e2 0x12c425a816710ee) (w 0x222c35987510d96 0x48e09188aa820b 0x229c04fc90b013d 0x22a405884871092))))) (q (q (q (q (w 0x228c45580630246 0x41445788ab096a 0x39f445641059156 0x22ac25a88a3020a) (w 0x1d148314105915e 0x30740a8888a8247 0x12c444f810500c6 0x7220a8c8491156)) (q (w 0x48c54288ad1582 0x5444568fc91116 0x1acc0318849113e 0x228c08288ab0962) (w 0x58a082c8ab096a 0x16a20a8c0b10e8a 0x1acc7fe88a50242 0x38e20b1c0b1114e))) (q (q (w 0x6540b188770682 0x22ac4548d791116 0x355c04f888a82c7 0x18c2438163113e) (w 0x229c42481050d66 0x27e45488ab0162 0x22b42e48ffd1149 0x1acc24388af013e)) (q (w 0x22ac05888a7020a 0x3534452409f9152 0x22a43c0888b0386 0x222a0b1ce41115a) (w 0x58c44f8ab702a2 0x18c04f8e41115a 0x27e4558849020a 0x27e04f80a51155)))) (q (q (q (w 0x7ba052c5df01c1 0x22bc0528877022a 0x177c09d888b0972 0x229c45481ed114a) (w 0x2a1489b40a58162 0x222c0528e41115a 0x4ec25c806303da 0x371a031c09f1156)) (q (w 0x2eaa04fc00d0226 0x40403140a5862a 0x10e444f40e19156 0x212406f80d500e2) (w 0x1c607080631156 0x12e435985f90d9d 0x18e455806300e2 0x174c106864f0099))) (q (q (w 0x17ac35f81e30532 0x6546c8404d8b12 0x35653f8d1280e3 0x20e206fc0570eed) (w 0x17bc0f182e10406 0x1cec5ff40e18d7e 0x269c36c8cdc820b 0x24e43b8864282a3)) (q (w 0x7ac81285b282c7 0x17d40ff81bb0c32 0x446344811082cf 0x18a20b5c45d08fd) (w 0x5d610285ad04fa 0x22bc0c6c52f0ad5 0x60c0be80631142 0x25ec8308848834b))))))) (q (q (q (q (q (q (w 0x6960d288a2835b 0x31406941b1833e 0x6c4069c88b1092 0x1b2c2ee90a08363) (w 0x229c29786b50377 0x14bc85041c18162 0xce407288a48387 0x1b1c0e1871f0bbe)) (q (w 0x229c454862d0382 0x1ad4058807101de 0x1c644588490a5e 0x6c40d2819f115e) (w 0x228c45580631142 0x22bc29788a081cb 0x18c4568cef034b 0x228c07281830363))) (q (q (w 0x6340cf817c81cb 0x22bc03188a10306 0x70c2ee86ce831b 0x1ad405888a71152) (w 0x63406988af0383 0x22ac03188a101ca 0x44c441740d39146 0x14bc44588a90332)) (q (w 0x228445588a30276 0x34e457806301a6 0x1ad429787510375 0x2c445388a9035a) (w 0x39403881c081cb 0x228445388a9035a 0x22bc45580b100c6 0x228c63d81b11146)))) (q (q (q (w 0x1ad40f98e5080e3 0x2d44ad808681cb 0x63c18a8e530682 0x21c0728876810f) (w 0x22a44578949113e 0x228409d888b0112 0x63c0d888ab00c6 0x1c409d88a31116)) (q (w 0x1472038c8ab01a6 0x1b2c57d862b0bba 0x27d438e8edb098a 0x2432043c7390d5e) (w 0x5f2069c36b1f22 0x34c39c808716c2 0x212444f910b10ee 0x1ce435780b11152))) (q (q (w 0x18c450808900e2 0x252436640879156 0x1c439c86af010e 0x22ac03188a10112) (w 0x44bc50940879146 0x1a9415082a306d2 0x149c533836b021a 0x442c42440d38162)) (q (w 0xc8c39140e59142 0x2a044a487050a0a 0x22ac03180e51142 0x39604388ad00e2) (w 0x22ac09d8f5f1115 0x39443b8b6501a6 0x21c03888ab115a 0x18c45040719146))))) (q (q (q (q (w 0x222c09d8848810f 0x1c65d9807081a7 0x39629785df2141 0x228409dc58f113d) (w 0x6662809030831b 0x21142628f3110a1 0x48e3578122835b 0x14bc3818b1b1cbd)) (q (w 0x22ac08080708363 0x6ee0438e1b0203 0x3e3419c8f1b0209 0x22bc35788ad1382) (w 0x41604388ab00e2 0x22cc06285a7010d 0x4160dd8101020a 0x21dc0828b090201))) (q (q (w 0x33fc70d88ae820b 0x1c42fc80870976 0x41444f81011156 0x1c42fc82ff10ee) (w 0x3fc43b41059156 0x3fe0828101010e 0x3a2415c85991149 0x163c18b80cd13e6)) (q (w 0x418c0808087020a 0x3fe45580ff0d6a 0x1d34456880310ed 0x404455807101fe) (w 0x65470d887c820b 0x3fc3ac8101020a 0x22bc455808700e2 0x1c445580ff0e82)))) (q (q (q (w 0x3fc3a688ac820b 0x115a0ddc8ab00e2 0xb7c3bb86a5001e 0x3c2424b400f8092) (w 0x29cc6ca80c90172 0x1262978d370a02 0x3bc07980f7001d 0x41402886b50092)) (q (w 0x6ec80983391156 0x3f2444f80870202 0x1d6445181010376 0x56403888ab01fe) (w 0x3fc3ac8101024a 0x1d0445788ab00e2 0x3e03888ab01fe 0x22b444f85a51145))) (q (q (w 0x18c0d240498b1e 0x1c42e688ac80a3 0x3c42440879156 0x1447af808681ef) (w 0x4bc007894b0202 0x3c4a580711156 0x3c82a88a280a3 0x3e02888ab00e2)) (q (w 0x22ac03885f90c45 0x3c03188a10b1e 0x163a028c8a30202 0x1444518101175e) (w 0x37ec03188a1001e 0x3e03888ab01ee 0xae3da90190055 0x40f4068860105f1)))))) (q (q (q (q (q (w 0x113c04e8c2709ae 0x14610f830d0056 0x18e14782490299 0x161c34b838508b1) (w 0x1c62038c1b50f3a 0x132043c6330a62 0xa1416b404d8232 0x2e3c16d8527039a)) (q (w 0x18b41ab84890242 0xcc41ad827681a3 0x23a207bcb5d0652 0x34f444740ff8cba) (w 0x310c81e82f88203 0x2c64324887112f2 0x1f2c187860509f2 0x41636a80c51642))) (q (q (w 0x232a08cc3611179 0x3b8c08c41018202 0x1447b412f8202 0x39920a6c487165e) (w 0xd5c16e838d0542 0x2d8c0ea8870834b 0xaca0ddc30f1bfa 0x23400641c1838e)) (q (w 0x3de3aa80f68387 0x71647580091189 0x71e43d80091111 0x72647b80091195) (w 0x221a0eac5f50a3d 0x88c0e041e98932 0x3b41ed41c18642 0xb3c28d8513039a)))) (q (q (q (w 0x3b611c83470596 0x7ae51d86f91571 0x21c4147810715b5 0x9b43358c0113ce) (w 0x1ee42cf8cdf1bde 0x1ec43df87bb0fda 0x1f9485141ef87d6 0x1ebc2b187f708e2)) (q (w 0x27a400d80c90f52 0x293c01d8f3703b2 0xd14713852b181a 0x49c02041f18132) (w 0xee408385690252 0x300403b8cdf03ae 0x1e2c3d387db0b0e 0x1e8c3d284350862))) (q (q (w 0x2e40da80710f3a 0xac415983e70032 0x1b7404382911e52 0x1060f781f1061a) (w 0x1de2cf841d0cd5 0x1a5c38990290d91 0x293c03b83cf0fd6 0x6c13684712032)) (q (w 0x6140ae80030002 0x3144cb80bb036a 0x1eec3f687f5051e 0x1ed43d087b10f7e) (w 0x400a87f28037 0xae415981b50526 0x1fc4704015818a 0x1b6c6404077919e))))) (q (q (q (q (w 0x199c136842f134e 0x1f1c3df859f0cca 0x14dc38f41078f62 0x1fc46841278692) (w 0x21dc03b8f8f11d2 0xf341e7812680ff 0x6c03f862b020e 0x1eec3d888050f8e)) (q (w 0x114426a401b8082 0x1fdc3fe86970a6e 0x7643d487af0f5a 0x103c6068a4f0076) (w 0xa4404c83451f66 0x4bc45140998dba 0xacc2bf80b5020f 0x1fc31582e71e52))) (q (q (w 0x10400d82910132 0x199c2188c088037 0x309c03186db0a62 0x10631a8b25013a) (w 0x229c04ccf8f1149 0x10d450e412790ee 0x1fa46dc87830f22 0x196409386570802)) (q (w 0xfac6078133006a 0x1c4406281891b26 0x6c31a82390082 0x40f41f182f88083) (w 0x18d461380630cce 0x40e081842480c7 0x2ce443b8e7700ed 0x1c7c031807f0ca6)))) (q (q (q (w 0x104227872d0db6 0x196400d82390c6a 0xc7c55c401b8e22 0xa3c0628d93215a) (w 0x1de5e08a4e8083 0x1fe148830d0565 0x1eec3dc8cdf2265 0x3140c483eb00fe)) (q (w 0x3d43ab8aee824f 0x42b44cb8ab900a2 0x4ca028c28f018a 0x3146c88035806a) (w 0xd601a812c8253 0x2302083c1071159 0x14422241018202 0x22ca028c1270036))) (q (q (w 0x33408341198232 0x274c6704107816a 0x2741a381cf1dce 0x10d40a0412f851e) (w 0x1e1477380588283 0xf0c3fc83d30d1e 0x1e143cb8a1c80b3 0x16411e86691802)) (q (w 0x364c60781330252 0x168409781410312 0x21da02cc0c50c6a 0x4642bf8afb0016) (w 0x1014332859908de 0x196400786c50802 0x33c4332400b8202 0x2c17c41198c02))))))))) (q (q (q (q (q (q (q (q (w 0x464083801b056a 0x1a3436d871f00c6 0x113c396868f0d16 0x6c028863500b2) (w 0x18f420791328017 0x6e0c4807f0f76 0x199c3df843504d9 0x1fc2cf87b10cca)) (q (w 0x354c457405187d6 0x6e00d805080b3 0x1f04136861319d1 0x10ac21887fb102a) (w 0x1e743d287a1086a 0xbc40f58a3b00e2 0x2e403b834b186e 0xa3c00d80cd0192))) (q (q (w 0x7240e28059038e 0x1040e3401b801e 0x7240e2801b00b2 0x34f446c401b801e) (w 0x1460e481010012 0x18e09989e90efd 0x217c07a80f10312 0xa3c1248ab90282)) (q (w 0x7240e28059038e 0x31400780510036 0x21da005c88b0016 0xc081401b8132) (w 0x2e31d800a8007 0x4a44f482311229 0x1464cb81890082 0x52c281806d02c1)))) (q (q (q (w 0x2ec031879919c2 0x73c36d8c0d0312 0x824592809d068e 0x21da028c0c500a2) (w 0x21ea02cc88b02f6 0x14402c888f08e6 0x2e00588a71152 0x1464458d3d1145)) (q (w 0x2e0058063915a 0x2c036c0671141 0x3a005c63b001e 0x2452038c8a100ce) (w 0x265c4f48231039e 0x21dc0628189024e 0x244458bd5009a 0x1de00785e50cb2))) (q (q (w 0x154062807f0055 0x3dc41783a900ae 0x9c02c828f01da 0x3c2ee888b115a) (w 0x229c00580771152 0x18ec445400b8c76 0x22b4015c8a31a7a 0x3c00488af0016)) (q (w 0xaa407f400b9142 0x3c005848700ab 0x265c10f8ab88017 0x222a03fc0c500ef) (w 0x1fc31d887700d6 0x3c02a800b114e 0x1dc0788bbc8017 0x364c0c4812909de))))) (q (q (q (q (w 0xa3c3ad80c50082 0x3c2da888b02f2 0x21dc06884728083 0x240bc88af0082) (w 0x16d4450888b004e 0xe8a005c00b001e 0x3c00580418b1e 0xf45bd400b8c76)) (q (w 0x1c7c345841680ab 0x1ae1a09071144a 0x4cc01a80f301bd 0x2c0154077825a) (w 0x158452e400b915a 0x260447e89e70c92 0x1fe526800a8057 0x22fa04cc30f0d61))) (q (q (w 0xbb42b5409d807a 0x2e9c74240b98a5a 0x32620d81048177 0x234446289d1116d) (w 0x100432b801b10ee 0x25e404c82f90472 0x196c30284f91302 0x106c0648fd91436)) (q (w 0x1c447c183230fa6 0x1964007806d0382 0x5200dc07f0016 0x203c40a878d0f4a) (w 0x16445340158c1e 0x6c454841b1142 0xeea00dc0c50016 0x1f8416685c514ae)))) (q (q (q (w 0xe4457a8001084a 0x6d2000c28f129e 0xad43cf87970006 0xeec34987dd0fc6) (w 0x26452b8039206a 0x37f40e080010376 0x178c3168b910bfe 0x6007806d001e)) (q (w 0x143400a85e10d31 0x37cc50d8fd909f2 0x3c18781c10646 0x314007806d0002) (w 0x2292000c00b0036 0x1afc02681a506ce 0x222c54688770346 0x228c3888659114e))) (q (q (w 0x17b443b40039eaa 0x228c453888b115e 0x21da001cf550006 0x56451888b05ea) (w 0x40628f550006 0x352001c00b00fe 0x3d842638345084a 0xa3c7c680f90b76)) (q (w 0x10941e8401b8daa 0x6ec81a848f0d26 0x2a9c3d08dff0f76 0x20c2ff87e907a6) (w 0x24409c8b9107c2 0x178c6fe8f030c5a 0x6c00783b50daa 0x26243058c748073)))))) (q (q (q (q (q (w 0xe400d8014809b 0x12547868492802b 0x1a5427c850d12ee 0x21dc25587cb051a) (w 0xc00a841b115e 0x603f800b0002 0x27e2001c5ff1641 0x2804454400b8512)) (q (w 0x200ac8a7115e 0x70409f40018c76 0x600088488037 0x17fc19a80b51d11) (w 0x163c3794039862e 0x1fe5ea800e80b3 0x2041c10b1b55 0x43407040999f0a))) (q (q (w 0x3263af850e818b 0x409280cf1bd9 0x3361a0803b051e 0x228c45380991141) (w 0xe00188928133 0x20e21d85490105 0x8d443d83391c99 0x33e462800114e2)) (q (w 0xa643278fb10b6d 0x1afc0f18f8f1cee 0x450480e081a3 0x4301887681ab) (w 0x180c44340df9146 0x22e40628bd081c3 0x228c003848701be 0x31600780990002)))) (q (q (q (w 0x14076ca711159 0x902079c099001e 0x12f444581a70ebe 0x32400040f78002) (w 0x228c07980f68193 0x1c44f88a9018a 0x31600780991146 0xc5c7ec860314d1)) (q (w 0x38432c80011146 0x404c88a3000a 0x149c70940e1801e 0x297c2ae83730852) (w 0x29c45eb88e10136 0xdbc3b180e10682 0x1432c87110d8a 0x26445184bd001e))) (q (q (w 0x180c000409b8002 0x3ce348816281c3 0x12f40708875034e 0xc44d40e18002) (w 0x3c002819d01e6 0x404c88a3097a 0x1c44f80c50136 0xe00780991146)) (q (w 0xe200ac8a3002a 0x121c0f4887f17a6 0x27201cc659001e 0x3c00080070c06) (w 0xc5c3b588a48137 0x3c003809d097a 0x22b400080991146 0x5404d803900fe))))) (q (q (q (q (w 0xc04e8005097a 0x26400088a3000e 0x2740708015801e 0x228c001800f000e) (w 0x32444e40398132 0x3c003809d1402 0x26e270800e80ff 0x534062c3230ed5)) (q (w 0x26c25e88e311e2 0x228c0078007013a 0x69c1c940c98002 0x3ce000889701c3) (w 0x12f444980c51135 0x32407980e10002 0x5401c807f0136 0x1c001809d000a))) (q (q (w 0x3c04c80011146 0x5639580d48007 0xb241d280b502d5 0x67449c90eb0036) (w 0xd0c69485fd07d2 0x286c11a84ed0672 0x121c0f486d5062e 0x3c00084bd0b1a)) (q (w 0xc5464d401b8cb2 0xa3c1a0803b1816 0x163445180150036 0x56001872b0132) (w 0x6e2c485eb01a1 0x5400d80ed10ed 0xc0078005090e 0x5638880010132)))) (q (q (q (w 0x1cac00a819d02c5 0x445184bd0006 0x1d1c04184e6802b 0x4124393817e8037) (w 0x3e6469785d70af6 0x12f450c854b03ca 0x50c2a686b7033a 0x24e40ce84bd115e)) (q (w 0x1cac2c485eb090e 0x44518003002a 0x236c00040038132 0x227a01cc939002b) (w 0x26445180070006 0xe2001c8a7001e 0xc5454940398d22 0x78c000810d05b6))) (q (q (w 0xee2da800310ee 0xa03fc5db10ed 0x1445680838806 0x1b401d800f0b6a) (w 0x2940014099801e 0xee04c803b0b6a 0x1c204cc5e50ed5 0x222a04dc00f15e2)) (q (w 0x20c03840a58076 0x21d2038c09b0b6a 0x1c444e899b2196 0x21da01dc0010076) (w 0x4038803b1a0e 0x22b42da80031cfa 0x54a01dc00f000a 0xec45040718966))))))) (q (q (q (q (q (q (w 0xee00080a500e2 0x223a04dcd0710f5 0x20c05440a5819e 0xec2da828f0dde) (w 0xc013803b031a 0x20e007803b0b6a 0x3c054c03d115d 0x21d47978878818b)) (q (w 0x14bc01d80830bb6 0xec06285b50006 0x16d401d80c5014a 0x2a2052c03b031a) (w 0x1fa054c00f0076 0xc054852f0106 0x35a447f407f8b6a 0x2a656e852f1a6a))) (q (q (w 0x4052807f0135 0xc01d80270106 0x22b201dc00f0b6a 0x1fe00780050806) (w 0x26466180bd1ee1 0x15ec21487471152 0x12f4147800f0af2 0x40ce8abb062e)) (q (w 0x43343dc40838a9a 0x20c27680bb1876 0x641478d11167a 0x15ea00cc6311576) (w 0x264c3a380931a5e 0x22bc0ce854d0032 0x12f4001803b1116 0x14456800f0002)))) (q (q (q (w 0xe03f88a3001e 0x228c0d384bd0071 0x4001807f0033 0x37a001c00f00da) (w 0x228a01cc0030052 0xe4456407f8c06 0x201cc00f000a 0xc43b40839b6a)) (q (w 0xe404188ae8007 0x24e08680008107 0x8142fd83ab0061 0x3b1c82e827d0372) (w 0x286462c800d0126 0x1b143b0883506b2 0x22bc000803b001e 0x228401c80030106))) (q (q (w 0xc66f488768007 0xc43b815b1115 0xe60078005115a 0x64041c40310ed) (w 0x1445680010072 0xa403f4019801e 0x2a1a01cc0010032 0x66c0f0822f1432)) (q (w 0x14bc000810d213a 0xc01c86171146 0x1445680010032 0x228a001c8a1001e) (w 0x63404180198436 0x3ee201cc00f0006 0x22c457407f9486 0x20e007803b0006))))) (q (q (q (q (w 0xb1c00180a9113d 0x3c00c80830072 0x19c001c8a10006 0x3344454019801e) (w 0x21dc00184870032 0x141c27a8b188033 0xc03880268073 0x1c600780010032)) (q (w 0x25042108b1d18b1 0x1d9c216810f0a8e 0x66c001803b11ae 0x259c1b780510002) (w 0x20e00184870002 0xc6f980b50181 0x228a045c0010336 0x4041808b096e))) (q (q (w 0x21dc00c80710006 0x4ac0b98ae68033 0xec01384b3002a 0x400c8115001e) (w 0x81c62c400f8006 0x6408a86c10076 0x228a00ac0030002 0x547e0400f801e)) (q (w 0x560008019001e 0xc00084b7001d 0x2e7404f4001802a 0x12cc4cf81bf0fbe) (w 0xe00087c508b6 0x445689bd15f6 0x3c5d888ac801f 0x25247fe88aa801f)))) (q (q (q (w 0x6600087d0802b 0x119c0df8b9d0029 0x3e0078001133e 0x3e9410980010879) (w 0xe7410781810d0e 0x5600086bd0b12 0x5d44da8b690019 0x1cac33683f71c3a)) (q (w 0x1af42c485eb1a4e 0x11a013c001037e 0x3bc3c9403b8eaa 0x11e31683411242) (w 0x2072007c00f1091 0x222a038c061142a 0x3ac45189090076 0x14036800f037e))) (q (q (w 0x228a041c001115a 0x22e002806d1212 0x264c049c047114d 0x36c04783c70d7a) (w 0x157c7718517095e 0x22a4002806d0116 0x77403c408b8002 0x28c109813304e2)) (q (w 0x3408f816508f6 0xa7405a80e30312 0x2c5415e8b75058a 0x222c028882b0702) (w 0x6fc45680830116 0x1c2028c001001e 0x2ec402888770002 0x155c0e14051915a)))))) (q (q (q (q (q (w 0xea038c45b0756 0x137c454403b8002 0x38c37e40799156 0x14405788aa8107) (w 0x40df90928117 0x14602888aa811f 0x207441e81e11429 0x6fc35a829b017e)) (q (w 0x20f204cc0010bee 0x2fc49e8a3704a6 0x17dc0df86b50536 0x13b44c3409b8002) (w 0x21dc7da882d1116 0x124404d80011146 0x22c450800f0bee 0x445680510b4a))) (q (q (w 0x228c7da8876801f 0x22b40078fdc8117 0x2dd4566400f80a2 0x387a028c0011056) (w 0x2d141ed800d09ba 0x12cc4de87c5173a 0x40df899f0006 0x198a001c0010022)) (q (w 0x7f457582050352 0xa243af86e30922 0xc0df80150bea 0x12c0a240038002) (w 0x8a4006805f03f6 0x2b0c14e83370756 0xb145c582c1168a 0x3c377899f097a)))) (q (q (q (w 0x16b2008c001037e 0xc142fe809b962a 0x25e0008096813f 0x17ac69383ff0b5d) (w 0x40df800f0dde 0x2dd412d81fa8147 0x46eb8ed31bd6 0x4401488a2814b)) (q (w 0x2124000800f0046 0xfcc11c82ba8023 0xd7c0cf838d060a 0x21342828351050e) (w 0x7a014c0010012 0x2ad40348429033e 0x7f4575820503ba 0x49400782890922))) (q (q (w 0x40df85f50aea 0x65423a803e803f 0x7c44583411f96 0x5436a88a71fea) (w 0xb1c450806d1146 0x2b9200ac8a9001e 0x1b544518b91010e 0x18b40488345068e)) (q (w 0x222a01fc00f1bfa 0x228c4538909004e 0xfc450800f0dde 0x1c201fc0150cb2) (w 0x1624051866d0702 0x17742f188a1114e 0x5432c81bf007e 0xb0200ac06d0002))))) (q (q (q (q (w 0x4201fc29f01b6 0x6c42054015802a 0x3c451807181f2 0x222c055800e8123) (w 0x22bc1d8801e8153 0x121c16380a91152 0x7e00880150122 0x3bec16980b51751)) (q (w 0x8140fe8053039a 0x3e40df85f50512 0x7c45140918002 0x2dc80b877a803f) (w 0xfac74980c30262 0x54054c0f90312 0x56451801f0022 0x7e1a08bbb1bf1))) (q (q (w 0x2ee00786ef00da 0x2ec45080031115 0x4400a82c71152 0x20e00080828007) (w 0x1ddc3dc87e70efd 0x17a428c80b7202e 0x61c7f281310026 0x3c07c80911116)) (q (w 0xe00880031152 0x348200fc6ef003d 0x68c2a38773014a 0x9c4538dfd0672) (w 0x12bc041801f1116 0x1bbc450806d08b6 0x432c800f037e 0x4c480b8ad0803f)))) (q (q (q (w 0xc740c38fe521a6 0x9e007801f01f2 0x19b41fb83391719 0x17ac6938f070146) (w 0x68c0a788a70b12 0x19640df86ef1116 0x400f800f004e 0x1cbc1388f1c8107)) (q (w 0x2e245ce83f306ba 0x4c405a8053058a 0x193441781851236 0x3e4457888b0e96) (w 0x9c04180918002 0x1bbc00a8003003e 0x40df8011001e 0x56000803e8007))) (q (q (w 0x1932001c0031155 0x212200fc0010e96 0x40df8877162e 0xc43b40278006) (w 0xfe19c8e9e8007 0x47418182db1116 0x8041278b3e8107 0x20a051c1e103fa)) (q (w 0x54006800f03c2 0x40df829b02ee 0x2282001c0270006 0x2baa013c003015e) (w 0xe942998e1d0cf6 0x1b4434d8f470b5a 0x6fc2fb8ffd16ea 0xc058800f0dde)))))))) (q (q (q (q (q (q (w 0x38742d640838002 0x1bbc5cb8b27074a 0x1ba2007c001001e 0x1b445ba8387064e) (w 0x1ba2052c0010d9e 0x2be19383f304e2 0x66001801902b1 0x3a05dd0730005)) (q (w 0x3e404580bb151e 0x12ec00c8011004e 0xdbc04181bf160e 0x21dc00080030bee) (w 0x48c0d888ae801f 0x4407c800f1116 0x20a008c003004e 0x6fc00a800d014a))) (q (q (w 0x400185f70922 0x2c400888a68033 0x2bc44840118006 0x2c1c24884bb001a) (w 0x6fc2fb8019002a 0x3c00880010006 0x264001400f90ee 0xbbc52e4003801e)) (q (w 0x35c4ce884a801f 0xb413a86e9001a 0xe6451b832b016a 0x37944828b15164e) (w 0x17d40df80030c2a 0x2ba425640118002 0xa741608a0b0d4e 0x8140278d03031e)))) (q (q (q (w 0x1234282805f0226 0xc2fa81bf130a 0x1947fd40198002 0xd3c45f4027801a) (w 0x123400c8026805b 0x6fc0018b45130a 0xcb200cc0010bea 0x4dc041ca5d013e)) (q (w 0xc00c884b10b6 0x4445685f5037e 0x22aa008c0011142 0xc0088019807a) (w 0x2b7c0ee84a88023 0x402f82050402 0x8040ef8a368133 0x3401380651016))) (q (q (w 0x2660008b450132 0x22a404fc18f0269 0x227c43b834113ce 0x44455806d0006) (w 0x20e00080828023 0x223407e800f1969 0x436a855f0006 0x4011888a801f)) (q (w 0x2262008c8490022 0x28da052c8570046 0x9c58a805f145e 0x2d142fa86771bca) (w 0x3d7a057c001037e 0x2c3c01680bb8a5e 0x6fc2fa80af115a 0x40088003007a))))) (q (q (q (q (w 0xc4001813a805b 0x96408b88ea8063 0x22fc4788813115a 0xf4243803100aa) (w 0x4401680010006 0x216c6f48058805b 0xc01e802d108a 0x26a016c8ab0022)) (q (w 0x6fc10282291462 0x6fc00740318002 0x121c19985dd0efa 0x22342c7803d113a) (w 0x212400080030046 0xb4052802d0022 0xc44f400f8002 0x3c43b84530023))) (q (q (w 0xb621b82c4801f 0x3d43bf80171b31 0x6547f2813301e2 0x15636a8cdc802f) (w 0xb600080030059 0x163c45081ed1091 0xbf202cc00f0022 0x84c14e82c1016a)) (q (w 0x8140188201049a 0x2c45a2802700be 0x400785f7037e 0x17dc01683051092) (w 0x164000800f037e 0x17dc01640318022 0x2eaa02cc001037e 0x3ec575409b860a)))) (q (q (q (w 0x26c45789dd0a66 0x6fc2fb8059060a 0x6541b7800f0162 0xc643b80010062) (w 0x1445878a1b1159 0x6fc02c83051116 0x14600080030bee 0x1444458123115d)) (q (w 0x20c2007c00f0062 0x81412f828b1c06 0x9c456805f015a 0x6fc2fa80af168a) (w 0x212c011888d0b6a 0x21a2018c0010006 0xc42580518982 0x62c261883080b3))) (q (q (w 0x2bc45680ad06ea 0x212c011888d037e 0x22dc2f380010006 0x22ec04e80310682) (w 0x22cc011888d00b2 0x3c001884b1172 0x10ec27b40318002 0x213c3a9808f1e02)) (q (w 0x166000800f015e 0xb0204dc0010579 0x417140a58002 0x2be00082c2815b) (w 0x35a05ec0010589 0x406e40c18002 0x31600080e28187 0x6ca064c001053d)))))) (q (q (q (q (w 0x414d40cd8002 0x346000829c819f 0x27ea06ac0011055 0x448b40d78002) (w 0x3760008a5281b7 0x2b1206fc00107e5 0x418040e18002 0x3ae0008a3681c7)) (q (w 0x2c32076c0011601 0x459440f18002 0x3de000882681e7 0x2cda07dc0010f65) (w 0x42ec40fd8002 0x416000895e8207 0x2d1a083c00116b5 0x44a6410b8002))) (q (q (w 0x45600089b8821b 0x2daa059c0010165 0x45ba41198002 0x48e0008b76823b) (w 0x6ba093c0011309 0x440041298002 0x4be00089b48257 0x3fc209ac0010fe1)) (q (w 0x450a41398002 0xbe000802e827f 0xeba0a0c0010b2d 0x44b241438002) (w 0x53600089348297 0x2d520a7c0010ce9 0x433841538002 0x56e000899e82b3)))) (w 0x19b20aec0010de9 0x1618002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1876181),(2,139102516093015),(3,123703179010133),(4,17114521721),(5,8892402627797768077505),(7,15369420897),(8,1876052),(9,17593863946245),(10,14295531667),(11,29319587364911502137131024),(12,17114792148),(13,9408924972660920459489),(15,140202833617041),(17,12953264180),(19,70126183859667700930461830),(20,631407756314713560945395507224),(21,314474553079782135336167489580),(22,127558718292132),(23,15504023735),(24,8449428502469444821016),(26,17593863929863),(27,47832446869511),(28,38388006891179600975142974),(29,9335137987019025162404),(30,17114497145),(31,105011749593113),(32,139096543404119),(35,534855081420070523736198488119),(36,136897519943767),(38,4612235514763444789325),(39,8560325187529149284488),(40,1121528813736173721),(42,69827377766465),(44,1139543212245303320),(45,100609676443681),(46,66527433515093),(48,118209782014004),(49,8322285632),(51,14429438073),(53,2576138397908276654106627203776556),(54,8456708182),(55,53332421566529),(56,38388006963239394103189529),(57,69517920663847982378786902),(58,53332622876737),(59,14942254530466181971985),(60,1139528917519892592),(61,788217905451991176),(62,571992890830938144),(63,38387195238944507204976695),(64,16711688304),(65,70126146885094417374085205),(66,508960090045816887),(67,572024230469443663),(68,16979255381),(69,8264961069978887921689),(70,1040453574143393927),(71,1139543212245655772),(72,623989787928284539003068669977),(73,569517707998206087406201348151),(74,33854018585804027250221100),(75,16175079617),(76,9445872504000579141785),(77,12617924772),(78,116556689252436),(79,4169401059305941639223),(80,139100503253044),(81,1044939029681045639),(82,11946721428),(83,1148544363515281623),(84,508960090045734937),(85,8389402689),(86,135252682399894),(87,103366039732372),(88,2040039),(89,118207836004499),(92,3837386691425358962720),(93,572025878663061569),(94,12617810068),(95,125906699345972),(96,10268876947),(97,10268876933),(98,14295408773),(99,68725181480985),(100,1466515),(101,9408924971010579005492),(102,160531650748420),(103,1499315),(104,1532083),(105,16710631448),(106,16980123837),(107,12617965732),(108,1107986125325435030),(109,136901949841558),(110,135252212367508),(111,12953559214),(112,118211795779737),(113,1135012672032882836),(114,55313042229327396489404503),(116,70126220505415531740192793),(117,16980091054),(118,135252212572310),(120,125906027970693),(121,9445872512250809188540),(123,140204578439316),(125,1787960941527588882),(126,139101174423716),(127,1035945570361876582),(128,963838496421363776),(129,125358822826131),(130,140204712886465),(131,17181450256),(132,136903627317395),(133,140203907358880),(134,12617924741),(136,5192893615759910283117138451660932),(138,1153060609606779073),(139,8523427155094132138036),(140,972895727750684819),(142,16577429668),(145,125906363555973),(147,1112516666679001252),(148,140204713124023),(149,117110606282905),(151,14295728275),(154,140200686051463),(155,9298113859840010592280),(156,10773366968939539103748),(157,14228095063),(158,8855477612802817400884),(159,14295408774),(160,1107991623487553702),(161,16711950489),(163,123709488111736),(165,6567707491712512090213),(166,10268876934),(167,44734867520723646128332885),(168,309514329593235979306726178860),(169,14429986999),(170,69827377766487),(171,12819292332),(172,118757524668561),(173,14295441557),(174,120960776315013),(175,7047507517102942773384),(176,127558718603460),(179,4888630236116949358356905478955144),(180,140203236188338),(182,5192910944804581875748044406980753),(190,131951059804241),(200,4685981937217938071569),(203,4686035998007196393489),(204,37782510950185111554211884),(214,616561847306179106371833085976),(219,11611185204),(222,11074052148),(223,15369281588),(226,1035897191648772182),(228,1134976383652405334),(229,1148557009912258713),(233,463918594066161671),(234,9445872508951535780004),(243,1139547059529613432),(244,963870384137904182),(246,136904567349401),(250,14227873885),(251,9076766458802043297844),(252,128103373414452),(270,20771662135726167583965475826318131249),(272,1044935730676490404),(274,4169459613796336648237),(275,9408924972660919164967),(285,123709421158521),(290,314474553042879642188718202902),(296,802221719300356454291347898377),(300,544997684231725141),(308,69521499733023047719583829),(317,2398351474449956642822),(321,1787959290313760772),(331,1108003718115508287),(338,139101174456467),(343,51682885181459),(347,68725181521945),(364,123709420413013),(365,104465886920854),(373,38387195193890916597440534),(380,3542202753600629358668),(382,563003285440004116),(383,140754200363191),(389,2576106208444461033808192818479136),(407,77078356160944772532568116),(422,1153027619224346784),(426,1148543812014366772),(429,12953575596),(433,140200551833772),(440,103908211408921),(443,31435871794158843229233184),(447,9408960995957830828192),(452,9187050574587093590103),(464,136903760986196),(465,139096341798996),(474,572025879065714767),(475,21103786600412696970201225015891206183),(484,1085493419378843841),(492,123160135106767),(494,72543444770686604279021585),(495,27808430162463454560198676),(496,4612235519711716900941),(501,62128917159961),(508,14228693133),(509,631422266376505425373113540633),(518,55313042265361691200700503),(520,1139543209829449916),(521,631425893781194101271981383892),(529,4612194982366664163396),(537,314474552415622775944287592494),(543,104465886666884),(547,972865490711134354),(549,140204444623077),(553,53332018651161),(559,75263602223817844864352308),(564,9298240004069145608244),(565,968374537145335961),(569,12953510000),(581,968374537145385126),(582,9076883578784258359348),(586,47834259382294),(591,9076766462650870865972),(594,68725986992193),(617,1026875694917255192),(624,131956697145449),(625,126459139006569),(628,572010484829167648),(635,633901773564567415396318699572),(637,70126220505421030774784055),(644,4464575992126815543303),(648,277325772619590373231521382449),(652,292764215503224854),(656,138553499295951),(660,15053106176229332672544),(665,138551351550127),(666,69824827531324),(668,19647332212725034982252566),(682,77380661420850671200747726),(695,74357239909522245437104278),(702,68010231787098102293971092),(704,1153058409375506585),(711,8322211925),(713,999917878962077875),(718,468429893160804397),(721,4612194982366663966756),(722,139104932864213),(724,5050854846393859012713111079411813),(742,139104932995288),(744,69824827531329),(749,1040432127760121943),(756,562985691509088288),(760,14362312789),(761,1121528813736173783),(771,68727060791341),(772,139646366089276),(774,508942495712141344),(776,35737148006417),(795,4685981958661636341798),(815,3320792278522472734741),(825,1139536064412590180),(836,77380144830940816575168676),(846,9445854480808056922164),(865,126457864577158),(879,68726725288027),(886,1139536064413335652),(895,572025876515315760),(903,959367336212602932),(922,1107991623890296884),(947,123709488152729),(951,216055242866692),(954,213858904293420),(955,222652312633348),(958,1139528367697559616),(960,1148554808607285441),(963,1139538264443338925),(969,534855082268683806469490794558),(970,1153060608666992819),(976,3252517),(978,3350821),(981,140204444491989),(984,216057927548972),(986,217707194990636),(988,222105241501740),(993,2576145825246059550562883025297414),(996,463924093772226582),(998,2576175541549400078894363406999606),(999,1139516820543406132),(1001,572025880273887333),(1003,3318085),(1004,4686036006805034360880),(1012,217709342736460),(1015,4132476041012858945552),(1020,572024230469156911),(1027,3837386693622905561120),(1029,103364361756724),(1037,16711024704),(1038,125906363514932),(1039,1085494516071661704),(1041,8523409190731657134287),(1053,572002786771132454),(1054,74357498046830842310082724),(1055,572025879065534511),(1070,3099395315889713881094),(1075,391851654649405462),(1081,123709488218265),(1114,9150598488138068787264),(1149,633893309312483261971052683365),(1152,67626139820100),(1156,572010483352526873),(1165,391843406298685460),(1167,4612235519711112765517),(1173,1040453574210543748),(1177,5839167513),(1180,10268893316),(1189,119305065365528),(1192,2140029502324100734982),(1201,118209782268051),(1203,119307280056406),(1212,69827377872990),(1213,4685981958111478079510),(1215,9187478466036428349572),(1216,69827377872958),(1217,123710025162956),(1221,572025878461554743),(1222,127008022601863),(1225,131956831363177),(1228,35738289020960),(1233,136904768675993),(1235,3320765255823988736044),(1239,1139542655241158743),(1249,9445881522749001416924),(1255,572019281996005438),(1259,572025878663061536),(1260,572025878663061529),(1262,140204713124072),(1264,7084121750183130882103),(1266,860291443818004616),(1267,69825498669118),(1270,136903762026582),(1274,140204444418241),(1284,100615582834820),(1285,8560320698774942154901),(1288,14967038078),(1293,69827377725500),(1299,563017031214735445),(1300,68723839205401),(1305,9298240002412897861697),(1306,508960090381033489),(1310,1153061708514386092),(1314,29017724939481407440912404),(1315,571992890495336480),(1320,468429892288651341),(1326,69827377856604),(1330,436900847075991577),(1340,563017031214440493),(1341,118757994471572),(1345,1008925627905638425),(1346,131956697178221),(1348,10201243669),(1351,81915763957782),(1356,563005484933161020),(1359,477901680581208801499799199793),(1370,68725986951193),(1381,563017030140936269),(1384,222652782518278),(1385,391858252256043033),(1386,7084121750184204754999),(1392,572025879736918108),(1397,8560325178182897877156),(1400,117106310848599),(1413,9224480046622218576019),(1415,138552692973661),(1425,1153058410315129045),(1431,9371959417022582866041),(1432,9445881521099733999806),(1433,495453140528439334),(1440,972869339471618183),(1441,572019281996062758),(1442,90170222338100),(1445,8486515701484524347494),(1446,77379554463065167384600736),(1463,1842018978516606982),(1471,68726725189692),(1480,4686036006805437251688),(1481,1107986125593821247),(1490,116558434312327),(1493,572010483352567863),(1498,1819516376227176480),(1500,1135033556780195901),(1501,16911966269),(1506,136904768757886),(1509,508960088569397265),(1516,8855464092651978825812),(1517,34155475169369098644021280),(1530,4612172464368527310884),(1542,34088551653395),(1549,279803768650400363508029382688),(1554,572019281996062790),(1555,69822679752751),(1561,572025879736918076),(1588,3837386691975785865248),(1591,68723839320096),(1598,468429892825489444),(1610,572024229395554336),(1611,572025876515348512),(1618,743156068171702373),(1621,76170591758970140204089492),(1639,8412688192243149996164),(1640,1148557009912176828),(1654,563003284902903825),(1665,16174760113),(1683,129757876101284),(1690,53332153114644),(1693,4686036006804967432240),(1694,16980385985),(1700,140204444491929),(1714,139104932864215),(1724,1139547609352544449),(1725,1148557009912316094),(1731,563003285842878496),(1734,990910679573217413),(1741,69827377668161),(1744,1153061708514443439),(1753,12282159236),(1762,77078356174462170833584300),(1778,9335137996365948010660),(1788,35738289143833),(1789,136905372737689),(1790,572025879736934462),(1803,1008928926910283980),(1817,972895727280881800),(1824,140204713124056),(1831,972885831676248197),(1841,17114800369),(1842,12953534641),(1844,1040435979809603750),(1849,38386715538020300621275180),(1881,140204444491991),(1882,140204444549345),(1884,140204444549313),(1885,563003285574426644),(1898,4685909894469454929945),(1909,222105711386670),(1910,860257356205662311),(1911,139104933036273),(1912,9224480048822248685746),(1920,139103322218702),(1936,572017629976780822),(1938,382851053470777349),(1939,38386900045993434027507756),(1942,53332622811168),(1945,9187559531922454118424),(1946,139104932995255),(1947,3763342978061292322820),(1952,75264524646572878884945944),(1953,136901479989398),(1956,563005484933021741),(1958,1139548706716352662),(1967,68725987065921),(1977,4686022496006420889679),(2003,423386197419933721),(2010,4685909891719199383577),(2013,391851654649405465),(2034,35735805804564),(2046,136905708314840),(2054,563012080190865453),(2060,3763397025106856566790),(2061,105007723020320),(2093,563017030409134125),(2097,140754200477925),(2103,4686036006804967399511),(2111,6752310062980900307046),(2113,9371981942711529709673),(2127,68726725025851),(2160,106115154198660),(2161,140754200231990),(2186,572010484829118496),(2189,53332421566496),(2200,508960090515578897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722680 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8a0b1c001037d 0x419740238002 0x5ae00087ce82cb 0x16a0bac0010379) (w 0x40db405b8002 0x5e6000845e82ef 0x7da0bdc0010d39 0x45a2417f8002)) (q (w 0x62e00081f88303 0x2fa0c6c00106a9 0x440e40bf8002 0x67e000880a8337) (w 0x32a050c0010141 0x427b40cb8002 0x1860008060834b 0x1c3a0d3c0010e69))) (q (q (w 0x423441a98002 0x45e0008116835f 0x134a09ec0010279 0x424641b18002) (w 0x6000849e8367 0x6d645680591151 0x15ba02cc0591159 0x2d040938a0b0d4e)) (q (w 0x12c0278003096e 0x604013805f0402 0x49c598404b82c6 0x1c6cd88f50e8e) (w 0x37ec02588a1116a 0x29417982f71146 0x81468180d10136 0x8c0c0802700be)))) (q (q (q (w 0x58c2da800f0006 0xc40da88490bea 0x1d640939062804f 0x9e01388a88097) (w 0x1bfa027c00f1145 0x14cc4758aeb04be 0x17d4093802d0366 0x8c377800302c6)) (q (w 0xc01e802700b2 0x1af400181b2836b 0x9c0da88950367 0x13c00388a10046) (w 0x6cc47341b58062 0x6c6cd88f4836f 0xc402c80510bce 0x13c028802711ce))) (q (q (w 0x6d40288899036a 0x213200dc04f0046 0x2c442b80070366 0x9c018801b10a6) (w 0x1c04016401b809e 0x58c69385eb0132 0x9c4728855005b 0xc0d740318036)) (q (w 0x9c00d88e50062 0x3c0421d81a48037 0x752013c753011e 0x58c456875306e2) (w 0x6c24381c90682 0x13c2f9802711e6 0x227c01c80828063 0xe61a0800f0006))))) (q (q (q (q (w 0x121c0b185f50062 0x1a24012816680a3 0x32c6d082810222 0x17d40b18003147a) (w 0x19c47a87470a8a 0x13c2f985b500a2 0x714285811680a3 0x6dc01e8039117e)) (q (w 0x58c2fa803100a2 0x13c2f984870006 0x13c001823a8063 0x12a018c03100a3) (w 0x12e2fa81630006 0xc602780311156 0x2c575825703f9 0x25c446400b8512))) (q (q (w 0x25c44d40598006 0x17d4285808280cf 0x9c033805902c6 0xf4457804f0062) (w 0x8407840278006 0x1b0c03485730b26 0x2c022834d0882 0x7f41028aeb1306)) (q (w 0x1d7c14483c90b6a 0x17d40138899036e 0xc400d812502c6 0x22d2005c04f0be6) (w 0x6e04b80030096 0x22a402780310016 0x1acc25a8ffc8017 0x2e00588768043)))) (q (q (q (w 0x3ff2013c83b08dd 0x58c00184c5024e 0x259c02340318bee 0x34f424388491116) (w 0x19644568993009e 0x116453800f0016 0x22b4022802d1091 0x215c0f688aa805b)) (q (w 0x22b40168d65008b 0x2d34439402d809e 0x12dc3b18767033a 0x1bbc02787110046) (w 0x212400586590d8a 0x13c0108045005a 0x8940e8806a805b 0x2c31683410c6e))) (q (q (w 0x1dbc5b78f24808b 0xbe429b87ff100a 0x1a3436d85bf0812 0x30344e780f50d16) (w 0x11e3168f210e36 0x264c022800f00c5 0x166243800b0cb2 0x29141828a9f0fb1)) (q (w 0x222c0d18a89018e 0xf844bc81251722 0x164008862d0daa 0x121c027800f008a) (w 0xb400586591326 0x13c01088ab114e 0x84c06880ae8043 0x20bc0d0807b01d6)))))) (q (q (q (q (q (w 0x222c45687870322 0xfe4505804f0016 0x16b41fb83ad004a 0xb4001816102c6) (w 0x2c32c8003027a 0x9601085890bd6 0x4f401280391115 0xc0b180210bd6)) (q (w 0x86243800b0cb2 0x9642481431155 0xb6455802100a1 0x49c831875d15a9) (w 0xb405885f7114e 0xc0b180110be2 0x2e010804f0016 0x1b2010c09d1175))) (q (q (w 0x2362016c8ab0016 0xb4455803d000e 0xc0058021001e 0x17dc5e2804e801f) (w 0x216a005c00b001e 0x2cba007c857007a 0x68c1bf402d807a 0x21da01cc54d06be)) (q (w 0x17d4051400b8016 0x22e4425814d008b 0x66c05f81630006 0x17d442a404f8016) (w 0x2284360846b107a 0x3ac0ed804f0b1e 0x2fc0b180cf115a 0x76c41e40518016)))) (q (q (q (w 0x17d46f280eb0d36 0x33c00188b9117a 0x16600580bf02c6 0x4b4077901b05bd) (w 0x2d405f8305019e 0x19e005805b0336 0x19a034c12101b5 0x144035c00b0d82)) (q (w 0x32028c0590be2 0x2c0b181230302 0x2c030884900b3 0x28c02c800e80f7) (w 0x17445185dd09d2 0x58c00186c5000e 0x3e450800b017e 0x215c476804500b1))) (q (q (w 0x11600580bf02c6 0x16442a804b0359 0x3c02285f70146 0xc2c6804f00f6) (w 0x16c05f8163058e 0x325c10e40458016 0xdec28684f9076a 0x163404e86d51436)) (q (w 0xc45b88b100b6 0x22fa027c00b005e 0x12c22588b313ae 0x1ac458804f1176) (w 0x2fc18280031172 0x114028800b00b6 0x12c15b80448097 0x34d446a404580a2))))) (q (q (q (q (w 0x88406f404b9192 0x22342fa804f8512 0x2fc0b180031172 0x222a028c0450016) (w 0x2c05f86c1034e 0x211a041c04500d7 0x2272047c00b08e6 0x62401e809989d2)) (q (w 0x144001808f1132 0x20c44780a300b2 0x2fc2fa804f1122 0x23e022800b02c6) (w 0x211c0c4844b0131 0x13c4478891011e 0x58c2fa80a300b2 0x144022800b017e))) (q (q (w 0x6a027c8a90106 0x6e0278083008a 0x1c0d386b511d9 0x13c00d88c7112e) (w 0x2fc02280510106 0x19c03d401b8016 0x17c4022c00b0d82 0xbf4134404f8022)) (q (w 0x2d405f8305005e 0x6c022800b0336 0x2d40258011009e 0x44022800b0336) (w 0x13b4293816c8097 0x18b450d883312f2 0xb43b1812507ba 0xf400780071696)))) (q (q (q (w 0x2fc182802f0006 0x16c1b7801b0cb2 0x1bbc00880450016 0x10fa007c04b009e) (w 0x16402f81e113ca 0x2c05f81630246 0xb44998856805b 0x44022800f1192)) (q (w 0x1640228030801f 0x2fc0b185f70146 0x22ba016c00b001e 0xb475a88a10ba2) (w 0x114008800f0bee 0x1df2016c06b001f 0x58c005800301fa 0x23d2018c02d001e))) (q (q (w 0x11612c88d520de 0x22840228ebb11a1 0xf40c68898808b 0xe007800b0006) (w 0x66c05a802f0089 0xc4456801b0016 0x6e0018011005a 0xb64464853511e9)) (q (w 0x2fc18280030036 0xe008802d0016 0x223c02c8933108d 0x1ad42fb81a70146) (w 0x3c01680110006 0xe0058163017e 0x14bc88a806f0615 0x43c7278cce8017))))))) (q (q (q (q (q (q (w 0x116c0ad80e10966 0x227c007c8490006 0xc45240119142 0x9bc02b81328037) (w 0x3d414187bd04f6 0xc2429c87b50eea 0x291c1ba8c270432 0x21dc0ca802d8682)) (q (w 0x46451888b0022 0xbe097810d0019 0x1b04030813f01b9 0x2ac45e40318242) (w 0xc407680d90142 0x292022c6c10242 0x42025c0c502ea 0x3ac0174045808a))) (q (q (w 0x55c16d81db03c2 0x2282027c0cf0142 0xc44604045808a 0x11600880451166) (w 0x1144468031111d 0x427c01540118022 0x21da015c5ff201a 0x228444f800f1212)) (q (w 0xc4007c88b1146 0x78c31b88b6808b 0xb7c1708339039a 0x11445d8bd90242) (w 0x33c00886590d82 0x13a022c003001e 0xd0c0cc40519412 0x2b8453c8c97010e)))) (q (q (q (w 0x13c46586d50056 0x16c2f2804b1b66 0x22c446488c31182 0x3c0678045111e) (w 0x1442007c0030022 0x15b41bc853114a2 0x63c5d5830900ea 0xd044f3846703ea)) (q (w 0x4643b800f0036 0x144438d839b1201 0xc641848531012a 0x1d42f083790ada) (w 0x6c27f818f1756 0x3c008834113ce 0x27a008c8a310ee 0x3c008834113ce))) (q (q (w 0x9a008c8a310ee 0xc243bb9019073e 0x222c00888aa804f 0xbec0bb82128023) (w 0x3406080b3017a 0x2c3c304402b833e 0xac18280eb115a 0x184424800102fe)) (q (w 0xae36084670e22 0x15a42b6853107bd 0xc1405e8b0f016a 0x55c1ba81770142) (w 0xac09082df0672 0x3c36080cf08ce 0x222c451801100b6 0x1b040678296801f))))) (q (q (q (q (w 0x3e00788a08023 0xd6a015c0d50821 0xee01d802b02ee 0x4fc00681750179) (w 0x212202bc12f008b 0x69c01740598046 0xbe06786c100c2 0x16146128c690f85)) (q (w 0x149c0be856a80cf 0x19c453808d131a 0x229445484e10066 0x22a41f580450006) (w 0x22b406a803b025e 0x3c02c845b0312 0x17bc4534033913e 0x1c6c31586390d06))) (q (q (w 0x2a1473989a70512 0x17f455a842907c6 0x14ac29883250622 0x1b542b48a1b14ba) (w 0x21dc00185050312 0x164019889f005e 0x3a017c8a3001e 0x1e5404d403380b2)) (q (w 0xac1ad81770c3a 0xca015c0d50eaa 0x21da017c02f08a6 0x228c007802f02a6) (w 0x5ac08680e6801f 0x35401180d1054a 0x22ac00788a0805f 0x22b402a881a801f)))) (q (q (q (w 0x4fa019c00f0cb2 0xee06e82e103c2 0xe8427e8ae11151 0x1acc36688ad0036) (w 0x1c4401987651142 0x15a019c8a3001e 0x16a403e8305023e 0x2c443b8079114e)) (q (w 0x6c0c784b10d8a 0xc4445800f1142 0x1e4a022c0331142 0x38ca02ac5df0226) (w 0xd0402a800d0186 0x62c08484b90036 0x15600788a11346 0x21dc05081570001))) (q (q (w 0x3bbc454884900aa 0x3c01988a10d66 0x600780b1114e 0x5e1a08bcb002d) (w 0x21dc05081211e85 0x49444f8a89002e 0x43598eef1152 0x3c01988a1008a)) (q (w 0xce403440019116 0x600088a2802f 0x2c445280731159 0x3c00080810006) (w 0xf641e540339146 0x1aac5d28115095a 0x5dc04d80bd0d4a 0xe5c1ad816f02e6)))))) (q (q (q (q (q (w 0x2c40178e65071e 0x1d4406a86b30046 0x400780331af2 0x1445540019142) (w 0x1fa017c001001f 0x14bc243877d0682 0xce456802f0002 0xce01981550001)) (q (w 0x22dc1a085ef09f5 0xbc00084870efa 0x42c788ad0066 0xbc4d788ec805f) (w 0x2017c001115a 0xbe017803393c2 0x142020c0411159 0x215c45d88850352))) (q (q (w 0x4456858f0082 0x2ec4454041805e 0x1060008041008b 0x1bc00586110fdd) (w 0x2e44038f2d0ad6 0x1bb444685e1032a 0x14bc2438af1115a 0x3fa005c0030b1e)) (q (w 0x7a400580518bb6 0x15a005c52f090e 0x1560ed81e101d6 0x4243804f03cd) (w 0x79c067804b1b66 0x13e4428001090e 0x19e47381571cd1 0xbc005804f11e5)))) (q (q (q (w 0x1fba005c0010082 0x3b542b5819709e2 0x14bc0ca8acb192a 0x10444586d50002) (w 0x252c2e6400b8016 0x17c445688a90d8a 0xbe00084870016 0x4163808b1115)) (q (w 0x16047a0402f805e 0x10645685f90e9a 0x220c79981a902f1 0x10644f804110aa) (w 0x3bbc44586b50115 0xb72027c001115a 0x1ad402a80a102ae 0x23bc4418069819e))) (q (q (w 0x17c40178041009e 0x106000800b090e 0x22b445c8f3510f1 0x121c2f8802f0082) (w 0x2005c00b0002 0x15a2005c00b008a 0x13f4297887700b6 0x226a017c0d3113e)) (q (w 0x2212020c899000a 0xac476404583d2 0x400588ad000a 0x13e3558cce8057) (w 0xac000807100b1 0x12c870402b8016 0x40c0058877019e 0x8c243802b0992))))) (q (q (q (q (w 0xae00180010016 0xac035c13b0001 0x1be0bb80bc8057 0x164038847310ed) (w 0x20400580010056 0x3c456400b8016 0x3ed4000400f8002 0x3c042888c8057)) (q (w 0x1c6000858f0016 0xc46f867311c1 0x146206805080e7 0x19a03ac48711e6) (w 0x1402a80a101ca 0x33c005852f00ea 0x121c038804500e6 0x121c02840678002))) (q (q (w 0x1c402280671176 0x429784870b1e 0x14601980458016 0x3dcc61986df0f99) (w 0x3d7c44940678bca 0x19a038c0030a5e 0x19e2ff86d50a5e 0x1c40338f5f1131)) (q (w 0x2c000852f00a2 0x5644174045808a 0x252c898884902b6 0x119c36280010a5e) (w 0x146022888b0016 0xae028802b1115 0xac456806910ed 0x5ec424402b808a)))) (q (q (q (w 0x14623386c51296 0x2c00083890055 0x19e035802b808a 0x2a0c01740338066) (w 0x4243803321c6 0x1bbc3b2802b008a 0x1c44005865900ce 0x22b43a880508057)) (q (w 0xbc07c897a805f 0x502017c0b1114e 0x3cc43b80550142 0xc45680d50ea2) (w 0x1964000800f005e 0x40aa802b0016 0x2b82017c06b001f 0x8c1b781b1026e))) (q (q (w 0xbc4ec80030dde 0x4005802b001e 0x61c01640019146 0x3e2f0804c8017) (w 0x6740878119088d 0x22844248001096e 0x3bc2005c00b0057 0x46c4b18f4d03c6)) (q (w 0x284086800d08c6 0xc06786c100c2 0x122c0ed80ea805b 0xbe06780a1005a) (w 0xce00588ad10ee 0x1b04090803f0159 0xac005803310ee 0xce2af80628017)))))))) (q (q (q (q (q (q (q (w 0x25c445403f8002 0x2c026c001008b 0x97c40f400b9142 0x16c098837900a6) (w 0xb7419c82e101de 0x14606786bf03c6 0x208c09f857d1b19 0x116c2a3808d1256)) (q (w 0x2c4544053895e 0x12f40ad8a7a8017 0x1c44f8061833a 0x18e00588490002) (w 0x22aa033c0250001 0x17bc074406380c6 0xb547dd85bd01fe 0x7a407c83411e42))) (q (q (w 0xbac1224069890e 0x6c00580f90682 0x942038c87700d7 0x35c3eb81330356) (w 0x16c1828eeb04f6 0x1dc13740738bc2 0x1ec43dc87bf15a2 0xdd41bd833d0b3a)) (q (w 0x1c039801b0016 0x201c28485850002 0x6c00585e100b6 0x121c034805101fe) (w 0x3ec34b40698016 0x3c9c3da8455055e 0x3c41f83b5134e 0x1b5482d806b0b0a)))) (q (q (q (w 0x229c00d800b192e 0x1a4038805b00a2 0x3e4558063009a 0x219c16a85bd1301) (w 0x136005834101f2 0x3c00086c50049 0x1262af804880a3 0x2c443b804d114d)) (q (w 0x1443ac85f905fe 0x4005800f0092 0x22b2005c00f1036 0x22a2007c0411a7a) (w 0x12bc049400b8016 0x229a020c00b0002 0x157c020889f008e 0xac00583410002))) (q (q (w 0x11e02980008083 0xd43068999004d 0x2a240c38df9176a 0x227c0058341024a) (w 0x303402085b5008e 0xac00d85e50682 0x9e45588770016 0xae013802f1159)) (q (w 0xac02d801118dd 0x35944564011804e 0x37f400540278002 0x2c4453802b8682) (w 0xbe43b8011004e 0x16c013801718dd 0x464508011005e 0x222a00bc0010066))))) (q (q (q (q (w 0x1f4c00540118022 0x4200bc0170036 0x22840008017028e 0x1c1d188ac8023) (w 0x2c3e980110002 0x169445540078036 0x19a00bc0070002 0x1c4554027800e)) (q (w 0xac5dc8df8800f 0x37f2017c8ad0682 0x2d0c69d8c25076e 0x1c058802f1102) (w 0x2c00b88ad004e 0x4200bc01b0022 0x1fe421940278276 0x262c1a086d50016))) (q (q (w 0x22dc48f8c330022 0x2c4005801b0056 0x1c01388770daa 0x30cc0054017802e) (w 0xae00b888a804f 0x9c1828ca50239 0x1d74591801b0bfe 0x401f800b0056)) (q (w 0x2c44538017000e 0x289c4464027800e 0xc00586d51126 0x447d801a8057) (w 0xac3ae88a70016 0x9c058803f0002 0x15a00bc017000e 0x1240004027834e)))) (q (q (q (w 0xb72000c0070022 0x177c59981cd1dda 0x1c35a80cf0c5a 0x2294000800b002e) (w 0x1c05888a70006 0x13a003c06d0003 0x2e001812b033e 0x1b2008caf1000d)) (q (w 0x400880210b1e 0x1c45540119156 0x228c0308848802f 0x17401080110156) (w 0x400d85e1002e 0x17a42ce89508057 0x61c5148fe506ee 0x74c2f08585063a))) (q (q (w 0x44015887701f2 0x3d7a008c0170036 0x4445540178a5a 0xc747a481508023) (w 0x141418e8a990a0a 0x5c6c38c6f067e 0x3407b8b0a802f 0xd8c16e402f827e)) (q (w 0x233405080550d76 0xce00080cf0392 0x23dc35d80cf0075 0xcc0028db30002) (w 0x44067804b0062 0xce00088ae8063 0x38a017c6bb005d 0xb8416e80ef151e)))))) (q (q (q (q (q (w 0xcc35d802f03c2 0xdbc02580310dde 0x16c06785b50b16 0xc6001802b0022) (w 0x3ac1ba81db1725 0x16c067802d060a 0xadc47b402d8d82 0x420c02e88cd005a)) (q (w 0xac0188021007a 0xc00080110b6a 0x5dc0af80d68023 0xb8416e804306c6) (w 0x33c025802f03c2 0x44455402b8d76 0x2124030803c8023 0x1445680ab1146))) (q (q (w 0xb6019803d000e 0x149c7d38227092d 0xbe07c85ef07f6 0x1a5456984950779) (w 0x1dbc79b87dd05a6 0x146400980b7006e 0x3e40c38fe50262 0x21dc01680070022)) (q (w 0x306c2b5402d9156 0xc628181952236 0x140c018852d17b5 0xf2018c1952236) (w 0x42c588eb0056 0x10c09f40358006 0x5dc04d80a502be 0x39a4019803d06c6)))) (q (q (q (w 0xdbc01a81e320fe 0x401680cf0022 0x34021815e806b 0x5606780150136) (w 0xd447a816911cd 0x4008802d019e 0x56c25f81448023 0xf6470b8554805b)) (q (w 0x1ce4370870b19a2 0x44016889e806b 0x1cdc29086548077 0x5c407b853302ba) (w 0x5240ad893902de 0x56c25f800b1c82 0x398c35780b106de 0xb400880331a92))) (q (q (w 0x2a145bf400b8022 0x22840e588ad1776 0xc00880331cc6 0x224519402d8076) (w 0x228c001858f09fa 0x3524731803b005a 0x227a016c0110066 0x43c016400b8016)) (q (w 0x24e4061814e8077 0x229445388a90bbe 0xc0088e630162 0x2c01d88a30be2) (w 0x440198d49005a 0x229c0a588a88017 0x3044568003114a 0x62c00689dd0192))))) (q (q (q (q (w 0x2c4005806500be 0x2e00880331cc6 0xc731806f1b89 0x2e0058848801b) (w 0xdb423c80eb0019 0x29942938d7b1386 0x1ce445189ed0062 0x22a445685a51c82)) (q (w 0x1abc731800b10ee 0x32aa006c0110066 0x2c425880a708b6 0x36006889e805b) (w 0xb40628a1112fd 0xb6000855f0dde 0x65401680171141 0xcc0058877114a))) (q (q (w 0x36001800d0022 0xcc00687ab1145 0x104a006c89f0022 0x22bc4568e631422) (w 0x342f8855f08ce 0x22a200bc0010022 0xb600880331cc6 0x5e00b84a50019)) (q (w 0xc675989331141 0x2c00688af1146 0x2e0008011002e 0xdbc019802b113d) (w 0x4400580b10b16 0x28cc456400d8006 0x119c0198129161e 0x440168659001a)))) (q (q (q (w 0x92005c0030016 0xcc00688a30062 0x2e00580110d8a 0x1fa432f87a10271) (w 0x33b43e4891b0026 0x362c280f90326 0x229a008c00b1115 0xbc08384e3001a)) (q (w 0x16445288771b0e 0x1d2408588ad0306 0x2445080050022 0xc45480210066) (w 0xa2006c8ab0002 0x4e00288ad0046 0x5e00180a910fd 0x2fd43d2801d0199))) (q (q (w 0x141429484230c0e 0x179400ec5ff0312 0x144568013002e 0x840198011000e) (w 0x164558001001a 0x1445480451145 0x14451400d8016 0x3e00781008027)) (q (w 0x168c63e803710b9 0x6ac098812d17ea 0x3e44178091030a 0x17fc2f286ef00b2) (w 0x2c00f80070036 0x4c00788770002 0x14010800b0022 0x40198009001a))))))) (q (q (q (w 0x5dc00a40059156 0x78c73482e106c6 0x1e067804b0d76 0x162c0158135004d) (w 0x8400286bb000e 0x1600080030066 0x1401984670031 0x41423c8164800b)) (q (w 0x4400289f50d5e 0x20400240038006 0x7445640078022 0x8c42488a31142) (w 0x443c08eb90bba 0x6c0198003000a 0x398c06a80348007 0x2600280110066))) (q (w 0xe0038003113d 0x143a28a35020d 0x13f400880231092 0xc2338009115a) (w 0xe00388a30066 0x440018039115d 0x1000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3755,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u84 Z1039 84) u92 92),Z1958,Z2765⟩,⟨⟨(R u79 Z344 79),Z4058,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u84 Z1221 84),(R Z2167 u122 122),Z2907⟩,⟨(R Z534 u15 15),(R u85 Z1493 85),Z2343,Z3199⟩,⟨(R u79 Z776 79),Z1641,Z2487,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1082 21),(R u101 Z1997 101),Z2796⟩,⟨⟨(R Z429 u137 137),(R (R Z4104 u36 36) u100 100),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1274 121),Z2214,(R u121 Z2939 121)⟩,⟨(R u79 Z557 79),Z1518,(R Z2379 u78 78),Z3239⟩,⟨(R u79 Z812 79),(R (R Z1734 u33 33) u36 36),(R (R Z2566 u58 58) u178 178),Z3491⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3917,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1140 21),Z2057,Z2838⟩,⟨⟨Z469,Z4124,Z469,Z469⟩,(R (R Z1338 u92 92) u122 122),Z2268,(R u121 Z3041 121)⟩,⟨(R Z612 u92 92),Z1560,(R u79 Z2412 79),Z3295⟩,⟨(R u84 Z925 84),Z1809,(R (R Z2616 u59 59) u179 179),Z3547⟩⟩,⟨⟨⟨Z178,(R (R Z4038 u36 36) u100 100),Z178,Z178⟩,Z1190,(R u121 Z2102 121),Z2869⟩,⟨⟨Z501,Z4146,Z501,Z501⟩,(R Z1391 u92 92),(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨(R (R u14 Z693 14) u142 142),(R u79 Z1591 79),Z2437,Z3311⟩,⟨(R u84 Z970 84),(R u37 Z1907 37),Z2649,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1050 21),(R u37 Z1969 37),Z2769⟩,⟨⟨Z397,Z4064,Z397,Z397⟩,(R u84 Z1226 84),Z2181,Z2911⟩,⟨Z542,(R u14 Z1503 14),(R u14 Z2347 14),(R Z3206 u122 122)⟩,⟨(R u14 Z790 14),Z1648,(R u121 Z2516 121),Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),Z2011,(R Z2803 u117 117)⟩,⟨⟨(R u65 Z441 65),(R (R Z4110 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,Z2220,(R u121 Z2943 121)⟩,⟨Z576,Z1530,Z2383,Z3247⟩,⟨Z823,Z1757,Z2583,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3928 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R Z2062 u100 100),Z2842⟩,⟨⟨Z473,Z4130,Z473,Z473⟩,Z1352,(R Z2274 u100 100),(R Z3099 u122 122)⟩,⟨(R Z617 u92 92),(R Z1574 u15 15),Z2416,Z3299⟩,⟨Z929,(R (R Z1813 u97 97) u100 100),Z2630,Z3609⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4042,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1197,Z2135,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z508 u78 78),Z4152,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u21 Z1455 21),(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨(R u79 Z751 79),Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3316⟩,⟨Z982,(R u37 Z1913 37),Z2675,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R Z2777 u53 53)⟩,⟨⟨Z403,Z4070,Z403,Z403⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨Z546,(R u14 Z1510 14),Z2358,Z3211⟩,⟨Z794,(R Z1655 u92 92),Z2548,Z3425⟩⟩,⟨⟨⟨Z87,Z3907,Z87,Z87⟩,(R u85 Z1108 85),Z2025,Z2813⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2252,(R u121 Z3027 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1541,Z2390,Z3260⟩,⟨Z903,(R (R Z1762 u97 97) u100 100),(R Z2592 u122 122),Z3517⟩⟩,⟨⟨⟨Z139,Z3932,Z139,Z139⟩,(R u85 Z1159 85),(R u57 Z2070 57),Z2852⟩,⟨⟨(R u14 Z477 14),Z4134,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u79 Z660 79),(R u79 Z1582 79),(R u79 Z2421 79),Z3303⟩,⟨Z954,(R u37 Z1879 37),Z2641,Z3613⟩⟩,⟨⟨⟨Z285,Z4048,Z285,Z285⟩,(R u84 Z1213 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2888⟩,⟨⟨Z515,Z4164,Z515,Z515⟩,(R u21 Z1462 21),Z2332,Z3166⟩,⟨(R u79 Z757 79),Z1609,Z2478,Z3321⟩,⟨(R u84 Z1022 84),(R u101 Z1934 101),(R u84 Z2682 84),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1987 101),Z2792⟩,⟨⟨(R u1 Z408 1),Z4076,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1256 u17 17),Z2198,(R u121 Z2935 121)⟩,⟨(R u79 Z551 79),(R u14 Z1514 14),Z2369,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z808 79),Z1712,Z2560,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3911,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R Z2034 u36 36),Z2824⟩,⟨⟨Z462,Z4120,Z462,Z462⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2259,(R u121 Z3037 121)⟩,⟨Z598,Z1553,(R Z2406 u15 15),Z3291⟩,⟨(R u84 Z921 84),(R (R Z1786 u33 33) u36 36),Z2606,Z3524⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3938,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u85 Z1170 85),(R Z2086 u33 33),Z2859⟩,⟨⟨Z489,Z4140,Z489,Z489⟩,Z1384,(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨(R u14 Z683 14),Z1586,(R u79 Z2427 79),Z3307⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z1895 101),Z2645,Z3641⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4054,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1217,Z2156,Z2897⟩,⟨Z522,(R u85 Z1484 85),(R u14 Z2339 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z772 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2483,Z3326⟩,⟨(R u84 Z1031 84),(R u101 Z1938 101),(R u84 Z2691 84),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u84 Z1040 84) u92 92),(R u37 Z1959 37),Z2766⟩,⟨⟨(R u79 Z346 79),Z4061,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1222,(R Z2168 u122 122),Z2908⟩,⟨(R Z538 u15 15),Z1496,(R u14 Z2344 14),Z3200⟩,⟨Z777,Z1642,Z2488,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u101 Z1998 101),Z2797⟩,⟨⟨(R u65 Z434 65),(R (R Z4105 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1277 121),Z2217,(R u121 Z2940 121)⟩,⟨Z558,(R u14 Z1519 14),(R Z2380 u78 78),Z3242⟩,⟨(R u79 Z813 79),(R (R Z1735 u33 33) u36 36),(R (R Z2567 u58 58) u178 178),Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3923,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),(R Z2058 u100 100),Z2839⟩,⟨⟨(R u14 Z470 14),Z4125,(R u14 Z470 14),(R u14 Z470 14)⟩,(R Z1339 u122 122),(R Z2270 u100 100),Z3050⟩,⟨(R Z614 u92 92),Z1562,Z2413,Z3296⟩,⟨Z926,Z1810,(R (R Z2618 u59 59) u179 179),Z3557⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4039,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1191,(R u121 Z2106 121),Z2871⟩,⟨⟨Z505,Z4147,Z505,Z505⟩,(R Z1392 u92 92),(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨(R (R u14 Z694 14) u142 142),Z1592,Z2439,Z3312⟩,⟨(R u84 Z971 84),(R u37 Z1908 37),Z2652,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),Z2770⟩,⟨⟨Z400,(R (R Z4067 u36 36) u100 100),Z400,Z400⟩,(R u84 Z1227 84),Z2183,(R u57 Z2923 57)⟩,⟨(R u79 Z543 79),Z1504,(R u14 Z2348 14),(R Z3207 u122 122)⟩,⟨(R u14 Z791 14),Z1652,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),Z2019,Z2806⟩,⟨⟨(R u65 Z446 65),(R (R Z4111 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1293,Z2221,(R u121 Z2944 121)⟩,⟨(R (R Z587 u44 44) u140 140),Z1533,Z2385,Z3252⟩,⟨Z883,Z1758,(R Z2588 u122 122),Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3929,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u151 151),(R Z2063 u100 100),Z2849⟩,⟨⟨Z474,Z4131,Z474,Z474⟩,Z1353,(R Z2275 u100 100),(R (R Z3100 u92 92) u122 122)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1577 u15 15),(R u79 Z2417 79),Z3300⟩,⟨(R Z934 u81 81),(R (R Z1814 u97 97) u100 100),Z2632,Z3610⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,Z1202,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z510 u78 78),Z4153,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u21 Z1456 21),Z2325,(R u121 Z3150 121)⟩,⟨(R u79 Z752 79),(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3317⟩,⟨(R Z988 u81 81),(R u37 Z1915 37),(R u84 Z2677 84),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1983 u167 167),(R Z2778 u53 53)⟩,⟨⟨Z404,Z4071,Z404,Z404⟩,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨Z547,Z1511,Z2361,Z3226⟩,⟨Z795,Z1656,Z2551,Z3427⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,(R u85 Z1109 85),Z2026,Z2814⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2253,(R u121 Z3028 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1544,Z2394,Z3261⟩,⟨(R (R Z904 u17 17) u20 20),Z1765,(R Z2593 u122 122),Z3519⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R Z2854 u117 117)⟩,⟨⟨(R u14 Z478 14),Z4137,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3105⟩,⟨(R (R Z669 u69 69) u78 78),Z1583,(R u79 Z2424 79),Z3304⟩,⟨Z956,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2642,Z3632⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z4049,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u84 Z1214 84),Z2150,Z2889⟩,⟨⟨Z516,Z4165,Z516,Z516⟩,(R u85 Z1475 85),(R u14 Z2333 14),Z3178⟩,⟨(R u79 Z760 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2479,Z3322⟩,⟨(R u84 Z1025 84),(R u101 Z1935 101),Z2684,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1079 21),(R u101 Z1988 101),Z2793⟩,⟨⟨(R u1 Z414 1),Z4077,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1265 121),Z2201,(R u121 Z2936 121)⟩,⟨Z554,Z1515,Z2372,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z809 79),Z1729,(R (R Z2562 u58 58) u178 178),Z3449⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),Z2045,(R Z2829 u53 53)⟩,⟨⟨Z463,Z4121,Z463,Z463⟩,Z1331,Z2261,(R u121 Z3038 121)⟩,⟨Z604,Z1554,(R Z2408 u15 15),Z3292⟩,⟨(R u84 Z922 84),(R (R Z1787 u33 33) u36 36),Z2610,Z3525⟩⟩,⟨⟨⟨Z172,Z3939,Z172,Z172⟩,(R u85 Z1171 85),(R u121 Z2093 121),Z2860⟩,⟨⟨Z495,Z4141,Z495,Z495⟩,(R Z1388 u92 92),(R Z2299 u173 173),(R u57 Z3117 57)⟩,⟨(R u14 Z684 14),(R u79 Z1587 79),(R u79 Z2428 79),Z3308⟩,⟨(R u84 Z967 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2646,Z3642⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4055,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1218,Z2158,Z2900⟩,⟨Z528,(R u85 Z1487 85),Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z773 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2484,Z3327⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1939 101),(R Z2694 u100 100),Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3757,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u84 Z1041 84) u92 92),(R u37 Z1960 37),Z2767⟩,⟨⟨(R Z349 u69 69),Z4062,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1223,(R Z2169 u122 122),Z2909⟩,⟨(R u79 Z539 79),Z1500,(R u14 Z2345 14),Z3204⟩,⟨(R u14 Z788 14),Z1646,(R u57 Z2490 57),Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R Z2801 u117 117)⟩,⟨⟨(R u65 Z437 65),(R (R Z4106 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1280 121),Z2218,(R u121 Z2941 121)⟩,⟨Z565,(R u14 Z1520 14),(R Z2381 u78 78),Z3245⟩,⟨Z820,Z1755,Z2579,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3924,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R Z2059 u100 100),Z2840⟩,⟨⟨(R u14 Z471 14),Z4126,(R u14 Z471 14),(R u14 Z471 14)⟩,(R (R Z1340 u92 92) u122 122),(R Z2271 u100 100),Z3052⟩,⟨(R Z615 u92 92),Z1566,Z2414,Z3297⟩,⟨Z927,Z1811,(R (R Z2619 u59 59) u179 179),Z3560⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4040,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1192,(R Z2112 u97 97),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z506 u78 78),Z4150,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1393,(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R u79 Z1595 79),Z2444,Z3314⟩,⟨(R u84 Z972 84),(R u37 Z1910 37),Z2658,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3774,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1060 85),(R u37 Z1971 37),Z2771⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,Z1235,Z2185,(R u57 Z2924 57)⟩,⟨(R u79 Z544 79),(R u14 Z1506 14),(R u14 Z2349 14),(R Z3209 u122 122)⟩,⟨(R u14 Z792 14),(R Z1653 u92 92),Z2541,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),Z2020,Z2811⟩,⟨⟨(R u65 Z447 65),(R (R Z4112 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1296,Z2222,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1537,Z2387,Z3258⟩,⟨Z900,(R (R Z1760 u97 97) u100 100),(R Z2589 u122 122),Z3503⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2064,Z2850⟩,⟨⟨Z475,Z4132,Z475,Z475⟩,Z1358,Z2276,(R (R Z3101 u92 92) u122 122)⟩,⟨(R u79 Z656 79),(R Z1579 u15 15),(R u79 Z2418 79),Z3301⟩,⟨Z936,(R u37 Z1873 37),Z2636,Z3611⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4046,(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1203 u20 20),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2886⟩,⟨⟨(R Z511 u78 78),Z4162,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u21 Z1458 21),Z2329,(R Z3155 u117 117)⟩,⟨(R u79 Z753 79),(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3318⟩,⟨(R u84 Z1016 84),(R u101 Z1932 101),Z2678,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u101 Z1985 101),Z2790⟩,⟨⟨Z405,Z4072,Z405,Z405⟩,(R u57 Z1248 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨Z548,(R u14 Z1512 14),Z2366,Z3227⟩,⟨Z796,(R Z1657 u92 92),Z2553,Z3428⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3909,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),Z2031,Z2815⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,(R u121 Z3029 121)⟩,⟨Z592,(R Z1547 u78 78),Z2399,Z3262⟩,⟨(R (R Z906 u17 17) u20 20),Z1782,Z2594,Z3521⟩⟩,⟨⟨⟨Z146,Z3936,Z146,Z146⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R Z2855 u117 117)⟩,⟨⟨Z479,Z4138,Z479,Z479⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R u57 Z3106 57)⟩,⟨(R u14 Z674 14),Z1584,Z2425,Z3305⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1889 101),Z2643,Z3635⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4050,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u84 Z1215 84),Z2152,Z2894⟩,⟨⟨Z520,Z4166,Z520,Z520⟩,(R u85 Z1481 85),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z767 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2480,Z3323⟩,⟨(R u84 Z1027 84),(R u101 Z1936 101),(R u84 Z2686 84),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u101 Z1995 101),Z2794⟩,⟨⟨(R u1 Z420 1),Z4078,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1268 121),Z2203,(R u121 Z2937 121)⟩,⟨(R u79 Z555 79),(R u14 Z1516 14),(R Z2377 u78 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z810 79),Z1730,(R (R Z2563 u58 58) u178 178),Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3915,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),Z2046,(R Z2832 u53 53)⟩,⟨⟨(R u14 Z465 14),Z4122,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z1336 u92 92) u122 122),Z2262,(R u121 Z3039 121)⟩,⟨Z606,Z1557,Z2409,Z3293⟩,⟨(R u84 Z923 84),(R (R Z1788 u33 33) u36 36),Z2613,Z3545⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4034,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1180,(R u121 Z2096 121),Z2862⟩,⟨⟨Z499,Z4144,Z499,Z499⟩,(R Z1389 u92 92),(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨(R u14 Z687 14),Z1588,Z2429,Z3309⟩,⟨(R u84 Z968 84),Z1905,Z2647,Z3644⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4056,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u84 Z1219 84),(R Z2164 u122 122),Z2901⟩,⟨Z532,(R u85 Z1488 85),Z2341,Z3188⟩,⟨(R u79 Z774 79),Z1635,Z2485,Z3328⟩,⟨(R (R u84 Z1037 84) u92 92),(R u101 Z1940 101),Z2753,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u37 Z1961 37),Z2768⟩,⟨⟨Z372,Z4063,Z372,Z372⟩,(R u84 Z1225 84),Z2170,Z2910⟩,⟨Z541,Z1501,Z2346,(R Z3205 u122 122)⟩,⟨(R u14 Z789 14),Z1647,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3872,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),Z2009,(R Z2802 u117 117)⟩,⟨⟨(R u65 Z440 65),(R (R Z4107 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1282 u81 81),Z2219,(R u121 Z2942 121)⟩,⟨Z566,Z1527,Z2382,Z3246⟩,⟨Z822,Z1756,Z2580,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3925,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),(R Z2060 u100 100),Z2841⟩,⟨⟨(R u14 Z472 14),Z4129,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1341,(R Z2273 u100 100),Z3095⟩,⟨(R Z616 u92 92),Z1571,(R u79 Z2415 79),Z3298⟩,⟨Z928,(R (R Z1812 u97 97) u100 100),Z2626,Z3608⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4041,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1196,Z2117,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z507 u78 78),Z4151,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u21 Z1449 21),(R u101 Z2317 101),(R u121 Z3143 121)⟩,⟨(R (R u14 Z697 14) u142 142),(R u79 Z1596 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3315⟩,⟨Z980,(R u37 Z1911 37),Z2674,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,(R u85 Z1062 85),(R u37 Z1972 37),(R Z2776 u53 53)⟩,⟨⟨Z402,Z4069,Z402,Z402⟩,(R u57 Z1239 57),Z2188,(R u57 Z2925 57)⟩,⟨(R u79 Z545 79),Z1507,Z2356,(R Z3210 u122 122)⟩,⟨(R u14 Z793 14),(R Z1654 u92 92),Z2547,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3906 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),Z2021,Z2812⟩,⟨⟨(R u65 Z449 65),(R (R Z4113 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1305,Z2250,(R u121 Z3026 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1539,Z2388,Z3259⟩,⟨Z901,(R (R Z1761 u97 97) u100 100),(R Z2591 u122 122),Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),Z2851⟩,⟨⟨(R u14 Z476 14),Z4133,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R (R Z3102 u92 92) u122 122)⟩,⟨(R u79 Z657 79),Z1580,Z2420,Z3302⟩,⟨Z953,(R u37 Z1875 37),Z2639,Z3612⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4047,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1205 u20 20),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2887⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,(R u21 Z1461 21),Z2330,Z3158⟩,⟨(R u79 Z756 79),Z1606,Z2468,Z3319⟩,⟨(R u84 Z1018 84),(R u101 Z1933 101),(R u84 Z2680 84),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u101 Z1986 101),Z2791⟩,⟨⟨Z406,Z4075,Z406,Z406⟩,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z550 79),Z1513,Z2367,Z3231⟩,⟨Z797,(R Z1658 u92 92),Z2557,Z3430⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3910,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R Z2033 u36 36),Z2823⟩,⟨⟨(R u14 Z460 14),Z4117,(R u14 Z460 14),(R u14 Z460 14)⟩,(R (R Z1313 u58 58) u154 154),Z2256,(R u121 Z3036 121)⟩,⟨Z595,(R Z1550 u78 78),(R Z2404 u15 15),Z3263⟩,⟨(R u84 Z920 84),Z1785,Z2600,Z3522⟩⟩,⟨⟨⟨Z152,Z3937,Z152,Z152⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R Z2856 u117 117)⟩,⟨⟨Z488,Z4139,Z488,Z488⟩,Z1381,(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨(R u14 Z681 14),(R u79 Z1585 79),(R u79 Z2426 79),Z3306⟩,⟨(R (R Z958 u17 17) u20 20),(R u101 Z1891 101),Z2644,Z3639⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u15 15),(R (R Z4053 u36 36) u100 100),(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1216,Z2154,Z2896⟩,⟨⟨Z521,Z4167,Z521,Z521⟩,(R u85 Z1482 85),(R u14 Z2336 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z771 79),(R (R Z1630 u64 64) u160 160),Z2482,Z3325⟩,⟨(R u84 Z1028 84),(R u101 Z1937 101),(R u84 Z2688 84),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R u101 Z1996 101),Z2795⟩,⟨⟨(R u1 Z421 1),(R (R Z4103 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1271 121),Z2205,(R u121 Z2938 121)⟩,⟨(R u79 Z556 79),(R u14 Z1517 14),(R Z2378 u78 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z811 79),Z1732,(R (R Z2565 u58 58) u178 178),Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),Z2051,Z2837⟩,⟨⟨(R u14 Z466 14),Z4123,(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R Z1337 u92 92) u122 122),Z2265,(R u121 Z3040 121)⟩,⟨Z609,Z1558,Z2411,Z3294⟩,⟨(R u84 Z924 84),Z1808,(R (R Z2615 u59 59) u179 179),Z3546⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4035,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1182,(R u121 Z2100 121),Z2863⟩,⟨⟨Z500,Z4145,Z500,Z500⟩,(R Z1390 u92 92),(R u101 Z2310 101),(R Z3129 u53 53)⟩,⟨(R (R u14 Z692 14) u142 142),(R u79 Z1589 79),Z2435,Z3310⟩,⟨(R u84 Z969 84),(R u37 Z1906 37),Z2648,Z3645⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4057,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u84 Z1220 84),(R Z2166 u122 122),Z2906⟩,⟨(R Z533 u15 15),(R u85 Z1490 85),(R u14 Z2342 14),Z3193⟩,⟨(R u79 Z775 79),Z1636,Z2486,Z3351⟩,⟨(R u84 Z1038 84),Z1957,Z2764,Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
