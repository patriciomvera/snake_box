import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2719862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 57349) (lf 57349)) (node (lf 876591) (lf 125359358771296) (lf 876591) (lf 876591)) (lf 1794243) (lf 495453140528414758)) (node (node (lf 110512261111943) (lf 3178845) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607889) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 46732801187861) (lf 15033171998) (lf 46732801187861) (lf 46732801187861)) (lf 11658617006051033448476) (lf 123709622509769) (lf 811059)) (node (node (lf 52229017165839) (lf 1925302) (lf 52229017165839) (lf 52229017165839)) (lf 125908377182341) (lf 105785658228184424664186958) (lf 1153060609606975724))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 7315234853) (lf 16108052592) (lf 7315234853) (lf 7315234853)) (lf 13758931085) (lf 66528037642343)) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988906012692) (lf 5839151123) (lf 69826572574767)) (node (node (lf 5838725143) (lf 14362632278) (lf 5838725143) (lf 5838725143)) (lf 69823216607263) (lf 6376087635) (lf 1859763)) (node (node (lf 6509830161) (lf 16644571256) (lf 6509830161) (lf 6509830161)) (lf 98531217785703672605851654) (lf 1843297) (lf 141304358756543))) (node (node (node (lf 7231862348606289805445) (lf 3309873) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 14027448463) (lf 128108608430249)) (node (node (lf 2951695233922430500872) (lf 123154966773776) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12953493673) (lf 50583239688212) (lf 140203773255855)) (node (node (lf 2147647496) (lf 14362673238) (lf 2147647496) (lf 2147647496)) (lf 17248559293) (lf 68725987057749) (lf 16712130743)) (node (node (lf 55528894275589) (lf 16912449603) (lf 55528894275589) (lf 55528894275589)) (lf 44535120453641) (lf 1013431976446263456) (lf 141304358772929))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 53331750395921) (lf 1925347)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (lf 12685107379) (lf 51682885550102) (lf 141303419363561)) (node (node (lf 51131384569877) (lf 123157382692916) (lf 51131384569877) (lf 51131384569877)) (lf 55531042054213) (lf 53332690034775) (lf 17114833147)) (node (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (lf 8560226109437932765320) (lf 468429893160960036) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1417379) (lf 131956428636256) (lf 1417379) (lf 1417379)) (lf 6241787981) (lf 131407143526599)) (node (node (lf 110512261177481) (lf 3211615) (lf 110512261177481) (lf 110512261177481)) (lf 12282405043) (lf 123709085524113) (lf 139104127590573)) (node (node (lf 117110136283283) (lf 16643981342) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021045) (lf 136903762026697) (lf 2056437)) (node (node (lf 3468132018089646800910) (lf 17047142526) (lf 3468132018089646800910) (lf 3468132018089646800910)) (lf 8412670172895966150788) (lf 123710025195735) (lf 1139548161054703804))) (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (node (lf 15906250925) (lf 138554572243056) (lf 15906250925) (lf 15906250925)) (lf 5436465223) (lf 62129454227529)) (node (node (lf 9961593105864873607183) (lf 3219847) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 12148056213) (lf 14295916691) (lf 110620845065368920025317422)) (node (node (lf 10256777031044682629126) (lf 1925283) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 140200686117051) (lf 16846151899) (lf 16712114405)) (node (node (lf 123708011454621) (lf 14227767363) (lf 123708011454621) (lf 123708011454621)) (lf 113812943986823) (lf 53332555735073) (lf 9445881521099734106302))) (node (node (node (lf 2617319431) (lf 3309885) (lf 2617319431) (lf 2617319431)) (lf 4058562945784431820814) (lf 14966972559) (lf 136904835899561)) (node (node (lf 7674638256168252850316) (lf 138548129792016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 136351657132200) (lf 1098997070630109380) (lf 9372026984762365821102)) (node (node (lf 10404369013426366930962) (lf 1376363) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9445602264933595480224) (lf 68725987057693) (lf 16577781975)) (node (node (lf 125905692598437) (lf 116561655005256) (lf 125905692598437) (lf 125905692598437)) (lf 468418346611163144) (lf 1153045214162190496) (lf 141304224686305))) (node (node (node (lf 13355901063) (lf 3162443) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 62128917192721) (lf 62129722662989)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 16845889723) (lf 118211661586583) (lf 132507057660081)) (node (node (lf 103914654638235) (lf 138550545711156) (lf 103914654638235) (lf 103914654638235)) (lf 55531042021381) (lf 69825498701911) (lf 17114816699)) (node (node (lf 127005875364007) (lf 136353669906516) (lf 127005875364007) (lf 127005875364007)) (lf 647245) (lf 130307766132933) (lf 3326211)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 1532079) (lf 131956697071716) (lf 1532079) (lf 1532079)) (lf 5167947789) (lf 8781695141208057757862)) (node (node (lf 900812294115631236) (lf 3162467) (lf 900812294115631236) (lf 900812294115631236)) (lf 12282388627) (lf 8855378520966094717072) (lf 8855504637150434525356)) (node (node (lf 810733704834072708) (lf 1376419) (lf 810733704834072708) (lf 810733704834072708)) (lf 139101174472877) (lf 1117012018962530504) (lf 2056439)) (node (node (lf 2214846493) (lf 14228652116) (lf 2214846493) (lf 2214846493)) (lf 43435608825863) (lf 140202833862863) (lf 69827243532351))) (node (node (node (lf 11074084997) (lf 3244331) (lf 11074084997) (lf 11074084997)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 113261375774854) (lf 11275468816) (lf 113261375774854) (lf 113261375774854)) (lf 12819292311) (lf 8043744303020015894674) (lf 132507192058063)) (node (node (lf 117657878806662) (lf 17046986878) (lf 117657878806662) (lf 117657878806662)) (lf 140200551866551) (lf 1126021967331868826) (lf 16980549813)) (node (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (lf 127008023109831) (lf 53332622835744) (lf 9408965512754617893054))) (node (node (node (lf 2617434119) (lf 3309887) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 53331750412361) (lf 9150666052579047833768)) (node (node (lf 5570207763) (lf 11275567132) (lf 5570207763) (lf 5570207763)) (lf 4228358203) (lf 1098995421161226388) (lf 62129856946225)) (node (node (lf 120409073868947) (lf 16912810108) (lf 120409073868947) (lf 120409073868947)) (lf 811075) (lf 68725718491165) (lf 2039929)) (node (node (lf 125906229436549) (lf 126457259802696) (lf 125906229436549) (lf 125906229436549)) (lf 119311039013063) (lf 15504023779) (lf 141303419248833))) (node (node (node (lf 1140924423) (lf 3293515) (lf 1140924423) (lf 1140924423)) (lf 106114751766697) (lf 123709085573321) (lf 68726792429645)) (node (node (lf 46732801122323) (lf 1335326) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 8191327264458147414166) (lf 8892402629997261095088)) (node (node (lf 846764701413228692) (lf 1597622) (lf 846764701413228692) (lf 846764701413228692)) (lf 117111747322053) (lf 69825498701855) (lf 68727732019293)) (node (node (lf 11342766245) (lf 125358687682646) (lf 11342766245) (lf 11342766245)) (lf 12175328519692063703106) (lf 8707908163813707907236) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 14027432133) (lf 1908841)) (node (node (lf 86321394720901) (lf 3309933) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834789) (lf 5839167571) (lf 69826572574823)) (node (node (lf 1237015) (lf 1572899) (lf 1237015) (lf 1237015)) (lf 139100905906333) (lf 6376104027) (lf 2056419)) (node (node (lf 53328528793617) (lf 15436611686) (lf 53328528793617) (lf 53328528793617)) (lf 56630687948871) (lf 1144037465621479638) (lf 69827176415294))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 4058707078566841466894) (lf 132506789404873)) (node (node (lf 26940249612297) (lf 13087408144) (lf 26940249612297) (lf 26940249612297)) (lf 12282405033) (lf 51132995510293) (lf 132507191861423)) (node (node (lf 2214764553) (lf 1376323) (lf 2214764553) (lf 2214764553)) (lf 1144019321196298414) (lf 68725718605909) (lf 9298276040562678857908)) (node (node (lf 1466531) (lf 15436636262) (lf 1466531) (lf 1466531)) (lf 8486466157489704943750) (lf 141302345490593) (lf 141304359002305))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 62127843434513) (lf 876643)) (node (node (lf 3025491222364862709779) (lf 10469531676) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228341787) (lf 52232641372183) (lf 508967238012370992)) (node (node (lf 33537319477275) (lf 13087703092) (lf 33537319477275) (lf 33537319477275)) (lf 1859779) (lf 105181121531399715726917660) (lf 8389615707)) (node (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (lf 128107668906181) (lf 55531981545509) (lf 3162371))) (node (node (node (lf 4899020805) (lf 3342673) (lf 4899020805) (lf 4899020805)) (lf 132504104607917) (lf 123709085573265) (lf 110016824868412175078228012)) (node (node (lf 3556941829) (lf 1572894) (lf 3556941829) (lf 3556941829)) (lf 33538661785629) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 34636831121435) (lf 15033876576) (lf 34636831121435) (lf 34636831121435)) (lf 117111478853765) (lf 69825364418639) (lf 68727664902204)) (node (node (lf 385069) (lf 131955757547606) (lf 385069) (lf 385069)) (lf 1925325) (lf 1892455) (lf 3293453))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 155653) (lf 155653)) (node (lf 876603) (lf 126458870415456) (lf 876603) (lf 876603)) (lf 1053962173398220994) (lf 468430992672604198)) (node (node (lf 92918464454789) (lf 3244381) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 123709085556881) (lf 139104396091565)) (node (node (lf 46732801122309) (lf 15301640222) (lf 46732801122309) (lf 46732801122309)) (lf 11658900734477227884572) (lf 136904298930391) (lf 679987)) (node (node (lf 52231030448159) (lf 16107618416) (lf 52231030448159) (lf 52231030448159)) (lf 8412670172896167502018) (lf 105784551419033653416149022) (lf 9445872513900345131196))) (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (node (lf 7315365933) (lf 16912449643) (lf 7315365933) (lf 7315365933)) (lf 15906480269) (lf 62129454243913)) (node (node (lf 918828892453732493) (lf 3342703) (lf 918828892453732493) (lf 918828892453732493)) (lf 29140413874196) (lf 102157552558725185994768402) (lf 69826438291535)) (node (node (lf 5838659591) (lf 15033720928) (lf 5838659591) (lf 5838659591)) (lf 1432179320012783646) (lf 6376087579) (lf 1728691)) (node (node (lf 10625756950164884652048) (lf 16913006716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 98531217821735768159698950) (lf 53332690051153) (lf 140204578824383))) (node (node (node (lf 1105927) (lf 3326257) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 14966972615) (lf 132506789388489)) (node (node (lf 6493974569610265067656) (lf 126453501706256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711688361) (lf 119311307530389) (lf 9372026984762366017742)) (node (node (lf 1269787) (lf 15033761888) (lf 1269787) (lf 1269787)) (lf 106115557105825) (lf 53332555767837) (lf 17114783975)) (node (node (lf 10773132750418740527108) (lf 16913031292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 44535120437257) (lf 1153045214564909216) (lf 141304224751857))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 62128917192777) (lf 2056427)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 12685107355) (lf 122610110881991) (lf 132507191877809)) (node (node (lf 3394345040695296950284) (lf 125356405981236) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 46734143692805) (lf 69825498701915) (lf 16980599003)) (node (node (lf 127005875314855) (lf 14227955796) (lf 127005875314855) (lf 127005875314855)) (lf 8560262138234951729288) (lf 486445941139210276) (lf 3260675)))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 1532077) (lf 138553498501216) (lf 1532077) (lf 1532077)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 756683911430455428) (lf 3293535) (lf 756683911430455428) (lf 756683911430455428)) (lf 12550840499) (lf 132505178546321) (lf 130307497500845)) (node (node (lf 117108525670533) (lf 16912449566) (lf 117108525670533) (lf 117108525670533)) (lf 139100906021021) (lf 136904298930377) (lf 2007267)) (node (node (lf 3468267126628559273998) (lf 1572931) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 1630279) (lf 140202833862875) (lf 1153060609204256956))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 12684992677) (lf 139654083887216) (lf 12684992677) (lf 12684992677)) (lf 6376005711) (lf 66527500738633)) (node (node (lf 113809185431687) (lf 85771570872336) (lf 113809185431687) (lf 113809185431687)) (lf 103915996881045) (lf 14698602707) (lf 110621361578709332567638062)) (node (node (lf 118209782145171) (lf 16107462768) (lf 118209782145171) (lf 118209782145171)) (lf 106115691372719) (lf 14967070875) (lf 16712114389)) (node (node (lf 123708011454609) (lf 14228676692) (lf 123708011454609) (lf 123708011454609)) (lf 127008023060679) (lf 53332622934096) (lf 9445881521099733975230))) (node (node (node (lf 4764803079) (lf 3326269) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 16040714383) (lf 128108474212521)) (node (node (lf 7674638256168252850312) (lf 139647641436176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136352328237224) (lf 972894631594852500) (lf 9372022478413690945710)) (node (node (lf 102814874558611) (lf 1925288) (lf 102814874558611) (lf 102814874558611)) (lf 565315) (lf 68725718556749) (lf 16577781943)) (node (node (lf 125906229469349) (lf 117661166649416) (lf 125906229469349) (lf 125906229469349)) (lf 468418346611146760) (lf 1859683) (lf 141304224686273))) (node (node (node (lf 13356032135) (lf 3195211) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 101553310987325458780586000) (lf 62129722662957)) (node (node (lf 1946329107) (lf 136349911810076) (lf 1946329107) (lf 1946329107)) (lf 12550824091) (lf 122609976533143) (lf 141303419314353)) (node (node (lf 103914654638229) (lf 139650057355316) (lf 103914654638229) (lf 103914654638229)) (lf 97926090784102505085681668) (lf 53332690001951) (lf 16846119099)) (node (node (lf 127005875298439) (lf 138552693194836) (lf 127005875298439) (lf 127005875298439)) (lf 745549) (lf 130307497435301) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 1532067) (lf 138553766936676) (lf 1532067) (lf 1532067)) (lf 7315628109) (lf 9076843046387410583718)) (node (node (lf 9887652997286160605188) (lf 3342691) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12550824083) (lf 8855446076609906933904) (lf 9298240007368015970476)) (node (node (lf 954862087519248530) (lf 12080930868) (lf 954862087519248530) (lf 954862087519248530)) (lf 139101174472861) (lf 1117015867454570696) (lf 2023651)) (node (node (lf 53328528793629) (lf 14362869846) (lf 53328528793629) (lf 53328528793629)) (lf 56630687899719) (lf 140202699612375) (lf 69826438225983))) (node (node (node (lf 13221568645) (lf 3260715) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 5302181903) (lf 128108608659657)) (node (node (lf 44531361898505) (lf 98965710602256) (lf 44531361898505) (lf 44531361898505)) (lf 12282290327) (lf 1744981) (lf 132507192058031)) (node (node (lf 2214780949) (lf 12080971828) (lf 2214780949) (lf 2214780949)) (lf 140200551833775) (lf 53332555817045) (lf 16443547861)) (node (node (lf 811043) (lf 15033983072) (lf 811043) (lf 811043)) (lf 127008023044231) (lf 53332488618016) (lf 141304359002361))) (node (node (node (lf 4764917767) (lf 3326271) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 62127843434569) (lf 9150666052578913616040)) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (lf 4094124083) (lf 1098997070629994644) (lf 62129722499121)) (node (node (lf 102265051635858) (lf 17047027838) (lf 102265051635858) (lf 102265051635858)) (lf 1614019) (lf 105181121531399715726983244) (lf 9445854497302812360920)) (node (node (lf 6641602578041397330052) (lf 13422649416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128107132035271) (lf 8634112179769926238370) (lf 9482770506747171700928))) (node (node (node (lf 40133315338247) (lf 3342667) (lf 40133315338247) (lf 40133315338247)) (lf 97318390276241) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 1946329093) (lf 1376286) (lf 1946329093) (lf 1946329093)) (lf 33539064504349) (lf 9076798002144061571222) (lf 9445818464107209818288)) (node (node (lf 846764701413228684) (lf 13423263816) (lf 846764701413228684) (lf 846764701413228684)) (lf 125907840344261) (lf 69825364451415) (lf 68727731888189)) (node (node (lf 11342766217) (lf 126458199326806) (lf 11342766217) (lf 11342766217)) (lf 1695949) (lf 9003056068993060733092) (lf 3293449)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 4094042157) (lf 138553901154406) (lf 4094042157) (lf 4094042157)) (lf 15906513101) (lf 62129454243941)) (node (node (lf 95118293082253) (lf 3342701) (lf 95118293082253) (lf 95118293082253)) (lf 29140480991253) (lf 6107603027) (lf 62129856897103)) (node (node (lf 2080563219) (lf 1573027) (lf 2080563219) (lf 2080563219)) (lf 7084401006900703232156) (lf 6241869907) (lf 2056403)) (node (node (lf 2214830097) (lf 1572971) (lf 2214830097) (lf 2214830097)) (lf 56630687883271) (lf 1144037465621479630) (lf 69826371108926))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 14027448519) (lf 132506789404841)) (node (node (lf 44533509398537) (lf 109960827043856) (lf 44533509398537) (lf 44533509398537)) (lf 12953510057) (lf 50583239802948) (lf 140203773452495)) (node (node (lf 2147663892) (lf 1597608) (lf 2147663892) (lf 2147663892)) (lf 12953575585) (lf 51133398294557) (lf 17114800375)) (node (node (lf 1859747) (lf 16107044931) (lf 1859747) (lf 1859747)) (lf 1646665) (lf 141302345441489) (lf 141304358969569))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 53331750395977) (lf 1007723)) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (lf 8254906427) (lf 51682885648454) (lf 508966138500743216)) (node (node (lf 51129505521685) (lf 109963242962996) (lf 51129505521685) (lf 51129505521685)) (lf 1613893) (lf 105181121517887267174711324) (lf 8389615675)) (node (node (lf 1324083581831888902) (lf 117661971955796) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 119310502109321) (lf 59930162274341) (lf 3187075))) (node (node (node (lf 4899086345) (lf 3162451) (lf 4899086345) (lf 4899086345)) (lf 106114751733905) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 5704425477) (lf 13422362654) (lf 5704425477) (lf 5704425477)) (lf 68723570810925) (lf 123709622509781) (lf 1007699)) (node (node (lf 34636831121431) (lf 15302312036) (lf 34636831121431) (lf 34636831121431)) (lf 125907571875973) (lf 52232641437727) (lf 68727664771132)) (node (node (lf 483373) (lf 136353804124246) (lf 483373) (lf 483373)) (lf 1695939) (lf 61029942616135) (lf 3162383))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 155655) (lf 155655)) (node (lf 10994736881380318609442) (lf 15033262176) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1679437) (lf 495453140528185382)) (node (node (lf 110510650499205) (lf 3277149) (lf 110510650499205) (lf 110510650499205)) (lf 3959857203) (lf 132505178579089) (lf 132507057627309)) (node (node (lf 83418980840616371454885892) (lf 15435874334) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106115557187741) (lf 123709622493385) (lf 67076786634802)) (node (node (lf 52231030431767) (lf 16644489336) (lf 52231030431767) (lf 52231030431767)) (lf 7822338331541218279556) (lf 105785658228184424664121374) (lf 1153060609606975676))) (node (node (node (lf 4630585349) (lf 3227943) (lf 4630585349) (lf 4630585349)) (node (lf 11879686309) (lf 17046683755) (lf 11879686309) (lf 11879686309)) (lf 1062963875027648652) (lf 66527500755017)) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (lf 32988905898004) (lf 14430150867) (lf 69826438291503)) (node (node (lf 47830836371475) (lf 15302156388) (lf 47830836371475) (lf 47830836371475)) (lf 1432213954964701230) (lf 6107586587) (lf 9224480056518695862450)) (node (node (lf 106113677893777) (lf 17047224446) (lf 106113677893777) (lf 106113677893777)) (lf 118211393167559) (lf 53332690051105) (lf 140203773386943))) (node (node (node (lf 1006706695) (lf 3178813) (lf 1006706695) (lf 1006706695)) (lf 4228243471) (lf 16040714439) (lf 132506789388457)) (node (node (lf 7674566190327676371080) (lf 15771762704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105565331554472) (lf 119311307415701) (lf 9372026984762366017710)) (node (node (lf 10404368998033204142098) (lf 15302197348) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953460897) (lf 68725987057741) (lf 17114783959)) (node (node (lf 10773348923200854310916) (lf 17046683715) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 468418346611163204) (lf 1153045214564843680) (lf 141304224751841))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (lf 1369121227842879504) (lf 53331750363153) (lf 1941613)) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (lf 16845873339) (lf 122610110881943) (lf 132507057856721)) (node (node (lf 3394471141484863324172) (lf 126455917625396) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 55530236715013) (lf 53332690034719) (lf 16980598971)) (node (node (lf 127004935774343) (lf 15772319828) (lf 127004935774343) (lf 127004935774343)) (lf 8560262142083443769480) (lf 130307497681061) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1204357) (lf 1204357)) (node (lf 1925293) (lf 139653010145376) (lf 1925293) (lf 1925293)) (lf 6241755205) (lf 9076870068535266394310)) (node (node (lf 900812293645844612) (lf 3318163) (lf 900812293645844612) (lf 900812293645844612)) (lf 12148170899) (lf 132506252353681) (lf 9298240007368016167116)) (node (node (lf 117110136348821) (lf 17046683678) (lf 117110136348821) (lf 117110136348821)) (lf 139101174472885) (lf 9150593986187843240136) (lf 2007251)) (node (node (lf 3468267126078467915790) (lf 1597632) (lf 3468267126078467915790) (lf 3468267126078467915790)) (lf 47834058006599) (lf 123710025162959) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3162411) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 138555109113976) (lf 11611185293) (lf 11611185293)) (lf 7449747535) (lf 66528037642313)) (node (node (lf 113259362508934) (lf 9663922192) (lf 113259362508934) (lf 113259362508934)) (lf 12819292339) (lf 14430134419) (lf 110621361574202983892762670)) (node (node (lf 118209782145159) (lf 16644333688) (lf 118209782145159) (lf 118209782145159)) (lf 140200686117047) (lf 14698569883) (lf 16980549861)) (node (node (lf 105563922071696) (lf 14362001475) (lf 105563922071696) (lf 105563922071696)) (lf 118210990497927) (lf 436900847076114464) (lf 9445881521099197104318))) (node (node (node (lf 1543626759) (lf 3211583) (lf 1543626759) (lf 1543626759)) (lf 12819243183) (lf 8781650092566125265038) (lf 132506789159081)) (node (node (lf 7674638256168252833928) (lf 10469228572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136352328220840) (lf 1098997070630109332) (lf 1974385)) (node (node (lf 120407060603027) (lf 16107503728) (lf 120407060603027) (lf 120407060603027)) (lf 581699) (lf 51132995575837) (lf 16577650871)) (node (node (lf 125905424130181) (lf 123158724870216) (lf 125905424130181) (lf 125905424130181)) (lf 114912455614661) (lf 6913040483) (lf 141304224555201))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 3556941843) (lf 138548935098396) (lf 3556941843) (lf 3556941843)) (lf 16845856923) (lf 135804653068439) (lf 9445818464107210014928)) (node (node (lf 6936696433977169445004) (lf 1573046) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 97926681079912863791333380) (lf 69825498701903) (lf 9372081034554964132026)) (node (node (lf 6715398561535624495238) (lf 139652204838996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 647235) (lf 9003074085041039229124) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3293473) (lf 1335431) (lf 1335431)) (node (lf 1053944579064430754) (lf 139653278580836) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 6241755149) (lf 9076870068535266164902)) (node (node (lf 9887797121270329483268) (lf 3178861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6863008549520194945170) (lf 8855446076609772716176) (lf 9298226494919463764140)) (node (node (lf 954862087049461892) (lf 1490979) (lf 954862087049461892) (lf 954862087049461892)) (lf 139100905971885) (lf 1117015867454554312) (lf 2023635)) (node (node (lf 2214846481) (lf 15033958496) (lf 2214846481) (lf 2214846481)) (lf 47833655336967) (lf 140202699579599) (lf 69827176546398))) (node (node (node (lf 10000375941) (lf 3309867) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 7449862223) (lf 128108608659625)) (node (node (lf 26939175837705) (lf 12214992912) (lf 26939175837705) (lf 26939175837705)) (lf 9076653868811560468630) (lf 51132995624981) (lf 140203907735759)) (node (node (lf 1543675913) (lf 1491112) (lf 1543675913) (lf 1543675913)) (lf 864796144299327662) (lf 68725987057755) (lf 16443547829)) (node (node (lf 1351843) (lf 15301640259) (lf 1351843) (lf 1351843)) (lf 7896134315035445444742) (lf 123710025179345) (lf 141304359002353))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 62128917192783) (lf 893035)) (node (node (lf 3422740499) (lf 12215091228) (lf 3422740499) (lf 3422740499)) (lf 4094124059) (lf 1761367) (lf 508967238281003088)) (node (node (lf 119859250946194) (lf 12215287860) (lf 119859250946194) (lf 119859250946194)) (lf 1630403) (lf 105180088500219139439820828) (lf 2056315)) (node (node (lf 8412526040113757855906) (lf 131954818023496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 114912455614601) (lf 1876069) (lf 9482770504547611443392))) (node (node (node (lf 4899020807) (lf 3178833) (lf 4899020807) (lf 4899020807)) (lf 132503030833321) (lf 114912858284177) (lf 110016382146554406048989228)) (node (node (lf 3557007381) (lf 12080021534) (lf 3557007381) (lf 3557007381)) (lf 68723570860085) (lf 9076770979996205891734) (lf 9445818464106941382832)) (node (node (lf 846763051944411276) (lf 14228570196) (lf 846763051944411276) (lf 846763051944411276)) (lf 112713432342661) (lf 52232909938719) (lf 68726792364093)) (node (node (lf 11342749833) (lf 14362173526) (lf 11342749833) (lf 11342749833)) (lf 1679555) (lf 9003074083391570215076) (lf 3326217)))) (node (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315267629) (lf 139653412798566) (lf 7315267629) (lf 7315267629)) (lf 14027432077) (lf 66527500755045)) (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 5704933395) (lf 62129856897071)) (node (node (lf 5838659603) (lf 1597603) (lf 5838659603) (lf 5838659603)) (lf 1564735) (lf 8255152219) (lf 2056371)) (node (node (lf 6509830173) (lf 1925312) (lf 6509830173) (lf 6509830173)) (lf 98531217821735768226848834) (lf 1144037465621446862) (lf 141304358887647))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (lf 3288719375) (lf 14966989007) (lf 136904835915977)) (node (node (lf 44533509529617) (lf 116557896908816) (lf 44533509529617) (lf 44533509529617)) (lf 16711688375) (lf 50583239802900) (lf 140203773452463)) (node (node (lf 1476558856) (lf 13423149128) (lf 1476558856) (lf 1476558856)) (lf 12953559217) (lf 68725718605853) (lf 16712130791)) (node (node (lf 1351717) (lf 16107724912) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 123709622460577) (lf 141304358904033))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 62127843418185) (lf 1941739)) (node (node (lf 10403094675) (lf 109961632350236) (lf 10403094675) (lf 10403094675)) (lf 4501284810151336230938) (lf 51682885648406) (lf 141303419363565)) (node (node (lf 33537319477261) (lf 116560312827956) (lf 33537319477261) (lf 33537319477261)) (lf 46734412161093) (lf 105181121531399715324264476) (lf 8523833435)) (node (node (lf 1324114368627269666) (lf 123159530176596) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 8560262142083443769540) (lf 486445941139456068) (lf 3195139))) (node (node (node (lf 9740205138888510980100) (lf 3227987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132504104607913) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 5704687637) (lf 14227767326) (lf 5704687637) (lf 5704687637)) (lf 68723570810909) (lf 119311441764553) (lf 1007667)) (node (node (lf 52229017165847) (lf 15436529766) (lf 52229017165847) (lf 52229017165847)) (lf 125908377247941) (lf 69825364418591) (lf 68726725247036)) (node (node (lf 876589) (lf 138552827412566) (lf 876589) (lf 876589)) (lf 1794255) (lf 61029808365639) (lf 3211535))))) (node (node (node (node (node (lf 548871) (lf 3293463) (lf 548871) (lf 548871)) (node (lf 1433773) (lf 15772418144) (lf 1433773) (lf 1433773)) (lf 5436448837) (lf 131407277777095)) (node (node (lf 110512261111941) (lf 3342685) (lf 110512261111941) (lf 110512261111941)) (lf 3557187603) (lf 132506252353737) (lf 139104127590605)) (node (node (lf 117108525670547) (lf 16107044894) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472891) (lf 136904298930389) (lf 2023669)) (node (node (lf 2287540397372235497486) (lf 16912924796) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 8412634141899923931268) (lf 105785658223678075989245982) (lf 1153060609606910140))) (node (node (node (lf 2483200005) (lf 3260711) (lf 2483200005) (lf 2483200005)) (node (lf 12685025453) (lf 17047576702) (lf 12685025453) (lf 12685025453)) (lf 1695823) (lf 66528037642341)) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (lf 12148170901) (lf 14698586323) (lf 69826438094895)) (node (node (lf 47830836371463) (lf 15436374118) (lf 47830836371463) (lf 47830836371463)) (lf 106115691405495) (lf 4501428942933745877018) (lf 16980582645)) (node (node (lf 123705863938193) (lf 13422362691) (lf 123705863938193) (lf 123705863938193)) (lf 127007486189767) (lf 53332689952801) (lf 9445881521099734106334))) (node (node (node (lf 1543577607) (lf 3277117) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 16040845519) (lf 136904835899593)) (node (node (lf 7674638247921714299016) (lf 131951059927056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136352328237236) (lf 134704738771093) (lf 8855513644349823500462)) (node (node (lf 10404369013426501156891) (lf 15436415078) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 17248559265) (lf 53332555702301) (lf 17114783927)) (node (node (lf 95119098552453) (lf 17047249022) (lf 95119098552453) (lf 95119098552453)) (lf 468414498119122952) (lf 9445746397715736690848) (lf 141304224751809))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 62127843385361) (lf 68727060930661)) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325083) (lf 119311441649815) (lf 141303419347153)) (node (node (lf 88521223397525) (lf 131953475846196) (lf 88521223397525) (lf 88521223397525)) (lf 55531042086981) (lf 53332690001999) (lf 17114816731)) (node (node (lf 100617059360903) (lf 131955623329876) (lf 100617059360903) (lf 100617059360903)) (lf 8560262142083443753096) (lf 134706081112293) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 1433763) (lf 126459138850916) (lf 1433763) (lf 1433763)) (lf 7315497029) (lf 9076870068535266394278)) (node (node (lf 900812294115631238) (lf 3342687) (lf 900812294115631238) (lf 900812294115631238)) (lf 12550856883) (lf 8265082710607389065360) (lf 9298240007368016167084)) (node (node (lf 117110136283269) (lf 1376291) (lf 117110136283269) (lf 117110136283269)) (lf 106115557073053) (lf 1008925627905638600) (lf 2007219)) (node (node (lf 1318945) (lf 13423345736) (lf 1318945) (lf 1318945)) (lf 56630151028807) (lf 140202833862871) (lf 69827243663423))) (node (node (node (lf 10000343173) (lf 3195179) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 139654620758136) (lf 15906218149) (lf 15906218149)) (lf 6375989319) (lf 132506789404901)) (node (node (lf 113261375783055) (lf 10939924496) (lf 113261375783055) (lf 113261375783055)) (lf 12819292327) (lf 14698569875) (lf 140203907735783)) (node (node (lf 100065692762246) (lf 16912769148) (lf 100065692762246) (lf 100065692762246)) (lf 140200686117039) (lf 16846119067) (lf 16980549845)) (node (node (lf 303139) (lf 14362894422) (lf 303139) (lf 303139)) (lf 127007083520135) (lf 53332622934048) (lf 9445881518900173848766))) (node (node (node (lf 4764852231) (lf 3277119) (lf 4764852231) (lf 4764852231)) (lf 11879702671) (lf 1712209) (lf 9150666052579048063144)) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 9002984002601856041108) (lf 62129856946257)) (node (node (lf 120409073885339) (lf 16644374648) (lf 120409073885339) (lf 120409073885339)) (lf 680003) (lf 68725718556701) (lf 9372063017957162926262)) (node (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (lf 119310502125765) (lf 106993846205060452603936802) (lf 141303956119745))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 101553901350691461298487312) (lf 68727060930605)) (node (node (lf 5704425491) (lf 139648446742556) (lf 5704425491) (lf 5704425491)) (lf 9224227824150620029082) (lf 9076798002144061571270) (lf 9445818464107210014896)) (node (node (lf 720662262378037388) (lf 1491011) (lf 720662262378037388) (lf 720662262378037388)) (lf 97926681115943859833552900) (lf 53332689936415) (lf 2072701)) (node (node (lf 8486285992611741450374) (lf 123159664394326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 745551) (lf 9003074085041039229092) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 15435915366) (lf 1417261) (lf 1417261)) (lf 3984911095072614285324) (lf 9076870067985174806694)) (node (node (lf 9887797121271134789636) (lf 3244397) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482805) (lf 1728595) (lf 1957999)) (node (node (lf 954862087519248516) (lf 1491107) (lf 954862087519248516) (lf 954862087519248516)) (lf 139100905971869) (lf 1794139) (lf 2023603)) (node (node (lf 6509830175) (lf 15302393956) (lf 6509830175) (lf 6509830175)) (lf 56629748359175) (lf 1008928926708973774) (lf 69827176546366))) (node (node (node (lf 11074117765) (lf 3326251) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 7449731087) (lf 136905372803303)) (node (node (lf 44531361882121) (lf 12886081552) (lf 44531361882121) (lf 44531361882121)) (lf 12953510069) (lf 46734814781461) (lf 140203907735727)) (node (node (lf 2214780937) (lf 1573032) (lf 2214780937) (lf 2214780937)) (lf 1144019871287689390) (lf 53332555816989) (lf 16443416757)) (node (node (lf 1368227) (lf 15435874371) (lf 1368227) (lf 1368227)) (lf 8486430125394151096454) (lf 123710025179297) (lf 141304359002337))) (node (node (node (lf 2582715319200744800263) (lf 3178821) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 16040452263) (lf 53331750412305) (lf 909419)) (node (node (lf 5570224147) (lf 12886179868) (lf 5570224147) (lf 5570224147)) (lf 4228341811) (lf 52232641470535) (lf 508967238281003056)) (node (node (lf 1286173) (lf 12886376500) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 105181121531399715726983196) (lf 8523849851)) (node (node (lf 8412526040113556504708) (lf 138551887888456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912455598217) (lf 59930162520101) (lf 9482761497348356702400))) (node (node (node (lf 1140924421) (lf 3293521) (lf 1140924421) (lf 1140924421)) (lf 106114751766673) (lf 132506252353743) (lf 110016824881924623630434348)) (node (node (lf 5704491029) (lf 1490974) (lf 5704491029) (lf 5704491029)) (lf 68723570860061) (lf 9076798002144061472918) (lf 9445818463007429755056)) (node (node (lf 846764701413179532) (lf 14362787926) (lf 846764701413179532) (lf 846764701413179532)) (lf 125908377215173) (lf 69825364451359) (lf 68727664902236)) (node (node (lf 8560081976655523119240) (lf 15772336214) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1794253) (lf 9003074085041038983332) (lf 3195149)))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 16107044971) (lf 4094009381) (lf 4094009381)) (lf 15906480325) (lf 57731273498697)) (node (node (lf 112711552835717) (lf 3244399) (lf 112711552835717) (lf 112711552835717)) (lf 32988906012708) (lf 6107619411) (lf 69826572574799)) (node (node (lf 2080563207) (lf 14228414548) (lf 2080563207) (lf 2080563207)) (lf 69823216705567) (lf 6241869851) (lf 1859795)) (node (node (lf 53328528777233) (lf 16107700336) (lf 53328528777233) (lf 53328528777233)) (lf 98530627489893313900199942) (lf 1144036915530088654) (lf 141304358887615))) (node (node (node (lf 13221798021) (lf 3260721) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 16040730831) (lf 136904835915945)) (node (node (lf 2951623176328392572936) (lf 117657408552976) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16711606441) (lf 46734747664404) (lf 131407143362735)) (node (node (lf 2147663880) (lf 14228455508) (lf 2147663880) (lf 2147663880)) (lf 12953559201) (lf 53332555767885) (lf 16712130775)) (node (node (lf 55528894341157) (lf 16644595832) (lf 55528894341157) (lf 55528894341157)) (lf 40136939708425) (lf 1153045214564909264) (lf 141304358904001))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 62128917192781) (lf 1958123)) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (lf 12819341499) (lf 47834259308566) (lf 132507192107217)) (node (node (lf 51131384602653) (lf 117659824472116) (lf 51131384602653) (lf 51131384602653)) (lf 55530505183301) (lf 1826911) (lf 8523833403)) (node (node (lf 100617059377319) (lf 125358553464916) (lf 100617059377319) (lf 100617059377319)) (lf 7969930299079227113608) (lf 486445941139456036) (lf 3227907))) (node (node (node (lf 92918464454791) (lf 3277139) (lf 92918464454791) (lf 92918464454791)) (lf 132503030800529) (lf 114912724066449) (lf 132507057823917)) (node (node (lf 29139004465157) (lf 14362001438) (lf 29139004465157) (lf 29139004465157)) (lf 68723570745373) (lf 136903762043093) (lf 811091)) (node (node (lf 34636831121423) (lf 1491051) (lf 34636831121423) (lf 34636831121423)) (lf 117111747289221) (lf 69825364353055) (lf 139105067180221)) (node (node (lf 483375) (lf 139652339056726) (lf 483375) (lf 483375)) (lf 1925327) (lf 495453140528414790) (lf 3277077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x260a519c39309b5 0x4ea51ac97d0c42 0x1d5c3cc4a3781fa 0x28ee24c84dc9473) (w 0x28f63bb86fb0975 0x28fe194832f0429 0x1722520c6fb0f31 0x10840504a438f82)) (q (w 0x1e2c3848786948b 0x1e2e2b584e08f0f 0x13ba523c0fd0541 0x5d2524c7450b2a) (w 0x1c2c2fb4a4b8842 0x205c0e245f18be2 0x17de00487d90fb6 0x1c5e38b87210c1d))) (q (q (w 0x31a526c6990f2d 0x29620180a50156 0x1e9c3d687470669 0x1c5438d87a6949f) (w 0x19ec01e838694a3 0x1d8c3c084c9099a 0x54a529c4a70e5e 0x55252ac16701ba)) (q (w 0x295e0b7817705c6 0x137252cc07b027d 0x1c342654a5b8e06 0x1c6c26644cb89a6) (w 0x1e02269c72f0f02 0x12f252ec72f0ec2 0x1d142794a5f8932 0x298e3ab877a94c3)))) (q (q (q (w 0x13c6278871509ed 0x133a27bc58d074a 0x1e2a532c10f06f2 0x2284413478b8242) (w 0x25a433d8962904f 0x1f144ca4a6792ce 0x1f3c4d147c78f8e 0x1e023e3c7c71416)) (q (w 0x17342ff47cf8e22 0x263c284899094d3 0x1ee43c24a6b9342 0x22a44354a6d8ec2) (w 0x29c63b0878494df 0x29ce186873114d9 0x1d4a53ac7270ea5 0x188436c4a778e56))) (q (q (w 0x29ee37f84da94f3 0x184a53ec6ff0bc1 0x25b41d5874903c6 0x264c49b898f1332) (w 0x2a061d5861294ff 0x263c53f86411331 0xeac27a4a7f926e 0x2a163ab87949507)) (q (w 0x136c543c6fb0f29 0x2a2e1b884c89513 0x1e0a546c7570f2d 0xeb42784a8f8ec2) (w 0x1edc5384a918b1e 0x2a4e30e8a0094e3 0x1e1a54ac3710995 0x1f9c4034a978cf6))))) (q (q (q (q (w 0x1c9c39789e88fcf 0x1cc4397895c900f 0x20d444688709533 0x2a2254dc20507e2) (w 0x72219c433086e 0x1cbc3c24437875a 0x2a7e1868784953b 0x1fac41b4aa18e62)) (q (w 0x1c3427a4837840a 0x2a9625284cc9547 0x1e12553c7010bc1 0x852554c3170e62) (w 0x22944014aab8eca 0x2ab634c879a9007 0xf92557c72f0999 0x2022558c3e30832))) (q (q (w 0x26fc00e48098fd6 0x1a043c349bf925a 0xdc408384ca9567 0x166e295859a956b) (w 0x10da55bc3310429 0x19943c3443786aa 0x2aee3ae87989573 0x14c255ec67b0dd9)) (q (w 0x1c0c25f4abf8ec6 0x20d641a82049583 0x536257814d0a61 0xa82257c3770be5) (w 0x118c2d84ac38e06 0xfc4537889c958b 0x1d843d34ac78d52 0x2b2e45287de9593)))) (q (q (q (w 0x1a4a566c0091062 0x2b3e2f685f3045e 0xc2618483150429 0xfc40048acb10d9) (w 0x2b46452886c9597 0x12ea569c56909b5 0x1a1c2f74ad586c2 0xc2c18c821495af)) (q (w 0x2b6e12a80b095b3 0x17723f4c7eb0fd1 0x2b7625d87eb8dfe 0x1dac56fc28f0e49) (w 0x1d5c3bb476b8956 0x2b8e37f84be95c3 0x12f2572c7630e49 0xa8a573c5430202))) (q (q (w 0x65c2d74ae9837a 0x265c1b0898e95d7 0x2bbe1b084c095db 0x260a578c2f10691) (w 0x16ca579c97b0cce 0x1a142014af588c6 0xd5437a86ef0876 0x2be6161896c95ef)) (q (w 0x2bee37a82290dd9 0x13fe39584ff0ea5 0x2bf63768afb0d29 0x24d257fc7690429) (w 0x2c0e49b8b01857a 0x2be658181e315f1 0x16c2582c119027d 0x3dc4694b0788d2)))))) (q (q (q (q (q (w 0x1f843ef80089613 0x1f8639485ec8fbf 0x2c2e15187030979 0x94e129824b0691) (w 0x4ea586c6670eed 0xd844b94b0f8232 0x103c3bb4b1192f6 0x2c560f082149627)) (q (w 0x23da58bc31d0f2d 0x2b341024b19832e 0x3f437e82a0959b 0x2c7623183c49637) (w 0x81258fcaed0981 0x1bec3bb48319062 0x1be42ee4b21897a 0x2c960c781409647))) (q (q (w 0x1dea436c86d07e1 0x2ca625d8b278df6 0xf12595c19711f1 0x17ba596c3610c52) (w 0x2b041514b2f8d16 0x2cce2b888f29663 0x2c2259ac0fd0545 0x39414a4b0981fa)) (q (w 0x2ce604d8234966f 0x22ea59dc0b1018d 0x22c259ec46308d2 0x1a242f74b3f80f6) (w 0x2d0e0ce88d69683 0x225a2c6fd0f31 0x242a3ecc7db0fb2 0x150c2d747db832e)))) (q (q (q (w 0x2d260ce85ae968f 0x13825a5c32d0f51 0x198c57f4b4d8232 0x2d3e0f1893695ff) (w 0x4ea5a8c28f05dd 0x1d843d44b5381d2 0x2d5e2a188d496ab 0xed25acc12111ed)) (q (w 0x7a449a4b5b8a12 0x8c418d4b5d83c2 0x2d8603c814096bf 0x2c025b1cac51279) (w 0x2b144c14b658586 0x2da61c085f296cf 0x3225b5c0f90281 0x15ac47b4b6d8136))) (q (q (w 0x2dc637e877a96df 0xa0c1504b738542 0x15ac4854b758e4a 0x3d417e82a096ef) (w 0x2dee0cb88f296f3 0x23ca5bec0ed0275 0xe042654b7f8242 0x25042b489529703)) (q (w 0x12a414887249707 0x2d3e5a7896c970b 0xd543a984ff16b5 0x1f0c37a44ff8e56) (w 0xbf408082a096b7 0x2e2625284f2970f 0x2e2e33782fb0ef1 0x29be1f88a6f1111))))) (q (q (q (q (w 0xbf446b45878b0e 0x2e3e37d84be971b 0x2e462f9841f0bdd 0x177a5c9c35b0995) (w 0x153c52f4b958e02 0x1bba5ccc101172f 0x4c25cdc6f50836 0x13825cec019002a)) (q (w 0x17fa5cfc3930afa 0x2e8e26f8ba18dfe 0x23da5d2c0f7172d 0x65445a4ba78afa) (w 0x2eae23383c89753 0x12f25d6c6990f29 0x121c3274baf8a9e 0x2ec628083df07c6))) (q (q (w 0x2ece103820b066d 0x1cf431885d10c25 0x2ede35e8214976b 0x13ba5dcc58d09dd) (w 0x13d25ddc4ab0b12 0x1d340958bbd895a 0x2f060d48176977f 0x1d34196858f0f55)) (q (w 0x13e42db84f49787 0xc141878214978b 0x2f2657684be978f 0x23e25e5c5cd0c01) (w 0x11143644bcd8242 0x1a8c3528a9a979f 0x2f4e37f860297a3 0x18025eac5d10c1d)))) (q (q (q (w 0x6ac2e24bd783b2 0x2f6e37c85fe97b3 0x171a5eec47b0b91 0x170a5efc4770b1a) (w 0x199c3bc4be18b12 0x2f961c5861697c7 0x2e225f3c39309c1 0x1f045e14b8989f6)) (q (w 0x2fa633d87829787 0x184a5f5c57d1471 0xcc2f94bed80be 0x185c38c87a897df) (w 0xd6c1e54bf18e86 0x2fd623383ca97e7 0x183a3f4c7e90011 0x16242784bf78e86))) (q (q (w 0x2fee2c784f097f3 0x174431787490c25 0x2ffe11485f497fb 0x30064c48beb11ed) (w 0x2d2a601c31d147e 0x2ada5a5c7090e0e 0x19943794ab78666 0x301e1d783e4980b)) (q (w 0x1b5a530c58f14c1 0x119c36d4c098d32 0x303624680cc9817 0xe4c607c5cd0c05) (w 0x304e57f87a89823 0x305618883070429 0x183260bc57d11e9 0x8a42f74c198ba2))))))) (q (q (q (q (q (q (w 0x1eac35b8afe9837 0x2b4442c4c1d8f5e 0x17d2568c36d07e2 0x30863c08c1f8e32) (w 0x1eb63d687110f5d 0x1ebe4748baf1451 0x1c24383832f0f55 0x291601c8a44975f)) (q (w 0xa52031c06315b5 0x198c3b642958372 0x1b2e32f86ca8cc7 0xee2361c65f0d85) (w 0x197c36343b986aa 0x1b1632f86c48d8f 0x174a1dbc355076d 0xd541da45d386b2))) (q (q (w 0xe0e1a98382876b 0xe22258c3570961 0xd4c1c2438986a6 0xe1e1a98386870b) (w 0x7b227bc50109ed 0x6dc0f741ed836e 0x1b2632f86c883df 0x1a42346c65d0d19)) (q (w 0x197434946918cba 0x1a3e32e868e8d27 0x74a34ac65d0d29 0x6d40eb41d3836a) (w 0x7560da81d483af 0x2f3a3b6c2eb166d 0x195433c4adb8cbe 0x19de32a86768cf3)))) (q (q (q (w 0x76a33ac6550ce9 0x6c40ee41db8362 0x7761a784a28363 0xdb21b7c34b06dd) (w 0xd341cf436d8696 0xe8e1a683a2873f 0xe821cec34d0739 0x6bc0e143a1869a)) (q (w 0x128e32b86aa8387 0x1ab21b5c34b06d5 0x195c35446ab8cae 0x173e32c85ce8d53) (w 0x2a420e2c1af0389 0x1cb456b46ad8a02 0x12be39984ae9523 0x2da256bc72d1681))) (q (q (w 0x187c6084b378e66 0x2da60908b9e9683 0x2bda5cfc72d1841 0x1004529420d841a) (w 0x10ce2bc843294a7 0x29257bc65717a1 0x260460140a5802e 0x6be0d785f6979f)) (q (w 0x222fbc7e50011 0x1f8c00447dd8fba 0x1f8e41682048013 0x8123f2c82f0409) (w 0x21a41f842059066 0x20be43583f0905b 0xfc2419c86f07e1 0x21cc1f8486990e2))))) (q (q (q (q (w 0x21ae43e81dc87e3 0x772437c87f03b9 0x224c2e741dd90f6 0x173e44885ce90e3) (w 0x20023fdc8a70ff5 0x229c4104801914e 0x217e453885e9043 0x20b23f1c8a70fc5)) (q (w 0x229c0ee482d914e 0x173e45385ce83bb 0x20623fbc8a90fed 0x22a43ee48199152) (w 0x1f9645487e48fbb 0x1fc2417c8a9105d 0x229440d47f1914a 0x209645288249037))) (q (q (w 0x218a42cc8a510b1 0x22944354863914a 0x20fe450883e90d7 0x812004c8a10011) (w 0x228441942059142 0x1fce44687f29067 0x20323fcc88d0ff1 0x223440a480d911a)) (q (w 0x216e446885a902b 0x21da432c88d10c9 0x22344454873911a 0x17de44685f690ef) (w 0x214a434c88d10d1 0x215440f485390aa 0x20ae42a882a903f 0x212a3fac8550fe9)))) (q (q (q (w 0x2154421484b90aa 0xfee1fd801c9087 0x721abc3570039 0xd5400e435386a6) (w 0xd661ac801c86ab 0x721fac3f50039 0x24ec00e44018802 0x21ee4d5801c90ab)) (q (w 0x7243ec98d0039 0x271c00e487f9386 0x22364de801c9117 0x72448c9af0039) (w 0x26e400e489392e2 0x22964d9801c9143 0x72453c9590039 0x236c00e48a99172))) (q (q (w 0x6e00d8402803b 0x100a45cc91d0805 0x5c20140118022 0x100e49488b8802f) (w 0x1db22e9c1bb0ba5 0x6ec1ac476d8372 0x21c60d9887086b3 0x21520d9c1b30b9d)) (q (w 0x247c43d45cf9222 0x21ee48d887c90ab 0x222a43ec92f10fd 0x24ac446487f9262) (w 0x223649088909117 0x2282448c9171125 0x248c4524893924e 0x229648988a69143)))))) (q (q (q (q (q (w 0x72453c8af1151 0xfdc529401d919e 0x29600580a49153 0xd5a457c917179d) (w 0x1ad445cc0170022 0xa7a46dc4a914a2 0x164445c491d954e 0x129c32e868111b6)) (q (w 0x1cbc26684d30952 0x12a41bc83568cbb 0x22e639784cd0996 0x236e14382851599) (w 0x78c493c74b0c25 0x1d9413a831a9253 0x19ec3c387810dee 0x1bb2497c6450e5a))) (q (q (w 0x1e1249dc67d0902 0x25c634889598462 0x1334265841f0e36 0xf92269c4d30e5e) (w 0xcd24c6c4870c9a 0x1d8456487ab04b6 0x12841ca87de866b 0x25924d5c4dd09c2)) (q (w 0x260a4d7c9670d32 0x23ea4d9c97b0c4e 0x273a4dcc9030c56 0x25ca4dec6270c5a) (w 0x27224e1c97b0c56 0x28a24e3c9df0c56 0x2862528ca130c4e 0x1e02529c61d0c4e)))) (q (q (q (w 0x11dc2df497192e2 0x302a5e7c591159b 0x78c3074bd18c5a 0xd6c2684c038d5e) (w 0x304634b87969817 0xdaa610c44f0199 0x1be43bb4c2390ae 0x126c5654c258bbe)) (q (w 0x3dc2604acb893a 0x30a623183ca984f 0xa82615c543184d 0x8a45554c2d9582) (w 0x1eaa555c7870f0a 0x9b410a4c2f8ec2 0x158c55d4c3184ee 0x115422f83f09577))) (q (q (w 0x30d63ae87949867 0x13d261bc6690da9 0x158c61a4c398e36 0x30ee2b285ae986b) (w 0x30f632a86570dad 0x22d44c089171861 0x4a40048804987f 0x22d40d288d4900b)) (q (w 0x21a444c86789883 0x311624d84bc9887 0x12ea623c18f161d 0x158c2d74c498a66) (w 0x30ba626c5331897 0x17643824c4f8e8a 0x23dc196890c98a3 0x31562998c3a98a7))))) (q (q (q (q (w 0x315e077811b0275 0x1ffa62cc7650f09 0x14dc62540098012 0x312e2b8879a8fff) (w 0x17da62dc3a51491 0x1a642ff4c5d81d6 0x21ea630c5cd18bf 0x318e00880170036)) (q (w 0x21fa632c5db0db5 0x21fe5138011002e 0x1b52633c7b9185d 0x117c2d94c698cca) (w 0x31b618f879898d7 0x31be46e83ab11cd 0x1772638c6990da9 0x26d44e08c738cce))) (q (q (w 0x16ca63ac34b06a2 0x1d5c5f14c778a82 0xc06422830098f3 0x31ee2108039070d) (w 0x1e5a63ec4fd0999 0x1d6c3bd4c7f85a2 0x299639b8a649903 0x320e11d823f0f2d)) (q (w 0x32161a7834b0975 0x321e11d823f0f35 0x195441688950ced 0x11b441688749913) (w 0x1d241d584ee88db 0x323610e86769917 0xa41b587e910b9 0x13f42794c8f8696)))) (q (q (q (w 0x1ed45644c91894a 0x325642183f09927 0x19c42038b230eed 0x260048104992f) (w 0x177a082c0530c05 0xd9c5654c998b9a 0x321664284bd0982 0x326e21784350bfd)) (q (w 0x3232082c0510209 0x1abc37a4c8d8816 0x327e2e685dc993b 0x260a650c45110d9) (w 0x328e4c3896d0f96 0x178a652c4131911 0x156a653c40d0826 0x1f7c44280ef01d6))) (q (q (w 0x1e5a654c86d1066 0x129463e4cab8646 0x32b638e878498fb 0x196e32d86570f29) (w 0x32be3da87b9133d 0x32bc4d287cb1455 0x268c3df8a309963 0x1772658ccb11452)) (q (w 0xeac3064cb38826 0x32de2e68104996b 0x177a65cc4a509a1 0x10b43ca4cbb8b96) (w 0x1c1265ec56d0b62 0x1dc63b88cbf8bae 0xd4a660cb230ef1 0x11941e54cc3807e)))))))) (q (q (q (q (q (q (q (w 0x331e0f482b4998b 0x332625284fd1505 0x330a665c31d0f31 0x1ac27c4cc3836a) (w 0x26746314ccd856a 0x101c2058adc98c7 0x334644f86a8999f 0x1e5a669c56d0f31)) (q (w 0x6c1aa4cd58ebe 0x101c2058a3c99af 0x21a444c867499b3 0x1aa266ec22319b7) (w 0x113c1f24cdf9146 0x18e4357860e99c3 0x1acc0f4860e99c7 0x4400b888c99cb))) (q (q (w 0x1ec24fbc9f70036 0x4b427a4ce78e32 0x13e2674c74d075a 0x1d943c44ceb894a) (w 0x1efc51f8c1c99db 0x9bc51f8c1299df 0xf1a609c7bf04f2 0x1abc5cd4cf186ca)) (q (w 0x1efc3578c130c72 0x13f42528c8a99e7 0x33d634b87949917 0x184c30682570429) (w 0x1e1434187190eca 0xeac1f24cf78f0e 0x1e0a67dc63919f3 0x10ac2d74cfd8eca)))) (q (q (q (w 0x3406359861499ff 0xe1a681c0171985 0x158c4344d058022 0x158c4364d078ada) (w 0x126c6244d098ada 0x289c00d887e9893 0x289e2a085ae90ff 0x342e13c826f0429)) (q (w 0x343608c838b09f1 0x343e27c871f0c25 0x2b72688c541130d 0x72689c5410cce) (w 0x335a68ac10d021e 0x222a66bc3a5075a 0x222e510801b002e 0xd5268bc4070bb9))) (q (q (w 0x12945324d198212 0x34761ba83e69a37 0x345268fc47507c9 0x95c0f64d158212) (w 0x174a690c6130c1a 0xcc1ee45d38cc2 0xe241ee466187ca 0x349608484ce9a47)) (q (w 0x2b24693c25b0d8d 0x16c1ef4d29989e 0x34b63ab8a4c9a57 0x34be1d6812d09e1) (w 0x1ea257ec6b515f9 0x1a0452e4d318d6e 0x34d61c583e49a67 0xe8a69bc43f0d91))))) (q (q (q (q (w 0x1ec6624d3990ce 0x34ee40f81c2998b 0x34f61af86710bb9 0xe8a69fc41f070d) (w 0xf126a0c3c500ea 0x35041e54d43871e 0x326e64d85b09a83 0x28f26a2c055073d)) (q (w 0x1dea6a3c67106ce 0x33fc2d94d498eb2 0x10b421485fe99ff 0x21ea64dcc9b1a97) (w 0x128a6a6c07f0106 0x15bc2d84d4f913a 0x354e2c984ee9aa3 0x300a6aac2210385))) (q (q (w 0x3ec2604c038c76 0x2be43074d5786d2 0xeda6acc73b15f3 0x13ac1da4d5b888a) (w 0x5526aec0690886 0x15ac4794d5f81c6 0x68423285b09ac3 0x359637d8a329ac7)) (q (w 0x2a126b3c4710b8d 0x110c1dc4d698d32 0x35b63a38b549ad7 0x1e026b7c7c90f01) (w 0x1abc6094d718cf6 0xd841e34c138e86 0x2fb602e8bec9ae7 0x173a6bac67d0ded)))) (q (q (q (w 0x17726bbc01b0022 0x189c4a64d798cca 0x182c0f74d7b928a 0x2d526bec06b04ae) (w 0x17c2e74d7f8f72 0x360e2b585ae9b03 0xeda6c2c4690b65 0x17fa6c3c4f30886)) (q (w 0x251a6c4c69b071e 0xdb26c5c93d0c4a 0x25326c6c7d910ae 0x23426c7c9470c42) (w 0x129c2684d918626 0x2f4e5e98a329b27 0x365633f81cf0bdd 0x17ba6cbc62d1299))) (q (q (w 0x17443f04d998ba2 0x129427a47e18c62 0x43c08485ce9b37 0x309e1b08c269b3b) (w 0x29b26cfc1a51161 0x174457c4da18626 0x1e526d1c73d0c62 0x48c3f44da58d3e)) (q (w 0x21b41f889ab023a 0x10ce21984389b4f 0x21b221cc69f071a 0x12942644da99036) (w 0x36b659989529b57 0x36be28283770991 0x2fd2552c4fb1549 0x92c0f74bf580f6)))))) (q (q (q (q (q (w 0x36ce24386f69b63 0x366a5d5c07b1755 0x186c2ef4db5825a 0x15842d74db78b9a) (w 0xd1c2e04db98a6a 0x36ee2c684710b7e 0x36f628084870b8d 0x36fe28c85210979)) (q (w 0x370634b831d1519 0xd2c1a780fd097d 0x37162e887249b87 0x13326e3c7570e09) (w 0x1cac6e4c4c9007a 0x373607a813a9b97 0x64c2d74dcf833a 0x121c28085be9ba3))) (q (q (w 0x42c1bc84ca9ba7 0xd343168b1c9bab 0x12342e24dd78696 0x26a26edc7c91bb3) (w 0xe9c3064ddd9b86 0x1d0c35787a69bbf 0xd3c1a68ad29bc3 0x163423885c09bc7)) (q (w 0x379e3a48cb49bcb 0x37a61a7834d09bd 0x1ad46f5c5910f59 0x37be3a484f49bdb) (w 0x1e1a6f8c22f03a5 0x1d245414df38626 0x37d618987849507 0x133a2f5c5eb09a1)))) (q (q (q (w 0x1cbc3c44df786ee 0x1a043308d229bf3 0x348e6d984870a02 0x1cb43b083110f05) (w 0x206c0e247838d12 0x37f634087809bf7 0x37fe279844309e9 0x17fa700c73d0ea5)) (q (w 0x18dc3a94e038d2e 0x18c47004e058e7a 0x381e0d485c49c03 0x3826277806909e5) (w 0x1a42705c52b02a9 0x166c27c4e0d883e 0x383e33d85ee8b37 0x1e02708c55f0b7d))) (q (q (w 0x1a041c34e13883e 0x349c3d54e158cf6 0x1cee39d8d278f4e 0x37da70bc27f0de9) (w 0x1cbc5454df78e66 0x386e25284fd1c33 0xf9a70ec1a1160d 0x7943074e1f88e6)) (q (w 0x35c63968d709c43 0x388e388871b1c11 0x1bda712c47b0b81 0xddc2654e2784fa) (w 0x38ae2c785be9c53 0x33f2716c4a90999 0x8cc3494cfd8cf6 0x38be2e885f28d27))))) (q (q (q (q (w 0x2a7a718c589157d 0xd341e34a9f8f9a 0x1cb45f44e338696 0x38d63978da097d3) (w 0x38de2c587670a61 0x38e621e843f0f59 0x371a71dce0906a9 0x1e0271ec351069e)) (q (w 0x106c71fc4c90e36 0x1852720c72f0832 0x332721c7490756 0x391e2428e45813a) (w 0x17c2724c43f0ddd 0x1ae43774e4b837a 0x393e1db84ee9c9b 0xd441a5861d0bb9))) (q (q (w 0x36ae1bb8daa9ca3 0x13ca729c31d0569 0x37c42f64e558956 0x395e386871f0be6) (w 0x2a5a72cc48707cd 0x1d3415a4e5b8f92 0x19ec3da87809cbb 0x128a72fc72d0ec2)) (q (w 0x7643014e618486 0x399614d87049cc7 0x2972733c72f0991 0x15ac26d4e698f6e) (w 0x317a735c34f069a 0x74a62fc351069a 0x18942ff4e6d845a 0x25bc15d89389cdf)))) (q (q (q (w 0xe22739c98b1ce3 0xe261ee8661083e 0x1ef41f9847715f9 0x4400d885495fb) (w 0x1b2242ac9e5002e 0x9ac37749e584a2 0x39d63c38ad90d66 0xed273bc7430c19)) (q (w 0x39e630786110e92 0x39ee209851907e1 0x2b7a664c7491991 0x1d0c30a4adf8e96) (w 0x141c53b4e7d8d5e 0x39fe01f81d294ef 0x17fc301824303b5 0x3a0e2e889289d03))) (q (q (w 0x11743bb840d0789 0x4dc2d84e858cda 0x188c6c44e878792 0xc4c3e587869b13) (w 0x85456c8cec9d13 0x2ca62a08b2899db 0x5a718c4ab1c61 0x2862745c47108f6)) (q (w 0x35b250cc6250c5a 0xb7c10a4d6d956e 0x3a363c287810462 0x222e51080111115) (w 0xa9e06f82a70529 0xa82510c1911b99 0x1ccc6d548db91b6 0x1d142558d529b57))))))) (q (q (q (q (q (q (w 0x3a3e17d877a9aa7 0x3a4623281990b61 0x3a0a749c12109b9 0x37ec4184e838c6a) (w 0xa7c110877c9bf7 0x13f468d4e9585f6 0x3a5e0d085b09a37 0x13725eac1e917a9)) (q (w 0x13f46fb4e99950e 0x1d0c5aa4e9b894a 0xbc43c44e9d8d5e 0x1c9430484f89d3f) (w 0x32d62e88cb48c13 0x21ba750c40f0789 0xe2c5fd4ea39066 0x1a5c2af87ac9d4b))) (q (q (w 0x1d5c2b487949d4f 0x34060f08d009d53 0x39e6308843b1cf1 0xed2755c19b0281) (w 0x1342756c60f088a 0x24a2757c73306ee 0x65c6c14eb19d5a 0x142e28587529b07)) (q (w 0x3ace21182330d21 0xa9275ac53f18d5 0x134275bc2f101d2 0x3a45c94eb98e36) (w 0x3af635b8c149d77 0x156a75fc43d0b91 0x14142e44ec18812 0x1bec5694ec3890e)))) (q (q (q (w 0x2f52762ccbd0852 0x113c2d84bd58e96 0xfc1c24ec78abe 0x3b2e34187869d93) (w 0x3b3634084810ded 0x129439784fb0999 0x3b461898ab29d9f 0x5dc265873318f5)) (q (w 0xaec48a4c7b899a 0x21c2487c90f1232 0xd440d9487186a2 0x1a4e21186928367) (w 0x1e0a369c6d31919 0x1ed474e47838f72 0x246627e8daa922b 0x2f3a646c7cb1da1))) (q (q (w 0x18746074bcf8f7a 0x36ae30e8bca981f 0x2be274ec61d196d 0x1d0c6014af98e7a) (w 0x36be3998dae9807 0x33f26f2c5011bc9 0x1d346da4cfd8e5a 0x2a7e3988a9e9b6b)) (q (w 0x340273dc6551cf5 0x141445c4d018c76 0x318630d8c609173 0x351a64cc61d1931) (w 0x14046dd4d478a96 0xffe1ff8afc9b77 0x310a32ec7bd0cb9 0x1d0c6794afd8caa))))) (q (q (q (q (w 0x33ce3a28d289887 0x10e2694c62718e5 0x1d2430444398af2 0x348e3e48d228c13) (w 0x24273ac63b1ce9 0x124a047c08f0016 0x45a048c49507e6 0x1672089c113001a)) (q (w 0x185208bc59907fa 0x310a249c6110e26 0x102466743f987f2 0x16662048c96892b) (w 0x10e22cec54b19b1 0x36c5de443988a6 0x14cc29f83f08c23 0x243c0798c5c8c2b))) (q (q (w 0x310e00d8d02977b 0x1e1c62eceb302ed 0x333e0e082a2992f 0x2b2266cc90f1b19) (w 0x1ef46ec4d038f6e 0x376620f87869b1b 0x137a759c4890b91 0xe4c768c4a1023a)) (q (w 0x171424385109da7 0xe4c2ff4ed58b86 0x302a76cc5cd1daf 0x302e26d83c5092e) (w 0x1c9269bc2511a6d 0x1e1a76dc7610e8e 0x16fa18ac683062a 0x12f276ec4870a0a)))) (q (q (q (w 0x1240ed4edf8dfe 0x3b8e08e84dc9dc3 0x1414772c1a90b91 0x1612773c7d1090e) (w 0x137a2c2c82f1112 0x19a42ee4ee98726 0x3bb637f835f1dd7 0x133268cc10f1a31)) (q (w 0x34642688eef879e 0x1d1425584f89de3 0x15c42b589fe9de7 0x23fc2b4890c9deb) (w 0x18ac4ea4ef59dea 0x124a4dec9bd1422 0x67c4664ef78d7a 0x664455419f915a))) (q (q (w 0x2eda0ccc19f0326 0x67e3a186170cbe 0x197e234846513a9 0x17842ee82210ced) (w 0x6c4534bb78dfe 0x231646280170022 0x13e275fcebf0b85 0x16aa77cc7450b1e)) (q (w 0x1b6277dc51b0a42 0x369277ec2390486 0x13ec7334da58df6 0x11c42c885c49dff) (w 0x16c02f84f09e03 0x1d241d58bba9e07 0x1d742b987949e0b 0x4842be8e989e0f)))))) (q (q (q (q (q (w 0x4842ba84dc9e13 0x3c2e43383a08aeb 0x42523c285148d 0x1e02786c48308f2) (w 0x1342787c9710d12 0x16ba788c70b0e3e 0x29d2789c5b10812 0x2bda53ac73f0f86)) (q (w 0x243c3ec4af7921e 0x1f7648787dc8fb3 0x1fa2565c90f1595 0x243c3ef47e9921e) (w 0x17de48785f68fbf 0x20da41ac90f1069 0x243c4184837921e 0x1f8e48787e29063))) (q (q (w 0x8123f2c90f0fc9 0x243c4d54205921e 0x32164878c849357 0x2a6a402c90f1009) (w 0x243c6544a9b921e 0x2648780089953 0x369a647c90f191d 0x243c46d4da7921e)) (q (w 0x243e4878dfa91b7 0x173a6fdc4511535 0xd7c2ee4f15820e 0x6fc57b4f179536) (w 0x3c6e5a282a09e33 0x3c764bd861d12f9 0x3b0478fc8331109 0x32d63198cb49d83)))) (q (q (q (w 0x712790c5f71069 0x18d43074f23902e 0x5d2792c5d103c6 0x8943784f2782aa) (w 0x1f643f64f29845e 0x8c0d747ed80fa 0x20c441281da9e57 0x3cbe23186d89e5b)) (q (w 0x6c00880171141 0x1fa41f84a07940e 0x11441c683c49e63 0x3cd60d283489e67) (w 0x12b43a6812b09e5 0x3af675e8d7e9e6f 0x3ce60ca819b1199 0x3cee119823102ed))) (q (q (w 0x124c58ac1b71629 0x20b444085549e7b 0xa8401381ae9e7f 0x8a41a441af853e) (w 0xa844b54f418462 0x3d0e3bd86fd0eae 0x1a7c3ca842b0da9 0x3d1e14e85e29e8b)) (q (w 0xc6a7a4c1210275 0x184a7a5c2070422 0x3d363a481e50766 0x3d3e2b3856110d9) (w 0x3d462a7810116e5 0x3cc27a9cab70f61 0xbc1ef4f5586ba 0x3a4a7abc3790996))))) (q (q (q (q (w 0x1d2c7924f598afa 0x3d7677a8a389eb7 0x183a7afc05f0769 0x1ac3064f618c5e) (w 0x218c1d04f638c1e 0x6540a04f6590da 0x3da60ca813e9ecf 0x2a6a7b5c0fd0279)) (q (w 0x1c0476b4f6d8cde 0x252c15d89809edf 0x26061c983c49297 0x6540c2c1850275) (w 0x3dce0d585c89ee3 0x124a7bac7430f51 0x1fa47854f778716 0xad41c58b4c9e17))) (q (q (w 0x3de63a58617169b 0x39fe2f78e7f0bd9 0xd527bdc7431afd 0x3bfa01ec03d01ba) (w 0x12946e44eff894a 0x252c4ce4f7d8e5e 0x267607e8c2c9297 0x70a7bfc29d0981)) (q (w 0x88c2ef4f81804e 0x29045194f83843e 0x3e1e7048e4e9f0b 0x1dda5e9c39317a5) (w 0x228a7c4c7590a72 0x1a7454d4f8b906e 0x3e3e3ab87789f1b 0xe4c3118e8709c1)))) (q (q (q (w 0x17dc4144f9188c6 0x14d457b4f939d02 0x3e5e0de82a49f2b 0x3e6651986ff1dad) (w 0x118c7cdc5690b55 0x19ac3348a9a9f3b 0x3e8622e86da9f3f 0x3f47d1c361097d)) (q (w 0x3e9e01d81d29f4b 0x17727d4c5350b55 0x3cc26aac5e11aaa 0xa1414f4fab81da) (w 0x15b435187949f5b 0x3f41b08c2c9f5f 0x3ece2b98f309f63 0xe4c24f857309b5))) (q (q (w 0x3ede14388049f6b 0x116c1e5840d0b65 0x31f63978c7c9f73 0x116c1af8cb30b65) (w 0x3ef624485c09f77 0x3efe3ac85190eed 0x3f0608e81230fd1 0x1d6e3ad82f50ef1)) (q (w 0x2a6a7e1c2f10f0d 0xd846944fc58436 0x87436a4fc78b9a 0x15245a44fc98db2) (w 0x3f2e1ca87de9693 0x16ca7e6c35f0789 0x102436a4fcf8a7e 0x29327e8c66d0eee))))))))) (q (q (q (q (q (q (q (q (w 0x1f346f94a4d8ebe 0x2e060858b809fa7 0x18027eac48d0de5 0x1a645d68fd78df2) (w 0x90412386009fb3 0x3f7611186da9fb7 0x1f7a53ec36114f9 0x10ac36c4fdf8206)) (q (w 0x1edc6174fe1886a 0x3f9610f88349fc7 0x3f043f4839b09bd 0xd9c65984ba9fcf) (w 0x147628e87049967 0x136c7f4c4311509 0x22142ac4feb8af2 0x221c2ac4fed9066))) (q (q (w 0x137c26d8fc11b7e 0x12f425f840d0696 0xfbc2ac4fef8932 0x3fce3fa807c9fe3) (w 0x20b27fac5391a91 0x15647f78881085e 0x12f425f840d1b7e 0x3f0430a4fef8932)) (q (w 0x12f42d285670276 0x2dfc51d4ff78932 0x3fee15b89349ff3 0x3b5464b4ffd926e) (w 0x287a7ffc1a90f9a 0x6a448050018daa 0x941df8ad0a007 0x401626f813d085e)))) (q (q (q (w 0x3fdc2d280250281 0x3fde24c84bf097a 0x103451d8dbf2009 0x401624c84bd097e) (w 0x1dd4152500796fe 0xc0c1028846a013 0x3ffe1898ffea017 0x11c424480110141)) (q (w 0x8cc34387630a22 0x1e142e281770b86 0x1f347e983130e5a 0xad2806c94b0352) (w 0xd243888aab04a6 0x252c39687cd0f0a 0x17346e38fee84a7 0x1fa41d0819b050e))) (q (q (w 0x4f409d804b00fa 0x1fd47e0886309be 0x10342bc83f110da 0xd841b48dbf097a) (w 0xe8624c80fd097e 0x171423d8e8b1aed 0x2e5c46881a91e02 0x1eac633876712a2)) (q (w 0x254c3e08747065a 0xd8449a893d0742 0x3f425f89491272 0x250c7fe84991266) (w 0x252c49b8ff90abe 0x3f44a48939200e 0x3fe21d0cffd1266 0x24cc07e83a11fee))))) (q (q (q (q (w 0xe867fe89391292 0x2e5e31c848707b9 0x1bda438c81f10e1 0x18526bbc67b0c86) (w 0x7ac3094dc78fd2 0x39f631c8e7c9d17 0x3c0621484310da9 0xfc2636c75f18d9)) (q (w 0x1cb46564ff98eba 0xb443cc425384a6 0x174473b4cad8ebe 0xad2803c62f0d5e) (w 0xc4c4b6500f8e8e 0x246c55b501191aa 0x21b2809c94b065a 0x403a80ac54b0a72))) (q (q (w 0x190c2f85017a026 0xbd47d650198cf6 0x3fc61f48ff09f5b 0x12f425f840d19b1) (w 0x25845398a0aa037 0x3e5c5cf501d941a 0x19ec54b82f11f2f 0x21fe3b1887ea03f)) (q (w 0x40863e487cb1329 0x39b2811c40f0db5 0x408c1f84e6d806e 0x103c57e50239866) (w 0x1d1c1968c66a04b 0x409e4bd899718cf 0x2652814c7cd1419 0x2692815c7b90f6e)))) (q (q (q (w 0xa82814d02b2052 0x2bdc3024e9f9d3e 0x17443578f60a057 0xcb43d54f618e86) (w 0x15ec480502d8e8e 0x2072818c567205f 0x40b2819c36d10b6 0x25ac4aa89570ec2)) (q (w 0x40de38c85eca06b 0x260a81cc7130bd9 0x40d281dc9790f92 0x40d64b589570f72) (w 0x74a81ec62f0bd9 0x174481e503f8d12 0x28fe4a58a3ea07b 0x29210ac94b0429))) (q (q (w 0x252c56c40a59296 0x2b3e4a58ace95b3 0x2ada5e3c94b178d 0x252c60a4ab79296) (w 0xc264a58308982b 0x2aaa008c94b0021 0x252c6184aab9296 0x5e4a580169863)) (q (w 0x33da00dc94b0035 0x252c6774cf79296 0x34164a58d0499df 0x304a685c94b1a15) (w 0x252c66b4c139296 0x3a364a58e8c99af 0x39d26b6c94b1ad9 0x252c6764e759296)))))) (q (q (q (q (q (w 0x3c364a58f0c99db 0x3d4a621c94b1885 0x252c79e4f539296 0x2c564a58b149e7b) (w 0x1aaa4a5c94b1d79 0x3af636a86db047e 0xc02452c0111149 0x40744ca43018fc6)) (q (w 0x4400d8890a03b 0x410e00d887ca083 0x4400d80171125 0x411615d88f69127) (w 0x41261d0904791f2 0x25b2825c2c10741 0xe84825904d8572 0x1df614e877ca097))) (q (q (w 0x12f2827c0fd11e9 0x2552828c95701fa 0x297c07e90538576 0x12641d0904b20a2) (w 0x1df63be8c2494bf 0x20d2801d0031199 0x5c452505184c6 0x19fc2f748a58036)) (q (w 0xf2282ac6450392 0x19fc2f8407380e6 0x2a6a82bc6450392 0x404c60e50599d2a) (w 0x6c2e74c1d8e8e 0x404c3d5505b8022 0x3f44aa505d8e8e 0x4160828e80a0bf)))) (q (q (q (w 0x38ba830c6fd053d 0x5c8214e2f8c6a 0x3f44b050438022 0x418e2e685e092c3) (w 0x25b2832c0fd12cd 0xda425f50678582 0x41ae2e58d28a0d3 0x255a836c071027d)) (q (w 0x2554499906f8576 0x1f2825d04b20e3 0x6541b083690096 0x4ec80284df027a) (w 0x40542c287f10242 0x12fc2a585410a32 0x258481785858932 0x15044d8904b052e))) (q (q (w 0x9d410a501594be 0xa5c827502f84d6 0x412c6e1856b1fee 0x14648188fec9fef) (w 0x26c424c84bf081a 0x40c60908a209363 0x25844d8904f9202 0x412c14b8a5f1fee)) (q (w 0x6a447c4961a02a 0x3fde15d88f89363 0x40142c290691fdd 0x126407e81211bd2) (w 0x25842d0904b14be 0x23e224cd0490af6 0x23dc485858598ce 0x297c24c854f0abe))))) (q (q (q (q (w 0x297e0c8813a92c3 0x4044b08fef8242 0x266224cd04b0932 0x173474049619d06) (w 0x405615d8952a00b 0xaec4d250499312 0x3fbc486504b9312 0x412c4a9506991de)) (q (w 0x255224cc49920e7 0x208c802506fa0de 0x2d542238596a0eb 0x5c00e5077985e) (w 0x1e1a00ec0110036 0x2d6451d50798456 0x41f63ac8526a0f7 0x41fe243864d0de9))) (q (q (w 0x126451d8121208d 0x9d437744998742 0x416a840c63b0d5e 0x5c820505b802e) (w 0x420e1938214a083 0x420a842c1d91fb1 0xd8c7aa50838656 0x3bc07d87e89eab)) (q (w 0x42263508796a10f 0xe5426f8047078d 0x32ce2e68cb2a117 0x1d2c7418adb1e49) (w 0x423637c87989e4b 0xa7a847c6df0925 0x11dc2e250918442 0x1f244d150938f92)))) (q (q (q (w 0x1a8436b50958fa2 0x42662be88f8a12f 0x15f447b82bb0932 0x12642be88f30932) (w 0x426e09083228933 0x191433d872d206d 0xaec5e6509d9ae2 0x41ec24c8a3b213f)) (q (w 0x87c0e244998932 0xa8c83dc2a11477 0xe8624c83a0a143 0x3ffa24cc4090789) (w 0x342c1a44fffa01a 0x25fc15d899aa01b 0xe861d090a39292 0x3ab631f8ead0c25))) (q (q (w 0x3a32852cadb0c1d 0x88c18050a78666 0x42a62068fec8603 0x183a855c1c915ad) (w 0x1ae437950ad8d66 0x42c63e48d70a15f 0x17ba5edc69917b5 0x2d52859c67b0c8a)) (q (w 0xfdc2cf50b58f6e 0x2c365918b0ca16f 0x1b5a85ccc83212d 0x150425e50bb8432) (w 0x3db63368f6ca17b 0x31a285fc00b03ad 0x96c56c50c18d2e 0x1aec3a18d02a187))))))) (q (q (q (q (q (q (w 0x431e14d85e0a18b 0x432609180750279 0x3182865c38b09b5 0x1aec1da50cd8726) (w 0x72460d81f6a19f 0x434640e81c49837 0x17ca869c02b1859 0x2a6a86ac7070e26)) (q (w 0x12fa86bc54b0a72 0x6846c250d98bb2 0x1bd423b8f5e9b0b 0x437624085c8a1b7) (w 0x36ca86fc47d0ded 0x1cf475643898712 0xe6c1cc8f309b67 0x3cc656d89289d5b))) (q (q (w 0x852870c75d1759 0x12f2134c27304d2 0xf12871c4bf2152 0x2b6453850e5889e) (w 0x42c438c90b2a1cf 0x120462150e98e5a 0x24bc84e876308ee 0x1e02497d0b121d2)) (q (w 0x1cb43438373206e 0x43a610f900aa06f 0xaec4c250eb85a2 0x43be15f896ca1db) (w 0x33de6808ad919ed 0x2e8a878c45d1fd9 0x1e12879c1230736 0x42cc49550f595b2)))) (q (q (q (w 0xb0c87750b3836a 0x43de03283b4a1df 0x1eac87cc783147d 0x1ea42238c2ea1f7) (w 0x65c09d4c2f8ec2 0x2aaa87fc12121fb 0x1852136c34904da 0x43fc4794aaba10e)) (q (w 0x3d561a58f54a203 0x318a881c0f714bd 0x142a882c9710ec6 0x1154654450b8c8e) (w 0x43be8778b028c8f 0x28fa883c6b10925 0x43fc47c51098d06 0x442e0e6887aa1ff))) (q (q (w 0x443648a8683156d 0x1bd2887c22b03a5 0x40fc2f951118d62 0x1bba81fc72d0bda) (w 0x304c35789152212 0xdec0e885f2a213 0x444e033861283a3 0xdcc62184730ded)) (q (w 0x17bc2f687631a16 0x383e3968e0e9887 0x2fa467e87191885 0x3dea5f4c67b0e5a) (w 0x189c5004c438d7a 0x1af43074f7b9412 0x42968528612a22b 0x310a88bd0ed129d))))) (q (q (q (q (w 0x310e60a8311147e 0x35da5f4c64317d1 0xa1c80d4d77890e 0xaec4be501b9b86) (w 0x251a88dc9472233 0x1cb4536511d8c3a 0x23ca88fc9891366 0xaec4c45045a08a)) (q (w 0x448e15d8916a243 0xaec4bc51259222 0x28443108a0ea24f 0x1bbc3598c14a253) (w 0x44b615d8982a257 0x441a67eccfd1a15 0x1a0c8405107874e 0x44be81888f8a103))) (q (q (w 0x1d0c10a8b152229 0x44462399110a22b 0x1acc35884030429 0x1c643b1876515f2) (w 0x85257cc6810d06 0x44ce3c391318d06 0x1e1438c876519ca 0x1c240a78530a26b)) (q (w 0x1ac46ef51378e1a 0xc6435b8d6c9bbf 0x339410a513995b2 0x366289dc7190eca) (w 0x1af46b64d998c5e 0x44fe3438780a27b 0x45063c087191cfd 0x25c28a1c45515f9)))) (q (q (q (w 0xb7c18d51458836 0x45168a28780a28f 0x2b5a8a4c385207d 0x2f5256bc68920f2) (w 0x1a6c7c650798d7a 0x3c162808f049f1b 0x32d2779c5931de5 0x13ec7be4cb58e92)) (q (w 0x441e31c91069efb 0x3bb2700c7291c01 0x1f247664eed8c52 0x142e394850a9d9b) (w 0x742859c1bb2165 0x1f246bb41d18e6a 0x33963a58ce49aef 0x44fa6efc6391bbd))) (q (q (w 0xd3c565513f8e5a 0x15d624f85749597 0x3362604c6211811 0x1d1c7a94cd98696) (w 0x343e3a48d0e9ea7 0x4422785c34d1e15 0x18dc57c51098f7e 0x44e63da913895f3)) (q (w 0x2b42778c7371de1 0xd347b24ad18696 0x42a61a590a89ecb 0x3e7a7b6c6551ed9) (w 0xd347564f9f8caa 0x3e3632b8f8c9d5b 0x408a691cd771a45 0x18ec67b4d778696)))))) (q (q (q (q (q (w 0x408e39690b299ef 0x3d4276cc61f1db1 0x30f46bb4f5185fa 0x35de21d860c987b) (w 0x416a859c15f0981 0x1d94898514b88f2 0x2b64898c7850f0e 0x11cc35c86f4a29b)) (q (w 0x2acc3b190408d73 0x1ec0a0514f8f0a 0x1c4438e82b4a2a3 0x455638c8788a2a7) (w 0x1b5a69ac06f1a69 0x11c400851578446 0x17dc7f2515988f6 0x1aae7c586aa9fcb))) (q (q (w 0x17727c5c0f711a1 0x1f0c702515b9f3e 0x447688e89449c0b 0x457649e862b1289) (w 0xe126cbcd971279 0x184a8afc3cd0832 0x101c66c50cba196 0x36641158e7ea2c3)) (q (w 0x420455b51638ba2 0x4452840c7b5122a 0x300a8b2d02f041a 0x2592601d0810376) (w 0x3a4a4b1c9630c3a 0x2a4c5014e938ad6 0xad418e879a9527 0x184c24987210d2e)))) (q (q (q (w 0x2b4c26e838b0232 0x39d2840c5690e96 0x1f2436690230cf6 0x136a497c92f22cf) (w 0x187447245fb8bf6 0xc2462c8214a2d3 0x18744e843098e62 0x18945074c598c56)) (q (w 0x2fda62ccc59139e 0x6dc0dd89310d5e 0x294e529912897ef 0x44a638c870b0f09) (w 0x45ae390828f2229 0x249649586271249 0x28d2495c25b1e49 0x18844e8516d8572))) (q (q (w 0x14243a9516f93aa 0x45ce1e085b0a2e3 0xa8a8bac3a1127d 0x47409d5177850e) (w 0x45ee091813aa2f3 0x40fc8bec03b0995 0x18cc1bb84af0a0a 0xaf44c8517f8ba2)) (q (w 0x2aba8c1c9752303 0x30ba8c2c1070952 0xaf44ca5187865a 0x1cf48c18a7712f2) (w 0x29b23e3c76f0f8e 0x1acc37a4a779886 0xe048be8b36a307 0x377c3408402a2fb))))) (q (q (q (q (w 0x44a43a58639226a 0x44d63c287630f0e 0x1cbc3b0895914b9 0x127c3f48c3292b3) (w 0x11547858ad3069e 0x46262b4865b0b62 0x310c8c5c72f14d9 0x23c447e890d231b)) (q (w 0x46467a488f2a31f 0xc4c8a6826f0691 0x3b1676285b0a327 0x3f9616880231fc9) (w 0x3aca8cac1e90429 0x42c0bb4eb38a0a 0x18cc25751978132 0xdf42fa51998ba2))) (q (q (w 0x250a8cdc72f0d0e 0x86436d5101a202 0xc74136519d8442 0x234426e83131482) (w 0x6540c8857d1162 0x254c5bf813b11e6 0x1f34397891114ee 0x467c0c79190a33f)) (q (w 0x440649b91752202 0x467e88082bf1341 0x3a62126c24d0429 0x2be43c251a18d2e) (w 0x467e8cf896c95f3 0x3ac60f1874b1d61 0x26128d1c45d0da9 0x44048cf82bb0586)))) (q (q (q (w 0x8bc11481f6a33f 0x17440e68b36a34b 0x124c38b8b4ca34f 0x29043ca831d0d2e) (w 0x1d2c2b490810df6 0x420687f8994969b 0x34da87fc72f1321 0x7dc2e284930dc6)) (q (w 0x137c037855f0716 0x1b8e381813d14b6 0x24a269bcf310c1d 0x34da798c35906aa) (w 0x78c3a581bb041e 0x24ae4958f5a9a6f 0x1edc87389592279 0x1a5c7bb84e0a1cf))) (q (q (w 0x439c4d28f090afa 0x23e4090903111ae 0xe844c889571236 0x43fc840910103c6) (w 0x3bb46d34f778742 0x15f409e84dd00f2 0x10e447c81210aea 0x262c46b90e7134a)) (q (w 0x18ec4cf899b1236 0x18d44cb8641131e 0x43fe1d089910e5e 0x19a41af845d082d) (w 0x127c3ae8526a353 0x19a48d151ab8ae6 0x20d28d1cf0707e2 0x236a8d6c2f305f2)))))))) (q (q (q (q (q (q (q (w 0x2a9a8d7c2a5037e 0xd960e08ccf06ca 0x1fa4250828701b1 0x5648d491ab07e2) (w 0x468a0acc15f02ba 0x6fc3f488db0d42 0x57615082a5050e 0x21b2553d12f21fd)) (q (w 0x13744d5849f1dda 0x44be2b4843921ff 0x42028d1c419070d 0x44047bb8957154e) (w 0x1e62553d1010576 0x1e1418e8755174e 0x5741788ba78692 0x1ec03a88b504f6))) (q (q (w 0x25bc09d813d031e 0x18ec4c1861912fe 0x18d44bd864112e6 0x1cbc53b89890f9a) (w 0x25b448b83a112ea 0x29dc4c4843916b2 0xe844ba872f122e 0x19044b9863b1306)) (q (w 0x38d446a4f7792da 0x4ec897819d1312 0xe844ba897f12de 0x25b47bb897916b2) (w 0x260c4b9897b06ca 0x186431d86410c6a 0x420601285e09eef 0x1a0470c871b1add)))) (q (q (q (w 0x44be553896c9c33 0x41c34b8e211121 0x1d5462e810b0f2e 0x1e1c46a831d0e22) (w 0x56413691290f0a 0x25bc4bd815d05e2 0x29dc4c487cd12fe 0x245c1d089750e5e)) (q (w 0x1b8a0acc983031e 0xa841528b15037a 0x63c3e682f1060e 0x17448558ba70276) (w 0x1e445a827b02b2 0x1d4316843900f6 0x29dc4c487cd1eee 0x245c1d089750e5e))) (q (q (w 0x260c09d818f027a 0x3acc5d488f682b3 0x1bd20aec18f0f9a 0x376c246855f2342) (w 0x1ec0ac88b504fa 0x4f40c7815d12e6 0x26243e68f770276 0xe844ba872f14ee)) (q (w 0x3f920accb59122e 0x12c15082a3048e 0x296c74c84a11482 0x26242b484dd09c2) (w 0x4f40ce88d51c6a 0x25d44bf896f0276 0x5644bc8b590742 0x467c5538955225e))))) (q (q (q (q (w 0x12a47984159a202 0xebc32091a71b5e 0xa3c15a415d9d06 0xa1415046e3956e) (w 0x12a46fa8110954f 0x14146d784cb0e36 0x45c25d3c3770f9a 0x43d231ec73d0c7a)) (q (w 0x3c341c34ba98e5e 0x388620c843b0922 0x388468286bf0c2d 0x1c6c3b184d10832) (w 0x171456c91450e32 0x235c3a589b1192e 0x3a44b6891b169e 0x15f42af872f01ea))) (q (q (w 0x235235fc3bb0baa 0x6dc0f181e1229a 0x7dc7af84929d67 0x171484986e90dbe) (w 0x40bc7664f778c76 0x1ac41da8d05002a 0x1d8c307861309a2 0x1c4438c871b0eca)) (q (w 0x436a7f2c63b0e5e 0x40bc10a81f70d66 0x23dc478874b19ee 0xa7c0de88cd0616) (w 0x1e143c082f10462 0x1afc31d8eb31fca 0x1cbc07a80e909aa 0x1afe1dd85d50afa)))) (q (q (q (w 0xd6c48386290bc1 0x1cbc074871b09a2 0x341421f8616a1b7 0xc6420c8e21162a) (w 0x436a710cc970b8a 0x26c446b50db8afa 0x44068a285c521eb 0x157c39780f521b6)) (q (w 0xed286dc5d50afa 0x423c8498f77217e 0x177a7bbc63b0b8a 0x1e0433289091372) (w 0xa6c86d8eb31fca 0x3a426a86bf0e02 0x17542be872f01ea 0x3884268429b8776))) (q (q (w 0xc2c38c871b0ec6 0x17143978c97228a 0x134c28288fa8d7f 0x388476e88fa9c43) (w 0x157c07485d50536 0x5c1da429b8afa 0xdf4309843b211f 0x1d943b184d1162a)) (q (w 0x174439787110e36 0x3d2c79250bf8c6a 0x18b436a50db91aa 0x1a5c7ad82c6a25f) (w 0x19944848907225e 0x171422790bf0f02 0x174456b83bb0e5e 0x111484750bf8c6a)))))) (q (q (q (q (q (w 0x2c541be86130c1e 0x1c6c3b2876309a2 0x18d42e8872f0e22 0x240c87a90bea11f) (w 0x42fc4978902a17f 0x56407a80e909aa 0x38a2497c57d0abe 0x388447d8e298a0a)) (q (w 0x240c8b388dc9c43 0xa6c4978e211dba 0x157c0ac80f501d2 0xa6e2be89010afa) (w 0x1c743aa8cf51ef1 0x2fd4456492f8e32 0xd6c48489b9120e 0x1c6c35f84d1034e))) (q (q (w 0x134c282872f0e22 0x24ba35fc72f2202 0x23dc497c7551996 0x25c41f990b69997) (w 0xc641858b151996 0x135435f85b7192e 0x134c39780f50f1a 0x1afe0748e2101d2)) (q (w 0x1a5c1c58b4f0c2d 0x1c4438c8f0909c2 0x125c26e4ccb8242 0x25c420f84d119eb) (w 0x4843978ccb0f02 0x3a42ea88d70d7e 0x423c3c246bf81ea 0x235446790db02ba)))) (q (q (q (w 0x18d42e88ad70e5e 0xe2c34b8a8882bb 0x423a544ce831eb6 0x17aa665c71b1b5e) (w 0x2fb400b81f7094e 0x3c94758844504a2 0x17443a58e831eb6 0x2c54714896d0c6a)) (q (w 0x1e143c0913f0616 0x18d456b815d1996 0x135435f89970ba2 0x56407a878d01d2) (w 0x1414557415d8e5e 0x302a2f5c71b1fca 0x1acc1c586f5089e 0x1d2c56c8cf7205e))) (q (q (w 0x23dc48488f11372 0x23ec185863b0e5e 0x1cbc26a85eb0f0a 0x2abc253859e8d7f) (w 0x23c62828edd220e 0x138434b838b1e79 0xc2c35f81211e12 0x1cbc2f587850632)) (q (w 0x13543c688f10c76 0x57475988d722ce 0x1cbc0ac80f501d2 0x190424b90ca82bb) (w 0x107c28984d11e22 0x1e0426a897109a6 0x5744ca43198e5e 0x3d4468415d8536))))) (q (q (q (q (w 0x5dc8a580a08537 0x1afe3c386890b8a 0x1c6c3b18d0509a1 0x69c6ed48f18e5e) (w 0x5c00d83529213 0x26e61c0837d0806 0x341400d835709a1 0x2b5e20180170022)) (q (w 0xb32605c1e92299 0x5761d0899102ba 0x24bc5a686350631 0x15a42d0874b03c6) (w 0x78c5a6431992da 0xc6431d82c7169b 0x5760ae815901d2 0xb3218cc1b71815))) (q (q (w 0x18ec5a6415d82ba 0xe840ae89909817 0x38cc09a8de882bb 0xd341a784da9a0b) (w 0x26ac2188cd09c43 0x24a2668c4e11d32 0x22e455783af0e3e 0x265a494c5050c82)) (q (w 0x48421c8a8921fe 0x38844cf88f9131e 0x24a2544c65b01f2 0x426454486411a6e) (w 0x1f544b6878d01d2 0x24dc0ac815d0f1a 0x2a2620586d69253 0x40841d089291321)))) (q (q (q (w 0x12c785492982ba 0x4d42708e990862 0x34de2b480ed01f2 0x16843ea8c0b12d9) (w 0x57449489370f1a 0x325c3448cca82bb 0x40447e981a90f0a 0x135415d88d512f2)) (q (w 0x111c30647d58e5e 0xe042f486bf0886 0x144c0d48c971372 0x1d8c2688aaf1bb2) (w 0x37cc3c291290e36 0x1cbc26a88d10626 0x134a2f4c74b0faa 0x1afe4a1850522fe))) (q (q (w 0x1f5435f85e90591 0x5740ac80f501d2 0x1e1475985ea8bd3 0x23544bc901122ce) (w 0x17ae39784d50576 0x15f428989b12125 0x1c6c4978aaf0abe 0x44d454b878511e2)) (q (w 0x23441898319191a 0x17a42f5872f09aa 0x56407480f502ba 0x3a42f485eb0592) (w 0xc660ae815901ea 0x19042f4c3cf0c19 0x2abc3ca85130d2e 0x1c4438d875509a2))))))) (q (q (q (q (q (q (w 0x1cbc80891290f0a 0x15a42d084d50576 0x48c09991888bd7 0x17a235fc0ed01f2) (w 0x1e54289869707b2 0x1c6c3aa84d1155e 0xa6c18991290f0a 0x1cbc07484d50e96)) (q (w 0x17ac49a85690b42 0x3a407a815d0632 0x18cc64b431982b2 0x111c288860d1bbe) (w 0x108c42a8ebf0886 0x44a40b881770a56 0xc4c0d48fd31ffe 0xaec49f43d991be))) (q (q (w 0xc642f4c9750a57 0x9b218cc15d0742 0x5dc79d8a452106 0xaec4a145eb8626) (w 0xc643e687d592f2 0xaec46848f182ba 0x24be07a892991aa 0xd6c522c1390795)) (q (w 0x365c2658ac508c6 0x25340748513127a 0x34dc5bd813e9817 0x253460583bb0d7e) (w 0x17e415d856909aa 0x33d2605c7cb0f9a 0x144c5628aaf0266 0x332e07484d512e6)))) (q (q (q (w 0x1afc69b8b19027d 0x302c4c18ccb0776 0x15a43e587cd0bf2 0x302e42b836e8d7f) (w 0xe8447886bf0bd1 0xc660ae831902b2 0x445a35fc2bb129d 0xf1a0aec15d0632)) (q (w 0x5744ab4319880e 0x255415d893291e3 0x3ae20aec15d11e2 0x6a47e987850bd6) (w 0x29022f5c3130f9a 0x334474c84dd048e 0x18fc1d087c691e3 0x1f1c5a6896c8f8f))) (q (q (w 0xb0e0ae82c30c7e 0x10ec1c3800b09fd 0x1a0433d8b5b1e22 0x134a27fc26b215a) (w 0x18fe3e285071c02 0x57458082c3126d 0x78427f415d8586 0x18dc39e8e7519ee)) (q (w 0x45343598e050a12 0x37ca161c7270f86 0x1f0c393831315f2 0x141c702863e89ff) (w 0x439c4d2463f8e4e 0x25b44ca88d71236 0x1cbc0ac80f502ba 0x23bc4678a768f87))))) (q (q (q (q (w 0x17ac4c447c58e5e 0x1f1471a8a0d1262 0x57407487c30e5e 0x26422f5c15901ea) (w 0x27743a187b707b2 0xe8426a85eb13da 0x56407a815d01d2 0x256489e8ba887b3)) (q (w 0x53400d45eb8ec2 0x1f1689c8ab28f87 0x2bd444e8e7b1d79 0x4e43ee87e909ba) (w 0x30a4799908b026a 0x2abc265849706b6 0xeec31684630a26 0x3b407c80e909aa))) (q (q (w 0x5744d247c78b42 0x2d360cb890c95f3 0x4fc02584551ec9 0x15d43c585b11e26) (w 0x2d348c78ef50242 0x28942fc83a109aa 0x11547854b4d9456 0x1f1c5a68af896b7)) (q (w 0x17e451789c51456 0x28ae1ec815902ba 0x233c3978a7711ad 0x375c3e348cf81ea) (w 0x1f1c74989068f8f 0x144c55784970bf2 0x3a42d084d50776 0x26840ac815d07b2)))) (q (q (q (w 0x56451588cf1c6a 0x37e48d286908f8f 0xf3c1b88ef715b2 0x1cbc2688aaf1d5e) (w 0x2d6a1e7c6410ec2 0x1e2c09f85b10096 0x2be647c81970ad6 0xf3a5a6ce350bf2)) (q (w 0x1cbc2688aaf07b6 0x403c3cf860e879f 0x19041e787230e3e 0x1d0c08c812111f6) (w 0x33d21edc5eb03c6 0x275448383cf0ad6 0x246c0f183db169a 0x3e457c43cf9c6a))) (q (q (w 0xf3c4a68b7f01da 0x3b407c80e90bf2 0xf644678e350f8e 0x38d41638a2b02b2) (w 0xf3e5158159119e 0x16c4789804b0c8d 0x1e2c2ba8d83027e 0xf6e09081970ad6)) (q (w 0x26a44f189e711fa 0x3e41d0876f079e 0x32a21e7c3d902b2 0x16c4789804b0852) (w 0x1e2c2ba8d83027e 0x3bd44868121032e 0x191e26a8a25138a 0x2454601832d0599)))))) (q (q (q (q (q (w 0x3e40ae876f0c8e 0x1f1e1e783d902b2 0x191c46a8e3512d9 0x3d40ae876f0f8e) (w 0xf661ec815901f2 0x24544ba832d1321 0xe841e783d913da 0xb0c16243cf82ba)) (q (w 0x191c50642c389fe 0x18fc07c815d0ede 0xf660ac80e9079e 0xafc14d89110bd5) (w 0xfdc2cb44ff8f66 0x546d9459787e6 0x1af41628ba9162a 0x38d431e85d11b46))) (q (q (w 0x1ecc3c2830b12b2 0xb0a00ac7610e4e 0x544b8863717ee 0x1e1418583350b2e) (w 0x1ecc27f88d51c6a 0x135431f83d90ec2 0x56407a815d01d2 0x561e7873d0e4e)) (q (w 0x541d09181079d 0x561d0801512ea 0xe8454c8a7712ad 0x540ae896b1226) (w 0xe401980c482b3 0x119c039415d870e 0x1f7c09389aa80e7 0x16c43ff8ca0824f)))) (q (q (q (w 0xa3c5af42c39e26 0x454c15a87850f02 0x106421f8016858b 0xf3e07484ca8617) (w 0x399a1ecc83719bd 0x1cb46cc44ff870e 0x17ae3a391868b2f 0x241a31bc0ff199d)) (q (w 0x38d4474863da062 0x3d446a463f933e 0xbc44a582a10e8e 0x1cf681888d48c8f) (w 0x6dc48b8b9d202d 0x296a3d9c2090372 0x1adc3238d6d16b2 0x29b41888c15147e))) (q (q (w 0x1ecc2b58e350e5e 0x252c536464789aa 0x191c62988f70e8e 0x1e3439784d50f66) (w 0x1d8474690768c8f 0x458a3d9c7471236 0x37323e3c67b0c5e 0xc4c47781930242)) (q (w 0x40c448648cf921a 0x278e0748aae922b 0x1c6c5ac81970276 0x1cbc46787850576) (w 0x191c31f48cf921a 0x1e1435c887e9457 0x1cbc1898c8d229a 0x24544774af99262))))) (q (q (q (q (w 0x9f4289864d15f2 0x24562d084d512a6 0x3b6a57cc45b1f99 0x25642e9831b05c2) (w 0x3d2c3d984a71cbe 0x1cbc26a896d2272 0x25b2170c91b052e 0x168449b82e11806)) (q (w 0x1d843978785133e 0x252c3a3895485c3 0xc341888913147e 0x28fa3d9c72f14da) (w 0xce25a6c32d122e 0x252a19cc2070416 0x1c924a5c311147e 0x6e40dd8403094e))) (q (q (w 0x2d7e3818a3296b7 0x13445cec00d1a7d 0x1bca153c2a7052a 0x10f621e8683044e) (w 0x5c1ab811109a1 0x26e4201801b0022 0xa525d4c72f0d0e 0x2fde39284d101be)) (q (w 0x2b4a601cdcd2021 0x1cbc6fa4c8d8e06 0x42743b189b89943 0x1d8c4454ccb9ae2) (w 0x337e00d811099a3 0x23ca67bd0c911b5 0xcac8c94d37a062 0x34dc46881a9229a)))) (q (q (q (w 0x3666488872f0592 0x2b5c66fc01119bd 0x172475f88a90902 0x1cbc189833f1d86) (w 0x17d47d384d09b47 0x305468590ae9b67 0x10f45644df5860e 0x10f635a87471ada)) (q (w 0x2d4a6b6c58b1bc1 0x14147618aaf031e 0x1ae632686b89bf3 0x852719cc152261) (w 0x1d94855902f1c9a 0x39d6322867b0e32 0x393613e8e4d1829 0xa9a197c32f1bd5))) (q (q (w 0xa5400980df1172 0x1d8c2538d6f0e4a 0x66c52c42958e5e 0xa563a78294854f) (w 0x33da3a7d011229d 0x22e615281bf06ca 0x1cbc3a7903111ed 0x3a4e5b488f699ef)) (q (w 0xc6c0ab91392021 0x29c42538e3705c6 0x44271bc9590e5e 0x4456b801b2272) (w 0x29c471b872f2082 0x2b5e4d2872f1a66 0x19742c5816b19bd 0x19763978d3314e2)))))))))) (q (q (q (q (q (q (q (w 0x340266fc0e91e91 0x26641c5914d0e96 0x2da4680c4e111ae 0x157c47c81212062) (w 0x2da44cc4e379236 0x77c0b48f7711f2 0x14c417182150636 0x1e14341896d1c6e)) (q (w 0x13543b184a71ade 0x263c4ab891b0e5e 0x1a5c76c89989c6f 0x40bc76686f30c76) (w 0x1a042408d6f0eca 0x1cbc4c78e3718c6 0x23e271bc9971236 0x1cbc25384cd19be))) (q (q (w 0x337c70c8c6299bf 0x38dc2828ec3031e 0x10f44b64cdf8e5e 0x10f639789a514e2) (w 0x1d8435a8591149d 0x10f410782131262 0x1cbc6e484fe841f 0x484680896c887b)) (q (w 0x246c2be8b692062 0x83c397895711f2 0x39d4665420f931e 0x1dbc827901c89ff) (w 0x26545068e3511c6 0x293e7538ba29263 0x38d4680cd3711a1 0x25c269bca731266)))) (q (q (q (w 0x21fc4b84cd199a2 0xcbe360832e90ff 0x18f6474863d12cd 0xdac76c86571171) (w 0x39442ee8fe710ba 0x1c0438182870382 0x40c415082a51206 0x25f446a83a101ea)) (q (w 0x29dc60a82370576 0xbc473486651c6a 0x1d844b8840514e2 0x448c15d89550e5e) (w 0x29dc52946c194e6 0x1b0639786c1124a 0x1eb415086971edd 0x29dc51f80f512fa))) (q (q (w 0x448c81a897311aa 0x38d44ac878d0e5e 0x45ba45ccc6714e6 0x2d6c53b49259432) (w 0x36bc45c89250e86 0x1a1c5d484a70b16 0x38d453982f10d82 0x1cbc3b08e6914e2)) (q (w 0x2866160896a9173 0x29c419791231829 0xa844ab4b5b8e5e 0x296c24b84d101d2) (w 0x4174090855f09ba 0x1d84397896d11f2 0x11c42df4e1992b2 0x44273ac5051c6f))))) (q (q (q (q (w 0x18d488a4e9981b6 0x141423d85be9d4f 0x1a0438d843c9d63 0x1cbc6d187870f0a) (w 0x3ace19f85c89b47 0x376275ec785228a 0x10f42648e411d66 0x1cbc6d18ebd0e36)) (q (w 0x368e06388b0887b 0x38fa759c6cb0de5 0x2ea639789b91752 0x5c71fc40306ad) (w 0x46145c0871b227e 0x2ea64dc8ba91cce 0xc22733c5912189 0x28ac4a14309862a))) (q (q (w 0xc5649b87b30d9a 0x24f44a98b6911e5 0xa5c0ac89469d7b 0x24da18ac3151d7a) (w 0x3ff44994ebd856e 0x16ca18ac3151def 0x3cee22d8f338a8e 0x1b344a98a2b0f65)) (q (w 0x1dc3f44a2b926e 0x45ec79ec3f108da 0x1ffc07a814122f2 0x3d2e2b485b11e26) (w 0x1e5463685751e31 0x19943aa88f31932 0x3d2c4688df31942 0x44744a385cd1936)))) (q (q (q (w 0xeec3668f1302b2 0x24cc2b489491272 0x3ff45bd89371456 0xc564a18945062a) (w 0x281a515c6392221 0xe4c8724f1986e2 0x26e430c893d1bea 0x45044a3835b06ee)) (q (w 0xc4418687c71b66 0x2a5c38c871b0ec6 0x244433d872f1ae2 0x39fa18ac315126e) (w 0x2a5c38c8311061a 0x32a6d9c67b1ae2 0xc4c6804df584c2 0x24da680c9371266))) (q (q (w 0x562680cd01061a 0x3d965d689471ff6 0x253439787850eaa 0x13548c58b8312a6) (w 0x3d043484f6f926e 0xc546808f6e9e83 0x7471a8c62862b 0x1d1c8098c2e9a03)) (q (w 0x2eb416d83229edf 0x3cc1ed4f77955a 0x35945d643db9e92 0x3d267fd89329acb) (w 0x250a1edc3db11e5 0x209c4274315862a 0xe6c1208f7703b6 0x31846d58aad1e12)))))) (q (q (q (q (q (w 0x117c79948278d32 0x26ac09281269b57 0x49e78f855a824b 0x156e34d839914d1) (w 0x3b1278fc65b1449 0x9047bb4f798ad2 0xf6a7bbcfd9155a 0x25344a489390ede)) (q (w 0x168418a89370f96 0x3b043ae8f6487b7 0x1dbc76285af0b62 0x254c4a489390742) (w 0x253426a87b91706 0xf6c2d083150f96 0x1ee45c18f13126e 0x168418a84d5126e))) (q (q (w 0xf6e34b86f0862b 0x1aa63ca82470d51 0x2532409c7df1025 0xc527b2c9370f96) (w 0x414270431596f6 0x3e9e51983930dfe 0x30ca7e6c7cb0c8d 0x3f962d885af0a6e)) (q (w 0x1e6a07fc0ff06c9 0x3ebc436501d8642 0x3e9c37d849f104a 0x43fa519c65b1466) (w 0x1f2c7134fa7871a 0x25b415c89569c4f 0x25864b0896ca05f 0x285a81acac5133d)))) (q (q (q (w 0x4002820c6571db2 0x353a800c6550cae 0x3b645a0882f0486 0x941b74b41a082) (w 0x23da6a7c3c9078a 0x191c17045858b0a 0x191e07687e885c3 0xf04270504181f2)) (q (w 0x413e79d8f4f0b62 0x138421485371951 0x41de2d885af1e26 0x41dc7a784611e65) (w 0x1f743f7904f00fa 0x118601080eb0fbe 0x3cce325837707c1 0xb8665782e10c7d))) (q (q (w 0x25b45368b591805 0x128407c87ec8c7f 0x388426e813b027e 0x18fc84f84e10736) (w 0x16c41708ac508d2 0xc5483783150e5e 0x25cc35c874e85c3 0x28cc7a58e3304fa)) (q (w 0x25b44c18ca31d8a 0x38843b789171312 0x3b0231fcf131e3e 0x40c42ba878b0732) (w 0x16bc7898ff70d73 0xe847108f1f0b62 0xc54170863f0ede 0x3c1c417463f8e5e))))) (q (q (q (q (w 0x24347bb8699109a 0x3c4c35c863f08aa 0x388478f85b10b5e 0x41bc17083a10ede) (w 0x427c51042e1862a 0xc5471a88e7120a 0x3b0231fc99912fa 0x3b1448290310aea)) (q (w 0x16bc789863f143a 0x285c4b289b70b62 0x5641d0876f05c2 0x1184250800885c3) (w 0x137427080210096 0x26710813f0276 0x11865b581c12101 0x3bd42b5855f0b09))) (q (q (w 0x419a170c2e109aa 0x2d6400445858572 0x1dbc1d082e1052e 0x18fe18a82e10572) (w 0xc5431f82b912fd 0x12ba31fcb6f05c2 0xae431f46b98c96 0x178a170c31505c2)) (q (w 0xb8231fc023004a 0x3fdc18a474f9632 0xb863a782e1032e 0xb8451a8fcd0f65) (w 0x2454467474f82b2 0x1f2c18a875112d6 0x2fa47268cca8f67 0x244c4b18a6712b6)))) (q (q (q (w 0x187431086190ede 0x3c1a467c7cb0c4a 0x113c09386f50d2e 0x16c42d78f131e96) (w 0x233c2b48ec51e3e 0x1dbc13e87cb0f66 0x56430c83150742 0x28d417086250c42)) (q (w 0x1d3c0ac896f05c2 0x1d3e4b6815912fa 0x25ca3d9c61d1205 0x17b2467c9830c5a) (w 0x22489c41b0832 0x1dbc47b856b0242 0x1d3c4bf82970742 0x266430e89968013))) (q (q (w 0x265c315898e8e9f 0x2658c8008922b 0x258e4cc8625131d 0xb8418a82bb0e9d) (w 0xd642f649658012 0x6c4dc8011002e 0x1bbc4548e41087e 0x1cbc13e87cb1c4e)) (q (w 0x1d4428989630cf6 0x17ec7834a338c32 0x3d2c09345fb893e 0x15a476285af1e26) (w 0x26942b485fb1656 0x266c4cc89571cbe 0xeec15c82bb1316 0x13543b789651466))))))) (w 0xb8418a85a10742 0x2fdc6cd0012 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,9335011868081342128215),(8,119860593524869),(10,1139537711398051893),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(30,7342691439533838475398),(49,13825794191),(57,4169432575156477370375),(71,109962438246537),(72,1080987069898621072),(82,4422080338314117699579800034803847),(127,3837377671029682577413),(130,10847153946333888954391),(137,116560313417877),(139,139653010940118),(146,119989355976491107170377732),(147,2515281262251981731506388558430236),(166,1126021967331434643),(172,139103724535895),(174,564563529583925776382690467982),(194,427876601364209684),(204,85771571437601),(207,631419243840446821342454792354),(215,247607957346947703477347958790),(216,161635054764071),(217,213861857525859),(225,1315079681447600132),(226,1315106069726666756),(232,8560320698774204096645),(233,810742502202318980),(234,1026919682631073957),(235,1026919682631049348),(237,161631296610310),(238,14351972260597132320786),(246,819750800968704134),(247,1035923583082487942),(258,1806001728584532012),(262,633898146676441616215547707565),(263,348491185451025536431644921554414159077463),(266,102266259734690),(294,860289795288826018),(297,348491185207636615142568535047250606555286),(308,837766848812695697),(310,5192923329946302326441720996429969),(330,1557204809251799307455576333873840956371238038955422548130),(333,92369446150165),(339,40134120751121),(353,8032148671856153285989410246230045),(354,348491185552484619823908299281495615570070),(368,9335011834545096630359),(384,32947139568993738032529436),(388,9445872508948314439842),(389,1076480171736342663),(394,9335011860384760733783),(396,3837287601237500936200),(407,9445881507353221144751),(410,633902378470275642222282490038),(412,139650796011693),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(434,3837377671029682503685),(437,11953868503918762827780),(438,11953940561512800755716),(439,11953940565911115702276),(449,1026937276964864197),(450,954875284611965060),(451,1026932878649892996),(452,348489191426497603892315798599155198771376),(462,12027736550504854519879),(463,12027664488512367419398),(464,712789),(465,12027736550504854511622),(474,963883583378350214),(475,1035941177416278150),(476,1035945575865442438),(487,118761551593493),(492,277332120402588641210264829996),(493,8892393620597372223599),(504,15053020595190753755202),(506,923326993851793540),(508,77077913371520365246292130),(509,932334193106534532),(511,77078319244940828349309135),(512,986377388634980484),(513,119860593524899),(537,38387453479846891496267846),(539,7933005284632488460420),(540,572019280922140745),(542,5192923325111779756711258466295988),(560,3837377684773577949189),(566,2271892346101135253292025345753104),(585,1071984270166769830),(586,468429892288651341),(588,3837341644433029382212),(593,13503584177088541343790),(599,8560320698775009566884),(600,981902380739747986),(613,118761551593620),(617,77380587588826833606058132),(632,999917878962077846),(635,1013428127551529110),(639,633901773933556344464419922082),(645,9445854497301805670601),(654,441403896880578610),(661,116561186054228),(685,4169432591651232735311),(698,6107619359),(706,1482921),(707,2555846082063747991168796903096350),(715,9335137998565105508516),(716,563007134804615245),(717,5152341173534631639017965820797078),(718,68725181653069),(743,92368775725188),(745,15436906723),(756,14228660308),(757,9445881522746383933623),(760,1062977070777794724),(763,1823994134176776196),(765,76473450457213843708584023),(772,5071206587893929989214439466221718),(776,9076770979995400183955),(778,123314344747336099095494722),(795,454892702778236933),(798,1080962877085319255),(799,486445941138726917),(803,15089733919008287145988),(813,8523702366),(814,2854842515467903103902172376971099351297573025),(815,1080973868241920017),(816,8560262142083443769477),(817,1144052860663316666),(826,13429734148748914294828),(827,13429788193594314162220),(828,13429788191944442740780),(838,1135039063399366860),(839,1135039063399366828),(840,1080994217999302828),(841,138554573168781),(842,1135037413527748780),(852,906210496653181138927253831743),(853,311994441502579288907440308268),(854,9408852905719019782279),(860,8449626716386238996644),(863,136352395354232),(864,348491518001450540639747718890650340368471),(865,1144046262788341966),(866,1144046262788341934),(867,1080995317645164718),(868,1144046262788145326),(869,1144045712428351662),(873,1639378441399312433),(881,631423775873356776761120276630),(907,1071984270166614182),(925,633902378359608698477062373582),(926,819740899927302175),(935,1035953271506673769),(941,68726724976693),(949,74357940935341591244529847),(950,100067639189659),(952,37782953708079925550268453),(958,37782916828106975730901013),(961,1148557008569901229),(963,140754468831420),(965,53332152991775),(982,1153061708313116862),(983,76171181775500138817142804),(985,1026887242541228062),(993,9224371949235441213587),(994,633902378470253114877692625053),(995,626471413245770012427306827944),(999,1153060609405649132),(1002,15033966688),(1004,1751936540138848260),(1005,138546787393569),(1006,1769950938648330244),(1007,1787965337157812228),(1008,1121526065091354820),(1009,1751958533056086060),(1010,1769972931565568044),(1011,3318039),(1012,1842008532686258180),(1013,486445941139333188),(1014,21763099804354644795244548),(1016,3252489),(1017,3318025),(1018,3350793),(1019,3219725),(1020,3318029),(1021,3186959),(1023,572010485097168925),(1024,3186967),(1025,3252503),(1026,25994340227052891329839108),(1027,139104663568468),(1028,3350807),(1030,3318043),(1033,1301576577401798660),(1034,3318049),(1036,3219749),(1037,3252517),(1039,3350821),(1040,3186983),(1042,3252519),(1043,38387859393793703528874071),(1045,3350823),(1046,14352044320389790793794),(1047,14499618272979467206722),(1048,1783483730447679532),(1049,14794766178158820032578),(1050,1819512527466643500),(1051,1842030525603495980),(1055,3285297),(1057,3350833),(1061,3350845),(1065,3350847),(1066,981901280825409620),(1068,3252549),(1069,3318085),(1071,3187015),(1073,3252551),(1074,3318087),(1076,14942340130748496445506),(1077,14647120165776485146642),(1078,14610298737421724516418),(1079,14757800630218742456338),(1080,161085299392611),(1081,3318097),(1083,3318111),(1085,105562915258500),(1086,1134987379439861884),(1087,5192925808548345784432679366262910),(1093,1080983771162443888),(1094,963850593599782998),(1096,100065357119620),(1097,1035947774888738918),(1104,1008886589873487968),(1106,981897982156111924),(1107,657604719426961424),(1108,77380587593325485431103688),(1111,7121303500047816564823),(1116,348491518001450539732610600796712038506583),(1122,981897982155816976),(1127,1080973873946501225),(1133,2150098844208105591415719610859524),(1144,2576143349063638848935083852873732),(1156,9335137992517186986129),(1159,32040223829836485148057604),(1161,9003056068993060839629),(1162,1026930679089143913),(1164,125908511531209),(1166,3837377668281373466660),(1170,1080990367828877417),(1171,8560329705973257527462),(1172,12953288732),(1173,76775645023141754001875113),(1175,106113341497365),(1176,9335061424720008970327),(1181,77380144857964065217847501),(1189,77078356160951919358484642),(1196,1153061709319676077),(1200,1031433179205279846),(1201,1035937878343884905),(1208,77380587633871627583520972),(1216,3837386685927331012676),(1222,72846082639502610793832584),(1230,46733808074805),(1237,119989355976491107170304004),(1239,8855473082259450224692),(1240,123705863938078),(1241,1080989267109290089),(1244,1031444175731146949),(1246,1080989268317249641),(1247,1116972980930379896),(1249,1026930678418055273),(1251,8412670170691841892436),(1265,1139529467276443669),(1266,1144046262788145329),(1275,981902380337037398),(1283,1008926177124515936),(1292,1144020419566616628),(1296,29139138748438),(1299,563003286044188704),(1301,9445818460256972906672),(1307,46732801212438),(1308,69827377741886),(1309,1315106070867517444),(1310,563009333223923780),(1311,1148524020670759074),(1312,69825297276990),(1313,9408852906269245710496),(1314,3837283095438514462741),(1315,46733271195701),(1316,9408812373322977894598),(1317,7564052382712138514580),(1318,572019281995743291),(1319,5192928265382676990855906528378902),(1320,9298240002412830990441),(1321,1080990369707925609),(1322,102265387180181),(1323,8043501078399339872396),(1324,40134322077713),(1325,51682885394454),(1326,1153061709319864533),(1327,17044376567828),(1328,9408852906269715611798),(1329,69827377725500),(1330,7969952822025367494789),(1332,495453140528439366),(1333,977386680309416008),(1335,12950091770787864870978),(1336,1148557009576796348),(1337,140204712665269),(1338,9335174030110970544343),(1339,9408979022453518377122),(1340,4464621033075656753200),(1341,54432134520902),(1342,3837377677628765970468),(1343,1017919075747807304),(1344,74357498236005668642955430),(1345,8523368657784919367830),(1346,69827377872990),(1347,69826371108947),(1348,4169459613797410512944),(1349,9002984002601856114889),(1350,69827377872958),(1351,9445881522748867313852),(1352,9335097462319832735908),(1353,8486529217774857560160),(1354,972894631259349140),(1355,1153060609002873020),(1356,139104663273524),(1357,262470492037476332793191841836),(1358,1153060609606721724),(1359,1139548159779283125),(1360,1153060609606557877),(1361,9076901584935490994326),(1362,1099002018566676628),(1363,32989308690452),(1364,1153060609606459549),(1365,262472608211103519599786893318),(1366,572019281996005438),(1367,1139529467276443796),(1368,8560262140434176327816),(1369,1153060609002676412),(1370,7969952819276588228755),(1371,1148522920622260386),(1372,140754468438125),(1373,69825498669118),(1374,77380587593335931865440464),(1375,1139532766213980314),(1376,46733808001044),(1377,45633759518740),(1378,508960090515644448),(1379,2271904730338006202848682145497134),(1380,9445881522749001547998),(1381,32039670540121858879045636),(1382,9445818456959444779215),(1383,623995533130310267332200071364),(1384,262473514794756239832910438404),(1385,572010484829143110),(1386,454914145604223049),(1387,2854839791214862071389220705360545453599637630),(1388,1139514621251829917),(1389,1144046262788087982),(1390,3984965149814021595204),(1391,75566866777478066511241399),(1392,69827377856604),(1393,54431530385428),(1394,76473634987712128990462130),(1395,436895898602479645),(1396,90713266470932),(1397,53332622934047),(1398,1026930679088848965),(1399,454914145604149268),(1400,9445602264932790042685),(1401,1080989267109322861),(1402,508960090381426720),(1403,314470321470415540720478142508),(1404,3837377684225433083974),(1405,9445818464106941382829),(1406,307042076661112988414421516332),(1407,1148555905367113890),(1408,16711688360),(1409,2039976),(1410,10133700616),(1411,508960090515308561),(1412,98966516178965),(1413,414377898519330836),(1414,37783101313563761207640132),(1415,10133700628),(1416,1026930678417760325),(1417,563017029805252677),(1418,1040433780048076967),(1419,105011884277870),(1420,12214607905),(1421,67625669853237),(1422,4169432588350818664516),(1423,8412616123096320614420),(1424,563009333223923732),(1425,554002134774620228),(1426,10804690952),(1427,68725651431484),(1428,563003285440069692),(1429,12885696545),(1430,4169419070955336572998),(1431,73753035317191154129543332),(1432,382843355278901268),(1433,92367500353631),(1434,46732801359908),(1435,8560320698775009263749),(1436,71333560125763489279221905),(1437,515045322516465967765447049350),(1438,900799097895395409),(1439,92368641007625),(1440,313080715180081920597080500675855549800514),(1441,105563586043937),(1442,69825297104947),(1443,436900846605959197),(1444,68725987065885),(1445,9445881518350417797303),(1446,140200686117036),(1447,15503720615),(1448,9224227824150620070042),(1449,9999482902),(1450,9445881522749001547966),(1451,819740900598718549),(1452,12214525975),(1453,633902378470181061683312074921),(1454,15503581351),(1455,463922444504735795),(1456,40134322061317),(1457,7379454296350136188960),(1458,2040001),(1459,8855256863845388984352),(1460,572013783363952671),(1461,29139205685253),(1462,62870636653085369849487502),(1464,68725651243059),(1465,563000534983155732),(1466,619044377583625474082601345044),(1467,1134975282328625239),(1468,68723033915421),(1469,11275083809),(1470,29139205799955),(1471,11275001879),(1472,1031443076219117701),(1473,1144031964371361887),(1474,75566940623001156706558099),(1475,562996686222671901),(1476,9076811516241478590614),(1477,563017031214342189),(1478,864776898751209525),(1479,67625669918740),(1480,9003056068993060806820),(1481,118761551200325),(1482,486445941139071012),(1483,72846304040972138493558980),(1484,562997787881807901),(1485,9445818464106941358256),(1486,1067478469435760787),(1487,9445872506202756776100),(1488,495453140528291910),(1489,4058752127208035762198),(1490,68725315903517),(1491,5132053813682349049980729400131716),(1492,633901773121796015282944852148),(1493,508963937397030929),(1494,572024230469492830),(1495,9445881518349344055471),(1496,41210733388109899868707539066578862216),(1497,139650863194285),(1498,1121523316177813670),(1499,901257829432703996034072281156),(1500,74357239914028594649227462),(1501,9076811514592278274246),(1502,1823994134915096582),(1503,972895730301067411),(1504,8301904131262011048076),(1505,9408965501208202059959),(1506,74357239909522245437104278),(1507,869298643609600157),(1508,8412616123095850827796),(1509,495453140528439334),(1510,12885614615),(1511,1148550411231887567),(1512,4464621031974131597329),(1513,3837386689776091471910),(1514,8781695141208258961583),(1515,752161617890566242),(1516,9445746397715199697041),(1517,4686026999605779816518),(1518,9445746394416463552672),(1519,77380144799408473029337248),(1520,9445746396066469306528),(1521,563017031214735420),(1522,9076870067985174544455),(1523,463922444504735766),(1524,633901773564567404400195633314),(1525,572025877991768095),(1526,9076843046387410083975),(1527,73753035317191151377784965),(1528,77380661366797577248817318),(1529,887266306565939208),(1530,508963937397014545),(1531,41543364945224170678500901443360702644),(1532,8302021240249378193558),(1533,9408852906269715513494),(1534,8892371100950437871782),(1535,73752924623199418436657316),(1536,1144014369299554366),(1538,9445818464105330507885),(1539,70126220906302428157116551),(1540,4686017992406793510960),(1541,14315123807345938309124),(1542,72846082459336082153635976),(1543,544992186539229222),(1544,131400163344446),(1545,9408924972108614082722),(1546,1139516821281816738),(1547,810717758291107892),(1548,9076870068535266418886),(1549,604184865318429917036764512392),(1550,77380661380303427321823394),(1551,9261364533069014925476),(1552,6493974569610130817105),(1553,14315051745353585434628),(1554,4612172464368527310884),(1555,454914145604149277),(1556,4169432588350818648072),(1557,53332018757661),(1558,382843355748802580),(1559,9445881522749001294014),(1560,869296994543485073),(1561,123314603042287727034376258),(1562,69826371133531),(1563,4169459613798752714829),(1564,9261373529272213880982),(1565,436899747496984607),(1566,1010193228048634083570570797104),(1567,869296994879152144),(1568,869294794445389840),(1569,9408979015304142626978),(1570,50583642480660),(1571,10805764116),(1572,53332421550148),(1573,572017632325648415),(1574,572010485097603104),(1575,9445881522747390746814),(1576,4501460462632102674469),(1577,106115690905630),(1578,436899197338517535),(1579,46731391918099),(1580,1035953272043544681),(1581,9408812373322977894601),(1582,72544293960492768682025108),(1583,572019282063188035),(1584,572019281996062790),(1585,119860593524928),(1586,34155991781788153232621605),(1587,1148557008100139191),(1588,1067415241476603984),(1589,508960090381459488),(1590,69825297080351),(1591,7932996253789706584092),(1592,4685981960860727042128),(1593,4612194982366664212548),(1594,1135032458007085123),(1595,563003285440167968),(1596,572025879736918076),(1597,534854480019712092008292262036),(1598,1139528917520556180),(1599,572024230267822139),(1600,68725651243067),(1601,69827176046639),(1602,262473817100029646078455365636),(1603,69825296998447),(1604,307042983687519092713074475052),(1605,1040453574143418569),(1606,572010484829044787),(1607,25390246441303524251942918),(1608,9076798001594171465878),(1609,9408979023553701462238),(1610,11252991316006586122306),(1611,633901773527669405504108732564),(1612,544994935452770340),(1613,3837386691975785865248),(1614,77380661380308928101482672),(1615,486445941273698372),(1616,9445872513898264404125),(1617,141299458998384),(1618,307042983687532610109160570924),(1619,468429892825489444),(1620,20605184100368234123130393486312914948),(1621,96114288681857373186670622),(1622,69825297096763),(1624,141295700902000),(1625,3837386693624248025165),(1626,1071983720276877513),(1627,468430992873545735),(1628,1098996520874180756),(1629,1022376496021151780),(1630,572024229395554336),(1631,4501496501875354517541),(1632,4612172464368527114300),(1633,108312969494662),(1634,468427692459982865),(1635,74357461157846294518423702),(1636,1040449725718405270),(1637,77380587593330982787858601),(1638,4990022472863264925714901640593543),(1639,454892702778163205),(1640,633901773675297423282633539696),(1641,572024229395554366),(1642,69826370846779),(1643,65894390187793823386845316),(1644,30225949719762040749342724),(1645,2271899778577775274351287710793772),(1646,2271899778577775274351287710793789),(1647,2854839791214862071389220705324510058772422743),(1648,8560262138234951237713),(1649,77078097884011393944461478),(1650,8892375605650314944687),(1651,9408947493957323702462),(1652,7969961829224622252167),(1653,9076798001594171441302),(1654,76473561164678446676459677),(1655,77078097884006443927306402),(1656,3837377671030823256069),(1657,633902378470248625024578281678),(1658,116004785676310),(1659,633901773564495349554197749813),(1660,70126220906306276918108296),(1661,72846304000439192561197192),(1662,633901773564567400001813487778),(1663,53332488609824),(1664,77078356034835737501859868),(1665,9408979023553500029150),(1666,468422194901835797),(1667,122408425186410819356295234),(1668,119688342092277903713206338),(1669,1085473625552068770),(1670,9076798001593969074199),(1671,70126220933327874010955926),(1672,1135007168165814357),(1673,37783101295547713162223684),(1674,959366236432547868),(1675,3984965149814424215629),(1676,7859209291242790887558),(1677,968391031363379333),(1678,70125667467949770584162437),(1679,70125667463443971732283528),(1680,609136625549358428175966994566),(1681,5132046386948807711423298992128176),(1682,73752444949314404689027219),(1683,633902378359595187678180262094),(1684,4612231016111485501508),(1685,65289669010057028514799751),(1686,572025879736934462),(1687,8191327264457543311495),(1688,77380661420849022000152751),(1689,9445881522748665798861),(1690,8560262142083442728969),(1691,9408979005408537804887),(1692,15053002578593220976646),(1693,1842000837849948164),(1694,4612154448320548937801),(1695,1067478469435760772),(1696,807168341448901064183173947460),(1697,3837386682078973206596),(1698,12027664488512367419431),(1699,68726255427661),(1700,68725651497020),(1701,468430992672694351),(1702,864784046986764425),(1703,802216581217963559589350285382),(1704,436893149621911583),(1705,1148538315999994054),(1706,88255422209552704338296836),(1707,55531511914501),(1708,9408961004756541432034),(1709,1076486768202145926),(1710,122608969900183),(1711,119859250946199),(1712,92365487071319),(1713,53332622778385),(1714,4685981958111276752969),(1715,77379554490087314904653984),(1716,572025879736934494),(1717,1035950524204638342),(1718,77380661420846272550281435),(1719,9335178535360469500129),(1720,1153060609606951141),(1721,3837377677628094857224),(1722,77380144830940816776732848),(1723,74357719601440902302277839),(1724,1067410293070250052),(1725,1080989266169765993),(1726,131404995559591),(1727,9408979023553499766974),(1728,896308694622478468),(1729,53332488675359),(1730,62128917282833),(1731,4990042280206309504225034221305990),(1732,508963389319012425),(1733,1035937876733272169),(1734,9408924968812025217169),(1735,1080990365681393769),(1736,1139516821281767452),(1737,1098998719897436308),(1738,73753367372096930460377261),(1739,1080973873006977129),(1740,348491185593042021365462534931818461454389),(1741,9076770979996407218326),(1742,959366237707739270),(1743,869287097865052176),(1744,1148557009576534173),(1745,62870636630557474967060496),(1746,572019281391935567),(1747,2150168177918503742550628840783876),(1748,10810269458237556883522),(1749,508960089374457885),(1750,139649251811423),(1751,1031448024021876937),(1752,1035925232349929606),(1753,633901773675301929082827579560),(1754,7969961830873688367239),(1755,508966138433806372),(1756,563003285842878496),(1757,1013428127551529153),(1758,77380144799411771564171424),(1759,52232909922324),(1760,131404458352765),(1761,5704802357),(1762,75566940623003906559590578),(1763,2150175606465360032561454028734468),(1764,1098997070630109317),(1765,1121515068766961797),(1766,29139205857302),(1767,53329870954518),(1768,436900847075713053),(1769,9445818456959444771017),(1770,972894630990553221),(1771,544997683828957251),(1772,1153060606586691772),(1773,9335137992517187010705),(1774,14227628085),(1775,9076883578784056991945),(1776,9445881521099398504670),(1777,69825498636355),(1778,1013428127551529120),(1779,8781695141208057897161),(1780,5839020054),(1781,9445881514501254799550),(1782,9445881516150522241214),(1783,8523368657784919343254),(1784,1067452079008948356),(1785,1153060608667033757),(1786,7674566190327676338225),(1787,8449581680390569533588),(1788,633901773564549396599896875030),(1789,17614238560735380151456110419145769004),(1790,9445872513900345172173),(1791,9076770979996205965462),(1792,1153058409308528856),(1793,1076417492459208774),(1794,9335174031760842088664),(1795,9445746397715199697053),(1796,9076798002144061571207),(1797,122608030015634),(1798,1080994217999245484),(1799,9335137996365948010660),(1800,1153045214162190431),(1801,9445872513900344877253),(1802,9335137999112780685444),(1803,77380144857964063808102545),(1804,5192928284427280458882482612920380),(1805,1139528917520589001),(1806,62128917299217),(1807,72846340893922941463986312),(1808,6308945987),(1809,1130525566757953671),(1810,8302034751047589240992),(1811,76473450484245892672528553),(1812,1031448024021803156),(1813,9445881507353825304784),(1814,1098997070629601427),(1815,9003051565391419875492),(1816,1139534415481462938),(1817,77380587606848377397297314),(1818,1148557007496159389),(1819,9445746397715736682697),(1820,1153061706366836926),(1821,4990022473165680938140083596443780),(1822,69827377520690),(1823,65894242622850078675615876),(1825,8781695141207319584934),(1826,62871706577752443885592712),(1827,72845344589573134576918664),(1828,77380144848956864620781744),(1829,1062977070777794597),(1831,4990042282019735149658621567631494),(1832,544994935452770371),(1833,9076622340864584368191),(1834,9076798003793396162710),(1835,70126147096801536703266948),(1836,72846340934460285912645768),(1837,1139543212245655740),(1838,7932955736241568268438),(1839,140204713058533),(1840,13503584177088541343783),(1841,752158319288533062),(1842,4501446951832146714645),(1843,1148557008704381135),(1844,1148557009039925461),(1845,53332152967199),(1846,98967322140813),(1847,4464607518428148342854),(1848,1581123),(1849,67),(1850,9445746397715535356105),(1851,9408911461862038323398),(1852,589329584920792349826102902918),(1853,15053034108739421585474),(1854,9408924972109151125670),(1855,604186074354943536044875022504),(1856,10847153946333888954374),(1857,1040457421293019305),(1858,37783433377475084505653318),(1859,31435650401713008532832279),(1860,1139543212715155613),(1861,74357498236005667501957255),(1862,77380587633871624294744226),(1863,563017029805056045),(1864,436900845800644625),(1865,819724958082719817),(1866,563000534513369133),(1867,53332622835729),(1868,810733704968315012),(1869,1031442526463664276),(1870,544992186538844167),(1871,76473782561670205083631636),(1872,4021858626415561875526),(1873,2150158273189152981948456065581074),(1874,9408852906269715120199),(1875,631419243951253386574278500514),(1876,572025879535558743),(1877,15944260919304),(1878,262474421489161483201370275844),(1879,1031441426750709908),(1880,9445746397715535339721),(1881,5192925804921273132636621099106478),(1882,508960089911697440),(1883,103913848479780),(1884,1130537661184376980),(1885,118761550553109),(1886,12282405032),(1887,1153045214162182304),(1888,20605184100368234344513846969725632540),(1889,9445818456958840676512),(1891,122609573044256),(1892,954875284611965093),(1893,1153060609002537133),(1894,9335137996365679403184),(1895,1139534415213011092),(1896,5839044627),(1897,56630687899667),(1898,633900262407274883261499343008),(1899,4058752127208774099017),(1900,495452590638293065),(1901,77078356151936474907336882),(1902,9445818456959444754633),(1903,54432000286740),(1904,161631296610313),(1905,51682885648403),(1906,9445746394416664813725),(1907,8892344070555641061533),(1908,463918595878494230),(1909,4169432590551519699012),(1910,508962288800735305),(1911,73752334255334215948738708),(1912,64383048432322900221247622),(1913,1148538315932745878),(1914,139652338819167),(1915,1376308),(1916,9408852905719624155286),(1917,53332421533776),(1918,508963937866604583),(1919,1139534415213011140),(1920,508966138500735047),(1921,999917878961578119),(1922,1040455223679312073),(1923,69826371084375),(1924,69826371051551),(1925,30830486416546749686530052),(1926,1013429776952729733),(1927,77380587633871627583324333),(1928,124808865546388),(1929,53332622811168),(1930,7859069666459330330756),(1931,1204384537726240838788763832915610642992709676),(1932,67707889638215354966122592),(1933,4685896367176086364180),(1934,1035953270835585129),(1935,17046528094),(1936,262463237744553761983627837444),(1937,1747451633954234372),(1938,76775645023141753464930473),(1939,65893393982524857099894924),(1940,8892402627796626940069),(1941,30225580658762184805916678),(1942,3910970977696532979718),(1943,4169459613798484222000),(1944,574474000446768720772995268740),(1945,69218862422772157221511304),(1946,77378373754336014173970577),(1947,999917878961954963),(1948,10469253137),(1949,436891499951816733),(1950,152464114477142015958780081212698168205318),(1951,2150173130585465956269840052797468),(1952,633897844408075202315341512864),(1953,9371756706103030153236),(1954,4686022496006420889679),(1955,32644834507263269157642261),(1956,12953387060),(1958,8560329705974398263431),(1959,119687567288493311217205314),(1960,68725181423645),(1961,77078245444448234050519202),(1962,262470492295739760873408970758),(1963,7969952820925856006277),(1964,69824827506719),(1965,1071983720276615337),(1966,9371909829592087273534),(1967,963883583378350217),(1968,1148550411634647206),(1969,9076870068535266394247),(1970,141304224088176),(1971,17043772547080),(1972,17043906764808),(1973,46732801130504),(1974,309519165997544756919495245870),(1975,9445881522746383851692),(1976,427876601297010705),(1977,9445746394416664813713),(1978,9445881521099197178046),(1980,572010484829118496),(1981,8855464099249048592480),(1982,1139534415213011077),(1983,3394583752918373408805),(1984,1315079681447600149),(1985,468429893160902701),(1986,4685936917166730846270),(1987,609136020754362200886062203080),(1988,68726725238869),(1989,92369446412309),(1990,279808000370424893023302664236),(1991,69827377856572),(1992,4169428084752600719433),(1993,257522661627091300586346299396),(1994,21104030009139818081447655068085469228),(1995,633901773380099960905394462740),(1996,4058752127208505663561),(1997,572010485164728400),(1998,4685981954812607651913),(1999,279807395833728110513388732462),(2000,4169450606597887303728),(2001,454910297112125460),(2002,454910297112125493),(2003,18777495625972224684301243085677051908),(2004,563003286044237904),(2005,2150158270771006118239077111218180),(2006,68723436593188),(2007,572024229798355023),(2008,454910296508039221),(2009,21103644603738431038246131261432184836),(2010,572013783632502857),(2011,212945635988693620552458354692),(2012,3837359658831538552840),(2013,31435797993689342836023328),(2014,8302034751047320469649),(2015,68726725271643),(2016,1842020080779714564),(2017,140754468831293),(2018,2150158270771006118243477641109550),(2019,37783396483986388941447241),(2020,508967238012370989),(2021,119989097659022580941733892),(2023,436895898468458528),(2024,4612235519711716900941),(2025,1139540463197888669),(2026,77380144857966263972266129),(2027,554003234286264358),(2028,4685981958661636603942),(2029,468430992672546863),(2030,4169432579004164341805),(2031,119989023840511190087385094),(2032,508963938873499696),(2033,9408979023552627589310),(2034,1010193228122421062063626649629),(2035,123616465476733269268643844),(2036,572025878461669447),(2037,572025877991931983),(2038,2515281263158786803703400460992540),(2039,47830836420628),(2040,12839492374438441771036),(2041,15089760920264280948740),(2042,68725584339004),(2044,123315119627687931564097602),(2045,12953493672),(2046,1482920),(2047,5132063715993626837453504102244500),(2048,131948576833616),(2049,869283245211238428),(2050,10847153946334090280966),(2051,1148550411634647238),(2052,4612176961917619044372),(2053,37480611392548597035008028),(2054,633898145016045481903791554720),(2055,9408695262138332397718),(2056,139100905979932),(2057,140200551833772),(2058,139650930237566),(2059,9408663734191759081622),(2060,9335137994714801275044),(2061,2028451434957481429006789376000004),(2062,572017632124198943),(2063,77380587593330981645754388),(2064,141304224686176),(2065,1139536611148849264),(2066,307042076661112988413951754284),(2067,1148557008503029860),(2068,141304223744096),(2069,21103604058727170984022080847278866470),(2070,9445881521098123124919),(2071,12886286388),(2072,47832312832029),(2073,10810242428942808555524),(2074,8855301899841662689312),(2075,9445872504003733594313),(2076,9113790580479540109508),(2077,1157564204669861984),(2078,9003096605238333579460),(2079,626467786025566774630070681732),(2080,1842008535035191302),(2081,1135026966690889852),(2082,1581086),(2083,1384478),(2084,17047232638),(2085,17047036030),(2086,12886384809),(2088,122105677222651654631161873),(2089,106114953060404),(2090,9003096601389706879145),(2091,1085493417432424617),(2092,170158797597617918186886011465999340421166),(2093,119860593524904),(2094,9445881521098123042988),(2095,100067638419477),(2096,67623992074276),(2097,468430992873914404),(2098,1080962874132307989),(2100,1144000075715502100),(2101,8375384825945595355204),(2102,17593662578695),(2104,1474612),(2105,2080894),(2106,14462715784781162397702),(2108,9408884439714383716527),(2109,88255274419400942188396548),(2110,4612109407376003186714),(2111,77380144857960215047700649),(2113,869299743725289634),(2114,6161784539901053427806),(2115,1842018981268070406),(2116,572024230469156911),(2118,69825632911422),(2120,490925348289396781),(2121,9335137992517187395744),(2122,141303419248764),(2123,4685981960860726591535),(2124,105561639870551),(2125,11732521078685365026839),(2128,10773348928149528936452),(2129,107),(2130,628947897750361596845895303334),(2131,633902378470293668715352744098),(2132,307041169819187842248950194204),(2133,9335097462319832473769),(2134,74357830281905344559308966),(2136,1139548160853319905),(2137,3136252770842604445716),(2138,9408979023553500029118),(2140,4686022496006420889647),(2141,4169459615997977010213),(2142,563003285440184340),(2144,1076490610653593680),(2145,9335128966624020021405),(2147,31435797993673398306627605),(2150,4685981958111746515017),(2151,77077839584549018143350918),(2152,1819509227992162308),(2153,3136216737647807332357),(2154,1112516666678870180),(2155,2535563671855448907461402672087084),(2156,3726688205987186515988),(2158,9445818456959042035872),(2159,77380144848956864352297136),(2160,572019281996005467),(2161,20605184107795874617124120365495451668),(2164,37480611392548597034950684),(2165,37480611401557445557133340),(2166,136352395239544),(2167,249),(2168,168798831488399070400004514319924462108700),(2169,495453140528324615),(2171,963883583378350223),(2172,9408979014204631015586),(2173,5192928284428645743144262272819362),(2174,53328394502164),(2177,46731324792854),(2178,633901773675297423282633539776),(2180,77078356138428975969476770),(2181,8449473569807236481158),(2182,77078356138431724748464290),(2183,851279296895164548),(2185,74357498236005667501695111),(2186,631419546256495266526410383522),(2187,16644579448),(2188,126456790589542),(2189,15436619878),(2190,1035953269896061033),(2191,626470202548869286095286640745),(2192,139650930122878),(2193,12953395363),(2194,1581219),(2195,123158255706208),(2196,140754468757692),(2197,42540427911505465924779328036943560866),(2198,131954348728432),(2199,4464621033075992297545),(2201,77380587593308440987287714),(2203,1103503969194827933),(2204,77078356138405333248000157),(2205,5132071149981424160061995609325730),(2207,1153060609606852813),(2209,20605326116852563957543899932555493420),(2210,77380587633871627583520977),(2211,7084410015749225414812),(2212,42041541452770861791971978035911262340),(2216,40134322061329),(2217,1130507972356915350),(2218,1139544861982875836),(2219,4169459613796068098093),(2220,1013429776953188485),(2221,18777455061154226417482990611476201518),(2222,1026930677478531177),(2223,954878033323925636),(2224,30226134187202777844858884),(2226,2854842513474000280329566383196065650500247714),(2228,8412417925680926089244),(2229,631419546256301607894142754978),(2230,8855473082812024692841),(2233,3579091728801565245449),(2234,14228455511),(2235,29139474219027),(2238,8560320698775210991749),(2241,77380144830941916288123055),(2242,1139529467276009619),(2246,9408979015305484837026),(2248,92364815466516),(2250,8523233532201361793186),(2251,7859159740101682143365),(2252,1040457422299799716),(2253,9335083949870810767524),(2254,508963937866588197),(2257,1026935627428962436),(2259,8560329707623531487365),(2262,14905446626656480772125),(2263,2150185501824502583400235148558340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719862,get4 s2719862 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719862 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec4b2c2b902b1 0xad22fdc3150012 0x28ce390871303e2 0x1cbc7888eb70f11) (w 0x18844cc4a358e32 0xaec0044a67933e 0x17ec1708a67062a 0x17ee0de8a3485c3)) (q (w 0x29b64cf8627132d 0xc54004896505c1 0x37e2170c9430013 0xc5676e855f19ea) (w 0x1d4449b8d991265 0x24d475e82e10f92 0x25967e0885c85c3 0x23ca01bc03703a5))) (q (q (w 0x34dc4a986991e12 0xb861708937129a 0x25ac4d78f0911e9 0xf9c02f83dc91eb) (w 0xb86170894692d7 0xb844d7d1271329 0xcbc67b4b6f8012 0x1cbc89182bb1c66)) (q (w 0x3a4c4b9432fa242 0x414a197c32f0576 0xb841978c038582 0xcbe004902116de) (w 0x84415d82950b3d 0x13548918e330cba 0xb842e987510e5e 0x3b0c83f82c1088e)))) (q (q (q (w 0x9f419785051dba 0x2dbc004902105c2 0x83c66f8ad6852b 0x161448d80092042) (w 0x83e14a8b6f05c2 0x248108bcd0629 0x83e5b78295041e 0x27341c98c611261)) (q (w 0xa560048a011412 0xaec4b990cd1305 0xa543e686c12242 0x35942be8902862b) (w 0xc5450889cf142a 0xa5614a87cd0d82 0xc56004912705c1 0xcbe34c8f091201))) (q (q (w 0x33442af882710fd 0x16165ee85c31d7e 0x19763e686c120d1 0x4ec41384d918c1) (w 0x6a432e82970c7a 0x1b043978585031e 0x1f3428284d301d2 0x3c244814295852a)) (q (w 0xa545088a150d32 0x1f3436082c111ea 0xa5610782e1062a 0x29c417882971c31) (w 0xc5600489950e5e 0x39a44b8841f205e 0x244ca872f0ec2 0x39d4758910489a7))))) (q (q (q (q (w 0x209c866855f131e 0x267c39784d3134a 0x134e4cb8009132a 0x40a434c8f0911f1) (w 0x83c14a899f09a6 0x33c2107c2e10012 0xe6c270429580f2 0x128477144d38246)) (q (w 0xe4c7698f9289b3 0x18f60d38fbc8b0b 0x42c232ecc5f1375 0x13fe366902309fe) (w 0x13fa360cb5b1171 0x1c7c35c44ff8f92 0x392466546b99b5e 0x408413e8e27104f))) (q (q (w 0x21fe4ca86450cf6 0x282419780091261 0x3402197c00910fe 0x3dbc82e90310b16) (w 0x2564343896d11f2 0x13fc3b08e690d82 0xcbc82580092052 0x117403c83c890ff)) (q (w 0x76c411882f0fba 0x1be432c87970482 0x43cc7838ed70c0a 0x2da448386990872) (w 0xe4c769887f0cba 0x263a43fc32f09fe 0x13fc360831506ee 0x2e9c0e686b8862b)))) (q (q (q (w 0xc544d289d91173 0xa5c004872f2052 0x23d6896899e862b 0x23d434c8f09208d) (w 0xcbc27f887f062a 0x13fc3608a18862b 0xcbc0049029205e 0x26170820f062a)) (q (w 0xb044b38c171ac9 0x267c84c8d648d83 0xc5419784ff0d82 0x263c0e586b88d83) (w 0x22e44ad46b992ae 0x2436086b90582 0x83c197872f062a 0x45b445c400985c2))) (q (q (w 0x1cbc0048a67124a 0xb84107832f09fe 0x2488c82e08013 0x4fa004c0091332) (w 0x2d42107c1210322 0x1ac1da42e1864e 0x138218ac60d0c1e 0x564004432f9f4e)) (q (w 0x13fe4d789428013 0x17da35ccffd0011 0x22360cbbd16c2 0x2482686b90582) (w 0x9440fb40098d72 0x1ae6581894e8583 0x95c30584450d8d 0x1eb438d915309f2)))))) (q (q (q (q (q (w 0x13ba305c7470f56 0x85243fc58f0a02 0x1da4672860d041a 0x304c7ba87190ece) (w 0x83619687bf0d5e 0x400245cc1a70b89 0x1eaa47aca1f08c6 0x163c64549318562)) (q (w 0x259e2a0877a92af 0x13ba508c7b71d19 0x306250cc4a509f6 0x1f447034a718d62) (w 0x60e0c1818495af 0x39ba0c2c49709f1 0x12f232cc6590cae 0x10ac53d4ac39586))) (q (q (w 0x1ac0f64a7b9a96 0x33ca5a8c60f0c1a 0x5a40a94b5b8f6e 0x1025b0c0e305c6) (w 0x82c119822f14aa 0x1a441e683d506aa 0x1c1c39684ef1c12 0x38c5b087850f0e)) (q (w 0xff44548490845f 0x36bc8a243d587ee 0x129c3b183d5090e 0xd8430f8c9e9153) (w 0x272c4f989f10c3f 0x381485886e514ea 0x19941fb83fd0922 0x2dbe3b187270f02)))) (q (q (q (w 0x142c39f874112ed 0x142e3938487228a 0x1b9453a83d513b5 0xff4285849116de) (w 0x1d8c393878107ee 0x22a639788a887ab 0x8bc109c21302a5 0x46b446d4a7581c6)) (q (w 0x1dc13185f716df 0x28840a086db008e 0x189c1058153019e 0x1a4429889f1042e) (w 0x1e1c386872d0cca 0x26b447f83f70f0a 0x257c47089f913ea 0x2c2419f87631542))) (q (q (w 0x1d8c4c98aa10352 0x16fc22785c3031e 0xa944aa49f58742 0x45142f982f1037a) (w 0x1d341e683d30f0a 0x13c458487070e26 0x6b453a8aa109e6 0x16fc24484870b86)) (q (w 0x8bc38384f2879b 0x6a40b4891b0f0a 0x27d42558e31079a 0x121c2e1876307ee) (w 0x31a43c343d38b7e 0x113c2e183cd02d2 0x1a6431083a1117e 0x122446388c31196))))) (q (q (q (q (w 0x3c1467985bf090e 0xf4c45f84ab1c62 0xfdc1fe84870912 0xf361d085bf0ec6) (w 0x54c2788013076d 0x3e1a1e9c2e316c2 0xf4e1e987850e0e 0x1ec465c0fd0281)) (q (w 0x255645f89cb12be 0x39e467281b70429 0x13bc704812f076e 0x1a0c37286df1caa) (w 0x44a43c287870e0e 0x12ac718814f02d2 0x5342df85c307fa 0xe844aa49f58ec6))) (q (q (w 0x63c0d68aa913ea 0x12343b183cd0b86 0xacc30749558b7e 0x44a43c386e50dbe) (w 0x38240718b61025e 0x38c41e987491caa 0x29d63b183fd0956 0x2e9e2e181a90b7e)) (q (w 0x1ec31583610795 0x2e9c45f89f11396 0x1d8c858848d12aa 0xf341d085bf089e) (w 0x2e9e1d0899292ab 0x1e1c105872d0d21 0x38c5b081530f0a 0x38c41e987491caa)))) (q (q (q (w 0x6ac0d38ba70956 0xff41e689550922 0x170c2df876307ee 0x1cb453a8690879b) (w 0x54c3c287870416 0x1d2472a80e316c2 0x1d8c1fb83fd07a6 0x38c425585bf0b86)) (q (w 0x69c4fa849087a7 0x170c1fb83fd07a6 0x12341ea43d38b7e 0x27fc3118c7087ab) (w 0x27e4700873b13e6 0x199411883d50d22 0x272c39387850f02 0xfdc1fe83d313f6))) (q (q (w 0xe842df844f0ec6 0x1d344c243d5879a 0x12ac718822f09e6 0x121c285892d13f6) (w 0x170c3b183f707aa 0x8be1e683a10b7e 0x276c4e4812114b1 0xf3645488fd117a)) (q (w 0xf564c880091325 0x16fc0c783cd0356 0xf3611783d30b86 0x2abc29882e314a9) (w 0x24fa1e9c763094e 0x1d4c37291450c92 0x25d2285c7810b7e 0xf4c4f4850b0e82))))))) (q (q (q (q (q (q (w 0x1d8c1e688070f0a 0x6b21e6c22f0b86 0x170c2988169067e 0x1e142df83cd0912) (w 0x40c44ae41698ec6 0x23f446f81ad1542 0x142e0d4899087a7 0x12ac1e9c9db07a6)) (q (w 0x22a42e1876302d2 0x8bc2df83cd0912 0x2d8472a83d282d3 0x1c3429887070b86) (w 0x122445481690ec6 0xf4e11785bf079a 0x40c40718e5513b5 0x142c47e88df02a6))) (q (q (w 0xf4c3c386910416 0x1c343968a990a62 0x122445481690e0e 0x16fc11783cd090e) (w 0x5a63b183f70b86 0x4ec0748fff1321 0x124428089db0242 0x6543a883f707fa)) (q (w 0xf22117c169117a 0x1ec1e6c13f1a1a 0x8bc2438ed51392 0x1d440b4844f0b7a) (w 0x1fa2117c8bd032a 0xf4e1f8811b023e 0x1712324c13f16d6 0x8be296822f0a16)))) (q (q (q (w 0x1e14285c3131321 0x8bc298870d0a5b 0x1c1c296422f8ec6 0x30a117c763045e) (w 0x2c017852d8162 0x81c1148233022a 0x1e1c3968691192e 0x69c484850b0f0a)) (q (w 0xfdc1fe88fd045e 0x8a63b18aa9029a 0x18744f390b113bd 0x35c44f3422f8c42) (w 0x14044e489c70c5a 0x8bc4f0815913b6 0x1d8c55481690452 0x13ec65083d48453))) (q (q (w 0x8a60b487630452 0x25dc117c2bb1281 0x11c03c8fb68a17 0x1b9609d81410542) (w 0xb8c118850b0635 0x129c3c287810a62 0x8a43b189db0e5e 0x237c81888fc8637)) (q (w 0x8a418d800912ba 0x8a454f83d48453 0x17a44c842298ec6 0x5a411484fb0637) (w 0x1e1c3968f408453 0x6ec39247278f0a 0x65445b41b98372 0x64109473b91f2))))) (q (q (q (q (w 0x1d0603582b48427 0x104200812d1999 0x1e14396838303aa 0xb9c17182eb0146) (w 0x1d8c1fb81530416 0x75610984ab0e9a 0xbae8418cc70429 0xe0e49e8b3f0281)) (q (w 0xaec4a782291612 0x2a840c781ab0352 0x5a428085030ec6 0x1e1a114c7cd0b12) (w 0xedc17586830622 0x38c0a880e509f2 0x124404781d50026 0x12ac3a683f707fa))) (q (q (w 0x7563b18aa10226 0xabc3298e79076d 0x44a41a4872d0026 0x9dc78786c902a6) (w 0x9de103820b0622 0x54407282eb076d 0x3d02072c3fd0026 0x54c171878704a6)) (q (w 0x139c13b908301ca 0x2f0c3a683f707fa 0x7546ed85030ec6 0x13ec28085c50576) (w 0x16243e68e3102d2 0x54c171872681cb 0x39427c812b0562 0x1d8c1fb81d51bb6)))) (q (q (q (w 0x13ec255874d1c62 0x16242e281690a02 0xd22072c7cd0576 0x54668586832106) (w 0xbc195800b0a59 0x1a4404d8c31022a 0x5442488c5d1e82 0x3f4c0a787850e5a)) (q (w 0xff4072814d0626 0x38c43b18aa107ee 0x17140b4850109f6 0x282072c5890f9a) (w 0xc4c64b81771212 0x6e408a872d0426 0x3941048019001e 0x38c43b18aa107ee))) (q (q (w 0x5a427d84ab0e9a 0x39611487cd0b12 0xe840a7c009127d 0x6e62c5902c82a3) (w 0x8ba0eac1511281 0xaf435f40e581ca 0x82415d81508413 0x2410440e581ca)) (q (w 0xe9427741518a56 0x3df40888aae8453 0x100a13bc4a509f6 0xc4c0d48dd91d7e) (w 0x247c27d8eff04ee 0xbae3e680191242 0x33a466b8bbf06a5 0x3bfc7be843d1c36)))))) (q (q (q (q (q (w 0x3943e684a509f6 0x1634849443d9282 0xbac21e893e8a07 0x10f60728151056e) (w 0x1e1c5cf8311006d 0x11ec1b98687084a 0x163471b40378f9a 0x286479b8e3a8a57)) (q (w 0x13ec7be8ba90b1a 0x3944a0874d094a 0xbac21e893f0f9a 0xaec0a880e5056e) (w 0xbae1b08c9e82a3 0x8b62f7822d1cfd 0x54421ec3a11281 0x1404114452d8576))) (q (q (w 0xd0c3c342298b1a 0x3cdc33083568687 0x11c41d282291a5e 0x1a462c6874d0a02) (w 0x1e1c25f86650fd5 0xd84393c99d05e2 0x4574499893d128a 0x5443e68b090ea7)) (q (w 0x201e15d82b70412 0x8240a887cd0ea5 0x22923a9c2bb056e 0x325c211850301fa) (w 0x6a43a980e902ee 0xadc40383131fa6 0x14b40a880e50f9a 0x94c6af81708ea7)))) (q (q (q (w 0x6c0089083022a 0xadc25980e50806 0x1a2434381a902a2 0xc4c3c287651fa6) (w 0x282129c72d0f9a 0x357c0b98171006a 0x171423c843b09f2 0x1c6c3b282530b1a)) (q (w 0x6a43c286870d12 0x3943e683131fa6 0x286396852d0e9a 0x3ce44558a211159) (w 0x94e27c81190276 0x201e3a687850e36 0x174430b81b72329 0x10472b8252836f))) (q (q (w 0x30b4152835b037a 0xc4405181b70ca2 0x23c40382f1060e 0x171423c843f0876) (w 0xaf43a687cd0a06 0x28458484b30226 0xaec3a9872d056e 0x14b42c683f302a2)) (q (w 0x28e59f893c8083 0x6de0d5818f0705 0xadc0508b090082 0x1060a882bb0ea6) (w 0xbc44ce835b1f2d 0x66c1c142538f0e 0x94c343801d118a 0x1dfc5ba401d9612))))) (q (q (q (q (w 0xd5c1ac826d05e2 0x5c00d80112106 0x94c34386890806 0x1f34020801d0356) (w 0x2c24296874d01ca 0x1d4c39682b70142 0xadc49981510576 0xadc499401d8576)) (q (w 0xc8484440418576 0x94e280852a8143 0xadc01b826da0b6 0x14b415d80e50f9a) (w 0xadc5844037803a 0x251c2e681048623 0x384a281c38b0756 0x2f141ef871b0e1a))) (q (q (w 0x46c2fb88290a06 0x1bc03880770232 0x23cc45881410276 0x9b423d8939128a) (w 0x6ac0d480370622 0xaec07287cd031e 0x14b400e85010e9a 0x16346b3403782a2)) (q (w 0x2f7482d81518a02 0xaec07287cd006e 0xde296801d0a02 0x224c1a98cd7172d) (w 0x5c00d80111116 0xd0c766426d8a02 0x2f7481b8d7b0d02 0x1864488869120b6)))) (q (q (q (w 0x82415d80e50f9a 0xdc296801d0a02 0xde21e893e803b 0x340a072c71f09dd) (w 0xd4c77f42098e8a 0x215400b801b0806 0x1f3a188c4831e1a 0x16240b443438e0e)) (q (w 0x14b63a2887e8a07 0x4ea328c01d1121 0x14ac00b47539612 0x1f3428085030ca2) (w 0xf7c19f8dd88a57 0x1f345ee847b00b6 0x30e219fc3ad0a02 0x2a8c3c046518e22))) (q (q (w 0x5021a1c6510686 0x6a40c7893f1612 0x386c3288a9f17ba 0x107c1ef808100de) (w 0x11ec28087cd0686 0x14ac448833f075a 0xcfe00d8011003a 0xd0e0a88c4709ed)) (q (w 0x14043e68503067d 0x15b434f879a867f 0x194631189808a57 0x1dfe35d83b11ced) (w 0x1e06096812b06a5 0x1f3e09f80210275 0x201e4c790351329 0x21563a2858f1fc5)))))))) (q (q (q (q (q (q (q (w 0x4ec0a080471909 0xcc0fb487f9aae 0x3d82445c1cd0be6 0x1322449d00700d6) (w 0x1c8c26648a59372 0x9456548a98e1e 0x50426084bd008e 0x12c30148bd8276)) (q (w 0x242674e813f0092 0x247e39b810d1549 0x24861aa835709dd 0x24b64bb83a112e9) (w 0x19e641b889b0cf1 0x17ca44dc45f186d 0x36c09849558c62 0x1b6423388c08263))) (q (q (w 0x260613082731e5e 0x271e1d0800913b9 0x136a2cbc67b0b2d 0x12624f4c49f0a32) (w 0x104c79f4499881a 0x2956537858293eb 0x173a104c58f0411 0x352c6a14a6f8c9a)) (q (w 0x2a662178a9a94eb 0x1f7a54fc0f11fbd 0x127425e4aa1872e 0xc0a078c0f11547) (w 0x6d45c8484b9096 0xaec2e741bb8376 0x2d861c684e09553 0x3a409c8bf31971)))) (q (q (q (w 0x1f9441d826496eb 0xd743368a3c9723 0x2e7e42e836a947b 0x1dce37e87730541) (w 0x333a5d4d1251235 0x2e225cac1c1172a 0x2ae42ee4bbd8b1e 0x2f1615d89109573)) (q (w 0x2f362778ec707bd 0x28f25f9cb530995 0x3ec2fb4a3d8a96 0x95c3644c1781de) (w 0x318a60cc6130c1a 0xfec1fa84011552 0x60a1fdc8911752 0x13ec264440181fa))) (q (q (w 0x30c639b84c89553 0x2b1261bc197146d 0x2f3261cc571032e 0x13d408c813f00de) (w 0xbec0df9060979b 0x14242644c479716 0x178c14e8cc098bb 0x2ffa638c3611f46)) (q (w 0x3d45b94bff844a 0x42e454d4c9785fa 0x154429e82f705fe 0x18340f1865285ef) (w 0x3efc26d4caf8c2e 0x16347044cc7893e 0x33362c48e089997 0x1d9c3b491651ced))))) (q (q (q (q (w 0x3784357863b0e32 0x1bec26f4cd18f7a 0x337e39b8d9289bf 0x2a120b4c7b702d1) (w 0x1de2678cfe10d3e 0x33d641b8f6d05fe 0x33de3e8848d1ee5 0x2b847a282f717c5)) (q (w 0x1f7217bc6670eae 0x29f425d4d0181da 0x1e403a858494fb 0x116c2a285b28b0b) (w 0x29c61d88a709a07 0x110606684410185 0x2692686c6fd17c5 0x444c6904d37a02a))) (q (q (w 0x1d241d88bb89a87 0x355e1e781409773 0x1342692c7371a49 0x17444934d658e5e) (w 0x3d417e82a4924f 0x34962548d249acf 0x43c26c9c40706dd 0x162472a4d9988a6)) (q (w 0x1ca42e889549bb3 0x376e1d58b9692ab 0x1cdc25481090999 0x86c10c82a49bf3) (w 0xec06f83549c03 0x384e3de8c9c9c0b 0x16762a0859d0b65 0x50270cc68521bd)))) (q (q (q (w 0xe940084e37833a 0x9740584cd799ae 0x20bc68490e084bb 0x44271dc86110c6) (w 0x3a642664e418016 0x39362d28b449c93 0x1dda737c38b14d1 0xc7c67a8f6d0aaa)) (q (w 0x20cc52a88850642 0x1b2a442c75707e2 0x36da73ac6ed04de 0x8663358c090432) (w 0x327a6dbc3b31b69 0x39e63338e778c36 0x1bda73fcbc70691 0x15a451c4e759cea))) (q (q (w 0x3ade1c58ef29d27 0x33f275ec47d1ae9 0x229267ec26f182a 0x14a439248a58e66) (w 0x37e06d80df09e6 0x1d2439984a5099a 0x1d2453845298ba2 0x26e433e903c94e3)) (q (w 0x3b1e0d081409d8b 0x1f7a12ec44b04b9 0x3b5603c844b80ea 0x10641eb8733070d) (w 0xed21c3c4cb099a 0x234a1dad0071126 0x1efc6f043d7974a 0x1e2436e87849127)))))) (q (q (q (q (q (w 0x234e3e58cfc8dbb 0x2e963a290f9185d 0x43ea617c5711ba1 0x2baa67ec7b90e8a) (w 0x1ee45d24aeb8ae2 0x15c40cb85b0974b 0x3b8e1c585fe9ba3 0x174431982570c25)) (q (w 0x1b0c36487490756 0x3c1e02a8f2c8d87 0x324a5adc58f16b5 0x193470b4c938e8a) (w 0x2edc25f4e178916 0x2c8e59187989e1f 0x324a797c2811e69 0x29c2649c6b50b2a))) (q (q (w 0x1aa43cc4a718c5e 0x1e5421883c48d53 0x16aa218c56d08a2 0x3d3279ac56d08a2) (w 0x3a8a7a0c5d10c6a 0x33ba068c52101a2 0xecc6f74f4b8e8a 0x2041d48f329bdf)) (q (w 0x12a408384d09e9b 0x3f527b7c73306ee 0x2a6a7b9c2810fa2 0x87c2f145658aca) (w 0x3e1e7ed87969eef 0x2a141238cad0645 0x21a442887570f32 0x3e4e3e890dc90a3)))) (q (q (q (w 0x14c2720c0131c81 0x7da01ec4c9007a 0x112c4364f9783c6 0x29660d08a588897) (w 0x32e27d3c7671a4d 0x4fa7dbc7330702 0x1cac62e4fbd9daa 0x31763da8d328e57)) (q (w 0x1eac746825b1591 0x69c2e04d338ec2 0x3f362288d509d1b 0x46c08f87df10da) (w 0x1cbc3da8d329fab 0x3f8e76a886c9fbf 0x33227fbc25b0d91 0x42aa7fec3790f02))) (q (q (w 0xe127ffc5d10c6a 0x3e8a800c0390842 0x408e1b086670fd6 0x29ea680c0f91a01) (w 0x89c1264a7b8852 0x1c1c671424d85be 0x357415a42df8e16 0x18ec0f187170926)) (q (w 0x28c09e47178e96 0x257c07a88e08147 0x256c15388b299c7 0x17e45a048b381ea) (w 0x3576012836a9683 0x40a608d811f0fbd 0x12fc25e840d19b1 0x15741f5855699b3))))) (q (q (q (q (w 0x270400489a88aaf 0x1d2c1d78e8a8abb 0x2f5412d82b4a06b 0x24da12dc74b03d2) (w 0x365281bc2b70572 0xecc7454d958e6a 0x12ac5724e8b8e96 0xf0c59285c495cb)) (q (w 0x1da40cf5047889e 0x413639d813aa097 0x34ca827ca8d12a1 0x414e39687a50f3e) (w 0x12c48cd910f0f11 0x3ffc82986170766 0x1d2c76d82b5156e 0x1cb40f590370ba2))) (q (q (w 0x1432830c6870ec2 0x1e24887919b1422 0x3ffc829860f0c62 0x17443a58333156e) (w 0x1a1c3b0872d206e 0x181c85a850c9423 0x17442f7919b0c62 0x1e22286c6870e5a)) (q (w 0x8ac75350538ec2 0x28442869053221e 0x17443a583b3075e 0x1a1c39681eb206e) (w 0x67c3c182cc8457 0xa3c1158e83176a 0x7ac81b85d120c2 0x39a4289422b802e)))) (q (q (q (w 0x184c5da86330a22 0x1a1c1158069025a 0x5c0f585d10e96 0x4fc59f88dc8457) (w 0x40b439d904d1166 0x5cc74c84d10e36 0x16f42dd85b51abe 0x74c212820b0906)) (q (w 0x26e42fa910f1cda 0x4b428885130e66 0x3a0c00b90370232 0x1d2c3098633176a) (w 0x1b2286c1eb0ba2 0x1094241808f015e 0x39040d2809080db 0xb341a48cb9084a))) (q (q (w 0x129427c87a50f3a 0x18cc5da806d0a26 0x1d2c30b86bd0c26 0x17442fa8e6d03d6) (w 0x1b674190370e66 0x23e39287a30569 0x443c0e98bff00d9 0x40dc39989b90bea)) (q (w 0x14342e88e83002e 0x3be428a406d87f6 0xcb415a87230a22 0x1d2c3098633059a) (w 0x7ac7418bb50ba2 0x1434036903707f6 0x1374671406d87f6 0x16dc52b80c50146))))))) (q (q (q (q (q (q (w 0x1f04261905d0abe 0x18416685130962 0x125c08c812d00b6 0x412c1478adf056a) (w 0x1a2c20d8215156e 0x1af403685e70d26 0x3a0c5da86170c66 0x40dc2e8874b0c26)) (q (w 0xfec115801703d6 0x26e42f6406d9752 0x854288868b0123 0xa3c15e86070d7a) (w 0x454c15a87a90e1e 0x17443a5832d0f82 0x7243718214815f 0x1d2c31a8e2f20f2))) (q (q (w 0x1ccc4dc82cd0837 0x1a405790370a22 0x7ac00b83b3075e 0x27f45c388e0815f) (w 0x2372286c9db12be 0x14464e489d7170e 0x24fc4a88b8711a1 0x2e644fc45159266)) (q (w 0x179e4f38a2911d2 0x16dc1168a570a29 0xab410a87ab0d16 0x23c141871d051e) (w 0x3564258811520f2 0x141c3dd82bf0c62 0x17443a580af0e52 0x8ac00b81eb206e)))) (q (q (q (w 0x1b403483b31752 0x37c43f040af87f6 0x143c15f89b912aa 0xecc81b80af0a26) (w 0x1b61fd806d075e 0x242057cd97129d 0xecc01b40918e66 0x1c8c264422b87f6)) (q (w 0xb3434587e0845b 0x8b415a832d156e 0x1d2c11587331372 0x5c0f58ba9206e) (w 0x8ae1fd806900da 0x8b639989b90835 0xa3c2f781c92229 0x1d2c20d808f083e))) (q (q (w 0x23e7ad86350ba2 0xab64b483d712b9 0x179c1ebc62d1301 0xab628682ad0a22) (w 0x106e4f38b090f5d 0x1c0c20d83d7131d 0x106452585bf055a 0x7dc4d085f1044e)) (q (w 0x1e7c0aa868b0392 0xad455b83310f4a 0x454047870f0e5a 0xaec34b822d0962) (w 0x8ac31a8f5b057e 0xecc1d7805f00d2 0x7ac5d490370e96 0x1b603683fb002e))))) (q (q (q (q (w 0x41f2047c36115b9 0xf9a113c49b0a72 0xc02115c37108fa 0x3d4755422d85a2) (w 0x267c6688936855b 0x29a2180c91b132a 0x22e2198cc0f1cc2 0x69c6c643d7891a)) (q (w 0x12c63998dc48837 0x37ea283c7451779 0x3c4c2d785b10a6a 0x305c24e8fa28a1b) (w 0x1e440b881d0fb2 0x1edc699450f80ea 0x380c3d845118e5a 0x2f92289c7550df2))) (q (q (w 0x102c75045158b96 0x2a122dbc49915c2 0x17d651c85e7848e 0x469a2f5c7b90bd5) (w 0x162c0b446318c6a 0x6d60da8e0482d3 0x6e2349c5051515 0x12ac66641b98ece)) (q (w 0x1ca63218ebc8dc7 0x2fa23c1c5011bb5 0x1cb43e347a58f96 0x1eee3e58e328f5f) (w 0x8323e3c62b1ae5 0x11e4188420d8e8e 0x19e632a86788623 0xf62116c6550459)))) (q (q (q (w 0x1c4489d43d98cae 0x22ce3e58db28fc3 0x29f2136c40304d9 0x38844d548b986c2) (w 0x24ce076917691d3 0x3b02092ce210249 0x1d2c65749558812 0xbde31382f692bb)) (q (w 0xcba4afc07b1ed1 0x1874484432f9c42 0x1c9e07e87269213 0x2c2428c65b10a1) (w 0x31606680c5049e 0x93e4eb86251435 0x284a3d9c7b31209 0x25f24b4ca1b0c3a))) (q (q (w 0x22a4c0c9730c4a 0x92c5a849ab8062 0x35b2508c6f10c1e 0x384a525c7bd0ece) (w 0x92c3074a7d9826 0x2a2e3a1871915fe 0x239a5a8c4770899 0x381a5c3c8dd0c4a)) (q (w 0x441fd4b998f82 0x25cc81b895a976b 0xfc42b986a892b7 0x2b825decff91146) (w 0x1d5c7b68cf50aaa 0x2206416888107e2 0x29c4782837304d9 0x9b636685f90f06)))))) (q (q (q (q (q (w 0x1d663ac85190ef5 0x3d4a5f2c45b1f9d 0x1b1e10582110d8e 0x2fa600680130119) (w 0x17ca5ffcba71321 0x2a02657c63306f6 0x2a063a485d10c66 0x33362c787b70b85)) (q (w 0x338e3a2858f1c11 0x38b267ac7c90f0d 0x244f04d59820e 0x1d344be4d5f8742) (w 0x35ce00e897c9adb 0x10bc7f44db39332 0x10b42158a849b8b 0x376e82a8214885b))) (q (q (w 0x376a6f8c12d1cb9 0x209a6edc721051e 0x186433d8e270f96 0x24946c5827d18b2) (w 0x53e0a78950904f 0x37ee12082470c09 0x364e1e48d93078d 0x36ba701c11912bd)) (q (w 0x6844644e05894e 0x32763df8c9c9c0f 0x3d52713cf4f1fc9 0x130425e849b093a) (w 0x38ce30e8c9e9c5b 0x13047d184131595 0x421c69c4e6186c2 0x8cc21186949a73)))) (q (q (q (w 0x19cc7c18f8e8467 0x1a562b485f48847 0x20bc76a83190791 0xc66251889d113e) (w 0x308a44fc7bd1db9 0xcb41644c23905a 0x16641e54e698692 0xdfc265459986be)) (q (w 0x153e2a78c269cdb 0x16c268ec0871a39 0x1dea741c56708a2 0x8b63ab8ae1045a) (w 0x97a6edc70f1bb5 0x2bfc56f4ea18d7a 0x1d843eb4ea7842a 0x4fc08f90869d57))) (q (q (w 0xfc44368ed50282 0x31545f28fcd18ae 0x8e411f86049d7b 0x3ab63e78eac9d83) (w 0x15142d5840b0eed 0x48426c8eac9ed3 0x3ab62b581970f16 0x3cce24580891e65)) (q (w 0x403275ec1971d79 0x14146fb4fcf8f96 0x3fa609084e09bef 0x2cb47d1838b0309) (w 0x3fe63d78a96830b 0xf2a072c0e51bcd 0xff47d3500d80f2 0x1b6410e8b909f4f))))) (q (q (q (q (w 0x2b2c25f504b8daa 0x41762018cd6a0a7 0x328255ec7c91579 0x41c2830c72f1d72) (w 0x1034589430d861a 0x162c2c889f69627 0x1b8c665801693ef 0xa60148c229997)) (q (w 0x36562e8862f1b29 0x1eaa5f0c4fb17c1 0x392833c7430ece 0x3963a483ab0a02) (w 0x2a6a834c7c90b7d 0x1f847fb506f9626 0x4ac5c28edb1cba 0x3d042528f310522))) (q (q (w 0x1d2c48d8fff07aa 0x1ccc7ad86350ba2 0xad276dc9910c62 0x3d0479882910256) (w 0x264a7a0c6350e96 0x1e5c18e8f412132 0x1a5c48d87570f2a 0x3b6c4d189910c62)) (q (w 0x405a76dcf5b088a 0x17c0348c1b22d6 0x38ba02fc6350ba2 0x3a9c3b381c91372) (w 0x17c79884a9170a 0x18d42e8874b20f2 0x18c43998f5b088a 0x1ccc7628c6280bf)))) (q (q (q (w 0xafc76d89a08c63 0x246c02f89a50966 0xafe7fe83e280bf 0x21ea5edcbdb1759) (w 0x3b6e39b8df91b92 0x3fde4fe83a113d5 0xfea83bc5931f4d 0x41fe085907d820e)) (q (w 0x10da840c197120d 0x422e3b38593029a 0x170a640c2f51901 0x164c72a508f8352) (w 0xea41ee50938e8a 0x33fe67f887ea133 0x8545a68aff05dd 0x15245b842ef82ce))) (q (q (w 0x25325b8cb7905fa 0x3c2a84ec9830576 0x3c4c214804b1d5a 0x15ac6dc878b0b62) (w 0x10a60cb87cf027e 0x289c2ce856f1179 0x16760cb80fd0a82 0x1ae035805d07bd)) (q (w 0xbc1d5864f07cd 0x140423d8e6d1eae 0x4ac1fd464f86f2 0x163c60e4db9825a) (w 0x18e41d586609cdb 0xe942c6844c9d5b 0x427e17e8f8e9e17 0x237a772c7d11dc9))))))))) (q (q (q (q (q (q (q (q (w 0x4648388dcd0ea6 0x42ae84f88d08ea7 0x39bc50a50af92a6 0xb45428bb1143a) (w 0x157c37984250d2e 0x1ca488e83751ba6 0xb624385011d5a 0xb41bac665215d)) (q (w 0x374c2c4801112a2 0x140477290710576 0x1f4415b801d090e 0xb41a285c8805b) (w 0x1f44243850104a6 0x3ac43a98a60805b 0x36f4008871b031e 0xb42c781b91786))) (q (q (w 0x140415b8ee504a6 0x3862016c4870fa2 0xaec01b425384f2 0xbc31c8e588ea7) (w 0x121c7ab84cb0772 0x2ec61bc85050016 0x3b721d3c3a7172d 0xe9c00587d11ad6)) (q (w 0x3d5c28283791762 0x2c2a1d3c4870a0a 0xe9c3a94b9781fa 0xb684e8b65005a) (w 0xe9e332835b1c95 0x41c25d8c7d11d85 0x63c8c882b70536 0x1d4c5d882bb1dce)))) (q (q (q (w 0xf72117d09d045e 0x4b4095878106aa 0x6c1a983dc8537 0xa6c6ec8cd7002e) (w 0x2ec63a685010d22 0x392e24382bb1222 0x4ac5df8dd919ad 0x5a737c74d0a02)) (q (w 0x140409686e309ee 0x39bc5374ec38e9a 0x29be76184871762 0x29bc725864d1221) (w 0x8be016909d045e 0x39746be83750de5 0x41c45df83450676 0x30c41fa870f01b6))) (q (q (w 0x33a4349858f0996 0x3b9c7588bdd06e2 0x140424387d1094a 0xd143794375978a) (w 0x1ac365841f0b92 0x121c3e88e5d03ce 0x1c8c09686ad07e6 0x3aca035c50119d2)) (q (w 0x420c1958d0b0d0a 0x1ab40358327864e 0xfcc24387d1025a 0xc9e1f9832680d7) (w 0x1c9439c837512a1 0x84439486630ba6 0xfdc00e81ef1b62 0x298419382b71cba))))) (q (q (q (q (w 0x1f4424384ad0a02 0x1ac1fa82910256 0xaec3a68bc50bf2 0xaec31c8946864f) (w 0x17240d48c6e868b 0xfd43328bbf213e 0x1ac50d8a1d1cea 0x14041f98487003a)) (q (w 0xd141298e6d20e2 0x1ae5e282b70fa2 0x1c8c1a9805d1cb9 0x2a0c3c18cfb177e) (w 0x94c841806b0756 0x140424387d1068a 0x4ac1fa406b978a 0x2f14193806b025a))) (q (q (w 0xc9e2828a9480d7 0x3b9c19382b71d31 0x95c5a543458ea6 0xfe4807869303de) (w 0x6414884a90576 0xcb415b81111c82 0x3b9c75883270b3e 0xfdc03583450ea6)) (q (w 0x2d94016822f07e6 0x24f2016d09d0fa2 0xb6016822f8576 0x3c9a12bc75b1535) (w 0x14bc17684d1173a 0x5d60ba87090e36 0x3e3c176c2210549 0xae4838434585f6)))) (q (q (q (w 0xc7c1908a9a8573 0x33a468a84cc86eb 0x14be39b84a509fa 0x28522cfccd709f1) (w 0x23cc0cb8aeb19fe 0x3b2c841466381fa 0x2f1460a909d0f96 0x2bdc625432b8656)) (q (w 0x38cc0df840d11e6 0x251455d8e511932 0x30da356c7870cca 0x20c4479893f2052) (w 0x38cc7ed81bf0056 0x251472885cd1932 0x1a0c10a82cf0d5a 0x1eec3c3872f0cca))) (q (q (w 0x23ca356d09d0f96 0x10435686cb95d6 0x8bc3d282bb223a 0x250c4a390a3213a) (w 0xaec4a9802d0576 0x1ca678981268d5b 0x27ba39ccd5f13e5 0x4a409e4753938e)) (q (w 0x184c159859a8f07 0x1c346ef89410756 0x1f2c15d87bb2252 0xa5c0ac874b0c72) (w 0x166e54384bc8567 0x1f2c89982b305c1 0x377c129905a8567 0xacc38c87630fc2)))))) (q (q (q (q (q (w 0xb435686390e96 0x8bc3e582bb0082 0x122c05642b3a13a 0x97c37a82b500c2) (w 0x1acc0f48a2b0e42 0x2b631c874b19ca 0x20dc42c861506d5 0x326c2068c6d1062)) (q (w 0x254c47986cb0ae2 0x326464f8461037e 0x447485185cd1ca2 0x19944a28943128e) (w 0x3f3c0c780ad0f0e 0xacc108823704de 0x8bc01682bb0f4a 0xcac84e87cb0082))) (q (q (w 0x242423091ae815b 0x23442e6819d01ea 0x250c4a48939128e 0xc4c178911d128a) (w 0x2502137cc15046e 0x7a40ac84930756 0xa5c13786390d66 0x2b4117802d182a)) (q (w 0x22ca056c041213a 0x8bc05686430e5a 0x2b65e282bb213a 0x3264831840f1ab9) (w 0x31b42118af682b3 0x17342a28535150a 0x251c4a28aeb0ae2 0x254c4a8893911e6)))) (q (q (q (w 0x2b40168943223a 0x9be2a28f94845f 0xace3f2884d0645 0x6ba170c0f91f55) (w 0x3a9a0d7c2a101da 0x162c833432ba0f2 0x1ab65ac89768847 0x1b2e82f8b11097d)) (q (w 0x1c364bd8b110fd6 0x1fae6ea8d5907f5 0x1c9a459c4830b91 0x1bf43bc472786c2) (w 0x1852537c2a11457 0xec42494a87906e 0xa6c5414b4b8d62 0x7860f090ac8537))) (q (q (w 0x369a586c6671619 0xc2c1f24b6196c2 0x95a185c3e30926 0xb0430742579716) (w 0x31c2160cb15042a 0x199c5869023096a 0x1aec6f54b0d8c52 0x2e767c18f16962b)) (q (w 0x2e4e3338b931981 0x24fa5d8cbed180d 0x49a5e2c93d06c2 0x1982603c5b10a32) (w 0x11c46314c15a2b2 0x2fb41f14c4b88f6 0x4471f4c71875e 0x16c033830a993f))))) (q (q (q (q (w 0xc2e00b8bb480cf 0x23ca5dacd8311e5 0x6c1854cfb9872 0x22ce0d388b28617) (w 0x23f268ac75d14a9 0x197c4634d5d832e 0x231e00b8c9e8cbf 0x33fa64fc69f1ed9)) (q (w 0x12c26afc19d0a86 0x2daa258c4a70ec6 0x37444794d7d9daa 0x6ac18885c89b63) (w 0x37ae23d830a8623 0x23e271fc4070db5 0x3b476a4e4b9d7a 0x65c47f4e51827e))) (q (q (w 0x302e4168c0a9cdb 0x3afc758c58b0615 0x3ac2759c8b30b86 0x6ac2e485c30906) (w 0xbec84887789d87 0x1e9c21f85be9dcb 0x10247c64ee79a4e 0x39da204c6d70db6)) (q (w 0x260c4be897b15e6 0x11ec2c4905a9cef 0x54428085c90b86 0x3c9e3a28fa69e2f) (w 0x1d8c397803d0999 0x3e9e00e89369f2b 0x416a7d5c1971286 0x3af44794fcf8b26)))) (q (q (q (w 0x150c6c88786a0bf 0x25141ad8e789b23 0x29242228ac8a123 0x3832524c7450b2a) (w 0x13244a585931372 0x2a7452e8d3312b2 0x25043a284a51492 0x1ee43b080090e5e)) (q (w 0x2926580894f1222 0x9842348d9f0691 0x3912564c6d70daa 0x2ad26cfc1a50502) (w 0x40a45be50af89fa 0xfc443687e9216b 0x8346c5456f8ade 0x15ba106c619015e))) (q (q (w 0x23cc1e6807900ea 0x41c46b08941094a 0x15042a2893f056e 0x169428c8c6712a2) (w 0x252449c855f0b46 0x24d4106893d0e8e 0x8364888b01129e 0x1ea433287550ef1)) (q (w 0xbc45e386b70de6 0x24442a488d11e5e 0x2a722b7c2810f7e 0x15bc4a887611296) (w 0x113c3df8ebd127e 0x65c56285b1129a 0x252449c8e911162 0x24d4106832d0e8e))))))) (q (q (q (q (q (q (w 0x836479893d1222 0x2a743408fcf006d 0x1ee4488894b0f0e 0x35ec564456f8ec2) (w 0x234433286870626 0x386c49f85431b22 0x2c044a7859320b6 0x15bc0ea894d0f72)) (q (w 0x17ac6338d7f0d2e 0xcb43a38b01129e 0x10a6090842883ab 0x10a254ec4d911e6) (w 0x252454e442989b2 0x8340ea89510776 0x335a564cd61126a 0x4ac5df90af2126))) (q (q (w 0x13f46748dd50b9e 0x2b244a08d61894a 0x15242a088d1127e 0x244410681d512a2) (w 0x24446b041d5926a 0x41c42ce88f2841b 0x83449f8949056e 0xc3c797420d926a)) (q (w 0x157c3df8c1d1162 0x16cc2d7894d08ca 0xcb4488819715ea 0x83449e893503aa) (w 0x3eac2d7420d91e6 0x2544633855f11e6 0x8360ea8935041a 0x2d1c49f8e1b16c5)))) (q (q (q (w 0x416c0c9856f129a 0x319c2af859311e6 0x1022a4c7470bd6 0x23442a4895116e2) (w 0x133a106c935041a 0x2502267c7090e36 0x254c0ea820d176a 0x132c2da8bae83ab)) (q (w 0x24fc5e384a909a2 0x3a407e817714ae 0x24f40ca8b3f0282 0x11ec20c841d1162) (w 0x6e471c905b0906 0xadc838832d0f82 0x7544a181a912a6 0x4f2106c8f31222))) (q (q (w 0x2d8420ec07901f2 0x24fc282893d0aea 0x290c20283a10242 0x16442c7905b1282) (w 0x254c4a489390abe 0x17140ea89430352 0xadc83888f3041a 0x6a44a987c10372)) (q (w 0x24f2106c1d51286 0x83449a454992be 0x1f042c785c4841b 0x15be4a981d51286) (w 0x1f3c2828b611279 0x15d409084051486 0x1644479905b0322 0x252449c855f0b16))))) (q (q (q (q (w 0x250c1d0893f12a6 0x254c3e085c503aa 0x15bc4a0820d11a2 0x24d22b7c1d51286) (w 0x2c3c305459d865a 0x1f040c88935065a 0x163c10688d10d9a 0x17ae4a981d51286)) (q (w 0xe844a08f8b11e6 0x26e460f460b841a 0x359c0dc902d037a 0x1ccc7fd90710592) (w 0x1b543328667128a 0x1f0471c87ad0d2e 0x113c10688d112a6 0x1b346cb856f0b6a))) (q (q (w 0x253c27d8941029e 0x7544a185051602 0x254c2ce860b127e 0x152609085488593) (w 0x22c482d894108f6 0x3b0c2c5858f11e6 0x1f042ce8e390b86 0xb242b781d51286)) (q (w 0x381482d42c992a6 0x2bc6bd847b08e2 0x167471c456f929e 0x254c0ea89430f82) (w 0x2cfc20c8d568b3b 0x24d220cc93d0922 0x106423d905b0372 0x1b344a987c10b3a)))) (q (q (q (w 0xb242de81ab031e 0x25020dcc1d51286 0x24fc1d08f8b0bd6 0x6e6479820d0372) (w 0x17441f38c711355 0xddc8cc87430833 0x124630c8d7b1b1e 0x10661bb84192331)) (q (w 0xebc045802f0995 0x2ec22cec3e707ba 0xd6c1bc808b20d6 0x1d0c20c89450b3a) (w 0x250c16481ab0372 0x2544580894f03aa 0x254c305893f1492 0xebc6fc85ce8117))) (q (q (w 0xbf4838808b07ca 0x16741ad83791982 0x234420c89450cce 0x12445248951041a) (w 0x6ac0dc860b127e 0x1b340ea89430592 0x254c3a18b01129e 0x20740e18c248117)) (q (w 0x2e4c2fb82ff02c2 0x3a407580f300e2 0x4848189191027e 0x251433389571282) (w 0x234449c808b0c66 0x22c4479818f041a 0x24fc2488a4912a2 0xb240d581b90c16)))))) (q (q (q (q (q (w 0x254c36681d51286 0x70a045cb01129e 0x25145c9815905fe 0x17dc42e881d1c52) (w 0x3a407580710fd2 0x40c48c8820f0f9e 0x22c40c789390242 0x2502075c3bb127e)) (q (w 0x22c4a380eb1c56 0x1f04580894f0922 0x23cc10688d10d9a 0x7544a182c90356) (w 0x24fc52489510372 0x2502045c9530c16 0x83c1e481191d4a 0x365c59f8467054e))) (q (q (w 0x2c044a7808b127a 0x83446886cd12a6 0xb240d588b111e6 0x257a045c1d51286) (w 0x15244a040eb8242 0x24fc04584fb0a0a 0x23cc0d588b10c16 0x22e0ea89430592)) (q (w 0x3ae4a080eb11e5 0x754458894309f6 0x5b410788d081e7 0xca4118815511e6) (w 0x3ae20acc911147e 0xcc0ac8f750e12 0x2fa402c808d005e 0x8cc06680c900de)))) (q (q (q (w 0x1abc53e8f730c5e 0x123400487c11496 0x24f407982810356 0x24444a9808b129a) (w 0x7544a184fb1282 0x3fa2019cb01129e 0xe4c2e288f30abe 0x12340d58033128e)) (q (w 0x1f0427d894101e6 0x25344a981d51286 0x250a019c93d0116 0x22c4a681d519ee) (w 0x23407588b0811b 0x141a075c93d0066 0x23445880eb1c06 0x7544a1803311e6))) (q (q (w 0x41c2019c93d12a6 0x65449a82b71196 0xcc49f893d00f6 0x25042c78d8c811b) (w 0x6ac019893f0742 0x25344a981d51286 0x23cc04688b10116 0xeec01689348067)) (q (w 0x250c0458033011b 0xce580894f03aa 0x2c044a786cd0119 0x18e4756829a8117) (w 0x374449a844f045e 0x1b341dd878d1222 0x22c4a18b01129e 0x246427e84a50066))))) (q (q (q (q (w 0x10a40a7408d927e 0xeec4a4808d1282 0x250c2b88b01129e 0x2a6a046c0330116) (w 0xc840bc842d044e 0x16bc2d58f690446 0x1d5c5708a390ef6 0x3ae2b88c6d0a82)) (q (w 0x24d2079c6391c85 0x2340758951015a 0xeec3c689491272 0x253c04589430d9a) (w 0x1302045c0331602 0x22c479408d8bb6 0x3ff45bd8bcc8117 0x1d3425289110756))) (q (q (w 0x251c5998bac82b3 0xcc045894d02b2 0x25045c18a9c82b3 0x1e344a4815902c3) (w 0x24d401987570776 0x56427e816082b3 0xcc1dd878d1292 0x34a46d7894482b3)) (q (w 0x220424b86ff1626 0x1a8434f8c6d09ba 0x3c242be81210aea 0x22c4a689491272) (w 0x5644a187570966 0x23cc0198b01129e 0x173c8578e6e82c3 0x251417b88d11baa)))) (q (q (q (w 0x25042528ce91232 0x24444a4893902c2 0x253c019808b129a 0x5644a185051602) (w 0x34b44a34159926a 0x74a0b0c94d0066 0xc434585cf1bf2 0x17441f385ed159e)) (q (w 0x15bc39983772332 0x253c30c8d7b1b1e 0x1d345c2416d8a0a 0x36c66489350ba6) (w 0x12946e489190b9e 0x1d8c63e84fd0e5e 0x53c4a08e1b20b6 0x253c0ac84b312a2))) (q (q (w 0x33a449a41b99602 0x13f425281b903ab 0x12cc0ac814f1282 0x7520dccb01129e) (w 0x53c4a084fd094a 0x12cc580894f02b2 0x173c5df893483ab 0x37240dc83a503aa)) (q (w 0x13f425289510e5e 0x253c0ac814f1282 0x12fa0acc4b31602 0xf841ad84bb1556) (w 0x10c5f68943092e 0x350c69084f70b3e 0x24fc48889491272 0x1d241d5861902b2)))))))) (q (q (q (q (q (q (q (w 0xfcc21f84470ba2 0x32d4361842707fa 0x2c044a78d7b1b1e 0x6e6019878d0116) (w 0x36e42cf84ad0b9d 0x3f476341d59222 0xf8403780851162 0x754348837b1286)) (q (w 0x6e4745903720e2 0x111c21f83f307fa 0x1d2465a85d10d86 0x18646bd8d8f0756) (w 0xcc045878d1222 0x2c044a78159127e 0x22c46d68e1c8373 0x22c4a6878d010a))) (q (q (w 0x31fc18140858066 0x12fc598821f0df6 0x211c83880fd133a 0x344c44d8833056e) (w 0xdec6248c2b128a 0x250c04283e106b6 0x1a5c223843f03aa 0xfcc1fe84270d22)) (q (w 0x24e460c860d1d16 0x6e43c689111292 0x22c4a68159127e 0x2161d5874d0066) (w 0x56449f80fd0081 0x4ec22a83d283ab 0x65c6e8853f0a66 0x252449c88f30cc6)))) (q (q (q (w 0xcc045894d0f1a 0x104106c159127e 0x3052113c01f03aa 0x89c4a185011e0a) (w 0x89e04285d10756 0x23cc106819708c1 0x13d428089430b96 0x6e41d5874d1b72)) (q (w 0x10438f85d1128a 0x216042822703aa 0x1c0437f90d91669 0x42ec2ef41d581fa) (w 0x359449f420d8cd6 0x3a424b835b096e 0x3bec0ad8126844f 0x56449e8ac50b56))) (q (q (w 0x56e4a48939127e 0x1b3c0ad84b50b55 0xa8411385dd0cd2 0x7415b894320e2) (w 0x31e416b89510e0a 0x1a7c3af8cad0f32 0x14cc7cf89350066 0x1a8434f86cf0b56)) (q (w 0xcc31389390f2a 0x2c6c0adcb01129e 0x1a8464386d8844f 0x2524113900b045f) (w 0x1bec573875f0cd6 0x253c019862702b6 0xc8447942279602 0x1b3c7cf879b0463))))) (q (q (q (q (w 0x1d743af822708aa 0x56e019893902b6 0x250c113c01d1269 0x56e4a8815b0467) (w 0x24f42318db10065 0x89c14dc94302b2 0x199c4a8815b127e 0xade599803282b7)) (q (w 0xb266c58a7122b9 0x16dc4b38cdd15c1 0x15b42b187570a82 0xbfe8148a2085af) (w 0x168c417889d0d51 0x42c78a432988a2 0xe962b5842886f7 0xff661984691fe5))) (q (q (w 0xf741f3917d1b01 0xddc26484a90e3e 0x56449b44198e66 0x5b60b680ae8853) (w 0x41c2223c91f20e1 0x1204834410d821a 0x12d67698fe28923 0x16ba146c28d20e1)) (q (w 0x1ccc76244b78a6a 0x1526019893689bb 0x2cfc156459d8f1a 0x1b340168cf71162) (w 0x25022cfc8d1126e 0x65409f85890242 0x170c4588b3f20b6 0x1f4467b88f31f26)))) (q (q (q (w 0x13847688fb28b7b 0x320c36c45eb8b6e 0x31e40d7460b8d42 0x1d5c5c582f5050a) (w 0x3645bc81468c73 0x15cc26b828701da 0x23a43ef880d0afa 0x182c31c8831106a)) (q (w 0x1d5c5c585eb0782 0x18b421c8de900ea 0x135e1108c08828f 0x15ce589845d0795) (w 0x17ae07080db14c1 0x452088c2970221 0x4248384115852e 0x43e08790708213))) (q (q (w 0x41c2154c2a920e1 0x1cdc83846398e62 0x1a2e39a90708cc7 0x41c2144c28920e1) (w 0x72c838428b8516 0x73e0e790708397 0xb1a166c2970599 0xa5c0e942c7852e)) (q (w 0x75e14b81d683a7 0x41c2155c2ab20e1 0xa5c3b64317862e 0x1cc653290708d23) (w 0x41c239aca7320e1 0xa5c72b47379b3a 0x1db668d90708ec7 0x41c2423cef120e1)))))) (q (q (q (q (q (w 0xa5c08948e99a32 0x247e14b8f428227 0x41924abc2971611 0xa5c81f49ab852e) (w 0x7460e890709487 0x2fda00ac2970029 0xa5c3d74a49852e 0xb1614b82c48f5f)) (q (w 0x41c2532c297228d 0xa5c74c43098612 0x9de14b827694e7 0x41c253ecdf920e1) (w 0x34948384a9d9862 0x2b2614b8e489557 0x3902584ccdf20e1 0x40dc8384b1b852e))) (q (q (w 0x2d8e14b8ff896c3 0x41c25c1c2971cd1 0xa5c3654b859db6 0x14be29790708d97) (w 0x41c25d7c2972291 0xa5c3864bb59b2a 0xda45608cce852f 0x940118b3086d3)) (q (w 0x290c2e88cae8e1b 0x290e71785d10c66 0x95a560c86921a1 0x199c7a28f892172) (w 0x15dc1ba4bcd8eae 0x351c5e643758afe 0x10d452a4bed8c4e 0x2fde3ab87971472)))) (q (q (q (w 0x302608190d30549 0x95a60ccdbf14a9 0x307e3ab8f891e8a 0x309686b831f14a9) (w 0xbc419e8c051f1d 0x301603d82ac867b 0x3efc1688c831f89 0x2a347c78f450dae)) (q (w 0x30c63ab8fd1150a 0x22162bb857f1109 0x1d0c3d88eab0f59 0x1da4145872498e3) (w 0x11c62388dea8517 0x140467c4c7f8b7e 0x11c47828f26990f 0x171e2c785c71b7a))) (q (q (w 0x229627d84a51149 0x2482657c74519d5 0x3df455780db1c12 0x141c2c78745094a) (w 0x13f462d4cc189f6 0x163c44f4c5b894a 0x337e08383f499bb 0x14f421288d7006a)) (q (w 0x246c7c78b730cca 0x375466f4ceb81d2 0x9a41038b3a99bf 0x1b1c327868f035a) (w 0x26942c78cdd0b82 0xeac2128665213e 0x24647ab802f006a 0x2a7423d874d0452))))) (q (q (q (q (w 0xdc439586930e12 0x337c46b8e1b1346 0x129467483271236 0x76481544258a02) (w 0xc7c33982b519d6 0x187451c909f063a 0xe2c1d589a51332 0x184406d85eb0abe)) (q (w 0xbf421283f51e6e 0x23e44d18cdf11ae 0x265c4c589a11236 0x1014674874d1232) (w 0x1cac1938e1b08f6 0x1c3c2808371153a 0x283a0ecc4a50d26 0xc7433382b5210a))) (q (q (w 0x1ac5298a39213e 0x1afc3a683bb005a 0xdc454e872b1232 0x3425286930e1e) (w 0xeac79b855f01b6 0xc9c3a685010c22 0x286c630802c80d7 0xeec0358a2d1426)) (q (w 0xdc43958e1b1232 0x18441d5838b094a 0x4054193874d0a02 0x129434987091786) (w 0x1a643338c3080d7 0x239c477802d0c3a 0x236447588ed11ca 0x42bc30883ab00d6)))) (q (q (q (w 0x428c3a689190776 0xdc439583271c36 0x1a4c3848bc30a02 0xaec855406b894a) (w 0xfec6ea88e50cce 0x23aa1fac3bb005a 0x23ba212c9bf1baa 0x23b438483f51786)) (q (w 0x10941fd8dd51b92 0x129467489190a5e 0xfd600e82bd0a02 0x2f0c50a8d0d16f1) (w 0x37243b6870905fa 0x24641dd802d07f6 0xfd428084a519d2 0x2f0c3848dc8884b))) (q (q (w 0x129451789bf0a5f 0x14bc51845eb857a 0x33a42f5842507f6 0x109600e8501094a) (w 0x14047ab8bbb08e1 0xeac6308a1a8a5f 0x284c016852f0716 0x24641dd8a2d10fa)) (q (w 0x14042528ce90e9a 0x17ae212801d057a 0x283c6b488851a59 0x199c33689b51206) (w 0x14bc3b683ab213e 0xeec2d0802d07f6 0x33a43a689190966 0x13548518501094a))))))) (w 0x1afc2f5842507ea 0x1ac73742bd857a 0x39ba035c2bd0032 0xaf6035801903b2))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,139102516093015),(8,119860593524869),(10,139103723774005),(11,119860593524871),(13,119860593524883),(14,139103321989303),(20,2150158272584468679683760567369749),(22,8301904128510815764552),(25,12953387134),(27,14363033768),(30,340322912878047118435229522254512094617734),(32,12953509940),(47,571997517012227921815161610406),(49,13825794191),(51,574474001738252496559116836999),(53,8302003224200661704887),(54,42374010715946587046437488984683856004),(57,4169432575156477370375),(66,70126220901794979702562984),(69,132504641609896),(70,4021845122214286106644),(71,3984965149814021595209),(72,71335183677961896652873934),(80,572024230469034015),(81,900812294114689044),(82,4422080338314117699579800034803847),(86,76776124467325591144497224),(87,1117024662406365289),(98,62871743399174749788635270),(104,2150170652589545835751205056823317),(111,4990076945549871644891738849583251),(114,71939646596775861007605961),(117,38388006936217796204838943),(120,50583239565331),(121,8892402627247341117606),(127,3837377671029682577413),(130,10847153946333888954391),(132,117107988783156),(134,117108525670452),(135,117107988668468),(136,702643465285042229),(137,116558702747701),(138,954845044417790005),(139,139653010940118),(146,14647138180724011819012),(147,2515281262251981731506388558430236),(152,117657878831238),(163,172884214037722247280383321848809663832068),(166,1126021967331434643),(167,756672915240050772),(168,9445746393866841956512),(172,117111478821032),(173,477895634218035709086056300597),(174,564563529583925776382690467982),(176,8855473089409027383358),(180,1148557008301678808),(182,623996742056098347963997274217),(186,5091471663011821478493615589326988),(193,52231030431764),(194,40878264097677729542994321149417562132),(204,85771571437601),(207,631419243840446821342454792354),(215,30225580730828577084637190),(216,161635054764071),(217,213861857525859),(218,896314743211597958),(219,8301935659208920014868),(220,968384433756635241),(221,1099005867796832419),(225,1315079681447600132),(226,1315106069726666756),(229,125905424130100),(231,125905692565556),(232,8560320698774203703348),(233,774711505958502453),(234,55531981676597),(235,1026915284114505781),(236,68010010412654020246634679),(237,161631296610310),(238,14351972260597132320786),(240,74357830281905344559308969),(246,819750800968704134),(247,1035923583082487942),(258,1806001728584532012),(260,1148557009174143191),(262,4169459613798752862253),(263,47830836420616),(265,10940022939),(266,102266259734690),(268,4686017992406457950253),(275,139103321989288),(276,9076811512392852299977),(277,72846340893926240267346056),(278,38388006873148707509223452),(279,4685981958661032509487),(280,92367500075055),(281,139101174300768),(294,105016045478050),(295,9298194951023394496617),(297,77380144830927622167339181),(299,170161456479584663999728471862468642512942),(301,70126220964835477874401430),(302,16040190086),(308,837766848812695697),(310,8892371100951109099721),(311,2576175538225075449395465035399212),(315,76472860093849492941586485),(324,12282388532),(325,77078097897519442973646900),(326,12013690932),(330,468429891483254789),(331,68916151235377859568246837),(333,1008923427472736369),(339,40134120751121),(340,11074183220),(341,103914923008052),(342,29139004432392),(345,3910993502291873857566),(347,106114147164255),(348,12282306612),(350,8302003224200661622931),(351,38552297649236088443385209427043041416),(352,40878466961410819600947843893285896328),(353,8032148671856153285989410246230045),(354,348491185552484619823908299273798363037749),(355,136352328237109),(356,72845713664088188186992745),(358,136352328122421),(363,1416267479901497172647813991280825999079030850),(367,9408942992007232037030),(368,262470492037476332792856092678),(373,3984965150914137202761),(374,490925348289355796),(375,42373057336216956611718152084358668437),(379,314474553374970577862586286109),(383,14647012061239929184260),(384,9408879931164470411360),(388,9445872508947844579380),(389,14631420108),(390,139101174472756),(392,5192923324204827137584353693016148),(394,609138438975003871660595593416),(395,139100905775156),(396,1405099412452998472800808536927540671334957074),(397,1736788),(403,1013427027905683604),(404,1416263396513094116433585431682831959747797058),(405,42374091848061486600518200299546312866),(407,279806489139381418888288976900),(408,7423673912400549873440004898406470),(410,633902378470275642222282490038),(412,139650796011693),(414,633898146676333516079923978365),(415,76472860093845647872565441),(417,9445746393866841956372),(418,572025875709927444),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(434,3837377671029682503685),(436,454910295165534213),(437,11953868503918762827780),(438,11953940561512800755716),(439,11953940565911115702276),(442,314468810017930061362114166815),(445,959359090143961222),(449,900812294114770964),(450,954875284611965060),(451,65289853518036206349262980),(452,348489191426497603892315798599155198771376),(462,12027736550504854519879),(463,12027664488512367419398),(464,712789),(465,12027736550504854511622),(466,4612163453320042184735),(467,1044961014946766885),(474,77077913371533560258347208),(475,1035941177416278150),(476,1035945575865442438),(486,4990022472863264538348701790502920),(487,118761551593493),(489,262470492037476332791379714052),(490,1139528366354800724),(491,9445818456959444295825),(492,33854018585804027250196524),(493,8892393620597372223599),(504,15053020595190753755202),(508,77077913371520365246292130),(509,9798992004),(510,18777495616067495222833151020562956292),(511,77078319244940828349309135),(512,427888698072670239),(513,119860593524899),(516,18777536198221792527885992874081648684),(524,70126147119328882568274088),(525,9408924968812025192593),(526,40135731363845),(529,9445881510652964200638),(532,14295834792),(534,69827377635407),(536,38387896246746154290192452),(537,38387453479846891496267846),(539,7933005284632488460420),(540,572019280922140745),(542,14362673237),(544,7637744768020833730696),(547,1013428127953821748),(549,2150158270771006149771421127090180),(560,3837377684773577949189),(566,2271892346101135253292025345753104),(568,123709689569481),(584,9335137992517187469517),(585,1071984270166769830),(586,468429892288651341),(588,468425493705203782),(593,13503584177088541343790),(599,8560320698775009566884),(600,76473634929166983102111922),(602,2150190460839210879395577025019913),(603,563003286044237856),(613,118761551593620),(615,1130522268021588116),(617,56631157776391),(619,38387859393793699971702821),(620,6308945939),(622,72846304058987637320040653),(623,67625804152854),(632,999917878962077846),(635,1013428127551529110),(639,1835104),(641,9445872500154771898583),(643,1148541614467752086),(645,14362878038),(646,20771337609746077662833545067477958688),(647,10810246937490305335305),(648,77078356160945324436471970),(649,631423777164660360175984369734),(650,9076870067981147463751),(654,441403896880578610),(660,69823915677937673894011027),(661,572019281593229374),(662,9408852905719624179910),(663,74357239909523894906175621),(676,1376382),(679,563005484463366173),(683,12839492374438441811996),(685,4169432591651232735311),(686,558512880086581315),(690,17614238573113873849913672600012554271),(695,74962256266689417590407273),(697,37783433377475084505653256),(698,6107619359),(706,31435871780660139847598089),(707,2555846082063747991168796903096350),(715,1139543212379906212),(716,4612154448319139618824),(717,4685968442364458082324),(718,2089128),(719,596755108982724306336236904501),(731,4686036001855420047430),(734,596755108982827902872367398985),(739,77380661308242536896733344),(743,92368775725188),(745,15436906723),(755,572025878461538351),(756,14228660308),(760,1062977070777794724),(762,69827377741871),(763,1823994134176776196),(765,76473265976262312764678197),(772,5071206587893929989214439466221718),(773,4686022496006152257583),(778,123314344747336099095494722),(783,486445391383535689),(792,72846304058987637320040640),(795,454892702778236933),(796,16980549684),(798,8302034751047320445073),(799,486445941138726917),(803,15089733919008287145988),(804,2150158270771006118239077849620488),(808,4169428079254102941764),(812,544994385696727110),(813,8523702366),(814,1080933736537448515),(815,8855337954478413062225),(816,8560262142083443769477),(817,16443416628),(826,13429734148748914294828),(827,13429788193594314162220),(828,37480722248663321169739820),(837,16443547700),(838,1135039063399366860),(840,100067571884085),(841,9003024534998502449353),(842,572025878663061551),(852,110621398517234025747955790),(853,311994441502579288907440308268),(854,14362787863),(860,1376376),(864,122406432757871135072337926),(865,76775645059170552631640265),(866,1144046262788341934),(867,5172633491494854327308035040927906),(868,1144046262788145326),(869,8412616117598292688949),(873,1639378441399312433),(878,9335178535360469524668),(881,9076811514592278274183),(882,212947752088533837111596662804),(902,382835106726879237),(907,596759038545220537671904321705),(915,77380586976267456502898741),(916,168797668231356120405593561662920270807068),(917,1121513419298119876),(920,7969952822025367101492),(922,140204712665140),(923,959359089606967348),(924,1139537163924217958),(925,12886081569),(926,819740899927302175),(928,74356280566225577106915463),(935,1035953271506673769),(937,1139533865389334624),(940,68725852823612),(941,68726724976693),(945,70126147096801535897665589),(949,74357940935341591244529847),(950,968391031362986036),(952,37782953708079925550268453),(953,563017579627978772),(958,37782916828106975730901013),(959,9408884439714182652111),(960,7932987261437885997188),(961,84023517438316390830374918),(963,140754468831420),(965,53332152991775),(978,76473450452703651844030626),(982,1153061708313116862),(983,76473450461726243992961077),(985,1035953266741813278),(989,9335151512110216102050),(993,9224371949235441213587),(994,633902378470253114877692625053),(995,4464566976134219612168),(999,2147663877),(1002,15033966688),(1004,1751936540138848260),(1005,138546787393569),(1006,1769950938648330244),(1007,1787965337157812228),(1008,626473528865958842727098843298),(1009,1751958533056086060),(1010,1769972931565568044),(1011,3318039),(1012,1842008532686258180),(1013,9002984002601251741830),(1014,21763099804354644795244548),(1016,3252489),(1017,3318025),(1018,3350793),(1019,3219725),(1020,3318029),(1021,3186959),(1023,572010485097168925),(1024,3186967),(1025,3252503),(1026,25994340227052891329839108),(1027,8855446071661164216352),(1028,3350807),(1030,3318043),(1033,1301576577401798660),(1034,3318049),(1036,3219749),(1037,3252517),(1039,3350821),(1040,3186983),(1042,3252519),(1043,76473044552275886439604329),(1045,3350823),(1046,14352044320389790793794),(1047,14499618272979467206722),(1048,1783483730447679532),(1049,14794766178158820032578),(1050,1819512527466643500),(1051,1842030525603495980),(1055,3285297),(1057,3350833),(1059,64383048432322898945949748),(1061,15089995132187204485148),(1064,2576175533086661015109635825704990),(1065,3350847),(1066,1148557008301646014),(1068,3252549),(1069,3318085),(1071,3187015),(1073,3252551),(1074,3318087),(1076,14942340130748496445506),(1077,14647120165776485146642),(1078,14610298737421724516418),(1079,14757800630218742456338),(1080,161085299392611),(1081,3318097),(1083,3318111),(1085,105562915258500),(1087,32040260876468462656159764),(1088,1416267480067650652310865052586768851905495086),(1090,1416267480067650652312376283675285030976348191),(1093,604184865318429918686031954053),(1094,963850593599782998),(1096,100065357119620),(1097,9408965510005369061569),(1101,4169459613798752854093),(1103,9408924968812025651401),(1104,1008886589873487968),(1106,8449622215536330580174),(1107,657604719426961424),(1108,118761551454356),(1111,7121303500047816564823),(1113,9445746394416463192209),(1116,3837377681477190885412),(1118,32039928803546090067722260),(1122,981897982155816976),(1123,981900731069595794),(1125,46732801212424),(1127,1080973873946501225),(1129,9335137994714264248482),(1133,2150098844208105591415719610859524),(1140,7859209280796557885492),(1144,2576143349063638848935083852873732),(1146,1080922741421121609),(1156,4464575992131244785671),(1159,32040223829836485148057604),(1161,9003056068993060839629),(1162,1026930679089143913),(1164,125908511531209),(1166,3837377668281373466660),(1167,9371508989979435376660),(1168,609133602681357510002217107588),(1170,1080990367828877417),(1171,8560329707622524969126),(1172,12953288732),(1173,76775645023141754001875113),(1174,14363033782),(1175,106113341497365),(1176,77380661420849020725026967),(1177,3557064723),(1181,77380144857964065217847501),(1189,77078356160951919358484642),(1194,2515281262251981731508037960089628),(1195,85767611654165),(1196,1153061709319676077),(1197,13422362676),(1198,5030631864864080937448332884230327),(1199,40134254968849),(1200,1031433179205279846),(1201,1035937878343884905),(1202,1463717712080592900),(1203,563017030140862524),(1204,9298194966416557285481),(1205,8560262142083443753095),(1208,77380587633871627583520972),(1216,1035937877672796265),(1222,72846082639502610793832584),(1230,46733808074805),(1237,1080925488924762133),(1239,15033770080),(1240,123705863938078),(1241,1080989267109290089),(1244,1031444175731146949),(1246,1080989268317249641),(1249,1026930678418055273),(1251,1139533859148005463),(1265,1139529467276443669),(1266,1144046262788145329),(1268,51133398310982),(1274,2211045119104011747347490360803356),(1275,9408852910117939150934),(1283,1008926177124515936),(1288,40878649520431437027892218338399928488),(1292,9076811516241478590662),(1296,29139138748438),(1299,563003286044188704),(1301,68726724984883),(1305,8375677594009993519254),(1306,76473265976262312763760676),(1307,46732801212438),(1308,69827377741886),(1309,1315106070867517444),(1310,563012081533165641),(1311,1148524020670759074),(1312,69825297276990),(1313,626471412876826108361167896629),(1314,3837283095438514462741),(1315,46733271195701),(1316,41543364945224170678500901443360702517),(1317,1148550411634614491),(1318,572019281995743291),(1319,5192928265382676990855906528378902),(1320,9298240002412830990441),(1321,1080990369707925609),(1322,2150173131189928875084353894891550),(1323,8043501078399339872396),(1324,53331213074449),(1325,51682885394454),(1326,1153061709319864533),(1327,17044376567828),(1328,9408852906269715611798),(1329,69827377725500),(1330,7084410015748688412725),(1331,1080990367292006505),(1332,495453140528439366),(1333,977386680309416008),(1334,1080989267780378729),(1335,563009331076177940),(1336,1085494519158989007),(1337,702644564997996597),(1338,3837386691974577856580),(1339,9408979022453518377122),(1340,4464621033075656753200),(1341,468430991934496847),(1342,118761551192116),(1343,1017919075747807304),(1344,1040457422434017446),(1345,8523368657784919367830),(1346,69827377872990),(1347,2150175606465360032561456713416748),(1348,4169459613797410512944),(1349,631425288912419899384035377314),(1350,69827377872958),(1351,9445881522748867313852),(1352,9335097462319832735908),(1353,8486529217774857560160),(1354,972894631259349140),(1355,1153060609002873020),(1356,2150170653798176453410861072367660),(1357,262470492037476332793191841836),(1358,972894631594852404),(1359,14647097636781151133702),(1360,119989687954832939647385604),(1361,50583239294995),(1362,1099002018566676628),(1363,32989308690452),(1364,9003024536098215444676),(1365,972894630654926900),(1366,572019281996005438),(1367,1139529467276443796),(1368,8560262140434176327816),(1369,1153060609002676412),(1370,7969952819276588228755),(1371,1148522920622260386),(1372,77380587354571475543408708),(1373,69825498669118),(1374,76473450493253093336817872),(1375,1139532766213980314),(1376,2150183033198643116707902099070980),(1377,414377898989232148),(1378,508960090515644448),(1379,2271904730338006202848682145497134),(1380,604180029024783581220265033781),(1381,32039670540121858879045636),(1382,9445818456959444779215),(1383,623995533130310267332200071364),(1384,262473514794756239832910438404),(1385,572010484829143110),(1386,454914145604223049),(1387,8892344075503913148573),(1388,1139514621251829917),(1389,1144046262788087982),(1390,3984965149814021595204),(1391,75566866777478066511241399),(1392,69827377856604),(1393,54431530385428),(1394,76473634987712128990503090),(1395,436895898602479645),(1396,90713266470932),(1397,69825498677279),(1398,1026930679088848965),(1399,454914145604149268),(1400,9445602264932790042685),(1401,1080989267109322861),(1402,508960090381426720),(1403,314470321470415540720478142508),(1404,3837377684225433083974),(1405,9445818464106941382829),(1406,307042076661112988414421516332),(1407,1148555905367113890),(1408,16711688360),(1409,2039976),(1410,10133700616),(1411,508960090515308561),(1412,986405429537046580),(1413,414377898519330836),(1414,37783101282028116576337973),(1415,10133700628),(1416,1026930678417760325),(1417,68727664648261),(1418,9445881510652964102334),(1419,105011884277870),(1420,12214607905),(1421,85771907293237),(1422,4169432588350818664516),(1423,8412616123096320614420),(1424,563009333223923732),(1425,38387379737914290452594750),(1426,10804690952),(1427,68725651431484),(1428,563003285440069692),(1429,12885696545),(1430,4169419070955336572998),(1431,73753035317191154129543332),(1432,382843355278901268),(1433,92367500353631),(1434,46732801359908),(1435,8560320698775009263749),(1436,71333560125763489279221905),(1438,900799097895395409),(1439,92368641007625),(1440,20937612818534210775861838628795260994),(1441,105563586043937),(1442,69825297104947),(1443,436900846605959197),(1444,68725987065885),(1445,8892375605649576943782),(1446,140200686117036),(1447,15503720615),(1448,72846562295392469364818062),(1449,9999482902),(1450,9445881522749001547966),(1451,819740900598718549),(1452,12214525975),(1453,77078356133924276428005582),(1454,15503581351),(1455,463922444504735795),(1456,1499188),(1457,77380587593332083372916789),(1458,2040001),(1459,8855256863845388984352),(1460,572013783363952671),(1461,29139205685253),(1462,62870636653085369849487502),(1463,67128163885980343808785914185186852868),(1464,68725986730013),(1465,563000534983155732),(1466,604179726792851254215792926741),(1467,1134975282328625239),(1468,68723033915421),(1469,11275083809),(1470,29139205799955),(1471,11275001879),(1472,1031443076219117701),(1473,5192928282915385278563653845778485),(1474,7969952822024763129908),(1475,8486403079601895841820),(1476,9076811516241478590614),(1477,563017031214342189),(1478,864776898751209525),(1479,67625669918740),(1480,3910970979345934680080),(1481,534854477731978015660810477628),(1482,3984965149811403816965),(1483,50583239565348),(1484,9408852909567780593821),(1485,9445818464106941358256),(1486,1204384537726240838788763832915610643194134574),(1487,15052921508301967499268),(1488,495453140528291910),(1489,4058752127208035762198),(1490,77078356084376432981581986),(1491,14362869845),(1492,163),(1493,508963937397030929),(1494,572024230469492830),(1495,42041541452770861791971978035105660981),(1496,609136625549358438073316745351),(1497,139650863194285),(1498,1085494519158644788),(1499,901257829432703996034072281156),(1500,8523409190731657134287),(1501,9076811514592278274246),(1502,8275537588913694137928542201675842),(1503,972895730301067411),(1504,8301904131262011048076),(1506,954873083440439365),(1507,869298643609600157),(1508,8412616123095850827796),(1509,495453140528439334),(1510,21104030014092485191244337916989161525),(1511,1148550411231887567),(1512,4464621031974131597329),(1513,3837386689776091471910),(1514,8781695141208258961583),(1515,752161617890566242),(1516,9445746397715199697041),(1517,4685981958661636603974),(1518,9445746394416463552672),(1519,77380144799408473029337248),(1520,9445746396066402181280),(1521,563017031214735420),(1522,436895898267099168),(1523,463922444504735766),(1524,109962438271113),(1525,572025877991768095),(1526,2576175541247758973850308131176501),(1527,73753035317191151377784965),(1528,77380661366797577248817318),(1529,972894630653984790),(1530,508963937397014545),(1531,21104029996758301810123584488713207838),(1532,8302021240249378193558),(1533,9408852906269715513494),(1534,8892371100950437871782),(1535,14363033792),(1536,1144014369299554366),(1537,12953395252),(1538,40135731421201),(1539,168797668231353641805062934865283362586652),(1540,46733271146501),(1541,2150183033198864486649485104529412),(1542,72846082459336082153635976),(1543,544992186539229222),(1544,131400163344446),(1545,9408924972108614082722),(1546,70125999554385140944257157),(1547,1824004582758588422),(1548,17614218290706688381977924330357768212),(1549,604184865318429917036764512392),(1550,77380661380303427321823394),(1551,172884213875450591051404348008831652372526),(1552,6493974569610130817105),(1553,2150158272584468679683760567369732),(1554,778601280548179630242320159669288109678021920236249661484),(1555,454914145604149277),(1556,4169432588350818648072),(1557,53332018757661),(1558,382843355748802580),(1559,572010485164269597),(1560,314474553079809162984198832194),(1561,123314603042287727034376258),(1562,69826371133531),(1563,436895896656142358),(1564,572019281593180191),(1565,436899747496984607),(1566,1010193228048634083570570797104),(1567,869296994879152144),(1568,869294794445389840),(1569,9408979015304142626978),(1570,50583642480660),(1571,563012082606710829),(1572,53332421550148),(1573,1013429776953188544),(1574,572010485097603104),(1575,9445881522747390746814),(1576,4501460462632102674469),(1577,106115690905630),(1578,436899197338517535),(1579,46731391918099),(1580,1035953272043544681),(1581,1148536116775346377),(1582,1148557009375371469),(1583,572019282063188035),(1585,119860593524928),(1586,34155991781788153232621605),(1587,1148557008100139191),(1588,1067415241476603984),(1589,508960090381459488),(1590,69825297080351),(1591,7932996253789706584092),(1592,5172628539734992374234409397125310),(1593,4612194982366664212548),(1594,1135032458007085123),(1595,563003285440167968),(1596,572025879736918076),(1597,534854480019712092008292262036),(1598,1139528917520556180),(1599,9445746397715870974153),(1600,68725651234869),(1601,69827176046639),(1602,262473817100029646078455365636),(1603,70126220946838673564442760),(1604,307042983687519092713074475052),(1605,1040453574143418569),(1606,572010484829044787),(1607,25390246441303524251942918),(1608,9076798001594171465878),(1609,1148557009375387855),(1610,11252991316006586122306),(1611,68725651185693),(1612,544994935452770340),(1613,3837386691975785865248),(1614,77077913376038258994585776),(1615,2576175538829833561149505236582446),(1616,9445872513898264404125),(1617,141299458998384),(1618,307042983687532610109160570924),(1619,468429892825489444),(1620,20605184100368234123130393486312914948),(1621,96114288681857373186670622),(1622,69825297096763),(1623,9408839394920943370390),(1624,141295700902000),(1625,3837386693624248025165),(1626,1071983720276877513),(1627,468430992873545735),(1628,1098996520874180756),(1629,1022376496021151780),(1630,572024229395554336),(1631,4501496501875354517541),(1632,9408979012007084335266),(1633,108312969494662),(1634,468427692459982865),(1635,563009333156831302),(1636,1040449725718405270),(1637,74357239914028594649202823),(1638,9408979012007151460512),(1639,454892702778163205),(1640,77077913371531361771659426),(1641,572024229395554366),(1642,69826370846779),(1643,8043748802220925706402),(1644,247613700556333164107648778244),(1645,2271899778577775274351287710793772),(1646,9408924968811555889353),(1647,534854479835249140576971563142),(1648,8560262138234951237713),(1649,9408852906269715611783),(1650,8892375605650314944687),(1651,9408947493957323702462),(1652,7969961829224622252167),(1654,76473561164678446676459677),(1655,77078097884006443927306402),(1656,4686036006805034360880),(1657,633902378470248625024578281678),(1658,1139543212715417788),(1659,1085491219751510161),(1661,756674563970703433),(1662,631425893818038048723517841570),(1663,32040260898990309553471508),(1664,1769950940997263366),(1665,563003284903239712),(1666,468422194901835797),(1667,122408425186410819356295234),(1668,119688342092277903713206338),(1669,1085473625552068770),(1671,70126220933327874010955926),(1672,1135007168165814357),(1674,21103989431939094691250178431488901150),(1675,3984965149814424215629),(1678,70125667467949770584432773),(1679,70125667463443971732283528),(1681,5132046386948807711423298992128176),(1683,633902378359595187678180262094),(1684,4612231016111485501508),(1685,65289669010057028514799751),(1686,572025879736934462),(1687,8191327264457543311495),(1688,77380661420849022000152751),(1689,77380661434359821083852962),(1690,8560262142083442728969),(1691,17047150718),(1692,252565763055637102945328340998),(1693,1842000837849948164),(1694,4612154448320548937801),(1695,1067478469435760772),(1696,807168341448901064183173947460),(1698,12027664488512367419431),(1699,68726255427661),(1700,68725651497020),(1701,468430992672694351),(1702,864784046986764425),(1703,802216581217963559589350285382),(1704,436893149621911583),(1705,1148538315999994054),(1706,88255422209552704338296836),(1708,1098997070629675155),(1709,1076486768202145926),(1710,116554742792225),(1711,3911164660520807800852),(1713,53332622778385),(1715,68723033800733),(1716,572025879736934494),(1717,1035950524204638342),(1718,135805122830438),(1719,9335178535360469500129),(1720,1153060609606951141),(1721,1139537164663005286),(1722,77380144830940816776732848),(1723,74357719601440902302277839),(1724,1067410293070250052),(1725,1080989266169765993),(1726,119988581118653421796343813),(1729,53332488675359),(1730,62128917282833),(1731,4990042280206309504225034221305990),(1732,508963389319012425),(1733,1035937876733272169),(1736,633901773379937815928129691733),(1737,802216581217963555740656402436),(1739,1080973873006977129),(1740,20605326109423714648438051064108302364),(1741,9076770979996407218326),(1743,72845455400660107969831048),(1744,1148557009576534173),(1745,62870636630557474967060496),(1746,572019281391935567),(1747,2150168177918503742550628840783876),(1748,10810269458237556883522),(1749,508960089374457885),(1753,139103657795686),(1754,7969961830873688367239),(1755,8523368657785120546951),(1756,118209782145156),(1757,1013428127551529153),(1759,52232909922324),(1760,131404458352765),(1761,5704802357),(1762,69827377619015),(1763,2150175606465360032561454028734468),(1764,1098997070630109317),(1765,1121515068766961797),(1766,29139205857302),(1767,53329870954518),(1768,69825498578975),(1769,9445818456959444771017),(1770,972894630990553221),(1771,544997683828957251),(1772,9076811514592278274198),(1773,72846230064824316528500898),(1774,14227628085),(1775,9076883578784056991945),(1776,9445881521099398504670),(1777,69825498636355),(1778,1013428127551529120),(1779,8781695141208057897161),(1780,5839020054),(1782,9445881516150522241214),(1783,8523368657784918950023),(1784,7932955736241568268423),(1785,1153060608667033757),(1786,7674566190327676338225),(1787,8449622212787215868052),(1789,468430990793498671),(1790,9445872513900345172173),(1791,9076770979996205965462),(1792,29140346839060),(1795,1134986279256858657),(1796,9076798002144061571207),(1797,122608030015634),(1798,1080994217999245484),(1799,9335137996365948010660),(1800,1153045214162190431),(1801,77077913376038260135559344),(1802,9335137999112780685444),(1803,9445818464104860688529),(1804,77380144830927622167199917),(1805,1139528917520589001),(1806,62128917299217),(1807,72846340893922941463986312),(1808,6308945987),(1809,1130525566757953671),(1810,8302034751047589240992),(1811,67798659899040244571357978239244173341),(1812,1031448024021803156),(1814,32039928803546089866297350),(1815,9003051565391419875492),(1816,1139534415481462938),(1817,544994935452770372),(1818,1148557007496159389),(1819,53328260268040),(1820,1153061706366836926),(1821,6632662411320140293001569326694466),(1822,69827377520690),(1823,4169450606597887270960),(1825,8781695141207319584934),(1826,62871706577752443885592712),(1827,72845344589573134576918664),(1829,7084027159196987891778),(1830,4685909895017532907553),(1831,4990042282019735149658621567631494),(1832,119988581118653421796376597),(1833,9076622340864584368191),(1834,9076798003793396162710),(1836,72846340934460285912645768),(1837,1139543212245655740),(1838,7932955736241568268438),(1839,140204713058533),(1840,2211045120614873819911350741155844),(1841,752158319288533062),(1842,4501446951832146714645),(1843,1148557008704381135),(1845,53332152967199),(1846,117654254436385),(1848,1581123),(1849,67),(1850,5192925804921273141655915116216513),(1851,8855473108651420393540),(1852,563012082741321796),(1853,15053034108739421585474),(1854,9408924972109151125670),(1855,633883637795466583818462560413),(1856,10847153946333888954374),(1857,436896997912944672),(1858,37783433377475084505653318),(1859,31435650401713008532832279),(1860,1139543212715155613),(1861,8560329705974398378119),(1862,8302034751047790207121),(1863,563017029805056045),(1864,436900845800644625),(1865,572025878663061566),(1866,563000534513369133),(1867,53332622835729),(1869,1031442526463664276),(1870,544992186538844167),(1871,76473782561670205083631636),(1872,77077544251975361669415054),(1873,2150158273189152981948456065581074),(1875,5172618633494152180603390147264674),(1876,572025879535558743),(1879,1031441426750709908),(1880,1148541615004565708),(1881,77380661308242533205385361),(1882,508960089911697440),(1883,1148538315932352583),(1885,118761550553109),(1886,3911146639524423548959),(1887,1153045214162182304),(1888,468430990793383983),(1891,53327656263688),(1892,954875284611965093),(1893,1153060609002537133),(1894,9335137996365679403184),(1895,1139534415213011092),(1896,5839044627),(1897,56630687899667),(1898,1787969188669833225),(1899,4058752127208774099017),(1900,495452590638293065),(1902,9445818456959444754633),(1903,54432000286740),(1904,161631296610313),(1905,896276805966422114),(1906,563017027187785773),(1907,5192928283521803777459652908531928),(1908,463918595878494230),(1909,4169432590551519699012),(1910,508962288800735305),(1911,73752334255334215948738708),(1913,1148538315932745878),(1914,139652338819167),(1915,1376308),(1916,9408852905719624155286),(1917,53332421533776),(1918,508963937866604583),(1919,1139534415213011140),(1920,508966138500735047),(1921,999917878961578119),(1922,1040455223679312073),(1923,3911029531088892821543),(1924,69826371051551),(1925,71939388270291888180371598),(1926,1013429776952729733),(1927,7383104138712711135512219638857748),(1928,124808865546388),(1929,53332622811168),(1931,9445746393866439032992),(1932,67707889638215354966122592),(1933,4685896367176086364180),(1934,1035953270835585129),(1935,17046528094),(1936,262463237744553761983627837444),(1937,1747451633954234372),(1938,76775645023141753464930473),(1940,8892402627796626940069),(1941,30225580658762184805916678),(1942,3910970977696532979718),(1943,77380144655278989489971345),(1944,574474000446768720772995268740),(1945,72846230199944401588134033),(1946,572010485164662857),(1947,999917878961954963),(1948,10469253137),(1949,436891499951816733),(1950,152464114477142015958780081212698168205318),(1951,2150173130585465956269840052797468),(1952,4685803659968301963383698298781828),(1955,32644834507263269157642261),(1956,12953387060),(1957,77077913330993465621053602),(1958,69218862422775455957721223),(1959,119687567288493311217205314),(1960,68725181423645),(1961,77078245444448234050519202),(1962,262470492295739760873408970758),(1964,69824827506719),(1965,1071983720276615337),(1966,9371909829592087273534),(1967,963883583378350217),(1968,1148550411634647206),(1969,9076870068535266394247),(1970,141304224088176),(1971,17043772547080),(1972,563017030140936269),(1973,46732801130504),(1974,309519165997544756919495245870),(1975,1031441426146369683),(1976,427876601297010705),(1977,8892402629996791210129),(1979,3984965149812410785837),(1980,572010484829118496),(1981,8855464099249048592480),(1982,1139534415213011077),(1983,3394583752918373408805),(1984,1315079681447600149),(1985,468429893160902701),(1986,4685936917166730846270),(1987,38387896273771601955930159),(1988,68726725238869),(1989,92369446412309),(1990,279808000370424893023302664236),(1991,69827377856572),(1992,4169428084752600719433),(1993,8892344072205176938656),(1994,5131999341297973902823682334802054),(1995,70126220757666046120591496),(1996,4058752127208505663561),(1997,572010485164728400),(1998,4685981954812607651913),(1999,279807395833728110513388732462),(2000,4169450606597887303728),(2001,454910297112125460),(2002,454910297112125493),(2003,139103321907368),(2004,563003286044237904),(2006,68723436593188),(2007,572024229798355023),(2008,454910296508039221),(2010,572013783632502857),(2011,1031442526463230085),(2012,3837359658831538552840),(2013,31435797993689342836023328),(2014,14647043593584213409810),(2015,68726725271643),(2016,1842020080779714564),(2017,140754468831293),(2019,37783396483986388941447241),(2020,508967238012370989),(2021,119989097659022580941733892),(2022,436892599463444511),(2024,4612235519711716900941),(2025,1139540463197888669),(2026,17614238560733868883469583799518683140),(2027,554003234286264358),(2028,4685981958661636603942),(2029,468430992672546863),(2030,4169432579004164341805),(2031,77078356160951921304838306),(2032,508963938873499696),(2033,262470492037476336642019180553),(2034,1010193228122421062063626649629),(2035,123616465476733269268643844),(2036,51682885550111),(2037,572025877991931983),(2038,2515281263158786803703400460992540),(2039,47830836420628),(2040,12839492374438441771036),(2042,68725584339004),(2043,138552828133500),(2046,69823399142073764716929186),(2047,1139537714687090857),(2048,116561655931021),(2049,869283245211238428),(2050,10847153946334090280966),(2051,1148550411634647238),(2052,4612176961917619044372),(2053,37480611392548597035008028),(2054,468418346611146757),(2055,9408695262138332397718),(2056,139100905979932),(2057,140200551833772),(2059,9408663734191759081622),(2060,9335137994714801275044),(2061,2028451434957481429006789376000004),(2062,572017632124198943),(2063,77380587593330981645754388),(2064,141304224686176),(2065,37783101295547712356818964),(2066,307042076661112988413951754284),(2067,1148557008503029860),(2068,1787965338030366724),(2070,9445881521098123124919),(2071,12886286388),(2072,47832312832029),(2073,10810242428942808555524),(2074,8560329705973458854023),(2076,9113790580479540109508),(2077,1157564204669861984),(2078,9003096605238333579460),(2080,1842008535035191302),(2081,1135026966690889852),(2082,1581086),(2083,77379554490013088876109844),(2084,17047232638),(2085,279807698249713506401535770640),(2086,105562780123156),(2087,1134999473597825086),(2088,122105677222651654631161873),(2089,262468980880201815603684622340),(2090,9003096601389706879145),(2091,1085493417432424617),(2092,170158797597617918186886011465999340421166),(2093,119860593524904),(2094,8043748803320638677191),(2095,6198583443658929414210),(2096,77380587467212049937047700),(2097,468430992873914404),(2099,9445881510652762874046),(2102,17593662578695),(2103,20771662150581448055358514477337526316),(2105,2080894),(2106,14462715784781162397702),(2107,77380661402831324217827543),(2108,9408884439714383716527),(2109,88255274419400942188396548),(2110,959353042293014660),(2111,117108525670534),(2112,131948912320545),(2113,869299743725289634),(2115,1842018981268070406),(2116,572024230469156911),(2117,631415616657173125778357067908),(2118,69825632911422),(2119,9445746397715736567965),(2120,8412602599105513791591),(2122,141303419248764),(2123,4685981960860726591535),(2124,70125667467950870096281735),(2125,11732521078685365026839),(2126,16107708528),(2127,572025879400980509),(2128,10773348928149528936452),(2129,107),(2130,628947897750361596845895303334),(2131,633902378470293668715352744098),(2132,307041169819187842248950194204),(2134,74357830281905344559308966),(2136,1139548160853319905),(2137,3136252770842604445716),(2138,119988322805678049767612420),(2142,563003285440184340),(2144,1076490610653593680),(2145,9335128966624020021405),(2147,31435797993673398306627605),(2151,77077839584549018143350918),(2154,1112516666678870180),(2155,2535563671855448907461402672087084),(2158,9445818456959042035872),(2160,572019281996005467),(2161,20605184107795874617124120365495451668),(2164,37480611392548597034950684),(2165,37480611401557445557133340),(2166,136352395239544),(2167,249),(2171,963883583378350223),(2172,9408979014204631015586),(2174,53328394502164),(2177,46731324792854),(2180,77078356138428975969476770),(2181,8449473569807236481158),(2182,77078356138431724748464290),(2186,631419546256495266526410383522),(2187,16644579448),(2189,15436619878),(2191,626470202548869286095286640745),(2196,140754468757692),(2197,42540427911505465924779328036943560866),(2199,4464621033075992297545),(2203,1103503969194827933),(2204,77078356138405333248000157),(2207,1153060609606852813),(2209,20605326116852563957543899932555493420),(2216,40134322061329),(2217,1130507972356915350),(2218,1139544861982875836),(2219,4169459613796068098093),(2221,18777455061154226417482990611476201518),(2222,1026930677478531177),(2223,954878033323925636),(2224,30226134187202777844858884),(2228,8412417925680926089244),(2229,631419546256301607894142754978),(2233,3579091728801565245449),(2234,14228455511),(2238,8560320698775210991749),(2241,77380144830941916288123055),(2242,1139529467276009619),(2246,9408979015305484837026),(2251,7859159740101682143365),(2252,1040457422299799716),(2254,508963937866588197),(2257,1026935627428962436),(2263,2150185501824502583400235148558340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719862 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4a0ecc06b03b1 0x6b406386eb0d8e 0x31e2df85c107ce 0x1b1c0d687d30b85) (w 0x2c406384870912 0xbc01a81530422 0x1c2426585890a62 0x37241bc8f7d0022)) (q (w 0x33a40078dcb1baa 0x12943a682290a02 0x21ec0ec82bd00d6 0x1ac28084a519d2) (w 0x3c14185400f857a 0x1d3411481d9001e 0x3c144be400f894a 0x2ee44be4035801e))) (q (q (w 0x1ae00784a50a02 0xc2a063c00f12f9 0xfea01ac06b006a 0x14bc06d83df00b6) (w 0x1c1c0638cc90756 0x11ec1b883270d26 0xd62528501006a 0xeb4035cd2b1b35)) (q (w 0x3c06d812e818f 0x1a4c38380c7064e 0x140423d8371094a 0xaf65ed898883b3) (w 0xf7e5168d69145d 0x17e41ef8a530579 0x13d42af838b1306 0x24640ec85071712)))) (q (q (q (w 0x1cac70d8035001e 0xdc425286930e0e 0x193449a41d98a02 0x25b433287d11cea) (w 0x261c4c488d5213e 0x41c44842bd8bf2 0x31c193800f1baa 0xdc425286930e0e)) (q (w 0xaf2063c50108f6 0x2a7470d83f3001e 0xdc425281d919ba 0x31c01a850108f6) (w 0x6401e801a818f 0x29cc08884f709e2 0x140438387111b92 0xb2a00cc0c7094a))) (q (q (w 0x14041d68f03131a 0x417427a403d8fa2 0x8a4665812f1bb2 0x162429841d98a02) (w 0xd4c27b82130806 0x84e0ec8711025e 0x140427b8bf9002d 0xf476e42bd875a)) (q (w 0x39dc4c3403d801e 0x38343c4835b0bf2 0x54e0a9820b05c6 0x9440528dbb0359) (w 0x379478586c5040e 0x54c298830b08e2 0x13b402d8061007a 0x37242648213057a))))) (q (q (q (q (w 0x1c1c388873f0e8a 0x2464252850103b2 0x31c01a85f9001e 0x162400c8e54807b) (w 0x29f406d84f70036 0xf406385010026 0x261c7e9896c8033 0x260c7198e790cca)) (q (w 0x13241ad898512f6 0x6439f84a50e0e 0x140448c800f006a 0x14c45a88016806b) (w 0x17041f281670dc2 0x18401a84871dba 0xeb415e84ed00b6 0x6406384a50a02))) (q (q (w 0x14046ea83fb0e22 0x41c0ec8019020e 0x31c00784a50032 0xde400788908033) (w 0x13343838ccb0996 0x140406384a50032 0x39540718530801f 0x8a4007801b0b12)) (q (w 0x6426687070e12 0x3e2528501018e 0x1e9a00cd09d133d 0x6e3a287670b26) (w 0x33d47be8e151dfd 0x3c4c4364035801e 0x3e4099803d8fbe 0x23dc00e88f8814b)))) (q (q (q (w 0x3a7a063c90b1202 0x54e141871d0e1e 0x235a063c321018d 0x59e0c8873b013a) (w 0x6b64cb8aed18e5 0x69c5c982f1232d 0x268c46b88b70216 0x3df4510895f132e)) (q (w 0x78c6dc88f900be 0x2e2408c8a1909f6 0x1684180862d0e92 0x43bc4d0800f131e) (w 0x12343e941d992da 0x235c0d38e8d0b86 0x3df44af88b71442 0x25b479b88f910f6))) (q (q (w 0x3824007898f03b2 0x2e2408c84fb094a 0x295a0ecd0ef0e92 0x1a5c074871717d2) (w 0x28e4542813d063a 0x22cc062909500de 0x235c45b81a7013a 0x12044c78a2112be)) (q (w 0x84e47c855f18c6 0x268c3878e531471 0x157c3a48eff0992 0x129427d858f134a) (w 0x29943c389a28453 0x2ecc2dc81a71472 0x22dc15a80c5063a 0xd54037807b0522)))))) (q (q (q (q (q (w 0x34fc8d18421078e 0x18ac114835b06fe 0x24dc0f1805f132e 0x13d46f7896d0716) (w 0x263c3a4891b0232 0x1624631855f001e 0x269425284fb1772 0x17e87789a10b1e)) (q (w 0x3143e991851a99 0x69c459809d0426 0x28844b688d71b6e 0x263c4af88b70906) (w 0x163c4d288f9001e 0x13ec5dc858918c6 0x17e02f90ef094a 0x18b44cb8631133d))) (q (q (w 0x84e87789a10c56 0x297a02fc05f126d 0x133446b811901d2 0x2e1433184471bde) (w 0x129427d88f900be 0x2e140ec893680bf 0x129427d805f1c12 0x7247cb405f8e92)) (q (w 0x1f0c88a8269025e 0x318c5678767226e 0xd6c24185d10c6a 0xf1445b88d7132e) (w 0x1bc03d8f51165a 0x333409e844f1346 0xc040c78cd10b82 0x168448d813b126e)))) (q (q (q (w 0xe2c02f899101fa 0x1d24279811909de 0x38c88585f283b3 0x318c3e98abf0e5a) (w 0x120c24685d10c6a 0xf1445b835b15da 0x170c09e844f00f6 0x4ec49b818f0b82)) (q (w 0x264407e90ef03b2 0x13bc1c583bb00be 0x7663a484f30232 0x63c2e0848d0e75) (w 0x764316899f0276 0x26843a484f30232 0x17c4c880fd21de 0x268c84a8d7083b3))) (q (q (w 0xc7419b8a8d05d2 0x13ac34b8ddb056a 0x17445fe8f5b03c2 0x163c4d287491236) (w 0x7865a7896d0c76 0x2c412c871712d9 0x32403f808904ba 0x64413f88d71c8e)) (q (w 0x23e40c7873b02ce 0x1dd45db41678902 0x18ac7d885dd0982 0x225c4c78aed1792) (w 0xda40379029190e 0x262c09d81d50282 0x1624631840511f2 0x3f487789a10b1a))))) (q (q (q (q (w 0x7844cb805f1322 0x59c240863b0d9a 0x40bc2c6858918c6 0x263c3618cb482cf) (w 0x43bc4d0862d14da 0x3d6c4cb41e1933e 0x1a5c817896d179a 0x8a64cd898b150a)) (q (w 0x177424d8da51f3d 0x265c4c58aed1792 0x2efc0408f3084b3 0x14046258ab11a3a) (w 0x318c48d83ab0c82 0x962134c58d0b12 0x96607e899703aa 0x18d47a081cd1521))) (q (q (w 0x2d3c13482590ba2 0xc74063902f12da 0x268c63685a11236 0x59c4cf81e10452) (w 0x16342c48c63080a 0x157c47c858f134a 0x456a114c05f1322 0x9a47ad899715da)) (q (w 0x1a8434f896d1316 0x1e6c37c875d0d2e 0x78463682290f32 0x17c4c88167133e) (w 0x269447c858d0abe 0x3daa0b3c9370b1e 0xb0412d806f0232 0x84444581cd0e1e)))) (q (q (q (w 0x3c944f28f41040e 0x18d45b08f5b1256 0x7860f187490ba2 0x440c76a88830ab1) (w 0x262c08c88f91ed6 0xad43678b168423 0x19940a98211030a 0x1bec24e849b1dda)) (q (w 0x2f2426085dd1346 0x1d2407e81d5161a 0x265c87789a10c5a 0xae40a9c3bb15da) (w 0x246c49b81e303c2 0x26443c681670b42 0x24da0f0c99f00be 0x25840a942118572))) (q (q (w 0xec41088937169e 0x26442d085f903c2 0x54e4cf816700be 0x13bc0f0c71f14fd) (w 0x54c4c783ab0a02 0x59c3a485f909aa 0xeac0f0852c82a7 0x26942fc84d5131e)) (q (w 0x16ec49841e182a6 0x3147868bbb0ece 0x63c0c888d70132 0x4ac6a688f9025a) (w 0x4ec07e82b88257 0x1d244af88b70256 0x4640b3805f1322 0x172c0d6412b91f2))))))) (q (q (q (q (q (q (w 0x1aec73386171346 0x24dc5a789610256 0x17c4c887490bf2 0x26840f0862d0776) (w 0x26946dc899f21de 0x76415c412b82a6 0xec409681e102ce 0x24dc09584e909ce)) (q (w 0x7245f78c1a8257 0x1c3c148916b06aa 0x114c7f1412d8ba2 0xf1429c849d035b) (w 0x76626084bf078e 0xd6c8238c690be1 0x7244d18a3d03b2 0xad480b879f1ffe))) (q (q (w 0x246c7ad8697025a 0x2684316899b1316 0xe2c15c80fd21de 0x126c77681ac825b) (w 0x2f240c287c7093a 0xe2c1d9812d132e 0x1d244cd898b1a1e 0xae407e83bb02ce)) (q (w 0x43bc4d0805f1322 0x13e43038208825b 0x2f2481184971346 0x3f40968635132e) (w 0x4ac49b8b4f0572 0x26940f083bb0c5a 0x17c4c8874902a6 0x267c0b390ef1342)))) (q (q (q (w 0x20bc44485808257 0x19f432185ec825b 0x72c2f8418586e6 0x93437741ad8c96) (w 0x2b2c7d241e196aa 0x22fc2278e968423 0x8a63268e170dea 0x261a126c50b1325)) (q (w 0x261a12cc2a11456 0x27f2134c8d505fa 0x230215ec8e116e2 0x442160c8e3055a) (w 0x132c38f84a922fa 0x190c1bb87330992 0x20470f80168597 0x129c3b18357030a))) (q (q (w 0x13245c08d590e3e 0x190c1bb87331752 0x11cc7a642cb8596 0x12a4463876306ae) (w 0xb8e32183771752 0xba600b84732131 0x2aac5d483571539 0x25aa193c3770596)) (q (w 0x1cc2174c2e908fa 0xc9a19bc1d10e3e 0xb2c19b837705d2 0xb2c54e42e98c86) (w 0xb2e17484a706ee 0xba679c81991181 0x22ac462810d1611 0xc9e1bb819d0342))))) (q (q (q (q (w 0x40f436f81f10925 0x190c1bb87332332 0xcde21482cb07a2 0x8a61148feb10a1) (w 0x25dc1a9c2bb1325 0x374438182290ad2 0x14d475780e90546 0x113c5708f8f0a8a)) (q (w 0x6f41658e7309fa 0x1ba433284290396 0x9ba114c6e70dbe 0x68407488c3068a) (w 0x15a475485b11e22 0x37447d688ff1f36 0x190c39982290bda 0xddc245844f09fa))) (q (q (w 0x6f41658e73066e 0x40e20e5c4290396 0x1efc3d68cef0dbe 0xcde0d088b48453) (w 0xaec114855f0b62 0x8a682b844f169a 0x8a44cd83a511f1 0x2ea41dd8733049a)) (q (w 0x13f41bb848b0c86 0x72c83984290596 0xb1c19385b08397 0x1e9c55b8b4d0abe) (w 0x8a62848ba90f52 0x16c419b82bb0e75 0x1b7c37382291dea 0x435425785f10e32)))) (q (q (q (w 0x122c22786430396 0x10a482b847308fa 0x72e16584fd06ee 0x381c00481a1117d) (w 0x6b42fd85ec8453 0xddc399867b2032 0x2ddc4fe41ad8c86 0x10a422785b1035a)) (q (w 0x13f424581cb0452 0x129c46341ad8596 0x6b44d741cb8952 0x141423e84730396) (w 0x6b44a142298596 0x141423e84730396 0x26ba0d6c2290596 0xad2114c2cb0a0a))) (q (q (w 0x16e1f0805d00b6 0xb2c28282291285 0x8a6034874080bb 0x17c2146c28d0e49) (w 0x339a0e7c67f039e 0x129c17143278e26 0xcde1d288f685c7 0xcda1b9c7bf0599)) (q (w 0x244c3897f0776 0x17416584fd12ee 0x35ac35a8326866f 0x8941b986f687a3) (w 0xddc82b867f0be2 0x6b416585090c86 0x16e114805a844b 0x20412f806507c1)))))) (q (q (q (q (q (w 0x74c35b826b03be 0x1c8414784af042a 0x6b4321837700b6 0x2ea41128ab70e8e) (w 0x6d415a4065866e 0x74c0fa81f107c2 0x1d1c0d6864306ee 0xcdc5d48225156e)) (q (w 0xb2c27e80650262 0x77e1e883b8836b 0xb340f787bf1a61 0xad40ef83e103e6) (w 0x6d425787190e42 0x190c1bb80650262 0x6b4165850909fa 0x2ea41128ab70e8e))) (q (q (w 0x77c1f04065866e 0x2c01d802f095e 0x13f4321837700ca 0x89455b81ad0596) (w 0xcaa032c3371752 0x2ea411280650ba2 0x130c19b86430e66 0x3b1c45340658596)) (q (w 0x6d664682a28263 0x5020efc2bd0716 0xf84799806f0332 0x3a40d6810703be) (w 0x19ec0de82cb09fa 0x74c02e806520e6 0xec1bb85ed0cfe 0x77e3998643095e)))) (q (q (q (w 0xf84799806f0261 0x6b45d481df06aa 0x19fc0e9805d01d2 0xec39983770bda) (w 0xd4a098c643095e 0x2041f0838b036a 0x41cc33f81d30262 0x12bc2f681bd0076)) (q (w 0x6b432183770e66 0x194074833700ba 0x3d72098c2cb09fa 0x41c446805b063a) (w 0x6b432182bd13fa 0xec3908713066e 0x19402e9073146a 0xddc0de82cb09fa))) (q (q (w 0x74a0dac1310bca 0xc7408c8f291466 0x1e543cc8a5b0d2e 0xa8c37e81b50ad2) (w 0x3a419b81ad0c86 0x41cc01d81bd0262 0x3aa201dc05d00ca 0x239c570834504de)) (q (w 0x6d65b8875b11de 0x6743ff84d30079 0x28c450d88ed0ad2 0x3b4421381b51446) (w 0xf8415e838b0772 0x2c00f802f0216 0x3cf42d8402f81d2 0x1ffc0a08f791e26))))) (q (q (q (q (w 0xf62b484d9033a 0xc745208f591215 0x23b4083835900b6 0x286c2b484d3007a) (w 0xeec4fe8a231462 0xf6390871301d2 0xc748418f5d1349 0x41c0da82bc83a7)) (q (w 0xf40e9805b06b2 0x199433f8e73005e 0x174401d90190be2 0x19409887130e42) (w 0x1b341bb8ba901d2 0x6b416584fd0c86 0x2502017c33700ba 0x11147a9907315a6))) (q (q (w 0xc41f0838b1ad6 0x73433f8ddf0016 0x1c6c24b81cb05c6 0x12bc2f681850e2a) (w 0x2ea40178f111d5e 0x13f432183770e66 0xcdc02e81ad0596 0x113434b904e8017)) (q (w 0xf84839811700b2 0x16c1d4831d156e 0x12a40e5867b06ae 0x17b40c281d10e2a) (w 0x2ea47888eaf0572 0x73c0d685050e66 0x2c14483770c86 0xbe16584fd066e)))) (q (q (q (w 0xcdc00580411345 0x17b415591548063 0xddc399867b2032 0xee017800b0c86) (w 0xf600582a9005d 0xd6402d8ab703a5 0xc401e90d5095e 0xbc084810f0076)) (q (w 0xcdc00581cf0512 0xddc5d481ad00ba 0x2e16584fd0c86 0x29aa017cab70f51) (w 0xeec165800b0966 0x142400590ec8063 0x2c4a780310596 0xfea005c2cb0a12))) (q (q (w 0xc674d876d0212 0x1a6c1cc8ba109b5 0x15146c1403b8ace 0x16e2b58f12807b) (w 0x1763b087a1214d 0x53a032c5050c79 0x83c47941098742 0xcf41a4410f967e)) (q (w 0x43c14081ab091a 0x2a1451c8697063a 0x250c49b80330fa2 0xc52087c1091692) (w 0x45e8ae874b0ba2 0x43e468810f1279 0x457416484dd20b5 0x36c49041319b16)))))))) (q (q (q (q (q (q (q (w 0x1b8c2c48dc9099a 0x4c43a487331bb2 0x24446c58d9722ba 0x4c627d84a5001e) (w 0x22c40a7ccf7126d 0x24f427d88f312be 0x24d20c2c119001e 0x129427981ad8e9a)) (q (w 0x73e0c281b589f6 0x24dc2cf81a91f25 0x12942668663126a 0x16342c4905b09f6) (w 0x8a42e741d1839e 0x167c18e810b020e 0x366c4a889351472 0x1c1c38786630e5e))) (q (q (w 0x614283895309f6 0x73e0e881cf0abe 0x53e1e3814f167d 0x53c1c581ad09e9) (w 0x6140e784c906b6 0x24f409884fb094a 0x2884468414f801e 0x1cdc2e781190216)) (q (w 0x1d346da8bbf1b36 0xd140508834830b 0x17dc00e89510eae 0x47c08d815300f2) (w 0x23440c88a210282 0x251c1d988e906f6 0x24d40c2838b17b6 0x24e4488894918da)))) (q (q (q (w 0x3c49e813109f6 0x54e074814f129a 0x5820c2c1190369 0xdec4a88e090e92) (w 0x24dc2e188d10f9a 0x61409d818f0322 0x12940a9855f0306 0x1524074814f09f6)) (q (w 0x31ec468415391e6 0x24dc17882fd0356 0x25145fa8b931162 0x2544331873306b6) (w 0x54c55784cd0996 0x24f409884fb094a 0x4c60a7894d001e 0x133426587332121))) (q (q (w 0x54e0c188f2829f 0x31b42fa814707b1 0x2da47848345083a 0xcc086893d0afa) (w 0x24dc468813d02b2 0x4244a48fef0242 0x109c086c8f301d2 0x5720a3c1311282)) (q (w 0x125c0ac84cd0e66 0x23cc4a98f59126e 0x3a3426585910892 0x250423c83f3034e) (w 0x40c477b415d8262 0x25040a3815d11a2 0xa9a0a3c8f30262 0x22c40ac893d16fe))))) (q (q (q (q (w 0x5863de8dec82bb 0x4c44a0815d126d 0x4f20aec14711a2 0x2cfc5bf8bf51d76) (w 0x24f475f87d1129a 0x4c44a081590352 0x24dc0ae81471162 0x365c3e88ebe828f)) (q (w 0x51c49b81590352 0x1f44708810e82bb 0x24dc098894102b2 0x10620aec15d08ee) (w 0x5746cb8d7b0ade 0x51e0a386190ea2 0x35ec2b7837712d5 0x243a8816d1b2e))) (q (q (w 0x57630c81311282 0x15f408781a90b79 0x564019893d11e6 0x24dc0a381311282) (w 0xc5434b8c30821f 0x1ccc4a286530cce 0x13344a387070e16 0x1d4449c8949029e)) (q (w 0x53e4a08109129a 0xbdc1788bc111a1 0x26e421089451726 0x132c0a784a70396) (w 0x25340a389391292 0x2504084810f02ba 0x51e01984290262 0x253401984390219)))) (q (q (q (w 0x10a449e81311282 0x43649b810f028e 0x10417d841d1e41 0xc7c2508fe9072a) (w 0x3d642be89350642 0x25244798beb0242 0x434282893d1272 0xcc09889410212)) (q (w 0x2204563410f926e 0xc8418f8fe9071a 0x15d45b48f090afa 0x214c191414797d6) (w 0x51c479414f977a 0x3e3c3ab877b0826 0x16840848033021e 0x24dc4a489390966))) (q (q (w 0x25040868505127a 0x3eb4020410d8262 0x30a401589350646 0x20bc6d38ed5109a) (w 0x3e7461c853510da 0x1a5449c89490c5a 0x1d5c7b48a3909b2 0x42408689430ad2)) (q (w 0x1dea087c159127a 0x14d40a7822d05ea 0xe4c0878ac70aea 0x24e44a48159127a) (w 0x3da451c86951d52 0x37142b48b490eae 0x24dc08689430212 0x214405282a0821f)))))) (q (q (q (q (q (w 0x251c30c81168263 0x109c2288faf1d0e 0x564020893d0262 0x1c0c24f8123126e) (w 0x1e2c56984e1126a 0x1a5c26c8f69021e 0x252475487570ad2 0x250c08484d51272)) (q (w 0x28e2084c549021a 0xfc441b82311666 0x1d5c65e8545021f 0x45e4a485351272) (w 0x3b5409f902911e5 0x45c1a280f901da 0x1dec2a2853510da 0x24e449b8159127a))) (q (q (w 0x250c3ab8cbd1292 0x43a08bc549021a 0x1d5c65e89391292 0x43e17d810d1286) (w 0x43a098c563096d 0x24f408b81311a06 0x250c2a4893702b2 0x179c55d410f821a)) (q (w 0x226466d87e31a0e 0x1dd433a8f35112a 0x250c5bd810e822f 0x15c4636410f821a) (w 0x250c2a488f30263 0x24dc7a4810f021a 0x254471a8936821f 0x6948cb4147821e)))) (q (q (q (w 0x331445889370626 0x3edc268915d06b6 0x24f439784a50216 0x43c4a8810d1286) (w 0x250a0a7c1091282 0x51c4a9810d19f6 0x79c6f84159927a 0x1e6449a837b063a)) (q (w 0x1c743aa857120c2 0x2a5c65088f31a7e 0x25347b287bb1d12 0x53c49b831302b2) (w 0x250c488814712a6 0x1cbc0848941021a 0x40a2084c10f12a2 0x21b40208dcf01fe))) (q (q (w 0x24e44a48fcd126a 0xcc0ce87ff1e76 0x24f44a2915d11e6 0x4344a1810911a2) (w 0x25347b28a96828f 0x43e0878951061a 0x23ca0a7c10d0535 0x1e479d87ff1faa)) (q (w 0x43c07a81410276 0x25240198147029e 0x23440ce893d1272 0x24dc08689430212) (w 0xe7a084c6b90852 0x3c04231845f1c76 0x43631086990daa 0xc341898ae711a1))))) (q (q (q (q (w 0x250c08686650f12 0x1d5437d8055044e 0x18847ec8bad17b6 0x24e44a48b01129e) (w 0x1cb449b8109127e 0x24fc6b483a112a2 0x3e2c0db40558212 0x163423b8ad70b8a)) (q (w 0x42401b893f0116 0x3e2c592410d8fa2 0x42449f8ad70b8a 0x354051410f8fa2) (w 0xfc47aa8705210e 0xd741cb85fd1596 0x145c1e583c906c6 0x1204246905b167e))) (q (q (w 0x24fc49c8949089e 0x2cfa051c93d0212 0x24f42e2810f0356 0xe0a06ac7d10116) (w 0x22c4020819501fa 0x23cc33e8f73126a 0x28c06a858920b6 0x2a1434b86a3021a)) (q (w 0xdc11389510eae 0x253404585f91b16 0x253c084893f00aa 0x2342087c9371602) (w 0x3d947448d91185e 0x252407589510cf6 0x24fc49b894d1272 0x45a075c8f30212)))) (q (q (q (w 0x2b847b482d10446 0x1d5c51c89670a82 0x43c0758942822f 0x352202ac54900aa) (w 0x3ae5238a9b21ae 0x32b43ba8c45193d 0x1a8434f8c1f01d6 0x3f45428a3d068a)) (q (w 0x3ac7d3895081d7 0x24fc49c894916c2 0x89c4a840eb8212 0x24d20a3c757021f) (w 0x2bc2ce895301d6 0x3ae877893d129a 0x3ac0a7d05f1285 0x24fc49e89391292))) (q (q (w 0x94418440eb8212 0x1f247668abd16c6 0x1cb42e8862f1226 0x40f401f8385029e) (w 0x2524396867b0b2e 0x24fc49e89391222 0x1544a380eb0212 0x24dc08b8032829f)) (q (w 0x24fc2ea89391292 0x1f4437641178212 0x12045428697126e 0x163c82d89530cfa) (w 0x24fc1d089410b12 0x232c77b41598212 0x22c459f88f3032a 0x5643e885c5091a))))))) (q (q (q (q (q (q (w 0x250c1d0894114e2 0x53c4a886cd022e 0x24fc49e80eb0c5e 0x56602a89470212) (w 0x6a459f8f8b0281 0x24dc0ac818f0356 0x53c4a881171286 0x24fc49e80eb0d9a)) (q (w 0x21449a40eb8212 0x4243198037010b 0x1544a380eb126e 0x18cc0428936806f) (w 0x21615b893680ab 0x118c89740eb806e 0x53e5998036822f 0x16dc61886a1183d))) (q (q (w 0x8543b5905a82b3 0x174448886890d0e 0x114c36a415d8e92 0x564096843502db) (w 0x5744a88f89147a 0x2bc49a8b6117aa 0xdc49c8949129a 0x43bc02a893d09aa)) (q (w 0xe2c0758109127e 0x1d242e8860d0762 0x1dac10a412d8cca 0x24d43a485d117aa) (w 0x4b433f867d20b6 0x174430683b11222 0x1bc6d1412d8e92 0x2bc1e283c708ce)))) (q (q (q (w 0x28441258255129a 0x3d8c877893d03da 0x576306838b0c1e 0x5745b080fd1661) (w 0x40040de803f22be 0x4b42f685ef06b6 0x1834084893f00aa 0x2e5a096c7490ba2)) (q (w 0x7620aec0fd2012 0x254c0ac815d074e 0x25340578a3d0b3a 0x43bc49e89391292) (w 0x566084893f01fa 0x416c1a491371a15 0x6a45e3893b055e 0x2f540ac89370fa2))) (q (q (w 0x250c01b855f1222 0xec41c5860f01d6 0x23443a485d10c1a 0x15439689511ea2) (w 0x42449f812d0d16 0x3f40a9412d926a 0x24fc01b8153951a 0x1a2c09686970212)) (q (w 0x5662a4872d12a2 0x24fc01b81530a91 0x54e09686970212 0x2e5a0c2c7af1cb5) (w 0x380400f882d1e46 0x2ebc215845d1b32 0x199434386d50dae 0x25442ea89391292))))) (q (q (q (q (w 0x24fc49e80fd1b7e 0x6f459841ad8212 0x3f42f685ef06b6 0x295417f886c836b) (w 0x10ac22e801f036f 0x1a1c0d686d5175e 0x3f46df81b50cca 0x24f44a889391292)) (q (w 0x25340578109127e 0xdc0a98951030a 0x43bc02a85d109aa 0x4b434b80eb1286) (w 0x89c49b40af82b2 0x2be0578ef681d7 0x23ca096d0ef0599 0x4b45b041538afe))) (q (q (w 0x5665998942825b 0xbd47d68c090389 0x95c4348f6d103a 0x23cc2bb857f0142) (w 0x254451e87571716 0x24e44a48159003a 0x24f4317894d0baa 0x4b45b08109127e)) (q (w 0x152402a80af006e 0x21846a04055926a 0x24dc3e68bd8815f 0x4b622784671162) (w 0x56634c821d14f2 0xf14010849d1541 0x117426084bb0796 0x20dc33c8e7b06ba)))) (q (q (q (w 0x3db44a881591062 0x188c2af89391292 0x2542010c109127e 0x8461886d5025a) (w 0x188c2af89391292 0x23ca010c9430d32 0xdc59980210aee 0x1544a3894f0baa)) (q (w 0x8740248f2c8043 0x3f8430283c90daa 0x2524010842f08a6 0x251c34c8623006e) (w 0x251a010cb0300aa 0xc7c479412d949a 0x3bf47eb412d825a 0x24da0acc6990c16))) (q (q (w 0x251c34c8797028e 0x23cc1908b331286 0xdc02a812d0042 0x25443aa90b08043) (w 0xf12096ca8d0f2e 0x250a0a3c35d08b6 0x53e0a780eb81d6 0x295409680ef1ee1)) (q (w 0xe5c1ae80a31eaa 0x145c1e483cb085e 0x123482d88b1167e 0x43406a844f0902) (w 0x157c49c8949126e 0x18941dd84d5006e 0x844a68b03129e 0x42449f8055128e)))))) (q (q (q (q (q (w 0x16840a789510eae 0x116c5228be48147 0x88c7168cdb06ba 0x259c16b8ae1072e) (w 0x18942b1856d0a82 0x28c4a140d58eae 0x253c0a7895101aa 0x24e44a480211606)) (q (w 0xdc2ea8109127e 0x24da010c055128e 0x54c01b40a38116 0x29540508c2481ab) (w 0x30c4696866f01aa 0x1464051894d0d32 0x24e44a485410a96 0x8449e84d5006e))) (q (q (w 0x1544a38109127e 0x15fc1f840d58eae 0x8c441b88f30aee 0x1a647e88d2d05a2) (w 0x1dec11189391292 0x2532077cae10eae 0xdc06a80ef0146 0x1544a38021127a)) (q (w 0x320c11c8fd680ab 0x23cc2b880ea81ab 0xde01b805512a2 0x24f401b81b9126d) (w 0x24fc21e85490042 0xd746d440218212 0x130401581c50936 0xde07e8b97097a)))) (q (q (q (w 0x22f202acb330b55 0x20ba075c4c1080e 0x1fbc2d886d5086a 0x18fc299807d07fa) (w 0x4ec0a08cff008e 0x8c454d40ef9d6a 0x1e543cd84550ebe 0x313449c89490b62)) (q (w 0x844a2820d1d6a 0x254c5998109127e 0x253449b81b90b3a 0x12e4077410d8146) (w 0x16bc2d886cf0bba 0x25240868085160e 0xeec01089451272 0x24fc0dc80a3129a))) (q (q (w 0x3d22042c9370212 0x251449b808503aa 0x2dec084893f0042 0x351c5e68f48810b) (w 0x6e478b87cd12a2 0x24fc49c89490352 0x253401089450212 0x250c2ce89530146)) (q (w 0x2ba042c937010a 0x3f47a440af905e 0x2f142ee86ff1f46 0x24f43148109127e) (w 0x21449b8021128a 0x342454f8e6081df 0x175c011815b0ada 0x42449f89391292))))) (q (q (q (q (w 0x43601089450cd2 0x2a7c37c843110d9 0x25240868b310bc2 0x12c62486691272) (w 0x2f1423183c51852 0x24f401089450c52 0x3e8a086c109127e 0x1be437f84311a72)) (q (w 0x135449c85e120c6 0x24f40108945178a 0x4b6084893f010a 0x175c011850f1aa9) (w 0xf14025810d025a 0x3f4c4a184631852 0x3bc332866712a2 0x24fc5e28939126e))) (q (q (w 0x21449e86290212 0x1e1a077c021128a 0x1edc10488552186 0x40e0818368821b) (w 0x1772077c0ef0a91 0xa7469d412d83aa 0x312426083f1004e 0x457433886731172)) (q (w 0x253c5708a631e6a 0x25244a88b030a82 0x844a28bc51272 0x53e084893f127a) (w 0x205c1e5804b0fb1 0x32240e18495028e 0x88c0a3c027093a 0x2b7479a88b915aa)))) (q (q (q (w 0x3e042f141539892 0x14fc30a8c89103e 0x1be46bc878882b7 0x88c7bb41858eaa) (w 0x56c44a8f0e835b 0x14fc0c28431105a 0x6b41788c490ede 0x54c260415b8c72)) (q (w 0x22e20a9c76f02b6 0x1be4218415b9efe 0x6e62f185e11912 0x1bfc2188c890bb9) (w 0x6e414e84bf0df6 0x6b40a9815b0a7e 0x35020a9cc490ede 0x177443086f90652))) (q (q (w 0x14fc644882f05d6 0x19dc54f889682b7 0x1be41e285dd0722 0x14fc0ad843108a2) (w 0x322424a80548373 0x6fc0dc8add1e6a 0x24e44a48c2d123a 0x844a28c4909aa)) (q (w 0x2b5202ac109127e 0x2b7479a84c1028e 0x61421841479892 0x31243b7814702b6) (w 0xca4057415b8c72 0x1be429f81858862 0x312417585dd011e 0x56e110815a811f))))))))) (q (q (q (q (q (q (q (q (w 0x22e465386f90309 0x23c0ad85e120c6 0x31240a98055062e 0x135449c894922ba) (w 0x3bc0108945178a 0x1dbc084893f127a 0x2142ce8953029e 0x457435c40558d72)) (q (w 0x1dd426040ef8042 0x3f47d885dd02a7 0x254449a804103aa 0x2f1449e893f044e) (w 0x3bc01089450212 0x1544a18937010a 0x15608491748083 0x34ca020c0411282))) (q (q (w 0x2162c787450c72 0x28c49e854f021d 0x844a2804111a2 0x28e49b8109127e) (w 0x2bbc1108101028d 0x53c047876f1172 0xcc49e8bc501de 0x250c2a189370116)) (q (w 0x24fc49c89490146 0x234401089450212 0x15636680550082 0x163c3db816918fd) (w 0x357c119408b8a02 0xcc17b89511f16 0x253c02a894d126e 0x251402088d11606)))) (q (q (q (w 0x24e4084893f0042 0xce60180219292 0x2b92020c2670041 0x35da02ace310d22) (w 0x1a1c185408f887e 0x19a43f48b9e8147 0x3be2f085df004a 0x10b435185790865)) (q (w 0x43e0e480208213 0x174439990550041 0x53e15d8020828f 0x15920adc6450041) (w 0x820b4c50d1f9a 0x3344010418583c6 0x150459041b98b1e 0x73e274900e8387))) (q (q (w 0x25d20e8cd1112e9 0x433c30941d396ae 0xeac29641d98c1e 0x78e00e897683bf) (w 0x1f20f3c5db0da9 0x820f6c1290006 0x78c4c941ef9eb6 0x7c660886f283c7)) (q (w 0x820f9c63b0041 0x79401041f58c9a 0x83659e865e83cb 0x1bd2107ce9112e5) (w 0x1abc1da8c130876 0x87631787bf200e 0x16543bf87191125 0x88e19689788443))))) (q (q (q (q (w 0x2e6c64e8e39140d 0x1ea43b389231826 0x1efc35787430446 0x8964ca822383e6) (w 0x3e0a113c2d119a9 0x43a480582a30e02 0x8b635980f28453 0x129470d8f9519ad)) (q (w 0x9e411a4231875a 0x1efc51f83488467 0x94606390888497 0x24b212ac7c91565) (w 0xc2a12bc9770012 0x300212fc5930b2a 0x270c4678981043a 0x261c4bb831d122e))) (q (q (w 0x1a74790421d84ae 0x25f436a875b1da6 0x72411a8e2f0cca 0x72610b897f12de) (w 0x8fc0de8c990d55 0x1b543ad86db046a 0x7244bd8af30d1a 0x30c053818d0af6)) (q (w 0x10c03f8983089e 0x224420d85c507ee 0x131c2628e0b02aa 0x5cc0bb814301ba) (w 0xc3c04d8b83232e 0x1f0445a8c41187e 0x257c20e88d50f1a 0x25fc09090310672)))) (q (q (q (w 0x85c1058973063a 0x95c4c38977115e 0x26144968505043a 0x3af447b40a796ca) (w 0x3764ba897f12de 0x369a0a1c1f70041 0x4842b585750f9e 0x1d347294155832e)) (q (w 0x6361d0855c82e7 0x1e920e4c58f13ed 0x186c2ad41f79752 0x8763a290768417) (w 0x367a133c50517b9 0x14042e34279890a 0xa263b08cfc8503 0xba14dc6570d55))) (q (q (w 0x1cb4521402f8e8e 0xaa60078d22854f 0x37a155d0ef12b9 0xd3c06840df81c2) (w 0x38632b8ac681a3 0x308a157c65519b5 0xd2c01442b78696 0xae628183108053)) (q (w 0x35215dc1a71d65 0x43bc63840d5847e 0xb263508c9e857b 0xcc20ecc74303b1) (w 0x65c02d42cb8c3a 0x7863da81e080b7 0x422042c7b70109 0x18ac2cc41098732)))))) (q (q (q (q (q (w 0x3ee07d870c859b 0x8216bc5cd1211 0x9cc010427184e2 0x9d613a802084e7) (w 0x820e3c1c70041 0x9f4010427b84f6 0xb8e31a802084fb 0x82175c64b0041)) (q (w 0x9fc01042f78c82 0x9ae135802084ff 0x82044c0890041 0x1fc01040838106) (w 0x206040802080ff 0x820e6c1cd0041 0x3dc6af4021810e 0xc2632b8318810f))) (q (q (w 0xf72186c5351875 0x3b52188c50108e2 0x61430943158236 0xc663528f86862f) (w 0x22e4594829d15dd 0xc5a194c3610a82 0x54c7d843178e96 0xcae07e83610c3e)) (q (w 0x5742ed81531339 0x65c7e6415381fa 0xaca198c3a502aa 0x3f9c4514337868a) (w 0xe4c5a082cb093e 0x20440d143399da6 0x135400a8738867b 0xd4e0d38c0c8697)))) (q (q (q (w 0xa8a1aac09904fe 0x8e07c813d0046 0xd660c281f30285 0x53c4d1435d84fe) (w 0x50e087814286d3 0xdb21b9c7032035 0x3daa1b6c4bf081a 0x438a1bbce9d0092)) (q (w 0x1bec3ae879b0afe 0x305c55185f686f7 0xe160ad86f08707 0x16cc2d8856d0c29) (w 0x168c3058a9a8723 0xe663ab85450ada 0x8521d4c6a314d1 0x1f12135c27504d6))) (q (q (w 0xdf42f843cb8f6a 0x43bc4fd43d18cfa 0xf7e2528aa887b3 0x25ac4fc862d1395) (w 0x45f448983570cfa 0x132438f84a90bda 0x186439981bb06fa 0x27cc1da89f88377)) (q (w 0x14144e586250c5a 0xf7c1f983d90376 0x1bda0ddc37d0e66 0x19f413e87d102b6) (w 0x1a6c0b643d98902 0x21742298d4e82db 0x1d476a87e910da 0x16406443df80f2))))) (q (q (q (q (w 0x19b47d04059819a 0x221c41c855504ca 0x17ba064c8370fc6 0x33639985d105c6) (w 0x7ac10a814b07f5 0x411447c414b83d2 0xe0404d814a83d3 0x185c45d817702e2)) (q (w 0x17440ca80e909a2 0x6a40c4813d0e66 0x13c02589cf0e96 0x27444e6898f11ba) (w 0x34a417889c912e6 0x2c4c7c781250fbe 0x3db41c58023007a 0x52424b86ff1536))) (q (q (w 0x15d47f484d914b6 0x2ea409090311eb2 0x1a5c6b48e210742 0x202c4188a850d3e) (w 0x1d5c5c585f5040a 0x15f4636878d1e3e 0x53c4c3403d83d2 0xd2c092c9a3009f)) (q (w 0xf478486990297 0x9c0e2403d83d2 0xbd41428fad0542 0x22120f5c8190fca) (w 0x34b46b48fd12146 0x2662102c7570d32 0x19841fd438180be 0x1744361843f1762)))) (q (q (q (w 0xeac3a48cb50c66 0xfd617b8de687c3 0x13f4674907d0995 0x14c09e43f7894a) (w 0x36c26543fd8096 0xf8c04080211142 0x37548458d528807 0xebc0f284928833)) (q (w 0xebe6c38d9a83cb 0xb8c2e881cd166d 0xbdc1d582be839b 0x106e1b88a9c857f) (w 0x316c2528d53140e 0x10841d688468843 0x100a1d6c4a51246 0x1d146a98d9b1e32))) (q (q (w 0xeba201c1f518b6 0xbd455343af894a 0x61417189268843 0x10a67698ed4884b) (w 0x29a45428fdb1531 0x1d5c2e68af70f2e 0x10ce2b484d28863 0x1894504800b1399)) (q (w 0x10e65018a930c42 0x10f634081e10f0d 0x37f2222c7451295 0x3bca223c6390ec2) (w 0x2d0c07b8b0f1dc6 0x2f5c15a44499322 0x2c3c073896d05ce 0x1a5c14981990226))))))) (q (q (q (q (q (q (w 0x1bdc376826b04fe 0x173430e84ad0e8a 0x264446b8101132e 0x6c21e8c6281cf) (w 0x324c3a286af03e6 0x39e07383fa8227 0x150c073847d163d 0x1adc56c88d70202)) (q (w 0x111c340899903c2 0x39e62e89910e8a 0x39c0fa8aed1339 0x111c4c8878705e2) (w 0x39e0898c5d0d02 0x3f7c34b844911ad 0x318c2c9801b029a 0x266430e85cd01ce))) (q (q (w 0x324c3a287610226 0x2ea472f899707f6 0x6fc53a8c8881cf 0x173445c8add1892) (w 0x3adc534419986c2 0x65c07e813b0232 0xa4c7ef89908527 0x1a5c4cc874f11f2)) (q (w 0x164c00d902d204e 0x2b0a149c7450ec2 0x71c13a823505e2 0x4043408c1d013e) (w 0x26441e588d70a86 0x115c2d6409f98ba 0x47c08d8c850fda 0x157c6e781410332)))) (q (q (q (w 0x4042a18193013e 0x1d3c47c899111ae 0x7c4c589971332 0x441e58c5d080a) (w 0x465d48c930526 0x235c4ab85431585 0x1e1c178896d2272 0xb9c298409f9752)) (q (w 0x164c6278c1d066a 0x1a0c34080170956 0x1d143b08ba9013e 0x1abc0f240179926) (w 0x6c821409f83ea 0x4065d486af07f2 0x6664b4800b049d 0x18bc33d912b152d))) (q (q (w 0xe40ba41c791a6 0x2d7485640399a7e 0x28c52e417583e6 0x28e5d282890b26) (w 0x1e1420f83071491 0x1d8439a897114ba 0x3b3476442358e5e 0x1c6413585ed1c1e)) (q (w 0x2ea454b8d7105ca 0xa4e0ad872d0cf6 0x25ca172c58d1599 0x744ba4307803a) (w 0x4ac4b643359322 0xbc41ad899c8797 0xfe607e8a97203e 0x126c53a81ad1949))))) (q (q (q (q (w 0x17347d8861f0982 0xfe44cb8aed1792 0x262c366876f01fa 0x3ec20d6c98f0c4a) (w 0xa5c4bd86651f86 0xda1fcc97307f2 0x3dc56182f9184e 0x19fc13a86f681ef)) (q (w 0x338c727441f82b6 0xce221ec7450b1e 0x34f414a83c914f6 0x173431283930b0a) (w 0x384c57d8a8a852b 0x9c410a43398d5e 0x1eb41a487690d7a 0x43c59743498f56))) (q (q (w 0x1da418586bd042a 0x1eac83387ad0e12 0xc2a223c5d11752 0x25ea211cb150846) (w 0x11264ba897d0656 0x237c473832b11c9 0x30b41788232889b 0x19fc2f8835b2002)) (q (w 0x3f4224815b021e 0x1d9c185423392ea 0x1d142c781610f56 0x11260d48e7e82c3) (w 0x2e6c22bc4770615 0x292c0f9827d193a 0x1a1437944738d5e 0x44445444778902)))) (q (q (q (w 0x4374185447b8522 0x121627d8bdf17c2 0x3ac224ac5050b85 0x99e13384950b22) (w 0x58224ac5010b91 0x163c7a582530676 0x23da129c1f51752 0x43c2f7433b8e7a)) (q (w 0x25ca254c72d0d12 0x12ae4bc80dd81ba 0x12be4c88c3711f1 0x263a25bc38b0931) (w 0x262c4c884b99c96 0x276a25dd0a3132a 0x130e4d689cb1d7a 0x1102262c8f513a5))) (q (q (w 0x86c7ee44418136 0x388c6ad84ee898f 0x1d143d587ad0e36 0x136e28d851c89a3) (w 0x2e5c0e183a70981 0x13762a080fd074f 0x722273cb6112d9 0x1d843db8511227e)) (q (w 0x12fc24b8ef889d3 0x50409d83bf0232 0x187c81343bf8716 0x163c08684e90cca) (w 0xb5c802410d8e8a 0x63c4129027077e 0x34cc2e2886d0e5a 0x235c07b854d0a76)))))) (q (q (q (q (q (w 0x824213843f021a 0xe845d487b716b6 0x1d142c7899b1b86 0x2b0207bc0fd1332) (w 0x1bf43808b8b1b12 0x30247fa82a1054a 0x3b7a1dfca3d1b86 0x10fe6c4816d0eea)) (q (w 0x3b041de8ae30c01 0x3e3420486d50472 0xdc29c877521ae 0x10841df82fb087e) (w 0x3dc4d18fc7147a 0x2ffc4cc899f01fa 0x249425d8dc31336 0x2ac18540f7931e))) (q (q (w 0xef602c80cb013a 0xef424184790615 0x10261a88e80877b 0x3de4c880f709cd) (w 0x199c34e8cc71739 0xe4c76c820b0b9a 0x13a63de8eca88f3 0xc2c10a82e71c61)) (q (w 0x324c12a84e90d6e 0x3cb2104c8550412 0x6b404242558486 0x26445ff891b0f7a) (w 0x22dc39d9150810b 0x3d4407e88d707ae 0x263c2c787bd16c2 0x266404289a312da)))) (q (q (q (w 0x12ec07b899117fe 0x2140a784aa810b 0xb9e2628ebc81ef 0x8421ebc14f12e5) (w 0x64408182d71dda 0x109c46a90270d96 0x2d6c42a810d21f2 0x2ea42c78983130e)) (q (w 0x4360a784d52146 0x1e3462988551215 0x4346b98a1a8957 0x113c36a410d8956) (w 0x14e43ba8b991f1a 0xefc17d843f006e 0x3d444c188d5147a 0x3f4210832b1b86))) (q (q (w 0x446c851858f029e 0x4360198925021a 0x3da1dfd0d7006d 0x2141eb8085021a) (w 0x2ea42228208821b 0x11241ec844c8413 0x3d44119832d02c2 0x81c13e87c1009e)) (q (w 0x8245d4858f1e96 0x58604280f7021a 0x25ca104c0330109 0x8240b08233805a) (w 0x21407b810d0d9a 0x25d40a7808481ef 0xe842f440f781ee 0x21607b80850a16))))) (q (q (q (q (w 0x19441e48b130969 0x3de1c984630076 0x40a2086c4551aa1 0x504436816181f6) (w 0x65c62a810d1d6a 0x3f46e184af11f2 0x8264ca90a3133e 0x397c00b801101cd)) (q (w 0x1b343c689a31962 0x13740a989968023 0x3f400885411642 0x26540fa90a312da) (w 0x374a008c0850412 0x46482640178f7a 0x18f46f2830b1bb2 0x163c2808e250e8a))) (q (q (w 0x208c8028cd881cf 0x3cdc1fd801f0fba 0x262c1dd896d1a5e 0x2fec530838b092e) (w 0x4ec62b80710232 0x22dc0c789b10282 0x3d4446b863d01ce 0x163c533808b1346)) (q (w 0x5c4cc80fd0a02 0x2644008858f010a 0xe7c740401197fe 0x218c00bc5cd05ae) (w 0x4427340e79052 0x54e1b38eea8023 0xa2216bc42b01d5 0x64c4c38b470abe)))) (q (q (q (w 0x23544bc88f71ea2 0x261c0e883a68327 0x7443968da083a3 0x44175832d81fa) (w 0x64a175c979010a 0x64e17580111752 0x28dc0868c5507a5 0x54c47b82eb832e)) (q (w 0x25e44bd81d50206 0x294c0a9c96f12fe 0x24b4008909d0326 0x1c6c5878a608327) (w 0x63c0d489571dce 0x1d142c785010502 0x64c3e083a10a16 0xbaa0c9c011010a))) (q (q (w 0x326c6e343a781f6 0x47c2e68cff0206 0xf660cb90fd18ae 0x64e0c9814f0021) (w 0xca21fc3a10a15 0x442f480110326 0x11160ce8daa8327 0x23dc78e83d912f5)) (q (w 0x25f407e896f065a 0xb5c2d743d992fe 0x23540e9819d0b66 0x3f44bf897907b2) (w 0x440c9808503ea 0xa020e9c011029e 0x2140e9843f04a6 0x25d400881930f7e)))))))) (q (q (q (q (q (w 0x440198011029e 0x184c1d9825c8023 0x73a031c0630c1e 0x12a48098ea70e46) (w 0x249c83c85d10e5a 0x2652042c18505c6 0x428c4c5898f1c96 0x64c1e580108327)) (q (w 0x1d44163419397fe 0x12b40338356839f 0xeac0ef8bfb182a 0x8245ff85011e0a) (w 0x445d4819305ee 0x44340f08a8e8327 0x74e35787430f6a 0x440c98b4f1ec1))) (q (q (w 0x268c658811283bf 0x18ac19486cd0f1a 0x263c4ca81df132e 0x44e00881931752) (w 0x1abc0898b4f01e5 0x3ce5d380110326 0xce43bf84810615 0x1ef42c78de10e32)) (q (w 0x9d423b41139496 0x1c643d3802f0392 0x1abc3a181850c1e 0x25dc017c7bd03e6) (w 0x7cc07981130742 0x3ce5d480110326 0x1f54079814f01b9 0x1cb453b40dd81e6)))) (q (q (q (w 0xd8458641139752 0x44c18b89868327 0x26cc0a941138ba2 0xeac0a7909d0226) (w 0x4407980dd05ee 0x70c1968af28227 0x53c7a880fd11aa 0x44c00880f305ee)) (q (w 0x3cc0a7897901ba 0x37421f80f281bb 0x6c110830a81bb 0x70a089c6af0f7e) (w 0x157c449415381fa 0x15043bb85ab0eaa 0x113c33281131fee 0x32743778b9b2212))) (q (q (w 0x1efc35781f30446 0x445d480dd04fa 0x199409640dd81e6 0x447c04587871622) (w 0x1e346218289204e 0x452045c58f0f82 0x5dc0418767029a 0x120c04d80c30616)) (q (w 0x22d403d8f668107 0xc3c03180830187 0x2e645a68c5304e2 0x1744171877f088e) (w 0x233c4b9902312f6 0x3d4446a81a90502 0x260c07e808b130e 0x11cc3a18ba90f1a))))) (q (q (q (w 0x10fc0a7858f0f82 0x4600880f301ba 0x2e6c089408389ce 0x9f43df86af03e6) (w 0x4401980828117 0x3eec34b85148023 0x1102041c89b0932 0x444c840dd84e6)) (q (w 0x1ce1ca807281e7 0x44e6818f4f1589 0x4600885e901e5 0x1b5c36a82611841) (w 0x1f7c640883081e7 0x85208acdc301e2 0x340c0b4412d8516 0x5a62a28c6a829b))) (q (q (w 0x70a02dc05b0661 0x201a046c541011a 0x21b20bbc55f1656 0x46481484f9096e) (w 0xf045828cae8387 0x8c427741c98716 0x12943a28e1b04be 0x133a0efc4fd1752)) (q (w 0x3244693811916a6 0xc2c1b884fd0e8a 0x2a720f0cc5b043a 0xc2c1b884fd094a) (w 0x8867db8db88413 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,139102516093015),(5,132506520821961),(7,123709488275657),(8,17114497145),(10,139103723774005),(11,54172004156271720790790975113199681568),(12,1966192),(13,1153061708313092311),(14,139103321989303),(16,13490004101),(17,29140413759493),(20,262470492258846274375459053589),(22,8301904128510815764552),(23,77077913371531359154356310),(24,8449577176790337634356),(25,1581108),(26,9335137992516717682876),(27,2150183033803364289943297642111020),(28,5091471663011821478498565472100500),(29,4169432591650964299855),(30,7379269653164534194229),(32,12953460911),(39,16913014908),(42,5132058769976014962597928430387253),(44,7674638256168252833927),(45,4612163453320042135583),(46,77078356151934824364826786),(47,1040455223410860224),(49,74357498236005668642996367),(50,8302034749398053003409),(51,574474001738252496559116836999),(53,4990007617582904262690735348285575),(54,42374010715946587046437488984683856004),(57,4169432582853260091399),(63,9731907719),(64,13490004103),(65,334876233875741537584644486642640615972896),(66,77078356093391329354506402),(67,477437092348731421),(68,13490069641),(69,1148550411634532545),(70,4612140935321770827796),(71,9076843046387410673871),(72,71335183677961896652873934),(79,1148550411634417799),(80,572024230469034015),(81,633902378470199077181735837858),(82,144295842370696156140246871918623695454214),(83,557138609800210980628679008287),(86,76776124467325591144497224),(87,144297005607451747189217286823832900370498),(97,819734301917831188),(98,62871743399174749788635270),(99,572025328839942191),(100,93546427826572505206280216086894291555198122114383888),(102,1062976521022120100),(104,262472003489934794403223273493),(106,572014334193311791),(110,7637731257222756966536),(111,609140252142318316026823090323),(112,277332120254960645426268094510),(114,71939646596775861007605961),(115,67134066203363826673656760517815500832),(117,32039928803547739469381652),(119,153824911860975420998410559714690152341510),(120,50583239565331),(121,396184641297983610593089519720),(123,170161456479579711635588121456061817888834),(125,46732801024005),(127,3837377671029682577413),(128,42540468503560865212707521671869243516),(129,55531041890309),(130,10847153946333888954391),(132,572025879065714767),(134,508960089508675615),(135,15369347237),(136,702643465285042229),(137,8032143722211948383705734410944544),(138,2535563671553217339956758638018564),(139,4464621033075992436809),(146,2064508),(147,2515281262251981731506388558430236),(149,8855477610603995463863),(150,5172623589183318235867086624931892),(152,69825498406943),(161,8560320671284534231176),(163,1085494519158972589),(165,558512881093238837),(166,20771337609739730543990115838153981983),(167,1581239),(168,9445746393866841956512),(169,563009333559468085),(170,262472607989711064418839183391),(172,4685981958661636489263),(173,16175145189),(174,563009882509713444),(176,119989023840511190758514697),(179,1040455223947747520),(180,563012082338471968),(182,4169450606599632183369),(185,7932924208294592167999),(186,1108018014988288175),(187,8855446084306085609569),(193,52231030431764),(194,15503646887),(198,68177841807427),(201,4612194980716322824245),(204,76171219002310186616430697),(207,631419243840446821342454792354),(214,5192923329039866225118142704295989),(215,30225580730828577084637190),(216,161635054764071),(217,213861857525859),(218,73753182904656193364074549),(219,144295676237479095047708894060148867440644),(220,9408924972110761877666),(221,77077470622645396767055958),(225,184099334957935814276216709234700272041012196876148740),(226,1315106069726666756),(227,77380587593332083373121698),(228,631416523351591815068607111200),(229,117112150016204),(230,127008962683013),(231,105565331071029),(232,5111741693517274775415497819594772),(233,631425893596731168533163466914),(234,55531981676597),(235,1026915284114505781),(236,631419546256495281921452195974),(237,161631296610310),(238,14351972260597132320786),(239,1148557007630541001),(240,5192928280498898851539680830758944),(241,139103322161238),(242,1071984270166794375),(243,34156213156239382239813669),(244,30),(245,118781573940592283442593836),(246,5639163528150468646624258305368070),(247,130857387729079),(248,633898146602546530435076145214),(249,16175145191),(250,16175145161),(251,9335137994714801250492),(258,21104030014091880691418525007138537503),(260,8043748807169063591988),(261,508963389520404559),(262,1080973871396167761),(263,7379517337948624510993),(264,2150185507567564412954014323359748),(265,69823509822540955417124937),(266,102266259734690),(268,4686017992406457950253),(270,9445881515601102069975),(272,8449577176789129814164),(274,1148550411634606176),(275,69826370838587),(276,20605184127606238906142329319758987284),(277,72846340893926240267346056),(278,8892371093252916764838),(279,4685981958661032509487),(281,8301935659205765496904),(282,348491518001465399547107341320071935434934),(293,631422264937465707556729274528),(294,1753174),(295,9298194951023394496617),(296,4686031508153813434415),(298,4095654597812812046342),(299,139102583701625),(300,9297978727659450310676),(301,70126220964835477874401430),(307,9445881507353623863456),(308,1135007172124975157),(309,132503634845858),(310,8892371100951109099721),(311,2576175538225075449395465035399212),(313,11879686289),(314,16174686381),(315,76472860093849492941586485),(316,8892253987565024190600),(317,12953460881),(318,16174817457),(319,16174686353),(326,75566940623001156504936500),(329,77380587593330983593214152),(330,2555893131644070396427414712950850),(331,68916151235377859568246837),(333,38085258954455229361668140),(339,76473081517822177854128181),(340,626470506219336878835113705648),(341,594283158466672309414565298359),(342,29139004432392),(343,277331515718263861816842534956),(345,3910993502291873857566),(347,262470492258846274375459053572),(348,633901772974213054942915207252),(349,9445881507353824829585),(350,631421964366411451708906930366),(351,571993588077164205907767476360),(352,8264843985735029006344),(353,8032148671856153285989410246230045),(354,348491185552484619823908299273798363037749),(356,314474553079813667132507963450),(357,906210194384832747672766627910),(358,4612231009512804917256),(367,9408942992007232037030),(368,262470492037476332792856092678),(369,15638257893),(370,9445818456959042117839),(371,594271668985322926639900278815),(372,123155772473377),(373,2292174757820554672981465240952836),(374,490925348289355796),(375,42373057336216956611718152084358668437),(379,15638257865),(383,14647012061239929184260),(384,9408879931164470411360),(387,1139534414206214216),(388,171520924371698959144977193805694269505554),(389,14631420108),(390,563003285842427935),(392,70125999554384591188443332),(394,14647043593584146309129),(395,1044962122311188663),(396,4686022491058282971183),(397,1736788),(403,1148548762098712766),(405,4612149944720049119285),(407,279806489139381418888288976900),(410,139103322144852),(411,2576175536712442259688904760475668),(413,100066027823157),(414,14462679717496471388176),(415,76472860093845647872565441),(417,9445746393866841956372),(418,572025875709927444),(420,42540468488702562094593440484603216032),(421,1139477233024032821),(425,72846082459334432886194312),(426,8892344039765556920453),(428,8892371075659052908680),(430,8892371075658247446664),(434,3837377671029682503685),(436,16912932988),(437,11953868503918762827780),(438,802215372033894032627111985156),(439,11953940565911115702276),(441,247613700187312731283102154756),(442,314468810017930061362114166815),(443,36573806527532011868184583),(445,1416266120599799117687184858176258433892974612),(448,1013428127954108518),(449,14942277077604128309252),(450,8892402629997059768496),(451,65289853518036206349262980),(452,348489191426497603892315798599155198771376),(456,1010197459362789708318875598880),(460,1416267480067650672120021707233110163949305900),(462,12027736550504854519879),(463,12027664488512367419398),(464,712789),(465,12027736550504854511622),(466,4612163453320042184735),(467,2292174757820554672981465240952841),(468,4685941425715100115014),(470,631417127851404190306225881140),(471,609136020532996767301737037958),(474,77077913371533560258347208),(475,1035941177416278150),(476,1035945575865442438),(478,557138910629564697202163515527),(479,170158797759864815615595840590386102124588),(485,1080990919263183040),(486,4990022472863264538348701790502920),(487,118761551593493),(488,8892375604549931081892),(489,262470492037476332791379714052),(490,1139528366354800724),(491,13423353928),(493,8892393620597372223599),(495,1260136400722547094424145385844327162080018441),(496,628946084029577262529404018834),(504,15053020595190753755202),(506,1071983720075550921),(507,64987622022593007932645508),(508,633901773564436789559667892277),(509,9798992004),(510,4764893191),(511,77078319244940828349309135),(512,427888698072670239),(513,5172611203737927371649158129172576),(516,10847153946332009881606),(524,631415616694129672019758039197),(525,7969952822025636094004),(526,40135731363845),(527,1153054011127627949),(528,68723436593172),(529,9445881510652964077758),(530,127008962560183),(532,14647178713120658440201),(534,69827377635407),(536,172884213733463819398723349341585698930732),(537,572013784035155975),(539,7933005284632488460420),(540,8486511197329034125408),(542,631418941572179510276503748808),(546,62128917159965),(548,633893309312767016789217656989),(549,2150158270771006149771421127090180),(555,1085491219885859020),(560,3837377684773577949189),(566,2271892346101135253292025345753104),(568,123709689569481),(569,9445881516150925041857),(572,170159960956102634317206983259092983193658),(573,65289853396422524272672821),(578,9445818456958974992544),(584,9335137992517187469517),(585,1071984270166769830),(586,9445746393866909065376),(588,468425493705203782),(593,13503584177088541343790),(596,1139538264443338925),(600,76473634929166983102111922),(604,7379562378892902309954),(609,64685353669648119797301279),(610,1080973868913197153),(611,508963937866719277),(613,118761551593620),(616,633902377621617325143594959038),(617,56631157776391),(619,38387859393793699971702821),(620,6308945939),(621,53882311630898),(623,67625804152854),(627,1572916),(639,1835104),(641,9445872500154771898583),(643,1148541614467752086),(645,14362878038),(649,631423777164660360175984369734),(660,69823915677937673894011027),(661,572019281593229374),(683,12839492374438441811996),(697,37783433377475084505653256),(698,6107619359),(706,31435871780660139847598089),(707,2555846082063747991168796903096350),(715,1139543212379906212),(717,4685968442364458082324),(731,4686036001855420047430),(745,15436906723),(756,14228660308),(762,69827377741871),(763,1823994134176776196),(772,5071206587893929989214439466221718),(773,4686022496006152257583),(778,123314344747336099095494722),(795,454892702778236933),(803,15089733919008287145988),(804,2150158270771006118239077849620488),(812,544994385696727110),(813,8523702366),(814,1080933736537448515),(817,16443416628),(828,37480722248663321169739820),(842,572025878663061551),(852,110621398517234025747955790),(854,14362787863),(864,122406432757871135072337926),(865,76775645059170552631640265),(866,1144046262788341934),(868,1144046262788145326),(873,1639378441399312433),(878,9335178535360469524668),(881,9076811514592278274183),(882,212947752088533837111596662804),(915,77380586976267456502898741),(916,168797668231356120405593561662920270807068),(924,1139537163924217958),(925,12886081569),(935,1035953271506673769),(937,1139533865389334624),(940,68725852823612),(941,68726724976693),(950,968391031362986036),(952,37782953708079925550268453),(953,563017579627978772),(958,37782916828106975730901013),(960,7932987261437885997188),(961,84023517438316390830374918),(965,53332152991775),(982,1153061708313116862),(985,1035953266741813278),(989,9335151512110216102050),(999,2147663877),(1002,15033966688),(1004,1751936540138848260),(1005,138546787393569),(1006,1769950938648330244),(1007,1787965337157812228),(1008,626473528865958842727098843298),(1009,1751958533056086060),(1010,1769972931565568044),(1011,3318039),(1012,1842008532686258180),(1013,9002984002601251741830),(1014,21763099804354644795244548),(1016,3252489),(1017,3318025),(1018,3350793),(1019,3219725),(1020,3318029),(1021,3186959),(1023,572010485097168925),(1024,3186967),(1025,3252503),(1026,25994340227052891329839108),(1027,8855446071661164216352),(1028,3350807),(1030,3318043),(1033,1301576577401798660),(1034,3318049),(1036,3219749),(1037,3252517),(1039,3350821),(1040,3186983),(1042,3252519),(1043,76473044552275886439604329),(1045,3350823),(1046,14352044320389790793794),(1047,14499618272979467206722),(1048,1783483730447679532),(1049,14794766178158820032578),(1050,1819512527466643500),(1051,1842030525603495980),(1055,3285297),(1057,3350833),(1059,64383048432322898945949748),(1061,15089995132187204485148),(1065,3350847),(1068,3252549),(1069,3318085),(1071,3187015),(1073,3252551),(1074,3318087),(1076,14942340130748496445506),(1077,14647120165776485146642),(1078,14610298737421724516418),(1079,14757800630218742456338),(1080,161085299392611),(1081,3318097),(1083,3318111),(1087,32040260876468462656159764),(1101,4169459613798752854093),(1103,9408924968812025651401),(1106,8449622215536330580174),(1127,1080973873946501225),(1133,2150098844208105591415719610859524),(1140,7859209280796557885492),(1144,2576143349063638848935083852873732),(1159,32040223829836485148057604),(1161,9003056068993060839629),(1162,1026930679089143913),(1164,125908511531209),(1167,9371508989979435376660),(1170,1080990367828877417),(1172,12953288732),(1174,14363033782),(1175,106113341497365),(1177,3557064723),(1194,2515281262251981731508037960089628),(1196,1153061709319676077),(1197,13422362676),(1199,40134254968849),(1201,1035937878343884905),(1202,1463717712080592900),(1205,8560262142083443753095),(1216,1035937877672796265),(1230,46733808074805),(1237,1080925488924762133),(1241,1080989267109290089),(1244,1031444175731146949),(1246,1080989268317249641),(1249,1026930678418055273),(1251,1139533859148005463),(1265,1139529467276443669),(1268,51133398310982),(1274,2211045119104011747347490360803356),(1292,9076811516241478590662),(1296,29139138748438),(1299,563003286044188704),(1307,46732801212438),(1308,69827377741886),(1309,1315106070867517444),(1310,563012081533165641),(1314,3837283095438514462741),(1315,46733271195701),(1317,1148550411634614491),(1319,5192928265382676990855906528378902),(1320,9298240002412830990441),(1321,1080990369707925609),(1322,2150173131189928875084353894891550),(1324,53331213074449),(1325,51682885394454),(1329,69827377725500),(1330,7084410015748688412725),(1332,495453140528439366),(1334,1080989267780378729),(1335,563009331076177940),(1337,702644564997996597),(1343,1017919075747807304),(1344,1040457422434017446),(1345,8523368657784919367830),(1346,69827377872990),(1347,2150175606465360032561456713416748),(1348,4169459613797410512944),(1350,69827377872958),(1354,972894631259349140),(1355,1153060609002873020),(1357,262470492037476332793191841836),(1362,1099002018566676628),(1366,572019281996005438),(1367,1139529467276443796),(1370,7969952819276588228755),(1372,77380587354571475543408708),(1373,69825498669118),(1377,414377898989232148),(1378,508960090515644448),(1380,604180029024783581220265033781),(1384,262473514794756239832910438404),(1385,572010484829143110),(1388,1139514621251829917),(1389,1144046262788087982),(1391,75566866777478066511241399),(1392,69827377856604),(1396,90713266470932),(1397,69825498677279),(1398,1026930679088848965),(1399,454914145604149268),(1400,9445602264932790042685),(1401,1080989267109322861),(1402,508960090381426720),(1403,314470321470415540720478142508),(1404,3837377684225433083974),(1406,307042076661112988414421516332),(1407,1148555905367113890),(1413,414377898519330836),(1416,1026930678417760325),(1417,68727664648261),(1418,9445881510652964102334),(1420,12214607905),(1421,85771907293237),(1422,4169432588350818664516),(1425,38387379737914290452594750),(1427,68725651431484),(1429,12885696545),(1432,382843355278901268),(1434,46732801359908),(1436,71333560125763489279221905),(1441,105563586043937),(1442,69825297104947),(1445,8892375605649576943782),(1447,15503720615),(1452,12214525975),(1454,15503581351),(1455,463922444504735795),(1456,1499188),(1459,8855256863845388984352),(1461,29139205685253),(1462,62870636653085369849487502),(1463,67128163885980343808785914185186852868),(1464,68725986730013),(1465,563000534983155732),(1466,604179726792851254215792926741),(1468,68723033915421),(1470,29139205799955),(1475,8486403079601895841820),(1476,9076811516241478590614),(1477,563017031214342189),(1478,864776898751209525),(1479,67625669918740),(1480,3910970979345934680080),(1481,534854477731978015660810477628),(1482,3984965149811403816965),(1483,50583239565348),(1485,9445818464106941358256),(1489,4058752127208035762198),(1492,163),(1493,508963937397030929),(1494,572024230469492830),(1497,139650863194285),(1498,1085494519158644788),(1500,8523409190731657134287),(1503,972895730301067411),(1507,869298643609600157),(1509,495453140528439334),(1511,1148550411231887567),(1512,4464621031974131597329),(1513,3837386689776091471910),(1517,4685981958661636603974),(1521,563017031214735420),(1522,436895898267099168),(1523,463922444504735766),(1525,572025877991768095),(1526,2576175541247758973850308131176501),(1528,77380661366797577248817318),(1529,972894630653984790),(1530,508963937397014545),(1531,21104029996758301810123584488713207838),(1538,40135731421201),(1539,168797668231353641805062934865283362586652),(1540,46733271146501),(1541,2150183033198864486649485104529412),(1543,544992186539229222),(1548,17614218290706688381977924330357768212),(1556,4169432588350818648072),(1557,53332018757661),(1558,382843355748802580),(1560,314474553079809162984198832194),(1561,123314603042287727034376258),(1562,69826371133531),(1564,572019281593180191),(1566,1010193228048634083570570797104),(1571,563012082606710829),(1574,572010485097603104),(1576,4501460462632102674469),(1577,106115690905630),(1578,436899197338517535),(1579,46731391918099),(1580,1035953272043544681),(1581,1148536116775346377),(1582,1148557009375371469),(1583,572019282063188035),(1586,34155991781788153232621605),(1587,1148557008100139191),(1590,69825297080351),(1591,7932996253789706584092),(1594,1135032458007085123),(1595,563003285440167968),(1596,572025879736918076),(1597,534854480019712092008292262036),(1598,1139528917520556180),(1600,68725651234869),(1601,69827176046639),(1603,70126220946838673564442760),(1605,1040453574143418569),(1607,25390246441303524251942918),(1608,9076798001594171465878),(1610,11252991316006586122306),(1611,68725651185693),(1613,3837386691975785865248),(1616,9445872513898264404125),(1617,141299458998384),(1620,20605184100368234123130393486312914948),(1621,96114288681857373186670622),(1622,69825297096763),(1625,3837386693624248025165),(1626,1071983720276877513),(1627,468430992873545735),(1628,1098996520874180756),(1629,1022376496021151780),(1631,4501496501875354517541),(1632,9408979012007084335266),(1633,108312969494662),(1634,468427692459982865),(1635,563009333156831302),(1636,1040449725718405270),(1639,454892702778163205),(1641,572024229395554366),(1642,69826370846779),(1643,8043748802220925706402),(1647,534854479835249140576971563142),(1648,8560262138234951237713),(1649,9408852906269715611783),(1650,8892375605650314944687),(1652,7969961829224622252167),(1654,76473561164678446676459677),(1655,77078097884006443927306402),(1656,4686036006805034360880),(1657,633902378470248625024578281678),(1659,1085491219751510161),(1664,1769950940997263366),(1665,563003284903239712),(1666,468422194901835797),(1667,122408425186410819356295234),(1668,119688342092277903713206338),(1674,21103989431939094691250178431488901150),(1675,3984965149814424215629),(1679,70125667463443971732283528),(1684,4612231016111485501508),(1686,572025879736934462),(1689,77380661434359821083852962),(1690,8560262142083442728969),(1691,17047150718),(1694,4612154448320548937801),(1695,1067478469435760772),(1696,807168341448901064183173947460),(1698,12027664488512367419431),(1701,468430992672694351),(1703,802216581217963559589350285382),(1710,116554742792225),(1713,53332622778385),(1715,68723033800733),(1716,572025879736934494),(1718,135805122830438),(1719,9335178535360469500129),(1720,1153060609606951141),(1721,1139537164663005286),(1722,77380144830940816776732848),(1726,119988581118653421796343813),(1730,62128917282833),(1732,508963389319012425),(1737,802216581217963555740656402436),(1741,9076770979996407218326),(1747,2150168177918503742550628840783876),(1749,508960089374457885),(1753,139103657795686),(1755,8523368657785120546951),(1756,118209782145156),(1759,52232909922324),(1760,131404458352765),(1761,5704802357),(1762,69827377619015),(1763,2150175606465360032561454028734468),(1764,1098997070630109317),(1766,29139205857302),(1767,53329870954518),(1768,69825498578975),(1770,972894630990553221),(1771,544997683828957251),(1774,14227628085),(1776,9445881521099398504670),(1777,69825498636355),(1779,8781695141208057897161),(1780,5839020054),(1783,8523368657784918950023),(1785,1153060608667033757),(1786,7674566190327676338225),(1787,8449622212787215868052),(1789,468430990793498671),(1791,9076770979996205965462),(1792,29140346839060),(1796,9076798002144061571207),(1797,122608030015634),(1804,77380144830927622167199917),(1805,1139528917520589001),(1806,62128917299217),(1811,67798659899040244571357978239244173341),(1812,1031448024021803156),(1817,544994935452770372),(1818,1148557007496159389),(1819,53328260268040),(1821,6632662411320140293001569326694466),(1822,69827377520690),(1823,4169450606597887270960),(1825,8781695141207319584934),(1826,62871706577752443885592712),(1827,72845344589573134576918664),(1830,4685909895017532907553),(1832,119988581118653421796376597),(1836,72846340934460285912645768),(1838,7932955736241568268438),(1841,752158319288533062),(1842,4501446951832146714645),(1845,53332152967199),(1846,117654254436385),(1848,1581123),(1849,67),(1853,15053034108739421585474),(1854,9408924972109151125670),(1856,10847153946333888954374),(1857,436896997912944672),(1858,37783433377475084505653318),(1861,8560329705974398378119),(1862,8302034751047790207121),(1863,563017029805056045),(1865,572025878663061566),(1866,563000534513369133),(1871,76473782561670205083631636),(1872,77077544251975361669415054),(1873,2150158273189152981948456065581074),(1875,5172618633494152180603390147264674),(1876,572025879535558743),(1882,508960089911697440),(1886,3911146639524423548959),(1891,53327656263688),(1894,9335137996365679403184),(1895,1139534415213011092),(1897,56630687899667),(1898,1787969188669833225),(1899,4058752127208774099017),(1904,161631296610313),(1906,563017027187785773),(1908,463918595878494230),(1910,508962288800735305),(1911,73752334255334215948738708),(1917,53332421533776),(1918,508963937866604583),(1919,1139534415213011140),(1922,1040455223679312073),(1923,3911029531088892821543),(1924,69826371051551),(1928,124808865546388),(1929,53332622811168),(1933,4685896367176086364180),(1934,1035953270835585129),(1935,17046528094),(1941,30225580658762184805916678),(1942,3910970977696532979718),(1943,77380144655278989489971345),(1946,572010485164662857),(1947,999917878961954963),(1949,436891499951816733),(1951,2150173130585465956269840052797468),(1955,32644834507263269157642261),(1959,119687567288493311217205314),(1960,68725181423645),(1961,77078245444448234050519202),(1962,262470492295739760873408970758),(1964,69824827506719),(1967,963883583378350217),(1968,1148550411634647206),(1972,563017030140936269),(1973,46732801130504),(1975,1031441426146369683),(1981,8855464099249048592480),(1982,1139534415213011077),(1985,468429893160902701),(1986,4685936917166730846270),(1990,279808000370424893023302664236),(1991,69827377856572),(1992,4169428084752600719433),(1996,4058752127208505663561),(1998,4685981954812607651913),(1999,279807395833728110513388732462),(2004,563003286044237904),(2006,68723436593188),(2007,572024229798355023),(2010,572013783632502857),(2012,3837359658831538552840),(2014,14647043593584213409810),(2015,68726725271643),(2016,1842020080779714564),(2020,508967238012370989),(2021,119989097659022580941733892),(2022,436892599463444511),(2024,4612235519711716900941),(2025,1139540463197888669),(2027,554003234286264358),(2028,4685981958661636603942),(2029,468430992672546863),(2031,77078356160951921304838306),(2032,508963938873499696),(2033,262470492037476336642019180553),(2034,1010193228122421062063626649629),(2035,123616465476733269268643844),(2036,51682885550111),(2038,2515281263158786803703400460992540),(2040,12839492374438441771036),(2046,69823399142073764716929186),(2049,869283245211238428),(2050,10847153946334090280966),(2051,1148550411634647238),(2053,37480611392548597035008028),(2054,468418346611146757),(2055,9408695262138332397718),(2056,139100905979932),(2057,140200551833772),(2062,572017632124198943),(2064,141304224686176),(2066,307042076661112988413951754284),(2067,1148557008503029860),(2068,1787965338030366724),(2072,47832312832029),(2073,10810242428942808555524),(2074,8560329705973458854023),(2077,1157564204669861984),(2078,9003096605238333579460),(2080,1842008535035191302),(2082,1581086),(2084,17047232638),(2085,279807698249713506401535770640),(2088,122105677222651654631161873),(2089,262468980880201815603684622340),(2092,170158797597617918186886011465999340421166),(2096,77380587467212049937047700),(2097,468430992873914404),(2102,17593662578695),(2103,20771662150581448055358514477337526316),(2105,2080894),(2106,14462715784781162397702),(2108,9408884439714383716527),(2109,88255274419400942188396548),(2111,117108525670534),(2112,131948912320545),(2116,572024230469156911),(2118,69825632911422),(2119,9445746397715736567965),(2122,141303419248764),(2123,4685981960860726591535),(2125,11732521078685365026839),(2126,16107708528),(2127,572025879400980509),(2128,10773348928149528936452),(2129,107),(2130,628947897750361596845895303334),(2132,307041169819187842248950194204),(2137,3136252770842604445716),(2138,119988322805678049767612420),(2142,563003285440184340),(2144,1076490610653593680),(2147,31435797993673398306627605),(2155,2535563671855448907461402672087084),(2160,572019281996005467),(2164,37480611392548597034950684),(2165,37480611401557445557133340),(2167,249),(2171,963883583378350223),(2174,53328394502164),(2187,16644579448),(2189,15436619878),(2196,140754468757692),(2209,20605326116852563957543899932555493420),(2216,40134322061329),(2217,1130507972356915350),(2218,1139544861982875836),(2219,4169459613796068098093),(2224,30226134187202777844858884),(2228,8412417925680926089244),(2233,3579091728801565245449),(2241,77380144830941916288123055),(2242,1139529467276009619),(2246,9408979015305484837026),(2251,7859159740101682143365),(2254,508963937866588197),(2257,1026935627428962436),(2263,2150185501824502583400235148558340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719862 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265a111c66707bd 0xe2c71984f90442 0x32a420684990826 0x4340e1813b01d2) (w 0x2bd44c590a3094a 0x1d403c88f9133e 0x201c57a83cd0a32 0x263c23184a50e8a)) (q (w 0x444cc8995133e 0x26543b78b2b124a 0x3b45b0422192da 0x1e476a81c30276) (w 0x434186886d079a 0x23e40cb8af51a06 0x12943a282211346 0x24944b690a30022))) (q (q (w 0x267c4c784631316 0x5de4ca8177132a 0x294a110cdd507ed 0x88446b42319232) (w 0xdc427e89a316e2 0x1f5c10e82090616 0x5dc0ef8c5b0ea2 0x5de4ca801112da)) (q (w 0x33ca10ec7451fbd 0x3a3445b42218f72 0x23e4510895f11ae 0x141c4c7811909f6) (w 0x129421e8a190876 0x1d140bb801109f6 0x23a43318aa484a7 0x13ec6718a1904a6)))) (q (q (q (w 0x44252874502ee 0x8844c342539752 0x191c87e422184a6 0x5a418681c307e2) (w 0x4341e4802515ea 0x23dc2318b1d032e 0x12943a290a312f2 0x2494012c96f0022)) (q (w 0x10e1db80430716 0x9764bc8b7111a9 0x4fc0b480ed0895 0x65c87e830d021a) (w 0x25e447b825f883a 0x98608c896f2146 0x1294110804309f2 0x260c4b987450022))) (q (q (w 0x1cbc3dc8d328087 0x94c5d48745130e 0x1e40e142218022 0x97c1868af5079a) (w 0x442528745032e 0x25e447b827188c6 0x10c213896f2146 0x25cc4c18221124a)) (q (w 0x314c51088d48087 0x1f0408c84d1211e 0x1e34021850709f6 0x94c0a782530022) (w 0x5c2021c2530066 0x78447683470682 0x1f6c06d80e31b9e 0x13f470481df025e))))) (q (q (q (q (w 0x4640078177094a 0x443a280431922 0x4bc55a830a81b7 0x4462d84fd0832) (w 0x97406d412f9752 0x129427e8e09025e 0x443a28c91001e 0x4400789790086)) (q (w 0x53c0bb40db8086 0x4402180db001e 0x1d9c2e9828c81b7 0x1db41048031086e) (w 0x382427780db0cc6 0x1d1402184fd18b6 0xc65d48011094a 0x10e50d8a691425))) (q (q (w 0x9206dcba92319 0x13e41c583c900ea 0x25cc4c3846304c2 0x322c25287451306) (w 0x4401881cf01b6 0x4be79f9058804b 0x322c467802512f1 0x3302012c0110062)) (q (w 0x17c00841df9752 0x126429e822280bf 0x4f45b98259050e 0x235413480f516f2) (w 0x261c02f87c1211e 0x12cc4c190a312e6 0x141c08c896f1916 0x77c3a28a190716)))) (q (q (q (w 0x44012803109f6 0xc2c29483fa80bf 0x17c4de81bb039a 0x9427d8ce31772) (w 0xc464584a509aa 0x41c65c40258022 0xecc58e83fb06b6 0x12946dc84f90716)) (q (w 0x41e041812680bf 0x403c1d9829107f5 0x6143a28db909f2 0xaf415884f88377) (w 0x70a0efc6bb0762 0x2bd4510810d0a6e 0x235c5a188f901fe 0x428c252874500be))) (q (q (w 0x17e645898f1316 0x65c086810715e9 0xdfc18588f90a2e 0x1d140ab810b1972) (w 0x3fe4c5872f0966 0x41e57a810d0385 0x201421a81e71265 0xe2c1e281070b0e)) (q (w 0x14dc03a811909f2 0x2bd456283cd0276 0x235c5a180f51b56 0x118c02f801f01fe) (w 0x1e344c5898f204e 0x61464584a50e8a 0x21439784d52146 0x2ea40088031004a)))))) (q (q (q (q (q (w 0x17e76a83c6803f 0x267c4d1801f1329 0x65c0868270803f 0x322c4c5898f11f2) (w 0x267c00890a30062 0x301c2d940ff932a 0x3fc0ef801e820f 0x4401884a50e8a)) (q (w 0x7e012814f004a 0x9400f814f0255 0xa44304401f8062 0x3a2c30783fb0f46) (w 0x1ccc2e88db90376 0x7c30c89bd039a 0x12943a28025030a 0x7e00880311916))) (q (q (w 0x7c5b0896d0066 0x10dc55a8cd6803f 0x2ea427e8dd50832 0x353c227841e804b) (w 0x12cc3c682cb12f6 0x3b52018c6cd0022 0x13e41e6811916fa 0xc407fc38b0392)) (q (w 0x21b44178859113a 0x65c7e6830d1a06 0x428c4be897311ee 0x7c00884a50e8a) (w 0x4410e898712de 0x7c3a28cef0f7e 0x97402140319752 0xe2c012801b0d2e)))) (q (q (q (w 0x2c70c84ef19ae 0x1f5401881f509fa 0x25b413e87bf19de 0x7c10e84a50e8a) (w 0x25b200dcba90022 0x6e00d801f0116 0x13f4704884709dd 0xc65d484a50e8a)) (q (w 0x6e00d803312d9 0x2c78e404392c6 0x6c00f80430257 0x2f1c59c40438022) (w 0x1ad42478b71170e 0x43c20f86ef07a2 0x66430c8c590cfe 0x9f40088439043a))) (q (q (w 0x1d1467782070f7e 0x4ac0ddcba9003e 0x6c00f80110086 0xc401989628087) (w 0xc6008801b0086 0x945b8916911cd 0x1d1427e800b09de 0x4410e8199094a)) (q (w 0x22c0e740439752 0x4b2095c031003e 0x3d842e88bb516ba 0x4ac33189c31752) (w 0x1d1400d80311916 0x6e008801f094a 0xda2018c5cb0bfd 0x2ea4008801f043a))))) (q (q (q (q (w 0x7ec157875a8257 0x70e3808ee4825b 0x70a0e4c5130bfe 0xe5c0ed86011fae) (w 0x128c10b90130392 0x21b4412878d029a 0x340c7e6882f113a 0x1d1407f414d861a)) (q (w 0xc207fc011094a 0x3d4c39280318d2e 0x2ea410a8aff051e 0x1bc401885ee8387) (w 0x70c13a867f021e 0x8dc07f8d4f089e 0x21b442c812d029a 0x12cc3a28fcd061a))) (q (q (w 0x175485186cd094a 0x7c0ad80110e66 0x53c47c40319a06 0xb2c0a78996829b) (w 0x1b343c6803101fe 0x20bc44e886d003e 0xc3468190a31f9a 0x53c4cc4031832e)) (q (w 0xc40a7898e81ff 0x4ac0a680ff1ce6 0x42018c4ff0036 0xf9c24582e917e6) (w 0xfec01283790042 0x38242778f370232 0xc40fa84fd1922 0x4400f84a50e8a)))) (q (q (q (w 0x394409d40318036 0x11847e6886d2052 0x265c69e8197061a 0x8944c7898b11f2) (w 0x3d8430785cb1346 0x7cc0458c8b030a 0x8743a280310d5e 0x6c8518011003e)) (q (w 0x6ec4b140319752 0x4400f84390086 0x3d8448a40438062 0x10c0458c8b030a) (w 0x4400d801f0062 0x6e200dc01b16c2 0x2f3c21e40319752 0x6c00784fb0062))) (q (q (w 0x6e00884a5003e 0x317400fc19716cd 0x444bc898711ee 0x164c185858f0abe) (w 0x8d2018c01b0b2a 0x1ee406d80a30ba6 0x2ea4252874518ba 0x67c3ce89588087)) (q (w 0x3974390828f0556 0x17462e84e309ca 0x1cbc2ca85930616 0x11ec72e40a39752) (w 0x37246db907f1b72 0x61404280a3099a 0x31740a7805d02ee 0x163c00884a50e5e))))))) (q (q (q (q (q (q (w 0x6c2ca85930616 0xc41b48ba90776 0x1745b0803080bb 0x25e400f88f68063) (w 0x7e00d858f0abe 0x3f34186806f0c91 0x22d412e819704f2 0x428c4bc88f7041e)) (q (w 0xc2c202858f0abe 0xeec00d85950b26 0x25b400f896f0062 0x1760a78994803f) (w 0x4fc076811f0149 0x3b52042c1970282 0x21b40428079216a 0x65c7e6830d1316))) (q (q (w 0x157c47c830b080a 0xc400d85950b26 0x6c2c789952146 0x139c00fc01f029e) (w 0x66200fc01f0066 0x165400889d70202 0xc63df801f0036 0x5da051c01f131d)) (q (w 0x1bc66483e703ea 0x3a409d81410232 0x157c2d8844f0996 0xc2c1b884fd0b1e) (w 0x4400d85950b26 0xe1c66f8a7281b7 0xf8c1ee80670042 0x13f425283ab1992)))) (q (q (q (w 0x28a033cba906e2 0x53c02140a381b6 0x1bc02c80c48087 0x237404281a5013a) (w 0x10c4eb8b71061a 0x4274106810d04f6 0x28c2ca85930616 0x7c4e989a711f6)) (q (w 0x157c00885b1089e 0x56c6ba40438036 0x21a4073886c813b 0x2744e785cd1936) (w 0x22c4eb89d1061a 0x10c62e87bf04fa 0x157c26a85b1089e 0x16542c9830b080a))) (q (q (w 0x6c47d80a30022 0x27600f89d3134e 0x92c39082ef1e21 0x23745e38091021e) (w 0x1adc4dc867d07a2 0xc45cd8c5916e2 0x31743df827d0116 0x4404e86190086)) (q (w 0x6c2ca85930616 0x10e5d480a3003e 0x23b4802882b1fc9 0x157c5118a1b1426) (w 0x3e34534408b8036 0x108463788e51716 0x22c5b885350ee6 0x940fa909d18ea))))) (q (q (q (q (w 0x332427a83e70716 0x50408c804700de 0x246426580e90276 0x1d142d785b1089e) (w 0x7c202855f094a 0xdc470d84fd0146 0x16542c9830b0086 0x31ba045c0110036)) (q (w 0x2dc41ee802522d2 0x8c4018847d0016 0xdc4045861900ce 0x4402184fd1c36) (w 0x6c2ca85930616 0x1aa018c0a3003e 0x9454a8cdf08fe 0x233445684fd06e2))) (q (q (w 0x6740d0819711f6 0x16542c9830b0e8a 0xc44ad40439752 0x6c00f80110086) (w 0x1ac27e841a80d7 0x4425280430062 0x6c2ca85930616 0xbdc0334031803e)) (q (w 0x10c3ea81768087 0x27342ca85930616 0x6c2c7801f0062 0x22416040438022) (w 0x100c115802500de 0xc44e684fd03ea 0x164c185858f003e 0x10c008801b0b2a)))) (q (q (q (w 0xc44e684fd075a 0x4400d858f003e 0x966838ac48037 0x27144f682e71219) (w 0x71449940318036 0x1d42638ed50422 0x1b94684881f01f6 0x3f475a83910282)) (q (w 0x15b461c8dd708c6 0x30e447e8043958a 0x19e01884c509aa 0x206c76a8a3b1265) (w 0x3ec2b68d090422 0xf0c829406b80ea 0x2462d884510117 0x1b9407d807500d6))) (q (q (w 0x26ac1738be50282 0xc403389e71376 0x23ea018c4c509aa 0x3ad40a080fb05d6) (w 0x27244d389d501fa 0x2432018c031098a 0x370c00d8a251d7a 0x1b94851806a80cf)) (q (w 0x2f946e184d50ae2 0x242035c0fd0282 0x1d4033806b1e3e 0x3f45f2814100f2) (w 0xc4c79740678036 0x19c18d406b8f96 0x25cc056898e80cf 0x27663b809193ae)))))) (q (q (q (q (q (w 0x15b404e85a301d5 0x27607e89d913a6 0x272404e8a270121 0xc4366801b00ce) (w 0x19e6568a468063 0x2a6c19184c71e35 0x370c07e861510a6 0x8bc033853f0a66)) (q (w 0x19c117904b0d3e 0x2bbc10f80368123 0x261c65183f8813b 0x15040488907029e) (w 0x243485185a90b4a 0x6c01881970342 0x2e5c04e8ac28123 0x243459580911e6a))) (q (q (w 0xc40cb801b2146 0x65c47d8dc301fa 0xc60188d5d0062 0x19ec254817519d9) (w 0x261c3a485d10e5a 0x18644e188cf1302 0x1dbc0e840919752 0xc430c89c30122)) (q (w 0x53c25c409181fa 0x428c048809d9b86 0x261c65181c68123 0x9743168ba912da) (w 0x25cc4e188cf1302 0x16848518091013a 0x402a018c31b0062 0x5cc5a24091844e)))) (q (q (q (w 0x407454d409d8506 0x43ac15140a395ee 0x347c18540c58542 0xe1206dcba919ae) (w 0x174c06f40e78cf6 0x37fc70d89190616 0x29cc58d8111075e 0x19ec0da40df894a)) (q (w 0x280a075c5d10c5e 0x5ac24241019b66 0x43e76780350f92 0x2992088c11f0275) (w 0xb94185412b9766 0x56e3e484910a06 0x1b620b5c25b2149 0xe5c170417384c6))) (q (q (w 0x3ff406f4175871e 0x13f463e84c91b92 0x2ea43a6872f094a 0x66688b89a082ef) (w 0x6620cfc02b06dd 0x382c0b74199a1de 0x6948cb8099060a 0x2292006c10b001a)) (q (w 0x403204cc5890b1a 0xbec418410b86c6 0x2ea410a416f85ea 0x6e65d48ad8834b) (w 0x335a0ddcba9178d 0x2ea43f041c39752 0x7265d487ba838f 0x3a9a0e7cba90f01))))) (q (q (q (q (w 0x2ea421b41d19752 0x74e5d481d283bf 0x11220f0cba90691 0x2ea415f41e79752) (w 0x8265d4826a840f 0x56a017cba9005d 0xa4a0adc4fb0132 0x70c154420d8f92)) (q (w 0x14043e485031d9a 0xeac0c284928387 0xa1c0cf805e841f 0x21b442c8b791ace) (w 0x108484d419f8aa2 0x28e46d380f9083a 0x846419884f0bea 0x7843d686bd0375))) (q (q (w 0x6ee3a187c10352 0x7862d28fbd1e9d 0x1b5436d823f0191 0x12c09f40c992be) (w 0x138469a813c8097 0x614171860e842b 0x68483642178ba2 0x1f448c181e6843b)) (q (w 0x88e76a82c28443 0x3c42115c4d30fd9 0xb7c307871f1dde 0x1d1c35781851cfa) (w 0x2e45c8423183ea 0x176c36a86db0d42 0x2d7475040b9837e 0x1f0413340418082)))) (q (q (q (w 0x2db402c80b0846b 0x1f7c71340598136 0x36ac091811d1f82 0x47623a830a8163) (w 0xfea125c7290b5d 0x180a010c0210102 0x25ac1dc40818486 0x3cec012425387ba)) (q (w 0x96e2db8d06804b 0x4a210dc21b22ad 0x15a409e83c907fa 0xa841438b451daa) (w 0x66461c84631bae 0x99461e425d9006 0x3ee461481a104c3 0x21a412e80ed1daa))) (q (q (w 0xacc41c8abb0a56 0x20c441a88370fc6 0x9760cc8c391bae 0x176c52c82650db5) (w 0x20ec2318d41100a 0x662133c7dd10c2 0x99c0d742698296 0x3b414f80271bae)) (q (w 0x772135c1990542 0x205c0d987051df6 0x3bec64a41dd838a 0x176436d870504ca) (w 0x14c52c835f0bb6 0x9ac03a8c290792 0x3b40ee8c391bae 0x291c14f82a1004e)))))))) (q (q (q (q (q (q (q (w 0x118c12e875f050a 0x15b43ca426b8332 0x151410842718d3e 0x15a47ce82691f52) (w 0x9743af827104d6 0x84623181991bae 0x1fa40d7889b07e1 0xa84076829f004e)) (q (w 0x30a42ed902484d7 0x1d5c14f826b00ea 0x45c2b1856d0dfa 0x844350822f0c16) (w 0x84623181991bae 0xfc409c849915e9 0xc8c1d18abb0792 0x1f743f4884d10c2))) (q (q (w 0x1cbc5ba427588c6 0x66412680310fb6 0x14c09f82798776 0x9a413a80750792) (w 0xa9437e80f91716 0x1a7c8ce8933053e 0x8440fd81f91f92 0x66461c84631bae)) (q (w 0x402c0ce802483f7 0x205a012cdd7106a 0x12640e283a310be 0x50457a810700f2) (w 0x30a2108c4631bae 0x350213ac0790056 0x217c41e81a104c2 0x205c40f881b0422)))) (q (q (q (w 0x12cc0ee81c5000a 0x118c1dd824d0062 0xa8c13a869f0d42 0x210c43342118332) (w 0x2be436d83a304ca 0x10c8a881070cd2 0x1a8423181991bae 0x35c62840438d3e)) (q (w 0x3502130c13d1852 0x2104431826518ca 0x364776886910da 0x10c0d08261026e) (w 0x30e42318dd704ce 0xa8c13a869f0d42 0xff41e440438332 0x10c10840d980ea))) (q (q (w 0xbcc16982d51576 0x9a4012875f05a2 0x118c06c81fb098e 0x3502021c6a10332) (w 0x218c55d8e9320de 0x1d5c17a816f0566 0x375c350869f0086 0x118c0fd84c71872)) (q (w 0x217c6a040438332 0x2bf40e2840f102e 0x226c2ed80ae8423 0x1bf415182750422) (w 0x8bc30585630ada 0x131c6eb8269004a 0x664113811708c6 0x2a3430582b2815f))))) (q (q (q (q (w 0x89c05782118eae 0x7ec2638c390086 0x20f4132404388c6 0x104c03d8ed50db6) (w 0x375c57a81071f72 0x131c134827908c6 0x3d407e819908c6 0x1a840fd804301da)) (q (w 0x15cc54d40af8d3e 0x5bc1598ed51576 0x1a7c057875705ea 0x131c61c8dd70d42) (w 0x3b40cc846303f6 0x103c6a040af8086 0x21242b68d0710be 0x94181822f108a))) (q (q (w 0x118c2638dd704d2 0x45c11382110332 0x131c02180f5015e 0x6642318c3903f6) (w 0x53c4cf40438032 0x2be1dd862d119e 0xeec05784c50085 0x157c1e640438332)) (q (w 0x10c82440af9ac6 0xf22021c043134a 0x9aa08bc39700ea 0xa145d68faf0ac6) (w 0x3f240ac825d0ebe 0x189423181170d32 0xacc69641fb8332 0x3f240fd8227004a)))) (q (q (q (w 0x118c34c8c3902b2 0x3f8a012c1990c4a 0x1ffc0a086e50236 0x7ee07a819d1b9e) (w 0xeec26280250031 0x41cc0cc86250cba 0x812012c4ff0086 0x42cc4ce40438802)) (q (w 0x6c12b420581ea 0x264a108c9870332 0x6c004825d829e 0x9860cc80110422) (w 0x373c0a080790161 0x2c60cc8dd701ea 0x20c1c584251425 0x3a0c05881070932))) (q (q (w 0x118c6eb862d15ea 0x27f43ed81850332 0x8443a382611436 0x9400d80110966) (w 0x66431683bb098a 0x3b40f088fe8107 0x2bd4356813b04be 0x13146eb8d03158a)) (q (w 0x6c041862d0776 0x78658c8199004a 0x8460cc801b04b9 0x94108805b0299) (w 0x18b41dd84c51bae 0x20e0f081990106 0x340c7418155120d 0x6c4fc8a1f1376)))))) (q (q (q (q (q (w 0x42040cc8a29004a 0x6c04189f90696 0x286a041c199004a 0x2447041558e72) (w 0xf3c21041e191da 0x66400d89768423 0x2c424c810684c3 0x375c31283930076)) (q (w 0xee0cc8af508c6 0x27f41308c671325 0x12cc562855f0076 0x1314012801b0022) (w 0x66404186250776 0x27f471a89928077 0x2c4004890a8163 0xec0ce819703c2))) (q (q (w 0x664012801b0022 0x27e40048a288077 0x9400d80110076 0x35f43f4403b8332) (w 0x43408d83f110da 0x2bd429a8d0304be 0x1c043ba81ae8163 0x36240b68fc914d2)) (q (w 0x2c42c3838f0d36 0x340c5628af50a6a 0x118c08b83bb098a 0x26b473681990c4a) (w 0x4dc26f40b193f2 0x158421480f70226 0x375c2318f910792 0x241c1c981990c4a)))) (q (q (q (w 0xec05883930f16 0x1314012801b0f1a 0x66404186250776 0xc094841c804b) (w 0x9601284fe8077 0x2f9a041c8130345 0x67a058c393149e 0x35b207bcc970a7a)) (q (w 0xae445a41138e92 0x13ec25987cd003a 0x4dc1ad8bf4826f 0xe04027816d9dfe) (w 0x67e01281990c5a 0x786263919d0549 0x784033822f1061 0x3d546a041e181fa))) (q (q (w 0x219c0f0857f0aee 0x23dc62b90290fd2 0x18b409d801d1312 0x3f40a0807900ea) (w 0xf2c4cc41e18332 0x114c22e808a845f 0x50403a807903c2 0x13c012833501fa)) (q (w 0x22e0cf8025045e 0x154489808f0615 0x23e39685d105c6 0x8143328fd311a9) (w 0x78600e8b11052e 0x1a1c185858d0b89 0xb8c04781b500aa 0x25f40f0872d0ba2))))) (q (q (q (q (w 0xeec19a87cd003a 0x44c0c781990c5a 0x156012822f024a 0x22a047c01d1349) (w 0xf2a02ac19f00aa 0x370c4e089a902da 0x18b40128055136e 0x43042f640558332)) (q (w 0x1d2c2e882e3042e 0x5b60f189fc8117 0x306202ac02500aa 0x428c02a419f885e) (w 0x3d417e86e480ab 0x233400688ac83c3 0x2e246f780cf07f6 0x1d403c8119100a))) (q (q (w 0x12948a881410276 0x157c2e0400d89f6 0x1a843058a85089e 0x53c579425f8eae) (w 0x133417887331f1e 0x3a4466826198f6 0xeec0898905001a 0x78480184a509f6)) (q (w 0xf7a006c90d0b42 0x14f45f18d9b0716 0x1bf414381190aa2 0x28840a0891f0226) (w 0x18b407a82fd16f2 0x20c20f0c4b30332 0x10840a0813b062a 0x24a40d4826084cf)))) (q (q (q (w 0x2845c5826701d2 0x78425283bb0eae 0x39c4006904909f6 0x3f8452a400d8702) (w 0xb241598a851906 0x1084336853d17ee 0x1d5c07a909f192e 0x2eac1c58a1883c3)) (q (w 0x205451c81a30abe 0x18b42d088350566 0x7ac5fa833c84d3 0xbd41088c7906b6) (w 0x2e2c0f0825f04d2 0x63c0cc862d0eae 0x13ec2d0800d0226 0x1fc1de4211921a))) (q (q (w 0x2bcc12c407f8dc6 0x31ec26682f10e66 0x22d413d807f20fe 0x53c25284fb0ede) (w 0x984494407f9252 0x129427d807f01d2 0x6540c881132092 0x63c1dd83810422)) (q (w 0x36e40b5400d801a 0x7342e882e30506 0x31d43a681851c7a 0x344b789b7138a) (w 0x9343b781990c5a 0x7144388704801b 0x20141438933093a 0x4ec0a0807500f2))))))) (q (q (q (q (q (q (w 0x1d5c5c580fd0326 0x3f42f4407f91fa 0x8bc03f80a104ce 0x1d5c5c58025001a) (w 0x1540068ddd00aa 0x4124117407f804a 0x45203fc02500fe 0x182c06c8dc521ae)) (q (w 0x18b42338bab0216 0x3f421087571716 0x306454240d98332 0x7ac64186a119e2) (w 0x64c06c81a31022 0x2e2c31680fd147a 0x78447e81990eae 0x1d5c5c58ddd0c5a))) (q (q (w 0x33c41df40d98332 0x10840f5883b04ca 0x2e2c31680fd0326 0x2842f481990eae) (w 0x377411780d9032a 0x942d0807f001a 0x93483980550eae 0x33c13b400da146)) (q (w 0x1d403c890b100a 0x55c07a8dcd0282 0x1a6404886e480ab 0x3a4767890a80ff) (w 0x15602a807f01b3 0x15410d80d90dc9 0x15634c81990c5a 0x114c22e8d151559)))) (q (q (q (w 0x18b40ac80c704a2 0x42e19a89ea81b3 0x412c79683c10c09 0x454434c807f05e6) (w 0x50403a862d0dca 0x3f4372821b0332 0x168406c80550216 0x15634c81990c5a)) (q (w 0x47c03c86c116dd 0x3d451081410236 0x1d403c88da80ff 0x3b3c09241138282) (w 0x24408980e9022b 0xa920b5c69900fe 0x64e0cc8e0109ae 0x284c46480991d19))) (q (q (w 0x3a407a8ecf11da 0x86c22784670326 0x6643168fc90432 0x50204cc4fb0d32) (w 0x1d742ff83c102ea 0x564050845d0df2 0x7ae34c81990c5a 0x42c04880fd0225)) (q (w 0x7ac34c816b00fe 0x64c07e810a80ff 0x15403f821b0132 0x5b434c81990c5a) (w 0x664316865d004a 0x1d3406f4055801a 0x4dc3978f7d12da 0x13ec252890b155e))))) (q (q (q (q (w 0x291c48782a480ff 0xdc229904a8227 0xd84089815f044e 0x1fc085820506c6) (w 0x17e43168157180a 0x6642d080d90d32 0xa141598796806f 0x1a6404882a10dfa)) (q (w 0x17fc783860080ff 0x36401b807e8227 0x23f201bc1990b42 0x3a407e890b1d9e) (w 0x3f447e4037806e 0x86c04c819300ff 0x1a640cc862d006e 0x18b432e802511fe))) (q (q (w 0xde02a800d0332 0xa8438082850225 0x212418140998122 0x1d7415080d990d2) (w 0x284229845d0dfa 0x18b404c81ff02b2 0x64a09bc1990d32 0x18b409b815f8436)) (q (w 0x42a09bc6990332 0x4dc07480fd022a 0x15401b819102da 0x66431680250cba) (w 0x23c4c44037801a 0x23e00e898880ab 0x9401b80551461 0x5641e08dfa806f)))) (q (q (q (w 0x18b421081410566 0x6643ab8b8b1a5a 0x10b41ef83c880ab 0x3f446b48a5502ea) (w 0x1a6461886670eae 0x3b407e81990c5a 0xf04402813e822b 0xacc0ac8dfb072e)) (q (w 0x3b408a875905ea 0x34b4316805501f2 0x6643ab8b8b1ad2 0x10e0218d2c80ab) (w 0x2064400803b0389 0x68c1518811101e 0x37ec2338701072e 0xacc0f081591fb6))) (q (q (w 0x199c3ab8b8b1a5a 0x10c02a86991862 0x664210862d1ad2 0x119c1cb80828077) (w 0xbd415981591bf6 0x3e407681150eb2 0x10c02a803b03c2 0x34b46b487571716)) (q (w 0x41cc0cc862d0cba 0x3401280370b42 0xde34c815e801b 0xee0b68ecf0215) (w 0x932006d0a30019 0x3600681990036 0x6641dd803d20e5 0x3f2c1e34043801a)))))) (q (q (q (q (q (w 0x15cc02acc0b10da 0x20e0cc862d0742 0x3cfc1c684530791 0x45631683a1059a) (w 0x15ec37f85850105 0x4847f48ee909be 0x6641c986590c5a 0x1df46638f3e8107)) (q (w 0x1734333820b1a7a 0xe4c32c862d0742 0x25946c941378332 0x5ae004812482bf) (w 0x66400680430022 0x235460288b48327 0x340a7833a83c3 0x1ec5ac813c83d7))) (q (q (w 0x16d4722420b916a 0x4f40dd842300de 0xaec47b8b59014e 0x53c4be820b04f6) (w 0x943e081eb0352 0x6ee006804309aa 0x19944cc80cd132d 0x1bf40de8be30ef2)) (q (w 0x3365c682a1054a 0x2fd4399835b0115 0x22e45b899708ce 0xa6a0f5c1990c5a) (w 0x2f4436a838d04c6 0x311c45b84671756 0x26644b681eb0cce 0x7ae0cc84210c5a)))) (q (q (q (w 0x129c0e882730285 0x1aec7af801300da 0x85c21281d920f2 0x174439981cd05c6) (w 0x403a009c1850e86 0xfec0b8829101c6 0x26c079406da0fe 0xa3c34b86bd034a)) (q (w 0x1d0c8a982b50f62 0x1b5c2278df481c7 0xc9c15541438daa 0x1a403081430d2e) (w 0x1868cb806d01c6 0x113c14d823f0db5 0x26c06e805901e6 0x184809833304e6))) (q (q (w 0xcbc037855f0af6 0xbc447c8121027a 0x199c623836514de 0x25b40c28013132e) (w 0x3340f581a71332 0xeec21081bb1336 0x3426a862d004a 0x66402180110f1a)) (q (w 0x2d644af40598326 0x1860a788b511ee 0x1af402090f717e1 0x29c58a81e716ba) (w 0x25f446a82bb11ee 0x1f04030827b029e 0x2f42020c4d50776 0x311c2fb875b20a2))))) (q (q (q (q (w 0x22dc04580730cce 0x26640cc899b0c5a 0x664020801112da 0x1a6020896c80c3) (w 0x322036c0411331 0x3b542bd886d08ba 0x15d40908115065e 0x311c3ad877d11f2)) (q (w 0xe842d089970cce 0x341407680f501f2 0x44009899b0c5a 0x1b41dd84d50332) (w 0x3414020806100d2 0x16407c80f501da 0x34021862d004a 0x22d2009c1930332))) (q (q (w 0xcec0064041829e 0x2c40538c5280b3 0x53c02c82bb16b2 0x1e3426a87c10082) (w 0xe4c5d580250086 0x664316800d0026 0x10e6c48f3e8083 0x2c9c34d8e851e7d)) (q (w 0x3ba45d184df0eb2 0x196431683a117ce 0x57a02cc1990726 0x262c07b4061826a) (w 0x29bc38086671b12 0x18b41d080f516f2 0x235c0cc83930cb2 0x12640214069971a)))) (q (q (q (w 0xa845b9870113d2 0xe4c32c862d0742 0x11e404140438332 0x23e42ba8121083a) (w 0x3b4c31684210086 0x16840cc83930cb2 0xbd4097404382ae 0x127c34d869d1d0a)) (q (w 0x2e8c26f80590e06 0x196431683a11dd2 0x18202cc1990726 0x16402180f9026e) (w 0x66431683a10b42 0x1a473981570726 0x64c00680250082 0x28e2006c0190026))) (q (q (w 0x4f4009c17b02fa 0x37ec54640258282 0x16dc1a28af71536 0xe4c31281091f6a) (w 0x10c2020c1990842 0x1543818c811d2a 0x3d42148fe71e7e 0x10443683f101f2)) (q (w 0x18940848fb50b6e 0x10e0cc8ed30726 0x44a02ac37b0f2d 0x1a6437e870104a2) (w 0x68423280ae80b3 0x3282034c4a50e92 0x37cc83083130072 0x264a01cc5970f96))))))))) (q (q (q (q (q (q (q (q (w 0x1a603d899500d2 0x664501803113e5 0x277401889da80db 0x1ec76340738332) (w 0x1bd435981c88107 0x1f2c47b8dd1089e 0x25b413f81f30e5e 0xc4041808b916a)) (q (w 0x22a041c1990776 0x3a465c835b198a 0x25f4018872f0106 0xeec4bc8977130e) (w 0x2ae2045c199001a 0x42c576899703aa 0x78467b896c814f 0x25d2057c4fb021e))) (q (q (w 0x261c81d80af07f2 0xeec04585a112ee 0x27ca045c00d0d9a 0x27fa058ca1d003e) (w 0x6640088a0d0062 0x25dc00f89888193 0x6c4c440cd8332 0x22c06640dd92ee)) (q (w 0xd6404e8ae88117 0x50409d806f0232 0x1a041ed40cd830a 0x145c3ae830b0f2a) (w 0x9fc06680f512aa 0x15c457588b7089e 0x1a40cb8dd11f9a 0x6145a584b3132a)))) (q (q (q (w 0x3fc0a6814f03e6 0x53c4d1814f1316 0x172034c08b001a 0x22c1dd80690062) (w 0x1a6045825d0332 0x1cbc564812b0589 0x1f2408780351efa 0xd625284fb001a)) (q (w 0x29a066c14f0701 0x42c576899d05e2 0x53c1dd87c90526 0x53c06689a3001a) (w 0x1a40b6808b00d2 0x66400d8d3680d3 0x27fc39781d2814f 0x3240f980a713fa))) (q (q (w 0x29e1dd81990162 0x2c650e801b13e5 0xa4c4f687271429 0x28c40a787c9006a) (w 0xbc3a5818513fe 0x22c03480a70162 0x428c0cc800d0776 0x1b44138998805f)) (q (w 0x93c6d981990776 0x25e201ac1990776 0x404454b40698106 0x1f2c03480f51386) (w 0x25b401a83bb0332 0x1a64c3800d005e 0xa447458cc32079 0x12c42e8867b0b2e))))) (q (q (q (q (w 0x18641dd8213122a 0xda45a5872f0e92 0x18640348185029e 0x3401780350332) (w 0x6940e58ade80d3 0x85c67281c70d62 0x40f41be89770e96 0x1cbc2e8867b028e)) (q (w 0x186403489fd13e2 0xbc01a81990c56 0x1cb40754069801a 0x20e5058a0100db) (w 0xc44fe806d13e1 0xeec03480730106 0xbc01a81990c56 0x1d941044035801a))) (q (q (w 0x34fc8d18d6f0dee 0x1f2477f8f7d02b6 0x18641dd81e30e5e 0x53c48a4069824a) (w 0x6641dd820d1386 0x3401a8069024a 0x110c8034035805e 0x1ed44f88de1076a)) (q (w 0x1a6839801b0ec2 0x1a4518801f13f9 0x7e0cc862b0776 0x1a6518801b13f9) (w 0xd40cc801f0161 0x6640a5800d005e 0xbe20e88f0803f 0x14d4216824701c1)))) (q (q (q (w 0x37447b48a851472 0xd63ab857115d6 0x3e3a039cea30ee1 0x23da041c2fb0ce6) (w 0x1b344b78979006a 0x532045c01f001a 0x262a053c6cd006a 0x22c02e80a7029e)) (q (w 0x78202ec01f001a 0x882045c1a90356 0x29e3e886f51b82 0x2354053848d0185) (w 0x12144ba80fd1ea2 0x7cc3e8827d0116 0x25dc4be88f712da 0x2c602e801f001a))) (q (q (w 0x26c03185d103ad 0xd541a9835d0196 0x22dc246827f034e 0x2d2c3a6806f00f6) (w 0x502031c1f3169e 0x23e40318f6b0026 0x264407e8f5111ae 0x9340a789990702)) (q (w 0x2c402e801f001a 0x4842be802e8027 0x1b344b788f7005f 0x281202ec013001a) (w 0xba031c6571d52 0x3202017cf59069e 0x17203dc75b13ea 0x1b34009802f029a)))))) (q (q (q (q (q (w 0x6c4864013801a 0x6c4c9402f91fe 0x53c06e405d934a 0x664058c05d0137) (w 0x16c50140c38026 0x4fa02dca17136e 0x1e2c2b5819722e6 0x89402d40c98242)) (q (w 0x33688d899880b7 0xc2c1c684051b4d 0xc042af859109c2 0x292c239899b1316) (w 0x32402d87bd019a 0x15d4090841d20e6 0x7c00686cd03d2 0x2352009c0c30026))) (q (q (w 0x46c0a7896f0446 0x15c40cb813b0282 0x1aa00fd0a3125e 0x1d5445a8799063a) (w 0x358c00f8ca1029e 0x7e00687cb0ae2 0x16e0cc80310985 0x428c02d801f009d)) (q (w 0xbe4051401f8776 0x4c485187ff03f6 0x65c2b88f131f9a 0x1c04731809c80d7) (w 0x50406281190782 0x30e0cc86250276 0x265c2e68e6520c5 0x3a465c835b01ce)))) (q (q (q (w 0x1e5419086970186 0x25543ae8abb0a36 0x22dc397827f00d6 0x264c4d1898b12da) (w 0x113c02d84b3003e 0x2bac6e88fcd1ac6 0x341dd81970ae2 0x66400990a30c4a)) (q (w 0x42a00fc1e909fe 0xeec00e80af07f2 0x42540cc80130c4a 0x7c126804f001a) (w 0x6641dd81ac809f 0x43c7be80de80b7 0x42c01d84fb0e5e 0x268c4b6874d00b6))) (q (q (w 0x7c1269095009e 0x2c400985f9001a 0x340c051401f8332 0x3ebc0cb8571061a) (w 0x428c822804f8eae 0x7c00983450842 0x180c18c8f2c80b7 0x16c1a6800706a2)) (q (w 0x6643128421068a 0x4c00f90a30eae 0x28e41cb825a80b7 0x189441a82b30bee) (w 0x340c5898a4480d7 0x158c0ba40af88b6 0x1a945468a851bf6 0x6643128757015e))))) (q (q (q (q (w 0x14d4039812c8187 0xa147d6875b1902 0x21b4605805e80e7 0x20c747853502ea) (w 0x3b407c80fd1f5e 0x6643128757015e 0x17c027806a80bf 0x3ebc85180c300e6)) (q (w 0x2bc07680f901fa 0x17e0cc86250eae 0x4c00f805b1ce2 0x2a3202dc00d0d9a) (w 0x11ba035c6a50642 0x45c4af85b7085a 0x21cc2fb9029072e 0x1ac31288351062))) (q (q (w 0x15fc03d40af8332 0x1ee17a8c6d0eb2 0x115a02dc05b0fa9 0x3efc33281f10902) (w 0x21dc35185830a2e 0xacc41a8a8d1472 0x30e85185a10eae 0x2de4150900315e1)) (q (w 0x2a3418e8fdb0e02 0x1f442d080c30d4a 0x25d2061c3450842 0x24cc24281c50656) (w 0x99c0a78ed5031e 0x206c01280790fa2 0xd14210806b1062 0x3241a684088193)))) (q (q (q (w 0x944188075104a 0x10841a280c300d6 0x428c13e81990c4a 0x12140a7808a8187) (w 0x1f4406180fd0bd2 0x4c006805b049a 0x13c47c405b803e 0xd14210899b1316)) (q (w 0xc2c28b8430809f 0x71405585cd1a7a 0x24cc72380cb07f6 0x9fc2468355019e) (w 0x1cec40d8ed511ae 0x1bc03c818f0322 0x1ac01282671062 0xd14027899511f2))) (q (q (w 0x266c0cc86250842 0x20c057404f9316 0x23e4399807b132e 0x265427d84a5099a) (w 0x3d4076805f1322 0x13c07480fd01f2 0x16c4c9899b1316 0x7c009800d0d9a)) (q (w 0x31200fc1990162 0x1bfc12085851c6e 0x2b4c5e98f850e06 0x196402086250ad2) (w 0x282a027c1990726 0x5ac085405b938e 0x104027805b80b6 0x6641c986590742))))))) (q (q (q (q (q (q (w 0x2f9c35180a48083 0x18942b484331f32 0x3ed41c986591da6 0x16c0cc404f8332) (w 0x104027804300b7 0x6641c986590742 0x10e12b89868083 0x1c042e6881d2141)) (q (w 0x48c03c85850bee 0x3b4c312813b0282 0xf544d1404f8332 0x13540cc8043029e) (w 0xa842d28b5e80bf 0x2d7c151407b96e6 0xf1c1e4802b0b4e 0xe4c0cc862500f2))) (q (q (w 0x216c03a8d928117 0x1d640b881d0fb2 0x180c774805104a9 0xa8c38087031dae) (w 0xe4c32c8625038a 0x1d417d80a58332 0x108414a807b0116 0x18941d086cd00be)) (q (w 0x1040cc83931da6 0xe8402d404f809e 0x3b5c12a860280b7 0xa9415182fb0e02) (w 0x403c83c70056 0x10841c986590c4a 0xbb4537405f8332 0x1d4052807985f6)))) (q (q (q (w 0xe4c210829500be 0x66476986250742 0x17c027805a80bf 0xc22027c0410d9a) (w 0x1bfc24f84350102 0x18945f38ee91746 0x16e0cc8ed30726 0x48c0308d0120e9)) (q (w 0x10402780f900b6 0x18941d083930d9a 0xd1425140418332 0x90c4158f2d1146) (w 0x3b5c30181050842 0xd440c68de91a0a 0x196402083ed000e 0x34366801f0726))) (q (q (w 0x360cc80130c4a 0x25f44bb8cb512f5 0x1a5c0a7801392e6 0x341c70e82650dae) (w 0x1f9441d88350cf2 0x1b5473d8d84803f 0x240a020d04b0f36 0x13e009874b042e)) (q (w 0x2414020805b8d2e 0xfa422f8dd10566 0x15a00fc837003e 0x16bc020c1390266) (w 0x341c0d8839d09b6 0x217c0d98c330152 0x11a422f87fb1042 0x77440b881d103e))))) (q (q (q (q (w 0x6bc01380ed038a 0xa14523829f0542 0x9e3af82710262 0xbcc048805b1209) (w 0x7e00f8131004e 0x284a013ca892095 0x286a02dca01003a 0x16c0f7805f8202)) (q (w 0x1d7465540138026 0x2dac09f8a9b2052 0x99405e80bb08b2 0x20c433c86d50dae) (w 0x1863f2884d1076 0x1d619185830f35 0xcfc3e681a902a1 0x261c4bc897711aa))) (q (q (w 0x2060a7807b92e6 0x1a5c030808b880a 0x9a052c01f0026 0x504814807704ca) (w 0xfac03a81911442 0x4c34b806107d2 0x20ec42680a501ea 0x20dc3f28831111e)) (q (w 0xeac2124027803e 0x27344f78a0112f2 0x242c074803b00be 0x335452382a1063e) (w 0xa140098697044e 0x407200fc01f004e 0x109448140278ae2 0x24140278adb11ee)))) (q (q (q (w 0x8dc3c686cd004e 0x8a027c01f0d42 0x71400180010252 0x222444788191012) (w 0x3cac0a040758b06 0x644510811b023e 0x1d607a82a300ea 0x1d403d842500b5)) (q (w 0x1b2456d83f3084e 0x1d743cd80130d8a 0x13c12880c70dfa 0x1b3400f82370d42) (w 0x30cc36d40138f1a 0xbcc150401f9f3e 0x341c7f2404f850a 0x11140278837106a))) (q (q (w 0x361203ac0f5033a 0x7c2ee8265081a 0x20ec41b8a9b1f3e 0x65c08840778fca) (w 0x236c03b8abb0646 0xa8415287010382 0x1d43f2900b109a 0x41c0ea870480ef)) (q (w 0x1f4094846901ae 0x333c09d8141008e 0x35c03e813c814b 0x2ae382886f000a) (w 0x1b6c2ed85d70982 0x6842d285a704ca 0x1fc44018839014a 0x333c436882d1066)))))) (q (q (q (q (q (w 0xfd44bb40a58546 0x172c0a780af92e6 0x2ee2d9840d0bba 0x105c1b385d90155) (w 0x20fc3fb87f30126 0x1694132883b1082 0x19a436d80bb0342 0x32b455d80a508be)) (q (w 0xa8415180c5120a 0xa143af8131199e 0x1a5c03a801300ee 0x13405f40938d3e) (w 0x3614038821d082a 0x30cc00f82650342 0x1f9441d88371536 0x147c0228188803f))) (q (q (w 0x65c575811f027e 0x7c2b18abb0646 0x20d43f285f7109a 0x178c14e82dc803f) (w 0x41c40586cf028a 0x2961428833056e 0x2ea055c2f711f5 0x34052845f0cd2)) (q (w 0x2a402b40a58d2e 0x1ff4054c1b1073a 0x20bc41288630fbe 0x217c05440bb90da) (w 0x3404054c7fb1042 0x1b6c132883b1072 0x169c05d80bd8cd2 0x29409c81330342)))) (q (q (q (w 0x24143af80fd0f32 0x3e4076801f0262 0x34009869f0126 0x117c05e40a580ea) (w 0x92c09c81330176 0x1d405287931c3a 0x3b400f813101fa 0x4c34f809301f2)) (q (w 0x2ac30740a5801a 0x172c05781850e96 0x2a442b40ab89b6 0x1bfc2ee836b191e) (w 0x149c09c81330d9e 0xb6405585af0b56 0xfac2b18abb1c3a 0x1d7c0988905014a))) (q (q (w 0x3e4076801f050a 0x1a5c34f809301fa 0x1da049c00d0026 0xa8437e828504e2) (w 0x9942eb86d680ef 0x49c42087051b0a 0x1e542b18d0701a2 0x7c142875f053e)) (q (w 0x3b407c80fd1136 0x7e03a809100ee 0x9c470e82db2095 0x7c2b684550a56) (w 0x7e00680130126 0x3e7c07785770f05 0x7040818701168a 0xc0008ccf172a))))) (q (q (q (q (w 0x58c06987de8003 0xab40cd80711b9a 0x104420386db04ca 0x160c59180f5081a) (w 0x20dc4478a9b1f3e 0x20c417f87e51076 0x502049c0f5009e 0x3d46e680a5808e)) (q (w 0x2ae65f82a28153 0x2ac38082990bc1 0x99404a86db02ca 0x2ac36d409588d6) (w 0x1f7c05a80b7050e 0xab40cd807102c6 0x1464291836b012a 0x1d743cc8dbf0a42))) (q (q (w 0x20c4000809307d6 0x1fe441b887910ba 0x1f9441d88350fce 0x333a000c0f5009e) (w 0x64417f84610e02 0x13c41880010566 0x402c152400181ea 0x24e66781c1050a)) (q (w 0x101c09d80b90279 0x3e7c2c185dd2052 0x20dc44788311536 0x296052813a812b) (w 0x1c409e804d0181 0x1b3c36880a50346 0x36fc04b836b0bba 0x2d1404a83eb0aee)))) (q (q (q (w 0xa8446d82a50e02 0x402c42e87f9102a 0x24c34f8837106a 0x25e1e98a54812b) (w 0x21ba045c13b0116 0x142ed80ab0982 0x11ac132807d0db6 0x21043fa8875027a)) (q (w 0x20b44198097032a 0x295443483f11fda 0x390a002c2a30126 0x744e689ef05ee) (w 0x101403d818506d2 0x16049808b000a 0x172c057801d1201 0x15dc290890b0e0a))) (q (q (w 0xa143af8799000a 0x1a7c0008697012a 0x3e7c71f85dc800b 0x2e425f401d9536) (w 0xfac293846b0aae 0x5e40ca8265003a 0x40a415280a5027a 0x1f7c43c88871076)) (q (w 0x1f94418900b0566 0x1c0c1428287106e 0x1e4c3c780c50e02 0x1a7c0008093000a) (w 0x61c022813e800b 0xec480407ba052 0x423400e408b9216 0x65402b82650302)))))))) (q (q (q (q (w 0x22c814807b0272 0x3f407480010292 0x20d42fb880d1062 0x1f9441d80ed01f2) (w 0x1d742bb8798803b 0x3a407e808b003a 0x1ee65f829e803b 0x1ea049c701218d)) (q (w 0x11ac0c486db0a4a 0x4fc038804504ca 0x4e40bf8056812b 0x2a6c1b58093012a) (w 0x1e4c3c78081080a 0xe740d89029003a 0x21e42fb88231076 0x20c4805885d10ce))) (q (q (w 0x3e441b88350fca 0x3a407e808b01da 0x1a7c000805f000a 0x7600f800d0026) (w 0xee4eb803b1399 0x2772040c16d13dd 0xec17b8c8b01ca 0x22c00e8c6d0abe)) (q (w 0x17c00280e901fa 0x20400680130d2e 0x34c0b14005803e 0x373425f87df0aa6) (w 0x66c2ed8071016a 0xa8c13286d5055a 0x1bec7f0842b0c6e 0xfa43cb879b0dfa)))) (q (w 0x1be4230401d87de 0xdd40c882ff0f2a 0x221c41d801d0566 0xfa441b87e51062) (w 0xaca000c001009e 0xa143cb87950306 0x404882a10dfa 0x3)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,778600532898904403342937836605518017960254878280772321300),(2,17630779766422954735237316356787799450113001504812),(4,139102516093015),(5,132506520821961),(6,598069),(7,123709488275657),(8,17114497145),(9,17630779766422954633820315973835609028967130374188),(10,139103723774005),(11,54172004156271720790790975113199681568),(12,1966192),(13,17114521721),(15,17630779766422954633820315973724928561225465708588),(16,13490077833),(17,29140413759493),(18,572025874233327624),(19,572017632325525535),(20,262470492258846274375459053589),(22,8301904128510815764552),(23,69277353426974),(24,7933054824775393484853),(25,1581108),(26,38388006963242143553437727),(27,38387564205356124308086804),(28,5132046386646133467097430414827668),(29,60451751775476412886712392),(30,7379269653164534194229),(32,2582715325248528564231),(33,117659959001209),(37,39034810449927),(39,32439150026772),(42,172884047661098934342792471352542016798740),(44,21104009731682881539582927215098486828),(45,8412584592953274302560),(46,105561572974678),(47,126452159529056),(48,11602052046342259695275691394114267343156096122924),(49,1008876143908839511),(50,8302034749398053003409),(51,572008835427295285),(52,1134976383652405334),(53,572025879065387039),(54,9335137995816191041589),(57,1393949039022783077610380589202918311903797266),(58,2576145826152753825188116450082845),(59,11602052046341595040705551181575435693288973500436),(60,68723033874452),(61,36876259343362904878915634),(63,116551789559829),(64,117656066457686),(65,572025878931218477),(66,2150175606767775954905850766942216),(67,477437092348731421),(68,13490069641),(70,4612140935321770827796),(71,1144053408674095230),(72,314474250737655754643588087836),(73,3837377668280903688213),(76,172884047661098936761308134812863533645844),(77,106111328788566),(78,64986515060297305875529779),(79,1148550411634417799),(80,572024230469034015),(81,172881056756101838681926956891649461288991),(82,2147647495),(83,40047699464044945760679379506532704381),(84,29139205857287),(86,76776124467325591144497224),(88,8456708182),(98,307041168601522567406644592660),(99,572025328839942191),(102,1884262),(106,572014334193311791),(108,20605184092936967036127252911986409500),(109,574470072655547270769302184072),(110,100064014835798),(112,277332120254960645426268094510),(120,50583239565331),(125,46732801024005),(129,55531041890309),(131,20605184110269941122480002736415047708),(133,123709286219860),(134,508960089508675615),(137,272378849014390140124105392172),(142,981899631423725713),(146,2064508),(152,69825498406943),(165,558512881093238837),(166,1499166),(167,1581239),(169,563009333559468085),(170,1035945570361876582),(172,4685981958661636489263),(174,563009882509713444),(176,119989023840511190758514697),(179,1040455223947747520),(180,563012082338471968),(183,14610384314609596538926),(185,4169459613797343158289),(187,76472491149954224238067765),(194,15503646887),(204,120),(207,17614218290706688381968914382323957780),(210,12483674284),(218,73753182904656193364074549),(219,144295676237479095047708894060148867440644),(220,139100905914525),(225,76473450466227646342176944),(226,1315106069726666756),(230,127008962683013),(231,968382234062151812),(237,161631296610310),(239,968384434159108228),(242,1071984270166794375),(244,30),(246,5639163528150468646624258305368070),(247,130857387729079),(249,16175145191),(250,16175145161),(251,9335137994714801250492),(258,382843355278876701),(259,69823436044575708728975496),(260,16174760113),(263,8781695141207319584951),(266,574469467897426447399787872276),(276,20605184127606238906142329319758987284),(277,2089320948200300910170518728024068),(278,8892371093252916764838),(279,1080987620057022566),(280,77077913371524763292721300),(281,8301935659205765496904),(282,9408852904619508506784),(293,20605184110272963805990943480818696220),(294,1753174),(296,4686031508153813434415),(297,574473699433001613256558190788),(310,8892371100951109099721),(311,2576175538225075449395465035399212),(317,12953460881),(318,16174817457),(339,76473081517822177854128181),(340,626470506219336878835113705648),(343,277331515718263861816842534956),(345,3910993502291873857566),(356,314474553079813667132507963450),(379,15638257865),(383,14647012061239929184260),(387,1139534414206214216),(389,14631420108),(390,563003285842427935),(392,70125999554384591188443332),(395,1044962122311188663),(396,4686022491058282971183),(397,1736788),(411,2576175536712442259688904760475668),(417,9445746393866841956372),(418,572025875709927444),(438,802215372033894032627111985156),(441,247613700187312731283102154756),(442,314468810017930061362114166815),(443,36573806527532011868184583),(449,14942277077604128309252),(452,348489191426497603892315798599155198771376),(460,1416267480067650672120021707233110163949305900),(462,12027736550504854519879),(463,12027664488512367419398),(464,712789),(466,4612163453320042184735),(467,2292174757820554672981465240952841),(468,4685941425715100115014),(489,262470492037476332791379714052),(490,1139528366354800724),(491,13423353928),(496,628946084029577262529404018834),(504,15053020595190753755202),(509,9798992004),(510,4764893191),(511,77078319244940828349309135),(528,68723436593172),(530,127008962560183),(537,572013784035155975),(560,3837377684773577949189),(566,2271892346101135253292025345753104),(568,123709689569481),(585,1071984270166769830),(586,9445746393866909065376),(596,1139538264443338925),(613,118761551593620),(620,6308945939),(621,53882311630898),(639,1835104),(645,14362878038),(661,572019281593229374),(698,6107619359),(717,4685968442364458082324),(763,1823994134176776196),(773,4686022496006152257583),(778,123314344747336099095494722),(813,8523702366),(814,1080933736537448515),(842,572025878663061551),(852,110621398517234025747955790),(865,76775645059170552631640265),(873,1639378441399312433),(878,9335178535360469524668),(925,12886081569),(935,1035953271506673769),(937,1139533865389334624),(958,37782916828106975730901013),(965,53332152991775),(985,1035953266741813278),(999,2147663877),(1004,1751936540138848260),(1006,1769950938648330244),(1007,1787965337157812228),(1010,1769972931565568044),(1013,9002984002601251741830),(1014,21763099804354644795244548),(1016,3252489),(1018,3350793),(1023,572010485097168925),(1025,3252503),(1026,25994340227052891329839108),(1028,3350807),(1037,3252517),(1042,3252519),(1043,76473044552275886439604329),(1045,3350823),(1047,14499618272979467206722),(1048,1783483730447679532),(1050,1819512527466643500),(1051,1842030525603495980),(1061,15089995132187204485148),(1069,3318085),(1073,3252551),(1074,3318087),(1076,14942340130748496445506),(1077,14647120165776485146642),(1078,14610298737421724516418),(1087,32040260876468462656159764),(1101,4169459613798752854093),(1103,9408924968812025651401),(1133,2150098844208105591415719610859524),(1164,125908511531209),(1174,14363033782),(1177,3557064723),(1194,2515281262251981731508037960089628),(1241,1080989267109290089),(1265,1139529467276443669),(1307,46732801212438),(1308,69827377741886),(1320,9298240002412830990441),(1321,1080990369707925609),(1325,51682885394454),(1329,69827377725500),(1332,495453140528439366),(1334,1080989267780378729),(1343,1017919075747807304),(1344,1040457422434017446),(1345,8523368657784919367830),(1346,69827377872990),(1347,2150175606465360032561456713416748),(1350,69827377872958),(1357,262470492037476332793191841836),(1367,1139529467276443796),(1373,69825498669118),(1377,414377898989232148),(1384,262473514794756239832910438404),(1392,69827377856604),(1397,69825498677279),(1403,314470321470415540720478142508),(1406,307042076661112988414421516332),(1413,414377898519330836),(1417,68727664648261),(1420,12214607905),(1432,382843355278901268),(1434,46732801359908),(1447,15503720615),(1454,15503581351),(1456,1499188),(1477,563017031214342189),(1479,67625669918740),(1481,534854477731978015660810477628),(1494,572024230469492830),(1503,972895730301067411),(1509,495453140528439334),(1517,4685981958661636603974),(1525,572025877991768095),(1526,2576175541247758973850308131176501),(1540,46733271146501),(1543,544992186539229222),(1548,17614218290706688381977924330357768212),(1557,53332018757661),(1558,382843355748802580),(1560,314474553079809162984198832194),(1561,123314603042287727034376258),(1562,69826371133531),(1574,572010485097603104),(1578,436899197338517535),(1579,46731391918099),(1583,572019282063188035),(1598,1139528917520556180),(1600,68725651234869),(1603,70126220946838673564442760),(1605,1040453574143418569),(1613,3837386691975785865248),(1625,3837386693624248025165),(1626,1071983720276877513),(1627,468430992873545735),(1628,1098996520874180756),(1629,1022376496021151780),(1636,1040449725718405270),(1639,454892702778163205),(1641,572024229395554366),(1648,8560262138234951237713),(1652,7969961829224622252167),(1664,1769950940997263366),(1667,122408425186410819356295234),(1668,119688342092277903713206338),(1675,3984965149814424215629),(1684,4612231016111485501508),(1686,572025879736934462),(1698,12027664488512367419431),(1701,468430992672694351),(1716,572025879736934494),(1720,1153060609606951141),(1721,1139537164663005286),(1749,508960089374457885),(1756,118209782145156),(1761,5704802357),(1762,69827377619015),(1763,2150175606465360032561454028734468),(1766,29139205857302),(1767,53329870954518),(1768,69825498578975),(1770,972894630990553221),(1774,14227628085),(1777,69825498636355),(1779,8781695141208057897161),(1780,5839020054),(1787,8449622212787215868052),(1789,468430990793498671),(1812,1031448024021803156),(1821,6632662411320140293001569326694466),(1826,62871706577752443885592712),(1830,4685909895017532907553),(1836,72846340934460285912645768),(1845,53332152967199),(1849,67),(1856,10847153946333888954374),(1871,76473782561670205083631636),(1882,508960089911697440),(1904,161631296610313),(1906,563017027187785773),(1918,508963937866604583),(1922,1040455223679312073),(1924,69826371051551),(1929,53332622811168),(1934,1035953270835585129),(1942,3910970977696532979718),(1955,32644834507263269157642261),(1960,68725181423645),(1964,69824827506719),(1972,563017030140936269),(1973,46732801130504),(1975,1031441426146369683),(1981,8855464099249048592480),(1985,468429893160902701),(1991,69827377856572),(2006,68723436593188),(2007,572024229798355023),(2024,4612235519711716900941),(2028,4685981958661636603942),(2036,51682885550111),(2040,12839492374438441771036),(2053,37480611392548597035008028),(2056,139100905979932),(2064,141304224686176),(2072,47832312832029),(2073,10810242428942808555524),(2074,8560329705973458854023),(2080,1842008535035191302),(2085,279807698249713506401535770640),(2109,88255274419400942188396548),(2111,117108525670534),(2116,572024230469156911),(2122,141303419248764),(2123,4685981960860726591535),(2127,572025879400980509),(2129,107),(2132,307041169819187842248950194204),(2142,563003285440184340),(2160,572019281996005467),(2164,37480611392548597034950684),(2196,140754468757692),(2209,20605326116852563957543899932555493420),(2218,1139544861982875836),(2224,30226134187202777844858884),(2242,1139529467276009619),(2263,2150185501824502583400235148558340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2719862 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x282a00ec10b13b9 0x3c25284fd155e 0x3a407e803b003a 0x7c04080050002) (w 0x5ca002c00d0026 0x333c03e401f88d2 0x42241f886fd0fea 0xc094408b8a56)) (q (w 0x1fd440481ec8007 0x22c11d86d91866 0x373c3ff81410152 0x226c00f8027033a) (w 0xc0c150408b8d42 0x2aec43486fd1092 0x2560ff852b2112 0x1c043ca85a708c1))) (q (q (w 0x1f204bcccf0dfa 0x169c3f88141014a 0x212c619407d9a12 0x1e5437e875d0542) (w 0x8ec36c809700fa 0x226c0ff808b012a 0x92204bc6a1003e 0x922026c051009a)) (q (w 0x13409f8049008a 0x15a022c1070da6 0x169c77e86d9047a 0xe7402281390266) (w 0x177444c904110c6 0x1be443483f110da 0x422455d879b0052 0x3f4350889b0a56)))) (q (q (q (w 0x104125404581ea 0xc0c1ce807b0f22 0x4104431886b0126 0xfc443680291092) (w 0x3b407a80fd10d2 0x1b5c36c8455186a 0x11412082450476 0x1a840ff889b012e)) (q (w 0x241464588fa8053 0x1b542ed84bf003a 0x157c040857f0856 0x19a468b86d48083) (w 0x1040db80d8808b 0x4c1508ccf0546 0x74645805e8083 0x10407480fd0076))) (q (q (w 0x1d743cd855f008a 0x20437e86f90df6 0x1a840148251018e 0x34009800503fe) (w 0x4e04d8198800b 0x20400d808f1419 0x14009403b80d2 0x4e2e88a7e800b)) (q (w 0x1a5c04840419332 0x265c5a780770926 0x263c1d582f70082 0x17403a89931332) (w 0x31f44c840418332 0x264c02080e901fa 0x82020c98f1346 0x59c27783e5095a))))) (q (q (q (q (w 0x1d242808f0508e2 0x265a022c3ab05ee 0x265402080290026 0x264c02e898f008a) (w 0x66400680051332 0x7347b783fa800b 0x2664056897c8027 0x1e3400680299436)) (q (w 0xe446e40418332 0xf5c4c74039931e 0x25da028ccc9009b 0x73a02bc993015a) (w 0x32e44b98039007e 0x65c09d80e918fa 0x14408c8dcf03d2 0x3400c872f00ae))) (q (q (w 0x1402081990f1a 0x458201cc1250636 0x2c2c2d980f10056 0x21c2a18c2b0152) (w 0x382015c0fd033a 0x1d7c168853f19a6 0x2014805809101e2 0x29462680fb11b6)) (q (w 0xfe07e813b0282 0xacc1508e4d1585 0x25ea028c0fd2016 0x13042498367030a) (w 0x158c2d2869701c2 0x19c062879719a6 0xfc02882850ebe 0x584418403f81fa)))) (q (q (q (w 0x65c098813b0282 0x23e201fc0fd007e 0x1e34028c8f7015a 0x3ec6e3405f8332) (w 0x9c0a080a50d4e 0x17c0cb8aeb18ae 0x15c01883ab007e 0x12cc0f9878d00da)) (q (w 0x664015801901fa 0x340208039024a 0x42541c4402b800a 0x121c022826d04fa) (w 0xeac27f8501001e 0x20401481f3009a 0x640cc878d0056 0x6640588005001a))) (q (q (w 0x4ec0748c7c800b 0xe60dc86dc8057 0x502002d0a30009 0xfe0cb8eb5074e) (w 0x24644f080fd120a 0x294c00689d11ce6 0x35cc50181990d9a 0x39cc00280291332)) (q (w 0x286c00681990036 0x24646dc89b28053 0xac0cb88cd1baa 0x332427e81191b9e) (w 0x25d2020c1990d9a 0x9c5434057884a 0x69447b82cf15d6 0x2d7434b8975084e)))))) (q (q (q (q (q (w 0x32d421286c30952 0x17e1d585d11502 0x17c536814f1365 0x1864739804d0082) (w 0x1060cc86cd0036 0x29441d58425130d 0x664366804113ae 0xac0cb81e88083)) (q (w 0x25d2015ccc90232 0x201202fc991015a 0x150c07d8aeb01e2 0x6746e78141008e) (w 0x1bf4062406781ea 0x1a5c3ca879b004e 0x44a447b8de70ae2 0x6c05687cb2022))) (q (q (w 0xe2013c0190332 0x124c11687190e16 0x9c46b8b4f14fe 0xac02f806701fa) (w 0x640cc801b1ce6 0x10402681250756 0x3473980050c32 0x15c4ef402b8052)) (q (w 0x2734183898e8073 0xf8202bc9d70083 0x13f44bc8f7b177e 0x1a61d5801b001e) (w 0x71425f854d2065 0x201449980d701e2 0x4ec0a0804701f6 0x16c4d9406d81fa)))) (q (q (q (w 0x1f341a1407794da 0x1b0c2128a7f12f2 0x3f403b85d1196a 0x1b343138069003a) (w 0x15c1d581990036 0xaa413e804480d3 0x1864034801909fe 0x2a0a034c0570756)) (q (w 0x1bc24b8f6b0232 0x3f41ad8c87097e 0x3c1400e831108e2 0x1a45058501001e) (w 0xac02b83ab0c32 0x3473980050052 0x26c4d24005a146 0x9340cc80050036))) (q (q (w 0x174481a8012800b 0xa60a780428027 0x52c002402b9346 0xbdc00940058332) (w 0x27c83f82308027 0x15e006804c8087 0x1bc1038b1912f1 0x13f4007813b027a)) (q (w 0x13f44f18cc90232 0x16c4cb4069894a 0x30b41ad82a712f6 0x6f40df803900ce) (w 0x9a02dc2f9054a 0xbdc4b68975074e 0x15c40cb8f130282 0x1a5c062879a804f))))) (q (q (q (q (w 0x9c0c28493013a 0x65c2b8813b0232 0xbdc0fe81f903d2 0x39cc06683ab00b6) (w 0x11c424a402789aa 0x235478287cd0352 0x265203bc97912da 0x9c03b814f008a)) (q (w 0xeac26a8e7300b6 0x32ec18b4027819a 0x25d4313866b037e 0x9c07e805f0072) (w 0x3341d582f70036 0x33402b80690332 0x1354058800d000a 0x932002c1250332))) (q (q (w 0x6640028155002a 0x160cc80050056 0x265a00ac47f0239 0x3512013c97b015a) (w 0x2f6c7ec8f131c76 0x23ec0cb8571021a 0x209c4ec8973015a 0x269c4c780310036)) (q (w 0x6642fc89cb13a6 0x22c8a190968057 0xdc03a815901aa 0x3d40ce8dab0ffe) (w 0x2352018c1990c42 0x25c04c405782ee 0x3a4674803712f6 0x15c55789190fd6)))) (q (q (q (w 0x66431086990062 0x1cbc01584fd094a 0x16e00680052146 0x2bac17f854710d9) (w 0x1184028819d0ffe 0x1874851819d1936 0x6400580270b9a 0x3742034c1990036)) (q (w 0x8402881df19c2 0x1a402b91851baa 0x6c02d801903ea 0x1401584fd0332) (w 0x188462f4021801a 0x844b7898b015a 0x66400d8005001a 0x15e0ab81768043))) (q (q (w 0x33a402b87eb11dd 0x13f4397802101ba 0x34002802b094a 0x262010c1990036) (w 0x1a640cc8621006e 0x37ec1fe839e80af 0x117c22a80951c76 0x188401b805702b2)) (q (w 0x16e85180310332 0x374408690e112a9 0x23f40cb8aeb0ae2 0x34018805b01fa) (w 0xc685180051bba 0xf4a02dc01b00a1 0x315451b8c9b0a7e 0x40c02d819715d6))))))) (q (q (q (q (q (q (w 0x7dc0138f1d0b9a 0x6c2fc80ad2022 0x3a7a02dc0190332 0x1cb40da871901fa) (w 0x1e241788c0880d3 0x12f4206853315a2 0x1bf43818faf097e 0x19ec0da871900d2)) (q (w 0x640cc80270e5a 0x218400b406981fa 0x14fc30a882f1056 0x428c6268c9b10fe) (w 0x65c02840758b9a 0x1d403440778036 0x1a607e90a30332 0xa840da82f122a9))) (q (q (w 0x1d3c1b9872d0cf6 0x3ec02380690c3a 0x16c03b8a370282 0x17c0fa80fd00ce) (w 0xac2fc80310032 0x846ee801b001a 0xae8518199000a 0x2b407e803f005d)) (q (w 0xac02e80dd13da 0x6c0108ddd2146 0x6e1268199001a 0x13541d0802907a9) (w 0x13fa00dc1990036 0x1e6a010c041001e 0x29a479680c7033e 0x87c57b806d1796)))) (q (q (q (w 0x3c4150853b0a9a 0x13c40282871266 0x50407d80a51b9a 0x41ec59a402981fa) (w 0x76a015c0fd06e6 0x15fc5e5879b018e 0x218401580170d46 0x17dc3ee881d1052)) (q (w 0x29407d802918ae 0xa60cc80fd0282 0xdc03084072095 0x2bf2017c0fd0d32) (w 0x1be43ae8d4b080e 0x3541288159212e 0xbe07e8037005e 0x42ed8239212d))) (q (q (w 0x16459a802f1796 0x66c0288699006e 0x1e3401482050322 0x7407e804f09aa) (w 0x35c2000c1990042 0x1cb433d81b50e32 0x6401390210053 0x66430c861d0c42)) (q (w 0xe0c06b836c8063 0x205c40e87d910b6 0x1e6a015c0fd0056 0xea421790e9018e) (w 0x136c854875f15ee 0x12fc6598705037e 0x35c49980f10542 0xde2e680fd050e))))) (q (q (q (q (w 0x1a8c7f8857f0b35 0x20a44418861002e 0x20142fb87df0fba 0x29407d802b006e) (w 0x66407e813b0282 0x352c2058c18802f 0x56484b879b0df2 0x15c06a80c704a2)) (q (w 0x1e340cc80510d32 0x7d4014403789aa 0x10400c80272042 0xbc5c740278332) (w 0x9c02b81ff04a2 0x9e3c6803101fa 0x3f41fe8377181d 0x122c46040298332))) (q (q (w 0xb3c10481c30dea 0x3e0c04882290d2e 0x6481081f5235e 0xbe2e6804100ae) (w 0xbc35280c700a9 0x65401381030052 0xc40008017006e 0x7407e84d50f1a)) (q (w 0x42a000d0a30042 0x1d4c04083a10012 0x46e1801c8013 0x60cc80090042) (w 0x1354000803b00b9 0xe7a000c1990012 0x21940898e810d46 0x263f28823106a)))) (q (q (q (w 0xff409e8049181d 0xaa004c009196e 0x4ec0a080fb008e 0x6c000401781fa) (w 0x6092800d000a 0x2aec164839915c1 0xa002ca8d1472 0x1f4052813b1006)) (q (w 0x2a1400f85a71a12 0xacc350860b1fa2 0xd142108757000a 0xc3454d4003a146) (w 0x2848518b8b02d2 0xd40cb8131021a 0x43ab8e7303d2 0x6e2108336800b))) (q (q (w 0x160cc80050161 0x9ec04480151c89 0x4600889ec802b 0x340f490a30749) (w 0x4102002c0050002 0xfc4236834500e2 0x15146b480a3010a 0x15c46e88131061a)) (q (w 0x23ec00ec19715d6 0x1d5c7d790a3134e 0x188462f8002803f 0xc6400440038332) (w 0x17e448187b30b9a 0xc00c800b2146 0x1d5c0cc83450842 0x340008005003e)))))) (q (q (q (q (q (w 0x169c029804a8013 0x3eb415981591bf6 0x199c40e87df038a 0x3f446188d071a12) (w 0x34b45d68b8b18be 0x1d5c0cc86210d32 0xfc4338877c8043 0xacc41b826f1576)) (q (w 0x25ec2e683190226 0x6647d785f91e3a 0x151403940278eae 0x25ec04180271902) (w 0x64005814d12de 0x2407c80ed0042 0x7c3ab8faf2146 0x12cc0068001000a))) (q (q (w 0x26d47968c0e8013 0x1e051834d000e 0x265c332827d0de1 0x1c17d80831f1e) (w 0x6434b81f50016 0x15146b48a85089e 0x15c46e88131061a 0x240cb8aeb00d6)) (q (w 0x1d5c0cc8faf2146 0x340008005003e 0x126c58982ae800f 0x54c0ae808d0982) (w 0xc47e90bd0a82 0x3ebc006807f068a 0x1c6ee80010eae 0x1c6ee801d000a)))) (q (q (q (w 0x1485187571f5e 0x664058800d0002 0x5bc29a8a628007 0x3e482087df07e2) (w 0x136451c8f690036 0x18c34a8569074a 0x1d5c2198de31f5e 0x296c01140078b42)) (q (w 0x2134192818a8013 0x16c43f68d010166 0x1f3c09d839b09b2 0x15ac1018201027e) (w 0x4840cb878b1cd6 0xc00381e9074a 0xe0068001000a 0x263a002cbed0331))) (q (q (w 0xb449640078466 0x1c4e6401b9322 0x7e333909e803b 0x3c4f083ab0071) (w 0x1c2c3f54021849a 0x7940c2874b0c1e 0x27cc470897705ee 0x83a011c505001e)) (q (w 0x27844ed897505ee 0x7c61886970046 0x66401086670c4e 0x22400a80da803f) (w 0x235445a82f71e0a 0x142c0a7850112fa 0x541178992802b 0x1400b818f032a))))) (q (q (q (q (w 0x13fc026801f1ea2 0x7a400180010d9a 0x264a002c00d1ce6 0x25d200ac999008a) (w 0x235200bc977001e 0x25f400b8f51014e 0x121c00a802d04fa 0x6402684ff03ea)) (q (w 0x40cc800d000a 0xdd45d640058006 0x34b47e88b8b0cba 0x66436686990c42) (w 0x1c0cc40158eae 0x264c0078990800f 0x712007c017005a 0xd6c1c58b31181e))) (q (q (w 0x3ec7708e5907ca 0x3f424381f500de 0x206c41280250332 0x1ac28084211062) (w 0x3c07e8079049a 0x5400c84ff000e 0x40cc800d000a 0x66405881e90006)) (q (w 0x7bc5004005a146 0x25ea003ca0312f2 0x265a007c92d1bee 0x3c0a7899903de) (w 0x3a4694803d000e 0xe6c1fe8b130d52 0x371445185f71536 0x1a5c7728837106a)))) (q (q (q (w 0xc8432d8fe90012 0xd3c37f84a1063e 0x15f47848703092e 0x13543ab8f5917d6) (w 0x1e0cc85750242 0x262446a81a90469 0x664008814f001f 0x2e4c1ad8f46802b)) (q (w 0x5e33380e90996 0x1224032855f0429 0x265c00b813b0e76 0x235c17b801314da) (w 0x141400a899912da 0x13fc02683a10022 0x265a009c6cd0332 0x141407480171c52))) (q (q (w 0x1364004822a802f 0x65439d80650abe 0x235c00b813b027a 0x37a4818804d002a) (w 0xe8400881210c42 0x48400984ff0332 0x3a004c0072062 0x10c46b400f805a)) (q (w 0x3c4cc89a512da 0x135427f83a10036 0x460cc801d0032 0x94c2c583710615) (w 0x3c4d283ff113e 0x6c24385050016 0x7400c84d50742 0x7d400885f909fe)))))))) (q (w 0x2400c8199003a 0x7a40029031000e 0xc000876f001a 0x2d82001c0330003) (w 0xc4b640018002 0x2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h110 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2719862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1052 21),Z4133,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u101 Z1898 101),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z177,Z3742,Z177,Z177⟩,Z1228,Z2051,Z2793⟩,⟨⟨Z478,(R Z3972 u79 79),Z478,Z478⟩,(R Z1521 u32 32),Z2254,(R u57 Z2927 57)⟩,⟨⟨Z733,(R Z4060 u27 27),Z733,Z733⟩,Z1758,Z2403,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1083 21),Z4155,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1938 101),Z2652⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2080 57),Z2815⟩,⟨⟨(R u12 Z519 12),Z3998,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1573,(R u37 Z2287 37),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z795 12),(R Z4076 u32 32),(R u12 Z795 12),(R u12 Z795 12)⟩,Z1788,Z2435,Z3247⟩⟩,⟨⟨⟨Z87,Z3550,Z87,Z87⟩,(R u21 Z1140 21),(R u101 Z1988 101),Z2683⟩,⟨⟨(R Z376 u136 136),Z3909,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u92 Z1431 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2852⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z4024 u20 20),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R u92 Z1645 92),Z2341,(R u121 Z3029 121)⟩,⟨⟨Z903,Z4099,Z903,Z903⟩,Z1825,(R Z2483 u110 110),Z3300⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2026,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3951,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1478 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2890⟩,⟨⟨Z690,Z4041,Z690,Z690⟩,Z1726,Z2383,(R u121 Z3132 121)⟩,⟨⟨Z969,Z4117,Z969,Z969⟩,Z1867,(R (R Z2565 u58 58) u178 178),Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3430,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1061 85),Z4137,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1907 37),Z2632⟩,⟨⟨Z186,Z3752,Z186,Z186⟩,(R u121 Z1265 121),Z2055,Z2797⟩,⟨⟨Z495,(R Z3978 u79 79),Z495,Z495⟩,Z1533,Z2263,(R u121 Z2931 121)⟩,⟨⟨(R Z746 u143 143),(R Z4064 u27 27),(R Z746 u143 143),(R Z746 u143 143)⟩,Z1763,Z2409,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1106 85),Z4163,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1959 37),Z2659⟩,⟨⟨(R Z324 u5 5),Z3868,(R Z324 u5 5),(R Z324 u5 5)⟩,(R u92 Z1328 92),(R u121 Z2100 121),Z2829⟩,⟨⟨(R Z538 u27 27),Z4008,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1583,(R u101 Z2316 101),(R u121 Z2974 121)⟩,⟨⟨Z819,Z4081,Z819,Z819⟩,Z1798,Z2450,Z3259⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3603,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1154 u151 151),(R u101 Z1999 101),Z2688⟩,⟨⟨Z403,Z3916,Z403,Z403⟩,(R u92 (R Z1444 u76 76) 92),(R Z2164 u110 110),Z2856⟩,⟨⟨(R Z643 u5 5),(R Z4028 u20 20),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1656,Z2345,(R u121 Z3039 121)⟩,⟨⟨Z922,Z4103,Z922,Z922⟩,(R (R Z1843 u44 44) u164 164),(R Z2487 u110 110),Z3304⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,Z2031,Z2765⟩,⟨⟨Z459,Z3957,Z459,Z459⟩,(R u85 Z1488 85),Z2211,Z2901⟩,⟨⟨Z700,Z4048,Z700,Z700⟩,Z1732,Z2388,(R u121 Z3144 121)⟩,⟨⟨Z980,Z4121,Z980,Z980⟩,(R u37 Z1873 37),Z2579,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1066 85),Z4144,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1912 37),Z2643⟩,⟨⟨(R Z193 u76 76),Z3765,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u121 Z1277 121),Z2060,Z2802⟩,⟨⟨(R Z506 u76 76),(R Z3982 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1541,(R Z2273 u76 76),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z778 12),(R Z4068 u32 32),(R u12 Z778 12),(R u12 Z778 12)⟩,Z1772,Z2416,Z3227⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1111 85),Z4167,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1970 37),Z2675⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3900 u20 20),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 Z1373 92),Z2112,Z2838⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4016,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1592,(R Z2325 u110 110),(R u121 Z2979 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4085,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1808,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3263⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3611,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),Z2016,Z2698⟩,⟨⟨(R u1 Z415 1),(R Z3943 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1449 21),(R Z2168 u110 110),Z2863⟩,⟨⟨Z663,(R Z4032 u20 20),Z663,Z663⟩,(R u37 (R u1 Z1678 1) 37),Z2349,Z3052⟩,⟨⟨Z929,Z4107,Z929,Z929⟩,Z1849,(R u121 Z2516 121),Z3310⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3668,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1219,Z2042,Z2770⟩,⟨⟨Z469,(R Z3962 u79 79),Z469,Z469⟩,Z1500,Z2218,Z2908⟩,⟨⟨(R Z720 u110 110),(R Z4052 u27 27),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1749,Z2392,Z3166⟩,⟨⟨(R u92 Z1017 92),Z4125,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u37 (R Z1888 u5 5) 37),Z2590,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1077 21),Z4150,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1932 101),Z2647⟩,⟨⟨Z284,Z3816,Z284,Z284⟩,Z1293,(R u57 Z2067 57),Z2811⟩,⟨⟨Z512,(R Z3987 u32 32),Z512,Z512⟩,Z1546,(R u37 Z2278 37),(R u121 Z2939 121)⟩,⟨⟨Z786,(R Z4072 u32 32),Z786,Z786⟩,Z1782,(R Z2431 u79 79),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R Z1983 u167 167),Z2679⟩,⟨⟨Z370,Z3905,Z370,Z370⟩,(R u92 Z1422 92),Z2135,Z2842⟩,⟨⟨(R u12 Z576 12),(R Z4020 u20 20),(R u12 Z576 12),(R u12 Z576 12)⟩,(R Z1605 u79 79),Z2335,Z2998⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4090,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1817,Z2471,Z3294⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),Z2021,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z429 u137 137),Z3947,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1461 21),Z2188,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z674,Z4037,Z674,Z674⟩,(R u101 (R u65 Z1704 65) 101),Z2353,(R u57 Z3111 57)⟩,⟨⟨Z936,Z4113,Z936,Z936⟩,Z1858,Z2551,Z3317⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3696,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1223,Z2046,Z2778⟩,⟨⟨(R u12 Z473 12),(R (R Z3966 u32 32) u79 79),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1517,Z2222,(R u57 Z2923 57)⟩,⟨⟨Z727,(R Z4056 u27 27),Z727,Z727⟩,Z1753,Z2399,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u21 Z1044 21),Z4129,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1892 101),Z2594,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1057 21),Z4134,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u101 (R Z1904 u69 69) 101),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z179,Z3745,Z179,Z179⟩,Z1235,Z2052,Z2794⟩,⟨⟨Z479,(R Z3973 u79 79),Z479,Z479⟩,(R Z1524 u32 32),Z2255,(R u57 Z2928 57)⟩,⟨⟨Z734,(R Z4061 u27 27),Z734,Z734⟩,Z1759,Z2404,Z3206⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1085 21),Z4158,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1941 101),Z2653⟩,⟨⟨(R Z297 u69 69),Z3825,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2086,Z2823⟩,⟨⟨(R u12 Z521 12),Z4000,(R u12 Z521 12),(R u12 Z521 12)⟩,(R (R Z1574 u27 27) u32 32),(R u37 Z2291 37),(R u121 Z2944 121)⟩,⟨⟨(R Z801 u32 32),(R Z4077 u32 32),(R Z801 u32 32),(R Z801 u32 32)⟩,Z1791,Z2437,Z3252⟩⟩,⟨⟨⟨Z88,Z3551,Z88,Z88⟩,(R u21 Z1142 21),(R u101 Z1995 101),Z2685⟩,⟨⟨Z400,Z3911,Z400,Z400⟩,(R u92 Z1438 92),Z2147,Z2853⟩,⟨⟨Z618,(R Z4025 u20 20),Z618,Z618⟩,Z1646,Z2342,(R u121 Z3036 121)⟩,⟨⟨(R Z904 u20 20),Z4100,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1831,(R Z2484 u110 110),Z3301⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,Z2028,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1481 85),Z2201,Z2895⟩,⟨⟨(R Z693 u142 142),Z4042,(R Z693 u142 142),(R Z693 u142 142)⟩,Z1727,Z2385,(R u121 Z3137 121)⟩,⟨⟨Z971,Z4118,Z971,Z971⟩,Z1868,(R (R Z2567 u58 58) u178 178),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1062 85),Z4139,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1908 37),Z2639⟩,⟨⟨(R Z188 u76 76),Z3755,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1268 121),Z2056,Z2798⟩,⟨⟨Z503,(R Z3979 u79 79),Z503,Z503⟩,Z1536,Z2266,(R u121 Z2932 121)⟩,⟨⟨(R Z749 u143 143),(R Z4065 u32 32),(R Z749 u143 143),(R Z749 u143 143)⟩,Z1765,Z2411,(R Z3210 u110 110)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1107 85),Z4164,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1960 37),Z2661⟩,⟨⟨Z333,Z3896,Z333,Z333⟩,Z1331,(R u121 Z2102 121),Z2830⟩,⟨⟨Z554,Z4010,Z554,Z554⟩,Z1584,(R u101 Z2317 101),(R u121 Z2975 121)⟩,⟨⟨Z823,Z4082,Z823,Z823⟩,Z1799,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3260⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3604,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u101 Z2000 101),Z2689⟩,⟨⟨Z404,Z3917,Z404,Z404⟩,(R u92 (R Z1445 u76 76) 92),(R Z2165 u110 110),Z2858⟩,⟨⟨Z650,(R Z4029 u20 20),Z650,Z650⟩,(R u37 (R u1 Z1666 1) 37),Z2346,(R u121 Z3040 121)⟩,⟨⟨Z924,Z4104,Z924,Z924⟩,(R (R Z1844 u44 44) u164 164),Z2488,Z3305⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,Z2033,Z2766⟩,⟨⟨(R u12 Z460 12),Z3958,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1490 85),Z2214,Z2903⟩,⟨⟨Z709,Z4049,Z709,Z709⟩,Z1734,Z2389,(R u121 Z3150 121)⟩,⟨⟨Z982,Z4122,Z982,Z982⟩,(R u37 Z1875 37),Z2586,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1069 85),Z4146,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1913 37),Z2644⟩,⟨⟨(R Z268 u5 5),Z3774,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u121 Z1280 121),Z2062,Z2803⟩,⟨⟨(R Z508 u76 76),Z3984,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1542,(R Z2274 u76 76),(R u121 Z2936 121)⟩,⟨⟨Z781,(R Z4069 u32 32),Z781,Z781⟩,Z1773,Z2420,Z3231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z2676⟩,⟨⟨Z360,Z3901,Z360,Z360⟩,(R u92 Z1375 92),Z2117,Z2839⟩,⟨⟨(R u12 Z566 12),(R Z4017 u20 20),(R u12 Z566 12),(R u12 Z566 12)⟩,Z1597,Z2330,(R u121 Z2980 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4086,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1811,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3291⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3612,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),Z2017,Z2699⟩,⟨⟨(R u1 Z417 1),Z3944,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1452 21),(R Z2169 u110 110),Z2875⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z4033 u20 20),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2350,Z3099⟩,⟨⟨Z930,Z4108,Z930,Z930⟩,Z1850,Z2537,Z3312⟩⟩,⟨⟨⟨Z148,Z3670,Z148,Z148⟩,Z1220,Z2043,Z2771⟩,⟨⟨(R u12 Z470 12),(R (R Z3963 u20 20) u79 79),(R u12 Z470 12),(R u12 Z470 12)⟩,Z1506,Z2219,Z2909⟩,⟨⟨(R Z721 u110 110),(R Z4053 u27 27),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1750,Z2394,Z3168⟩,⟨⟨(R u92 Z1023 92),Z4126,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u101 Z1889 101),Z2591,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1078 21),Z4152,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1934 101),Z2648⟩,⟨⟨Z287,Z3817,Z287,Z287⟩,Z1296,(R u57 Z2070 57),Z2812⟩,⟨⟨(R u12 Z513 12),(R Z3988 u32 32),(R u12 Z513 12),(R u12 Z513 12)⟩,Z1547,(R u37 Z2281 37),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z788 12),(R Z4073 u32 32),(R u12 Z788 12),(R u12 Z788 12)⟩,Z1785,(R Z2432 u79 79),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),(R u101 Z1985 101),Z2680⟩,⟨⟨Z372,Z3906,Z372,Z372⟩,(R u92 Z1425 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2849⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z4021 u20 20),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,(R u92 Z1638 92),Z2336,(R u121 Z3026 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4095,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1818,Z2478,Z3296⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),Z2022,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3948,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1462 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z684,Z4038,Z684,Z684⟩,Z1712,Z2354,(R u57 Z3112 57)⟩,⟨⟨(R (R Z957 u20 20) u27 27),Z4114,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,Z1859,Z2560,Z3318⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3697,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1225,Z2048,Z2790⟩,⟨⟨(R u12 Z474 12),(R Z3969 u79 79),(R u12 Z474 12),(R u12 Z474 12)⟩,Z1518,Z2250,(R u57 Z2924 57)⟩,⟨⟨Z730,(R Z4057 u27 27),Z730,Z730⟩,Z1754,Z2400,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u21 Z1046 21),Z4130,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z1894 101),Z2600,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4135,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1905,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z180,Z3746,Z180,Z180⟩,(R u57 Z1242 57),Z2053,Z2795⟩,⟨⟨Z484,(R Z3974 u79 79),Z484,Z484⟩,Z1529,Z2260,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z743,(R Z4062 u27 27),Z743,Z743⟩,Z1760,Z2406,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1103 85),Z4160,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R Z1957 u110 110),Z2655⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2093 121),Z2824⟩,⟨⟨Z525,Z4002,Z525,Z525⟩,(R (R Z1575 u27 27) u32 32),(R u37 Z2294 37),(R u121 Z2945 121)⟩,⟨⟨Z817,(R Z4078 u32 32),Z817,Z817⟩,Z1796,Z2439,Z3257⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1143 21),(R u101 Z1996 101),Z2686⟩,⟨⟨Z401,Z3913,Z401,Z401⟩,(R u92 (R Z1441 u76 76) 92),Z2158,Z2854⟩,⟨⟨(R Z640 u5 5),(R Z4026 u20 20),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u92 Z1649 92),Z2343,(R u121 Z3037 121)⟩,⟨⟨(R Z906 u20 20),Z4101,(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R Z1839 u44 44) u164 164),(R Z2485 u110 110),Z3302⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1203 u20 20) u32 32),Z2029,Z2753⟩,⟨⟨(R u65 Z449 65),Z3953,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1482 85),Z2203,Z2897⟩,⟨⟨(R Z696 u142 142),Z4043,(R Z696 u142 142),(R Z696 u142 142)⟩,Z1728,Z2386,(R u121 Z3138 121)⟩,⟨⟨Z972,Z4119,Z972,Z972⟩,Z1869,Z2574,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1064 85),Z4140,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1910 37),Z2641⟩,⟨⟨(R Z191 u76 76),Z3756,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u121 Z1271 121),Z2057,Z2800⟩,⟨⟨Z504,(R Z3980 u79 79),Z504,Z504⟩,Z1539,Z2270,(R u121 Z2933 121)⟩,⟨⟨(R Z750 u143 143),(R Z4066 u32 32),(R Z750 u143 143),(R Z750 u143 143)⟩,Z1770,Z2413,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1108 85),Z4165,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1961 37),Z2664⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z3897 u79 79),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u92 Z1368 92),(R u121 Z2106 121),Z2832⟩,⟨⟨Z558,Z4012,Z558,Z558⟩,Z1586,(R u101 Z2320 101),(R u121 Z2977 121)⟩,⟨⟨(R (R Z824 u76 76) u79 79),Z4083,(R (R Z824 u76 76) u79 79),(R (R Z824 u76 76) u79 79)⟩,Z1800,(R (R Z2457 u44 44) u176 176),Z3261⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3608,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1157 85),Z2009,Z2692⟩,⟨⟨Z405,(R Z3940 u79 79),Z405,Z405⟩,(R u92 (R Z1446 u76 76) 92),(R Z2166 u110 110),Z2859⟩,⟨⟨Z651,(R Z4030 u20 20),Z651,Z651⟩,(R u37 (R u1 Z1672 1) 37),Z2347,(R u121 Z3041 121)⟩,⟨⟨Z925,Z4105,Z925,Z925⟩,Z1845,(R u57 Z2490 57),Z3306⟩⟩,⟨⟨⟨Z139,Z3665,Z139,Z139⟩,Z1216,Z2034,Z2767⟩,⟨⟨(R u12 Z462 12),Z3959,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u85 Z1493 85),Z2215,Z2906⟩,⟨⟨Z718,(R (R Z4050 u27 27) u32 32),Z718,Z718⟩,Z1735,Z2390,Z3155⟩,⟨⟨Z983,Z4123,Z983,Z983⟩,(R u37 Z1878 37),Z2588,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3473,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4147,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1914 37),Z2645⟩,⟨⟨(R Z270 u5 5),Z3810,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1282,Z2063,Z2804⟩,⟨⟨(R Z509 u76 76),(R Z3985 u27 27),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1544,(R Z2275 u76 76),(R u121 Z2937 121)⟩,⟨⟨(R u12 Z782 12),(R Z4070 u32 32),(R u12 Z782 12),(R u12 Z782 12)⟩,Z1774,Z2425,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u37 Z1972 37),Z2677⟩,⟨⟨Z365,(R Z3902 u27 27),Z365,Z365⟩,Z1393,Z2124,Z2840⟩,⟨⟨(R u12 Z567 12),(R (R Z4018 u20 20) u27 27),(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1600 u79 79),Z2332,(R u121 Z2981 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4087,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1813,Z2466,Z3292⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),Z2019,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z420 1),(R Z3945 u27 27),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1455 21),Z2170,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4034 u27 27),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2351,Z3105⟩,⟨⟨Z931,Z4110,Z931,Z931⟩,Z1851,Z2541,Z3315⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3689,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1221,Z2044,Z2776⟩,⟨⟨(R u12 Z471 12),(R Z3964 u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1507,Z2220,Z2910⟩,⟨⟨(R Z722 u110 110),(R Z4054 u27 27),(R Z722 u110 110),(R Z722 u110 110)⟩,Z1751,Z2395,Z3178⟩,⟨⟨(R u92 Z1029 92),Z4127,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u101 Z1890 101),Z2592,Z3359⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1080 21),Z4153,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1935 101),Z2649⟩,⟨⟨Z288,Z3820,Z288,Z288⟩,Z1305,(R u57 Z2074 57),Z2813⟩,⟨⟨(R u12 Z516 12),Z3992,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1553,(R u37 Z2284 37),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z790 12),(R Z4074 u32 32),(R u12 Z790 12),(R u12 Z790 12)⟩,Z1786,(R Z2433 u79 79),Z3245⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1132 21),(R u101 Z1986 101),Z2681⟩,⟨⟨Z373,Z3907,Z373,Z373⟩,(R u92 Z1427 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2850⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z4022 u20 20),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R u92 Z1643 92),Z2339,(R u121 Z3027 121)⟩,⟨⟨Z883,Z4096,Z883,Z883⟩,Z1819,Z2479,Z3298⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2023,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3949,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1470 u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2887⟩,⟨⟨Z685,Z4039,Z685,Z685⟩,Z1723,Z2355,(R u57 Z3117 57)⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z4115,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,Z1865,(R (R Z2562 u58 58) u178 178),Z3319⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3701,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1226,Z2049,Z2791⟩,⟨⟨(R u12 Z475 12),(R Z3970 u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1519,Z2251,(R u57 Z2925 57)⟩,⟨⟨Z731,(R Z4058 u27 27),Z731,Z731⟩,Z1755,Z2401,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u21 Z1048 21),Z4131,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u101 Z1895 101),Z2606,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3428,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1060 85),Z4136,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1906 37),Z2626⟩,⟨⟨Z183,Z3749,Z183,Z183⟩,(R u57 Z1245 57),Z2054,Z2796⟩,⟨⟨Z492,(R Z3977 u79 79),Z492,Z492⟩,Z1530,Z2261,(R u121 Z2930 121)⟩,⟨⟨(R Z745 u143 143),(R Z4063 u27 27),(R Z745 u143 143),(R Z745 u143 143)⟩,Z1761,Z2408,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1104 85),Z4161,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1958,Z2658⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,(R u92 Z1317 92),(R u121 Z2096 121),Z2826⟩,⟨⟨Z530,Z4004,Z530,Z530⟩,Z1580,(R Z2299 u173 173),(R u121 Z2973 121)⟩,⟨⟨Z818,Z4079,Z818,Z818⟩,Z1797,Z2444,Z3258⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),(R u101 Z1998 101),Z2687⟩,⟨⟨Z402,Z3914,Z402,Z402⟩,(R u92 (R Z1443 u76 76) 92),Z2159,Z2855⟩,⟨⟨(R Z642 u5 5),(R Z4027 u20 20),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1651 92),Z2344,(R u121 Z3038 121)⟩,⟨⟨Z921,Z4102,Z921,Z921⟩,(R (R Z1842 u44 44) u164 164),Z2486,Z3303⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,Z2030,Z2764⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,(R u85 Z1487 85),Z2205,Z2899⟩,⟨⟨Z698,Z4046,Z698,Z698⟩,Z1729,Z2387,(R u121 Z3143 121)⟩,⟨⟨Z979,Z4120,Z979,Z979⟩,Z1870,Z2578,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1065 85),Z4141,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1911 37),Z2642⟩,⟨⟨(R Z192 u76 76),Z3757,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u121 Z1274 121),Z2059,Z2801⟩,⟨⟨Z505,(R Z3981 u20 20),Z505,Z505⟩,Z1540,(R Z2271 u76 76),(R u121 Z2934 121)⟩,⟨⟨Z777,(R Z4067 u32 32),Z777,Z777⟩,Z1771,Z2414,Z3226⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1109 85),Z4166,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1969 37),Z2674⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3899,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u92 Z1372 92),(R u121 Z2109 121),Z2837⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4014,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1588,(R u101 Z2322 101),(R u121 Z2978 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4084,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1801,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3262⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3610,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1158 85),Z2011,Z2695⟩,⟨⟨Z406,Z3942,Z406,Z406⟩,Z1447,Z2167,Z2862⟩,⟨⟨Z654,(R Z4031 u20 20),Z654,Z654⟩,(R u37 (R u1 Z1677 1) 37),Z2348,Z3050⟩,⟨⟨Z927,Z4106,Z927,Z927⟩,Z1846,Z2511,Z3309⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,Z1217,Z2035,Z2768⟩,⟨⟨(R u12 Z463 12),Z3960,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1496,Z2217,Z2907⟩,⟨⟨(R Z719 u110 110),(R Z4051 u27 27),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1737,Z2391,Z3158⟩,⟨⟨Z985,Z4124,Z985,Z985⟩,(R u37 Z1879 37),Z2589,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z4148,Z1076,Z1076⟩,(R Z1931 u166 166),Z2646⟩,⟨⟨(R Z272 u5 5),Z3813,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1288,Z2064,Z2806⟩,⟨⟨(R Z511 u76 76),(R Z3986 u27 27),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1545,Z2276,(R u121 Z2938 121)⟩,⟨⟨(R u12 Z784 12),(R Z4071 u32 32),(R u12 Z784 12),(R u12 Z784 12)⟩,Z1775,(R Z2430 u79 79),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u37 Z1974 37),Z2678⟩,⟨⟨Z366,(R Z3903 u32 32),Z366,Z366⟩,(R u92 Z1421 92),Z2126,Z2841⟩,⟨⟨(R u12 Z570 12),(R (R Z4019 u20 20) u32 32),(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1603 u79 79),Z2333,(R u121 Z2982 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4089,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1814,Z2468,Z3293⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3632,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1168 85),Z2020,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z421 1),(R Z3946 u32 32),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1458 21),Z2181,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z671,(R Z4035 u32 32),Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),Z2352,(R u57 Z3106 57)⟩,⟨⟨Z934,Z4112,Z934,Z934⟩,Z1857,Z2548,Z3316⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3694,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1222,Z2045,Z2777⟩,⟨⟨(R u12 Z472 12),(R (R Z3965 u27 27) u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,Z1510,Z2221,Z2911⟩,⟨⟨(R Z723 u110 110),(R Z4055 u27 27),(R Z723 u110 110),(R Z723 u110 110)⟩,Z1752,Z2398,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z1038,Z4128,Z1038,Z1038⟩,(R u101 Z1891 101),Z2593,Z3373⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨(R u21 Z1081 21),Z4154,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1937 101),Z2650⟩,⟨⟨Z292,Z3821,Z292,Z292⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2076 57),Z2814⟩,⟨⟨(R u12 Z517 12),Z3996,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1569,(R u37 Z2285 37),(R u121 Z2942 121)⟩,⟨⟨Z792,(R Z4075 u32 32),Z792,Z792⟩,Z1787,(R Z2434 u79 79),Z3246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3548,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u101 Z1987 101),Z2682⟩,⟨⟨(R Z375 u136 136),Z3908,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u92 Z1429 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2851⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z4023 u20 20),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,(R u92 Z1644 92),Z2340,(R u121 Z3028 121)⟩,⟨⟨Z901,Z4098,Z901,Z901⟩,Z1822,(R Z2482 u110 110),Z3299⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,Z2025,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z440 65),Z3950,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1475 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2888⟩,⟨⟨Z687,Z4040,Z687,Z687⟩,Z1724,Z2382,(R u57 Z3118 57)⟩,⟨⟨Z967,Z4116,Z967,Z967⟩,Z1866,(R (R Z2563 u58 58) u178 178),Z3321⟩⟩,⟨⟨⟨Z173,Z3703,Z173,Z173⟩,Z1227,Z2050,Z2792⟩,⟨⟨Z476,(R Z3971 u79 79),Z476,Z476⟩,Z1520,Z2252,(R u57 Z2926 57)⟩,⟨⟨Z732,(R Z4059 u27 27),Z732,Z732⟩,Z1756,Z2402,Z3193⟩,⟨⟨(R u21 Z1050 21),Z4132,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u101 Z1896 101),(R (R Z2615 u59 59) u179 179),Z3417⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
