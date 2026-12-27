import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2744256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357211287616) (lf 57349) (lf 57349)) (lf 368675) (lf 1053962173398220994) (lf 8523849851)) (node (node (lf 4899282953) (lf 15301697636) (lf 4899282953) (lf 4899282953)) (lf 11879702673) (lf 51132995510293) (lf 3260709)) (node (lf 117110136283269) (lf 68723570745373) (lf 53332690034775) (lf 3293533)) (node (lf 303139) (lf 125907840344261) (lf 66527500754985) (lf 12080930868))) (node (node (node (lf 1597575) (lf 15302418532) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 1695823) (lf 140754468831420)) (node (node (lf 94567664820356) (lf 16912449656) (lf 94567664820356) (lf 94567664820356)) (lf 33538661720085) (lf 47834259308566) (lf 3211569)) (node (lf 1476558856) (lf 1432179870104240174) (lf 53332689952801) (lf 3211631)) (node (lf 88255274378863047984037892) (lf 56629748359175) (lf 1941739) (lf 15302156388))) (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 16040845519) (lf 17248821441)) (node (lf 6493974569610265067656) (lf 12953526453) (lf 122060556427418) (lf 3244351)) (node (lf 33537050976269) (lf 35738289143840) (lf 6913040483) (lf 109960827043856)) (node (lf 56627600613383) (lf 468414498119122952) (lf 139104127590573) (lf 13087604776))) (node (node (node (lf 11208351879) (lf 15033172054) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 123709085556937) (lf 3178765)) (node (lf 1220629) (lf 1548349) (lf 68725718556701) (lf 3162443)) (node (lf 4362346525) (lf 680003) (lf 127558718357668) (lf 548892)) (node (lf 97318121824421) (lf 876621) (lf 15906513073) (lf 116560312827956)))) (node (node (node (node (lf 155655) (lf 12885884992) (lf 155655) (lf 155655)) (lf 483375) (lf 7315529805) (lf 8523833403)) (node (node (lf 110510650499205) (lf 15301853284) (lf 110510650499205) (lf 110510650499205)) (lf 12953460909) (lf 50583239688212) (lf 3211559)) (node (lf 5838659603) (lf 106115557187765) (lf 69825498701903) (lf 3244383)) (node (lf 1351843) (lf 125907571875973) (lf 57731139051561) (lf 1597475))) (node (node (node (lf 1089541) (lf 1925187) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 6375989319) (lf 69827243663455)) (node (lf 13892722831) (lf 32988905898004) (lf 14564360392) (lf 3162419)) (node (lf 1270046982634954770) (lf 12953575599) (lf 53332622934048) (lf 3342703)) (node (lf 99517145063557) (lf 98531217785703672605851654) (lf 68726792429613) (lf 1925155))) (node (node (node (lf 13221666949) (lf 13422755912) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 53331750412361) (lf 3195139)) (node (lf 7674638256168252850312) (lf 105565532881064) (lf 53332555816989) (lf 3350935)) (node (lf 10805797015) (lf 106115557171377) (lf 59930162520101) (lf 125353990062096)) (node (lf 96218610196615) (lf 128107668906181) (lf 69826438291503) (lf 123156577386536))) (node (node (node (lf 7305658333200028598407) (lf 1925206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 15101206729) (lf 3178773)) (node (lf 46732801122323) (lf 33539064504349) (lf 105181121517887267174711324) (lf 3293515)) (node (lf 53330676293661) (lf 1613893) (lf 61029808365607) (lf 704540)) (node (lf 97318121824393) (lf 745539) (lf 1153052362330144944) (lf 12080431156)))) (node (node (node (node (lf 548883) (lf 13423370312) (lf 548883) (lf 548883)) (lf 1433773) (lf 7315628109) (lf 68726792364093)) (node (node (lf 900812293645844612) (lf 16912449638) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953460881) (lf 118761551593620) (lf 3326247)) (node (lf 1237127) (lf 139101174472885) (lf 12913288357932669026382) (lf 3228003)) (node (lf 55528357437477) (lf 7822338331541218279556) (lf 128108474212521) (lf 13423108168))) (node (node (node (lf 4630585349) (lf 1597560) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 7449731087) (lf 69827176546398)) (node (lf 26939175837705) (lf 846777897163456660) (lf 6241869907) (lf 3309875)) (node (lf 12550627475) (lf 1564847) (lf 141302345474265) (lf 9663905808)) (node (lf 125906229436549) (lf 44535120453701) (lf 13429788191944845393964) (lf 1335416))) (node (node (node (lf 4764803079) (lf 123159530176596) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 53331750363153) (lf 3293443)) (node (lf 3422724115) (lf 8254890043) (lf 53332555767885) (lf 3260741)) (node (lf 855771900466610318) (lf 9445602264933595545776) (lf 486445941139456068) (lf 9664659472)) (node (lf 1384489) (lf 7969930299079227113608) (lf 16040714415) (lf 15771959336))) (node (node (node (lf 4899020807) (lf 125359358771296) (lf 4899020807) (lf 4899020807)) (lf 35737416572945) (lf 5839167571) (lf 3162395)) (node (lf 3556941829) (lf 35738221977629) (lf 123709890928845) (lf 3244369)) (node (lf 53330676293649) (lf 46734143692805) (lf 495453140528414758) (lf 876572)) (node (lf 101716168319113) (lf 1679555) (lf 1153051262549885104) (lf 138550545711156)))) (node (node (node (node (lf 1335429) (lf 1597526) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 14832738501) (lf 563017030879117372)) (node (node (lf 9887797121270329483268) (lf 16912449643) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959840787) (lf 47834326425623) (lf 3260715)) (node (lf 2214764553) (lf 1135012671898730668) (lf 123160269373646) (lf 3195245)) (node (lf 29140078338053) (lf 47834058006599) (lf 893035) (lf 1335382))) (node (node (node (lf 4630683653) (lf 1597566) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 16040730831) (lf 572024230268092478)) (node (lf 2951695242168969052168) (lf 103366241058964) (lf 8255168603) (lf 3309885)) (node (lf 33537319477275) (lf 35738356162593) (lf 9445746397716005191840) (lf 98965710602256)) (node (lf 8412526040113556504708) (lf 44535120453641) (lf 16980484301) (lf 1335422))) (node (node (node (lf 4765048839) (lf 15772319828) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 14027448521) (lf 3178761)) (node (lf 3025491222364862709779) (lf 4501284810151336230938) (lf 53332555702301) (lf 3211591)) (node (lf 999903581619536014) (lf 9445602263833815416992) (lf 130307497435301) (lf 1335324)) (node (lf 468400752277372964) (lf 8560262142083443753096) (lf 17248919785) (lf 105565196386356))) (node (node (node (lf 4899020805) (lf 15033368672) (lf 4899020805) (lf 4899020805)) (lf 97318524493969) (lf 5839151123) (lf 3211553)) (node (lf 46732801187861) (lf 68723839311901) (lf 1135030266232520916) (lf 3277139)) (node (lf 15101075617) (lf 97926090784102505085681668) (lf 66527500755045) (lf 1032220)) (node (lf 8560118005452542083208) (lf 1794255) (lf 811091) (lf 109964048269376))))) (node (node (node (node (node (lf 155653) (lf 12885737536) (lf 155653) (lf 155653)) (lf 483373) (lf 1679437) (lf 8389615707)) (node (node (lf 79791760605864921497911300) (lf 15772450916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751766697) (lf 50583239802948) (lf 3309861)) (node (lf 98966046916740) (lf 95507501207548606221221916) (lf 69825498701915) (lf 3342685)) (node (lf 319523) (lf 112713432342661) (lf 57731273269289) (lf 12885426211))) (node (node (node (lf 1335443) (lf 835651) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 5436465223) (lf 140754468700348)) (node (node (lf 112161729912964) (lf 1032312) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012708) (lf 51682885550102) (lf 3244337)) (node (lf 2147663880) (lf 1432213954964701230) (lf 53332555735073) (lf 3244399)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 1958123) (lf 835619))) (node (node (node (lf 11074117765) (lf 13422608456) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 14966972559) (lf 141304157438144)) (node (lf 7674566190327676371080) (lf 12416622761) (lf 1810525) (lf 3277119)) (node (lf 2213753419977885646860) (lf 35738289045536) (lf 106993846205060452603936802) (lf 116557896908816)) (node (lf 10846892702916925472774) (lf 468418346611163144) (lf 9298226494919463764140) (lf 109962437656616))) (node (node (node (lf 11208417415) (lf 15301640278) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 14027432137) (lf 3195149)) (node (lf 1946329107) (lf 35738222026805) (lf 68725718491165) (lf 3195211)) (node (lf 6509830173) (lf 811075) (lf 129757741613220) (lf 1597468)) (node (lf 92919941079177) (lf 647235) (lf 17248886961) (lf 12080300084)))) (node (node (node (node (lf 286727) (lf 138551351017536) (lf 286727) (lf 286727)) (lf 876591) (lf 5436448781) (lf 2072701)) (node (node (lf 110512261111941) (lf 876646) (lf 110512261111941) (lf 110512261111941)) (lf 11879686289) (lf 121510599237781) (lf 3227943)) (node (lf 5838659591) (lf 139101174472891) (lf 69825364451415) (lf 3293535)) (node (lf 1368227) (lf 125908377247941) (lf 66527500509225) (lf 1335363))) (node (node (node (lf 872488965) (lf 1597547) (lf 872488965) (lf 872488965)) (lf 7315234853) (lf 7449731143) (lf 69827243663423)) (node (lf 11745222791) (lf 103916265447573) (lf 15034163400) (lf 3195187)) (node (lf 1270064574820999186) (lf 1581247) (lf 53332622835744) (lf 3252619)) (node (lf 125906229469349) (lf 113812943986823) (lf 68726792233005) (lf 1335403))) (node (node (node (lf 13221798021) (lf 138551887888456) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 53331750412305) (lf 3227907)) (node (lf 7674638256168252833928) (lf 1531963) (lf 68725718605909) (lf 3178821)) (node (lf 10805764239) (lf 106115557105825) (lf 55531981545509) (lf 9664512016)) (node (lf 11342766215) (lf 119310502109321) (lf 61029808201775) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 983126) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 123709085524113) (lf 3277077)) (node (lf 1946329093) (lf 68723570860085) (lf 123709890978005) (lf 3342667)) (node (lf 4362346513) (lf 46734412161093) (lf 56631493189671) (lf 15033171996)) (node (lf 128104984289447) (lf 876635) (lf 1071986469257216176) (lf 12080472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 6241755149) (lf 68727664902236)) (node (node (lf 1155085) (lf 1032294) (lf 1155085) (lf 1155085)) (lf 7084346957107568115856) (lf 120960574849172) (lf 3162411)) (node (lf 2214780949) (lf 139101174472877) (lf 12913288357382577635406) (lf 3309923)) (node (lf 29139809902597) (lf 8412634141899923931268) (lf 15638012073) (lf 14227767331))) (node (node (node (lf 1409392645) (lf 16912449603) (lf 1409392645) (lf 1409392645)) (lf 12685025453) (lf 4058707078566841466894) (lf 69827176546366)) (node (lf 44533509398537) (lf 103366442524836) (lf 8255152219) (lf 3178813)) (node (lf 14698111123) (lf 1581121) (lf 141302345474209) (lf 9663963152)) (node (lf 6641602578041397330052) (lf 57729259987013) (lf 16980484325) (lf 16912449571))) (node (node (node (lf 2617368583) (lf 125358553464916) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 12396576851988690042896) (lf 3318163)) (node (lf 1812127763) (lf 4228341811) (lf 68725987057749) (lf 3293509)) (node (lf 999887088542466190) (lf 9445602264933595545760) (lf 486445941139456036) (lf 138548129792016)) (node (lf 26940786663461) (lf 8560226109437932765320) (lf 131407344681134) (lf 11275272232))) (node (node (node (lf 40134925950983) (lf 15033221216) (lf 40134925950983) (lf 40134925950983)) (lf 11215841098488869093392) (lf 6107603027) (lf 3195163)) (node (lf 5704425477) (lf 68723839311925) (lf 139103322218709) (lf 3260753)) (node (lf 10625756967207516209168) (lf 55530236715013) (lf 468430992672604198) (lf 1925148)) (node (lf 6789194545579406164104) (lf 1794253) (lf 1007715) (lf 12080627764)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 15906480325) (lf 68726725247036)) (node (node (lf 9887797121271134789636) (lf 16913358972) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11289668610479358230546) (lf 52232641372183) (lf 3309867)) (node (lf 17593662603272) (lf 1564735) (lf 1843297) (lf 3244397)) (node (lf 55528894341157) (lf 56630151028807) (lf 909419) (lf 15033172003))) (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 14966972615) (lf 17249050849)) (node (lf 2951695242168969035784) (lf 12819308711) (lf 6376087579) (lf 3326269)) (node (lf 33537319477269) (lf 35738221944865) (lf 9445746397716005126304) (lf 105562780467216)) (node (lf 1368103) (lf 57729259970569) (lf 16980484269) (lf 98967321215016))) (node (node (node (lf 10134560903) (lf 14228062292) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 15101206735) (lf 3211529)) (node (lf 10134659219) (lf 12819341499) (lf 68725987057693) (lf 3227975)) (node (lf 999903581216882830) (lf 1597507) (lf 129757943210180) (lf 11274616860)) (node (lf 468396903785332744) (lf 647245) (lf 15906709681) (lf 12080144436))) (node (node (node (lf 2751602697) (lf 138553498501216) (lf 2751602697) (lf 2751602697)) (lf 11879702697) (lf 102157552558725185994768402) (lf 3326241)) (node (lf 46732801122309) (lf 33538661785629) (lf 1135030266232520908) (lf 3178845)) (node (lf 123708011454609) (lf 97926681079912863791333380) (lf 57731273498697) (lf 11274616867)) (node (lf 8560118009301034123400) (lf 1925327) (lf 811059) (lf 116561118134336))))) (node (node (node (node (node (lf 286725) (lf 12885778496) (lf 286725) (lf 286725)) (lf 876589) (lf 5436448837) (lf 8389615675)) (node (node (lf 110510650499207) (lf 15301804132) (lf 110510650499207) (lf 110510650499207)) (lf 11879686313) (lf 50583239802900) (lf 3326245)) (node (lf 116558232961156) (lf 95509714830349899919622172) (lf 53332690001999) (lf 3162463)) (node (lf 417827) (lf 125908377215173) (lf 66527500738633) (lf 12886237248))) (node (node (node (lf 1597587) (lf 1597542) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 6376005711) (lf 139104060407996)) (node (node (lf 9731956871) (lf 16912466044) (lf 9731956871) (lf 9731956871)) (lf 32988906012692) (lf 123709622493385) (lf 3309873)) (node (lf 2147647496) (lf 12953575611) (lf 53332622934096) (lf 3285391)) (node (lf 99517413531813) (lf 56630687883271) (lf 1941613) (lf 1335398))) (node (node (node (lf 13221601413) (lf 13422649416) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 16040714383) (lf 3162371)) (node (lf 7674638247921714299016) (lf 12953526441) (lf 53332555817045) (lf 3309887)) (node (lf 3394345040695296950284) (lf 35738154827808) (lf 1876069) (lf 9664380944)) (node (lf 10847144907794593103878) (lf 468418346611146760) (lf 1957999) (lf 116559507521576))) (node (node (node (lf 13355901063) (lf 835670) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 15101206733) (lf 3244301)) (node (lf 3556941843) (lf 35738222026781) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 35736342732817) (lf 1614019) (lf 61029942616135) (lf 13422362652)) (node (lf 128104447402149) (lf 745551) (lf 17248690353) (lf 123157382692916)))) (node (node (node (node (lf 548871) (lf 12885934144) (lf 548871) (lf 548871)) (lf 876603) (lf 6241755205) (lf 68727732019293)) (node (node (lf 110512261177481) (lf 1925222) (lf 110512261177481) (lf 110512261177481)) (lf 12953460905) (lf 120960776315076) (lf 3260711)) (node (lf 1252047976952643590) (lf 139100906021045) (lf 69825364418639) (lf 3318163)) (node (lf 1351717) (lf 117111747289221) (lf 15638241481) (lf 1597603))) (node (node (node (lf 1409359877) (lf 1925315) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 5302181903) (lf 69827243532351)) (node (lf 13892968591) (lf 101716973625493) (lf 1794139) (lf 3227955)) (node (lf 1270064576834273307) (lf 12953575599) (lf 53332488618016) (lf 3187075)) (node (lf 125905424130181) (lf 113263053914246) (lf 13429788191944845590604) (lf 1925283))) (node (node (node (lf 1543577607) (lf 13422805064) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 53331750395977) (lf 3252619)) (node (lf 1204243) (lf 4228358203) (lf 51133398294557) (lf 3195205)) (node (lf 14966595727) (lf 141300197728433) (lf 59930430971973) (lf 9664552976)) (node (lf 11745419399) (lf 119311039013001) (lf 13503516619794991923246) (lf 11275124776))) (node (node (node (lf 1140924423) (lf 16912449622) (lf 1140924423) (lf 1140924423)) (lf 26941055115281) (lf 14027399313) (lf 3277079)) (node (lf 3557007381) (lf 68723570860061) (lf 139103322218715) (lf 3178833)) (node (lf 6509830161) (lf 55530505183301) (lf 61029808136231) (lf 15301640220)) (node (lf 97318121808009) (lf 12175328519692063703106) (lf 1153052362329948336) (lf 15772057652)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 14027432133) (lf 68727664902204)) (node (node (lf 15944059559941) (lf 983147) (lf 15944059559941) (lf 15944059559941)) (lf 3959857203) (lf 990910679573102740) (lf 3195179)) (node (lf 1543675913) (lf 139100905971885) (lf 15101321435) (lf 3342691)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 128108407095464) (lf 14228414548))) (node (node (node (lf 4630618117) (lf 16913031292) (lf 4630618117) (lf 4630618117)) (lf 11879686285) (lf 14027448519) (lf 69827176415294)) (node (lf 44533509529617) (lf 103366442524820) (lf 6241869851) (lf 3195197)) (node (lf 14698373275) (lf 35738356260913) (lf 9445746397716005191888) (lf 10939924496)) (node (lf 8412526040113757855906) (lf 40136939708425) (lf 15906676941) (lf 16912769148))) (node (node (node (lf 2617434119) (lf 14227914836) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 12396644407632502292496) (lf 3326211)) (node (lf 3422740499) (lf 4228341787) (lf 53332555767837) (lf 3342661)) (node (lf 999903581619568790) (lf 9445602264933595480224) (lf 468429893160960036) (lf 9664708624)) (node (lf 22542605918217) (lf 8560262138234951729288) (lf 16040960233) (lf 138549740404776))) (node (node (node (lf 1140924421) (lf 15033262176) (lf 1140924421) (lf 1140924421)) (lf 11215908654132681342992) (lf 5704933395) (lf 3277083)) (node (lf 5704687637) (lf 35738221912093) (lf 139103322218701) (lf 3293521)) (node (lf 12953329809) (lf 55531042086981) (lf 495453140528185382) (lf 983068)) (node (lf 8560118009301034123428) (lf 1925325) (lf 1007699) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 13758931085) (lf 139104127525053)) (node (node (lf 112709673787525) (lf 1032299) (lf 112709673787525) (lf 112709673787525)) (lf 1482805) (lf 51682885648454) (lf 3326251)) (node (lf 17593662603272) (lf 69823350956091) (lf 53332690051153) (lf 3309933)) (node (lf 55528894275589) (lf 56630687899719) (lf 876643) (lf 15033720928))) (node (node (node (lf 9463472261) (lf 13422477384) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 16040714439) (lf 17249050817)) (node (lf 97316511015049) (lf 1368215) (lf 4501428942933745877018) (lf 3162431)) (node (lf 51129505521685) (lf 292768064666468384) (lf 9445746397715736690848) (lf 9664225296)) (node (lf 25841275035655) (lf 468418346611163204) (lf 15906480301) (lf 105564391079976))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 123709085573265) (lf 3293449)) (node (lf 10403094675) (lf 12685107355) (lf 68725718556749) (lf 3293511)) (node (lf 1318945) (lf 565315) (lf 129757943210148) (lf 12080021532)) (node (lf 468400752277372936) (lf 630851) (lf 17248919761) (lf 13087703092))) (node (node (node (lf 4899086345) (lf 15033417824) (lf 4899086345) (lf 4899086345)) (lf 106114751783057) (lf 1744981) (lf 3178789)) (node (lf 83418980840616371454885892) (lf 68723570810925) (lf 1135030266232471756) (lf 3195229)) (node (lf 123158188531856) (lf 97926681115943859833552900) (lf 57731273498665) (lf 11275624488)) (node (lf 8560118009301034107016) (lf 1794243) (lf 679987) (lf 12885606464))))) (node (node (node (node (node (lf 548869) (lf 15772155968) (lf 548869) (lf 548869)) (lf 385059) (lf 6241787981) (lf 8523833435)) (node (node (lf 110512261111943) (lf 138553766936676) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766673) (lf 46734747664404) (lf 3162407)) (node (lf 1237015) (lf 95509714816837451367415836) (lf 69825498701911) (lf 3211615)) (node (lf 811043) (lf 117111478853765) (lf 66527500738601) (lf 548899))) (node (node (node (lf 873787397950718084) (lf 876611) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 7449747535) (lf 1153060608667254972)) (node (lf 11745239183) (lf 29140413874196) (lf 15034163412) (lf 3326257)) (node (lf 50029725442067) (lf 12953575611) (lf 436900847076114464) (lf 3309935)) (node (lf 95119098552453) (lf 98530627489893313900199942) (lf 68726792429645) (lf 876579))) (node (node (node (lf 11074183301) (lf 15772221512) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 1712209) (lf 3187075)) (node (lf 7674638256168252850316) (lf 106115288703145) (lf 68725987057755) (lf 3326271)) (node (lf 3394471143134332092428) (lf 106115691421857) (lf 59930162520133) (lf 123154966773776)) (node (lf 11745435815) (lf 119311039013061) (lf 69826438291535) (lf 11274993704))) (node (node (node (lf 13356032135) (lf 876630) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 123709085556881) (lf 3326221)) (node (lf 5704425491) (lf 68723839311931) (lf 105181121531399715726917660) (lf 3260747)) (node (lf 53328528777233) (lf 1630403) (lf 61029808365639) (lf 14227767324)) (node (lf 101716705222823) (lf 876623) (lf 1153052362330144976) (lf 125356405981236)))) (node (node (node (node (lf 286739) (lf 13422362691) (lf 286739) (lf 286739)) (lf 10994736881380318609442) (lf 7315497029) (lf 68727732019261)) (node (node (lf 756683911430455428) (lf 983142) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879653521) (lf 120960776315028) (lf 3309863)) (node (lf 1237139) (lf 106115557138605) (lf 12913153249393756520526) (lf 3342687)) (node (lf 29140078370853) (lf 125908377182341) (lf 15638241449) (lf 13422362659))) (node (node (node (lf 2483101701) (lf 983107) (lf 2483101701) (lf 2483101701)) (lf 3984766962290204639244) (lf 7449862223) (lf 69826438225983)) (node (lf 1187857) (lf 103915996881045) (lf 6376104027) (lf 3277107)) (node (lf 1270064576834265106) (lf 1564859) (lf 141302345490649) (lf 3219847)) (node (lf 125906229502117) (lf 1646665) (lf 13429720636300764741676) (lf 983075))) (node (node (node (lf 2617319431) (lf 14227783764) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 53331750395921) (lf 3260675)) (node (lf 1543675923) (lf 4094124083) (lf 68725718605853) (lf 3227973)) (node (lf 14966841499) (lf 7121298999747529801888) (lf 59930162274341) (lf 15771762704)) (node (lf 783718705347707014) (lf 8560262142083443769540) (lf 13503584176538449985582) (lf 11275165736))) (node (node (node (lf 2751537159) (lf 1032278) (lf 2751537159) (lf 2751537159)) (lf 35737416605713) (lf 15101206673) (lf 3293463)) (node (lf 5704491029) (lf 35738221977645) (lf 139103053766869) (lf 3211601)) (node (lf 6510092321) (lf 55531042054213) (lf 495453140528414790) (lf 835612)) (node (lf 128104984289445) (lf 1695949) (lf 1153052362061512880) (lf 12080578612)))) (node (node (node (node (lf 1204357) (lf 704579) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 14832771277) (lf 68727664771132)) (node (node (lf 42333143965709) (lf 1925240) (lf 42333143965709) (lf 42333143965709)) (lf 3557187603) (lf 52232641470535) (lf 3244331)) (node (lf 2214780937) (lf 864795044787683500) (lf 15101321423) (lf 3178861)) (node (lf 55528088969221) (lf 1630279) (lf 1925227) (lf 704547))) (node (node (node (lf 2483200005) (lf 1032259) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 14966989007) (lf 69826371108926)) (node (lf 2951695233922430500872) (lf 101167217803412) (lf 6376087635) (lf 3277117)) (node (lf 119859250946194) (lf 35738356260897) (lf 8302034753247350751392) (lf 92368640737296)) (node (lf 8412490009117514285188) (lf 57729796874311) (lf 15906676909) (lf 1032227))) (node (node (node (lf 4764917767) (lf 14227955796) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 123709085573321) (lf 3350935)) (node (lf 5570224147) (lf 3959840795) (lf 68725987057741) (lf 3162439)) (node (lf 999903581619568782) (lf 9445602264933327044768) (lf 486445941139210276) (lf 286748)) (node (lf 26940786647049) (lf 8560262142083443769480) (lf 16040960209) (lf 11275321384))) (node (node (node (lf 2751537157) (lf 15772418144) (lf 2751537157) (lf 2751537157)) (lf 106114751783081) (lf 6107619411) (lf 3293467)) (node (lf 46731190509573) (lf 68723839311917) (lf 139103053717709) (lf 3342673)) (node (lf 15100813457) (lf 55531042021381) (lf 1908841) (lf 16912449564)) (node (lf 8560081976655523119240) (lf 1695939) (lf 1007667) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 15301640259) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 8707854109071898083468) (lf 140754468831452)) (node (node (lf 112711552868493) (lf 1925246) (lf 112711552868493) (lf 112711552868493)) (lf 29140480991253) (lf 51682885648406) (lf 3178801)) (node (lf 2147663892) (lf 69823350956079) (lf 53332690051105) (lf 3342701)) (node (lf 88253503491431971867082756) (lf 47833655336967) (lf 1007723) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (lf 12684992653) (lf 13893165199) (lf 141304224555201)) (node (lf 97317584773257) (lf 104465954029718) (lf 14967070875) (lf 3211583)) (node (lf 51131384602653) (lf 35738289143856) (lf 9445746396616225063072) (lf 13087408144)) (node (lf 56628003282983) (lf 360328107062231048) (lf 139104127590605) (lf 11274838056))) (node (node (node (lf 13355786375) (lf 14228111444) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 14027448465) (lf 3326217)) (node (lf 84672462880915) (lf 104466222637210) (lf 51132995575837) (lf 3342663)) (node (lf 2214830097) (lf 581699) (lf 1062977070777794724) (lf 12885426204)) (node (lf 468400752277356552) (lf 745549) (lf 17248919729) (lf 109963242962996))) (node (node (node (lf 40134926016521) (lf 15301656676) (lf 40134926016521) (lf 40134926016521)) (lf 12953460911) (lf 51132995625029) (lf 3227941)) (node (lf 117110136283283) (lf 68723570810909) (lf 1826911) (lf 3277149)) (node (lf 1335331) (lf 117111747322053) (lf 66527500755017) (lf 12080021539)) (node (lf 385069) (lf 1925339) (lf 67076786634802) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1272453c39d0939 0x18d2454c3a30a0a 0x11c424f48ab8c02 0x184c2fa8482915b) (w 0x22c62fa8634915f 0x128a459c0f50549 0x1241c948b5873a 0x187c246848f0b66)) (q (w 0x22e603e8122916f 0x22ee28b85150801 0x121245ec5fd093d 0xe1c24848bf88e2) (w 0x3b415248c18202 0x23162fe82f11187 0x214a346c7250d19 0x202a463c85d0b66))) (q (q (w 0x882464c87b02f2 0x15ba193c327065a 0x5e440448cb8a82 0x11c424e48cd90f2) (w 0x234639786e2919f 0x1552469c4690a69 0x164440048d58bf2 0x156a46bc7bd0ff2)) (q (w 0x17d431848d98b66 0x123246ec49d11b7 0x220c11048df86fe 0x23860c481a50356) (w 0x19ca471c57910e1 0xa0c11046738e5e 0x239614683588507 0x17dc14a86310645)))) (q (q (q (w 0x23a62d9862691cf 0x1ba2329c6530cdd 0x83c1f6869b0e1a 0x23ae07f82b48cdf) (w 0x10b6216843111b9 0x188a218c3110c45 0x50c26188dd85c2 0x195c34e48ed828a)) (q (w 0x72c15f469d841e 0x17ec2aa48ef8656 0xf5420a83d691e3 0x23d6118822091e7) (w 0x20c63d88831004d 0x7e247bc1c7057d 0x189a47cc1890316 0x11c424348fb8b4a))) (q (q (w 0x23fe303863491fb 0x121a480c5b30bcd 0x1a6c10749038bfa 0x16ec14285f08d37) (w 0x241e458849e920b 0x24262c9828d03f5 0x185a485c2f10549 0xaa2486c4db05fe)) (q (w 0x180430b490f832a 0x12fe25f85189223 0xf62489c3850ac1 0x185a48ac37f08c6) (w 0x141c24e49178bee 0xfb446887209233 0x76248ec5cd1237 0xbc41a2491f831a))))) (q (q (q (q (w 0x248e395864a9243 0x882492c0130d2e 0x130c2494927862a 0x249e18689269253) (w 0xfb400989230dc9 0x24ae2d286149247 0x154a496c72b0dc9 0xb8430a492f8be6)) (q (w 0x24ce1b784829263 0x14b249ac4711231 0x6542aa493782e2 0x195632b86549273) (w 0x195e24185f90aa1 0x121a49dc19503b1 0x3e4242493d8bf2 0x111c2f7493f89aa))) (q (q (w 0x250e0b785289283 0x179a4a2c0f50909 0x179c2e185ef046e 0x25260768124928f) (w 0x76a4a5c1070245 0x3bc3ae494d8b12 0x2546223852c929f 0x12124a9c6010c25)) (q (w 0x192c00949558bea 0x17f4242464b8c9a 0x255e1b784888c9b 0x492326c64d054d) (w 0x16241e0495982de 0xdbc1e0495b8102 0x257e170861692bb 0x1f9a4b0c07b0245)))) (q (q (q (w 0x1ca24b1c7df06de 0x41c08f49658d3a 0x25a6207861292cf 0x83a4b5c08103b9) (w 0x17dc1524925924a 0x1a5e34b820e92db 0x15424b7c5f70c25 0x2041e049718be6)) (q (w 0x1b9637283ec92e7 0x185a4bac3090441 0x1de24bbc4830bea 0x1ac092497989aa) (w 0x25f62d9855c92f7 0xad24bfc903054d 0x3d415349818472 0x253e07a894e9307))) (q (q (w 0x12224c2c16f0a55 0x58c3af498781de 0x17dc31a498982de 0x263603c81249317) (w 0x191632386450025 0x1dda323c4d50909 0x135445f498f81de 0x263e4c787771323)) (q (w 0x14a24c9c4d50a51 0x3d445f499582c6 0x1de40778484932f 0x266e0ba834e9333) (w 0x41c4cec0e1023d 0x268623884a0933f 0x9442e6831d12c9 0x25324b2c6310c6a)))))) (q (q (q (q (q (w 0x1ac091494d832a 0x269628385289347 0x24aa4d3c0f10249 0x245c152492b85e6) (w 0x19c639686709353 0x24324d5c5fd1231 0x1144295490d8c02 0x26be0408124935b)) (q (w 0x1f5a4d8c0811299 0x24624d9c7c70a0e 0x136c3ae49b588ee 0x26e60ae852a936f) (w 0x185a4ddc0dd02a5 0x9c41a249bd89a6 0xfb44688706937f 0x1d7a4e0c51311a3))) (q (q (w 0xc3c4ba49c385fe 0x271611c831892eb 0xaa24e3c5a50c35 0xbcc4e4c19501ea) (w 0x27361b484949397 0x273e17c81610689 0x154a4e8c4e10c2d 0x22fa4e9c2a70bf6)) (q (w 0x17e42b749d589c2 0x9f44ba49d78942 0x27524ecc35706a6 0x8dc31049db81de) (w 0x277613f8356846f 0x12124efc0a70191 0x235424349e189c2 0x1ec3a048d586de)))) (q (q (q (w 0x226c4ba47418102 0xda42b149e38622 0x279e144835893cb 0x1bbc366c72f0d99) (w 0x274630089d093d3 0x85610a81b70565 0xacc06d80471061 0x172433749eb856a)) (q (w 0x17e42b949ed8b8e 0x27c623483d893df 0x279a4f9c27f12e9 0x1fb445d49e7861e) (w 0xa2419348bb8fba 0x27124fac35306b2 0x271615b82b505b6 0x25d4193825306ad))) (q (q (w 0xa1c19349f7861e 0x9824fcc35306b2 0xc9c13e89fb814e 0x27e4187897513ee) (w 0x27f6192822093ef 0x210a4ffc3690aa9 0x280e2c58a018b02 0x1282502c5b30c41)) (q (w 0x95447a4a07873a 0x28261b483c491eb 0xf1232ac6550025 0xca44ba4a0b80fe) (w 0xc62506c35906ae 0x6c415b4a0f8432 0x284e2a085709423 0x202a4c0c981056d))))) (q (q (q (q (w 0x9640ac4a158c76 0x188a50bc331057e 0x15042b94a198c76 0x6da50ec39d1437) (w 0x287e15b8491070a 0x28860bc832706ad 0x2772511c4f3091d 0xc4c18582210652)) (q (w 0xc4c185822093bb 0x289e07c89e0944b 0x18ca514c32b057d 0xbe43b74a2b8c02) (w 0xbe43b24a2d9122 0x24b43674a2f9096 0x27d2496c37b07da 0xad24f9ca0d13e6))) (q (q (w 0xdbc4434a0d8622 0x8ec0db4a319096 0x174a519c1890086 0xd9c1d645d38b46) (w 0xe561b28394875b 0xe4a1c8c3650721 0x62c0e7439386ca 0x170e2d085c2839f)) (q (w 0x6ca0dbc189036d 0x6240dc41b38312 0x6d60c481b48373 0x16b247ac18911e9) (w 0x16642d845ad8b32 0x16be2cc85ae8b63 0x7120e1c1830385 0x61414d41c58306)))) (q (q (q (w 0x11ee1b0847a8537 0xdea1bec35d06f9 0xd7c1d3437b86ba 0xea61af83a8874f) (w 0x173a0cfc181033d 0xd741bc45cf8b36 0x17362cd85cc86f3 0x6822a1c59d0a85)) (q (w 0x6040d141a18302 0x23be08888ee8347 0x8da50ec57b1439 0x87410a4237862a) (w 0x28d60ba89f8842b 0x10b245bc3fd116d 0x166c4f6442d8a1a 0x27de0ba89f693db))) (q (q (w 0x4a328c6510025 0x193c00946498c92 0x193e349820e8027 0x83a349c695041d) (w 0x1ab414d420f8d32 0x1a66357829a8d2b 0xa6a355c6ab0535 0x1aa414d46ad8d62)) (q (w 0x1aa637083ec8537 0xfb2357c6e307d9 0x1ba41f646b18dce 0xfb637583ec8dc3) (w 0x150a23dc6f908f5 0x1c542a146e38e22 0x150e38985428dcf 0x1a1a35ec72d0d79))))))) (q (q (q (q (q (q (w 0x1cb436b46878e5a 0x1ba639687048daf 0xa6a327c72d0c9d 0x1cb4354429b8e5a) (w 0x198e39786628d53 0x1bf235ac72f0d69 0x1cbc38c46eb8e5e 0x192639786488df3)) (q (w 0x1aaa349c72f0d25 0x1cbc35746ab8e5e 0x19fe395867e8d5f 0x1b3a345c72b0d15) (w 0x1cac36d46cf8e56 0x1a5639586948db7 0x1a02371c72b0dc5 0x1c9436846818e4a))) (q (q (w 0x1bce39286f28da3 0x83a009c7250025 0x1c94358420f8e4a 0x1976386865c8d63) (w 0x1b4a33bc70d0ced 0x1c3436e46d38e1a 0x1bd638686f48dbb 0x1c2a37ec70d0e01)) (q (w 0x1c3432847018e1a 0x1b8638686e08ca3 0x1a12363c6c90d8d 0x1b2434846858d92) (w 0x197e364865e8d23 0x199a35dc6c90d75 0x1b2433d46678d92 0x1a9e36486a68cf7)))) (q (q (q (w 0x9a364c82d004d 0xd9401343f787ee 0x1c163c4802686cb 0x9a385c82b004d) (w 0xd9c013435b86b6 0xfc61f8802686cf 0x9a1fec3fd004d 0x2084013470d8f82)) (q (w 0x1c4e40880268e23 0x9a38ac815004d 0x20d401347198fee 0x1cae41c80268e4b) (w 0x9a396c819004d 0x2074013472f904a 0x1f063ee80268f13 0x9a39fc73f004d))) (q (q (w 0x9420040278ec6 0x1d8e3c68400804b 0x100200dc01b0801 0x1eb43b140218042) (w 0x1b263d686c88803 0x1c2a382c17f0e09 0x1e2c1ad470b8f56 0x1d8e16288ee86b7)) (q (w 0x150a373c1870dcd 0x61c3714543830e 0x1c363be870c8dc7 0x1c4a388c7a10e21) (w 0x1e5438a47138f22 0x1c663c287188e2b 0x1caa392c7b50e49 0x1e64396472b8f72))))) (q (q (q (q (w 0x1cbe3d2872e8e5b 0x1f023c4c79d0f11 0x1cd439f478b8f02 0x9e3ac80268e6b) (w 0xa9a39fc3f3116d 0x6544e9478d8bf6 0x1f060ca85568f5b 0x1f760ca88f10545)) (q (w 0x1fde2c585871081 0x204614b82951249 0x205615482a50326 0x11a42c6838507b1) (w 0x260402081b69033 0x94418481d856e 0x208644b801b0042 0x2096234859307ad))) (q (q (w 0x1664113840f0cdd 0x1fa2415c5530aaa 0x192a416c7df073a 0x127c2518479073e) (w 0x20e60d482b6906b 0x22de42985851075 0x23be17982f90eb9 0x9f44e9c32906ad)) (q (w 0x124a51bc9f9144a 0xb841a24a3986d2 0x28f602382b29477 0x9541108215842a) (w 0x28341ac8353046e 0x28fe3658378941b 0x29062a985f30c25 0x290e23a84731245)))) (q (q (q (w 0x4924c3c4d5130d 0x6342aa4a4581de 0x120c07085f90562 0x240c1524a478912) (w 0x6fc0e089249207 0x28361888a0c9493 0x88210ac2150569 0x23fa13ec28704fa)) (q (w 0x34c09542878a06 0x23fe07581248257 0x292e0c1818103b1 0x19b2526c1750e91) (w 0x29460868a4f8026 0x39c08f4a5380aa 0x295e2a385fe94ab 0x14a252cc0e1090d))) (q (q (w 0x29762628a5b8a06 0xaca52fc4c311f5 0x130c2944a618582 0x29960c682b894c7) (w 0x83c35b4a6781c2 0x4c3354a69860e 0x296e2648a5a94d7 0x77407180eb14a5)) (q (w 0xde2529c1250246 0x29b62a88553032e 0x38c0a24a6f8be6 0x29ce1168a6894e3) (w 0x194253ac4f711bd 0x9438c4a7781c6 0xf1253cc01b0042 0x1caa53dc08106de)))))) (q (q (q (q (q (w 0x29f644f801b0042 0xc8253fc4c30909 0xd3a540c6c70c12 0x1e7a541c32b0582) (w 0x2a160c081870aa6 0x1554160818d0565 0x2a1e1ae8363103e 0x16642cf86151131)) (q (w 0x2a2e35983029513 0x2702546c59f0c25 0x2a3e48886170c06 0x270434d82cd0c65) (w 0x1dc1bc49c18dc2 0x2a4e0ef85571523 0xbb454ac6050c2d 0x91c1248632952f))) (q (q (w 0xd841ae84829533 0x91c12486369537 0x167c2cd8632953b 0x2a860708124953f) (w 0x20ac0c681d70572 0x1abc106820b0b3a 0x29940ed4aa38dde 0x39c1f6865500aa)) (q (w 0x494091880501c2 0x2a8c229807b04e2 0x48c02a81da9547 0x3bc0a34aa580de) (w 0x1abc10287710132 0x2a9e22986ef0cc6 0x494554c0ef0ebd 0x2a9a555c07b04e2)))) (q (q (q (w 0x2aac54d8aa305c2 0x16c437c86a09547 0x2a9e113840904ea 0x2aae35487170b61) (w 0x2ab62cc82270812 0x89c555c5991555 0x2ac6327869e955f 0xe42ab4ab384ea)) (q (w 0x2ade35486ec956b 0xd8c5364ab988a6 0x114c37786cd0d5e 0x2af611385b09577) (w 0xe41bc86550da9 0xb0415a4abf86ba 0x29b2561c0e11583 0x1be455e8abb0b3a))) (q (q (w 0x1b3622986ef0d9a 0x256a4fdc33113f5 0x154a55dc35f06ba 0xdcc5274ac58b3a) (w 0x2aec5528557021a 0x2040918125019e 0x2b1e34a8696949f 0x17343194ac985a6)) (q (w 0x9d435383ec9597 0x2a6411285990b4e 0x244428185090c26 0xb3c2ff4acd8c02) (w 0x209c1b18ab3159f 0x2a6411283610f0e 0x2b363008911159a 0x432546c5991519))))) (q (q (q (q (w 0x19bc091800b001e 0x2b3422982e70102 0x1bb448882251532 0x2a34358866d0d52) (w 0x169c281852d084a 0x1732007c6010c26 0x15c4e085490ae6 0x4340058aa500aa)) (q (w 0x1ec092812301ce 0x24441128a99001e 0x1b8439386b10cda 0x184c2d385031536) (w 0x2a3429684250c02 0x1a5c34a85fe9383 0xd843c3801106c6 0x2a34566800f05ce))) (q (q (w 0x244411286011532 0x19bc17680fc801f 0x19b4086800b0002 0x33c35486b10cd2) (w 0x19a454387f48cd3 0x1ec13881250246 0x1094546829d001e 0xb8454c85030a5a)) (q (w 0x184c2d38911044a 0x76a007c9c10c02 0x186a334c1830302 0xdd432b466d844a) (w 0xb9c54a49c18b4e 0x2645388302950f 0x1bbc33186b50c92 0x20403b806f08a6)))) (q (q (q (w 0x10144b886128cc7 0x27a42294a718b4e 0x15262a485fe93d3 0x15ca535ca6b01f9) (w 0x9145094acd80ae 0x3cc0924ad18492 0x15042a94ad380ee 0x12241ba8a4295ab)) (q (w 0x15ba56bca9b090a 0x2b6e2148ad9885e 0x2b0256ec3110eed 0x11c0db4adf8622) (w 0x2b3602a8acc95c3 0x2b8e0cb80390aa9 0xde2351c64b0d45 0x15042a84ae5880a))) (q (q (w 0x2ba604081da95cf 0x1b9255ac1971569 0xc441594aeb8892 0x2bbe4528aed8582) (w 0x2bc61f283df08a5 0x2bce20684110aad 0x1bfc07380e309d1 0x2bd637286b10c96)) (q (w 0x2bde419863d0fe9 0x29b653684810aa1 0x2aba57cc5bb064d 0x1c845654afb8822) (w 0x167433786af063a 0x2bcc2a98ad50be6 0x2af434e871e9597 0x166c3184afd8b32)))))))) (q (q (q (q (q (q (q (w 0x132407e4aff8b3e 0x17cc3184b01898a 0x19bc224842714da 0x1a7433586d51602) (w 0xd0418e8afd041e 0x38406782b905c2 0x75c0cb8123024a 0x99414e818d0302)) (q (w 0x5bc295840704d6 0xc741434b0195fe 0x2592581cafd15f6 0x2c0c2a98ad50be6) (w 0x2bf42a94b0395fe 0x18dc318831d0be6 0x2c0e2038b03084e 0xf0c2e6854114d9))) (q (q (w 0xc7430480570c66 0x19bc57a87210d9e 0x18d2536c6af0dca 0x2032582c31d0c12) (w 0xac2583c8a50c7a 0x1542584c2c115ba 0x15045664b0b8822 0x2c3e56a81c4961b)) (q (w 0xf0a588c46d07a5 0x109c3184b138102 0x2b1258ac5090a56 0x89430a4ac58b32) (w 0xc741a04b178b52 0x152630685489633 0x29aa4b8c9710c29 0x12c1b24b1b819e)))) (q (q (q (w 0x2c7e22883c4963b 0x24be2d4892f162d 0x49258bc0ff0e21 0x2c860378aa514ce) (w 0x76a591c1630ed9 0x35c2424b25806e 0x843884b2781ce 0x19b2594c01b004a)) (q (w 0x2c54191466d844e 0x7645528b0e9657 0x1a4c3468191045a 0x2c3e52586bf0d86) (w 0x16c40408a6f1629 0x132426c8a530dc2 0x1acc3658717060e 0xc8c525864f0d36))) (q (q (w 0xd0c1a282cd161e 0x71434886d494df 0x2a945278ad51526 0x64411681d915e6) (w 0x293e525834514de 0x29be0cb807703bd 0x7143448b2b0d5d 0x2b542a985f3154a)) (q (w 0x29a40c8822d03b2 0x134c1668a4b161e 0x2a4e26284d509a2 0x191408f80d50bfd) (w 0x1acc240847f1642 0x8142ce83070aa2 0xa7454985990b3e 0x29bc16682e11496))))) (q (q (q (q (w 0x1c9223fc4d509a6 0x6ec0ee4a938202 0xc443da89e2954b 0x49453381de93c7) (w 0x2bce0c48b1c94cf 0x2045258abb14a5 0x29e64038a7894a7 0x114c073864b0de1)) (q (w 0x2a6c037807b15ae 0x299c1708a8e9577 0x2b4c4e08a8d1576 0x195a547c4251536) (w 0xc1a587c4050812 0x201437783450d6a 0x2aec229820d040a 0xd143af46b580f6))) (q (q (w 0xa7435a8a6705c2 0x1bc422946b595a6 0x11d4037807b0c96 0x1ad40778485024a) (w 0x14a42128a8f161e 0x292c5698a9b0a5a 0x166402a8a428d6b 0x48c0ee8a9b0906)) (q (w 0xf1458784490cae 0x77c0c0812501e6 0x173232bc08106de 0x10144f44a438e46) (w 0x92c53949e995ca 0x292c0ec8ac50aae 0xc7c5344a73859a 0x2bc4229851307c2)))) (q (q (q (w 0x1acc35b86e90de6 0x292c5398191060e 0x712289c2cd084a 0x1a5c2a086e98d16) (w 0x76456285550496 0x1bda539c3431496 0x102c04c84530cce 0x4c1ee84528817)) (q (w 0x12ec09786750de6 0x47c205814501a6 0x29cc0c682b901c2 0x1ec4f4851305ea) (w 0xb841668a6700de 0x292c14e83450686 0x14b4294842514de 0x16642ce8550828b))) (q (q (w 0x102e304863287bb 0x1d9225dc6570d69 0x1c742d7451382c6 0x1ca42e646578dc2) (w 0x1ad617b89248ccf 0x1bde1aa8af90be1 0x2942492c6030c2d 0x2b4c1b783c100ae)) (q (w 0x2040918125019e 0x296c1f649e98b0e 0x299e0678b1b0caa 0x147400785031559) (w 0x9ac2f9854112ca 0x65c5378ab50aaa 0x15c211844d14ce 0xda443783c1078a)))))) (q (q (q (q (q (w 0x3844f4884f092a 0x12ac0408123024a 0x1e5c14e851b107a 0x161c3fe8867102e) (w 0x136c3b44a6790c6 0x2a3e1738b1894e7 0x2ad6132826b0d35 0xd0c17b831f0cdd)) (q (w 0x2a3c55a83451577 0x135c2638b150dc2 0x2c045814af98c02 0x9ac13285870a56) (w 0x48c53681249603 0x2abc56581d7032e 0x29b613582650b0e 0x29b2565c4d90ed1))) (q (q (w 0x2c0428e84af0a12 0xc7c527451d95f2 0x2be4565851d0686 0x219c40b8797053a) (w 0x293e23e85870ffa 0x2aea536c31f0685 0x24445438a71001e 0x109443388170f2e)) (q (w 0x161c29485030a5a 0x15044324abb90c6 0x1b3636684050aa2 0x2aec0a28271155a) (w 0x14a429684250a06 0x205c23e886f149e 0xebc43185870ffa 0xc7c23f4a4f94ce)))) (q (q (q (w 0x134428e83450686 0x161c43388170f2e 0x9c42128ab888ff 0x12ec294852d161e) (w 0x213c4378a5d08fe 0x205c53383af149e 0x218c2c387fd10ce 0x102c58685cc88ff)) (q (w 0x3ac3258727063a 0x1b94370866f019e 0x2042268123024a 0x1b3413582650b0e) (w 0x205c3cb8271155a 0x140c296842510ce 0x161c3fe84c30a52 0x51228ec76908fa))) (q (q (w 0x11f43b4851d14a6 0x5162c387fd0986 0x27a425d8b0f1545 0x140c0a2884f15a6) (w 0x14b4212886f1576 0x1ff423f84c30a52 0x218c2c388170f2e 0x6c010872c828b)) (q (w 0x198a23fc869004a 0x1da4069807b152e 0x3843258125023e 0x1e5c14e8ac11642) (w 0x29bc1708333102e 0x3c53885a90dca 0x14b448886130a06 0x180458a8a730a52))))) (q (q (q (q (w 0x5144378867102e 0xd42007c8630b0e 0xd42069c2c10652 0x147616084bb8656) (w 0x2bb428e823715c1 0x21b431e831115be 0x3e0e88145001e 0x3e00781630ed1)) (q (w 0x184a0a2c6c30645 0x113429646638b4e 0x27a604083c48d9b 0x287a527c2f90ee9) (w 0x230646080ff1302 0x76a50fc2e50681 0x2c143374a538376 0x11ce239848294cf))) (q (q (w 0xf02007c00f10d5 0x15042aa4a7386e6 0x2ab639385cc9547 0xd5255dc4090c25) (w 0x1bda565c29102ea 0x18f4148846d02ea 0x32c0a580c48def 0x1164231882095c3)) (q (w 0x2c060b1877495f3 0x123c24884190725 0x13ea00bc01701fe 0x109429443f987f2) (w 0x132426c8ab88833 0x249c2dd86209607 0x162453d4b198442 0x2c7626d852894f7)))) (q (q (q (w 0x2c8628485030dc1 0x2cae28485030dc9 0x14b2596c4490a55 0x13443664b2f8986) (w 0x227c0128a7c8d9b 0x2cc60e9855494fb 0x188a599c4d30a51 0x97c4ba42ab8556)) (q (w 0x5d451a89f713b2 0x2766227852c84bf 0x27de144827f0441 0x25da51ac1890565) (w 0x9a4bbca4705c2 0xa443a74a478202 0x2cde17c8340966b 0x23ce479839507a9))) (q (q (w 0x1242523c0ff148d 0x28f415a4b3981fe 0x2cee3008630947b 0x48a58fc07d163d) (w 0xbdc1a24b3d80e2 0x2d062a68482967f 0xd0a09bc13702b5 0x169c2a8415b95a2)) (q (w 0x106c1c94b4386da 0x2d1e1cd83bc968b 0xe9a56dcadb0a55 0x1b4c38e4b4980b2) (w 0x2d362d7837b1697 0x2d3e242822d0072 0x22ba2a6c54d08e5 0x14b2457c5a706ea))))))) (q (q (q (q (q (q (w 0x2ac413944198832 0x109c211856e9563 0x173a56dcadb16a3 0x9bc1a24b538e42) (w 0x2d5e115819e96ab 0x2d661bb80f30911 0x18525adc5c50ae1 0xfcc27c4b5d85e6)) (q (w 0x1c5c2d744f989fa 0x2d7e1c281b689fb 0x28a4d6c16d1359 0xf606380c9007a) (w 0xafa5b0c1691325 0x115c29e4b63820e 0x18ec30f4b658a2e 0x2da627f849c96cf))) (q (q (w 0x27d25b5c5b30c3d 0xe744ae49dd93ba 0x2db62d2855e92bb 0xafa5b7c5b50be1) (w 0x18f44ee4b7180ce 0x271e17089c693bb 0x2dce3e1857f0f99 0x2d7a5bac63d0f79)) (q (w 0x111c1e94b5f870e 0x1914365837a96ef 0xadc4c081b696f3 0x17062e0862496f7) (w 0x6ec4f7c9ef114d 0x22d418d8107057e 0xe742bf88ab16fb 0x2e065af849496ff)))) (q (q (q (w 0xafa5c1c4470bd9 0x42c32a4b858376 0x1b941f688350212 0x10b62168432970f) (w 0xd3a219c3690919 0x3025c4c17504fa 0xe1424640c18086 0x12945c04b8b894a)) (q (w 0x11a42f84b81856e 0x28de0bd8a36971b 0x2e3e26385010a51 0x19b617b866d0689) (w 0x12125c8c4690a79 0x1cf25c9c4af096e 0x111c23783bf00fa 0x12821dfc35d06be))) (q (q (w 0xd841af88fd022a 0x3d4243473d86ba 0x2e5e1ae8361172b 0x27f61a880d313f9) (w 0x1d82472c2c711c9 0xd845ccc48701de 0x18042ff4b9b86ba 0x1234024848e973b)) (q (w 0x29160b18a44973f 0x14b25d0c2f913a1 0x134c54d4ba382c6 0x2e9e076811e974b) (w 0x5bc08f4ba982c6 0x2d862838b609757 0x2eb631d846f0a75 0x15525d7c469101d))))) (q (q (q (q (w 0xd7c48c4bb18b0e 0xd7c2504bb386c2 0x3e44854bb586c2 0x2ee62c583c0976f) (w 0x2ec25ddc35d06be 0x2ec61b1835d032a 0xac25dec6410a75 0x2eea5dfc1ab058e)) (q (w 0xe3c2494bbb8102 0x2f0e1c284909783 0x204a1dfc3bf175d 0xbc41a04baf9736) (w 0x2f1e5cb8812978b 0x206a5e4c07d0249 0xbfc4614bcb9766 0x2f3613883429187))) (q (q (w 0x14fa5e7c4f10929 0x13fc29a4bd188ca 0x2f5614785ee97a7 0x2f5e4118579103d) (w 0xbe45ecc1610681 0x2f7614685f097b7 0x123a5efc07b0249 0xe1424a4be19542)) (q (w 0x2f965dd880e97c7 0x14f25f3c1650689 0x145c29b4be98a2e 0x2fb631f843097d7) (w 0x2fbe1ae835f0781 0x2fc61b183611739 0x17a25f9c2f30545 0x1e1c5584bf58872)))) (q (q (q (w 0x7442ca4ab1904e 0x2fe60b4834097ef 0xd8c1ae85790aa1 0x18bc24e881697f7) (w 0x173a5fec36106be 0x246441b4bff849e 0x300e1b0835f1803 0x205a602c23b0365)) (q (w 0x15fc2b94c039806 0xd8c1af81bb1046 0x30262bf856e980f 0x2ac2605c36306be) (w 0xd0c1a0829505de 0x2ff403e81170bfe 0x302c1e086290b92 0xd7c41b88230afe))) (q (q (w 0x2eec1b1835d06c2 0x303637a868e9817 0x206c2528c0b101d 0x12745cb88131806) (w 0x205c1af83610942 0x302e31488369807 0x2b241a082cf158d 0x2b1e00888270f0e)) (q (w 0x9ac1a18bfd0645 0x1aac34686bf0386 0x3456382030d32 0x204a563c24f0022) (w 0xf04243880f094a 0x5bc08b81131036 0x15cc60585ff158e 0xd741b0835f0ade)))))) (q (q (q (q (q (w 0x129440d4ac786c6 0x20dc24385071026 0xb0c0d582b701c2 0x15e440787bf103e) (w 0x1274563857f0b02 0xd741b0835f0942 0x208c60187db102e 0x2ff616182b4958f)) (q (w 0x300e16181ab056d 0x128460381071451 0x205c162836106be 0x2b1c3fa8bbb0f7e) (w 0x205c600881a958f 0xd7c563880f094a 0xf42563cbaf06c2 0x9438a4baf8112))) (q (q (w 0x300642c80210036 0xa0a603c1ab0565 0x17c1d6428384ee 0x302e1e783d9087a) (w 0x28741ce81d50781 0x104425783ec981f 0x304e02581b29823 0x15bc2b9824f0385)) (q (w 0x305e08b852a982b 0x3ec32a4c198786 0x3fc06f4c1b81d2 0x26ee06d89ba983b) (w 0xcbc49385c10441 0x118401045c18662 0x19546084c1f88ae 0x185c1528615006e)))) (q (q (q (w 0xfc0f94c218546 0x20441524c23808e 0x309617e86169023 0x186a613c4f111bd) (w 0x30a617e82a30456 0x1e7a615c4230751 0x16042bc877b1806 0x30be0888704985b)) (q (w 0x19a2618c23303e5 0xe742b946698102 0x30d618d83409867 0x30ca61bc0e1135d) (w 0x2442619c1870306 0x30ee2498c398986 0x1e3c334858f0ef5 0x1e5a61ec5770b1a))) (q (q (w 0x61c0c285ff08e2 0x11dc1d34c3f8c02 0x15c42b985c70d52 0xde436586d70f46) (w 0x1e7c54285550b4e 0x6140c18c3d0bfe 0x61c0c0800b000a 0x18042bb87a70f0e)) (q (w 0x20e2002cc3f075e 0x30cc3cb400b8202 0x1461fc78f0f46 0x5a458e40058aee) (w 0x1600287b69883 0x6940f7863d13f9 0x1ea40bf831115da 0x7be16180050f66))))) (q (q (q (q (w 0x27f62bb8593187d 0x1e8c37a8adb08a5 0x5bc29585b10e3a 0x1ec3348201030e) (w 0x15dc0c0818303b6 0x277455389b88403 0x1ecc10387a902fe 0x8043c182c10f06)) (q (w 0x154c283807b081e 0x3c52581db0aaa 0x1dec3db8c3d0f3e 0x61c0c0818313fa) (w 0x76a100c0050aee 0x1ccc0c0818300f6 0x1ea40bf863f146e 0xb040f7877b040f))) (q (q (w 0x1e6c00287b30aee 0x2d6c2f641ef8402 0x1e7c2a985a50f46 0x61c0c08183187a) (w 0x9c4399846f0aee 0x15dc31d8a4b04c6 0x8043cd80050f66 0x1dea002c1ef0f06)) (q (w 0x7e2002c00513fa 0x7be61781a9007e 0x7ba100c161023d 0xb0c00280db057a) (w 0xaf60b6852a83df 0x11a4399879b0a0e 0xa342f5844708da 0x15c42d2878f0b8a)))) (q (q (q (w 0x61c0c18a851866 0x1ebc0d5879f0af2 0x1e8c3cb87b7000a 0x25d419488f69373) (w 0x1ea40bf89b90566 0x7f24dcc1ef0586 0xd14092826300d6 0x384002875702c2)) (q (w 0xacc17089b90f06 0xcc415f49b98586 0x1c12553c1c713fb 0xafc16f81cb01ba) (w 0x6945538221065e 0x7bc4dc8047055e 0x7be16187a902fe 0x12942aa85850f1d))) (q (q (w 0x1e4c249848f06d2 0x130c26d84e10f36 0x249c3d987571222 0x61c0c087a902fe) (w 0x43c61749b985c2 0x26e40e38331057e 0xb0c15a82b70352 0x1ebc0f78c030f3e)) (q (w 0x2d7c24941ef8f6e 0x19a4488878f0986 0x1d5c4e887930ef6 0x7bc4dccadf0f66) (w 0xad417087b7056e 0x27463d787a3185a 0x2d6e2e289fb0e65 0x292c2b8826304e2))))))))) (q (q (q (q (q (q (q (q (w 0x61c0c189d10f06 0x30b410881ef0ef6 0x28ca4e8c7af0f46 0x3142f583d30ab2) (w 0x1e3c1cb873308da 0x19a42b9827100d6 0x6040c18a4b03b6 0x1e0a617c77b030e)) (q (w 0x7bc0028c2f1372 0x94c3d78c2d05c2 0xad4108825b04b2 0x27443d187b7056e) (w 0x1ec1318b5a9373 0x41c0908a4b0ae2 0x26e407081870306 0x7bc3bd87a30b02))) (q (q (w 0x1a24e8c9fd0f5e 0x2d6e2b9806b072e 0xda41cb8b110e65 0x1ac03d8b118f1e) (w 0x76c33484870ae6 0x61c0c0818308e2 0x3fc3824c2f8b02 0x73461787930202)) (q (w 0x3843d1879713a2 0x1dec00287af1372 0x2d6c09249b983de 0x60c08f81070156) (w 0x1c140b081cd030e 0x1e0c08080ff0eae 0x16044dc80e10582 0x2ae0f7877b0f5e)))) (q (q (q (w 0x15cc138806b1621 0x292c0ed8669090e 0x1604055879308e2 0x140c381810306) (w 0xb043c181ef0ef6 0x1e8c3d789b901c2 0x18043db40ab8f2e 0x1ecc3c984710bfe)) (q (w 0x2b543cf85b3070a 0x11b42f583d30b4a 0x1ac1cb85c50e66 0x15cc2b8826304e2) (w 0x6140c18a4b03b6 0x1e3c382c1870302 0x1dec0028c2d0cd2 0x1e0c3cb80ab03de))) (q (q (w 0x1e8c3d789b90582 0x1dec2c087a28157 0x127a3d7c7af03de 0x1c143d148db91b6) (w 0x15543cf47058f06 0x12941ec8369070a 0x61c0c084710f26 0x1e4e5ce87b28f07)) (q (w 0x19a43c780050e09 0x1e7e0f7877b0f5e 0x11ac3c182070f25 0x1d5a103c187030a) (w 0x2b6c29585291606 0xc6c1a7815d0f46 0x1e9c3c381870c6a 0x1ec3348a4b04c6))))) (q (q (q (q (w 0x1ebc0c0818303b6 0x25d416081ef0ef6 0x1edc0bf80ab0f52 0x45c5318624830f) (w 0x17d4300849f0f66 0x81c3cd8507030e 0x1e7c16089750f6e 0x2ac00287a902fe)) (q (w 0x1ccc334878f00d6 0x6040c181db00f6 0x1e0e0f7877b0f5e 0x45c2ac8b770a55) (w 0x246424f8a61072e 0x141c0c385f5150a 0x25d43db82070f36 0x143d4817f0582))) (q (q (w 0x19a43c7806b0156 0x60c0ed807b0e66 0x7bc3bd87af0302 0x1c9a055c7830b4a) (w 0x2c542e684530dea 0x14ac29484070c62 0x1c120bfc50702de 0x19a43c780050156)) (q (w 0x1e5c0f7877b0f5e 0x2ae06e82de800b 0x11ea0c1c40f0779 0x106c1c841878d62) (w 0x1804283863083df 0x11ee26988be840f 0x25da2acc5af0c29 0x301a334c36f0b0a)))) (q (q (q (w 0x492382c2c70612 0x3b43ab473382be 0x143bf8181054e 0x5b42944005830a) (w 0x61608984a28303 0x7f23abc3850925 0xb8447d41a7834e 0x1dfe07089cc8ef7)) (q (w 0x277a3c1c13101bd 0x181c2ff427984f2 0x1e3e20384e88f0f 0x14fa3c9c5071285) (w 0x24623cbc469094a 0x1e6e58a84230bea 0xe423cfc16f0689 0x11942f843918096))) (q (q (w 0xd8c2a147a38b72 0x1b8e1b186e28a87 0x2062373c3630dcd 0xb0c41c47a7894a) (w 0x1ebe2bc8a1a8f53 0x2c323d9c5791425 0x166460847b78af2 0x1cfe277873e9033)) (q (w 0x2b5247dc4a51445 0x8c46049438af2 0x22be26e88ae9183 0x198a4bbc2c113e5) (w 0x18fc51b4663880e 0x24be111892e9373 0x2e021fcc3ef07f1 0x13744e049cd9302)))))) (q (q (q (q (q (w 0x27462038b0e9383 0x21fa4f9c40714e1 0x1d2a50dc5810b0e 0x2bb251bc7490af2) (w 0x13441f64a4b834a 0x150449c4a71898a 0x140758a769273 0x2a165018b7294ef)) (q (w 0xa9a587c5791271 0x1bc0ed4b11833a 0x145bc4b5b8382 0x2dde53f861e96e7) (w 0x1c725bcc2810e75 0x17144a04b818dea 0x301e04081209283 0x2912608c46b0a7d))) (q (q (w 0x4242504a458102 0x30be1ce8c2d88f2 0x14e429d84690951 0x9cc55886a29867) (w 0xe742b746a3800a 0x2ca261ec5411563 0xc7455a4b299106 0xae417083450682)) (q (w 0x58409280e114ee 0xc543134c3f800a 0x129429a4c438b76 0x13c0e14c4588d2) (w 0x48c0678abe988f 0x127a624c005024a 0x161c3eb4c4b8212 0x4241d18922989b)))) (q (q (q (w 0x248e00288ad093a 0x313e35787070a21 0x120a628c837113a 0x19545b983ed0996) (w 0x25a42414c53800a 0xe435a4c5589ba 0x1424284830c2e 0x315e11181a28d6b)) (q (w 0x136c22881670a59 0x1cc426d875298b3 0x154411585b098b7 0x317e2fc8c5d8aaa) (w 0x8400d80250e69 0xb1415f4c618e9e 0x3d43d64c638656 0x319e17b861698cb))) (q (q (w 0x2eba5aac16b16a9 0x142c3184baf870e 0x1b7c1d44c698c0e 0x142c286866e98d7) (w 0xa544594c6d800a 0x14ac20385289167 0x2596002896498df 0x20524f6c00513d9)) (q (w 0x145244815800a 0x20ae002882a9493 0x4a322c0050c89 0x143244013800a) (w 0x195600286548c93 0x1942325c0050c95 0x1434d4651800a 0x1a76002869c8d37))))) (q (q (q (q (w 0x193a34bc0050d2d 0x14349464f800a 0x83e002820e8d27 0x2b5a41ac0051069) (w 0x145284ad7800a 0x299e0028a6694a3 0x2b22337c0050cdd 0x1455a4ac9800a)) (q (w 0x2ace0028ab2956b 0x2bd2534c00514d1 0x145354af5800a 0x2c6e0028b1a94d7) (w 0x2bf255fc005157d 0x145c34afd800a 0x20460028810970f 0x306a610c0051841))) (q (q (w 0x1ac437f4005800a 0x244a638c78f1837 0x194434d4c738b1a 0x194434781c298eb) (w 0x1c8a63bc0cf159a 0x10ac1cf85cd0c96 0x1f1a63cc8a71232 0x17aa63dc863032a)) (q (w 0x103c2d84c7d8ba6 0x6542a089390aa6 0x8f411885ea98ff 0x20c32286589903) (w 0x68432886828cb3 0x1a5c34581c29907 0x6c0108788990b 0x179a643c877004a)))) (q (q (q (w 0xfb2644c5b908c6 0x16cc2f84c8b8caa 0xa9a647c469191b 0x1040fa4c91832a) (w 0x3b43b34c9383f6 0x1aa437d84e4992b 0x180415287f2992f 0x127264cc6170bee)) (q (w 0xc5a64dc50d0732 0x51210cc2110432 0x66c1514145841e 0x327e16182b2993b) (w 0x328628285010dc9 0x26a2651c2490b99 0x322a652c4e101f2 0xfc1e84ca786d6))) (q (q (w 0x2a01fc387092a 0x4042494ca98586 0x32b614687d09957 0x16842d184690bcd) (w 0x156c1c8855c995f 0x226a1c8c5a107ea 0x168426184d30c4e 0x32ce26d87729963)) (q (w 0x1b2a65ac5a10c41 0x6540ef4cb78c9e 0x1b9436d83a89973 0x32b62c08cac9977) (w 0x156a59ac07b1669 0x32fe2d08cbd870a 0xa446308a0b108d 0xda41fa83ff07f6))))))) (q (q (q (q (q (q (w 0x16842f384470ab6 0x13542964a0b8b46 0xfec643877302ce 0x330642c83ff07ea) (w 0x3302661c16d0a59 0x111c5058caf197e 0x1f442d085a30bce 0xffc1fd829118c2)) (q (w 0x6344f24a0b87ea 0x11442d081df078a 0xe7423f445180fe 0x6342b183690782) (w 0xffc1fd83f503be 0x1634423807f0b42 0x31843e882631416 0xfd41ff83fb0522))) (q (q (w 0x211a4f2c897195a 0x1222228c38508a2 0x114442c84d31586 0x156c2ae83691826) (w 0x178c1a68c871136 0x98c4f286410c7a 0x31843e885a1042e 0xfd41ff83fb0522)) (q (w 0x482228c897195a 0x114444149e581ea 0x282e0728abe88a3 0x1f42561cb3503bd) (w 0xffc23f4b35966a 0x1fb2656c3f507f6 0x2cd40ef81950582 0x11443e8857d04c6)))) (q (q (q (w 0x15f41318ac2995f 0x211a561c7d108a2 0x216443b8c0f094a 0x1dcc4ea84db0a9e) (w 0xb8407089110c2a 0x18042be82b3056e 0x2bb444d4cc1831a 0x6da660c18d1982)) (q (w 0x33045614cc5947a 0x1f44228889f195a 0x13845cf88589983 0x278c48887730986) (w 0x2e7e10d8a3d05c2 0x21646078797108d 0x136c270854f10ee 0x24443b986150986))) (q (q (w 0xd341a586011586 0x2bb4159889b05c2 0x85c6608b9f036e 0x1f44228857d0a8a) (w 0x77a1a5ccad113e 0x6542be8263166a 0xd2c3f687d108a2 0x3b43b9434b995e)) (q (w 0xa341a5434d854a 0x11460bd853e8697 0x1f42561c0ed0551 0x31aa59ac1eb12d6) (w 0x1a743334b9f8caa 0xd2e1a5888c981f 0x226c10d89e31969 0x1574609855a98d7))))) (q (q (q (q (w 0x32b62d082171827 0xb8417c8cb51135 0xd2c4038263068a 0x3306147874e995f) (w 0x86c44188e10ab9 0xd0a470c5a1043e 0xbc43b94cc782de 0x332e05180c29993)) (q (w 0x3336147816b0e9d 0x201c131816b0685 0x201a660ccc10696 0x98c1a2834b199a) (w 0xafa666c34b100e 0x1fb416182b5133e 0x333417083371992 0xd2c4038cc10636))) (q (q (w 0x27fe4ff8492933f 0x33244034cc1831a 0x111c49b4ccd8696 0x168c14785e70e9e) (w 0x24de1a588070b42 0x1272667c037033d 0x8b42a94cd188ee 0x5843b94cd38452)) (q (w 0x335e45888a699ab 0x336614a82971491 0x220c22a854116a1 0x1014325855f0de2) (w 0x7040c6803b06d2 0x2c4c0ee81df0782 0x20a42d08081185e 0x1604446839d04c6)))) (q (q (q (w 0x225c4238869111a 0x85c1a58293015e 0x2be4cf87d10436 0x2b2266dc6550dbd) (w 0x39c308833f063e 0x23f411585ff0906 0x15042a8855508e2 0xe1c4418859161e)) (q (w 0xeb41e983690712 0x165c1fd80150112 0x201c44685810c02 0x337643482630696) (w 0x216447e80ef0ee5 0x15741ca4cdf894a 0x1dca670c5a107ea 0x220c49c87ed187e))) (q (q (w 0x7040c68ce1197e 0xf5c03581dd03be 0x20a42cb836919be 0x201c446858104c6) (w 0x2f6c3b94c3f8696 0x2f429781590636 0x43c61f83d3079e 0x5dc1fd83ad0d92)) (q (w 0x33741a5880710d2 0x2140528cca8a5f 0x2bc0bb8cdd0a5e 0x11bc2f3863b1136) (w 0x16841fa85a310ee 0x1f4410d82170526 0x2be1a58897133e 0x24643d784791491)))))) (q (q (q (q (q (w 0x1a2297c8290b2e 0x30fe04280a50222 0x192c50985c90d2d 0xe9436480cd1492) (w 0x65c2978397187e 0x220c2a085550322 0x20a42cb8cbf070e 0x2c1410d82170526)) (q (w 0x22343e885810a0e 0x201c0578897133e 0x1dca297c3690696 0x2bc297885916c2) (w 0x24a2297c34b100e 0x129c36487931376 0xf3c05e80bf0112 0xa4c23683d3187e))) (q (q (w 0xfec28c821b042e 0x2bc4cf851b07fe 0x21a4297834b100e 0x2fe18d8136817b) (w 0x246400e80a51162 0x2f41cb83ad00ca 0x87c43485190a0e 0x85c14983ff07f6)) (q (w 0x146c1a5899f0436 0x64c0ef4065815e 0x77c01b8b86817b 0x5bc0408c6f024a) (w 0x17d423b86310b8e 0x211c4348507114e 0x225c2c080af00ca 0x201c13188290b2e)))) (q (q (q (w 0x267c3e8888d0696 0x2be1ce89ee80cb 0x227a09bc2290689 0x132c309406580ca) (w 0x13cc5b5452f8c06 0x24a60408cb88d93 0x32ba4cfc08103bd 0x1dcc1a5880702c2)) (q (w 0x2d8a032c0650bc6 0x7a40e749bb8636 0x7842ae41e980ba 0x27be03285a103d6) (w 0xaec5b1c2b30fd9 0x5641708cc9031a 0x5dc19f81d900c2 0x21dc3e88293039e))) (q (q (w 0x27bc08384ff0c5e 0x17e4503849d1232 0x28742b985751106 0x98c10d8217073a) (w 0x201c44f80650376 0x2234423857f0696 0x184453442bb90d2 0x2c146578345187f)) (q (w 0x165c283816f0f26 0x32be1a5880704c6 0x21dc65cc1771995 0x6442a885c9195e) (w 0x220c2a08b0f1426 0xf5c1b483850bc6 0x11b40f483f507a2 0x19c00a82170526))))) (q (q (q (q (w 0xaec43481cf00c2 0x1940dd81d90436 0x1f442c0834b04c6 0x2fc1a143d7911a) (w 0x129443b851902de 0xffc1fd821f07ae 0x741a5880704c6 0xaec0e7806100c6)) (q (w 0x18e44f821b00ca 0xb846648c9f0fd9 0x784131816f068a 0x194031834b100e) (w 0x21dc2528824817f 0x220c3d78397017e 0x6ec15d806313de 0x223410d806503d2))) (q (q (w 0x98c490877280c7 0x2d8a05fc34b100e 0x98c1a280bf05c2 0x1d3c0b581e103ce) (w 0xd2c4038065051e 0x7a42378cb8817f 0xfd4030834b0526 0x2fc0e78015042e)) (q (w 0x2fe43b80650436 0x1940dd82631669 0xe4444688470afe 0x247c2ae421f80c6) (w 0x98c2d088e10fa2 0xa4e2a280650376 0x163414989ef1959 0x27bc3e8421f843e)))) (q (q (q (w 0x87e446821f0b02 0x21642f28cb1126d 0xda41e980bf00c6 0x98c666879e8527) (w 0xaee1a58807017e 0xd2c403816f017d 0x86c0f482928723 0x87c44187af072e)) (q (w 0x1940f581bb111a 0x7a447e886883d3 0xac4070806310b2 0x79c0f082bb0fda) (w 0x189444d41e980ca 0x211c4ab84c309a6 0x168415880e103d2 0x87c441806310b2))) (q (q (w 0x79c15d87ed017e 0xd120f3c06503c2 0x98c0f382e10722 0x201a0f3c34b100e) (w 0x14a20f4c34b02de 0x1ca453885cf0c5e 0xd0c12882cd0d3a 0x7640c881e9068a)) (q (w 0x20a42cb81e70fa2 0x10ac031885904c6 0x2fc2bc87af1426 0x87c441834b100e) (w 0x225c03281bb111a 0x196300861480c7 0x1a3a05fc3771245 0x7a660a81e78ca2)))))))) (q (q (q (q (q (q (q (w 0xa8a0f5c4c713d9 0x58c092421b832a 0xa4e2238b12843f 0x2ac215dc1630ee5) (w 0x14921a5c8a70bf2 0x17f445343918a0e 0x65c1b9855487af 0x146607a8a0a87ff)) (q (w 0x121a1a6c2e10699 0x32cc29645e386de 0x111c43b82bb0bcb 0xd3465a42bb98d6) (w 0x20962838868869b 0x1d3c0b688e18a56 0x17b448fc44708da 0x24de03185a10b46))) (q (q (w 0x141c3db819d14a1 0x3b4295811f0552 0xb8414b877302c6 0x21dc4148cb5069a) (w 0xcac1ab434d912e 0x27be486877292af 0x220c3f6834d1136 0x17a4223858f0576)) (q (w 0x168c2f6889f10ee 0x21a215dc0630b42 0x1f44589834d873a 0x24dc42382bb1417) (w 0x15dc403889f10ee 0x168c2f684470bd2 0xaee44680630b42 0x1f41a6c34d0785)))) (q (q (q (w 0x11bc42389378e9e 0x111c44682bb08d2 0x168c2f485ed0aee 0x149215dc0630b42) (w 0x165c59586e5098e 0x247c2f54b359052 0x247e2d085a300c6 0x2dfa334c4d30cd1)) (q (w 0x27bc3f64b638a0e 0x2dfe5b1886893df 0x31ae44b888d058a 0x18f444d89ef113d) (w 0x27be403864110ee 0x22342bf8c6b1415 0x17ac223891f108e 0x227c03185a10b46))) (q (q (w 0x18f444d864110ee 0x2c4248fc897100e 0x2d5c2a84a0b81e2 0x32cc4884b578aaa) (w 0x3946454c6b85c2 0x32be14a82a2995b 0x227c44b82c116fd 0x226c4f7888d100e)) (q (w 0x201c32088770c7a 0x14242e3863093df 0xa9c078837896ff 0x2a645594cb19306) (w 0x1dc4d38a6f02da 0x32c414a82970c96 0x227c41485970d9e 0x131c0c04cb3832a))))) (q (q (q (q (w 0x2cd459586e508a6 0x169c2d48cb30de2 0x654587894316b6 0x18045bf88290b2e) (w 0xaca0c0c89f112e 0x1fb463582c1198a 0x220c3e8888d0302 0x27bc423858d0b26)) (q (w 0x21dc44d891f0aee 0x227c15d86410c7a 0x17920c0c217100e 0xe458d42bb82de) (w 0xccc28d86428bcb 0x201e0c086f18c16 0x223444b857f0699 0x111c237874f00fa))) (q (q (w 0x18c2d085a30bd6 0x3d41b78902869b 0x24be4978c74923f 0xf0c03c807103d1) (w 0x20a4434839d185e 0x30524f7c54103a2 0x1c41dc8455181a 0x15045a88b4300fa)) (q (w 0x17241b98c769637 0xe7450e8c3d0782 0x2c6c091812510d2 0x2c6e44185411052) (w 0x2cd61b784cb08e5 0xe7423b850b0939 0x27bc66a8b1a981b 0x15dc2c7888d1106)))) (q (q (q (w 0x21dc44f81d1069a 0xdc0678c74869b 0x49417b8059063e 0xd0c0ef8a8f0246) (w 0x9c40b5834512d6 0x111c2378b130e9e 0x225c2c588290b2e 0x193c38b4b1b8102)) (q (w 0x89c2d78a9918d7 0x244430a83450822 0x32ce54786010b2e 0xe4515856d0781) (w 0x76c0ef8a49066a 0xbdc3f682b9031a 0x38465982e105e6 0x2a3c0918125019e))) (q (q (w 0x162c0c088290b2e 0x15143e88081112e 0x32ce14b8a508fdb 0xebc2ca8cd50fd9) (w 0x227c3e88b1b0bd6 0x168c031818110ee 0x194455a47ed8b42 0x64413581de996b)) (q (w 0x2ade55b84549973 0x201c1a687ed1119 0x126c60a434d8302 0x21da3f6c5410f6e) (w 0x111c15dc4690576 0x16842d185930bd6 0x772403c84700c6 0x165c3288a49156a)))))) (q (q (q (q (q (w 0x1edc0678ae31052 0x225c09181251972 0x2ebc0514ae38a82 0x85e1fa8217094a) (w 0x248c08a84cb0909 0x11c44148597117a 0x1ab40848a5487eb 0xfd4285850d0dc2)) (q (w 0x22bc23889cb0bfe 0x2941d6821710b2 0x21a40bb80cb0192 0x1dc037807b0e9e) (w 0xfec5478ae300d6 0x1f4403188290b2e 0x85e44685410c02 0xfd608480e70241))) (q (q (w 0xfee0cb83770aa9 0x22be0e083a50f5d 0x85a4e5c50d07d9 0x1634441887719aa) (w 0x11a42f5889f0aee 0x211c40386f110ee 0x18c2d085a3069a 0x11bc3a742178302)) (q (w 0xd360b7816b10ee 0x17b422382bb108d 0xaee03185a10b46 0x168c2f68b1b113d) (w 0x1bc615d80630b42 0x131c26b84290dc9 0x1bc443b852d0a56 0x15c06780390c96)))) (q (q (q (w 0x2041e28123024a 0x20a42cb82bb1626 0xd3422385e90aee 0x18c2d085a30bda) (w 0x15dc22389ee8577 0x220c4468593108e 0x17b415d87d10b1e 0x16842d180630bd2)) (q (w 0x1dca10bc181042e 0x14ac571807b1606 0x165c2838793160a 0x220c2a08adb1052) (w 0x18c2f5888d0b1a 0x5bc42385a10b46 0x60444f87d110d2 0x85c44d863b10ee))) (q (q (w 0xcc2098af48577 0x2ec0ee812500a6 0x1424138807b0172 0x14b4295874f095e) (w 0x165c15d844708da 0x5bc44f87d11052 0x226c31d88770302 0x2232019c847042e)) (q (w 0x225c3e880330b02 0x130c51c88588067 0xe743c989350782 0xf14206852c80a7) (w 0x14c43440b9889a 0x162c09280e1113e 0x225c01987d10102 0x18ec43b818102de))))) (q (q (q (q (w 0xce44682171136 0xc7c150814114d1 0x77c05d82cd0452 0x165c1a28343024a) (w 0x1d3c3a0889f04e2 0x1f4410b846908de 0xd3422385e90aee 0x168c01985ed0302)) (q (w 0x187a029c0630b42 0x14c43b852d0986 0xcc2f68447069a 0x60403185a10b46) (w 0x2382019c2171136 0x164c029c5eb088e 0x18c2d085a3108e 0xdcc01b85548177))) (q (q (w 0x4943db80cf0c96 0x150444b88290246 0xdb4585852c8283 0x229c43442bb889a) (w 0x30521a6c5290962 0x1a3c0a080710772 0x14ac1a686e10dca 0x150456d82bb104a)) (q (w 0x5060b788290b2e 0x168c441858f00a5 0x1a8215dc0630b42 0x9cc03c80710c92) (w 0xaec0a0888c869b 0x5bc44f81d10176 0x2ee44d863b10ee 0x5bc05d857700a5)))) (q (q (q (w 0x168c31d889f10ee 0x14e44d80630b42 0x2ee223846f126d 0x2ec43b8141113d) (w 0x163c423888d1106 0x17a42f685770b26 0x85c01981d100a6 0x18c2d085a30302)) (q (w 0x14e18e840a8067 0x1942031c24f0d39 0x77205dc12500ee 0x12bc30941418496) (w 0x44c45f41818c06 0x42c32a4217915a 0xbac30a42bb8212 0xda447e44138c0a))) (q (q (w 0x134c10b8b328b2f 0x168626d8994842f 0x19522d1c2c506ad 0x494084810b0062) (w 0x1d3e1cf864a8de3 0x14ec29c846b0951 0x1f465aa80828ee7 0x201e18f831d0d35)) (q (w 0x31522d1c32b0b45 0x10ac1f6482588e2 0x211e23785ec9053 0xf0a42cc5f30ae1) (w 0x135c4ec486980fe 0x220e28083ec90ef 0x223612582510ae1 0x2f3244bc44707a1))))))) (q (q (q (q (q (q (w 0x6e40fb489b82e2 0x1bc0858120913f 0x14402c81dc91c3 0x201a49bc3a9126b) (w 0x27be1a289d985ea 0x30aa52ac03b03bd 0x8a434d4a6999b6 0x77c328824b059a)) (q (w 0x42c1a1834503ba 0x68a571c113022a 0x7740ec8119026e 0x19541d284a0826f) (w 0x12bc2394b038576 0x2c6e36a83ed06f6 0xe940ee804d1341 0xb3c19f4baf8382))) (q (q (w 0x154265fc6ad05a6 0x1b941ba84831032 0x22b425084290972 0x39c079847115c6) (w 0x192c65f85ff0b3e 0x3cc2388b030ca2 0x2ebe2a08baf01ce 0xd0c1a282cd187d)) (q (w 0x1ebc0898cb9037e 0x2a6c5da873d17f6 0x3bc5d7835f104e 0x17fc30789428e7b) (w 0x1ae465f8307033e 0x19441668cd30d06 0x44c3db8343068a 0xb5c25e419f8a82)))) (q (q (q (w 0xdd4585848285af 0x2c2e34c85fe8c1f 0x173a5d7c59f041a 0x74c50987af0856) (w 0x1c7c3948abd1286 0x142c5824bfb95a2 0x171c34d8c3f87da 0x250c0e98a130b36)) (q (w 0x194438f8bfb157a 0x22bc132826b1606 0x3cc0778761157b 0x11c42a0860f01ce) (w 0x74c2178a1297f7 0x132c2aa86e51246 0x11c434d8a870902 0x19442a0826504d6))) (q (q (w 0x2ebc07380f30c96 0x39c07984710026 0x2cc43d74cc98a82 0x2fec664835f06ba) (w 0x11c42a088af0c1e 0x12cc2ff4b31853a 0x1c0c65f84e717f7 0x284a664cb030ca2)) (q (w 0x332e2cd8ac503aa 0x10a427386fb0d52 0xfd445684a11726 0xd7414e8cc90212) (w 0x121c1bb8485081a 0x3336457854108e2 0x2b6649183a315b1 0x17fc2cf8cd587da))))) (q (q (q (q (w 0x11c45818651197e 0x19bc2d4894299b7 0x27b266ec1bf03aa 0x337e50981d90322) (w 0x337c0ea8ac519b9 0x150430085ff0532 0x1c1c66586ae99bb 0x12842148cdd0a22)) (q (w 0x336c08483f5115a 0x22bc2a084710996 0x4c5d78cd499b7 0x133408f81090576) (w 0x22bc66d8ccd02c2 0x10341ae829d0a82 0x11c42438377090a 0x33562158b3a999b))) (q (q (w 0x23b266ec50d093a 0x24c4498b05025e 0x5dc5d680cb09fe 0x18ec009874b0cea) (w 0x2244084810b00f6 0x2784266811f024a 0x21cc234876f02c2 0x12141ae84c3199a)) (q (w 0x24e238848706ee 0x1fb233ac16b0105 0x42449186490d12 0x584266811f0f6e) (w 0x24c3e787cd0eb6 0xddc242840d06ba 0x250a049c471090e 0x75c5c98429155e)))) (q (q (q (w 0x4241fa88ad0942 0x1214206835d157a 0x23b6238848706ee 0x192c5d78ad90dc9) (w 0x17fa55ec4710026 0x250c415860d0532 0x22b425081d70852 0x132c55e810907ea)) (q (w 0xd742a088af11da 0x121c1bb8485081a 0x3322476c26508e2 0x2b662388abd099a) (w 0x332635886ff09cd 0x24c2ed8a3b0c4d 0x494448806b0c76 0x130c3b7816113c2))) (q (q (w 0x33344398471090a 0x5dc5b48bac8127 0x1ec1e9874b072e 0x2784092889100d6) (w 0x130c234876f02c2 0x11c4242848706d2 0x24e66688730126 0x4240858b051969)) (q (w 0x222c27f88ad1126 0x10fc05283ac9477 0x1dba5b4c3d30192 0x28ec5d6889113aa) (w 0x23b43a5887302ee 0x130c14e809304e2 0x121c1bb848506ba 0x1c0c273409388e2)))))) (q (q (q (q (q (w 0x128424e82bb1726 0x1214243840d06ba 0x11a42534a3b88e2 0x139a65ac3d507a6) (w 0xf941d44ccd87ca 0x1b7c3818cdf89ce 0x49408582bb02c2 0xe5c65a806b0242)) (q (w 0x1c0c66f8a3a99c3 0x42c15d81610dbe 0x10341ae8121024a 0x337e2388485090e) (w 0xd7414e83f515b1 0x11c42428487081a 0x338e0bb853e95b3 0x2b643a0c74108de))) (q (q (w 0x23b466d8a310c76 0xd742618545053a 0x12a41bb8485081a 0x121c1b7883f08fa) (w 0x2b66457854108e2 0x28c466f863b0e81 0x11c424284c3090e 0x27543b24741907e)) (q (w 0x12a41bb85450e82 0x11c4243836f08fa 0x5fa049c09315b2 0x334c19185f30a82) (w 0xd14166830703fe 0x12720bfc16f198e 0x328429583079856 0x5fc47681d7158a)))) (q (q (q (w 0x1354269836f081a 0x192c092807b090a 0x192435f82bb0dbe 0xd7408486510d72) (w 0xddc0b7811f0216 0xa740498471090e 0x4240858abc8127 0xd740b084cd023e)) (q (w 0x11c42428487081a 0xddc2a0875b02ff 0x24c14e8471090e 0x23b64ea875a8e83) (w 0x24e04987410f99 0x257239ec29d0e7a 0x2cc439e47418102 0x24d4250473d8126))) (q (q (w 0x24da49ac2bb0caa 0x1dba4aec4a10852 0x328c2054a3181de 0x2cc62ce8bae95b3) (w 0x2b663918ad90d2d 0x2bd2492c4cb1249 0xe7c4e883dd095e 0x11c453d836f1266)) (q (w 0x28c2499c42901e6 0x1b9239ec0930e7a 0x31bc2948423098a 0x2ebe238852b093a) (w 0x328453889d10a59 0x4c5988baf0a0a 0x11c408582bb0c96 0x2cd41d44cdb82de))))) (q (w 0x2cd632a86df07da 0x1d6a672c5a90c29 0x1cf40498ce781de 0x27441ee8b348127) (w 0x2e7c53d836f1266 0x1cf607380f30852 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,959367887847760005),(7,1026920227353051177),(9,1805979735667294212),(11,8412688192242479177875),(13,1053962173398220933),(16,1053962173398220935),(18,1053962173398220947),(19,80273342496796),(25,235),(30,62871669684270893737582734),(31,66498890031625530464845957),(41,69826370871355),(49,15089936610131060293671),(50,69827377856572),(73,448185073570311969668955021377),(85,855787295843983507),(87,3837386689776091471910),(92,3837359658831538552840),(93,122406174390864111850373126),(94,3837161484502867968005),(95,1182079708640704669291150475479937378513600518),(96,53198824209243672341971077),(105,9445602263833614090415),(149,1270064574820999191),(155,48518931464355863955035419908725972996),(160,3837206520499544596488),(162,4649056922773817245740),(173,31435871794158843363450912),(191,17282053276055627442553565510956646404),(192,68726725271643),(193,4021858626415561875526),(194,423386198426525717),(195,2150158273189152981948456065581074),(207,741805673227817892937825602874016867861826821434378436612),(208,10773348923201055662084),(209,10773348927599370608644),(211,70124486732196270763475077),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(220,1026919682631049348),(225,1324083581899038726),(226,1324114368627269638),(231,95668787273862),(243,1328598175166021636),(244,2109625644049131934415444317880324),(245,21104030009139818081447655068085469228),(247,1067469673342738564),(256,35736074240020),(259,572025879535558743),(263,1806001728584532012),(266,8412562077158187901096),(267,563003286044205141),(268,105565801316527),(269,454896551270432809),(271,53328260268040),(283,1153060604975915181),(303,77379886400858658551644305),(316,7674633757517434462344),(318,8633945523490613641361),(321,8633945523490613698722),(323,69825498669118),(329,941309501624598569),(333,1751932144374407186),(341,9445872497403710840981),(349,1842020080779714564),(350,53332622835729),(363,36875705900513246224801843),(387,807167736690847856388574085126),(403,1053948428495978658),(421,4058752127208505663561),(422,1480779323962796200058799742124041),(429,80273342496835),(434,887298196832829572),(435,896305396087570564),(444,11953868503918762827780),(445,11953940561512800755716),(446,11953940565911115702276),(456,572010485164728400),(457,1026932878649892996),(458,1026937276964839556),(467,12027664488512367419398),(468,12027736546106405347334),(470,13826056326),(479,15101206595),(491,463922444504735795),(494,58830852235332),(502,15053020595190753755202),(504,923326993851793540),(506,47834460217352),(507,932334193106534532),(508,138553499295951),(509,3837377684775725506565),(510,986377388634980484),(511,3837377684774920200197),(512,119860593524899),(517,69826370846779),(521,68726724976693),(524,53332488609824),(534,38387453479846891496267846),(536,1153060607593291957),(537,120960776314949),(552,77379554481080115716956305),(569,50583642480708),(573,563003285574426644),(575,119860593524822),(605,1153027620096901296),(607,123160269275291),(636,138553499295956),(638,1747456585514975276),(649,109957672927265),(652,2804229396313730621446),(654,1153027620096876720),(663,68726725238869),(673,222108194734179),(676,37782953708079925550268453),(678,4021863141561068118101),(684,110016861820443817507520556),(715,108307734503444),(720,68725987065885),(721,1153027619291472032),(726,1639378441399468108),(727,1639370194458083372),(728,1639378441399271468),(736,76473192198297065136496802),(737,1135037413527748780),(742,1648378493358686254),(743,1648386740299874350),(745,16040706222),(753,454910297112125460),(754,207994783005536658841307095046),(775,3837377684775725842509),(802,1751936540138848260),(803,436895898602283028),(804,1769950938648330244),(805,1787965337157812228),(806,414377898519330836),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(811,269902968788186869195566759980),(812,178283314408939000453610389508),(814,3318025),(815,3350793),(817,563017030409265229),(819,1837529677708247086),(820,455616642962588512647180361801),(822,563000535318634528),(823,262470492037476332793191841836),(824,3186971),(825,3219739),(826,653654103805690740181764718596),(827,3318043),(829,3350817),(831,3252517),(832,3285285),(834,3350821),(835,3186983),(837,3252519),(838,3285287),(840,3350823),(841,1769972931565568044),(842,1787960941393371154),(843,1783483730447679532),(844,1801471740275482642),(845,1819512527466643500),(846,1842030525603495980),(849,1176501089039917271056484411686916),(851,3350833),(852,14352044320389790793794),(853,1769946542883889170),(854,1819486138784964626),(855,14499618272979467206722),(856,14794766178158820032578),(858,1393962650317358500624415881583126218140696582),(861,3350845),(862,3187007),(867,3350847),(868,1153060608197533909),(870,436895898267099168),(871,3252549),(872,3285317),(873,3318085),(875,3187015),(877,3252551),(878,3318087),(880,14942340130748496445506),(881,218259904036963),(882,14610298737421724516418),(883,224307217989731),(884,1787985130246430726),(885,3219805),(888,123615875099849318895640596),(889,3285329),(890,3318097),(891,626468390599044454747500462225),(892,3219821),(894,3318109),(896,3318111),(898,1031430430090764457),(901,80273342496875),(902,756685010740740136),(904,1026900988382969956),(905,900800198816596040),(906,954843394345042004),(908,864771401797632064),(914,1134987379439861884),(917,80273342496894),(918,80273342496854),(919,80273342496870),(921,15944260919304),(922,657604719426961424),(926,141574414344815263351699138205112716140550),(927,9445872496856035664072),(928,31435871794170939535073321),(935,119989097659022580941733892),(939,1031445275242733716),(945,12953395335),(953,77379554490089514263117969),(957,1153060607592603709),(959,990910679572062229),(961,102814404739219),(963,572011034853392434),(964,1008886589873487968),(965,810728206269186100),(966,54429382639636),(967,105181121517887267174752284),(969,572010485164728385),(971,9445746396616023679136),(973,4685909891720273322016),(975,53330676514864),(977,9445872504003465158832),(979,1031448024021803144),(980,99517144924293),(982,3984965149811403989012),(983,544992186539229222),(985,544996034964398118),(987,544992186538844167),(992,3984965149812410720297),(1000,5354734418376956467392203116822532),(1006,3837377668281373466665),(1014,5963328036398969960842355181682711),(1019,1026930674324283433),(1027,14905541226988472623148),(1032,2150098844208105591415719610859524),(1034,2150098844208105591415721020260358),(1036,15053034108739421585474),(1038,8412544059460069523593),(1040,119860593524856),(1042,563017029469773901),(1044,123314529255307582965866562),(1045,17282012711237326575327518455906025508),(1046,900818887359651892),(1048,80273342496888),(1050,119989355976491107170304004),(1052,828761848581095557),(1059,9445804952208077619345),(1068,554003234286264358),(1076,3837283095438648746001),(1083,563003284902903825),(1089,1010191112170186332089059213378),(1094,468430992672546863),(1099,7969898772232433369169),(1101,436884902143926289),(1103,4706083583113257583045430704406660),(1107,463922444504809545),(1108,463924093772251215),(1109,69827377741886),(1110,51682885672982),(1111,4464575992130506661895),(1112,69825297276990),(1113,46733271195701),(1114,463922444504735766),(1115,8412670170691841892436),(1116,40134322077713),(1117,1013432525396541492),(1118,51682885394454),(1119,50583374045204),(1120,65289853477490068022427795),(1121,68723033915421),(1122,45634095063069),(1123,1067469668241670228),(1124,1134995625105686592),(1125,495453140528439366),(1126,88518739886144),(1127,51682885673030),(1128,12950091770787864870978),(1129,9445746397716005191881),(1130,3837377677628094578708),(1131,8597047484457519939624),(1132,139103792046276),(1133,572017632124526614),(1134,140754468700221),(1135,990910679573176521),(1136,47831507435527),(1137,8412724170455587283040),(1138,9445602263833614033056),(1139,96113661366432238636785710),(1140,1153060608197492924),(1141,959370087072440467),(1142,6198669006554291044372),(1143,98964435640381),(1144,468429891147554852),(1145,574473094970082794893887996036),(1146,1053947328648847525),(1147,855785096015585430),(1148,1044936279962443912),(1149,1139534415078695060),(1150,47834460618772),(1151,17594132267013),(1152,9445872507302470000848),(1153,382843355748802580),(1154,9445872504002324045993),(1155,572008835561537558),(1156,7416460413525734768776),(1157,292763116192899092),(1158,572025878662783005),(1159,454896551270359060),(1160,69827377725500),(1161,1044961021927170212),(1162,8560262144832491298952),(1163,68725651243059),(1164,572010484829143110),(1165,13540387581146570522690),(1166,274854729019115366590001463342),(1167,454910296508039221),(1168,292763116058705949),(1169,144296839291692997547935750815164783443972),(1170,68725584339004),(1171,9335106447525834768546),(1172,3837377671029682733097),(1173,1067421839351357493),(1174,2150183033198643116711202311913476),(1175,170158797841034064484128716721079984373764),(1176,103912238432364),(1178,8295763045718866702401844147273732),(1179,807168341448865030987638505513),(1180,3837386693623106936873),(1181,3837377660034230853670),(1182,54431530385428),(1183,436895898602479645),(1184,1153049059767738449),(1185,544994935452770340),(1186,50583239802933),(1187,633901471222454571343560704204),(1188,29139205857288),(1189,10133700616),(1190,3726571094801937383432),(1191,12080291861),(1192,114905475416096),(1193,69827377856604),(1194,67626139820052),(1195,1153027619828400288),(1196,53330676187144),(1197,454903699237011497),(1198,54168150451402584807090455323424923670),(1199,103912238432348),(1200,22542136033297),(1201,8412616116498780954676),(1202,314473646127153998484904353836),(1203,10133700628),(1204,563017029805252677),(1205,468414496642506790),(1206,67623992074260),(1207,68726725247027),(1208,4612172464368527114300),(1209,468414498119122985),(1210,8633945525140149616802),(1211,9445786914167115235488),(1212,69275742871637),(1213,9194176532),(1214,139103792046244),(1215,382843355278901268),(1216,101167217877140),(1217,46732801359908),(1218,53332622835777),(1219,53332018757661),(1220,12885696545),(1221,69825297104947),(1222,40134322061317),(1223,1134975282328559701),(1224,436896998315237396),(1225,436900846605959197),(1226,53332622934045),(1227,50583374045237),(1228,69275407261778),(1229,7121298999747529801873),(1230,9999482902),(1231,468414496642506788),(1232,47834460635158),(1233,9194176534),(1234,572010485164728352),(1235,29139205685253),(1236,563000534983155732),(1237,572010484829044787),(1238,53332622778385),(1239,40134926139412),(1240,454903698095939622),(1241,92365487071272),(1242,572010485097619526),(1243,810716658913746996),(1244,76473192180267822750122129),(1245,101166210342935),(1246,563017030140862524),(1247,292766963879641105),(1248,563007134804648013),(1249,864759852227338293),(1250,9298023809293779116180),(1251,130304812490844),(1252,454910295635566633),(1253,1010197459362780703868869771330),(1254,557139516457718228401803034772),(1255,68723839205405),(1257,9445602261634255282336),(1258,562997787881611284),(1259,4058752127208035762198),(1260,122106193731489567728967709),(1261,68725315903517),(1262,9335106449725059252384),(1263,7674638264415596716168),(1264,562996688168656916),(1265,869298644079460476),(1266,46732801130504),(1267,9445602261634590810272),(1268,468418346611146793),(1269,6936804533562164428920),(1270,314470321470415540720478142508),(1271,1000293939048362538834831081501),(1272,8560302678878136598664),(1273,563007134804615245),(1274,77379886400860857776226464),(1275,1053948428160475298),(1276,633896029395852146902847193233),(1277,1071953480082833553),(1278,101166815166614),(1279,66498779058369931112103972),(1280,900786452974600233),(1281,109959283810345),(1282,140754468774076),(1283,463918595878494230),(1284,887266306565939208),(1285,55528894382085),(1286,42540427894171886084087061399695802528),(1287,1135012671898640556),(1288,1031425481885515909),(1289,495453140528439334),(1290,1157548812178260032),(1291,999900284091367574),(1292,139103322210492),(1293,125352446599209),(1294,463926292795432998),(1295,292768064599228445),(1296,633896030576466285619334971554),(1297,1139534415280119956),(1298,9335106449725394895010),(1299,562996688168853533),(1300,106115221471382),(1301,69827377872958),(1302,138545310736445),(1303,1135017062092513341),(1304,6845800469),(1305,125355601207437),(1306,103366442524835),(1307,1026899887998705680),(1308,120960574455877),(1309,307038147172561372553750413316),(1310,103366442524805),(1311,14315051745353585434628),(1312,4612172464368527310884),(1313,1783486482179801134),(1314,436895897998401565),(1315,959366236432547868),(1316,2150190453584585897409895756611588),(1317,1139516820744937641),(1318,1026926828717899792),(1319,68727530332221),(1320,3173137230899041058820),(1321,752158315127275528),(1322,3837233542096905895941),(1323,4501496501875354673202),(1324,81919321194564),(1325,572010485097168925),(1326,572010485097603104),(1327,1153060605445120093),(1328,106115490029732),(1329,121502545199136),(1330,103366240927781),(1331,21103644601263457654040081686669410348),(1332,252564251418715710793019604996),(1333,207993875794555023565875363844),(1334,571992890025566240),(1335,468429889805295621),(1336,123314344747336099095494722),(1337,3837377671030823256069),(1338,1139529467276402889),(1339,1823994134915096582),(1340,981897982156210240),(1342,119860593524862),(1343,121501739794452),(1344,15090008677071349866542),(1345,869298094323663008),(1346,109962438058089),(1347,68725651284027),(1348,16912310332),(1349,117268165960611931365933084),(1350,8389484636),(1351,572025876515348512),(1352,97926090784102505085476873),(1353,76170185763930494244798588),(1354,68725651243067),(1355,68725651234845),(1356,69827176046639),(1357,6174711875),(1358,69825296998447),(1359,8523702334),(1360,9999482888),(1361,468430992873914404),(1362,752158315597078536),(1363,101166815191190),(1364,105558821044245),(1365,37480722203628425615786028),(1366,1819515279198765102),(1367,37480722203628425615786033),(1368,4058752127208774099017),(1369,32038895664264827462058000),(1370,14905446628855839596585),(1371,262472305868950137102397882384),(1372,262470492148165809933201719312),(1373,563017029805285453),(1374,1159778962943632410663611667451112498042814468),(1375,25390246441303524251942918),(1376,106115490029716),(1377,32988905898013),(1378,58830852235300),(1379,14563614787),(1380,32038858743756181790359570),(1381,1153027620231151761),(1382,468430992672219143),(1383,549493036112388155),(1384,468430992873758767),(1385,46731995906053),(1386,486445941273698340),(1387,262473817100029646078455365636),(1388,8032148671856337681366504849129516),(1389,3837386691975785865248),(1390,869298644079050780),(1391,139101174407316),(1392,7674638251220450508936),(1393,144297005303156175664515220951581633691652),(1394,11953868506667541897220),(1395,486445941273698372),(1396,468414496172720164),(1397,980480551227314684194674253890),(1398,139101174407332),(1399,869294244891705468),(1400,1513259508011958288),(1401,108312969494662),(1402,20605184100368234123130393486312914948),(1403,141295566217280),(1404,119860794826872),(1405,37480722217145821701881905),(1406,37480722140567033904218156),(1407,8523702366),(1408,8053858337),(1409,123616465476733269268643844),(1410,69825297129531),(1411,141295700901952),(1412,7121258454154327588892),(1413,120897083408414749952999442),(1414,468430992873545735),(1415,4464575992129231691817),(1416,454892702778163205),(1417,468418346611163177),(1418,572024229395554336),(1419,68916630846242718391238756),(1420,77380587561782143748522146),(1421,67792777968065419576748815993490915332),(1422,563003286043754525),(1423,468427692459982865),(1424,122408425186410819356295234),(1425,125351037247521),(1426,3837107435808439205893),(1427,50583239319571),(1428,1026940575633997924),(1429,119688342092277903713206338),(1430,436900846203641888),(1431,121502545084448),(1432,1801498680323637266),(1433,563003286044188704),(1434,1393940871581444104355520597332455419044478980),(1435,562985691710226461),(1436,972894630655205523),(1437,69827377872990),(1438,40134322077703),(1439,562985690770808864),(1440,4021863141561068068946),(1441,4612154448320548937801),(1442,1067478469435760772),(1443,3837386682078973206596),(1444,12027664488512367419431),(1445,2990405),(1446,32946918275626545650696196),(1447,2211030262614319319231187575676989),(1448,468430992672694351),(1449,1765480330611507246),(1450,35738154803217),(1451,722988418740655753939327975428),(1452,55531511914501),(1453,468430988847120391),(1454,563017030878896181),(1455,7859218307238809895077),(1456,4685909891720541642781),(1457,455600322464023716252833472585),(1458,9445746394416597770400),(1459,139104060448988),(1460,574467049787510328196244578440),(1461,140754468774108),(1462,1044961020786016365),(1463,9445777926760882086064),(1464,896320791800627335),(1465,247610980104290664207699984388),(1466,1157564203729944616),(1467,9445872506193092165652),(1468,864788446978768912),(1469,8412544059460069523588),(1470,455593370328782586904215863359),(1471,572024229798355023),(1472,2990417),(1473,1153052362329686097),(1474,104465953898535),(1475,2150168177918503742550628840783876),(1476,579414276066963901516975718545),(1477,1031448024491663561),(1478,9445795942809799827632),(1479,563003285842878496),(1480,9445746397715736633504),(1481,52232909922324),(1482,46734747664437),(1483,5704802357),(1484,46734747664451),(1485,696387),(1486,572025878730129458),(1487,252563344724350999821138575364),(1488,572025877857574941),(1489,53332488618013),(1490,68725986992195),(1491,29139205857302),(1492,53329870954518),(1493,53330676203540),(1494,9335065933273747423377),(1495,980480551227332701892322541600),(1496,544991084745760809),(1497,69825498636355),(1498,5839020054),(1499,382841706011574301),(1500,4464440867097980248072),(1501,66525352976425),(1502,8302034753246813757600),(1503,8449478083853298245780),(1504,1031445275242299525),(1505,1031443076219478164),(1506,292768064196575261),(1507,14227628085),(1508,40134322061329),(1509,123153825849411),(1510,292768063391268881),(1511,8302007727800557535380),(1512,9445746396616225038496),(1513,9445746396616225063007),(1514,9445804950007913455761),(1515,125352446599235),(1516,35738289143837),(1517,68723839320093),(1518,9445795942808658911401),(1519,22542136016913),(1520,990910679571759112),(1521,8449599696438547783828),(1522,109959283499049),(1523,292766964349378577),(1524,9445746394416664928416),(1525,8302025743848535875744),(1526,1139534415548391605),(1527,57179504140296),(1528,69827377520690),(1529,562985691106394148),(1530,9445795942808726134960),(1531,128108407095337),(1532,436884902144081949),(1533,441403896880578610),(1534,103366241099924),(1535,1648386740299874343),(1536,981901280825409620),(1537,125906229469332),(1538,810740302977540228),(1539,40134926057492),(1540,4464607518428148342854),(1541,8818588621107931717828),(1542,572013783632502857),(1543,33551602663459632861003820),(1544,77379554481080115246923921),(1545,8707908163810620702888),(1546,88859885128367218314510342),(1547,436900846270341129),(1548,31435650401713008532832279),(1549,12876304794493026664514),(1550,959366236768223379),(1551,8634089656273023344775),(1552,170161456337575601869779096912309474443270),(1553,6789194545579406041221),(1554,563017029805056045),(1555,1013428677710029001),(1556,563000534513369133),(1557,12027736547755672788998),(1558,5839044627),(1559,56630687899667),(1560,57128534157826009028919432),(1561,9445746397716005159072),(1562,105007723020320),(1563,81918515552288),(1564,121504558719036),(1565,7859195762299617910844),(1566,4058752127208975425609),(1567,8275537587099604324139358300414011),(1568,563003286044024861),(1569,1153060607593193645),(1570,9445746397716005167305),(1571,1324083581899038729),(1572,25390246441303524990058502),(1573,51682885648403),(1574,756674014751826021),(1575,311992929976338370547801489474),(1576,4649011904371877331020),(1577,1393940871248812579427992966671942448186441732),(1578,563017029335531597),(1579,10773348927599706152964),(1580,563003284634443793),(1581,1134986277444886544),(1582,110016824845891428028088388),(1583,110016824845891427021455428),(1584,981897982155816976),(1585,106114214838422),(1586,3984965149813551570985),(1587,563017029805154349),(1588,69826371084375),(1589,1643872141999194156),(1590,2576128491667288936085707345477676),(1591,53332622811168),(1592,20605184100368234344513846969725632540),(1593,125908377215140),(1594,262463237744553761983627837444),(1595,17282053276049279143041953820531924996),(1596,172881887401904745725890694958196736540676),(1597,1026913079789002789),(1598,8707908152267493474478),(1599,901257829137551587253078556713),(1600,1071984268623061157),(1601,247607956756593339174915981316),(1602,32038674249289998237229062),(1603,1008926177124515936),(1604,9445872507302469804233),(1605,262470492037476332790507159556),(1606,9445872504003733618864),(1607,77380587552798586946789552),(1608,454892702778335252),(1609,8560118009301034123397),(1610,116553870123029),(1611,2150173130585465956269840052797468),(1612,810716658577932308),(1613,572004986935435337),(1614,454896551270432813),(1615,103366241099940),(1616,119687567288493311217205314),(1617,1648378493358686257),(1618,562996686692458525),(1619,17614096571487847391846150224063021060),(1620,117110136447109),(1621,990909029164687493),(1622,2150158270771006118239077111218180),(1623,32989308690468),(1624,97925795618181276882059300),(1625,25994340330651076257693700),(1626,8560244123836442247304),(1627,1463728156904374316),(1628,3837377666631099293704),(1629,2150187984958800258232302042628102),(1630,1062977070777934025),(1631,14905261974123822055442),(1632,66498779134955314234564706),(1633,53332488618001),(1634,68915708522567426532245669),(1635,53330676531248),(1636,2515281263158786803703400460992540),(1637,3948071662766717739017),(1638,105181121531399714988720156),(1639,10773132750418941878293),(1640,51683154124870),(1641,468429893160902701),(1642,572025878461669447),(1643,4685936917166730846270),(1644,2150190453584401461496005454520324),(1645,141574248110166344176815864337631686049796),(1646,572025877991931983),(1647,20605102978156553316032670458422820868),(1648,11651600527520295050271351193902867579149325800449630053498884),(1649,9445746396616225063057),(1650,563017030409093165),(1651,92364681314325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744256,get4 s2744256 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744256 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac15f82631549 0x202c1608add1506 0x2b7431f86229267 0x24cc4e8c76b0ebe) (w 0x2032499c12502ba 0xa445414a7b8c6a 0x2324405875315ba 0x132c499807b13a2)) (q (w 0x121426184c5099a 0x11c445681070126 0x2746188875e9267 0x3842408a650aa9) (w 0x17dc16b86ac954b 0x17fc303877885af 0xa744e88aa505ae 0xb5c2ff4aa588e2))) (q (q (w 0x2a943bb84cb0c06 0x194455e893301de 0x11c42a083fb0c1e 0x42c0848093053a) (w 0x2a740a042d7915a 0x14ac3048321022e 0x139c44986310c6e 0xb4c35641178c16)) (q (w 0x90c4938a188283 0x1e143ff86370642 0x2fb443949338066 0x224c31886091266) (w 0x130c049811709aa 0xaec3818485081a 0x108c1f286490d7e 0xdbc1bb8b9f0856)))) (q (q (q (w 0x22b4084810b090e 0x45e238849d05ae 0x2754499cb3b0ef1 0x2e7c21581171122) (w 0x1274243836f06ee 0x22b4085810908e2 0x9140e2411785ae 0xae250cc1db03be)) (q (w 0x3bc070809313a2 0x19243448a19031a 0x45c08a810901e6 0x2a96456810b05ae) (w 0x270459a842b1265 0x4c5988aa51122 0xb5c08b80ef01e6 0x22b424e81090216))) (q (q (w 0x1ffa08bc29d08e2 0x41216bc73b175a 0x24ce56f8aed008e 0xb5a552c46b0a75) (w 0xb5e261847d1266 0x2cd640589d502e5 0x2ef2674c51f02e5 0x212c3a9887b08d6)) (q (w 0xb5c59a8ce913c2 0x147c66583ed0cf6 0x47c03d842902ba 0x33408483f50942) (w 0x12145c984c3157a 0x45c27f8093053a 0x183c1fd8741115e 0x77a16bc4710a82))))) (q (q (q (q (w 0x142c3bc43f580f6 0x3bc0738abd0e83 0x22bc1fd860f05ae 0x45c14e84710a82) (w 0x1bec21486a885af 0x10345c984e71476 0x2cd62388485090e 0x47c5dec2bb14e1)) (q (w 0x11c4242851f0a0a 0x1954037812099d3 0x14344064ceb8576 0x128400483a899db) (w 0x1abc15d8ceb0db2 0x201467686d987da 0x1214243840d1726 0x6345764cef88e2))) (q (q (w 0x14344494cf1958a 0x2e4c6778cf10db2 0xddc1b78485081a 0x1de2677c471090e) (w 0x33c6286889113aa 0x33ce44c89d50ee1 0x33bc6798cf10db1 0x2e4c206836f06ee)) (q (w 0x33be2388485090e 0x1bc250805903b5 0x45450c4cf18216 0x1cf432484a10d12) (w 0x39c079847119e2 0xb3c14d8a8a8e7b 0x153c2a586190bfe 0x152e25784b90906)))) (q (q (q (w 0x50416685490c29 0x2a6434d85cd0816 0x33ba30cc1910c02 0x45c16b80931552) (w 0x1c8430c84e699e7 0x1abc37089350df6 0x142c28683ed0d52 0x3bc238848107ba)) (q (w 0xf7639e80e701e6 0xf74241854f12a5 0x1de44e0873d08e2 0x1cf4070818d1612) (w 0xf7614e8cef01de 0x186c30986050605 0x22741f6854f0d76 0x141c26985050906))) (q (q (w 0x2c244e0854b07ba 0x1cf40c6819119e6 0x33bc07080ef01ce 0xa74238811705ae) (w 0xd745cc41178126 0x1f5208bc471022e 0x132c16bc7c917da 0xddc15d8abd14e2)) (q (w 0x11c424284870986 0x4243e787bf053a 0x339c3e685410216 0x1f342a083a30c1e) (w 0x1ef423888ad093a 0x1f521eec1170126 0x33a43e48bed11da 0x121424384c306ee)))))) (q (q (q (q (q (w 0x1ef43e787bf08e2 0x339c1ee8093022e 0x1bec2734093822e 0x20146348cc8822f) (w 0x2a0431b43dd8c16 0x20341ee8a710c62 0xec0ed81bf0ada 0xe741d18b730062)) (q (w 0x12741af810b0212 0x11c42428487081a 0x1ab21eec8ad100a 0x28642ff81a30406) (w 0x2e1c34486830966 0x194437380810732 0x42415d8b730c92 0x103424e835f0216))) (q (q (w 0xf761ee88028a97 0x11ac2c6863b1919 0x13540af87ff0e76 0x2b4c3fc880107ba) (w 0xc401d81df04c6 0x424401839d16e6 0xd7c242840d0216 0x22b42388487093a)) (q (w 0xf7459d880a87bb 0xec0ed856d101a 0x200c1ce8b730062 0xd7c456810b0212) (w 0x1214243840d093a 0x18dc3bc43dd88e2 0x77c0b0856d0672 0xc401d8ad303b6)))) (q (q (q (w 0x18661af839d16e6 0x914345826b0d2d 0xec0ed8a1903be 0x2bfc582854b0062) (w 0x2cc42a546bb8216 0xd7c08581090026 0x584273454b893a 0x1bac36e83a907ca)) (q (w 0x28640b786890d1e 0xdc4018803b15a6 0xa7430586190a96 0x42c0848471093a) (w 0x18142ac4619881a 0x1aa433787170e7b 0x2a2445288ed8996 0x15b413583390c6e))) (q (q (w 0x76c0ef833b037e 0x2dcc018803b15a6 0x10341af839d0746 0x2a0630286149383) (w 0xea434983e509ce 0x1be436e8b310b5e 0x1a3c346826b0dd6 0x58419d82450d12)) (q (w 0x76c50c81df02de 0xdc4018803b15a6 0xf7430c89c10a96 0xa742428487081a) (w 0x42c0848471093a 0x7fc0e243dd915a 0x286462b81a303ba 0x2c1455a8ae28c33))))) (q (q (q (q (w 0x2706084810b0ca2 0x7fc11483230679 0x7fe62b81a30406 0x2cc43af89c10ef1) (w 0xf7407780f30026 0x42c0848093053a 0x11c424e835f115a 0xcf61888a828647)) (q (w 0x4242a5839d16e5 0x103424e835f0216 0x152e1608a2887bb 0xec514c1db0376) (w 0x121424383dd0062 0x11c44568107053a 0x103c4a98778957b 0x1ddc62984dd0906))) (q (q (w 0x18641ce83a315be 0x4c34486831662 0x3cc08a86490ca2 0xc8c55e80e101de) (w 0x1274084810b06be 0x24c14e8471115a 0x2c4c21283ec8647 0xaec0098b731662)) (q (w 0x2af624d810906ba 0x2c264028ced0d51 0x1de42868a9f0d51 0x139c37d8b090672) (w 0x17fa54fc51f0c16 0x2c26167840b0ad2 0x45e35488ed022d 0x19c4327812b05b1)))) (q (q (q (w 0x17cc30a85af0e2e 0x14342b788a50bf6 0xce45448117085e 0x2a7c3af833b04d6) (w 0x4ae122851f0936 0x1ffc4058bad0e75 0x4ac0b089e102be 0x76c1ae84c309fe)) (q (w 0x574018803b03be 0x103455e8ad30a3e 0x24c2438b9311c2 0xc8c2388485053a) (w 0xb660b087788257 0x2cc4357850d101a 0x4ac50c86890d1a 0xec569810906ba))) (q (q (w 0x12142068abd0062 0x24c1918b9311c2 0x28a42388487053a 0x41c55e80310076) (w 0xc8c5c98093053a 0x1214243840d11c2 0x16341e9412b88e2 0x211443a874d08d6)) (q (w 0x1ec28f892d1102 0x10a4035808100ee 0x1284090811f072e 0xda41ae840d0256) (w 0x11c424284871726 0x1cf2095c3230126 0x2b8c55a826b05ce 0x2c6c273850d101a))))))) (q (q (q (q (q (q (w 0x192c32a80ef1942 0x2cc432286fb0e3a 0x39c32884710026 0x12bc14e810b01e6) (w 0x126c08a84810782 0x182458483408ce3 0x315c55a81db063a 0x1cf6288875f15c6)) (q (w 0x12bc33883db09a2 0x1c1c08980ef0646 0x186423880131662 0x192434486510d06) (w 0x4ac079811501ce 0x19c614e80930216 0x7fc0ef827108a9 0xf942858b130ebe))) (q (q (w 0x126c55e8ca116e6 0x2cc437786bf0c96 0x192432886830026 0x1cf20ffc29d0216) (w 0x4c59887070226 0x1a2432886830c32 0xa7408581150c92 0xf6c1ef84050a5a)) (q (w 0x11c4338848303fe 0x3cc07783230126 0x4ac08a811301ce 0xfb4286877883ff) (w 0x1d0455e4671895e 0xa7423886710906 0x2b7c3bb46718216 0x254c20784828e7b)))) (q (q (q (w 0x11c4288873d09ba 0x14b23a0c3df07b6 0x1d045388483080a 0x2cc40ff867107b6) (w 0x192400986550e0e 0xc8c049829d08e2 0x39c07980ef01c2 0x1d8409581130216)) (q (w 0x33c20ffc12b01de 0x1a1449a865518ae 0x4c0d18cf08ce3 0x8161028b310d02) (w 0x76c304856d0c65 0x1a0c62b8ab50672 0x8a4316833e8e0f 0x32fc2b581a30bfe))) (q (q (w 0x1a0c38381dd03be 0x1c1e2148651173e 0x315c19c867f15b1 0x33c449b822304ca) (w 0x10a40918707074a 0x81433886df0942 0xd042b38ace8e0f 0x2ad440386090816)) (q (w 0x15ac2ff474184d6 0xd0c09b8cbf0c5a 0x19445cf86830e82 0x4de383806f0232) (w 0x1c3c07785110ebe 0x8141f6840713d2 0x3cc0738bb50ce2 0x1284214829d0126))))) (q (q (q (q (w 0xc8c257847103fe 0x814538812b0902 0x19c419184a10852 0x3cc07381ff176a) (w 0x11c414e80930256 0x1a2434186188ad7 0xe741cf86490ca2 0xf7c58d86198102)) (q (w 0x2aa409547078a22 0xfb41b581368e83 0x19c425084290a16 0x3cc0738bb5040a) (w 0x10a4102870708e2 0x2ed4338870f0942 0x1d0423880f301ce 0x24c09581ff0646))) (q (q (w 0x11c42b58483053a 0x8a411281de826f 0x24da181c6050606 0x1a041d28cf118ae) (w 0x1b7c35986b70c8a 0x10141bd46818ce2 0x5bc091852d0102 0x19c436a81370e82)) (q (w 0x3cc07381ff176a 0x120c14e80930256 0x1cf209bc4710ad6 0x19c410283ed09ba) (w 0x10a42578471053a 0x3842388bb50942 0x81607980e701de 0x103c28889530e79)))) (q (q (q (w 0x1284214837b07be 0x2ed4338870f0daa 0x14462388483053a 0x14422b5c77107d9) (w 0x3bc07082050c32 0x3cc0738bb50942 0x21d2102c471053a 0x315c0ee45118a6e)) (q (w 0x2274538461983b6 0x1c3e56f88868e0f 0x184c30d81190605 0x1014207873d0a5a) (w 0x1284070837b0d02 0xa745da86710daa 0xdac2b543038666 0x140438384830606))) (q (q (w 0x19c409b82050a0e 0x7fc5da84a10852 0x4ac07780f301ce 0x24c14e84710646) (w 0x2dca09bc75b0257 0x4da0ffc031076a 0x42c0ff812502c2 0x24c456849d0212)) (q (w 0x1214243840d0f7e 0x24b209bc12b08e2 0x4842148031076a 0xc409242058942) (w 0x1214674851f0607 0x1f5a191c471090e 0xc415d856b9396 0x8143ad8161024a)))))) (q (q (q (q (q (w 0x1efc04981371726 0x1214243840d0f9e 0x812049c12b08e2 0x121c20688ad1726) (w 0xb5a09bc471090a 0x1ef43ad84d513c2 0x11c424284c30126 0x24e0958ce70256)) (q (w 0xaa414a8cd30609 0x24ea095c7d9032a 0x1ab463482d78ada 0x19c61f58b05156a) (w 0x65415482ef18fd 0x17fc09586710fe6 0xf942598b9f0a82 0xd7c32886b909ce))) (q (q (w 0x65430882a88257 0x2d74402467198ca 0x200a340c5990b3e 0xd7c40287079246) (w 0xfb239ec471093a 0x1d061af8b9f1996 0x1d3655a89ef0685 0xbc415448ed960a)) (q (w 0x23b43f98195126b 0x584092874107ce 0x103409584cd0e7a 0x1c0c0858651090a) (w 0x12741af8ceb0e3e 0x121c1b788ad0212 0x19c43ae412b88e2 0x4ac338c9d507cf)))) (q (q (q (w 0x18d2095c471090a 0x139c2598779100e 0x2e1a39ec7710ebe 0xd7c2668161100a) (w 0x1d06238849d0732 0x1dc439e84cb07d9 0xe6450c818f0e82 0x7fc5b98125073a)) (q (w 0x1c0c344812b07ba 0x42467586490ca2 0x12741af88ad0216 0x11c42428487081a) (w 0xc1410786b68257 0xaa414a82250d6f 0x1cf640287d91306 0x1fcc35d856d0c6d))) (q (q (w 0x127419c833b0552 0x1d0609f82a88d77 0x22b435d87d90e7a 0x9142388487090a) (w 0x17dc18d8a7a8d77 0x1cf63ec8983057e 0xcec45582a90fe5 0x6ec35d873d0672)) (q (w 0xec56981db03be 0x121c09583770062 0x4ae456810708e2 0x1fac3ec89c10fe5) (w 0xb2409580f501e6 0x11c424e835f115a 0x943c5412b8126 0x133449187e88d77))))) (q (q (q (q (w 0x22b408587eb0eba 0x1214206849d06be 0x16c239ec471090e 0x31940ca82a9045a) (w 0xd7c15d871f0e7a 0x121c20688ad093a 0x2da39ec471090a 0x1a6c13381dd049a)) (q (w 0xfac25985ff052a 0x26e273809b02e6 0x166c19086391139 0x2e1c459859f0416) (w 0x63c04d84cd027e 0xec41cc85431432 0x7fc5b98125073a 0x1944199873d07ba))) (q (q (w 0x1a2433c82bb0e06 0x191433086490d7e 0x42c24e835f0212 0x1214243840d115a) (w 0x2cec44e409b88e2 0x2dcc1cc8b870b36 0x26c4ea84cb07ce 0x4242428487081a)) (q (w 0x12741af88ad0216 0x944190409b88e2 0x244459d88ab059a 0x26e4a7809a816f) (w 0x110c05285150d75 0x16fc235803d0a76 0x1d740af861f0e72 0xcac31f83550626)))) (q (q (q (w 0x1f943ef87e70fe2 0x139a126c03302ba 0x193c37e83dd87d6 0x89418286b30d72) (w 0x260c1548295027e 0x98c2618333049a 0x2bfc215866e860b 0x19ba221c35f1676)) (q (w 0x110c44e88930746 0x260c154829505fa 0xc144ea84cb0eba 0xec0ed81df048a) (w 0x121c206837106ee 0x3cc03b8ad3090a 0xd7c095809b0052 0x26e0498471093a))) (q (q (w 0x143436c854102fd 0x1fac3ec87f3166a 0x1214206835d1726 0x4ae238848706de) (w 0x33ac1788ced07d9 0xaa42cc8297166a 0x2e4c63281951306 0x1214243840d06ba)) (q (w 0x812095c12b08e2 0xd7447087eb157a 0x58440283ec82ff 0x2045898125084a) (w 0x126c15d8b731476 0xd745c988e10212 0x11c42428487081a 0x167414b85fe860b)))))))) (q (q (q (q (q (q (q (w 0x48409b81ff0b3e 0x5fc18284438942 0xd745c988e10256 0x11c42428487081a) (w 0x11c41f384848257 0x24c04d812b13aa 0x57428883ec8257 0x12a40928447084a)) (q (w 0x2dcc1d780811626 0x13fc084849b0576 0x5fc221835d11c2 0x130c5c988e108fa) (w 0x1214243840d06ba 0x272c3f9417f88e2 0x1ce2182c7eb0576 0x47c03d815d154a))) (q (q (w 0x258c31f83050242 0x2e4c27f87e50fe2 0x121c206835d0986 0x5fc2a28471090a) (w 0x33ac38f85b087cf 0x260c154829719a6 0xf9c63281950a8e 0x1214243840d06ba)) (q (w 0x4ac338817f08e2 0x24c238848502fe 0x1944356412b8136 0x180441283ec82ff) (w 0x4aa1f3c50b0a1a 0x45a095c093129e 0x9ac19d87f30a1a 0x45e3f587d902c2)))) (q (q (q (w 0x934221c9d50eb9 0x2e4c0038029022e 0x1034261809b15a6 0x98c1bb8371090a) (w 0xec0ed81df048a 0x24c23880f3090e 0x286208bc12b00ee 0x1a4c21786890ade)) (q (w 0x76c0ef82450cde 0x14462b7888a849b 0xa54112824d0b36 0x45c4c182a90bf6) (w 0x103401d849b03be 0x12142438b930242 0x1c00080f300ee 0x1e238809b0256))) (q (q (w 0x11c424284d50eb9 0x1fac0898bae8137 0x42c04d80f30c96 0x11c424e835f0212) (w 0x305c50c409b915a 0x29c434489230846 0x65415d86490b32 0x42c084837718ca)) (q (w 0x121c24e835f115a 0x3d424284d1098a 0xe641f6411788e2 0x42c08482bb16e6) (w 0x91435b412b86be 0x76c0ef8295044a 0x4ac01d89830552 0x7fc092816f0ee2))))) (q (q (q (q (w 0x131426884d3022e 0x24fc07a8485090e 0x424085835f0136 0x26e23888ad093a) (w 0x1f6c3f5894f0645 0x45e00380930136 0x2e5c07a87710645 0x1c04d8117127e)) (q (w 0xaa2003c09308e2 0x20a204dc2ef0336 0x201c31a86370966 0x26c15d81178ca2) (w 0x42420680f506ee 0x13343ad424d8216 0x1eec07a84850b63 0x18e60498471000e))) (q (q (w 0x18e4330c9230f99 0x42c242840d0f9e 0x1eec07a848706ee 0x1efc04988ad08e2) (w 0x16c40954639800e 0x1d6a2d8c40d0f9e 0xec338c2a9027e 0x18e40ff81250b62)) (q (w 0x22b424e81090216 0x1214243840d0f7e 0x24c23887bb01ea 0x14433a45b1800e) (w 0xaec2508121023e 0x2e7459a46398cbe 0xea40af82970a82 0x47c02880830caa)))) (q (q (q (w 0xaec36d84a10242 0x14341f686e50cbe 0xddc5c98485081a 0x11c407a848706de) (w 0x1f3c3df87d70cbf 0x16c400380930f76 0xec33889a68ceb 0x3d43df82bb0062)) (q (w 0x2e4c33a81370ad6 0x10343e787bf0b62 0x1eec07a8485090e 0x15ae0498471000e) (w 0x121c20683770cc1 0x42c2388485098a 0x3d42b58323115a 0x24c3df87cf0f76))) (q (q (w 0x1b1c19045b1800e 0x19c612883ed0cc3 0x1f5c318898b0856 0x5bc4c185f7052a) (w 0x7fc09581250076 0x1274084810b0b62 0x15ac19184c5115a 0x3d42428487081a)) (q (w 0x1c3dd87bf0f9e 0x3392049c4710126 0x159c2ff456b85ee 0xf942598c690752) (w 0x16cc2c685f08b63 0xdc41cc8c8a8ceb 0x45e32a81168cf3 0x17fa359c6e90d2d)))))) (q (q (q (q (q (w 0xc452a46b985a2 0x1b6631e84308d77 0x3dc26684df1915 0x1cf60168b248dd3) (w 0xde016803703bd 0x20a62cf859d0bfd 0xfb2476c6891431 0x89c0ef49378c0e)) (q (w 0x181c2158cc892c7 0x1a24e0c6350c6e 0x10ac3704069814a 0x17dc4c586310282) (w 0xb3431a49ef95fe 0x108c29546098c12 0x1b441cc837a9453 0x139c37d86ff0d52))) (q (q (w 0x1b842a146d1881a 0x29561cc839d1477 0x1b921eec3e107b9 0x157a53dc4dd0996) (w 0x32ba54fc5b30b1a 0x1e844bb4aa585d6 0x333255ec0330fce 0x10345b943db87b6)) (q (w 0x2d9a567c485090e 0xe7c33c4ad98b66 0x18f43ff467986d6 0x10c6024ae38c76) (w 0x203431f887c9613 0x63c17d82a89637 0x2e6614b8654964b 0x16ba4e5c50b1395)))) (q (q (q (w 0xa8430d4b9d881e 0x1ffc57687e4975f 0x18ec43e4c0590f6 0x314e11581de982f) (w 0x88204cc0990285 0xcc19342218066 0x25d60198974864f 0x27d24a3c033128d)) (q (w 0xcc4bb49f58066 0x23d601988f492ef 0x2892510c0331441 0xcc4934a258066) (w 0x6e019801a924f 0x27e2506c0331419 0xcc13e49f98066 0x86019802084fb))) (q (q (w 0x1bda012c0330049 0xcc58c46f78066 0x97e019825e9633 0x27724fbc03313ed) (w 0xcc5c449dd8066 0x26e601989b89713 0xa0a2e0c0330b81 0xcc60f42838066)) (q (w 0x307e54688988067 0x76a62bc64112ed 0x6c3c54b85970a 0x319608882be8f17) (w 0x32be127824b1455 0x2a2a306c60d14ad 0x17dc30a4a578c9e 0xc4451a8a0c9517))))) (q (q (q (q (w 0x332e0bb8bac997f 0x6c666c0250e49 0xce23084570066 0xfb2003c1d1000d) (w 0x39c1ba84619606 0x2d6424284831536 0x5d43984a9b88e2 0xa342d14ce58ebe)) (q (w 0x33ae0bc8c5699d3 0x1fca676c94f0909 0x279c5104cef928a 0x1daa679c641051a) (w 0x3bc3bc4cf582f2 0x33e60e3897499ef 0x1e2e01280210f15 0xd4a67dc04d0785))) (q (q (w 0x266267ec32b02f2 0xc2c141499988e2 0x6c012870c99ff 0xd4c19282828e1b) (w 0xa0c4e9432586b2 0xc96192830b144a 0x6821a9cacd1829 0x14425049d38a9e)) (q (w 0x39c15d81230caa 0xa8a680c47102de 0xb0c0494d038bee 0x341e20283ec9a0b) (w 0x3332684c08d07a5 0x1a6a666c01b0042 0x1fc2685c2e305de 0xbe43ad4d0d81ea)))) (q (q (q (w 0x344608787109a1f 0x249a689cd030c2d 0x2ffc3d74d158486 0x5ac3984d179196) (w 0x163c2d9855e9a33 0x347607a87e69a37 0x340268fc5931719 0x164c0fd4d0181e6)) (q (w 0x12bc6274d21851e 0x349668083229a47 0x2662693c06d0245 0xa141104d239a46) (w 0x1d8c3924d2984f6 0x327a695c7d51016 0xcbc1104d2d8356 0x150460a4d2f8662))) (q (q (w 0x266427087789a63 0x25e45f6887c9a67 0x203445284c30fe6 0x5e467f85a29a6b) (w 0x21f458d85a399fa 0xb1469a80f50646 0x1c3eb8999101a 0x34cc45287b9106e)) (q (w 0x14146928a708647 0x70c68a8d2c99ff 0x1a243f685751112 0x42401886491126) (w 0x494214842f0216 0x5846918487023e 0x11c43bc84df01de 0x22943dc80070fae))))))) (q (q (q (q (q (q (w 0x20dc1918cff1a66 0x2b644444d159332 0x22942618b3506ee 0x20dc67f887d1a66) (w 0x11c407a84871332 0x17ec2b78892966b 0x10a42178b35176e 0x3d4243840d1a46)) (q (w 0xc8c67f8d150fe6 0xc8e41b899908e2 0x266668282c50fb1 0x340415d8303090d) (w 0x1ac44b4b3588e2 0x1c1a44bc1250a56 0x1c1e23888d706ee 0x9a46bc6891a61))) (q (q (w 0x33fe00d80250042 0x3422680c9270c45 0x164c2f74d0988d6 0xec5674d1588d2) (w 0x32761778c9c9a47 0x320a386c0210e19 0x2132641c03b05de 0x78c0d581a911e6)) (q (w 0xe5c577839d03ca 0x127410b889318c6 0x11c423e88ad020e 0x33ba0f2c0070fae) (w 0x21f425381e512f2 0x796191847108fa 0x25d415981e11505 0x41c6318179038e)))) (q (q (q (w 0xb143dc87f3115a 0x1de20f0c0070fae 0x7940f08471144e 0x289467e41e18646) (w 0x71c0f088a51636 0x146c456810718c6 0x1f5c19182c503ca 0x78640687b9000e)) (q (w 0x5bc2948b3514e1 0x494018892283cb 0x10343bc8161099a 0x224c67b8487090a) (w 0x22b4085883708e2 0x224a0f0c1e10646 0x108c1f64217873a 0x14ac52e8c6f0576))) (q (q (w 0xd7c283811301e6 0x23ce31e83508647 0x246428383231159 0x221a4bcc47103c2) (w 0x1b642388891017e 0xd7c3af8add1a5a 0x141c456891900ae 0x130c243840d08f6)) (q (w 0x25e424284d5098a 0x1d7404981e108e2 0x11c44bc848509aa 0x25e6581876e817f) (w 0x39c238835f07ce 0x2b760f089db01e6 0x2e6c577c2bb07cd 0x11c40798add0942))))) (q (q (q (q (w 0x1d6462b4add83c2 0x275405f8cf50ed6 0x2b744ea875f15ba 0x2b744ed875c95bb) (w 0x2c6e56f887a95bb 0x152c08788391a55 0xad418889e3038e 0x88259ac0071073)) (q (w 0xc9c63182df038e 0x164c6058d1499df 0x3746774cf7851a 0x11f4525893301b6) (w 0x24ce4648311146a 0x6a43c480ab0505 0x1d8c195833d0622 0x2ae3ce887b180a))) (q (q (w 0xcf60c48aed0f69 0x2cd449980ab18ae 0x24c05f8add0157 0x44408787189267) (w 0x249c0e38331057e 0x2cd63c287a917fa 0x15541ba837708c1 0x41406688030a82)) (q (w 0x327c51e8801031a 0x142c238847d1a5a 0xdd63fa81e10a1a 0x36c082827b1845) (w 0x249c0e38331057e 0x2cd43c2847d06ea 0x11860e58c6486eb 0x24c49983751015)))) (q (q (q (w 0x18fc2d1437595ba 0x1f64499c7f10b47 0x24c1ba87810fca 0x24c4cc8add017e) (w 0x1b0453d80b686eb 0xd7c06780f30c96 0x18c421588ad00ae 0x11c40f0849d0c02)) (q (w 0x1c1638838816f 0x24c1ba80b701c2 0x17fc2b38542816f 0x182454082d30c1a) (w 0x19c22a1c6010c62 0x1274318842b06ba 0x10ac370854308e2 0x121c24e863106ba))) (q (q (w 0x22ac45f84dd0996 0x18360f084710c02 0x24c16380bf0155 0x2ae1ba80b70c1a) (w 0x37405bc2df0441 0x118415f8719038e 0x327c51e81a51a5e 0x23da338cb350f0a)) (q (w 0xc54360c9271a5e 0x19c608386711073 0x7ca56ec785115a 0x2b744054c0580d6) (w 0x2ac4cc8aa90c1a 0x24ca055c3750126 0x1f644cc894f0c1a 0xdd405587810fca)))))) (q (q (q (q (q (w 0x17fa055c093017e 0xa0c51040bf94aa 0x24221bac3130616 0xdc4653460d8396) (w 0x43c08887889267 0x12041bb86389333 0x195252ac00708e2 0x812554c0e701e6)) (q (w 0x142c45f820594aa 0x11c4250835f07ce 0x29560f08601104a 0x151c2ff80d10d59) (w 0x12044968a8712a6 0x151e37086010072 0x121c356c36f026d 0x39c238897895bb))) (q (q (w 0x15043b7497981de 0x3cc4bc83ed0c1e 0x142c23880ef0eda 0x300c1af81e10a1a) (w 0x103410283ec8c1f 0x14342858487117e 0x11c40f084a106be 0x25e61118344840b)) (q (w 0x812307c60f0125 0xd7c30784870d5a 0x183e05584710942 0x18e4356c1610605) (w 0x24cc20683ed1992 0x3cc3b08aee994f 0x33be30781e113b6 0x2bbc1bb8c030ed9)))) (q (q (q (w 0x33bc24389d506ba 0x24c30781e108e2 0xd0416786aa99df 0x1a2431786290bfe) (w 0x1dbc3f688cb0a82 0x11c408980ef0eda 0x18a6084849b000e 0x22fc243835d194d)) (q (w 0x33bc084810b0c52 0x1c238860f1806 0x142c28380930156 0x482307c1e10a1a) (w 0x121c2508a55076a 0xddc3b6462988e2 0x18542d285628d57 0x1aac0d58d2d05c2))) (q (q (w 0x18044ea86290576 0x22fc20683ed06d2 0x121c1ae850d0a16 0x18a60f0847101c2) (w 0x33240b086f1023d 0x10341f685070c52 0xd74286850b117e 0x78423880e1090e)) (q (w 0x183e04980ab0c1e 0x319c4a9836f0b5d 0x1c7423884810a8e 0x151e30088250dc2) (w 0x1e9444889271a59 0x694697462990fe 0x1732378c927193e 0x132c05f47ed84a2))))) (q (q (q (q (w 0x2fe1af84710c02 0x132c1f680f30575 0x12741af8601104a 0x22b423884870906) (w 0x1ba43b749d583c2 0x15c2438483019e 0x12741af88ad073a 0x1ba60f084711936)) (q (w 0xaec0bf86e70f0d 0x4241b8836f0cf2 0xd7c582839d0dd2 0x22b4238849d00ae) (w 0x1b9e0f080ab0c1e 0x127459d842b13a9 0x1542374c1e108e2 0x67c2a085b115f6))) (q (q (w 0x5fc3b686df0746 0x3cc0778aa90ede 0xd7c58280071806 0x384241849d00ae) (w 0x22b42388487019e 0x1ba40f086e70126 0x1ad20cfc0ab0c1e 0x27ba35ac0cf0902)) (q (w 0x32ec2b385ff01aa 0x10ac35a88bf0996 0x22ac59d8825063e 0x15c1af8b050c02) (w 0x2ac4568471093a 0x1e1c54d46b583c2 0x1dbc3b683a30a82 0x38407784711806)))) (q (q (q (w 0x784238849d0902 0x24c067803902fe 0x127402b835f160a 0x78405588ad08e2) (w 0x23da374c60f033e 0x22443d286290b82 0x16b411745c190fe 0x17fc14d8ac90e2e)) (q (w 0xce43038c690ace 0x2704664831f066e 0x17041d1812502c2 0xc41bb803b006a) (w 0x130c1af8b0508e2 0x1f4466f4035881a 0x16c4273892305ea 0x45c36f87030cb6))) (q (q (w 0x2c1432a864902fe 0x11c424e805706be 0x127401a8092822f 0x103408b810708e2) (w 0x1b9c35a86e9117e 0x784055860f115a 0x424682819f000e 0x2b3a01ac60f115a)) (q (w 0x2562117c47119b6 0xd4084822f0062 0xd7c373819f0dd2 0x22b4238849d00ae) (w 0x121a01ac0ab0c1e 0x67e01a8471129e 0xfb441682bb0941 0x11c41d7837106d6))))))))) (q (q (q (q (q (q (q (q (w 0x151c221422f8fb6 0x142c286819f0fb6 0xa6e01a81e10156 0x253a1b5cd090e71) (w 0x1ab41824443806a 0x22fc102840d1992 0x67c117829b0886 0x2ac283850b0a1a)) (q (w 0x81601a87db03c2 0x1f9c0b5859106d5 0x45c0188377024a 0xebc1b483970fca) (w 0x1eec238849d105a 0x45e20684810212 0x12740f2816f1451 0x45c67641e588e2))) (q (q (w 0x20b41d786b503ca 0x814456849d033e 0x1f6c0f080ab08e2 0x2e5201ac007006a) (w 0x318a055c03508e2 0xa8a08bc5a30316 0x328c19f419f8456 0x116c29d42058c66)) (q (w 0x190450a422f8c76 0xc1654c833e8537 0xd7433c8297017d 0x2bbc25040bf86de) (w 0x20942858371017e 0x2fe1ae84710c02 0xaa4115803b13a5 0x1dba1b5c2f30c2a)))) (q (q (q (w 0x126c65885fb182a 0xdec09b80010076 0x11c451385070cbe 0x209435486cb0d22) (w 0xf9c240850b0a1a 0x2ac05f860106ba 0x251400381e1006a 0x269a05fc471006a)) (q (w 0xaec018803b0e82 0xd4003865f026e 0x10341f684810a0e 0xd740f0850d0a16) (w 0x142c283840d1992 0x2ac1ae81e10a1a 0x11c401a8945017e 0x3ec3258a7a817f))) (q (q (w 0xf9e243848301d2 0x1afc2a1836b0641 0x29ec35786e10cfe 0x180441284810996) (w 0x2cec21583e704a2 0x11c45cb849d00ae 0x3a407d8c7486d7 0x24442428c250c12)) (q (w 0x2cec02b825106d6 0x22ac5cb88ad093a 0x78400384710c02 0x31a21b5c0bf006a) (w 0x1b4418f82bb0cce 0xdc4206835d1382 0x4aa1f3c39d06de 0xdbc1b8840d099a))))) (q (q (q (q (w 0x12740f08c9b07ce 0x4ae05f88ad08e2 0x49401d83370551 0x93408481ff159e) (w 0x1034240835d08e2 0xd744e0824d80ae 0xf9e28d836f881a 0x9365db824d1315)) (q (w 0xd40f0812b07ce 0x22b4238849d0a36 0x13345c3412b817e 0xdc464d839d0ede) (w 0x11c424e840d06ba 0x1d6467a89dc87cf 0x146c3af82c50eee 0x4940af873a8887))) (q (q (w 0x1c1c65a806b011a 0xd741b4847d0ff2 0x139e238849d072e 0x146c464829b19d1) (w 0x139c16281170537 0x11c424e8057020e 0x4ac1f38443099a 0x2fc0f08007115a)) (q (w 0x2ac206848106d6 0x324c0dc81f4822f 0x57429588728257 0x23d20dcc7a513ba) (w 0x13145c3432f865e 0x127464d839d10e6 0x10341ae837108e2 0x9340f2836e87cf)))) (q (q (q (w 0x22b4238849d06ba 0x289414688f283cb 0x1ffc162832b11ee 0x936083879d10f6) (w 0x200c44884230371 0x23439d41b99976 0x1c1c44b8cb502da 0xe5c1ae836908fa)) (q (w 0x22b4238849d00ae 0x262c446832086df 0xec4c185fb052a 0xe8c53886c71246) (w 0x131402b835d0372 0x22b4238849d049a 0x7841f3836b03ca 0x2fc055840d022e))) (q (q (w 0x1d941b782c5006a 0x129c2068481000e 0x93426a84c508fa 0x22b405583e703ca) (w 0x2fc1b58117006a 0xd601a899703c2 0x24a055c4590ba5 0x8a40d04035806a)) (q (w 0xef2049c2a7054a 0x5e467940bf880e 0x13843b84117858e 0x7862b8888a8373) (w 0x82c598868d0386 0x1dc20f2c59d0b36 0x424073811f02c2 0x12841d2888a849b)))))) (q (q (q (q (q (w 0x20120f2c1e50216 0x6e444c85a3049a 0x21d40f280e7117e 0x1eac23886310a0e) (w 0x1c3e7859b0b3e 0x6e601a87eb1a0a 0x16742cd81bb03c1 0x166c558888a83c3)) (q (w 0x22720f2c0350b3a 0x3d40dcc0350372 0x311c01881e6849b 0x15bc2b883a50242) (w 0xc6c15f888b020e 0x82c2cf889d0c66 0x784413859d0b36 0x82e283889c83c3))) (q (q (w 0xa5c12681e1090d 0x16742cf85ff000e 0x78601a84710372 0xf72126c6311139) (w 0xc40b086390e06 0xdae4138121023e 0x7941b5849b0a21 0x3d424389450b36)) (q (w 0x784162880516ba 0x1c3e7859d08e2 0xd42cc859f0372 0x167c12680350416) (w 0x1dd2003c0350b36 0x43c41840359742 0x3bc3ba41b98222 0x12720f2c00703c3)))) (q (q (q (w 0x82e23888ad0646 0x944126c22d14ad 0xdae26989a48647 0x1b021b7c40d1991) (w 0x278445082b51302 0x11c43d487b10372 0xaca1eec0070eea 0xf9e69781a51862)) (q (w 0x101e26f8097028d 0xc340e38d291845 0x1ec40dc8a3d124e 0x110e0038ba11142) (w 0x37469788f7016d 0x28f464f8105034a 0x1ec423e84431072 0x1c3ba8ba11142))) (q (q (w 0x228205bc1e507ba 0x2dc45143dd93c2 0x2b7c1ee40b7800e 0x21e44668cf287bb) (w 0x41c45188ad0a0e 0x110e00388090f62 0xc3c4ba832711ed 0xb7c06e88308903)) (q (w 0x23dc15f82210396 0x28f464f81a5064e 0x1dd41ee84430902 0x1c23887b11012) (w 0x22fa05bc1e5016e 0x1c3f741e58986 0xeb41e940b7816e 0x2dc16187ee87bb))))) (q (q (q (q (w 0x23469040b7800e 0x12060b087748887 0x8ba253c5171041 0x17442f644e78a2e) (w 0x249c30e827b0a23 0x151e0f084848a87 0x16b62d9858f0ab9 0x15842ae804903dd)) (q (w 0x7be1bb84868093 0x248a2d8c3a30945 0x57c08e41ef83de 0x58c0b687308b83) (w 0x18a645d853a8c1f 0x12722a3c4c30a8d 0x150a31cc3a30a1a 0xcf43c2454388b6))) (q (q (w 0x16d41c0855e867b 0x1260248bbe8703 0x155232fc07d0785 0xc7c1824667853e) (w 0x19e61b48a58860b 0x1a3608580710241 0xf541ec84350759 0x16c628685b0886b)) (q (w 0x240a1cfc39f1915 0x13c2b946ad8076 0x43c08887248d6b 0x1b4663585ae8d83) (w 0x1dd2183c3070a49 0x2dc07a847113c2 0x1b9e00388a1000e 0x17c2374c93f0ee9)))) (q (q (q (w 0x66c337470788c6 0x6240c581f48e83 0xa6e199829a8f0f 0x1ea61d283a31915) (w 0x1c373863b10f1 0x225e31e88088fa3 0x121a479c8a7111d 0x23d61538acf0076)) (q (w 0xc491c4d11259 0x23d647a8487090a 0xa9415382ef0341 0x248e000892292b3) (w 0xdbe243836f0909 0x260a4cbc651100d 0x260e07a82a51906 0x121c24283771779))) (q (q (w 0x9a41a149c188e2 0x274e23886e884d3 0x1f4600380b70fa2 0x275623885e31091) (w 0x278627684f51041 0x47c09280750575 0x3d420383ed13df 0x142c286816105e2)) (q (w 0x5dc2a38772942b 0x11f427f8a150ea2 0x151e3ba882f08e2 0x8642c985d31911) (w 0x16e429f86270952 0x139c28a882108ca 0x11c423e8a7f1866 0x12a6178891e8433))))))) (q (q (q (q (q (q (w 0xaec29fc075134d 0x584178840707da 0xb74260440781ea 0x289e3118a15862e) (w 0x32243d1827b0ba5 0x14545134a298b26 0x164c4828a291042 0x10842034a2788d2)) (q (w 0x251426184cd144e 0x5dc3a884a91092 0xa74238811f0432 0x3d43e8882f0dce) (w 0x58405b88790666 0x2da254c0070eea 0x12a600384a913a6 0x1f464818d230551))) (q (q (w 0x21e43738ad91109 0x11c453f80070952 0xaa2254c0b701ea 0x141c4514a27805e) (w 0x11c437484a89453 0x168a254c0b7000e 0x1ec437385a3858a 0x12a600384a91012)) (q (w 0x8a616682290d6d 0x12a600384a910f1 0xa342dd832706a1 0x191c3ba46e7858a) (w 0x1c23880f50952 0x2345b440b7816e 0x191e0c485ac8953 0x1ba631385a50f81)))) (q (q (q (w 0x2f7a52ac2e10fb9 0x5b44b04a5782da 0x1434285893292c3 0xd5c185827c94b3) (w 0x9f6195817513f2 0x2052499c35d1265 0x24fc3af49f9964a 0x1dec3d64a7188e2)) (q (w 0x8ec063477b8552 0x2a6e046827894f7 0xe261c481b10ac1 0x121418380050dbd) (w 0x161c438400588e2 0x25f43d043078f92 0x15dc0c4877d0b0e 0x23e414181fa959f))) (q (q (w 0x2e3449f887291f3 0x281418589f70ede 0x15dc3e68a1b0b66 0x31344444aef8f4a) (w 0x1f9c2c387ba95f7 0x3dc02b8a689663 0x24644568525019e 0x13542838471090a)) (q (w 0x15f4502888481ef 0x2da650287ca94d3 0x1f0c3e58c8f0f91 0xa441fa8750972b) (w 0x297c3d643f584c6 0x24fc4664a5f890a 0xc925d0c4710eea 0x2ef616289d3119a))))) (q (q (q (q (w 0x8dc28e4bbf8f62 0x221211bcaed036e 0x1ec3994c23921e 0x28140ca88849863) (w 0xcac1aa87ef07ea 0xfd653487ef1742 0x74411bca05046d 0xfd4534c2c1147a)) (q (w 0xd44525832687eb 0x1fbc525c2c7051a 0xfd43e987b1177e 0x19d21fac88f0c7a) (w 0x243c3e84bbf88d2 0x11c4456810b0212 0x253c41782e10fde 0x18745bb4c4d8622))) (q (q (w 0x13fc238847d1866 0x264443c8ba1189a 0xc444a787750fde 0x274c43c499187ea) (w 0xc443f782c506ea 0xfd44c887d30f62 0x18fc49f887886eb 0xc443ba87ef06ea)) (q (w 0x21c21bac47107ea 0x1ccc3b643f5940a 0x281437b874900f6 0x233a37bc5870aee) (w 0x74456748cf86be 0x3d437b8a009323 0x2cc237bc0071322 0x2b7a4c8c1d1140a)))) (q (q (q (w 0x1c37b899101c2 0x1214261843093a7 0x1c37b899108e2 0x11c457746f793a6) (w 0x1c2c08a0103a2 0xc4400385810fd2 0x1fac10546f78dee 0x1b9c577499181ea)) (q (w 0x274e00384711086 0x274c2bc86e716d1 0x12142618627000e 0x3dc3ae49d388e2) (w 0x274c50287e70af2 0x26460038b9b1322 0x189c27385b90e19 0x27dc16f813503ca))) (q (q (w 0x1f240bc832b06aa 0x12ea0f2c0f50dee 0x139e14684bb858a 0x7924e9c6e71719) (w 0xa344e941e589ce 0x7943dd87df0fca 0x1bdc00385771322 0x26462bc87cc83cb)) (q (w 0xc9a4e9c00716d2 0x57429484c31886 0xa34163835111ca 0x5e44bb48e593a6) (w 0x1bdc0f288e50f92 0x1e1a0f2c1e51496 0x7943be828d058a 0x79637b80070aee)))))) (q (q (q (q (q (w 0xc0e47e830316e5 0x11c418184df0909 0x274e2bc889291cb 0x79400384e716d2) (w 0x29fc29d41e58dee 0x1f0c3e4846902f2 0x280628384ff08e2 0x7944a786f709ce)) (q (w 0x292c6738a0095df 0x7960f286f715de 0x47c085810911c9 0x1e92472c8fd06ba) (w 0x2bbe0038a018af2 0x1df457786470f41 0x79637b81e515df 0xdd40f286f70fad))) (q (q (w 0xa34162835083cb 0x79627381e496d3 0x4ae16281c70255 0x15dc2a289910506) (w 0x27dc5ca44e7800e 0x11c43dd875b127e 0x2daa49fc0070aee 0x2e362388a7f94fe)) (q (w 0x1c2bb812b129e 0x2894273893f0506 0x2bbc188830b0626 0x18f41ba81e50dee) (w 0xdd612189f883cb 0x29640f2847111e5 0x160c1e0810b0212 0x2254447839d140e)))) (q (q (q (w 0x11c40f28081105e 0x139c5de87d289cf 0x21fa273c7b10fde 0x1c2c2857f171a) (w 0x1c2bf87e901ea 0x139e31e81e509ce 0x8de1608a3d046d 0x1bde273831114d1)) (q (w 0x223a024c1ab0091 0x15dc02488850af6 0x11f437b87d3016e 0x139c18881e5075e) (w 0x21fa05bc63d112a 0xebc23e8a850092 0x15fc2bb85850622 0x79427380b7000e))) (q (q (w 0x224a05bc8a30093 0x1c0f280490afe 0x16044014049816e 0x7962bc8802816f) (w 0x139e0248809000e 0x3d42738b8d1001 0x157237bc0490fb2 0x16cc05b87bd0356)) (q (w 0x1c2bb84e71002 0x2de37b80491012 0x162c2c080f70ebd 0x12440480070fea) (w 0x182c05b8b0715c6 0x2dc5388ae281ef 0x2002273c0490fb2 0x202400381e583ca))))) (q (q (q (q (w 0x26244c946f78092 0x1bdc0d58c9f13a2 0x12407b87bd09ce 0x2dc5838ae30a0e) (w 0xa044ef40498c16 0x3de28a801a816f 0x139e55a88070685 0x17a237bcb610ee9)) (q (w 0x15f456a48f384a6 0x264e07a8a5e927f 0x23ca4e8c1090fa1 0xb8448748f384b6) (w 0x15f4238899293bf 0x296614b82a69327 0x29243288ab51275 0xbbc171810b0212))) (q (q (w 0xddc0b789c9023e 0x15f42a081950aaa 0x18ec43c80f50092 0x264a4e4c82f112a) (w 0x221444789c913be 0x264e3f780f50fde 0x228a4e4c1610ed5 0x157237bc0490dee)) (q (w 0x2efc4efcc130462 0x21242c685b310f2 0x21e24c9c9930dee 0x264c31d86f78dee) (w 0xc744f649938fa6 0x1dd252fc6350c62 0x178e23885e301f2 0x21e42388a29114d)))) (q (q (q (w 0x2212534c993111e 0x3e431d85e3171a 0x264c53487ef0eea 0x264e28b85348bc7) (w 0x5ac0924a6988ae 0x121a56ac07b14e3 0x23d647a84851246 0xa8a491c10b1159)) (q (w 0x1bc09148e791ce 0x2e360b789ae95df 0x7725cac18f0545 0x16341c0407380e6) (w 0x24e62be89388703 0x2efa3d1c63b0f45 0x89c57e4b9b8c76 0x2dce1ae8b7295fb))) (q (q (w 0x7fa5cfc35f173d 0xb1419241ff86be 0x24b61ae892c864b 0x2cd25d0c35f1975) (w 0xd7c3d44b3595be 0x1b9e31e86e68f53 0x150a5dec57d18fd 0x2bfc4b245438c76)) (q (w 0x2efe2bd8c3c92cb 0x32920ffc05103fd 0xb0c59a4c3d85fe 0x31360b0875a966b) (w 0x318e28a84ed0a69 0x17ba633c18b124d 0x2f22635c4590ba2 0x302c2f34c7f82d6)))))))) (q (q (q (q (q (q (w 0x251426684069817 0xe8c10c81770ea2 0x11c42a3811f093a 0x223c44a8333105e) (w 0x178c31d877502c2 0x228c37b87ef0092 0x101e28a84a68433 0x2362253c4c30c49)) (q (w 0x13340f745478b1a 0x11c444788bf09be 0x1dd4491882f112a 0x5dc5ef875083df) (w 0x12143e984c30a76 0x13fc234863b08e2 0x1bdc024848103de 0x9ec64981b883df))) (q (q (w 0x1ec44938839038e 0xb7c58c44cd8586 0x27ac08288f701ba 0x11842668bfd147a) (w 0xb0c2c989051a5e 0x8643d8847d03de 0x41637b84690c76 0x179c12b89271409)) (q (w 0x22145cd85b30b1a 0x8643d88469020a 0x1f4a082c6f70c76 0x27520f7c481135e) (w 0x7bc02442df820a 0x2782082c1051092 0x1ec46968ad90a86 0x86416f8885020a)))) (q (q (q (w 0x64c15341058dee 0x116022839483df 0xf4a10cc9a307a5 0x78408242df80d6) (w 0x78622e853a820b 0xad21cac46d1535 0x26443e544cd924e 0x129c24244df9436)) (q (w 0x160443944a788e2 0x82a2f1c7c90a87 0x1dba105c50715fe 0x178c5b0875b0b02) (w 0x20e62c088928def 0xcdc4b648bf8fae 0x18c431b80f51247 0x2464211842b0a56))) (q (q (w 0x2e824a2c4710a0e 0x15c00284d1098a 0x1f2a002c471093e 0x12262c5850b16) (w 0x11c42838919128a 0x25b66318b28800b 0x18c42fb80f511e9 0x24644a2856518d2)) (q (w 0x23d600384710a0e 0x251627685150a71 0x1a4c8c45717d5 0x1a4d1c10509be) (w 0x1d6a4eac105117e 0x1bdc00349e18b02 0x1bde082804913aa 0xc6c0ae82dd02ad))))) (q (q (q (q (w 0xcfc1a282210882 0x8cc12b85d3088a 0x11a45cd85e704c6 0x16cc5678577150a) (w 0x18ec50282e10c76 0x1c02489a30dee 0x274c4444157820a 0x1f9c2bc87e88883)) (q (w 0x4142208006888b 0x238e47188728def 0x268424e82bb1395 0xda4206837719c2) (w 0x11f407a88fd090a 0x1c2c2857708e2 0x1443949a3972e 0x2e5c2c285791116))) (q (q (w 0x12437b8007088a 0x15fc47a4005820a 0x1c43f888110e2 0x1c2228005172e) (w 0x1608280490dee 0x15e444589a31085 0x12437b860b0b0a 0x146c0828007088a)) (q (w 0x13fc4c548f5800a 0x1f440ae83371866 0x42c08483031306 0x121409b840d0986) (w 0x22042bf8d1d11fa 0x11c423e88f510fe 0x11145cb815703a2 0x41402486f7000e)))) (q (q (q (w 0x2742002c0050c76 0x47c170804d0776 0x5bc47e84a7024a 0x1514003847101ea) (w 0xeee0828049172e 0x23d6002887d0b66 0x23963ae894f11c9 0x1f4247ac8f50fe5)) (q (w 0x129c085810905c2 0x151423880f5026e 0x63468d4137972e 0x121c17083690552) (w 0x16cc0ab8471094e 0x1f462b2849c894f 0x21cc43a857f026d 0x16cc08280070776))) (q (q (w 0x31bc1814137800a 0x15c0b7820b0212 0x11c4283849f1232 0x1f94003857f0fb6) (w 0x1fa402488f50a8a 0x4de0028137020a 0x129a105c1110e55 0x2392181c00501ea)) (q (w 0xa3c39c875d02ca 0x1fa42bf87df1736 0x142a281370606 0x55c0828049000e) (w 0x7fc21189c0800b 0x49448c8aff0a56 0x47c294810909a2 0x233c238816f11fa)))))) (q (q (q (q (w 0x15e43b641378a0e 0x238c09b804883ff 0x7fa09bc105000e 0x4dc0ffca3101de) (w 0x4de08280070dee 0x4dc181c1ab0b59 0xf209bc00502ae 0x28dc15f846f04ba)) (q (w 0x4840ae816b020e 0x1e8c0fd806b024a 0x15dc68081c704f6 0x97631d8c430586) (w 0x9721ddca010f41 0x7fc1dd84850986 0x1409b800708e2 0x126082804902ae))) (q (q (w 0x4162c285791085 0x414420857f10fd 0x141818048826f 0x32e44b2400582ae) (w 0x55e0ca877a8093 0x47a0ffc109023d 0x674408425d8216 0x1272181c09b0552)) (q (w 0x1b743708c2b0962 0x1346085849e894f 0x16b637084a70962 0x1d1a37bc45d0a6d) (w 0x1dee3ce815f04fa 0x233e1a281d70551 0x11241dc89b5170d 0xdd451248e580f2)))) (q (q (w 0x260e2158b9e91eb 0x338a4d1c26514d9 0x1d5427984a508d6 0x1eb24dac87d109a) (w 0x272e2d289c18b0e 0x1ef24e8c4a51821 0x2a40ac49d3989a 0x13d460049d58a2e)) (q (w 0x10dc06449eb89da 0x208221bc0a902b2 0x882500c4ef09ee 0x11245c3425584aa) (w 0xa3437385f09437 0x13bc27b8cfe8dcf 0x1dac3c987789463 0xa9b8986)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(3,66527433515093),(5,959367887847760005),(7,1026920227353051177),(9,1805979735667294212),(11,8412688192242479177875),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,80273342496796),(25,9298172442926567202940),(26,572025880206549057),(27,468400752277233669),(30,62871669684270893737582734),(31,66498890031625530464845957),(34,1026937276964839565),(36,21103969144579544492564613009198358536),(41,69826370871355),(49,15089936610131060293671),(50,69827377856572),(52,7305658333200229924999),(57,3837251556495415623687),(73,88255274419400942389723140),(76,44530679470490663348213389820904472580),(77,454899300049461268),(85,131405666918574),(87,3837386689776091471910),(91,936844940499099784),(92,3837359658831538552840),(93,122406174390864111850373126),(94,3837161484502867968005),(95,3837341644433029382212),(96,53198824209243672341971077),(105,9445602263833614090415),(123,1013432525530955909),(130,109959283810405),(139,1013416031178530978),(149,574473094121388438569734209705),(155,125357748330601),(160,1819488887564034066),(162,4649056922773817245740),(171,633901772789241148365995319316),(173,31435871794158843363450912),(191,19949416080169151068422148),(192,68726725271643),(193,4021858626415561875526),(194,423386198426525717),(195,2150158273189152981948456065581074),(207,490925348289396781),(208,10773348923201055662084),(209,10773348927599370608644),(211,70124486732196270763475077),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(220,10134519928),(225,1324083581899038726),(226,1324114368627269638),(231,95668787273862),(240,77379554490089513927573649),(242,1026926276277772352),(243,1328598175166021636),(244,2109625644049131934415444317880324),(245,21104030009139818081447655068085469228),(247,238718270792957957),(255,47830903455763),(256,35736074240020),(258,906210496653136089734894305340),(259,572025879535558743),(261,83022926872702),(263,1806001728584532012),(266,8412562077158187901096),(267,69275071619143),(268,70125372288515545212649494),(269,454896551270432809),(271,53328260268040),(272,102266259734690),(276,307041168638461097597651427356),(279,9335065933273747808416),(283,9445872482560505192616),(294,269902967459890680502558244892),(298,860289795288826018),(302,47830903455751),(303,9445602261634590720145),(308,292768063793922065),(316,7674633757517434462344),(318,9445872482560236601489),(321,869296994543542434),(323,69825498669118),(329,941309501624598569),(333,1135030814108885116),(341,9445872497403710840981),(349,1842020080779714564),(350,53332622835729),(363,274854124593148583168899940393),(364,8456249377),(367,8560226109437932765193),(385,2150185501824687082370019671310342),(386,572024227247915055),(387,8412724196295184293984),(401,2251617368972795316747496375877660),(402,9445872482559229968544),(403,106115691282594),(407,12819243173),(414,99516742074432),(421,4058752127208505663561),(422,1480779323962796200058799742124041),(425,88859885128367218314510359),(429,80273342496835),(434,887298196832829572),(435,896305396087570564),(437,4686035998007800537120),(439,20605184107795874617124120365495451668),(442,3549684143876860696452596303560710),(444,11953868503918762827780),(445,11953940561512800755716),(446,11953940565911115702276),(448,125907840344228),(452,1044961021121699973),(456,572010485164728400),(457,1026932878649892996),(458,905319743711608977),(463,17614096576439607659686152916426702852),(467,12027664488512367419398),(468,12027736546106405347334),(470,13826056326),(477,125355265302633),(479,15101206595),(491,463922444504735795),(493,12839492374438441771036),(494,70125372311035192617795718),(499,57732997103662120635220104),(502,15053020595190753755202),(504,923326993851793540),(506,9445872499602934759520),(507,932334193106534532),(508,138553499295951),(509,3837377684775725506565),(510,986377388634980484),(511,3837377684774920200197),(512,119860593524899),(515,123710025072760),(517,69826370846779),(521,68726724976693),(524,53332488609824),(534,38387453479846891496267846),(536,1153060607593291957),(537,120960776314949),(538,8560262138234817020038),(539,62568921720526574835605640),(544,125352782274665),(545,905324691513983121),(546,1026919679208005684),(552,77379554481080115716956305),(560,104465954054279),(569,50583642480708),(573,563003285574426644),(575,119860593524822),(576,8053596193),(595,4516045199375589387113056489969447148821430278),(596,574467049787510328196848681105),(605,1153027620096835753),(607,123160269275291),(610,1026913082138239049),(614,9334881263145949872276),(616,51682885648391),(623,125355600846953),(627,1000293939048362536085783650336),(636,138553499295956),(638,1747456585514975276),(648,9445795929614452129967),(649,109957672927265),(652,2804229396313730621446),(654,1153027620096876720),(663,68726725238869),(671,29139205758981),(673,1008872844031688745),(675,139103590490308),(676,37782953708079925550268453),(677,106115020144790),(678,4021863141561068118101),(684,110016861820443817507520556),(693,563017030409134125),(715,108307734503444),(720,68725987065885),(721,1139534413736255650),(726,551275048751903001356574278560723528908866),(727,1639370194458083372),(728,572013783364001814),(736,130616485163966472),(737,1135037413527748780),(742,1648378493358686254),(743,1648386740299874350),(745,16040706222),(753,1008898683628757088),(754,207994783005536658841307095046),(772,69825297096763),(774,7416460413525734523015),(775,9664471073),(780,722988418703555085364703068164),(788,633893310308972276956391538740),(796,572013783364026447),(802,1751936540138848260),(803,139103590228131),(804,1769950938648330244),(805,1787965337157812228),(806,414377898519330836),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(811,269902968788186869195566759980),(812,178283314408939000453610389508),(814,3318025),(815,468418346611163153),(816,1842007436194955310),(817,563017030409265229),(819,31435797993673398306627605),(820,455616642962588512647180361801),(822,563000535318634528),(823,262470492037476332793191841836),(824,626455695106960984876616515607),(825,3219739),(826,9445872502353056833712),(827,3318043),(828,108311895253074),(829,3350817),(831,3252517),(832,105561505751093),(834,3350821),(835,3186983),(837,3252519),(838,47833654919175),(840,3350823),(841,1769972931565568044),(842,1787960941393371154),(843,1783483730447679532),(844,1801471740275482642),(845,1819512527466643500),(846,1842030525603495980),(849,1176501089039917271056484411686916),(851,3350833),(852,14352044320389790793794),(853,1026867448915394565),(854,3136216737647807332357),(855,14499618272979467206722),(856,14794766178158820032578),(857,32040297616812779986280454),(858,3837386691973973352455),(859,307041168638452088749129302044),(860,441397847553171506),(861,468412297619251205),(862,3187007),(864,138548599619708),(867,3350847),(868,1153060608197533909),(870,436895898267099168),(871,3252549),(872,32947139744644019507281964),(873,3318085),(875,3187015),(876,139102986444981),(877,3252551),(878,3318087),(880,14942340130748496445506),(881,218259904036963),(882,14610298737421724516418),(883,633901773232431431082866712738),(884,5192923322692562553955805833895977),(885,3219805),(888,9334912788343341523106),(889,3285329),(890,3318097),(891,68010268698602297288294545),(892,3219821),(894,3318109),(896,3318111),(898,1031430430090764457),(899,9445795942808457650352),(901,80273342496875),(902,981897982156013608),(903,8412584591855373484132),(904,1026900988382969956),(905,900800198816596040),(906,954843394345042004),(908,864771401797632064),(914,1134987379439861884),(917,80273342496894),(918,80273342496854),(919,80273342496870),(921,15944260919304),(922,657604719426961424),(926,468396903785209861),(927,9445872496856035664072),(928,17614319690372888063741565640496234533),(934,1000293939048362536085582250013),(935,119989097659022580941733892),(939,1031445275242733716),(945,12953395335),(953,77379554490089514263117969),(957,633901772937215966955125874717),(959,990910679572062229),(961,102814404739219),(963,1044936280432255139),(964,1008886589873487968),(965,981897982156111924),(966,54429382639636),(967,105181121517887267174752284),(969,572010485164728385),(971,9445746396616023679136),(973,4685909891720273322016),(975,53330676514864),(977,1139538264174731440),(979,1031448024021803144),(980,262474421489161483201370275844),(982,3984965149811403989012),(983,544992186539229222),(985,544996034964398118),(987,544992186538844167),(992,3984965149812410720297),(1000,4095650118955552137298),(1006,3837377668281373466665),(1014,1648378493358686271),(1019,1026930674324283433),(1027,14905541226988472623148),(1032,2150098844208105591415719610859524),(1034,2150098844208105591415721020260358),(1036,15053034108739421585474),(1038,8412544059460069523593),(1040,119860593524856),(1042,563017029469773901),(1044,7181320242),(1045,17282012711237326575327518455906025508),(1046,900818887359651892),(1048,80273342496888),(1050,119989355976491107170304004),(1052,69277353582633),(1059,9445804952208077619345),(1068,554003234286264358),(1076,3837283095438648746001),(1083,563003284902903825),(1089,1010191112170186332089059213378),(1094,468430992672546863),(1099,141304223694912),(1101,436884902143926289),(1103,4706083583113257583045430704406660),(1107,463922444504809545),(1108,463924093772251215),(1109,69827377741886),(1110,51682885672982),(1111,4464575992130506661895),(1112,69825297276990),(1113,46733271195701),(1114,463922444504735766),(1115,8412670170691841892436),(1116,40134322077713),(1117,1013432525396541492),(1118,51682885394454),(1119,92367433441385),(1120,65289853477490068022427795),(1121,68723033915421),(1122,45634095063069),(1123,1067469668241670228),(1124,1134995625105686592),(1125,495453140528439366),(1126,88518739886144),(1127,19647258416739891621822473),(1128,12950091770787864870978),(1129,9445746397716005191881),(1130,3837377677628094578708),(1131,118478567708927282362253318),(1132,139103792046276),(1133,572017632124526614),(1134,140754468700221),(1135,990910679573176521),(1136,47831507435527),(1137,1026943868463816800),(1138,21103644608692307147635894788242817033),(1139,787363113913812902760973451300),(1140,1153060608197492924),(1141,959370087072440467),(1142,118478567704390695104086022),(1143,98964435640381),(1144,468429891147554852),(1145,1153051262549614759),(1146,2821306997007684205135728973020338136725749766),(1147,855785096015585430),(1148,70124818818631641123307656),(1149,1139534415078695060),(1150,47834460618772),(1151,17594132267013),(1152,9445872507302470000848),(1153,382843355748802580),(1154,9445872504002324045993),(1155,572008835561537558),(1156,7416460413525734768776),(1157,292763116192899092),(1158,572025878662783005),(1159,454896551270359060),(1160,69827377725500),(1161,1044961021927170212),(1162,8560262144832491298952),(1163,68725651243059),(1164,572010484829143110),(1165,13540387581146570522690),(1166,274854729019115366590001463342),(1167,454910296508039221),(1168,292763116058705949),(1169,4538191810746502094868),(1170,68725584339004),(1171,1139514621721690274),(1172,3837377671029682733097),(1173,1067421839351357493),(1174,262473514794756239832910438404),(1175,170158797841034064484128716721079984373764),(1176,103912238432364),(1177,262470492295739760873408970758),(1178,292763115253374996),(1179,123315119627687931564097602),(1180,463926291520200745),(1181,3837377660034230853670),(1182,54431530385428),(1183,486445391383175204),(1184,1153049059767738449),(1185,544994935452770340),(1186,9445872500154771898528),(1187,77380550686333686760734924),(1188,29139205857288),(1189,10133700616),(1190,3726571094801937383432),(1191,12080291861),(1192,114905475416096),(1193,69827377856604),(1194,67626139820052),(1195,1153027619828400288),(1196,722987208486467894123423760388),(1197,454903699237011497),(1198,54168150451402584807090455323424923670),(1199,103912238432348),(1200,53329065590801),(1201,4021858607171692167176),(1202,38387896237737305700835372),(1203,10133700628),(1204,563017029805252677),(1205,468414496642506790),(1206,5192923325111779756708510089969764),(1207,68726725247027),(1208,4612172464368527114300),(1209,468414498119122985),(1210,869298644079460514),(1211,1153027619626959008),(1212,292766964148117536),(1213,9194176532),(1214,139103792046244),(1215,382843355278901268),(1216,101167217877140),(1217,33551454954395203388096516),(1218,53332622835777),(1219,53332018757661),(1220,12885696545),(1221,69825297104947),(1222,40134322061317),(1223,1134975282328559701),(1224,8302025743848468717728),(1225,9445746396616225063119),(1226,53332622934045),(1227,2576128482901765028581510140182532),(1228,123155436830816),(1229,7121298999747529801873),(1230,9999482902),(1231,468414496642506788),(1232,47834460635158),(1233,571992889958408224),(1234,572010485164728352),(1235,29139205685253),(1236,563000534983155732),(1237,572010484829044787),(1238,53332622778385),(1239,40134926139412),(1240,454903698095939622),(1241,92365487071272),(1242,77380587467173560519819280),(1243,810716658913746996),(1244,9335065917328412917905),(1245,101166210342935),(1246,563017030140862524),(1247,292766963879641105),(1248,4464598510126361813012),(1249,864759852227338293),(1250,9298023809293779116180),(1251,130304812490844),(1252,123151745294369),(1253,8744301682022133604372),(1254,557139516457718228401803034772),(1255,68723839205405),(1256,77379554481078465979482257),(1257,105564390883361),(1258,8301967182756507205777),(1259,4058752127208035762198),(1260,122106193731489567728967709),(1261,68725315903517),(1262,1139516820946174112),(1263,8707908163810620743848),(1264,756671264898998300),(1265,869298644079460476),(1266,46732801130504),(1267,9445602261634590810272),(1268,468418346611146793),(1269,9335065932723455115348),(1270,314470321470415540720478142508),(1271,15089828501748025819153),(1272,8560302678878136598664),(1273,563007134804615245),(1274,9445602263833815302304),(1275,106115355779234),(1276,2150098844208105591414070947512326),(1277,1071953480082833553),(1278,101166815166614),(1279,66498779058369931112103972),(1280,1139532216055480440),(1281,109959283810345),(1282,140754468774076),(1283,463918595878494230),(1284,887266306565939208),(1285,55528894382085),(1286,5192923325110599020957758645354656),(1287,1135012671898640556),(1288,1031425481885515909),(1289,495453140528439334),(1290,67103500542398235594358956),(1291,999900284091367574),(1292,88859885123832280323784710),(1293,17614238570641620954697689451175886852),(1294,463926292795432998),(1295,292768064599228445),(1296,77379554359465331444252834),(1297,1139534415280119956),(1298,1139516821281816738),(1299,270245116042616837),(1300,65977208004695),(1301,69827377872958),(1302,138545310736445),(1303,1135017062092513341),(1304,1139532216055480348),(1305,125355601207437),(1306,103366442524835),(1307,1026899887998705680),(1308,120960574455877),(1309,262474119626695511910847709250),(1310,103366442524805),(1311,14315051745353585434628),(1312,4612172464368527310884),(1313,1783486482179801134),(1314,436895897998401565),(1315,959366236432547868),(1316,2150190453584585897409895756611588),(1317,77380587377135658537918626),(1318,1026926828717899792),(1319,68727530332221),(1320,3173137230899041058820),(1321,752158315127275528),(1322,6973337689753358082089),(1323,53329065574417),(1324,29139474219027),(1325,572010485097168925),(1326,572010485097603104),(1327,2576168108166656024956687278940204),(1328,106115490029732),(1329,121502545199136),(1330,103366240927781),(1331,21103644601263457654040081686669410348),(1332,9445746396616225054921),(1333,207993875794555023565875363844),(1334,571992890025566240),(1335,468429889805295621),(1336,35735470219272),(1337,3837377671030823256069),(1338,1139529467276402889),(1339,1823994134915096582),(1340,981897982156210240),(1341,62870636653088118829883534),(1342,119860593524862),(1343,9445872502344801468436),(1344,68726724984891),(1345,869298094323663008),(1346,109962438058089),(1347,68725651284027),(1348,16912310332),(1349,68726724984883),(1350,8389484636),(1351,572025876515348512),(1352,97926090784102505085476873),(1353,76170185763930494244798588),(1354,68725651243067),(1355,68725651234845),(1356,69827176046639),(1357,1008927818404864028),(1358,69825296998447),(1359,1139536613296603300),(1360,9999482888),(1361,468430992873914404),(1362,68723436593188),(1363,101166815191190),(1364,1842018981268070406),(1365,37480722203628425615786028),(1366,1819515279198765102),(1367,37480722203628425615786033),(1368,4058752127208774099017),(1369,32038895664264827462058000),(1370,14905446628855839596585),(1371,262472305868950137102397882384),(1372,262470492148165809933201719312),(1373,563017029805285453),(1374,9445759892567941218356),(1375,25390246441303524251942918),(1376,106115490029716),(1377,32988905898013),(1378,58830852235300),(1379,14563614787),(1380,32038858743756181790359570),(1381,1153027620231151761),(1382,468430992672219143),(1384,468430992873758767),(1385,46731995906053),(1386,35736879530001),(1387,262473817100029646078455365636),(1388,139103590686940),(1389,3837386691975785865248),(1390,262469585601393064299836129300),(1391,139101174407316),(1392,7674638251220450508936),(1393,141304223498304),(1394,11953868506667541897220),(1395,486445941273698372),(1396,468414496172720164),(1397,980480551227314684194674253890),(1398,139101174407332),(1399,22542136033287),(1400,1513259508011958288),(1401,108312969494662),(1402,20605184100368234123130393486312914948),(1403,141295566217280),(1404,119860794826872),(1405,1026913082473914473),(1406,4575283464424686755886),(1407,8523702366),(1408,8053858337),(1409,123616465476733269268643844),(1410,69825297129531),(1411,141295700901952),(1412,98967322140813),(1413,120897083408414749952999442),(1414,468430992873545735),(1415,4464575992129231691817),(1416,454892702778163205),(1417,468418346611163177),(1418,572024229395554336),(1419,68916630846242718391238756),(1421,8265010639265697071200),(1422,563003286043754525),(1423,468427692459982865),(1424,122408425186410819356295234),(1425,125351037247521),(1426,238715522013962260),(1427,50583239319571),(1428,1026940575633997924),(1429,119688342092277903713206338),(1430,436900846203641888),(1431,121502545084448),(1432,8412526037911579992116),(1433,563003286044188704),(1434,1139510222869659712),(1435,562985691710226461),(1436,972894630655205523),(1437,69827377872990),(1438,40134322077703),(1439,562985690770808864),(1440,4021863141561068068946),(1441,4612154448320548937801),(1442,1067478469435760772),(1443,3837386682078973206596),(1444,12027664488512367419431),(1445,2990405),(1446,32946918275626545650696196),(1447,2211030262614319319231187575676989),(1448,468430992672694351),(1449,1765480330611507246),(1450,35738154803217),(1451,722988418740655753939327975428),(1452,55531511914501),(1453,468430988847120391),(1454,563017030878896181),(1455,7859218307238809895077),(1457,455600322464023716252833472585),(1458,9445746394416597770400),(1459,139104060448988),(1460,1153027620231151785),(1461,140754468774108),(1462,1044961020786016365),(1463,9445777926760882086064),(1464,896320791800627335),(1465,30225949719762040749342724),(1466,1157564203729944616),(1467,9445872506193092165652),(1468,864788446978768912),(1469,8412544059460069523588),(1470,455593370328782586904215863359),(1471,572024229798355023),(1472,2990417),(1473,1153052362329686097),(1474,57430765509111132375515144),(1475,2150168177918503742550628840783876),(1476,58337681405932864185581713),(1477,1031448024491663561),(1478,436889300391763988),(1479,563003285842878496),(1480,9445746397715736633504),(1481,52232909922324),(1482,270245118056177705),(1484,15089733919010300411908),(1485,1139536614907257008),(1486,1639370194458026028),(1487,30830486416546749686530052),(1488,262474119257666047147497807878),(1489,53332488618013),(1490,68725986992195),(1491,29139205857302),(1492,53329870954518),(1493,53330676203540),(1494,9335065933273747423377),(1495,4612172457768235868181),(1496,544991084745760809),(1497,69825498636355),(1498,5839020054),(1499,382841706011574301),(1500,4464440867097980248072),(1501,66525352976425),(1502,110016824841387825380556841),(1503,495452590638293065),(1504,1031445275242299525),(1505,1031443076219478164),(1506,292768064196575261),(1507,14227628085),(1508,40134322061329),(1509,123153825849411),(1510,292768063391268881),(1511,8302007727800557535380),(1512,9445746396616225038496),(1513,9445746396616225063007),(1514,9445804950007913455761),(1515,125352446599235),(1516,35738289143837),(1517,68723839320093),(1518,9445795942808658911401),(1519,22542136016913),(1520,990910679571759112),(1521,8449599696438547783828),(1522,109959283499049),(1523,292766964349378577),(1524,9445746394416664928416),(1526,1139534415548391605),(1527,57179504140296),(1528,69827377520690),(1529,562985691106394148),(1530,9445795942808726134960),(1531,128108407095337),(1532,436884902144081949),(1533,441403896880578610),(1534,103366241099924),(1535,1648386740299874343),(1536,981901280825409620),(1537,125906229469332),(1538,6789194545579406163977),(1539,40134926057492),(1540,4464607518428148342854),(1541,77379960363492932855603396),(1542,572013783632502857),(1543,33551602663459632861003820),(1545,8707908163810620702888),(1546,88859885128367218314510342),(1547,141304223744096),(1548,31435650401713008532832279),(1549,12876304794493026664514),(1550,959366236768223379),(1551,16912310364),(1552,170161456337575601869779096912309474443270),(1553,8412255762555745935380),(1554,563017029805056045),(1555,1013428677710029001),(1556,563000534513369133),(1558,5839044627),(1559,56630687899667),(1560,22541934690321),(1562,105007723020320),(1563,81918515552288),(1564,121504558719036),(1565,7859195762299617910844),(1566,68725181423645),(1567,8275537587099604324139358300414011),(1568,563003286044024861),(1569,1153060607593193645),(1570,9445746397716005167305),(1571,1324083581899038729),(1572,25390246441303524990058502),(1573,51682885648403),(1575,311992929976338370547801489474),(1576,4649011904371877331020),(1577,4021858608821228085256),(1578,563017029335531597),(1579,1013416031178473632),(1580,563003284634443793),(1581,1134986277444886544),(1582,110016824845891428028088388),(1583,110016824845891427021455428),(1584,981897982155816976),(1585,9445872500154771898576),(1586,104465954029703),(1587,1139514621721690279),(1588,69826371084375),(1589,9445777914665784180911),(1590,2576128491667288936085707345477676),(1591,53332622811168),(1592,20605184100368234344513846969725632540),(1593,125908377215140),(1594,262463237744553761983627837444),(1595,17282053276049279143041953820531924996),(1596,172881887401904745725890694958196736540676),(1597,1026913079789002789),(1598,8707908152267493474478),(1599,40136536653841),(1600,1071984268623061157),(1602,32038674249289998237229062),(1603,1008926177124515936),(1605,262470492037476332790507159556),(1606,9445872504003733618864),(1608,454892702778335252),(1609,8560118009301034123397),(1610,116553870123029),(1611,2150173130585465956269840052797468),(1612,810716658577932308),(1613,572004986935435337),(1614,454899300049502253),(1615,103366241099940),(1616,119687567288493311217205314),(1620,117110136447109),(1621,990909029164687493),(1622,2150158270771006118239077111218180),(1623,69827377356839),(1625,25994340330651076257693700),(1627,1463728156904374316),(1628,3837377666631099293704),(1630,1062977070777934025),(1631,633901773084789919550507647136),(1632,66498779134955314234564706),(1633,53332488618001),(1634,68915708522567426532245669),(1635,53330676531248),(1637,1139534415682830481),(1638,1135026966690889852),(1639,10773132750418941878293),(1640,51683154124870),(1641,468429893160902701),(1642,572025878461669447),(1643,4685936917166730846270),(1644,2150190453584401461496005454520324),(1646,572025877991931983),(1650,88514981232656),(1652,140750441750688),(1653,123708011618466),(1656,3837314625581896466439),(1658,106113677393948),(1659,633893310161398322718521696425),(1660,7121294492298605027490),(1661,3837283095438648598535),(1663,119860593524764),(1664,9445872497403442348194),(1665,67623992074276),(1667,123314344715804304164298818),(1669,14905446628856040955950),(1670,1135006070466060309),(1671,756673461237555240),(1672,1026903737162039396),(1673,563000534983155748),(1674,9445804946159153053865),(1675,906210194384796718875747663942),(1676,79169199546396),(1679,9445795938959898312873),(1683,17593662578695),(1684,102266461036706),(1686,125906699329705),(1687,12819202210),(1689,69277621870677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744256 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31b2567c4f30ecd 0x342c1814b19881e 0xc7c19b830296c3 0xb9417a869a972f) (w 0x11dc30384bc97d7 0xbec34d4c118a16 0x66c4084c2b85d2 0xdcc4784c338552)) (q (w 0xe4a478c19d1622 0xc42aa4b11882a 0x4b6339812c989b 0xaa2641c2950549) (w 0x1d6a4bcc2ef12f2 0x12945f14c8982c6 0x84012836497c7 0xe3e1c7838b0802))) (q (q (w 0xe7a647c16f0681 0xe7e1e283c306da 0x1272651c1151769 0x290a1b0c35f06c2) (w 0x128c46d88350856 0xa1c18f8c789487 0x11245c3847718d2 0x19244764c798a0e)) (q (w 0x329608c83c491db 0xf02653c6cb06f9 0x1bc4c14cb1880a 0x48c25188db0102) (w 0x2bbe0858aee9307 0x2ae259ec10b1679 0x127c46d842b08ee 0x32d628384a312c2)))) (q (q (q (w 0x236c24f82511161 0x31e429548db9486 0x3942838aff0172 0x162450c40b981e2) (w 0xc7455a4a43832a 0x33261a283411977 0x127a66dc44915e9 0x33862858cdf88ee)) (q (w 0x31bc2958a5b15d5 0x338e178830295d7 0x55c3ee80e11471 0x1f743bf82a89473) (w 0x31ac500477f832a 0xc2c4fb8a2516d6 0x339e2c687b1140a 0x33b61548297157d))) (q (q (w 0x2202677c4ef0919 0x2e0c2934cf38af2 0x250a293c4c30c3a 0x17442934b83832a) (w 0xc2c4fb8a251402 0x175430f45278f62 0x52c0dc82611926 0x71c47b815d0a4e)) (q (w 0x28941958325058a 0x52e3d8830b13ee 0x339c442857d02ad 0x3b44d745d58fa6) (w 0x17544244ce782c6 0x3b40b1852719ce 0x52e0a587d30eea 0xcac5658a570ea1))))) (q (q (q (q (w 0x149e3e9877501da 0x23da2eac5f90939 0x58c162896792ce 0x28943bc832701da) (w 0xa3425d87b90626 0x3b408589f88977 0x1d5267ec0ed023e 0x3b452b832b1596)) (q (w 0x90c0b18cfc9a0b 0x1ee41708a250ef2 0x27fa684c837113a 0x12fc0ac4d1b8bf2) (w 0x546053843702a2 0x10de0ca858903bd 0xd421e3c3c70bdd 0xaca25fc28d058e))) (q (q (w 0x292a68ec2c7034a 0x164c1e34a4b8622 0xf1e249848f0956 0x34863a8807d1091) (w 0x8de1888a4b046d 0x1de2691cb450925 0x3b45d54d2599ce 0x21c45c188729757)) (q (w 0x2e0e3f288790f92 0x34ae07688e113f1 0x28e23e0c3690f81 0xc46244d3191ba) (w 0x49c32288a70272 0x1c5c28584771822 0x2ef4457840f1556 0x206c4398b83161e)))) (q (q (q (w 0x21c40ca8ac305f6 0x49e3f288790f92 0x66c09cc68d1021 0xb8451282a90486) (w 0x1efc07688f10c46 0x1d6c2c287cf0efa 0x23742798a389587 0x90c6954a3989e6)) (q (w 0x22041708a250eda 0x1db25dec81f0f42 0x34ae0928c1181da 0x20b45df89411625) (w 0x1f9c3dd85950fd2 0x25063ef87ef1662 0x20fc3a3839d10d1 0x17b4223845908be))) (q (q (w 0x13bc27b8c870ba2 0x289443985e316d6 0x1f243ce85b30692 0x21a643c854507ea) (w 0xc9c1ab815d19f9 0x1f943e488751036 0xc2c4fb831305c2 0x1dac3ce8a250486)) (q (w 0x1442434c869140a 0x14461858a2513ee 0x2bec3eb8a391111 0x2bb41608cc495f7) (w 0x1e7411b4b318622 0x151418883f4998b 0x17b422f874687eb 0x267269ac26304e2)))))) (q (q (q (q (q (w 0x12943cb8a2302ba 0x85c4ad499d89e6 0x124c2528369109a 0x26d210bc4f31446) (w 0x384092808100f6 0x1f5c3bc8161042e 0x200a10bc889101a 0xda43fc895b073a)) (q (w 0x13cc5118493094a 0xaae15582be936b 0xaaa511c58907fd 0xaae3d88d2f0372) (w 0x227a69bca250c45 0xf2c1e4825b070e 0x123c24983c70956 0x1e7469b828d0422))) (q (q (w 0xc9c3bd896684b7 0x1e7469b8211058a 0x292c12d80e10ed6 0x3b43b5425b8f3a) (w 0x13bc27b8c86878f 0x22e244fcb6b0793 0x23c409c48b982be 0x348a09cc2a90336)) (q (w 0x1e1c2c98b670206 0x8c14684f3058a 0xb1c15949678032 0x2852643c1890622) (w 0x2d9c31185bb0a2a 0x2efc4494a1589e6 0x34e62f685c51a47 0x29f469dc5b916cd)))) (q (q (q (w 0x49269ec4f3142a 0x124c07082af180a 0x32a416181c70726 0x9ec27983f30c46) (w 0x16e42328d38980b 0x1de40b08c0514fa 0x9ec444880d109a 0x29f2602c4f31a02)) (q (w 0x11a42c987a318c6 0x340413d8c05094a 0x2efc4014c0589e6 0x29e269cc5ed0b8a) (w 0x28562798a151a76 0x34ee6318a7514f1 0xb0c69784610e31 0x145426081331952))) (q (q (w 0x4ce2798c430f0a 0x29e42dc84651a71 0x9ec40087f90266 0x13cc50a87851a02) (w 0x1d540768c7e8267 0x145c11781770ef2 0x13cc406884d0fe6 0x2c0c25b88349a73)) (q (w 0x1ca439186af0576 0xdcc1b685cf0e42 0xe742a88c2f1196 0x20dc42688930a82) (w 0x16942bb8889113a 0x9ec2e885ed0bde 0x116c2108d010486 0x20d62798d390f72))))) (q (q (q (q (w 0x13cc41a84a514d1 0x3b45e4873a906b 0x8bc0ae875f02ee 0x1fe427987d90a2e) (w 0xb742dd83169a73 0x13cc2608b670c46 0x2d9e23b8c8a8b77 0x115e25284570a69)) (q (w 0x55a69fc0db0205 0x5844a44d4181da 0x3b43bd81249293 0x350e51c87d88ef7) (w 0x2aaa4c9c45b1325 0x86c4a1836d19a6 0x15042c281951272 0x2fa622d8be89a8b))) (q (q (w 0x19426a3c45b0a21 0xa5c01c8ab519e2 0x1f7415485fd052a 0x161c0ca8ac50436) (w 0x11dc2e38d449a93 0x352e4538bbf0bfa 0x1a2460c844d0d5d 0x2efc1a984770b8e)) (q (w 0x26cc1ce88b5114e 0x1efc3e187cf0fae 0x341260cc5410af2 0x341640687791a12) (w 0x14ac56d8a571571 0x1d940b180ed14b6 0x182c68285071a96 0x15e45628bb10a82)))) (q (q (q (w 0x2c3c0ca8943081e 0x339c3b74ac59832 0x2b1656288430f9a 0x142c1f68b991a89) (w 0x22bc6a5840f06e6 0x10844398b83161e 0x20fc69883c910fa 0x206c43a87c9060e)) (q (w 0x2b1614e860b158a 0x2ef44d68acb0e91 0x141c45388b10636 0x1f2c400888910fe) (w 0x2b1656288711082 0x17142d282930bcd 0x6541ce8bbf1286 0xa4e2bc87d7109a))) (q (q (w 0x17f45c1cc9d1909 0x229c2e48b0d1733 0x1f0c50e8bbf116a 0x2c365828aff0af2) (w 0x5a41788d491241 0x2c346a587651833 0x165414985071766 0x2c3644982938c16)) (q (w 0x1f345d98c190edd 0xa4e5628293161a 0xbc43178d49067d 0x21cc3b58d4b177e) (w 0x206c3e4883f10fa 0xa4e562860b0526 0x22c418d82c9057d 0x22d445381bb020e))))))) (q (q (q (q (q (q (w 0x1314199829d015e 0x2104444887f0a0e 0xa4e562829310e2 0x20343dc82370fe5) (w 0x844140803c8593 0x2b160b1876e898b 0x1df43dd82370f79 0x26b41488738961b)) (q (w 0x32fa4d6c7d91282 0x14a40ae8d098582 0x336a6a2c4310986 0x31bc52d80eb0216) (w 0x494091852b0a52 0x35143af80811312 0x2bfc5d9860b135a 0xa4c1648507161a))) (q (q (w 0x1f7c11b87f8935b 0x26b614989ad0f22 0x336e070815d135d 0x1f943ff8b1b12ee) (w 0x26b43ce87c9107e 0x14b24d6c2930c16 0x35162268b1b89b2 0x1d3652d86e10e99)) (q (w 0x11dc30388a712c9 0x11243a6875c9a97 0x2c143f5852b18de 0x1fcc0b787db0a0e) (w 0x17e448c4d4d8f76 0x88c2ab85530762 0x19bc5f5834515fa 0x130c3708d010486)))) (q (q (q (w 0x351429585290892 0x1d6c582816914b6 0x1df43e787d71366 0xec62c2860b0f7e) (w 0x340412185cf1a45 0x130c26486af0e42 0x2eec29585290892 0x5a46a287b9113a)) (q (w 0x353e07582ba9a47 0xfb404089af0246 0x348c28285011aa3 0x22743bc81691a8a) (w 0x2d12691c3b11776 0x29ac24a861f0052 0x48c085810901c2 0x1d342558081135e))) (q (q (w 0x14ac29484490986 0x141c5dd800518de 0x141c57f8b0502de 0x26b46a683b11a46) (w 0x1e6c3a643b18526 0x5a46378b458a56 0x21342838b050eca 0xec440788450f86)) (q (w 0x29dc27343b1935a 0x26bc091810b1972 0x1f2443a881b0102 0xc7450f44e7860e) (w 0x21f43b5816109ce 0xec64d683b1107e 0x182c55e8cdb0e1d 0xd12273c7e70f96))))) (q (q (q (q (w 0x2ad4121870f97d6 0x112426186e11a02 0x31bc295852914b6 0x139c4008169160a) (w 0x1f9c44485070eda 0x1e8440f88410f96 0xa4c1d888711102 0x2ae403a86548527)) (q (w 0x7fc12e83b187da 0x31bc52d80ed024a 0x1d6c12ec5070a56 0x137c3e6854115b6) (w 0x1eec3e787bf075e 0x2c32273cc890fae 0x1ba2273c4e7053a 0x31bc2948abf0986))) (q (q (w 0x2afc52a46e9800a 0x127c67880cf0dd2 0x130c0ab80e11a36 0x161c0028c6f0a52) (w 0x341416446e9832a 0x26b614984e70593 0x5b42888acb0e61 0x111c0b18a310656)) (q (w 0x169430f84c30a4a 0x1ba40ca8ac5127e 0x127a52ac3af0a0e 0x55c0708d1b0226) (w 0xf255ec1950b0e 0x2b1639a82910152 0x14942008167088e 0x130c27784f70eb2)))) (q (q (q (w 0x8c00c801f157a 0x1ba40ae8a550426 0x1ba44c483af0a0e 0x1d6252ac507075e) (w 0x353c52b4abd82c6 0x2b6c55c83ed161b 0x1d742a08a5b1913 0x2bfc5d98cb50fd2)) (q (w 0x161c283852b18de 0x336c6218b3099b7 0x141c1d785290986 0x34240b1875c99b7) (w 0x139c52a8cdb02ba 0x200c2a08c8894ab 0x31bc2958a5b196a 0x161c57f8bb3075e))) (q (q (w 0x2954273875f0a0e 0xa4c4d68a551312 0x29346088a5689cf 0x9fc1948bbd06aa) (w 0x1e8429484c31a6e 0x20043e58b230a0e 0x1e8411b49ad9112 0x139c40089ad0fce)) (q (w 0x1dac2108126846f 0xa7469884c30792 0xc1c3e480050c16 0x49e11b887d10e2) (w 0x1ffc0938cc50fc9 0x5bc3744127846e 0x2ec460c8778846f 0x224a273c1270fae)))))) (q (q (q (q (q (w 0x1ba621384231196 0x1b8455c8beb137d 0x14a463784c90dd2 0x20dc44e85870a56) (w 0x1eca374c24302d2 0x224c49f81d383a6 0x2fac2e78345155e 0x227435786e10e42)) (q (w 0x224a4d6c243106e 0x101420485510a82 0x14044d684d90a5a 0x161c1d786e90a0a) (w 0x22345f546e982d2 0x2ae4138889b068a 0x154244dc1690dc2 0x150444d84050812))) (q (q (w 0x14042a8c8930b0e 0x130c294852d0a0a 0x1de40b486e91a02 0x227441b87b90fe6) (w 0xebc30584e70fae 0x1d02273c1270526 0x1f342a0894315b6 0xd1418f8afd09be)) (q (w 0x182c1788a5b0682 0x31bc5828aff1766 0xa7c4a146e98a0e 0x1d061a2830315fa) (w 0x8dc0b786e90eb5 0x2d5211bc3af0a0e 0x2ae433786e985ea 0x90c4d6c79b1137)))) (q (q (q (w 0x14a463784c31a02 0x1d6c0b48a5b0a56 0x2ecc1d7877d0f76 0x29362838b0515fe) (w 0x5fc52ac0771971 0x15042ff8afd9592 0xc7c02b876f0212 0x181c1438919093e)) (q (w 0x1e6c3a68c7108ee 0x182c295852918de 0x2c1457f8bb3000a 0x8dc52685870a0e) (w 0x49c14984e702de 0xd141328cfc846f 0x9c455c44e785e2 0x1db41788a5b068a))) (q (q (w 0xebc2958c6f0f36 0x5bc3e5881f1102 0x296c4d6474d8a0e 0x141c582852b18de) (w 0x22046808243135b 0x5bc3b6881f0f42 0x298c3a687e7075e 0x8dc0b788890a0e)) (q (w 0x2ea11bc1270526 0x1c3a05dca7703fe 0x42c4c14293956a 0x2ec0048001115e) (w 0x20aa004cb050526 0xd0418e862f03a6 0x1eba05dc541068a 0x4944a1849b03aa))))) (q (q (q (q (w 0x189c53b85a5023e 0x22bc05d82e117d6 0x74e004850b0a1a 0x21ca387c3871955) (w 0x34043b5824303a6 0x21d440d8d310fca 0x21c418387c90f3a 0x1d3611b887d024e)) (q (w 0x260e53b849b023d 0x20aa526c8af1196 0x18bc092834303ae 0xb945f58a4d14ee) (w 0x21cc2a088af0176 0x10844d180090a16 0x206c3a683c90ed6 0x21c418387c910ea))) (q (q (w 0x272411b887d024e 0x265205dc127046e 0x1f5c2838b6b0986 0x28c2093c0bb0eb6) (w 0x2b120ebc51102c6 0x7c3ac840102ce 0xc4c0eb80230032 0x28140ae84f709de)) (q (w 0x8fc01e41678b66 0x59c4c4403d818e 0x130c2948525088e 0x49c164850716d6) (w 0xe744b941278176 0x1de40b484e682cf 0x1e4c3eb889d106e 0x249a0ebcb6b0986)))) (q (q (q (w 0x17b211bc5d10f72 0x8dc1a2826312a2 0x130c2d987f314fa 0x75c17084f709de) (w 0x5a43bc423796d6 0xb2411b8a048593 0x117c140803c846f 0x28c43988927015a)) (q (w 0x5a40b8875d0eb2 0x13dc26189a502ba 0x2dac0eb8237140a 0x21a2093c0bb024e) (w 0x75e09380bb07ea 0x2ea11bc2810441 0x268c67e42c996d6 0x1dac17088751036))) (q (q (w 0x1ffc3e487e502c2 0x117c26243078ed6 0xd140ae81650e8e 0x249c2e88d35015a) (w 0x13dc1e4876b060e 0x2ec2d982e10592 0x75c3ff87c90f3a 0x2ec502812710fa)) (q (w 0x49e51a87808177 0x1bd43708d4b08a5 0x14ac63788070f36 0xd1413582710682) (w 0x2dd405d41d78a0e 0x276466342c98a36 0x2e1a183c169068a 0x331a1fac8e511fe)))))))) (q (q (q (q (q (q (q (w 0xfd44d6831f153a 0x296c637852b0f36 0x1efc3eb89b308bf 0x50a273c1690f9e) (w 0xae07581250056 0x2bc2164c4e70591 0x194445385118a7e 0xbbc68589650dea)) (q (w 0xa1c18f860702de 0x14fe23b849f0212 0x13a2164c2c90eb5 0x2c3455c44e99836) (w 0x1e6c1fa83ed196a 0x58c52d8c6f0a56 0x2c1c402875f0a0e 0x2ec305863d15ee))) (q (q (w 0x1f721fac2c90a36 0x1d360ca821b19da 0x2bd2434c0770575 0xaec08f812300de) (w 0x23fe03b88fe92a3 0x155a4b9c077134d 0xdcc0cb8a6f155e 0x14940b68ab9170e)) (q (w 0x155e1b084e90a52 0x2d124ecc79b0a55 0xee40244a31960a 0xb5c2534049914e) (w 0x161c0eb8d0b066a 0x75e2958529063e 0xfb216bcaff1139 0x2b9462f433592a2)))) (q (q (q (w 0x128c15d86d50e3e 0xcd42118449093a 0x14ac16b84c911fe 0x161c1b08c6f0a52) (w 0x204229495182d2 0xaec29689610246 0x1aa41f683350dda 0x131605384c4866b)) (q (w 0x13646a285510a59 0x20dc44e88ff066a 0x254428385050a02 0x5a416480050c16) (w 0x182c2ab433587ea 0xcd41648587000a 0x1243bc455185ae 0x2ab2024c49d0b0e))) (q (q (w 0x17fc2a085578b5a 0x31a44d181d715fa 0x1243bc8b05050e 0x161c29484b30212) (w 0x15c16b8361066a 0x261423b849d093e 0x5bc16483f50aa2 0x1e6c3bc404987ea)) (q (w 0x5bc02483350a56 0x5bc637404987ea 0x1261fa804903af 0x1242a8c5070ef1) (w 0x141c5184049866a 0xc7c44d433582d2 0x2ae41388343063a 0x5bc2838a5b0a56))))) (q (q (q (q (w 0x226e28389d88f37 0x229c01b826b12c9 0x14ac44d89af18f2 0x141c24f810902de) (w 0xb2419a876c806f 0x222440f888107ea 0x9ac1a249518092 0x5a463742f585ea)) (q (w 0x75c4a849618a0e 0x1241fa88890a0e 0x75e3f686308093 0x2e823f6c5f51162) (w 0x22c624e849f00ae 0xf024a8c6450d95 0x128a219c39d0866 0x229c1ce85f906a6))) (q (q (w 0x28c62648528930b 0xcd44264a358a02 0x23fc50d884518de 0x14ac51a82d709ce) (w 0x156a19ac36118de 0xe142a34a1b8b1a 0xfd40248335149b 0x22746a28d50866b)) (q (w 0x28d4273884d106e 0x862273c5050a0e 0x139a10cc3970936 0xcd427383850a8e) (w 0x286219ac3f50092 0xaec0c68adb00ee 0xe1454f85f90216 0x1a1c426849d0946)))) (q (q (q (w 0x1c0c4ec84490846 0x182c3c784e90df6 0xd84637852b000a 0xdc3bc44e785ae) (w 0x1d9416b836118de 0x14a427384770966 0x139e1c28a1a806f 0x1243ad85b3006e)) (q (w 0xcd42a883f5066a 0x334201bc3f502de 0x14ac6378c71076e 0x1e6a19ac89b0a52) (w 0x211442689611136 0x15dc65e880f0eca 0xfd4164816f0b16 0xde02485b3006e))) (q (q (w 0x11dc34486eb0f1d 0x1b92024c8a7130a 0x17d423b868b16fe 0xb2657f88a7130a) (w 0x2daa1dbc63d17b9 0x18f41db8447165e 0x222a1fac5b30b1e 0x2d4a2a8c59b177e)) (q (w 0x2efc50e86af049e 0xc41be46878aa2 0x1952375c3c3077a 0x128a3c7c0f101ca) (w 0x3514650852b0772 0x108c2648af48773 0x14ac2948c6f0946 0x32842278b1a8993)))))) (q (q (q (q (q (w 0x196c1dc80830992 0xb4071864b0c92 0x113e31e8a4a8773 0x12ee4068b070975) (w 0x4aa264c0370c16 0xa342c98d37120a 0xf4a1fac3f50c7a 0x15ba3cdc591070a)) (q (w 0x1962482c5f9092e 0x47c091847901e2 0x128c1d28361093e 0x182c16484ba92c3) (w 0x12ee1b0803703a2 0x47c23b80f115e9 0x31bc2948361093e 0x192437985109437))) (q (q (w 0xa5419086bf0d86 0x159c08581090bfe 0x31a424f849d04a2 0x31c423b84b3050e) (w 0x12ec26489d904ba 0xb5c295852918de 0x12ee305800506c2 0x130c16483f50fbd)) (q (w 0x14ac2948c6f088e 0x1e043ed803703a2 0x12ee25d87f30fb2 0xca447b88e51295) (w 0x18f41fa8d371086 0xb143d288231116 0x111c63780371006 0x224c29484c30a56)))) (q (q (q (w 0x231402443f58976 0x14450d4049914e 0x258409184a30896 0x1d43d4444b8a56) (w 0x3b451a81251572 0x2b6c63844bb8746 0x14462fc8477118a 0x1441dc847914d5)) (q (w 0x47c24f84a3005a 0x17aa016c3610246 0x1d04420858f0b66 0x159c1a285ff04c6) (w 0x31a429f831f0b8a 0x111c4268b05050e 0x31c425984990216 0x74422581090976))) (q (q (w 0x14ac63782d706c2 0x14a430580050746 0x269c0ce8c4c8773 0x1c7c5728c5c8967) (w 0x150425986550daa 0x1db42d98cbc8a7f 0x42c29f83b90b26 0x12422581090976)) (q (w 0xb5c1b0803703a2 0x14294852b18de 0x182c288849d0c16 0x14ac6378361000a) (w 0xc1a024c2d70a52 0x28d44d686e1153a 0x1d7444d8c6f06c2 0x7441b08c6f0592))))) (q (q (q (q (w 0xdc16b80490fe6 0x2e4092404987ea 0x31bc295836111ca 0x31a418f85cc8173) (w 0x1c9c6388307850e 0x226c05c85ad04ba 0x12444587e91126 0xd84295852918de)) (q (w 0x126002860b07ea 0xaec017878d06a5 0x1a4408f81250936 0x3c40728b028173) (w 0x13243f940b98172 0x1a8a1dcc0490a0e 0xa5c08580b3005e 0x4944bc824705a6))) (q (q (w 0x323c15482a5023e 0x2ce49082f101da 0x125c4828bff0ae5 0xfb439080b90bf2) (w 0x13643bc40b98d5e 0xfd602485070a5a 0x2e41fa80b30ef1 0xdc0e8889d106e)) (q (w 0x12428085050a0e 0x12428387f30772 0x12602485071126 0x182c19e82c30ce1) (w 0x1ac075811c8167 0x164c25181fb0f52 0x22d424f87f908f2 0x249c69481c70173)))) (q (q (q (w 0x113c05982c3061a 0x18921dcc60b067a 0x72c05c86230bbe 0xee45fe80ff0e32) (w 0x20343af8a5b0166 0xcf465482c3089e 0x31bc01b80490c16 0x2012059c5290986)) (q (w 0xdc05987ab089e 0x319c15f40b38092 0xb84647831b11ee 0x34b438840b98586) (w 0x177c4a181fb0396 0x189403585a50bb2 0x3fc0c681250c46 0x2e45fe82b301c2))) (q (q (w 0x41c1dcc2c31952 0xb5c294802d0986 0x744002860b0166 0x2ce024829d006e) (w 0x2cd43b180ff0e55 0x250a1fac80d1952 0x112e31285a514ca 0x1182105c10f0415)) (q (w 0x6941fb84bb9a5e 0x2ff41598a7d01fe 0xee405c84ef09ee 0x1ee41618ca90416) (w 0xdc059850707ea 0x113c40140b38092 0xdc059860b067a 0x117c44940498092))))))) (q (q (q (q (q (q (w 0x2cc02482d70ede 0x12428388928093 0x12605988230166 0xb140ae8abd13b9) (w 0x58c0b780370ebe 0x23cc48440498092 0x17bc2e28c688167 0x31bc12e844709d2)) (q (w 0x276416b852b0a52 0xe1454f40b98a0e 0x1fb418388b08773 0x31bc08584a70e4e) (w 0x16143c9802d0a56 0x1fe2016c89b0a0e 0x2e2183c8030afe 0x11040ae850706c2))) (q (q (w 0xa3431e89dd088a 0x7941d7844f058a 0x1430581370776 0x2e60248577006e) (w 0x10e41c7c38f0ab5 0x18f41db85e90e7e 0x12ac18385b3051a 0x1f4463443078aee)) (q (w 0x97427443f588ee 0x141c4ec852918de 0x16cc65e830684bb 0x15dc01b851b0172) (w 0xc7c2ab40b98092 0x9741438c6907ea 0x2ecc3c9852b18de 0x1104283889b15fe)))) (q (q (q (w 0xebc002860b088a 0x2e4024816f026e 0x23dc2308d1084bb 0xb0c6218d011a5e) (w 0x23dc0a78a16860f 0x3fc08780df099a 0x21c1f340df8586 0x5f406f871108c2)) (q (w 0x37e65482c30886 0x71c0e58b170999 0x37e06f8ca90586 0x15e4411888b0059) (w 0x97414e844101be 0x182c09b83bb02de 0xdc0e8851b000a 0xb605c83330092))) (q (q (w 0x37e449857f1099 0x1f7a0a7c5070669 0x239a0bec7e90afe 0x1b1c2f582230b8a) (w 0x111c1318a9d100e 0xd141a083ed0dc2 0x28d444d852b18de 0x2bfc5d9816905e2)) (q (w 0xfd4421425d8a0e 0x14ac637814f18e2 0x2bfc5d9889b0a52 0x37c12e816f0a0e) (w 0x15dc002860b02fa 0xb42d980b90092 0x16cc0248577197a 0x71c0fa40b9805a))))) (q (q (q (q (w 0x34b418689271a52 0x191c05c82c30356 0x1242bb8037005a 0x1914413864e805b) (w 0xa5c08581a10cfa 0x25e41548247052a 0xd141a082a5023e 0x49201bc2f101da)) (q (w 0x3b401b8049944e 0x350c400403785e2 0x1f0c51c88408173 0x9c405e414f8c76) (w 0x1bbc367845506fa 0xf0c20286af0dca 0x143428580bd8782 0x3844e489ae84bb))) (q (q (w 0x2041e083690922 0x1f2441f839d0956 0xcd601680bb15c6 0xd041a28a771975) (w 0x1dac1f3c161024a 0x305c3e488751036 0x10e601680bb15c6 0x110e53b81ff0ca1)) (q (w 0xd041a2831d156a 0x1dc3b5845f82c2 0x1f2443a881b0872 0xb405d8c1715c6) (w 0x49453b82928873 0x1dac0b082e51346 0x129e3e488751036 0x22264c5b30c49)))) (q (q (q (w 0xb944d182931306 0x1324438876b02c2 0x206c1d2843905c2 0x305c57187c910ea) (w 0xee2149c02d0176 0x22bc5ad8871031a 0x2c6400443b9805a 0x155449f816105ca)) (q (w 0x206c25381d50ed6 0x150466987c910ea 0x1ebc2e4802d10e2 0xb8426488711196) (w 0xee460b82930872 0xb43e480bb15c6 0x117c2218bea83ab 0x58447f89a30527))) (q (q (w 0xcd41dc81d51536 0x1f242f18ae3182e 0x206c43a88730176 0x2b0c3e540bb805a) (w 0x1f0c3de87bb16d6 0x25020eac63b09e6 0x2ef219ac78113ee 0x18ec18583351472)) (q (w 0x2e631d80b8866b 0x13cc05c83350c45 0x2ec54281d50c76 0xcd62798ad883ab) (w 0x2ec2798ad903a9 0x17bc0af8b7883ab 0x38422385c5135e 0xe7404083c3177e)))))) (q (q (q (q (q (w 0x1ef43fc875f136a 0x34042ca8b311002 0x18ec621860b067a 0x2a1405d81d509e6) (w 0xcf605d84f315b2 0x9fc0ea831101a5 0xcf43d288031a6e 0x34e05d863b09e6)) (q (w 0xb8409c80ed0eb5 0x93c3dd87cf0f7e 0x1f0c3e58bbf143a 0x18ec27987cd0c46) (w 0x2f20eaca850176 0x229c2fc847716a2 0xe740408b1304ba 0x53c57d881f1102))) (q (q (w 0x18ec01680051472 0x1fcc18e8a48817b 0x256c1318373067e 0x20461787af1972) (w 0x1f7c41687e71282 0x18ec05e87db0fd6 0x2ec54280d303aa 0x28e443f40bd85c2)) (q (w 0x188a0a7c63b0fd2 0x13cc0ea814f017a 0x2b6454280bb0c76 0x1cda05ec0bb09e6) (w 0x17bc4fd84470cbe 0x31fc070844a829f 0xa041a2873705c2 0x17140dd814f04c6)))) (q (q (q (w 0xe745df8a1d02c2 0x1f0c3e5875b1a02 0x34c279877d0f9a 0x2a1405d80bd0c76) (w 0x195461f414f8b2a 0x32e41b98b511492 0x15044578a1d0aa2 0x42c4a841d5880a)) (q (w 0x58447f812306fa 0x2c4c20281d50eda 0xe740408c2f02ce 0x90c0e941d59776) (w 0x21143b28d0102c2 0x75440788410f22 0x341c4ad41d3800a 0x142c24d82bb073e))) (q (q (w 0x2409180cf0a1a 0x58447f8243135e 0x21fc3b78d010102 0x208c44587a51086) (w 0xb40a7821703a6 0x18ec069833309e6 0x2b6454280bb017a 0x1ef205ec0bb09e6)) (q (w 0x5e405c40d382f2 0x2f43cb84df01a6 0x2e605d84f30c76 0x16cc1c2858d1815) (w 0x2cc44c98d3a829f 0x53c27980b91886 0x18ec05e84a508d2 0x129453a40b98176))))) (q (q (q (q (w 0x264c631870c83a7 0x2467f41d58c76 0xb5c4c98c631652 0x75410b89a306c2) (w 0x53c05c833303a6 0x1e5c622815d09fe 0x18ec05e84a508d2 0x2601680bb09e6)) (q (w 0x1b5205cc1770a75 0x23fc091837d0576 0x29dc5f540bb82c2 0xf6402f83ce817b) (w 0x2b8c69c8a1480bf 0x5e43cb414f805a 0x1c4162877a83ab 0x4e417482fb190a))) (q (q (w 0x21d440d81d101da 0x85e3ce844e8273 0x2ac450e824f0271 0x187437341398a82) (w 0x20fc2c984590be2 0x1dac10b87e50272 0x1ffc146825b0792 0x243ce88e310e2)) (q (w 0x168a09cc02d15c6 0x1e0210bc29d12ce 0x2410b85a3190e 0xcc413042178272) (w 0x340413d8133015a 0x28742e281bb029e 0x2b8c00487f9177e 0x1e1409c84f3005a)))) (q (q (q (w 0x29e2056c2171002 0x11a42528c6314d2 0xb457184f303a6 0x2b609c8217015a) (w 0x4ce5df862f1169 0x17fc34482970c91 0x4e6446862d0386 0x53e31d88351809)) (q (w 0x15041ce83530265 0x85e31d85ba8387 0x192212dc02d10f9 0x1edc344843300f2) (w 0x12ac61781330386 0x1d1a12ec81b107e 0x201c685846d16aa 0x4241cb865107a6))) (q (q (w 0x206c24f849d0f6e 0x4e2130c31f10ea 0x18bc50988cb074a 0xcf62a0881b04c2) (w 0xe1c19e88c50ed5 0x9742c980290116 0x17dc5c1433d83a2 0x284c4658631074a)) (q (w 0x2e621dcc31f063a 0x15b4251849d0f6e 0x1dac0b084b28793 0x33640d80cd0ca2) (w 0x12cc32880e503fd 0x72c034874702d6 0x266440d80cd0f12 0x15541b4826080d3))))))))) (q (q (q (q (q (q (q (q (w 0x32740cd80f10bfa 0x206c034880716c2 0x15cc1d283970b26 0xc7418f83b90792) (w 0x1a62a081d110ea 0x26a066c3cb0925 0xe9409c8c8501e2 0x18bc50988cb120a)) (q (w 0x4e618f831d0a82 0x3343a380e114e1 0x4e4034806b011a 0x97443a881b067a) (w 0x3fc26640cd83a2 0x11844cc878911ee 0x9863ce82c31952 0x2343a3816b17c1))) (q (q (w 0xcf4066806900d6 0x206c43a813904ba 0x3b4671406983a2 0x15cc1d280691536) (w 0x1f9409c83b90792 0xc6c18e831f04c2 0x150443a881b03a2 0x42463a4069805a)) (q (w 0x241c2e48c9d0f6e 0x33631b8b051316 0x33212ec1611789 0x1daa066c98b1416) (w 0x1a6034802d04ba 0x1e7413083310de1 0x98403487e484c3 0x1a6016887104b6)))) (q (q (q (w 0x18ec41a829d1a79 0xccc3dc814f0fe6 0x53e00480ad00d2 0x22f423c8c9d132d) (w 0x103c3a0425b893e 0x66c08985551286 0x17fc4038d0b16c2 0x96c08484990ca2)) (q (w 0x18ac1e48573074a 0xc742a08aff0772 0x2efc422419b863e 0x2e5a09cc62f0272) (w 0x66c00084b301e2 0x4e62a0813915fe 0xefc5638bd306c1 0x66a09cc13904b7))) (q (q (w 0x13fc0ae83610966 0x150409c8c450f2e 0x33657f80cc8273 0x1f463f8c770245) (w 0x23741a0419b82d6 0x119410b8c608663 0x5ac5d6822f0a76 0x33427f833102ba)) (q (w 0xa7431d84f30666 0x18ec12d860b0272 0x1edc0f340cd89e6 0x4ce61781330386) (w 0x118447b810f0e25 0x1e441618ca91a02 0x70e03c8a728273 0x3402099c39d0266))))) (q (q (q (q (w 0x1454161840111ee 0x311408388bb14d2 0x13cc252899d03a6 0x4e43ef41e78c76) (w 0x74418d813303ce 0x4ce279863b04b6 0x31fc0cd80390781 0x332c39c819b80fa)) (q (w 0x335c50e85c909fe 0x15043ef882d177e 0x1e44697813883cf 0x327c0c6882a8273) (w 0xd0c1a082e105ca 0x332c0cd873102c2 0x17242e384ff0a16 0xe745df8cd7143a))) (q (q (w 0x96c0f38c430272 0x4cc2a084f30c76 0x1a40a781d1019a 0x345209cc009015a) (w 0x18dc1a185c504c6 0x31143cb84ff02ba 0x74406681330272 0x24034863b09e6)) (q (w 0xa92066c0ad029e 0x1a4c32482ef01e2 0x261408585fd0d12 0x4ce61788b5114e) (w 0x42c64282ef16a9 0x332c4eb85750e92 0xe7409984ff0c5e 0xc74440863b04b6)))) (q (q (q (w 0x29a44b64133863e 0x13cc25281d308d2 0x32a418341398c76 0x9743b6419b8f42) (w 0x21040cd87e70266 0x18ec0a780cd0272 0x240e8806909e6 0x4e409b4069815a)) (q (w 0xb403488e30af2 0x42c1d284a280d3 0x33623c8c4a815b 0x4ce1ce8c2f03d1) (w 0xda09cc4bb0e55 0x2fd444f403782c2 0x16cc571828d076e 0x53e01687ff0b1e))) (q (q (w 0x15140e880370ed5 0x1f920a7c14f005a 0xcd4016814f04c2 0x2632034c00900d2) (w 0x1a24347864914ee 0x243d285a2829f 0x66e034802d10e6 0x224a0f3c0ed0edd)) (q (w 0x42c18141e980d2 0x3b41788ba7063e 0x1dbc10bc16104ba 0x7a443f888b1046) (w 0x7a6034819b1006 0x1ac237817704f1 0x58445c81230e96 0x1e9431d8d010ede)))))) (q (q (q (q (q (w 0x12ec397425b89e6 0x133464f80ff034a 0x32a41618aa7124e 0x23ea12ec7a5020e) (w 0x210c3b7820101c2 0x7a43f4825d04b6 0x21cc004819b1006 0x21cc19a802d00d2)) (q (w 0x14da004c02d00d2 0x42c091402d82ba 0x19420cdc16107ce 0x1a5a0f4ca77131a) (w 0x243e9425b9346 0x28a40a5852684bb 0x2444b80091012 0x24447800910f2))) (q (q (w 0x1a7a0a5c0090fde 0xb22130c2730c9e 0x15ec0b7852b089a 0x1f2c3df89b30fae) (w 0x25243ba42798f9a 0x24643b08b668593 0x11242268d2515fe 0x25240b7839d0a56)) (q (w 0x7045c680f101ca 0xf0a183c081143a 0x227432586e5089a 0x141c2828501106e) (w 0x39407881c1060e 0x160c1ce8b8d143a 0x5bc0408d2b0102 0x19443478a42860f)))) (q (q (q (w 0x39407888db0216 0x224c5c685070102 0x9e4183882310fe 0x2044a4876a84f3) (w 0x52e0a582790f92 0x212213cc0ed0ec9 0xfb20a5c0090296 0x49407582bb1462)) (q (w 0xcc600487ee860f 0x28e4442414b8296 0x9742c1863b0012 0x2124004888f0296) (w 0x52e00487ef0012 0x112422683070245 0x2040b18a290a56 0x20bc44a87d30eea))) (q (q (w 0x24424800910f2 0x3fc0e6883084bb 0xda42498cab0556 0x3404621857d02ce) (w 0x97427980090f62 0x223c3e988850296 0x97431d80091092 0x9760808a108297)) (q (w 0x15ba155c0d714a1 0x166c60443078b02 0x13ac29b433d8b3a 0x145c37b43618a2a) (w 0x2d4421285d48773 0xf263208ce8877f 0x27d4510830913ed 0x11c456e430993ce))))) (q (q (q (q (w 0xf9e234873e87b3 0x216a219c4ed11a5 0x1443543e787ce 0x13b429a83e70873) (w 0xf0c1cc839e87cf 0x22dc09280e301d6 0x20ec56c807d10a6 0x1d9c3a1881308d2)) (q (w 0x12b4002800910ae 0x213a1cfc44709da 0x5dc1f3839f0e7e 0x13b429a853902ba) (w 0x112e276853508d2 0x1da441e80ef1791 0xf9c1cf84330e8a 0x14e40bb844b02ba))) (q (q (w 0x1ff21f3c4ed0a6a 0x23da219c7fb0012 0x1e4659444b858a 0x47c09282a5009a) (w 0x161456c8862889f 0x20408381208933 0x168c05387c702b2 0xcb4227815f0e8a)) (q (w 0x904110831702f2 0x20f426082e105ba 0x129407686230c3e 0x213c40b87690fc6) (w 0x29e1f384ed0f32 0x5740af87730e85 0x14ec3b9839e8483 0x1d9c2768241062f)))) (q (q (q (w 0xda196c0a70012 0x1fec10b82f1119e 0x49442f832d02f2 0x1f843b380ed0482) (w 0x29c00488571026 0x52426040a789da 0x5261618d2f11ee 0x249c18a807b0f8a)) (q (w 0x1d0c27686230f2a 0x1f1210bc00902ee 0x85c0a4885f0336 0x204c42b831505c2) (w 0x188c0048795124e 0x1d9c120831709da 0x29c5f684330012 0x2824249419b89da))) (q (q (w 0x1d1403e812501c2 0xf9c252883d0932 0x14ec665844709da 0x1f1a10bc4ed02c2) (w 0x1e641a282710292 0xb8410b81770e8a 0x188c3cc8927062a 0x213c3b484ed02c2)) (q (w 0x29c5f684330336 0x13409240a789da 0x1f8400287e28293 0x2400287148337) (w 0x6400f8799042f 0xb8447a42418046 0x1e64092806f0c46 0x10c43f180ed102e))))))) (q (q (q (q (q (q (w 0x1d1428a8772862f 0x18fc23e831702be 0x1454053431789da 0x219c4358317014f) (w 0x18fc3cc83250f8e 0x52a18bc1790ed2 0x1442d84a516d6 0x74418b863f09da)) (q (w 0xcb631f8179128a 0x18fc3d883250fa5 0x140538179065a 0x55a18bc63f062e) (w 0x18fc218819b192a 0x24ea196c0090b0e 0xd541318a6f19b2 0x2c9442a832b05c2))) (q (q (w 0x65407682a9054e 0x1f142c388571026 0xb04506439f8012 0xcc43f043e7864a) (w 0x13cc3cb814a8663 0xe7c567414b8c7e 0x1f14429885b065a 0xc941f383310296)) (q (w 0x16cc6a3414b8c7e 0x52c4f5863f140a 0x1b2431f814b16d6 0x1ec20a5c63f0296) (w 0xcc63ca832d8012 0x52e19881790295 0xcc6188863f1409 0x52c5f684f3109d)))) (q (q (q (w 0x1da42c38d40873f 0x1f1c43184f310d6 0x52c31f87e3109e 0x52c42743e7873e) (w 0x126607687688863 0x2044a6824503bd 0x57411744a7832a 0x115c41e8081024a)) (q (w 0x126428b87c709e6 0x187a117c63f0fc6 0x13cc117847f0b7e 0x18fc1cf83e70862) (w 0x168a117c14b062e 0x52c11783178f32 0xd1c47b8a248297 0x2164319422f858a))) (q (q (w 0x52c0028316873f 0x3d456f87e2862f 0x2f7a1f3c00501c2 0x26e465f874502ba) (w 0x1e6431f82c10662 0x141f383170f8e 0xa4464643318296 0x10c62bb858710c6)) (q (w 0x188222bc2910ce9 0x11ac22b43498692 0x1ec3a28081107a 0xc5c3e383e7024a) (w 0x115e31f814b000a 0x31ec1f384c30c99 0xcc43f1831708ae 0x218c0ab814b000a))))) (q (q (q (q (w 0x20f4235843108ae 0x49403d80810e8a 0xc5c3e3863f10d6 0x1419887e307ce) (w 0x17f45bb41578296 0xd241aa82e1054a 0x1d144dc832b02ba 0x1e6431f876902be)) (q (w 0x1419887e307ce 0x218a0abc1570296 0xc5c3e389c10b66 0xf9c2d283310fc6) (w 0x21ac0a5800502ae 0x30020a5c14b000a 0x1e2a0abc47f000a 0x9ac59f431788ca))) (q (q (w 0xbdc1738c6c8663 0xf9e43b83ec8693 0x47c092804d15ad 0xbf45ca443196b2) (w 0x4c6098831888af 0xfb216ec2dd0631 0x1442b9446b898e 0x12ee3db8123009e)) (q (w 0x1ff2260c4db004d 0x5ac4df44c9800e 0x3b417f82a8899b 0xf2227bc19509b3) (w 0x24ac2af43c982f2 0xaa4152818d0bee 0x105463e451185e6 0x3b4100441587de)))) (q (q (q (w 0x1400488508a4f 0xb1c4ba82b48a6b 0x1f8c004819a8a7f 0x154614687868337) (w 0x64449f822703b1 0x11dc257849c8323 0x2fe20680be8aaf 0x143a2bdc411192d)) (q (w 0x130c30d459591a2 0x168e0c4855c8b3b 0x19ba2d6cb51168d 0x11d424245bb8852) (w 0xf0a074c0e90b7f 0x62463945cd8afe 0x1e0418881268bab 0x7c52382b6824f))) (q (q (w 0x291c15c45d98312 0x2d242b745df8f02 0xbe42ef461d8ae2 0x62400f82e105e6) (w 0x177e27585388313 0x134230fc1670f49 0x139432884770a16 0x3c407a80ed01ca)) (q (w 0xee420044d18dfa 0x18b602781208c57 0x18fe07380f30ca1 0x1272323c6db0c39) (w 0x49232fc4770302 0x1142338c1230bca 0x1852228c64108de 0x9b6180826d18a6)))))) (q (q (q (q (q (w 0x56a33ac0e50c91 0x86a0adc541111a 0x1c4099469f922e 0x135c296413380f2) (w 0x5e45b246a3889a 0x59e2c181668d87 0x48a2c1c0ed043d 0x2a8a363c07100aa)) (q (w 0x32a373c8930882 0x2222062c0c5029a 0x13c45e8414d8dce 0x8b411383448dcf) (w 0x23ac0e5872a8de3 0x1bde0d4820a8de7 0x47c04080e3157d 0x315c43e473f8246))) (q (q (w 0x169c39f815d02c6 0x224c0a6893f115e 0x1de4083818d0f72 0x2445286f70fae) (w 0x2224451886f10be 0x5340d8820a829b 0x6c61628908829b 0x22940c684d90ef1)) (q (w 0x1bde3f9886f0012 0x53642f88a3029a 0x1d5239fc8830a51 0x1244252807b02a2) (w 0x8e4157897516be 0x1ac0408a83109a 0x6ec0ec81db04c6 0x1ee419582bf117e)))) (q (q (q (w 0x1f5c37b82c1031a 0x1ec0ba87548473 0x1d260ae81250e83 0xafc0dd874103b5) (w 0x1d240708ac1068e 0x6343eb8239117e 0x1bca11cc6f70582 0xc9c47b82bf12ea)) (q (w 0xb0411c81a50352 0x217c3dc814d0dee 0xb842ce414d9146 0x1a7440c42398eae) (w 0x167616c8122868f 0x2294379c2f90ef1 0x1ee407f81388def 0x17ec4ff41398586))) (q (q (w 0x2ff417086170986 0x17dc45287f30272 0x6a4220886f0012 0x15140c687f3034a) (w 0x42c69382728e83 0x1a6c34986510d42 0x1d261a28341048e 0x128421484af18a1)) (q (w 0x1dce0b78113117a 0xaa468980f10e92 0x1d041798297052a 0x63441b889d0fae) (w 0x20344378009114a 0x267c3a647418bfa 0x1d362c382f31a92 0xde412582d3196d))))) (q (q (q (q (w 0x267c0ec833f14de 0x193c14c86448ef7 0x49214cc3790d96 0xa6403b803905b2) (w 0x21bc6788837113a 0x17f40a6880d031a 0x139425788a68f03 0x1a3c37f81611432)) (q (w 0x19440098341191e 0x2042fe8cf11592 0x4c084859c8027 0x9943c0808106e6) (w 0x17dc44e86170ef6 0x33c43a685fb0aaa 0x53440685fd0b0e 0x21bc42f8009114a))) (q (q (w 0x4e41b818d1146 0x19c436980811521 0x25722cec33b156a 0x6fc08480cd0dae) (w 0xde414c817f0d96 0x16744cf81d914de 0x1d3400982e705f2 0x1d042c3855519e2)) (q (w 0x20dc44e85a90b4e 0x217c00488a5031a 0x228c0a6880d10de 0xd0a009c5fd0bf6) (w 0x92c0a2429985b2 0x22740ec829905a6 0xb641a04299831a 0x1c5c32782e705a6)))) (q (q (q (w 0x24452889d0b5e 0x534406886f10be 0x12822cec0131146 0x163408480cd0432) (w 0x213434a838508da 0x27a434b82f30676 0x103c2048a870c2e 0x9943aa859d0822)) (q (w 0x229444e829904e2 0x534406886f0012 0x222441c85fd0bee 0xa6642f88a30026) (w 0x213403587a710f9 0x1bc44cf81df02de 0x63441c829904d6 0x228c0a6880d10be))) (q (q (w 0x1dca0efc0131112 0x91c0a242998bfa 0xa6437883450682 0xa541548d130822) (w 0x1f5c0d587f305e6 0x2274009888903be 0x217c00488a5031a 0x228c0a6880d10de)) (q (w 0x4c37986148027 0x217c00488a50bee 0x228c0a6880d10de 0x203400486f68027) (w 0x217c451886f029a 0x77c16c834483bf 0x267a0efc14d101a 0x346c67842998b16)))))))) (q (q (q (q (q (q (w 0xb6637c86490b5e 0x32c2a0806b1431 0x151468d8a330bfe 0x1a2453b871d0b5e) (w 0x2640c680e105b2 0x36204cc64b0cca 0x264084847901c6 0x22fc0bb846f15de)) (q (w 0x130c20884db10fa 0x2a1c3028a8105aa 0x9ac47f8755028a 0x20dc44e87d704e2) (w 0x5841a0824704c6 0x26600488a505f2 0x1cac5fe82dd1839 0x6a423081390416))) (q (q (w 0xc6c04c82c3034a 0x1de40b082f90682 0x4c5f987f303be 0x22940c6814d101a) (w 0x228c42f886f0012 0x26610a89f68027 0x2f9a09cc40506f9 0xa340fa414d85f2)) (q (w 0x11e45b341df858e 0x65e2aa85ff032e 0xaa2135c0ff091d 0x1c1a16ac2250446) (w 0xe2c5e742d98b7a 0x123e4ca875c85bb 0xc5a2cec0150205 0x11a44a3431788b6)))) (q (q (q (w 0x1ebc3d9882d0b8a 0x16f63f3819b0fd2 0x2cec3ef84ff1721 0x1fc43dd85811562) (w 0x1fc2e646658336 0x11bc3ef807f8e72 0x15b44a3844708d2 0x1b9c2de86650b8a)) (q (w 0x1eec2c080070fc2 0x1fa43f385410336 0x1b942d2865e8b7b 0x171c223864b0bce) (w 0x2efc58983ff0b8a 0x1f7c4168c2f1686 0x15043f587db094a 0x1c3f085bd0fd2))) (q (q (w 0x1eec2c087e7115e 0xffe0cd87f10fd2 0x11bc3ef882d00fd 0x1fe3f4844708d2) (w 0x18a22dec9df0be1 0x16942da89530986 0x5e41ff807f0b7a 0x1fbc0cd87f10f76)) (q (w 0xc6c498835487ff 0x17bc2d285c51456 0x66c3f886010be2 0xffe1ff828d0fde) (w 0x20b439c807d0b99 0x111c234846f0fbe 0xffe3f787e907fe 0xffa2decc390a75))))) (q (q (q (q (w 0x2cea1ffc64102f2 0x58c4d245cd8b8a 0x257c565462989b6 0x19c62318b6e8ccb) (w 0x1a3e13f8a251409 0x192a36bc16d0249 0x5f2379c07900e2 0x2e8c3ae46f788d2)) (q (w 0x66c27c46f98fca 0x13ac18b44f98dee 0x1fca27cc4f9062f 0x1f9426184470722) (w 0x1be21c8c7e309f2 0x1f842618447062e 0x1fbc1c887e3000e 0xe460cd87ee862f))) (q (q (w 0x24b227cc63d0d1d 0x164c5ea468f8072 0x75c31a46f788da 0x18c421583bc83af) (w 0x2cea224c5090892 0x244416686130646 0x14e2191c6011156 0x156218bc53d062e)) (q (w 0x14e630082030c12 0x15661488641108d 0xc8a311c4f30c45 0x2234319432382c6) (w 0x1bfe0bb85368df3 0xc8e294816f0645 0x182433782f70641 0x180431a8b3b04a2)))) (q (q (q (w 0x1b9a383c6e10d8a 0x136c19146e78c82 0x7600e859c8e2f 0x16764ee822f06a1) (w 0x2baa112c2250685 0x12ec63a47398de6 0x19d23a0c54115a2 0x108c1df467581e2)) (q (w 0xb6c1198254877f 0x2e745a5813884ab 0xb6e01d822b0a9e 0xd4a1bcc03106f1) (w 0x108e251849d0bf2 0x2761c6809d083d 0xe3641980091025 0x1d363fd82f90ecd))) (q (q (w 0x29823b9c0811771 0x1dee1938975035e 0x1f843f780070fc5 0x10e621c885a8f03) (w 0x24723c3cb09083d 0x18cc124842f095e 0x182c544833f0c6a 0x24443008b5d0822)) (q (w 0x13c4386433f85e6 0x9c40a6478b89d6 0x91c204866e829b 0x2a1c1a283410c36) (w 0xb3412642718cda 0x19b60768732849b 0x1e3647f8aef0c95 0x185410284111235)))))) (q (q (q (w 0x185c25786011222 0x28ac455842f0c02 0x1e860c48c8e8f2f 0x109c2d783730779) (w 0x60a1b9c59b0dc2 0x2fe05f89530812 0xdcc2138cfb0c95 0x127423b84790cde)) (q (w 0x31b438f8b3b0946 0x60e34d869d0d2e 0xdce45582511675 0xef627584f11041) (w 0x3472225c3290895 0x5dc4ea47ab861e 0x1f862528c268f67 0x1dea338c58d0ce1))) (w 0x52c14d477b8652 0x1f9e31e8a048537 0x126c5990499 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(3,66527433515093),(4,139102516093015),(5,959367887847760005),(7,1026920227353051177),(9,11073994836),(11,8412688192242479177875),(13,119860593524869),(14,12080816263),(16,119860593524871),(18,119860593524883),(19,80273342496796),(21,270233571774644229),(22,8302034753247350751265),(25,9298172442926567202940),(26,572025880206549057),(27,3689740663647176556573),(30,62871669742819887916654734),(31,66498890031625530464845957),(34,1026937276964839565),(36,270245116848013317),(41,69826370871355),(47,8560262142083443753095),(49,15089936610131060293671),(50,69827377856572),(52,1139527811834110039),(57,3837251556495415623687),(63,68009788903060160888864809),(73,88255274419400942389723140),(76,564558995521734344775589757090),(77,454899300049461268),(78,71334740884036637108084869),(83,9445872500154771120212),(85,131405666918574),(86,56631157776391),(87,3837386689776091471910),(89,5192881236358484326082266986258568),(91,936844940499099784),(92,9445746397716005126289),(93,16617114724943864843088991285942657032),(94,262463238002875734110222065670),(95,4686036001855420047430),(96,53198824209243672341971077),(98,8228184702363708260488),(102,6308945939),(105,1013402285940146216),(111,109959619485801),(116,50583239565331),(123,1013432525530955909),(130,109959283810405),(139,1013416031178530978),(147,1139516820946182196),(149,574473094121388438569734209705),(150,1769964135472398363),(152,9298023808193461969043),(153,257522661627167865631523799049),(155,125357748330601),(156,11953940565911451246596),(160,1819488887564034066),(162,4649056922773817245740),(164,17593729712135),(165,16980385985),(166,562985690300915729),(167,89160972718468832767918086),(168,554654568070324189892155941000),(171,1139530566720929996),(173,3837386693622905561120),(179,463918595274473513),(190,900818889641631796),(191,19949416080169151068422148),(192,68726725271643),(193,11602063191269676435247437866318334134236930752556),(194,423386198426525717),(195,2150158273189152981948456065581074),(196,959356339216719933),(200,3837386693621563334694),(203,11145132065717905004778349907746407223985650868230),(205,139100301500468),(207,490925348289396781),(208,10773348923201055662084),(209,10773348927599370608644),(211,70124486732196270763475077),(216,905329639316308104),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(220,10134519928),(225,468429891483254789),(226,1324114368627269638),(231,95668787273862),(233,1139534415078727881),(234,9445746396616023679169),(235,13503588686185123004494),(239,8560158544446459527332),(240,77379554490089513927573649),(242,1026926276277772352),(243,6845538325),(244,122406432757871135072337926),(245,21104030009139818081447655068085469228),(247,238718270792957957),(255,47830903455763),(256,35736074240020),(258,906210496653136089734894305340),(259,572025879535558743),(261,10134519934),(263,1806001728584532012),(266,8412562077158187901096),(267,9334710100518767632471),(268,574467049787510283661124100128),(269,454896551270432809),(271,53328260268040),(272,102266259734690),(274,292768064733552672),(276,307041168638461097597651427356),(279,76471679385110996365615254),(283,837766849014022289),(284,69218862391240359404347500),(288,16979878009),(294,32945590051500394952376348),(298,105016045478050),(301,980486898419796451687397662752),(302,1031441425005715589),(303,9445602261634590720145),(304,32038674262801896899411984),(308,292768063793922065),(309,990910679572979859),(310,309521885895968766771362668552),(312,20771337597365468639362080463514992672),(316,109955995050005),(318,9445872482560236601489),(321,869296994543542434),(323,69825498669118),(329,172881056431513952824333126956268734431236),(332,544975690307805220),(333,123708011520124),(341,3173213815732541898756),(349,1842020080779714564),(350,53332622835729),(356,65975060176904),(362,29140346839060),(363,876638),(364,9445777913566272553133),(365,490938544308133925),(366,8449622214436684669076),(367,8560226109437932765193),(378,292758717542432797),(385,2150185501824687082370019671310342),(386,572024227247915055),(387,4464607518428148318249),(388,77379554359465331779715232),(395,77379554490087313092378676),(401,38388006936217796809031732),(402,9445872482559229968544),(403,106115691282594),(406,139102516437079),(407,12819243173),(408,562985690569449504),(410,139103590686933),(414,544994385696727110),(415,38388006918186353922916405),(419,2211045118801780238390740591689772),(420,21104029996757999467943174895263260718),(421,4058752127208505663561),(422,1480779323962796200058799742124041),(425,88859885128367218314510359),(429,80273342496835),(432,8302021240249244057760),(434,887298196832829572),(435,896305396087570564),(437,4686035998007800537120),(439,20605184107795874617124120365495451668),(441,69827377741871),(442,3549684143876860696452596303560710),(444,11953868503918762827785),(445,11953940561512800755716),(446,11953940565911115702276),(448,125907840344228),(452,1044961021121699973),(454,558512880086581315),(455,8707908163813171175630),(456,16980017204),(457,1026932878649892996),(458,905319743711608977),(463,4685968447862754230310),(467,12027664488512367419398),(468,12027736546106405347334),(470,13826056326),(472,17614096561584327188257083266009473030),(475,9335115478366401601705),(476,8302025743848468381841),(477,125355265302633),(478,1013431426489106552),(479,468430991934496847),(483,123151745196053),(484,15101075625),(491,463922444504735795),(492,32039744336102603521966100),(493,12839492374438441771036),(494,70125372311035192617795718),(499,8275532635339816171544027934752785),(502,15053020595190753755202),(504,923326993851793540),(506,4685945929314257821783),(507,932334193106534532),(508,138553499295951),(509,3837377684775725506565),(510,986377388634980484),(511,70125999441775354083729460),(512,119860593524899),(515,123710025072760),(517,69826370846779),(521,68726724976693),(522,8707908150617622053038),(524,53332488609824),(529,88859885128365020432351272),(534,38387453479846891496267846),(536,32040260876468462656159764),(537,1139516266961862720),(538,8560262138234817020038),(539,3726571094802407170056),(540,16980279416),(544,125352782274665),(545,122406949266705198939684868),(546,1026919679208005684),(548,38387896246746154290192452),(549,106114617516182),(551,25994598643619853163036692),(552,1013430876934512785),(555,562979093835259945),(559,21103644583925043069439652806235570180),(560,104465954054279),(565,1010196854899879905402200621122),(569,50583642480708),(573,563003285574426644),(575,119860593524822),(576,8053596193),(583,810701265549623348),(588,5771796501),(595,3837377671029682724905),(596,574467049787510328196848681105),(601,3837377684773577949189),(605,36573843430036157654892551),(607,9445602264933595521193),(608,5387052824449413554269),(610,936860884424458385),(612,864757655888633920),(614,35738154770449),(616,8214690355266556165292224770646037),(620,68723033800733),(623,125355600846953),(627,129757741752521),(628,2515281262251981731506388558430236),(635,563005482315620381),(636,1139536612759576738),(638,1747456585514975276),(648,70126147029208501911461908),(649,109957672927265),(652,2804229396313730621446),(654,1153027620096876720),(659,35737684910102),(663,68726725238869),(666,1139533859148005463),(668,110016935620930912435929147),(671,7121258459653295325332),(673,1008872844031688745),(675,139103590490308),(676,37782953708079925550268453),(677,106115020144790),(678,4021863141561068118101),(680,1044941228771451043),(683,51133398310982),(684,1071986468787331217),(693,563017030409134125),(701,2211045119104011747347490360803356),(705,53329870954504),(714,262472306053458114634320543810),(715,108307734503444),(718,5192923314532387418862562397405334),(720,68725987065885),(721,129757943210147),(726,3837386691974577856580),(727,1639370194458083372),(728,572013783364001814),(733,2150170653798176453410861072367660),(734,633893310382759229058416877628),(735,50583239294995),(736,130616485163966472),(737,1135037413527748780),(742,131400163369054),(743,1648386740299874350),(745,16040706222),(746,125908377215139),(748,959367887847710748),(751,77379554490088964776173728),(753,1008898683628757088),(754,207994783005536658841307095046),(772,69825297096763),(774,7416460413525734523015),(775,9664471073),(780,722988418703555085364703068164),(782,807170154911494033511581073480),(783,6014106990224215670825),(785,1153060607929000124),(788,572025878663061533),(789,557139516642253234127217361041),(790,21441953300487),(796,572013783364026447),(799,1824004582758588422),(802,1751936540138848260),(803,982957640490018032547256713288),(804,1769950938648330244),(805,1787965337157812228),(806,414377898519330836),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(811,269902968788186869195566759980),(812,178283314408939000453610389508),(814,3318025),(815,563009333156831302),(816,1842007436194955310),(817,563017030409265229),(818,77378373754312371251134556),(819,31435797993673398306627605),(820,455616642962588512647180361801),(822,29139004432392),(823,262470492037476332793191841836),(824,1153047412447191216),(825,3219739),(826,1769950940997263366),(827,3318043),(828,108311895253074),(829,3350817),(831,3252517),(832,105561505751093),(834,3350821),(835,2555838656236901012812690897838146),(837,3252519),(838,47833654919175),(839,262473514794756239832910438421),(840,3350823),(841,1769972931565568044),(842,1787960941393371154),(843,1783483730447679532),(844,1801471740275482642),(845,1819512527466643500),(846,1842030525603495980),(847,4612140932571314167849),(849,563003284903239712),(851,3350833),(852,14352044320389790793794),(853,1026867448915394565),(854,3136216737647807332357),(855,14499618272979467206722),(856,14794766178158820032578),(857,32040297616812779986280454),(858,3837386691973973352455),(859,307041168638452088749129302044),(860,441397847553171506),(861,468412297619251205),(862,3187007),(864,138548599619708),(865,9445746394416597770433),(867,40134791921671),(868,1153060608197533909),(870,436895898267099168),(871,3252549),(872,32947139744644019507281964),(873,3318085),(875,53327656263688),(876,139102986444981),(877,3252551),(878,3318087),(880,14942340130748496445506),(881,218259904036963),(882,14610298737421724516418),(883,8302007727800557510816),(884,35737148039185),(885,802216581217963559589350285382),(888,59927746158624),(889,1787969188669833225),(890,3318097),(891,1153052359980818577),(892,38387896273771601955930159),(894,3318109),(895,8302034753247350751377),(896,3318111),(898,1031430430090764457),(899,2576175536713586101950408737439805),(901,80273342496875),(902,981897982156013608),(903,990909029500231813),(904,1026900988382969956),(905,900800198816596040),(906,954843394345042004),(907,38388006936217796808704029),(908,864771401797632064),(914,1134987379439861884),(917,80273342496894),(918,80273342496854),(919,80273342496870),(921,15944260919304),(922,657604719426961424),(924,21103644608692306631059482537755820041),(926,468396903785209861),(927,8275485590898055752009130818682912),(928,1349339381516730461448339247845405325818740740),(932,144294180267732053650733324581469654499332),(934,954868682508107837),(935,119989097659022580941733892),(939,1031445275242733716),(945,12953395335),(953,544975691784421417),(957,1031430430359199906),(959,544758907138607916221928480809),(960,116560312991796),(961,102814404739219),(963,584374197137547174708000391333),(964,1008886589873487968),(965,8302030245798761267240),(966,119989097627480888594112530),(967,1842008535035191302),(969,572010485164728385),(971,314474552821518694062750154812),(973,69218862422772157221511304),(975,53330676514864),(976,7859047130865517207614),(977,1139538264174731440),(979,1031448024021803144),(980,262474421489161483201370275844),(981,106115020202153),(982,3984965149811403989012),(983,544992186539229222),(985,1013423728363749521),(987,544992186538844167),(992,7268503610982702424105),(1000,4095650118955552137298),(1006,3837377668281373466665),(1008,123709353992393),(1011,139103590424764),(1019,1026930674324283433),(1027,14905541226988472623148),(1032,2150098844208105591415719610859524),(1034,2150098844208105591415721020260358),(1038,8412544059460069523593),(1040,119860593524856),(1042,563017029469773901),(1044,7181320242),(1048,80273342496888),(1068,554003234286264358),(1076,15089828501748629823497),(1083,563003284902903825),(1094,468430992672546863),(1099,141304223694912),(1101,572010484829118496),(1107,463922444504809545),(1108,463924093772251215),(1109,69827377741886),(1110,51682885672982),(1111,4464575992130506661895),(1112,2150187986168168849249794175631432),(1113,46733271195701),(1114,463922444504735766),(1116,40134120751121),(1117,1013432525396541492),(1119,92367433441385),(1120,65289853477490068022427795),(1121,68723033915421),(1123,1067469668241670228),(1124,1134995625105686592),(1125,495453140528439366),(1126,88518739886144),(1130,3837377677628094578708),(1131,118478567708927282362253318),(1132,139103792046276),(1133,314467601055266502029913276420),(1135,990910679573176521),(1136,47831507435527),(1137,1026943868463816800),(1140,1153060608197492924),(1141,959370087072440467),(1142,2109623158496576760461501847879684),(1143,98964435640381),(1144,3837377671029682503685),(1148,70124818818631641123307656),(1149,1139534415078695060),(1150,47834460618772),(1151,22542136090629),(1152,9445872507302470000848),(1153,382843355748802580),(1156,7416460413525734768776),(1157,292763116192899092),(1158,572025878662783005),(1159,454896551270359060),(1160,69827377725500),(1161,1044961021927170212),(1162,8560262144832491298952),(1163,68725651243059),(1164,572010484829143110),(1166,274854729019115366590001463342),(1167,454910296508039221),(1168,292763116058705949),(1169,4538191810746502094868),(1170,68725584339004),(1171,1139514621721690274),(1172,3837377671029682733097),(1174,262473514794756239832910438404),(1175,170158797841034064484128716721079984373764),(1177,262470492295739760873408970758),(1178,292763115253374996),(1179,123315119627687931564097602),(1180,463926291520200745),(1181,3837377660034230853670),(1182,54431530385428),(1183,486445391383175204),(1185,544994935452770340),(1191,12080291861),(1193,69827377856604),(1194,67626139820052),(1195,1153027619828400288),(1196,722987208486467894123423760388),(1201,4021858607171692167176),(1202,38387896237737305700835372),(1204,563017029805252677),(1205,468414496642506790),(1207,68726725247027),(1208,4612172464368527114300),(1209,29139809861637),(1210,869298644079460514),(1211,1153027619626959008),(1212,292763115857379348),(1213,9194176532),(1214,139103792046244),(1215,382843355278901268),(1216,101167217877140),(1218,88859885128365020432375848),(1219,53332018757661),(1220,12885696545),(1223,1134975282328559701),(1224,8302025743848468717728),(1225,1153045214430691535),(1226,53332622934045),(1228,123155436830816),(1229,7121298999747529801873),(1231,468414496642506788),(1232,47834460635158),(1233,571992889958408224),(1236,563000534983155732),(1237,572010484829044787),(1239,40134926139412),(1240,454903698095939622),(1241,92365487071272),(1243,810716658913746996),(1245,101166210342935),(1246,563017030140862524),(1249,864759852227338293),(1250,9298023809293779116180),(1251,130304812490844),(1252,123151745294369),(1253,8744301682022133604372),(1254,557139516457718228401803034772),(1255,68723839205405),(1256,77379554481078465979482257),(1257,105564390883361),(1259,4058752127208035762198),(1261,68725315903517),(1264,756671264898998300),(1265,869298644079460476),(1266,46732801130504),(1268,468418346611146793),(1270,314470321470415540720478142508),(1271,15089828501748025819153),(1272,8560302678878136598664),(1273,563007134804615245),(1276,2150098844208105591414070947512326),(1278,101166815166614),(1280,1139532216055480440),(1281,109959283810345),(1282,140754468774076),(1283,463918595878494230),(1287,1135012671898640556),(1288,1031425481885515909),(1289,495453140528439334),(1295,292768064599228445),(1297,454917443333464069),(1298,1139516821281816738),(1300,65977208004695),(1301,69827377872958),(1302,138545310736445),(1303,1135017062092513341),(1305,125355601207437),(1306,436899197472735261),(1307,1026899887998705680),(1309,262474119626695511910847709250),(1310,103366442524805),(1311,14315051745353585434628),(1312,4612172464368527310884),(1314,436895897998401565),(1315,959366236432547868),(1318,139103590588617),(1319,68727530332221),(1320,3173137230899041058820),(1321,752158315127275528),(1322,3837377666631099293701),(1323,53329065574417),(1324,29139474219027),(1325,572010485097168925),(1326,572010485097603104),(1327,2576168108166656024956687278940204),(1328,106115490029732),(1331,21103644601263457654040081686669410348),(1333,207993875794555023565875363844),(1334,571992890025566240),(1335,468429889805295621),(1339,1823994134915096582),(1341,62870636653088118829883534),(1342,119860593524862),(1343,9445872502344801468436),(1345,869298094323663008),(1346,109962438058089),(1348,16912310332),(1349,68726724984883),(1350,8389484636),(1351,572025876515348512),(1353,76170185763930494244798588),(1354,68725651243067),(1355,68725651234845),(1356,69827176046639),(1359,1139536613296603300),(1360,9999482888),(1361,468430992873914404),(1362,68723436593188),(1364,1842018981268070406),(1365,37480722203628425615786028),(1368,4058752127208774099017),(1369,32038895664264827462058000),(1371,262472305868950137102397882384),(1372,262470492148165809933201719312),(1373,563017029805285453),(1375,25390246441303524251942918),(1376,106115490029716),(1379,14563614787),(1380,32038858743756181790359570),(1381,1153027620231151761),(1382,468430992672219143),(1385,46731995906053),(1386,35736879530001),(1389,3837386691975785865248),(1392,7674638251220450508936),(1395,486445941273698372),(1396,468414496172720164),(1397,8032148671856153285989410246230045),(1398,139101174407332),(1399,47831507533831),(1401,108312969494662),(1404,119860794826872),(1407,8523702366),(1408,8053858337),(1409,123616465476733269268643844),(1410,69825297129531),(1411,141295700901952),(1413,120897083408414749952999442),(1415,4464575992129231691817),(1416,1026935627428962436),(1417,468418346611163177),(1418,572024229395554336),(1422,563003286043754525),(1423,468427692459982865),(1424,122408425186410819356295234),(1426,238715522013962260),(1427,50583239319571),(1429,119688342092277903713206338),(1430,436900846203641888),(1433,563003286044188704),(1435,562985691710226461),(1436,972894630655205523),(1437,69827377872990),(1438,47833655017479),(1440,4021863141561068068946),(1441,4612154448320548937801),(1446,32946918275626545650696196),(1447,2211030262614319319231187575676989),(1448,468430992672694351),(1450,35738154803217),(1451,722988418740655753939327975428),(1453,468430988847120391),(1454,563017030878896181),(1455,7859218307238809895077),(1457,455600322464023716252833472585),(1458,9445746394416597770400),(1460,1153027620231151785),(1461,140754468774108),(1462,1044961020786016365),(1464,896320791800627335),(1465,30225949719762040749342724),(1469,8412544059460069523588),(1470,455593370328782586904215863359),(1471,572024229798355023),(1472,2990417),(1474,57430765509111132375515144),(1475,2150168177918503742550628840783876),(1476,58337681405932864185581713),(1477,1031448024491663561),(1479,563003285842878496),(1481,52232909922324),(1485,1139536614907257008),(1486,1639370194458026028),(1487,30830486416546749686530052),(1490,68725986992195),(1491,29139205857302),(1492,53329870954518),(1493,436884901539848214),(1495,4612172457768235868181),(1496,544991084745760809),(1497,69825498636355),(1498,5839020054),(1499,382841706011574301),(1501,66525352976425),(1504,1031445275242299525),(1505,1031443076219478164),(1507,14227628085),(1508,40134322061329),(1509,123153825849411),(1510,292768063391268881),(1515,125352446599235),(1516,35738289143837),(1517,68723839320093),(1519,22542136016913),(1521,8449622216635707891860),(1522,109959283499049),(1524,1153045214162182304),(1525,14905446628856040898589),(1527,57179504140296),(1528,69827377520690),(1531,128108407095337),(1532,436884902144081949),(1533,441403896880578610),(1537,125906229469332),(1539,40134926057492),(1542,572013783632502857),(1543,33551602663459632861003820),(1545,8707908163810620702888),(1546,88859885128367218314510342),(1550,959366236768223379),(1551,16912310364),(1552,170161456337575601869779096912309474443270),(1553,8412255762555745935380),(1554,563017029805056045),(1556,563000534513369133),(1557,14905446626656480772125),(1558,5839044627),(1559,56630687899667),(1560,22541934690321),(1561,2150185501824502583400235148558340),(1562,105007723020320),(1563,81918515552288),(1564,121504558719036),(1565,7859195762299617910844),(1566,68725181423645),(1568,563003286044024861),(1570,9445746397716005167305),(1571,1324083581899038729),(1572,25390246441303524990058502),(1575,311992929976338370547801489474),(1578,563017029335531597),(1579,1013416031178473632),(1580,563003284634443793),(1581,1134986277444886544),(1586,104465954029703),(1588,69826371084375),(1589,9445777914665784180911),(1590,2576128491667288936085707345477676),(1591,53332622811168),(1593,125908377215140),(1597,1026913079789002789),(1599,40136536653841),(1600,1071984268623061157),(1601,32989308690452),(1602,32038674249289998237229062),(1605,262470492037476332790507159556),(1607,53330676531260),(1608,454892702778335252),(1609,8560118009301034123397),(1610,116553870123029),(1611,2150173130585465956269840052797468),(1612,810716658577932308),(1613,572004986935435337),(1615,103366241099940),(1616,119687567288493311217205314),(1617,47833252274185),(1618,3837283095438514462741),(1619,14315123807345938309124),(1620,117110136447109),(1622,2150158270771006118239077111218180),(1623,69827377356839),(1624,3837287601237500936200),(1628,3837377666631099293704),(1632,66498779134955314234564706),(1633,53332488618001),(1635,53330676531248),(1636,122106193731489567527477280),(1637,1139534415682830481),(1638,1135026966690889852),(1639,10773132750418941878293),(1641,468429893160902701),(1642,572025878461669447),(1643,4685936917166730846270),(1644,2150190453584401461496005454520324),(1646,572025877991931983),(1647,51683154124822),(1648,69825095983126),(1650,88514981232656),(1651,436889299586457629),(1653,123708011618466),(1655,1139531116745236676),(1657,1026887242675462247),(1658,106113677393948),(1659,633893310161398322718521696425),(1660,7121294492298605027490),(1663,119860593524764),(1664,9445872497403442348194),(1665,67623992074276),(1669,14905446628856040955950),(1670,1135006070466060309),(1671,756673461237555240),(1673,563000534983155748),(1674,9445804946159153053865),(1675,906210194384796718875747663942),(1676,79169199546396),(1679,9445795938959898312873),(1680,109960827437065),(1683,17593662578695),(1686,125906699329705),(1687,12819202210),(1689,69277621870677),(1695,98966181159044),(1698,436891499951816733),(1704,17614096576439607659686150165970026525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744256 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4aa3f6c59b181d 0x1904184412b8422 0x105620d84148613 0x29620c8c57d0321) (w 0x204099441b81ca 0x12ee2bc84ba8267 0x1c1a05dc35d0175 0x2a34138457d95fe)) (q (w 0x1c1e2bc874084e3 0x1d06425857f1121 0x20664488579110d 0x15dc07a85970a21) (w 0xb140fa4597800e 0x1e1c1c04827851a 0x2a3434747878b6a 0x14ea347c483090a))) (q (q (w 0x138428d864119ea 0x13fc285868f0986 0x24b447e482b88e2 0x812068c00301a2) (w 0x34434c8141059e 0x1b8437187210bfe 0x34637286b10d5e 0x11ca0a0c2d71161)) (q (w 0x132c492852f169e 0x1ef2102c47107be 0x157a167c8030b02 0xb5e0d58c030cf2) (w 0xb84239c5a500c9 0xb5e69682d70cf3 0x202a34cc7d11675 0x2dca371c0050536)))) (q (q (q (w 0x424085840d0062 0x8042428487024a 0x1f4623880ef02c2 0x34321fac50b07e9) (w 0xdba416c0e11806 0x1f441fa882d0c72 0x11c428d88a50dc6 0x20cc44c8545075e)) (q (w 0x1c44885810faa 0xfd6699836f800a 0x1dba31cc2f716a9 0x165c3ae46e393b6) (w 0x209466e868f09c2 0xebc2a282050c02 0xdbc1fa857705ae 0x13843af800708e2))) (q (q (w 0x8144128cdd0d1e 0xdbc30083af0a8a 0x3423e8c3f508e2 0x81444588230b2e) (w 0x337430088250a8a 0x1f4416789e108e2 0x337434784e1000e 0xfd41028601104a)) (q (w 0xdbc23883af0a8a 0x20ac34c814081a3 0x8144128cdd01a2 0x11c400383f50c02) (w 0xdbc2a28469075e 0x14371881881a3 0x11120a0c0d1000e 0x20641dd8c3d022e))))) (q (q (q (q (w 0x1c06884df000a 0x1c0a085790eda 0xda416f411781a2 0x1c2bb88fd0242) (w 0x28da0a0c9a1072e 0x8641e9816b011a 0x8661cb84df0aee 0x1ac1e5802d0245)) (q (w 0x32c20a8044805b 0x5ac51b828f072a 0x137c234857702ba 0x2e7c67983ec808b) (w 0x11409180511552 0x130c26584dd005a 0x39c10c83690906 0x10a427f814101e6))) (q (q (w 0x11f44d088ad06be 0x79423483af08e2 0x140688819022e 0x20a41f6402d800e) (w 0x42c08482bb02fe 0x16642cf820d16ba 0x23f2022c2bb07da 0x50606880f30d56)) (q (w 0x132c297854d0409 0x1804220417f800e 0x3374220421998aa 0xb40a08219008a) (w 0x7940bf8bd708e2 0x140688819022e 0x20644ed83af000e 0xb60688005000e)))) (q (q (q (w 0x1163478b4112a5 0x3463b2857f0edd 0x45e4148a3b0bfd 0x268408b80d51265) (w 0x23f424283b30996 0x1c2c2882508e2 0xfb428581d681ab 0xd7406a41178e52)) (q (w 0x11c466e860111fa 0x45e49b811681ab 0x3d41ec810b01a9 0x222c41182d702fa) (w 0x2a142bb84710afe 0x37c0028741026e 0x34206ac02d000e 0x1804412804509c2))) (q (q (w 0x41406a820519ba 0x143a0847101be 0x283a022c007005a 0x12bc30b40d18422) (w 0x1442940d58c06 0x154a082c86301bf 0x1143fe41418446 0x2f320bec8090ff6)) (q (w 0x2442a416582ca 0x10a466a417f800a 0x4ec09e8910840b 0x109c2128b3a8277) (w 0x1d9c0348776827b 0x1f5400487c480d3 0x92c12885748423 0xf0c09c83c08433)))))) (q (q (q (q (q (w 0xb3e28a85de84a3 0x7d216bc4eb1715 0xb1c0d587050506 0xb7e0b687528507) (w 0xafa1b7c58f0505 0x22c0d343b38d82 0xf2e02288a0834f 0x21ea0d6c1ad03f9)) (q (w 0x22421e5c3cb131e 0x29821ecc7d50b02 0x2df466b43f593c6 0x2b9a20ac39d0a0e) (w 0xce44b544458af2 0x120e0b0876888e3 0x12be08f88690249 0xe461c889b70fe1))) (q (q (w 0x129418b86e71175 0x15dc320878102f2 0x16a46698064862f 0x138628383728997) (w 0x1fca031c0630e51 0x9b432b452f8a0e 0x24440328ab7192e 0x15f421183c30386)) (q (w 0x42c34586f30c96 0x2fc2e388b50dca 0x1fc400387db0fd6 0x11e423b85f50336) (w 0x15fc2fc839d0ade 0x1bcc65883c284db 0x173c39087230d5e 0x19243448c468a9b)))) (q (q (q (w 0xf0c589803100e2 0x9b42a684270b5a 0x11e423b87db0fd6 0xe742b9856f049e) (w 0x28fa136c57f0bf2 0x1b541bc44278d52 0x2bbc55f8c49095e 0xdb44f983c48aeb)) (q (w 0x8de145823686db 0x1921e2c5051659 0x93430b45978de2 0x2c4a126c60112a6) (w 0x19040ea459f8b16 0x1d744778bd883ab 0x15ec03245ad8fb2 0x9b445345df9222))) (q (q (w 0x89c6368a5e84db 0x16b44e7831d063e 0x180419987db0fd6 0x244403284cf09c6) (w 0x1f8c3f4875d05f2 0x1fcc3f7819b0fe2 0xbe4138852c8337 0x2aec292427189b6)) (q (w 0x2343cd45ad89ae 0x14bc247408d88da 0x6b21c8c7e30722 0xf243ec41ad8116) (w 0x16043dd848f8336 0x1f92297c7ef0fd2 0xa62247c391091e 0x184c1aa82db04c6))))) (q (q (q (q (w 0x14ec2de84c305c2 0x13fc13645f58c02 0xe740b38b130bea 0xcac3f9807f008a) (w 0x52c3f887e902f2 0x1904297848f0f76 0x66c3ec83910fca 0xffc18b87df0fde)) (q (w 0x1f940cd87d90fe6 0x9c203fc7e30722 0x13e404c419b82d2 0x240204cc28d0622) (w 0x25d403f426d8c76 0xc5e2348cf684e3 0xe4627684f508fd 0x25a21ffc31100fd))) (q (q (w 0x23ac549440d881a 0xb1c3da89750a7e 0x1eac19383b288ff 0x2465482c70f6a) (w 0x71c0e5847e8767 0xf421d9c0090766 0xce25282d70066 0x296c63783bf1571)) (q (w 0x58c092807b0a56 0x2d7c019887b0a0e 0x22640d78ae91096 0x1f541ec87771066) (w 0x2b0407083f5031a 0x17403381bb114a 0x23ac51e87251122 0xce16087b512ea)))) (q (q (q (w 0x5d44648a570ea5 0xcc0db82311506 0x3841fa87d50666 0x1ed44ba8a3d1582) (w 0x1b042a540338582 0x25d451e803300cf 0x97a019c2c10f6a 0x124c43d87530a62)) (q (w 0x12c0b1815f0922 0x19c08082b7023e 0x12e16087770f6a 0xfb455f8477140d) (w 0x2d6c5518655081e 0x226444389430b62 0x97403341b79066 0x3ac15b818d036e))) (q (q (w 0x41c02580e101c6 0xb0423e82bf114a 0x5d4060404b8eee 0x5d4252815080cf) (w 0x1ec42587531182 0x1c9436087d50102 0x30603583290582 0x1ec06080670ea5)) (q (w 0x1f540c68a5300d6 0x94c12c81cd07b2 0x30607f8a9280cf 0x7340608067056d) (w 0xca4448804b0582 0x22843ea83d90066 0x103c2ba403390da 0x29aa025c5550aa6))))))) (q (q (q (q (q (q (w 0x2406f40678e7a 0x546563882e81bf 0x21720dbc0e1056d 0xf2a129c86d0796) (w 0x96607a800508f6 0x17a212fc0ed14ad 0x1d9a055c5f10156 0x2ca1fac769000a)) (q (w 0xa342f880ab079a 0x2ce1758a948157 0x125223dc40f1699 0x11fe26186110f82) (w 0x10c21d5c3ab079d 0x33e414144198832 0xbfc26d89168507 0x104427e448f9186))) (q (q (w 0x2c9403281950c8a 0xbfc26c88e11932 0x1fa248c07f01da 0xbfc03244ed8582) (w 0x1fc4a78c9489eb 0x193426c876689fb 0xb62297c29d09fa 0x130c29742d98512)) (q (w 0x190416c81b50f0e 0xe0c0c6829d08d2 0x214c17f890e836b 0x13f402287670f8a) (w 0x30f43b442d9853a 0x6d41c044fd909e 0x6d627e82d90b1a 0x542c9808b07b9)))) (q (q (q (w 0x11a40da838307de 0x1fa0dac14b04a6 0x640da838399d6 0xf7627881d4836b) (w 0xeb401f41b5836a 0x54234801b09d6 0x190425286c3094a 0x14f45b280f6807f)) (q (w 0x3de234864102f2 0x14be437804510bd 0x347c0d381ad0b85 0x52c162828d0b26) (w 0xa5c24841a78c82 0x1d9c248c07f1186 0x1fc27e80450f8a 0x5440d3817912ee))) (q (q (w 0xfc12980f70a5e 0x52c00c8029036a 0xb43cc40298c82 0x64c248403f8f2a) (w 0x1f143b380f789b2 0x94c27e80451026 0x1fc1e4852f0296 0xfc320817912ee)) (q (w 0x1da40228766834f 0x130c1958664836b 0xc5c047817b13a2 0x18041b2836707a2) (w 0x846668a7d004a 0x11a4320814b0802 0x25dc03f408f894a 0x12943208b64862f))))) (q (q (q (q (w 0x17402d82be87a3 0x23c0bc83d080b7 0x13ac0ea408f834e 0x23e01481a7011e) (w 0x69e16285930aa1 0xf46432804510a9 0xfc216cc2d909f9 0xf7401f8111021e)) (q (w 0x112c2e98d148923 0x13ae1f78641051a 0x169427f85cd0bd9 0x14bc17080650b7a) (w 0x94c234864106aa 0xe0416c44fd8296 0x1fc27e82890366 0x13ac195817912ee))) (q (q (w 0x19040a58253007e 0xa404783dd0922 0x2b2c33c85588053 0x1f0c07b8764807f) (w 0x212c407884d0792 0x25dc03f883d0296 0xa43c8864102f2 0x23e05b8a248053)) (q (w 0x14a407bc5071079 0xb66426883f0a26 0x23a431389cb1081 0xdd43b243818f86) (w 0x1f0c1c082e1144a 0x18f4422880f0f22 0xb14146859c86eb 0x494083804d06ea)))) (q (q (q (w 0x144c31e8791023e 0x1b6403f82790656 0xb6641f82d90986 0xaa21bac6bf0641) (w 0xbf403283818456 0x1246247876487bb 0x1d9442680f70b41 0xa441f82d91096)) (q (w 0xa0e1418d2c81ef 0xbb44f686471655 0x14b448886630602 0x219443185410af2) (w 0x140c2838601102e 0x164c0d382830a12 0xb66283886702c6 0x10242298b810b5d))) (q (q (w 0x254c2968a5705db 0xb841808ac101c2 0x26cc00786170a8a 0x2654283850905b2) (w 0x180403f80f702c6 0xc06283876885b3 0xb6418087710645 0x38452b8c5a85b3)) (q (w 0xb0410a8ac11712 0x9d453742158656 0x15d421386a502da 0x2b45bf81970dc2) (w 0x16a43b78ac90a82 0x138410a82e10c2a 0x1db42c388ab019a 0x1dc43b087590eb6)))))) (q (q (q (q (q (w 0x135c30083330ed2 0xb6426384db09a6 0x43c225419780fe 0x2c52380270a7e) (w 0xb040d387630ece 0x1c7429c83208017 0x13845bf86e10d8a 0x1dc43b0876f1156)) (q (w 0xccc0cb85450ed2 0x2c26384d70c02 0x1fc16c84d309b6 0xb6426d830101ee) (w 0x65e043860c8017 0x21b412983b30065 0x2e03f800b0067 0x8561608a3d1331))) (q (q (w 0x244416cc4c30ead 0x40461d43b396f6 0x276c4288999070e 0x218410a82e10ed6) (w 0x3fc3c4421580fe 0x2144261870f0766 0x21840e680070c2e 0xc9c22582bf0bc6)) (q (w 0xb04170830f12ea 0x1d1a0e6c6010f3a 0x76403d82631336 0xcac15f81bb03b6) (w 0x1e240cb87c90bc6 0xb04159818d11d6 0x178c14188e2832f 0x65c42880070aee)))) (q (q (q (w 0x28f40e6879d10c2 0x2c43d8215039a 0x1fc16080f70052 0x1abc2d586928017) (w 0x15cc21585cf0e42 0x2a5c2f986030ae2 0x224c26d861b0c2e 0x20dc45f88a50ef2)) (q (w 0x25d412181c7113a 0xb8443e81bb0316 0x47c00981b6832f 0x77a0dbc8bf000e) (w 0x58c0db85930352 0x21bc08382c10416 0x1ee43bc8327057e 0x21f4160830f032e))) (q (q (w 0x6de0098a60832f 0x1ee42208283117d 0x1c43741cd8aee 0x65c0db81cd03b3) (w 0x1fc005802901ee 0xc4404c851c8017 0xb0400581270c7a 0x31bc274400b80fe)) (q (w 0x5fe0bf8864832f 0x14620dbc53510c1 0x2d6c49f8a57081e 0x218c63d87451272) (w 0x106c02541cd8f8e 0x1d0c2a0819502da 0x1406f8211071a 0x5fc0db81cd0012))))) (q (q (q (q (w 0xa456584df0c16 0x18f41958b690016 0x1344fc404b8fce 0x58c0768ba7024a) (w 0x220443887cb0eda 0x2d6c55f41cd903e 0x3b42a9876f081e 0xaa42fd829701ea)) (q (w 0x82e0ca821b0fba 0x3b425d84b31865 0x1f343ad854102c6 0x85610587cf0f7e) (w 0x73410a820b0f91 0x289412182e109be 0x37e06f8862839b 0x2c02580290399))) (q (q (w 0x16342d98c12839b 0x2c14e80f7039a 0x55a0e6c04b0626 0x2f0c087815787fa) (w 0x16cc33880ab1a7e 0x31ac0958c93010e 0xc9411781c711f2 0x9fc0e682c50b26)) (q (w 0x3dc0258a250616 0x90431e800b053a 0x2a8c20783788097 0x135c0f540ab9286) (w 0x4ae349837481ef 0x3c465641cd9156 0x82e17188b283d7 0x8564d18d0b1991)))) (q (q (q (w 0x17dc5ae422f8ca2 0xa0e002886084ff 0x11fa160c68d0605 0x65452087ad01c2) (w 0xc3e17b869c8617 0x1a7a13fc27f0549 0x1fa188c77f0986 0xcac632400f801e)) (q (w 0xc9617983108627 0xdd61a0831f0605 0xde64b283990305 0x141c3af89891639) (w 0x11fe27b87788767 0xae2259c25910f9 0x140466f44df81fe 0xa0e141885089d3))) (q (q (w 0x1ef4275cd0f0fa9 0x1ff417c876889fb 0x30c11a80a28a13 0x143fe40a38192) (w 0x135420c40c38ff6 0x1aa465340c982c6 0xbf40cf8614846b 0x10660b08d18833f)) (q (w 0x1cec37b83950ba5 0x1c321cac15d02da 0x34c16786e717d2 0x141429244d58666) (w 0x146651e807e8a27 0x14c603c80f10241 0xb43e284a509a9 0xb63e986410f8e)))))))) (q (q (q (q (q (q (q (w 0x1d6a29cc5a10eb5 0x2c01687c9091e 0x1f52016c3af0fa6 0xebc3e9802d0096) (w 0x1f1400387c6805b 0x152e2cb88068a7f 0x26a22a8c60b09f9 0xbcc4d4455589b6)) (q (w 0x165e26385288aeb 0x215a2cecc2f0de5 0x196a2d5c8990012 0x3b44bc412d825a) (w 0x88c68145b182c2 0xbbc378834516ba 0x6960d2807e8b87 0x1fa159c2b300fd))) (q (q (w 0xad403f42b7856e 0xae615c807e856b 0x40a158c2b100fd 0x3fc03f4103853a) (w 0x406080807e81ff 0x1fa156c2ad00fd 0x6a403f42c7858e 0xb0e161807e8353)) (q (w 0x1fa186c30d00fd 0x6bc03f41ab8356 0x6ce14e81b2835f 0x1fa157c2af00fd) (w 0x260403f4315862a 0x17a64e2807e8bc7 0x1fa2fac92700fd 0x207403f460d9422)))) (q (q (q (w 0x191e576807e8c4f 0x1fa324ca6100fd 0x5c03f451d8a3a 0x1936541807e802f) (w 0x1fa331ca4700fd 0x307403f4665939a 0x19e6654807e8ce3 0x1fa346cc9f00fd)) (q (w 0x34b403f46698cd2 0x1a6662b807e8d1f 0x1fa1c4c38900fd 0x1eac03f44bf897e) (w 0x1a96680807e8d3f 0x1fa184c30900fd 0xa7469f45d98bb2 0x9ae135807e8d57))) (q (q (w 0x1fa0efc1df00fd 0x23ac03f46bf9672 0x1b0e3bd807e8d83 0x1fa00ec29d0039) (w 0xcc03f425d84ba 0xa7626f807e8067 0x1fa060c0c100fd 0xdbc03f40998132)) (q (w 0x5e43cc830880ff 0x4f410283c286df 0x3ec35682a889bf 0x1ab65c9859481f7) (w 0x1cb2362c18f0551 0x6d236cc111021e 0x94c0bc8699187a 0x1b8e3cc884f0296))))) (q (q (q (q (w 0x1d14382c07d0cd9 0x1734437470f88de 0x14ec2d284ff0ab2 0x1d14261861502f6) (w 0x230c38289a90bee 0xbfc320870f0932 0xa40a5886d0ed2 0x17362bf88648ab3)) (q (w 0xc9c0c681071709 0x3842f182b71172 0x1c3e03e84ed135e 0x3842a08cc1056d) (w 0x41c03f811d10c6 0x244422581c70986 0xc9c25f82e104e2 0x1f1c34f886f10ca))) (q (q (w 0x5ec3a2807d0e1e 0x1a64276876902ba 0xa443685cd0ab2 0x190437187990296) (w 0x47607881ee80ff 0x7fa0f7c2e7061d 0x1a5c577864b14ee 0x268c47f831d100e)) (q (w 0x5a45fc82f505cf 0x112e6378a66861f 0x1e3225fc0e303fd 0x46a2acc4bf105e) (w 0x254058864b0216 0x51c25a812e812b 0xa5c33b80950286 0x18e4152869b0d2e)))) (q (q (q (w 0x3b40b082f9139e 0x3b417f89a8812b 0x19406a857a8163 0x89c0a041439222) (w 0x192c63786e48283 0x10ca2bdc0f10226 0x1a7e29a85cd8296 0x173643685cd10c1)) (q (w 0x8421ecc29b07b1 0x21ec14d802912d6 0xf642e6869f1016 0x173434f887b1016) (w 0xf2e00283ca8537 0x21821ecc47d04a5 0xa6c1ec83cb0296 0xa6c23e83d90186))) (q (q (w 0x30e18f82470496 0x1da214dc18f12c5 0x2d6c32843d985e2 0x16be20885ae8b9b) (w 0x1a7e179861716ba 0x157a387cb150cdd 0xafa2c8c5910356 0x6542d747219a5e)) (q (w 0x16be1018aa50826 0x17bc3a284470579 0x1da215ec5930dee 0x1cee43686f7891e) (w 0x1ff2184c1790611 0xbfc2aa43d987b2 0x1556430876910da 0x13ee27d85b3071d)))))) (q (q (q (q (q (w 0x1d4a398ccc30e61 0x19b43a3473d8cda 0x123c39e47598ed6 0x13bc3ac873100d6) (w 0x11a4236845909f6 0xf3c0358447082e 0x130c2c6838507aa 0x105e1fc83ac87ab)) (q (w 0x13be28d83d50012 0xe142ad85b30e75 0x6da277c4ef0b1a 0x105c1ea473189e6) (w 0x54a20bc4ef0e62 0x10fc21e85ef0a66 0x37401281ed0876 0x8f408186ab0366))) (q (q (w 0x15842ad8bc30082 0xb5c234858d070a 0xf5420b87a709e2 0x54e0f681b281bb) (w 0x22840c684d90ee9 0x54c2f541ed81ba 0x11c21e84351902 0x2f0c2d98a0115f2)) (q (w 0x16341c281ed19de 0x163448980dd07aa 0x37400e8bc281bb 0xeaa00ec385091a) (w 0x13ea06ec02108b2 0xfdc1e7848d08d2 0x16342ea836707e2 0x54e1c2801d0d7e)))) (q (q (q (w 0x54c06e846300bd 0x163400e8389070a 0x1d1c61887c881bb 0xd644c441538ed6) (w 0x17740a9852d02ba 0x6ac15682af0bc2 0x111c23689130ab6 0x123407084c300be)) (q (w 0x37416b83fd1786 0x175400e86bf0712 0x14b200ec58d070a 0x11b4307405f8c1e) (w 0x54e5ef87d481bb 0x54a0f6cbdf0eb5 0x38462d81ed09b6 0x17c26180dd0926))) (q (q (w 0x23642368447070a 0xe5202fc58d070a 0xc04295815d06b2 0x17742f08459088e) (w 0xb84486860116ba 0x15f206ec5a500ca 0x1ff20a9c2bd19ba 0x17f40a98507058a)) (q (w 0x1d5c07080dd054e 0x2d7426184d7098e 0x740a8895300ca 0x180402f81ab031a) (w 0x17742eb85e10b4a 0x17e1c2858d0ab6 0x144468980e105b1 0x4a06ec38505e6))))) (q (q (q (q (w 0x16342b0847d00be 0x5b43a2405f870a 0x22920a9c2df0012 0x14ac526886d0a0e) (w 0x11b402f8153088e 0x6b40e5878880bf 0x14443ff828d1212 0xb143ff41538b1a)) (q (w 0xe141e3851102a6 0x6dc43d83cd0b1a 0x54e00e84a500be 0x16442f082c303f9) (w 0x16341c281530356 0x1ffa0a9c01d079a 0x1dac0a681ad8016 0x21ec2368747075e))) (q (q (w 0x129402f87c9036e 0x19b43b541ed803a 0x1d1c3e4807b03da 0x74252805f08da) (w 0x63416281fc83db 0x14443ff828d09b2 0x12942c68385078e 0x169411c42af803a)) (q (w 0x6ac2c880ff053a 0x6dc43d8385055e 0x7b40a9876b079a 0x17e00e84a500be) (w 0x17dc0c68b6d0c29 0x1dac17f88c309b2 0x6dc43d858d070a 0x157a0a9c01d094a)))) (q (q (q (w 0x6b20f6c5b7035e 0x169430a876b05f2 0x16341c283af0ab6 0x21ec43e860102a6) (w 0x54e00e84a5036e 0x6b643683b707b1 0x17ac2e282070e75 0x8e614689530b4a)) (q (w 0x14a40ae84a905bd 0xa3411c886d0a0e 0x8e400985608473 0x54c02f858d08fa) (w 0xeda11cc4c3070a 0x17c2c682390b66 0x6b424c82a88473 0x16cc54f8009031a))) (q (q (w 0x17c2c683850c16 0x21b43c9880a835b 0x11f40098953053b 0x8e40a981ad0986) (w 0xe142b084e70b4a 0x12941fc41ad8b1a 0x1041e983ad003a 0x5402f858d070a)) (q (w 0x560d68c730366 0x156a020c3f90ba5 0x16341c280150b6e 0x1da424c8934802b) (w 0x54004804b0866 0x31cc0c6847d075e 0x179c12b8040802b 0x130c4a985a50be2))))))) (q (q (q (q (q (q (w 0xae2020c4c3053a 0x4c452855f138e 0x236432184c30082 0x129423e83af0016) (w 0x74245815300be 0x561c2858d002a 0xa9a020c6d70e69 0x1cec1cb81ad9356)) (q (w 0x7c40f187208473 0x17c06d823907a6 0x4c2d9818d01c2 0x16dc0d9815308fa) (w 0x244c02383850ab6 0x10206dc5d50b1a 0xd9c1e9808d00d6 0x38402f85d501b6))) (q (q (w 0x156c2db81b302a6 0x16344898047070a 0x3740d887fc8083 0xf4c1cb81ad10da) (w 0x6cc02081cb010e 0x11c00985b30b6e 0x11f4489855b031a 0x54c02f858d070a)) (q (w 0xec4295404181c2 0x296c092889b18de 0x11e28380cd02c6 0x10600a80410ead) (w 0xf4a00ac0150ead 0x158403582ad16e2 0x17546978111024a 0xe142c681ed00be)))) (q (q (q (w 0x2c0a9898901c2 0x3040208015075e 0x299a00ac0150082 0x13842838b7f05ee) (w 0x14243b8876f0ebe 0x19426384db09ae 0x4c2d2860112a6 0xe142c6847d0ab6)) (q (w 0x104005815302a2 0x293400a801d075e 0x562c683850ac2 0x1063ba86291145) (w 0x17e43584a510f2 0x17a046ca290a51 0x1dd200ec01d002a 0x2364450405f8b42))) (q (q (w 0x542c68385003a 0x76283805e802b 0x12ba02fc2f304fd 0x1e3a06dc78d01c6) (w 0xe0a06ec4af15de 0x11464b41518efa 0x89c3cf89cf0f92 0x10443df87cf14be)) (q (w 0x171c300861700ca 0xf2c10841ad9676 0x78e5ed875a8363 0x12d40d641ed8362) (w 0x13ac0b0802b0c2e 0x6c4300860b0eb6 0x1f2c2b588070ca2 0x1594066853f002a))))) (q (q (q (q (w 0x18043df87cf0c5e 0xe743e183a50362 0x1bc41a341ed83da 0x13ac0b0861700ca) (w 0x182c3df87cf0eb6 0x7c618e831f0c02 0x8460d88b3b0a1a 0x127423b85510359)) (q (w 0xccc108862f03da 0x6b60d881e30362 0x1d6c27581f117b1 0x78e0d8860b0a1a) (w 0x1f5c0f6c54b0681 0x58417c8b3d03d2 0x6c406687bf0f9e 0x1c14069831683d3))) (q (q (w 0x1ef4320877d0e6e 0x171418d803f0423 0x1f5c3208b3b1156 0x16843e481e90f7a) (w 0x190426a403f8362 0x1d6c01f87c283d3 0x13f448887d6807f 0xee429e84c30c82)) (q (w 0x2422e81770a2e 0x1f0a11cc7c70362 0xb6199802d0422 0x18040d681f112c9) (w 0x2f6c31c87d70362 0x6c4210802d0f7a 0x8e43ad87370f8e 0x1d24097802a835b)))) (q (q (q (w 0xd1433b826f151e 0x5dc39b84bf03da 0x1efc3e784ad06c2 0x2427e875b0362) (w 0xae0f487bd0f8e 0x1e2c01588df0e19 0x274a015c469035a 0xfa015c02b03d2)) (q (w 0x1ef43e3802b03c6 0x1f5a015c7d703d2 0xac252803f03c6 0xde2097c7bd0f8e) (w 0xbfc0a841ad8c02 0x4bc3e381b10eb6 0xccc330811682a3 0xe643e787bf0fae))) (q (q (w 0x180430b8411073a 0x6c43eb815100ca 0xac25287c3025e 0x230c34c41178f8e) (w 0x1df43e780d5192e 0x185c208851b0f7e 0xa920f1c7d70c02 0x190418b872709a2)) (q (w 0x146c3df877d03ae 0x34c16981e30fae 0x19430086170822 0x11f40d887d702a2) (w 0xe741cc812f0666 0xac25287c30f8e 0x190423785bc83c7 0x13fc06a8c97005a)))))) (q (q (q (q (q (w 0xe640f1811706e6 0x180430b841101a6 0x1f0c3eb815100ca 0x1f1c0d8802b094a) (w 0x1f3c3df847d0a36 0xb208bc12f0666 0x143429d8c9708de 0x11f43df87cf09fe)) (q (w 0x190426187d70a36 0xc8435e86fa805b 0x155c016803e83c7 0x185c20880d3022e) (w 0x1f5c0a880650c02 0x1f1c0d8802b094a 0xb2015c12f0666 0x34c01588ab01aa))) (q (q (w 0x54403286170822 0x4bc19987d70c02 0x14e2015c7c70362 0xac3e481b10a0e) (w 0x2a3c387402b8fae 0xd1426b84c7044e 0x24445ae816f060a 0x165a016c60105e6)) (q (w 0x1094620403f8a06 0x185c301852d0336 0xcac56540d389b6 0x1f4c01587c681ab) (w 0x45e02c8c848057 0x2e2097c2e31905 0x6344bf40b988de 0x3d42ad855d06d2)))) (q (q (q (w 0x66e112834082a3 0x3e45db85fd14fd 0x2a64122885881f3 0xf2c4ed875a8363) (w 0xae3e3802b0f8a 0x30a20f4c5c91455 0x276c1e541f18bee 0x1ce2c580728423)) (q (w 0x21aa0f0c51703c1 0x143a112c849116a 0x8e631986370972 0x1cca122c07f10d5) (w 0x16e42f6425781de 0x8be4b9822e84df 0x1b9455b86cf0dd5 0x171c286842c84ff))) (q (q (w 0x15ac403413d827a 0xab6347802a853b 0x1642f800510dd 0x492157c2110ed5) (w 0x2d6c117407780ee 0x4340018082857b 0x52c24187fc85a7 0x3e42e885f485af)) (q (w 0x116c1a282630bda 0x1ff43cc83910ed2 0xb8431d85b30296 0x1b2431d884f16d6) (w 0x281207cc2d70c76 0x29b207cc0f90c76 0xfb40f681ef1532 0x5c443b803f0dc2))))) (q (q (q (q (w 0x7f401541718c02 0x7be146802a83db 0x1a0d5c1ab0055 0x7e401541fd8b02) (w 0xb36166840a83f3 0x204216bc42f0fd9 0x1341a085b1048e 0xbc4092811f068a)) (q (w 0x5bc4e4404d81da 0x1d44022874285b3 0x8c453d42df8e8a 0x29400f8d2f0566) (w 0x8cc11f80c68463 0x1064052846f0462 0x7c69782d902ba 0x22ac2388764818f))) (q (q (w 0x160402280690fc2 0x1dbc3b481b519fe 0x13fc28b85150ef2 0x184015815902c2) (w 0xafc23084810376 0xb640ae8111018e 0x34433182b480c3 0x31e15f81cf036a)) (q (w 0xadc3b2818d0531 0x130c0da86630cca 0x9a068c1d11222 0x44608781b50cf2) (w 0xad401387830631 0x6d433186790bc6 0x98c06841118222 0x28cc170846f15c2)))) (q (q (q (w 0x183428c82b70c4e 0x43c0da80270cc6 0x182c088802b018e 0x106403082d90666) (w 0x6d2063c1610ef2 0x1ddc068c7690012 0x58416c80c7021f 0x34433185e8818f)) (q (w 0xccc0b080c7036a 0x186240806105b2 0x1112063c1610edd 0x50a088c5a7081a) (w 0x22ac2e485c70692 0x192a0acc6010c66 0x1a5c0e7ca6f019a 0xc7c19c831d18da))) (q (q (w 0x22bc2b5811102b2 0x8c62c0860102c2 0x9fc19b85571221 0xe7405f813d02b2) (w 0x8c43b681530eca 0x6d402280c70b02 0x5bc161802b0ed2 0x1dc43b0816b05b2)) (q (w 0x18424081610ef2 0x120416c8161021e 0x11a42c6826c80c3 0x328406d83ec818f) (w 0x186c29484090a0a 0xac29686170c06 0x6b2087c4db02c6 0x54e5828183073a))))))))) (q (q (q (q (q (q (q (q (w 0x50c6368161151d 0x19418281530a1a 0xf243c281890ad6 0x1614300847d0a36) (w 0xac0b387a48287 0xd6c38587b10286 0x1c94388840306d2 0xdfc1c58713065a)) (q (w 0xd943dc83650e5a 0x1cbc1ce87728287 0xda42c788310056 0x5661ce87a482a7) (w 0xda401588310ee6 0x2bcc413872d06ca 0x1c4c0a983650316 0x60e1b285d50e5a))) (q (q (w 0xe4c1d780291061 0x18aa0c1c1430306 0x133439a817706c2 0x62401589110986) (w 0x11a41b281830f0a 0x6b60a18393094a 0x9c18c80950d19 0x5740bb8a8f0e6a)) (q (w 0x84c579835b0e16 0x1e14305872d043a 0x100204ac3650306 0x25425283611322) (w 0x6b448884c3060a 0x6241c984690c02 0x50c1b281830f0a 0x25419687b4812b)))) (q (q (q (w 0x2561b2872d0e56 0x6240a984730b45 0x1c4c3c282170e4a 0x1cb43d883650baa) (w 0x1ee404a83650306 0x1143d8409586ca 0xd9439680950e2a 0xda44c38026812b)) (q (w 0x50e38a80950f12 0x1e920a9c48f004d 0x43c0134183961e 0x20c40c1800a821f) (w 0xebc388836506d2 0x2c5401f8a668307 0x6b63008507007f 0x243928189021d))) (q (q (w 0x744396835b0e16 0x1e1404a87890286 0xd943d883650306 0x43c30f8712821f) (w 0x43e396836506d2 0x32c03581590781 0xac146836502ea 0x1cd420e8b11021e)) (q (w 0x1e241b48713163e 0x69c3968393012a 0x43e087802b06ca 0x91c2d381ad0f71) (w 0x1e843cf8971044e 0x43c3c2816f0312 0xd6c38580090e4a 0x50c388836506d2))))) (q (q (q (q (w 0x1ec439680950f12 0xeec418410f86ca 0x1c62087c365021e 0xac0328189104e) (w 0x25f4392818b0b16 0x16942ea871315e6 0x15dc08783650b46 0x15720acc3650f62)) (q (w 0x1c5426989530b4a 0x1c9404a878902b2 0x2bcc087857712fa 0x9a0acc3650f72) (w 0x130430d418381da 0x16940c182b905c2 0x2bcc04a878901c2 0xac0b3872c834f))) (q (q (w 0x69c2d1858f035b 0x175438983690e5e 0x69e1b2810f0286 0x84e04a81530f11) (w 0x85e4f48523135d 0x1e140fb816f12f5 0xac163858f051e 0x62c26d82170bb2)) (q (w 0x16940c4861a83ef 0x163c0ef855d0f0a 0x84c0fb81ad0316 0xda458f87350e5e) (w 0x1754389815915e6 0x1e2408783650286 0x1ed204ac1a7012a 0x20c41b280950482)))) (q (q (q (w 0x1c9412087b0812b 0xfdc0048820821f 0x1c9408783f107fa 0x164c01541438e5a) (w 0x6261e5838c82b3 0x43a0c5c3cb0b55 0xf2c034410f8046 0x69e1b583ca80d3)) (q (w 0x78204cc1270131 0x2ccc1e5412782ee 0x77e2c484a6835b 0x24720f0c5990da1) (w 0x166432b41f78b36 0x85e1ae84268427 0x1c5a0d8c2490361 0x15e468b421d891e))) (q (q (w 0x8c63008304844f 0xdb209ec3a30279 0x150425d42338b0a 0x92618583108483) (w 0xaa136c2850055 0x9dc01541a5834a 0xa162c7802a84ef 0xaa146c2c50055)) (q (w 0xa3c01542c5858e 0x9ee13d802a851f 0xaa043c0870055 0xb0c01541a98352) (w 0x71e0e3802a8587 0xaa0e4c1c90055 0x72c015408b8116 0x7d60fa802a8397)))))) (q (q (q (q (q (w 0xaa0f9c1f30055 0x7440d9402b83f6 0x2460e880908367 0x3220e8c16f0ab1) (w 0x166c2a640c981de 0x50c1fb815683f7 0x43e392810f07e2 0x50e17e829b00c9)) (q (w 0x6ca0abc1ab0ac1 0x8f62b0855b047a 0x1be214dc1ef0055 0x72c38c42c78b92) (w 0x1c4400a871285b3 0x55a17bc5870b16 0x1544974157850a 0x26c40ef8437154a))) (q (q (w 0x154a0efc081032a 0xa9c15485fb0c22 0x54e0a9810e8603 0x43c17f89110e55) (w 0x40c01384950986 0xb040f04103812a 0x104414a872b0462 0x17c15282a90456)) (q (w 0x1c2c1ad82f30aea 0xd5a160c72d021e 0xcac17fc1ef051a 0xc2e1548195060b) (w 0xd54131892903dd 0xcac2c2830b05c2 0x6cc2ed85628617 0x8f60f78289047a)))) (q (q (q (w 0x158c2d280650e55 0xd5417082a9031a 0xcac1858711047a 0x5e4320810f012a) (w 0x1c4c41882c10e32 0x40e0c18103094a 0x1e220c1c3dd0255 0x8ba081c10302a6)) (q (w 0x9643c4415395de 0x40c38a872d008a 0x2a6413041039062 0x55c2c0872e845f) (w 0x20c40038103012a 0x15e4397423d8e5a 0x1c11e871104c3 0x20c211ec72d1062))) (q (q (w 0x2c0c394426184c2 0xe74343822708ee 0x22e407e4289985e 0xfb433582bb0242) (w 0x10546068ab70d62 0xb0c1e18b510512 0x30bc5a181c30266 0x40c385835b073a)) (q (w 0x9843978541047a 0x3f6418872d021e 0x1c6210bc21716ad 0x494160c00b00c2) (w 0x20c40818ccf005e 0x2ac1608c488617 0x85c000830b1546 0x1b8435486830d96))))) (q (q (q (q (w 0x8f4081870b06b6 0x4442a084cb01fa 0x984397813d0c02 0x3f6418872d021e) (w 0x172445580cd1591 0x11dc634850b0bfe 0x1c2c30084cb01fa 0x98439785410206)) (q (w 0x3f6395872d021e 0x31b423b80cd1615 0x150409e81110dc2 0x1cbc107869b0c02) (w 0x1844d18a8f0ad6 0x1c2c1ad800b0e32 0x3f4418872d0206 0x322a107c10f0c02))) (q (q (w 0x4f410bcc0d1446 0x1cbc2a088af185e 0x1cac10780810466 0x1cb4087870b06b6) (w 0x3f638880fd1062 0x2bbc4d785e50245 0x2ee04080610176 0x1b9413f815f0f19)) (q (w 0x9c3958b63181a 0xefc05d871909da 0x59c61783c3080a 0x1c2c1ad872f073a) (w 0x5438980810a8a 0x43c11e871505ee 0x25408180fd02ae 0xa9a013c8310e5a)))) (q (q (q (w 0x2560788121005e 0xa6a05dc0151095 0x13c4f240fd851a 0x124026404f8f6e) (w 0x1260b080ed05e2 0x13631f85bf0ca1 0x882081c2c506a1 0x46a087c26d04f6)) (q (w 0xa43fc4157959a 0x190414285f0841f 0x8f623285b503de 0x10e2b180430141) (w 0x8fc3ba87050c91 0x119420f80430476 0xe2c25288490ea2 0x1a62021c5b509e2))) (q (q (w 0x107c04f85630366 0x10c0bd8467013a 0xe2c3d8823d0b6a 0x1b54128404389e2) (w 0x212461b8492813b 0x1204278838b094a 0xe3a021c0431012 0xfcc1f785b5050a)) (q (w 0x2441d40438086 0x336402a88ec8143 0x32444788121052e 0x6ce4d88081032a) (w 0x14602880570241 0x20fa02bc5870649 0x101455b423b802a 0x9860d582b6847b))))))) (q (q (q (q (q (q (w 0x320a136c5871275 0x10a424f429b85d6 0x10440f042c18942 0x7a618f81e8858b) (w 0x232c59d888d0b75 0x18042a089ed0c66 0xc2e28380ac85ef 0x21cc471857f0475)) (q (w 0x1ee03d82568477 0x17411081a503d9 0x543a0405d8392 0xffc31041c99032) (w 0xc460a587fa84af 0x70c1e183bf0511 0x15fc1ce81331686 0x18c11343178a82))) (q (q (w 0x7d2031c7af1196 0x6c013405d80ba 0x255a00dc0250042 0x4745c3402182f6) (w 0x9645385fd08ee 0x6a0bdc05b03e5 0x1b9c29e82cf0a2e 0xc540d282b2844f)) (q (w 0x13243fd42cf8586 0x68433f871a862b 0xc862588bfa8633 0x321218cc3190d3d) (w 0x78402f4325849e 0xe9c60a432d8536 0x2a8a19cc5410482 0x5a451a40318062)))) (q (q (q (w 0x1ce0e08072868f 0xd2617586051379 0x1e321aac19508f5 0xdec243435781c6) (w 0xd6e61e876a86b3 0x8b630b822d0c25 0x34a03ec07d0699 0x7c01340d385f2)) (q (w 0x34a00cc0230032 0x1bcc1e0401f82d2 0x98c03581f28047 0x80c109841281a7) (w 0xd3617989c283e7 0x18da1aec1c71449 0x1ada1b2c6311246 0x17cc18342cd859a))) (q (q (w 0xc1e5bf85c70736 0xd9e22b821b03c1 0x8a61528229054d 0x11220c1c29b0305) (w 0x64c10986d306fa 0x16bc552821b0e3a 0x80c14a841305d6 0x80e26384d70c02)) (q (w 0xc6210dcacd0219 0x5b45e4431986e2 0xdb617e86c486d7 0x7ae1cd83a103d5) (w 0xd421b8c03b06f9 0x6414682bf06ba 0xbac17e869686bb 0x17f408e847a86f7))))) (q (q (q (q (w 0x3d424284890c26 0x23a1bec0f512aa 0x23e00c80d502ea 0xc9a06ac0190441) (w 0x6413842218032 0xc9e00c8a2484e3 0x34ba1bfc0190be9 0x6434c43838032)) (q (w 0x9f600c827c870b 0x1b0a1c4c0190d49 0x6427c438b8032 0x95600c8254871b) (w 0xc2211bc019046d 0x6408743098032 0x6600c805c821f 0x772010c6410041))) (q (q (w 0x19ba02ec1bf0362 0x34842e0438f881e 0x3b460343918ea2 0xe5620386fe8727) (w 0x13641c981930575 0x4aa06ec0dd02e6 0xe4e28588ab06e6 0x89216ec04305b9)) (q (w 0x896435888f0a0e 0xa321c8c0ed0721 0xe441488021180e 0x21e43ba884901da) (w 0x8964518809044a 0xa460f7889706b9 0x41c14880411141 0x21ac40482250656)))) (q (q (q (w 0x2042c187748083 0x1d42020c8490082 0x1d421aec7b30e0a 0x22121c8c0ed0e66) (w 0x1144203804309ee 0xd741de83910172 0x228417f80810eea 0x21e4466814b0c82)) (q (w 0xcac08388490082 0x1dd2020c809044a 0x10e42d886b0422 0x129411340418082) (w 0x349a05cc64108d2 0x22c07e421182da 0xa4419381b9038e 0x3f60ac88090656))) (q (q (w 0x23645084db0119 0xcac435835101fa 0x1dd4404828d03de 0x3f431e808c81fb) (w 0x104404877502c6 0x96442d408d90d6 0x11b44bd808e81fb 0x23c12f8750811f)) (q (w 0x225c0b180ed1142 0x10440484f71142 0x544428775011a 0x23643580fd0082) (w 0x7542528b650779 0x21e446680430c82 0x1064048041011a 0x5bc28387390249)))))) (q (q (q (q (q (w 0x228c293810901da 0x21240208895105e 0x10e43c877510d6 0x2dc2e9826f080d) (w 0x11bc093828f1996 0x4943a8806b02ee 0x1dd424080ed0e0a 0x18ec21c84f30082)) (q (w 0x10e42488a10086 0x204046c2c90081 0x51a021c8490086 0x142c28686e509c6) (w 0x8ac18c408f85e6 0x17c481891f0552 0x25e4403405f85e6 0x3b425f83410ca2))) (q (q (w 0x225441787750902 0x23403c807105e6 0x10c020886b1092 0x18ec62240439146) (w 0x23a046c43909e6 0xaec32583ed012e 0x494286850b00ea 0x23e084810b01da)) (q (w 0xe5405180a90779 0xe1c047875102ee 0x216c25289f1122a 0x1ac2348c3d0402) (w 0x21e404688a1024a 0x225402184ff0a0e 0x12043ba80ed105e 0x562047c86b0082)))) (q (q (q (w 0x10c047858d1846 0x1dd4076804105e2 0xbc41ba408f9146 0x10e400a88851146) (w 0x12040218895105e 0x1dd45d5810b01da 0x228204bc86b0082 0x10404780971882)) (q (w 0x74c203408f8eea 0x10c21c808d811a 0x2212047c08f10f2 0x30f442d80150606) (w 0x20bc4518341063e 0x23c4508043112a 0x1204076811f0216 0x21ac020877505e2))) (q (q (w 0x10e03a86508083 0x194434b880704d1 0x201a047c0750c96 0x23a04bc34116aa) (w 0x13cc21c406d80da 0x28e0cb8528811f 0x3f601381cb0625 0x21e0458087004d)) (q (w 0x1ea2045c4b310bd 0x49e26b851f019a 0x17a0a3cbaf1481 0x6a02fc0f50c02) (w 0x106c15e41979326 0x89e00a8888844b 0x8c440a422b909a 0x27615d809c84bf))))) (q (q (q (q (w 0x942134c24f0ae5 0x2fc590405980b2 0xe8403883c284df 0x194402c81da851f) (w 0x185c34d82a10da6 0xebc5f2858b0166 0x5fc44840598082 0x1ddc004876882ff)) (q (w 0xc086853083b7 0x52e0a587fc8523 0x15c215ec31110b9 0x21b208bc56f022e) (w 0xa440d0414b8296 0x14bc00488a48523 0x2a3427a84e48593 0x16641f083eb113a))) (q (q (w 0x1b943a783c085ff 0x328c5f74311846a 0x1dbc382874a8627 0xc9e54582a48633) (w 0x28aa04ec1150139 0x45609588ab05ae 0xa8414f81bd1841 0x2a64286829903ba)) (q (w 0x204020858b06e6 0x1c720dec60101ca 0x104c2d7841109a2 0x20402c8115053f) (w 0x6f430080e501e2 0x2a9463688da80b3 0x1640ca81df0466 0x1042c581bd0286)))) (q (q (q (w 0x16607280f10102 0x27b433782191455 0x4f460680bf07ba 0x10414d839d0afe) (w 0x2cc61482f6837b 0x2c0c64b83110bfa 0xfb407880ed0b3a 0x303405f81bd0dca)) (q (w 0x30bc1ce857f027a 0x1240ed41df8082 0xb5e0bf80408543 0x1ddc01087050ea5) (w 0x1522188c1ef051a 0x16a40324187830e 0x2cac0eb432b85fa 0x32bc0ee435d8e46))) (q (q (w 0x80a1bac6011532 0xb408a80b30692 0xdd40a183af17ca 0x50e020858b0102) (w 0x1fc3fe420390e6 0x1243b3407f8082 0xc0c02883c08693 0xa5c2a786f30b0a)) (q (w 0xa94154869703c2 0x2d74208823107ba 0x10417989110c02 0xf7414d81148607) (w 0xe462708872870f 0xe5e2cd820710e9 0xe5c1c881e7070d 0xc620f3c86505ae)))))))) (q (q (q (q (q (q (w 0x200c0f7828d0042 0xe5c101402183ce 0x2f9402c838683cf 0x2041ba8007075e) (w 0x28aa02cc0410b16 0x8342cd82ff03c6 0xdd40f3851b00b2 0x842c58081000e)) (q (w 0x86432804105ae 0xccc340802d10e5 0x177a0f1cbcb00b3 0x44c2fe8ce11936) (w 0x134440385c3033e 0xcfc024831d0606 0x244420883330d02 0x67e3008b5d05e6))) (q (q (w 0x17c0f1851b1046 0x50c003819e80bf 0x1a0402f858b17ca 0xebc43280210666) (w 0x8644982d70082 0x1d1202fc48f0edd 0x18f4382828d04fa 0x11120a1c86d0ed2)) (q (w 0x232c56d83b51556 0x2baa0cfc57f0a82 0x684341867f1642 0x29444f6841b033e) (w 0x1c403c82fb05d2 0x351452d8125089e 0x1d7c4c480ed1752 0x10401081430fea)))) (q (q (q (w 0x21bc03f886710c2 0x169c14782908287 0x3dc5908953089a 0x194c33f8a2b1156) (w 0x15fc34d86970256 0x1041ee829b10ce 0x1bcc10d812081ef 0xb1c34d86970ca6)) (q (w 0x15fc20d82a70bf6 0xd3a0cfc8670082 0xc6c15282e1051a 0x17241638a2b0bf6) (w 0x15fc672819f01ee 0xdac24781ef0c02 0x50c01083dd0536 0xb1c64240f78082))) (q (q (w 0xd7c00683630ae6 0x15fc14d83dd01ee 0x50c43386010082 0xe8413740f78042) (w 0x1a6c09586511156 0x1034652419f8afe 0x7aa0f1c44d0d46 0x28ac59d82190a06)) (q (w 0x15fc30081e30b92 0x61c0f941e78082 0x2a9420980b3098e 0x8d40114187852a) (w 0x309426381eb0dca 0x3c407a8b7f0656 0x15fc30081e301ca 0x79c0c3819f0082))))) (q (q (q (q (w 0x3c407a8b7f10ce 0x15fc30081e301ca 0x123c07b87610082 0x1fc43080210286) (w 0x331a011c86f0ffa 0x1da203fc1b1063e 0x8c07bc8670092 0x9041284023902e)) (q (w 0x1b4c32886f30742 0xe8412841438d2e 0x1f438386d30ca2 0xd14061831d100e) (w 0x1a6a0c3c57f0682 0xd0a0a1c57f0286 0x15fc0a181b10186 0x8a20a1c2e30082))) (q (q (w 0x17e41258133043e 0x24640578cd70bfa 0xcf40de857f0a0e 0x21ea057c041073a) (w 0xc44405419f8a6a 0x78e0cf82bd0012 0x15fc00381bd015e 0x2be020839d067a)) (q (w 0xd2c45a85c70af5 0x30bc2bf85070616 0x104606839d067a 0x78e0f1804083cf) (w 0x1c05781e703be 0x1041ce833d0afe 0x1240de8068815f 0x1041ce833d015e)))) (q (q (q (w 0x1040a18186837b 0x17f404e8a068287 0xd1411182a31286 0x30bc0a182ef0de2) (w 0x1c0f381df01e2 0x1041ce833d0afe 0xf0c286823c8287 0x44c08c88b50782)) (q (w 0x6f40f3814302d6 0xcf42bf8c0d015e 0x24a057c041073a 0x19442fd85410d06) (w 0x49408580790266 0x104617857f023e 0xc14219880a8127 0xf5a08cc041160e))) (q (q (w 0x50e4d482a50a3e 0xec29083d7054d 0x15fc03c83c10786 0x9420c3c39d0082) (w 0x1a0c32286d300e2 0x15419240718cfa 0x17f45588573140e 0x15fc0d082a70bf6)) (q (w 0x156020839d067a 0x50c0c3807105fa 0x1c08c829b062e 0x1041ce8c2f0afe) (w 0x466049815d015e 0x1042bf800703c5 0x2ac419285728287 0xaa415382fd0bf6)))))) (q (q (q (q (q (w 0x403c83c10076 0xa6c1ce833d0afe 0xe04193403b8082 0x1c402a807985fa) (w 0xe7414d83170076 0x104617857f000e 0x24c0b781188077 0x50c024806880ab)) (q (w 0xe7419e803b00aa 0x7ea01dc0af0082 0x17e423b842f04d2 0x15fc45a8a0713ae) (w 0x1560208c2f073a 0x42c04e867511ad 0x2bc01d80f100aa 0x1042bf8007073a))) (q (q (w 0x1ca41ee85ce8077 0xa6c1278691190a 0xc4c558857306a6 0x341b18189176a) (w 0xe7419e803b07c6 0x104010857f0046 0x6c416a86b68047 0x4744cf82a9052a)) (q (w 0x5bc673857f0326 0x1ae201dc041135e 0x24e16686b70ace 0x106c06b82a5031e) (w 0x48401d8a51052e 0x1741d78be510ce 0x5bc673857f0102 0xee1d08041135e)))) (q (q (q (w 0x4ac0ee856d1455 0xec14d836d1566 0x15fc040805d10ce 0x1044d7816f06d6) (w 0x17ec30482a48077 0x15fc0398acd1566 0x182435b40af8082 0x267a057c0af102a)) (q (w 0x73206bc18f05aa 0x167c29080af0536 0x339c1b5816f0076 0x219c06b8121135e) (w 0x20402e83af17ca 0x143a01dc0410afe 0x15b411c40af8c0e 0x2acc095870103ba))) (q (q (w 0xec38282e91856 0x35c1d088150736 0x2f94433808100ba 0x466020857f075e) (w 0xa5408e82ab0125 0x205409081190d6e 0x20402e80d70742 0x15fc1d78be510ce)) (q (w 0x2bc31940938082 0x1c044b5856d06ca 0x24c68583370676 0x26bc1d0839b102a) (w 0xebc5f2886701ae 0x1042bf808100ba 0x17ec56640938076 0xdc2057c815054a))))) (q (q (q (q (w 0xa6403986bb009a 0x30ac09f8ab30da6 0x2bc4d7870505d2 0x2f94040812101ae) (w 0x167c202857f075e 0x77208cc0410ee6 0x19ec2b48173016a 0x4e425b86d50bfe)) (q (w 0x182408e86ad0b2a 0x1adc2e3829505a2 0x6cc4d78119059a 0x219c02e80af0076) (w 0x2f94040812101ae 0x167c202857f075e 0x2d602080930ee6 0x94422a83db01d1))) (q (q (w 0x1bf403986bb0c96 0xcec34b86d30dea 0x12463f812f1a16 0x167c3b98405016a) (w 0xec0d989af0126 0x35c433805d015e 0xebc5f280810242 0x602039c0410afe)) (q (w 0x171c28783df03c2 0x4ac31a86330e02 0xbcc17586010d36 0x6cc01d80af00e6) (w 0xebc5f2886700ba 0x15fc06b80810242 0x8c010886f0082 0x19b4034403b8932)))) (q (w 0x303428381df156e 0x101401280070102 0xefc1d78be502ce 0xe7419e857f0b3e) (w 0x5d8082 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,16980279422),(3,66527433515093),(4,139102516093015),(5,106110992842804),(7,1026874047126208553),(9,11073994836),(10,15369674953),(11,8412688192242478899252),(12,574460400068223070638363279400),(13,14631420108),(14,572025880206647383),(15,563003284164976669),(16,6845702197),(17,4899381288),(18,17614360265098335838291609188156481577),(19,9798992004),(20,123708011126856),(21,8560118009300832550952),(22,38388006936217794929762357),(24,3837386693620959092741),(25,1135013217291935796),(26,572025880206549057),(27,3689740663647176556573),(29,5771960373),(30,62871669742819887916654734),(31,1416267481563032150045984118791972550156320800),(32,983093),(33,14942159947176888836102),(34,123703179010133),(35,2576128492271751827878621476978694),(36,477417848747499549),(37,139101173915720),(38,14942277077604128309252),(39,36573806527532011868184583),(40,4764893191),(41,69826370871355),(42,38084963738993307356143638),(43,534854476883409767271974215721),(44,67704531934419988953702453),(45,104465953792135),(46,4685936913317500461097),(47,68726322634805),(48,4362502177),(49,20937795367649191050651043086161362988),(50,69827377856572),(51,17281667831034415822194456043303616518),(52,558512881160347676),(54,21103644531931258929672298028666593289),(56,5943003535624355665485096351318020),(59,22542136016901),(60,68723033874452),(61,46731995881489),(62,180759194819677270514990202889),(63,4685941425714831564847),(67,110510717607976),(69,1008922873219964981),(70,1139534415078695032),(71,139103322218616),(72,900795251014271017),(74,29140413759493),(75,122106193731489567527403537),(76,1139516820946296884),(77,454899300049461268),(78,17281992401591228486199884574827388932),(80,9334953287748799856712),(81,20605184110272963805990943480818696220),(83,9445872500154771120212),(85,6571800324508520073554724399644681),(86,56631157776391),(88,68725651185693),(89,68725651234869),(91,936844940499099784),(92,1013427027637182624),(93,1135033014473949256),(94,262463238002875734110222065670),(95,4686036001855420047430),(96,9298118361792853803060),(97,4686031507602916499503),(98,8228184702363708260488),(99,1139541562978214089),(100,477437092348731421),(102,6308945939),(104,139103321399324),(105,6789149506826500636681),(106,12483674284),(107,3837251559244463153172),(109,123627312162239812714364957),(110,556749807026042494438337089344439408992272),(111,139103522725988),(123,47283429711925),(124,139103590686806),(125,46733271146501),(126,869295892951236648),(127,117107988783156),(128,117107988668468),(129,77378373754336014173110312),(130,139103523471460),(135,12483698728),(136,4612235524109293625421),(138,314474552821518692962768633900),(139,2231327531125884027896671372673064),(147,20771337624602265566600684622183669764),(149,3910998008641085620268),(150,1193503383168974875),(151,35738087759892),(152,9298023808193461969043),(153,31435871780660139847598089),(155,125357748330601),(157,572025874367619093),(158,572025879065714767),(160,468429893160804397),(162,4649056922773817245740),(163,37782916828106975730901013),(164,17593729712135),(165,123703380328512),(166,562985690300915729),(167,89160972718468832767918086),(168,1062977070776885301),(169,2576128489248662484058609327276050),(171,31435871780629899720589319),(172,15638011944),(173,3837386693622905561120),(178,292768063391244305),(179,463918595274473513),(184,314474552821496182661750202385),(189,57430765626238815802810408),(190,123709286776896),(191,8322490470),(193,314474552821347555626837196820),(194,423386198426525717),(196,68177841807427),(197,68177841971287),(200,463926289976598566),(203,9445746396616359346380),(205,35738289020960),(207,1008874494372872279),(209,10773348927599370608644),(210,95118829191208),(211,572010484829167648),(212,90718635196456),(213,125905154768936),(214,436900846740611104),(215,125905692565556),(217,2150192940043318891206451327737876),(218,123709286195228),(219,139103254290528),(220,10134519928),(225,468429891483254789),(226,1324114368627269638),(227,11745419304),(228,1135024212408213609),(229,11208286248),(231,8052374134706729842408936521932806),(232,119990315252226632855134237),(233,1139534415078727881),(234,1013430876733251777),(235,13503588686185123004494),(236,69277353574485),(237,117106310848540),(240,4021840609816753848364),(242,1026926276277772352),(244,572025879065534511),(246,8560118009300698333224),(247,12953460776),(248,563017579560869933),(250,8560118009300832780328),(251,33551455035463848864268334),(252,8560118003803140194344),(254,544992185599828009),(255,47830903455763),(256,35736074240020),(258,69827377619015),(259,572025879535558743),(261,46733606740021),(263,1013419875441901632),(264,53327790481415),(265,32946918338680239438708780),(266,122106193731489567057715232),(267,11601851326022682699033247564116769755898589626374),(269,84024181849908702689288210),(270,4686036002956274024477),(272,12953575596),(274,21103644626026187005890030216103100448),(275,117111478272100),(277,117106444894280),(278,68727664771117),(279,314473646126955815360006520848),(280,572025876515356719),(281,4612231009512804917256),(283,12483698833),(285,1008923422640382048),(288,544992186538917895),(290,15101075542),(292,534854476883351222128501760041),(294,314474552304838721562902642716),(297,16913170556),(298,12819341489),(299,1153060608667033652),(300,53332153114677),(301,980486898419796451687397662752),(302,1031441425005322292),(303,172884213733369724469429574436891945762822),(304,1031425479670136872),(309,990910679572701236),(310,4464566958540355608614),(312,106115557081140),(315,106114751782952),(316,109955995050005),(317,11879702568),(319,1182081069604059418390190195560087866774667280),(321,139103255036000),(322,15638241320),(323,69825498669118),(324,20937795360220643530174656215440179204),(326,12953526312),(329,172881056431513952824333126956268734431236),(333,68723436593172),(334,1000293939749595542457611198527),(335,21104029971998594219280722237323550741),(336,64379875232003116979724341),(342,125906698272808),(343,123151745474645),(344,846777896022474804),(345,103366442385460),(346,103366442254388),(347,101166076821556),(348,103365100077108),(349,1842020080779714564),(350,1013426472713093184),(352,47834259382294),(353,12415565864),(354,4021840619162602684460),(356,1013379193713401943),(359,139099831173160),(361,5639163528150468691660254579073030),(363,8322334773),(364,7084301905715446415400),(365,490938544308133925),(366,8449622212786879889528),(367,123709286383632),(371,21103644583925043069453165255190642717),(374,32946918298147842523758608),(378,292758717542432797),(379,172884213733463819398723349341585698930732),(384,37782769240639186508480532),(387,38387859348754407243718697),(388,123708011642932),(389,572013784035155975),(390,139100906020916),(391,2576128492271751800856476037488669),(394,954868682239836224),(395,311998673296354778566795796546),(400,53882311630898),(401,38388006936217796809031732),(405,572025878931218477),(406,309515235771033296773925142548),(407,12819243173),(408,562985690569449504),(410,139103590686933),(412,443777058048177936718159668127331791470624),(414,544994385696727110),(415,38388006918186353922916405),(419,436899197473005597),(420,7821896914997269241909),(422,105561505374261),(426,269892691774855360397330128900),(427,119989097627480888594112533),(428,802215371738732613350342164484),(429,1008875042450874421),(430,8032148676692188641883245681147970),(432,8302021240249244057760),(435,2535571094356827459098052686889001),(439,1013416031379177524),(441,69827377741871),(444,6378301702224496536709247822623641314218173300195824647913516),(445,14610384314609596538926),(446,309515236361419189571008430121),(447,139100905914420),(449,1564844),(450,123708011446324),(451,314474552821518692962433089556),(452,1153060607593136180),(453,125907034955828),(454,139103590424753),(455,2211045117290069521017846190424108),(457,314474552821469166011654029356),(458,68010194893607205692645496),(459,1008876143908839511),(463,4685968447862754230310),(467,12027664488512367419398),(468,12027736546106405347334),(473,7084121750183130882112),(478,1013431426489106552),(479,468430991934496847),(482,436896997912944672),(485,8322211925),(488,123709286195302),(499,8275532635339816171544027934752785),(502,15053020595190753755202),(506,16980279324),(509,3837377684775725506565),(511,139101174472756),(515,123710025072760),(518,68727664648261),(522,55615273643698656868229193),(529,88859885128365020432351272),(536,32040260876468462656159764),(537,1139516266961862720),(540,16980279416),(544,125352782274665),(545,122406949266705198939684868),(549,172881056634407381060016889311419118747680),(559,21103644583925043069439652806235570180),(565,1010196854899879905402200621122),(575,567522279303847977),(583,68725986730013),(584,900788651460984885),(610,936860884424458385),(613,4686036001857030864941),(616,8214690355266556165292224770646037),(620,68723033800733),(623,4686036001855554265096),(624,572025878663061551),(628,53332421566486),(630,12953526324),(644,105561505579069),(649,436899747228942415),(652,103366442131508),(654,1153027620096835636),(673,1008872844031688745),(675,139103590490308),(682,1135030257171472404),(683,51133398310982),(693,563017030409134125),(698,563000535318700052),(719,544979540276461609),(720,68725987065885),(726,563017030140936269),(728,35737685041181),(737,562985691106353184),(742,1002762867692794542328811503620),(751,21104029996758301810114578388970078236),(753,101166680801332),(780,722988418703555085364703068164),(782,807170154911494033511581073480),(785,1153060607929000124),(790,21441953300487),(799,1824004582758588422),(803,139101174267956),(804,106115489890356),(805,1787965337157812228),(806,869298093987987508),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(812,178283314408939000453610389508),(814,3318025),(815,563009333156831302),(819,31435797993673398306627605),(820,455599717853449881056681992244),(823,262470492037476332793191841836),(824,959351393092788276),(825,3219739),(826,1769950940997263366),(829,3350817),(831,3252517),(832,105561505751093),(834,3350821),(837,3252519),(840,3350823),(841,1769972931565568044),(842,1787960941393371154),(843,1783483730447679532),(845,1819512527466643500),(846,1842030525603495980),(849,563003284903239712),(851,3350833),(852,14352044320389790793794),(855,14499618272979467206722),(857,32040297616812779986280454),(858,3837386691973973352455),(864,959370087072161844),(867,40134791921671),(870,436895898267099168),(871,3252549),(873,3318085),(876,10134519894),(877,3252551),(878,3318087),(880,14942340130748496445506),(881,1013426477343907926),(882,14610298737421724516418),(884,35737148039185),(888,59927746158624),(891,68725987000373),(899,164714279950016639465063052577125869699076),(927,8275485590898055752009130818682912),(934,954868682508107837),(966,119989097627480888594112530),(967,1842008535035191302),(969,572010485164728385),(971,314474552821518694062750154812),(977,1139538264174731440),(980,262474421489161483201370275844),(982,3984965149811403989012),(983,544992186539229222),(985,1013423728363749521),(1008,123709353992393),(1014,4095636594410358423596),(1019,1026930674324283433),(1027,14905541226988472623148),(1032,2150098844208105591415719610859524),(1040,119860593524856),(1048,80273342496888),(1083,563003284902903825),(1099,141304223694912),(1101,572010484829118496),(1108,463924093772251215),(1109,69827377741886),(1111,4464575992130506661895),(1116,40134120751121),(1123,1067469668241670228),(1130,3837377677628094578708),(1136,47831507435527),(1149,1139534415078695060),(1151,22542136090629),(1153,382843355748802580),(1157,292763116192899092),(1160,69827377725500),(1168,292763116058705949),(1180,463926291520200745),(1182,54431530385428),(1183,486445391383175204),(1193,69827377856604),(1196,722987208486467894123423760388),(1207,68726725247027),(1212,292763115857379348),(1218,88859885128365020432375848),(1219,53332018757661),(1220,12885696545),(1224,8302025743848468717728),(1231,468414496642506788),(1233,571992889958408224),(1239,40134926139412),(1245,101166210342935),(1255,68723839205405),(1268,468418346611146793),(1271,15089828501748025819153),(1273,563007134804615245),(1276,2150098844208105591414070947512326),(1278,101166815166614),(1281,109959283810345),(1282,140754468774076),(1289,495453140528439334),(1295,292768064599228445),(1302,138545310736445),(1303,1135017062092513341),(1314,436895897998401565),(1319,68727530332221),(1320,3173137230899041058820),(1322,3837377666631099293701),(1325,572010485097168925),(1326,572010485097603104),(1339,1823994134915096582),(1348,16912310332),(1350,8389484636),(1351,572025876515348512),(1355,68725651234845),(1356,69827176046639),(1360,9999482888),(1362,68723436593188),(1371,262472305868950137102397882384),(1372,262470492148165809933201719312),(1380,32038858743756181790359570),(1382,468430992672219143),(1385,46731995906053),(1386,35736879530001),(1389,3837386691975785865248),(1395,486445941273698372),(1397,8032148671856153285989410246230045),(1399,47831507533831),(1408,8053858337),(1409,123616465476733269268643844),(1410,69825297129531),(1417,468418346611163177),(1418,572024229395554336),(1424,122408425186410819356295234),(1427,50583239319571),(1430,436900846203641888),(1435,562985691710226461),(1438,47833655017479),(1448,468430992672694351),(1453,468430988847120391),(1454,563017030878896181),(1457,455600322464023716252833472585),(1471,572024229798355023),(1479,563003285842878496),(1485,1139536614907257008),(1486,1639370194458026028),(1490,68725986992195),(1496,544991084745760809),(1497,69825498636355),(1501,66525352976425),(1504,1031445275242299525),(1507,14227628085),(1509,123153825849411),(1517,68723839320093),(1521,8449622216635707891860),(1522,109959283499049),(1525,14905446628856040898589),(1528,69827377520690),(1531,128108407095337),(1542,572013783632502857),(1546,88859885128367218314510342),(1551,16912310364),(1554,563017029805056045),(1558,5839044627),(1559,56630687899667),(1562,105007723020320),(1564,121504558719036),(1568,563003286044024861),(1575,311992929976338370547801489474),(1580,563003284634443793),(1586,104465954029703),(1588,69826371084375),(1590,2576128491667288936085707345477676),(1591,53332622811168),(1602,32038674249289998237229062),(1607,53330676531260),(1616,119687567288493311217205314),(1623,69827377356839),(1628,3837377666631099293704),(1646,572025877991931983),(1648,69825095983126),(1669,14905446628856040955950),(1698,436891499951816733),(1704,17614096576439607659686150165970026525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2744256 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x372039c2c9033d 0xa6c0f0867b04ce 0x2e7416d871f133e 0xebc5f280730cbe) (w 0x35c2028041000e 0x1242ba806880e7 0x6cc627855700e6 0x944d780d70a42)) (q (w 0x167c1df8167080a 0x1741ce833d0afe 0x961d7804117ca 0x9407882890139) (w 0xefc202805d00aa 0xe740b380070b3e 0x15fc0118be50076 0x861d780410042))) (q (q (w 0x296c5908b2d0dc1 0xde2011c1691a8a 0x18040f08c6d0b0a 0x2a64657826c804b) (w 0x9201dc6010082 0x2444118831d0822 0xa92012c79700ca 0x47a02ac29505d2)) (q (w 0x17ec333405d8292 0x24e0a5886080e7 0x47c092805d05a5 0x2d602587fc815f) (w 0x1d92025c04b0ff5 0x1243b540d78092 0xa443d40dd9036 0x5bc066815281d3)))) (q (q (q (w 0x5443141198a0e 0x8405a8040823b 0xf2c004804a816b 0x12e0208021016a) (w 0xce205ac18b10cd 0xa5c4ac854115b6 0x1a2c057810d00ea 0x197432986dd0cfe)) (q (w 0x49402e869b0d2e 0x1040978979023e 0x342c04b40af82de 0x194432d81230106) (w 0x218c120867514a2 0x2bc07880e5002a 0x20f440b816f00fe 0x47203fc0410012))) (q (q (w 0x2441e807f0af2 0x1241fa407f8082 0x12c010807f178e 0x1fe02080b505ae) (w 0x205c02080b50541 0x1fc04bc0050012 0x89203fc04b0082 0x213a057c0410b02)) (q (w 0x542c685b302a2 0x2bc41e819501be 0x10405a816f0232 0x4e60c48816815f) (w 0xb5c0108041015e 0x12c04b807f0096 0x13c3d7404b8082 0x13e02080f500a2))))) (q (q (q (q (w 0x24c02280090579 0x30c1cf407f836e 0x24e2c085c9037e 0x46a04bc07f0081) (w 0x8bc329806d0436 0x17dc2fd8297100e 0x242c02a89210682 0x3b417881610b62)) (q (w 0x171c1d3405590ce 0x17ec036c117182a 0xc000810d012a 0x1a2434d86dd0ca6) (w 0x6433812f0d26 0x144566862d0ae5 0x17ec14b86510007 0x193c33e800112b2))) (q (q (w 0x609788670d36 0xc52886590241 0xaa42fd82970332 0x25e4177816b054a) (w 0x1b7403640018002 0xe34986890d36 0x187428786db0e11 0x17cc303856f0852)) (q (w 0x172418f86330c6e 0x13c04d800280a3 0x610580010a82 0xe04b80550ed1) (w 0x49402e81090085 0x241a44043823e 0x10405a80970006 0x3d402880008007)))) (q (q (q (w 0x2d40db8003008a 0xb5c02580970082 0x8ec42840018042 0x2401b81b48007) (w 0x15e40db80df01f2 0x12c04b80410002 0x4e4020400185ae 0x17ec0378156809f)) (q (w 0xbc40b0890b13f2 0x146020858101da 0x34202ac0a11079 0x13c04980b500a2) (w 0x402081b7012e 0x616b804b009e 0x104002800910dd 0x1243bb40018002))) (q (q (w 0x1ddc0768046800b 0xc2c44c88330042 0x11e16b800110da 0x1440580e90081) (w 0x11c01088991066 0x600088a50002 0x61444d400580be 0x2023c507040a)) (q (w 0x1d84016404b8dee 0x13e1998681091e 0xfb41bd84c71221 0x60c078878f0c96) (w 0xb406688ab0b5a 0x2dfc1cb84e10a0e 0x146c300830b1766 0x17e26b846a80a3)))))) (q (q (q (q (q (w 0x180c25e80cd0251 0x128a036c50108ee 0x1be274851f024e 0x24e28283bf0a55) (w 0xa9c24d85fb1829 0x1bb4229802f0a56 0x1aa434889ef0576 0x49426b84c700be)) (q (w 0x256049811f0216 0xbc176896f054d 0xf9c32c402f80ea 0x126c031802f0576) (w 0x254294852d0a02 0x49414d80510126 0x10408f81090216 0x1d9400a876c805f))) (q (q (w 0x15e404ac48f00eb 0x964028885f005e 0x674180402f8082 0x25e02f865500ea) (w 0x1a242b785cb0d25 0xe8c45484230bf2 0x147c05680cd012e 0x964028885f091e)) (q (w 0x25e03c802f0536 0x362018c19d0061 0x19640418297025a 0x126c24b81210062) (w 0x1bba018c3a50a02 0x2ae4229806d0ce6 0x18c018852513e6 0x1e414d8051091e)))) (q (q (q (w 0x2d4428940318082 0x1d42a0803100db 0x14442f848f012e 0x1e4017816d04b2) (w 0xbc2bc8074805f 0x964028885f091e 0xaec108402f8082 0x1cfa018c0f10f1e)) (q (w 0xc643b803100be 0xaec2fc86b50245 0x17c3d4878f1606 0x39407884d7098e) (w 0x27cc03a40838126 0x14a429685011572 0x123c04980310106 0xbc12c805110be))) (q (q (w 0x14404a885e8063 0x104018857904b2 0x51c2d387a88063 0x394078807500c6) (w 0x3092041c0410166 0x1b4041409583e2 0x25403a85790a82 0xc408984e900de)) (q (w 0x217c247802f01e2 0x1d84020825900a2 0x12c0108001091e 0x42478771000a) (w 0x218412287fc800b 0xa4401402f800a 0x1d7a018c04110e6 0x3b43b5804b8052))))) (q (q (q (q (w 0x14010803080db 0xbdc27180b08063 0xc00a88710ed6 0xabc40d804110a2) (w 0x1e414d8393107e 0x1fd417b88008007 0x83c00a802903ca 0x1d601487fa80df)) (q (w 0x200420685a715cd 0x54014806f03ca 0xc022820f00ea 0x10403c829b0726) (w 0xe020806d0c02 0x10443e80291019 0x8401780310006 0x215a001c0050002))) (q (q (w 0x5e443380450172 0xc422880510ea 0xe00280210082 0x338424e810b0751) (w 0xbe1f2850b08ee 0x1db419f84d10539 0xccc3408be30ec2 0x19420884c30c02)) (q (w 0xc607082f31222 0x1d9402080450ece 0x1c0c01784e480db 0x4bc03c869d0dbe) (w 0xccc340804500da 0x244403284110462 0x162036c04105e6 0x208c02440599036)))) (q (q (q (w 0x1a0402c806d0107 0x20c3bc40598666 0xc02c83330d02 0x1660108001000a) (w 0x15042bc80730641 0xda43b0876d0bbe 0xbcc2528be3092a 0x130c02083330d02)) (q (w 0x4f43b3806d81c2 0x10402282f31222 0x170c403407381da 0x142c67088ab0226) (w 0x1cc40785df09a2 0x4f4199868101da 0xbcc48880650822 0x2042039c041008a))) (q (q (w 0x20e1f4850b015a 0x19bc3d4800d1829 0x67434485790106 0x1a4c0f085fb052e) (w 0x4bc03c82a50552 0x4f40f483330d02 0xbcc48880650822 0x1cc3b5400d8082)) (q (w 0x1de2006c00d01da 0x15e4031407381da 0x12401b835f07c6 0x1cc09780790ef2) (w 0x3402083330d02 0xc002802100b2 0x205c07b40058002 0x472001c003000a))))))) (q (q (q (q (q (q (w 0x16252804100ae 0x1ff4006c1790171 0x20f40008003000a 0x1b8c3fe40058042) (w 0x3ec1aa8902806f 0x3d403c82a900ca 0x104014834c80b3 0x213c02c80010042)) (q (w 0x840008003000a 0x219c02780dc800b 0x1663058554809f 0x2a9434d85cd0229) (w 0x6542c3803b0656 0x219c020881710c6 0x394078804f002a 0xd6c428404f80b2))) (q (q (w 0xa1c1c74059809e 0x4ac5bf8939127e 0xec1958aa5022a 0xdf2031c601032a) (w 0x1d9c07a84d300f2 0x2f1c016848f00c6 0xc027805910ce 0xb600280010042)) (q (w 0xb4027c491107d 0x160008021000a 0x4541c985a705ed 0xec1958249154a) (w 0x1040ca858700ae 0x166179825e805b 0x18e00a80291001 0x1b2039c0790659)))) (q (q (q (w 0x10440398031027a 0x24445ae82310092 0x1804016806305e6 0x129402080450a36) (w 0x2ec400a881e805b 0x752016c02d0082 0xb43408a8d0986 0x238403c8058805b)) (q (w 0x338466e85de8063 0x8541b381130bfa 0xc4268829f00b3 0x2d7411880490822) (w 0x180403a82f31222 0x11442b8bc70a36 0x83a016c02d0082 0x203c42280410062))) (q (q (w 0x134402c4049805a 0x2d74118829f0822 0x3b430082f31222 0xb413c804880b3) (w 0x840008003000a 0x169c17b8114805b 0x1e42c3803b0f5a 0x2142024c0410536)) (q (w 0x21c400a8063855e 0x1384028838680db 0xc41c9804900da 0xc61cb80790536) (w 0x45434b88af0c95 0x65401d832b154a 0x164428801510e2 0x3c407a8041072e))))) (q (q (q (q (w 0x1b6c017403b81ca 0x11c2d6835d03ee 0x1384103850700a2 0xc401d802f8c02) (w 0x60a018cbcb072e 0x141c08c88ab005e 0x2f2c018883f09c2 0x84002802d072e)) (q (w 0x21bc002c0030002 0x13640258040805b 0x217c252819500ae 0x217c1138041008a) (w 0x83a017c041008a 0xbc422880f01ae 0xb400180010042 0x2017c041000a))) (q (q (w 0xe002800308fe 0xc438848f0ed9 0x13c0178001002a 0xbc04580010042) (w 0x218a000c005005a 0x1052001c83d0b0a 0xcbc01540058afe 0x26ea010c2bf03f2)) (q (w 0x3041a0811f0396 0xab413082e101c2 0xb600080610586 0xe7409180390139) (w 0xbe0408167135e 0x5fc0e4802d0176 0x11f42a2886d00c2 0x202a016c0011066)))) (q (q (q (w 0xb6000802d0066 0x71c1a089bb023d 0xb841bf80e100c2 0xb0c15682610866) (w 0xb423e81ab0c8e 0x201c64740318002 0x2f9401182f517d6 0x8e0b789a3075e)) (q (w 0xffc276838b06a1 0x8c3b44039871a 0x18f401c40238012 0x2d401880230866) (w 0x54016847d00aa 0xb4004886f0002 0x8c07c88608047 0x20c2011c02d0012))) (q (q (w 0xc3407f827b0032 0x984142825d06fe 0x40d582c3055a 0x2baa00cc0231142) (w 0x20bc44a850703a2 0x21243ba88a302de 0x8c404886b002a 0xcd443c40198032)) (q (w 0x6601188a10032 0xccc2d9889704ad 0x8c45080190002 0x41868a048033) (w 0xb600083088047 0x9fa018c0ff056d 0x40184039817e 0xee20482128063)))))) (q (q (q (q (q (w 0x84c204840d13d1 0x162c3008953045a 0x11e27189528083 0x1862024c00100cd) (w 0x15fc4c2404b8d06 0x17c263869103ee 0x14a41e284e1072e 0x146c28382070b5a)) (q (w 0x140c020404f8c02 0x162c04084df0646 0x1bc40f040418002 0x146488806509c6) (w 0xe74606815f0071 0xe604084df005e 0x4aa02ac357135d 0x16a02bca97045a))) (q (q (w 0xb0c0fa81f904aa 0x49202cc0010396 0xb0c03089cf01a6 0xa1402c405b8002) (w 0xb0c12e8031004e 0x16600081ab055a 0x186202fc0151079 0x294436383a100e2)) (q (w 0x33c3b488ff10ca 0x20403089af0246 0x19e00083af17ca 0x151426d804110dd) (w 0xdba020c3af17ca 0x10443087fd09da 0x19c3b480010032 0x11f42a2886700be)))) (q (q (q (w 0xb14032404180b2 0x117c115405f9222 0x1d944228a2f11fe 0x182c2a28015101e) (w 0x164030801915de 0x2c3fc40658002 0x1040328001002a 0x9940e2804a80cb)) (q (w 0xd140a788ff14ee 0xbc0848a2d0ede 0x1844d78aef0246 0x45dd80810c16) (w 0x13b400287788097 0x19e000876f0ebe 0x1546a28c1f1941 0x182c26d85a102c6))) (q (q (w 0x12c03380559776 0x6402c804100ca 0xe12033c54508fa 0x1dac3af802f02ba) (w 0x1b60008bbb0ede 0x21cc43a803910f9 0x151423e806d1776 0xe440140718032)) (q (w 0xc2201ccbbb100a 0x2032039c00109da 0x11f403680730072 0x19c03880190a8a) (w 0x151402080650096 0xe602c801908fa 0x16401c80151405 0x1dd2020c86b0073))))) (q (q (q (q (w 0x2e3c1f686e501b6 0xf1444a882f0d46 0x212402080590032 0x401c8061002a) (w 0x1ecc09a88208097 0x354203817702aa 0x2f0404840658706 0x29405480cb077a)) (q (w 0xa2c15c803d047e 0xb742628065035e 0x5dc2378039002a 0x48c0838aa10002) (w 0x643ba814d0ea2 0x5442480590102 0xe4025887900c2 0x1a8c6a8403d8002))) (q (q (w 0x18040b18b7f171e 0x12c03988788097 0x16441788950032 0x223c00a88490082) (w 0xe401e88090eea 0x7da00ac0391146 0x140c01d401989be 0xe658a85290a5a)) (q (w 0x9a01dc16f034d 0xaca01ec0850112 0x415b40418002 0x16600082b48097) (w 0xac2032c00109d9 0x407f40678002 0x1c6000810080db 0xffa03ac0010345)))) (q (q (q (w 0x413840798002 0x21600085e28107 0x1a52044c00106fd 0x4324408b8002) (w 0x256000851c8123 0x2b2200bc001002d 0x432640978002 0x3e000800e8137)) (q (w 0x19c204ec0010a31 0x433440a18002 0x2a60008618814b 0x9aa056c0010711) (w 0x436040af8002 0x2ce000824c8163 0x2a019c0010065 0x404c400b8002))) (q (q (w 0x2e600081aa8133 0x18205dc0010351 0x416140618002 0x30600081a4817f) (w 0x982061c0010559 0x408140cb8002 0x600082ce819f 0xb2068c03510b5)) (q (w 0x35e3fd80d3851a 0x1a1432a81c10151 0x7b2054c0f301ce 0x98c092806b050a) (w 0x30c17080b9068a 0x18405f80cb01c2 0x20c0e381f48197 0x1fec14280d983de)))))))) (q (q (q (q (q (q (q (w 0x30c05f80b9002a 0x2fc06c40dd8196 0x26240d3880c81b3 0x3643ff87fd01ba) (w 0x32c05c80c3050a 0xa1406c817c81bb 0x32c06180b9002a 0xe44a940b981ba)) (q (w 0x1b3405483ec8073 0x2a604089af060e 0x30e1af83630ae5 0x2e42c085450151) (w 0x180426980388153 0x13741ac4039974a 0x194402689af08ea 0x13605c85450c7e))) (q (q (w 0x2e444981fd1145 0xfd2065c01510be 0x20f42a38369130e 0x205c4338a5d0152) (w 0x219400a884f10de 0x3e4141886b00c2 0x132054c01504a6 0x19fc367807516b6)) (q (w 0xcc454786970d36 0x16044d18ad30152 0x1842a2886b10de 0x205c4338015109e) (w 0x112a026c0b910ca 0x1d6283889b068e 0x1894170830f0ecd 0x204c42b87930986)))) (q (q (q (w 0x10a054c0b9002a 0xd1416f869b017a 0x98c11b82f500a6 0x2e6c3b380230b8a) (w 0x2a4428863b018e 0x20ec42b8253118e 0x268c2a28813005e 0x21542c08aef10be)) (q (w 0x184026801510b6 0x1d3402f40238172 0x268c0118a8f0662 0xccc00a854510be) (w 0x150a011c0b900c2 0x151400383310072 0x8c1e580b900c2 0xec43c402f809a))) (q (q (w 0xbe0268023005e 0xf2c01780450069 0x134065804d0046 0x20242c083148047) (w 0x54427402f9006 0xee01187fc8073 0x2e401c8a450ed1 0x54011803710c2)) (q (w 0xde435803b0016 0x8c05c8015005d 0xb400288508047 0x32c01180650016) (w 0xe601b801510aa 0xe4003858b0015 0x1e01180370172 0xb443c8b01034d))))) (q (q (q (q (w 0x216c0118065006e 0xdc0658015000e 0x56043802a800f 0x8e058809d004d) (w 0xae0368071004d 0xde03880bb0095 0x71c0e580890045 0x2fc0008383057e)) (q (w 0x21b400f87688047 0x2fc01b86d90046 0x1c4278817001e 0x1da201cc7fd10c2) (w 0x218c43388610192 0x33a01cc0070072 0xee03c81ef0c7a 0x9c03880bb00cd))) (q (q (w 0x304020404d8162 0x1e4146803b0442 0xddc49e83fa8077 0xb840ba809a80a7) (w 0x7bc62c89110e8a 0x1c26d800f0016 0x17c01d886c80bf 0x2184003800f0ed2)) (q (w 0x27f201cc86b0072 0x2ae201dc0bf038e 0x17e1a380750dd2 0x56c637852b03b6) (w 0x221c0b780050126 0x141c00481c91016 0x19e00380bf0312 0x1b605f81cb18c9)))) (q (q (q (w 0x31bc295805f07e9 0x5bc002809302b6 0x94c08287fb0af2 0x6241e5850700ce) (w 0x2d40bf8007017e 0x6e40118438800b 0x10e405f8023806e 0x1601c80051142)) (q (w 0x13c0b884c71571 0xe5c58a87930a56 0x141c0b785ad1796 0x1d7a027c6010072) (w 0xecc01c405f843a 0x1dd2027c005009e 0x1402788091882 0x25a002c0390a0e))) (q (q (w 0xc8424e856d0322 0x141c23b828718d2 0x1e34372404f8a82 0x5bc63783cb0146) (w 0x1fb452a864a80cf 0x181c634804f06ba 0x1e4c6378067009f 0x2bbc0668b051136)) (q (w 0x226441985871346 0x5bc28388a1110e 0x5bc17a4067800e 0xc7c18e869680e3) (w 0x5bc50f825a810f 0x744038808700e2 0x19c0048775112a 0x2440540678072)))))) (q (q (q (q (q (w 0xe403380719012 0x268c03a4067800a 0x28a03ac16905ea 0x268c44d8c6f009e) (w 0x5bc57780cd0f26 0x204c2c38b0500ea 0x41442d87fb10ae 0x141c1e5806704a6)) (q (w 0x13e0038039000a 0x16b42708331007d 0x2f2c1cb85070c02 0x17a01fc16f0072) (w 0x14283803f100a 0x2282002c04f0072 0x26404a40338066 0x19401980790c7a))) (q (q (w 0xebc005403f800a 0x3f202fc01d009f 0x14033c28d006e 0x1402f84ab002e) (w 0x17e003803f0072 0x1945b180810031 0x131c02787f70eca 0x22ac2d085ad0166)) (q (w 0x141c5e5820709c2 0xfc02f86010666 0x740038039000a 0x6b200cc039007e) (w 0x1c43f401d82c6 0x13c0528854809f 0x13e005806516c6 0x13c42d801d0ee9)))) (q (q (q (w 0xe42838019007e 0x37c4434005800a 0x21e200cc007110a 0x760028039033e) (w 0x133c337813d10e5 0xbe4488823109c6 0x15ac43a881b0ed6 0x18454788710c02)) (q (w 0xe400287ff003a 0x2041d4403f800e 0x11e461681230582 0x1da027caef0212) (w 0x30bc10b40498092 0x206c02fc8af0a82 0x14438803910ea 0x137c1198873000e))) (q (q (w 0x12ac00b80670102 0x21e400583af0b0a 0xfc0028871003a 0x1401c8063000e) (w 0x2a3c17c8050800b 0xbe4118801900c2 0x5e003876d0032 0x1400b80731001)) (q (w 0xac47d4017800e 0x284c21584308033 0x2b443287af0986 0x41c010803b0376) (w 0x3bc092811f00d6 0xe0c0368019109e 0x40ac80bf0ed2 0x1431d806110ce))))) (q (q (q (q (w 0x74c25281968003 0x18ec42780a709e6 0x2dc26180ac8033 0x29440358177164e) (w 0x47c092805d0e8a 0x64077807b00a6 0x18440b80010ed2 0x14234886d0c76)) (q (w 0x42bc817e8003 0x2354311884e8003 0x10402c818d01c2 0x38c03e4019817e) (w 0x150410081230282 0x1da401d8865020e 0xb8404483450486 0x18ec03088170032))) (q (q (w 0xc41e800510da 0xe00380170002 0x38c528824110c9 0x26bc091876901d6) (w 0x441e80030102 0x60308817002e 0x130c057806d004d 0x244425280370636)) (q (w 0xbdc43240038682 0x142448884e3099e 0x5c547856b0ed2 0x18040308867102e) (w 0x2192000c7fd0002 0x1cc00b80010af2 0x2aa000c86b000a 0x1043698125031a)))) (q (q (q (w 0x1841708beb017a 0x10c13940198af2 0x1a4c34d86a114ee 0xd041a2831d0282) (w 0x49200ec0170002 0x7405e80190266 0x9042a08005008a 0x42bc806102b6)) (q (w 0x6240bf8069002e 0x17fa00cc0010316 0x1a5c23b80cd0116 0x1d84337802198da) (w 0x321406140398ee2 0xe417c8a89003a 0x4440f4813d0482 0x18042b5860b0a82))) (q (q (w 0x7600b8001151e 0x1b425280af004d 0x94261831b1086 0x222c41189110f2e) (w 0x18401b801d145a 0x18042b5860b000a 0x7600c80170002 0x18409b8a2d0005)) (q (w 0x5c002801d0af2 0xe00380190c16 0x4440f4802105ed 0x2a3c1e885410af2) (w 0xc42b881300c2 0x11400c86010ad6 0xe00b8001000a 0xaf403f803300e1))))))) (q (q (q (q (q (q (w 0x11a00cc0450a36 0xb6400a401d8b4e 0x2a5c08784c3015e 0x560ac80370596) (w 0x129400a839300dd 0x20140008005041e 0x2adc15d88b8802b 0x30341e181c307da)) (q (w 0x132c00a8133073a 0x146c2a08111027a 0x1fd430080170002 0x14016875f100a) (w 0xb400188030006 0x1401681e5000a 0x6406b80070006 0x1402280bf0006))) (q (q (w 0x8c21c40038002 0x4c405040159142 0x1340158027010a 0x30d40364021806e) (w 0xdc52781b90042 0x54199860b00c2 0x540688003017e 0x202200ac003017e)) (q (w 0x14001801501a6 0x2f40ff87068007 0xd0c0ed88ff05ca 0x6240c583410336) (w 0x201a00ac06115de 0x76c17a88ff0886 0x2bbc0c4818b002a 0x400b80611346)))) (q (q (q (w 0x1b740278650802b 0x76c47f845f17d6 0x2bbc0c4818b002a 0x5600080611346) (w 0x540da88ff0525 0x140308aef1346 0x5600081890316 0x117c008809717e1)) (q (w 0xbe45ed88ff1512 0x464d18aef0c16 0x1504088813d0071 0x860008601002e) (w 0x1b7c02780490c95 0x2bbc34e86970d66 0x4401087710ec2 0x11403089a3151e))) (q (q (w 0x161c300856b000a 0xc00a8001002e 0x400c80048023 0x132c17b40158022) (w 0x3442240198a82 0x17c00b400d900a 0x126c58940218002 0x57c09d84550242)) (q (w 0x1c9c06d86ef03ae 0xfb437086e50d5e 0x8430080050a36 0x161c040823309be) (w 0x15a010c001002e 0x142c26788ab06e6 0x13fc0e740218042 0x5740af853704ea))))) (q (q (q (q (w 0x2a5c35380db0986 0x641f686e50412 0x4f4457801d000a 0x161c00085410996) (w 0x2a5c1c94019802e 0x15042658019099e 0x200c00080170b0e 0x1fd423484a50ebe)) (q (w 0x14014820f001a 0x2014010875e801b 0x140068bbb00e6 0xba006c0010c02) (w 0x4400a800d00e6 0xe52006c003000a 0x5343a88c390fc2 0x2343ba88a105f2))) (q (q (w 0x20240018469094a 0x46006800500e6 0xa042628bf70f45 0x56003846f02ee) (w 0x2cf44038a7715a9 0x1d440b28cb90002 0x23c0568775002a 0x18441788950c76)) (q (w 0x162400280731012 0x444248081002e 0x2cda008c003001a 0x18042b5877505ce) (w 0x400b80111142 0x18441788950006 0x3400280731012 0x216c01a83ca8007)))) (q (q (q (w 0x3403988090006 0x21bc000c001000a 0x2400088a48007 0x72c02d40038006) (w 0x12c070802b0ef2 0x423e80bf0026 0x11040ec40038006 0x1c000800310be)) (q (w 0x5ea001c0011146 0x20c0e582770652 0xdc0488031004e 0x2034146885f0026) (w 0x762002c0010006 0x2224451800b0b0a 0x40028003101a 0x7c3bc4003800e))) (q (q (w 0x2400588a5101a 0xc0008837001e 0x1600088a3000e 0x31405b809f01a9) (w 0x264429b803d0036 0x2a5c1b084c3015e 0x98c0a281770596 0x5344e782470eaa)) (q (w 0x1841988779166e 0x22741648029101a 0x21344378469094a 0x21f445180030002) (w 0x442f8001000a 0x229402a8778800b 0xc000800f0012 0x21f400088a3000e)))))) (q (w 0x442f8001000a 0xb2418b88928013 0x4444883710de 0x2400288a3000e) (w 0x161c0ec40058002 0x1400188891146 0x70002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4071,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1045 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z161 12),Z4142,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 Z1218 120),Z2135,Z3493⟩,⟨Z505,Z1520,Z2383,Z3747⟩,⟨(R u21 (R u1 Z836 1) 21),Z1750,Z2656,Z3984⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4165 u124 124),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1305,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3546⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1574 u15 15) u27 27),Z2444,Z3820⟩,⟨Z906,Z1775,(R u101 (R u85 Z2736 85) 101),Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4106,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u120 Z3310 120)⟩,⟨Z400,(R u91 Z1421 91),(R (R Z2325 u105 105) u125 125),Z3609⟩,⟨Z688,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3906⟩,⟨Z946,(R (R Z1842 u44 44) u164 164),Z2797,Z4021⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4124 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,Z2048,Z3372⟩,⟨Z459,Z1500,Z2348,Z3661⟩,⟨(R u12 Z789 12),(R u37 (R u1 Z1677 1) 37),(R (R Z2591 u113 113) u122 122),(R Z3947 u78 78)⟩,⟨Z1016,(R u37 Z1876 37),(R u120 Z2901 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4076 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u57 Z3118 57)⟩,⟨⟨Z180,(R Z4147 u127 127),Z180,Z180⟩,(R u120 Z1223 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3500⟩,⟨(R u12 Z516 12),Z1527,Z2390,Z3753⟩,⟨(R u85 (R u65 Z862 65) 85),Z1754,Z2663,Z3990⟩⟩,⟨⟨⟨Z35,Z4092,Z35,Z35⟩,(R u21 Z1081 21),(R u37 Z1969 37),Z3225⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3553⟩,⟨(R (R Z639 u5 5) u15 15),(R u91 Z1584 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩,⟨Z923,Z1788,Z2771,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4111 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),Z2016,Z3319⟩,⟨Z404,(R (R Z1446 u76 76) u124 124),Z2333,Z3613⟩,⟨(R u79 Z751 79),Z1643,Z2548,Z3910⟩,⟨Z968,Z1858,Z2824,Z4025⟩⟩,⟨⟨⟨Z139,(R Z4128 u107 107),Z139,Z139⟩,Z1190,(R u120 Z2054 120),Z3412⟩,⟨Z469,Z1506,Z2354,Z3668⟩,⟨Z793,Z1712,Z2607,(R (R Z3951 u78 78) u107 107)⟩,⟨Z1021,(R u37 Z1882 37),(R u120 Z2907 120),(R Z4043 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4080,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1060 85),(R u37 Z1913 37),Z3178⟩,⟨⟨(R Z191 u76 76),(R Z4152 u115 115),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1228 120),(R (R Z2167 u105 105) u122 122),Z3506⟩,⟨(R u91 (R u79 Z555 79) 91),Z1539,(R Z2406 u15 15),Z3769⟩,⟨Z896,Z1760,Z2689,Z3994⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4098 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1974 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z365,(R Z1335 u89 89),(R u37 Z2281 37),Z3560⟩,⟨(R u79 Z656 79),(R u91 (R u79 Z1596 79) 91),Z2473,(R Z3896 u78 78)⟩,⟨Z929,Z1819,(R Z2777 u56 56),(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4115,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2029,Z3325⟩,⟨(R u1 Z414 1),(R u21 Z1456 21),Z2340,Z3637⟩,⟨(R u79 Z771 79),Z1654,(R (R Z2562 u58 58) u178 178),(R Z3915 u124 124)⟩,⟨Z989,Z1866,(R u120 Z2842 120),Z4029⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4133,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1199,(R u57 Z2067 57),Z3441⟩,⟨(R u12 Z473 12),Z1512,Z2366,Z3691⟩,⟨Z797,Z1727,(R (R Z2616 u59 59) u179 179),(R Z3955 u78 78)⟩,⟨Z1029,(R u101 Z1890 101),(R u120 Z2911 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4084 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R Z270 u5 5),Z4158,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1254 57),Z2185,Z3522⟩,⟨(R u12 Z576 12),(R Z1550 u78 78),(R (R Z2429 u107 107) u127 127),Z3811⟩,⟨Z900,Z1770,(R u37 (R u21 Z2710 21) 37),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4102 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z378 u136 136),(R (R Z1339 u89 89) u122 122),(R u37 Z2290 37),Z3603⟩,⟨Z674,Z1614,Z2484,Z3901⟩,⟨Z934,Z1825,(R u120 Z2793 120),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R u120 Z2043 120),Z3351⟩,⟨(R Z429 u137 137),(R Z1470 u157 157),Z2344,Z3644⟩,⟨(R u79 Z775 79),Z1658,Z2586,(R Z3942 u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),Z1870,(R u120 Z2896 120),Z4035⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4138 u124 124),(R u12 Z156 12),(R u12 Z156 12)⟩,Z1214,(R u57 Z2080 57),Z3470⟩,⟨Z478,Z1516,(R Z2378 u78 78),Z3703⟩,⟨(R u79 Z813 79),Z1734,Z2649,(R (R Z3960 u78 78) u127 127)⟩,⟨Z1039,(R u101 Z1895 101),(R u57 Z2926 57),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4072 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1046 21),Z1905,(R u57 Z3111 57)⟩,⟨⟨Z164,Z4143,Z164,Z164⟩,Z1219,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3495⟩,⟨(R (R Z506 u76 76) u78 78),Z1521,Z2385,Z3749⟩,⟨(R u21 (R u1 Z842 1) 21),Z1751,Z2657,Z3987⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4089 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u37 Z1959 37),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4166 u124 124) u127 127),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3547⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u27 27),Z2450,Z3821⟩,⟨Z908,Z1782,(R u101 (R u85 Z2742 85) 101),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u101 Z1999 101),(R (R Z3313 u124 124) u127 127)⟩,⟨Z401,(R u91 Z1422 91),Z2329,Z3610⟩,⟨(R Z692 u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2511,Z3907⟩,⟨(R Z957 u27 27),(R (R Z1843 u44 44) u164 164),Z2804,Z4022⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4125 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u120 Z2049 120),Z3373⟩,⟨(R u12 Z460 12),Z1501,Z2349,Z3663⟩,⟨(R u12 Z790 12),(R u37 (R u1 Z1678 1) 37),(R (R Z2592 u113 113) u122 122),(R Z3948 u78 78)⟩,⟨Z1018,(R u37 Z1878 37),(R u120 Z2903 120),(R Z4040 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4077,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1052 21),(R u37 Z1909 37),Z3158⟩,⟨⟨Z183,(R Z4148 u115 115),Z183,Z183⟩,(R u120 Z1224 120),Z2156,Z3501⟩,⟨(R u12 Z521 12),Z1530,Z2394,Z3755⟩,⟨(R u85 (R u65 Z868 65) 85),Z1755,Z2667,Z3991⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4093,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1083 21),(R u37 Z1970 37),Z3226⟩,⟨(R u79 Z343 79),Z1326,(R (R (R Z2274 u76 76) u107 107) u124 124),Z3555⟩,⟨(R (R Z640 u5 5) u15 15),(R u91 (R u79 Z1585 79) 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨Z924,Z1798,Z2773,Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4112,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z2020,Z3321⟩,⟨Z405,Z1447,Z2335,Z3632⟩,⟨(R u79 Z755 79),Z1646,Z2551,(R Z3911 u115 115)⟩,⟨(R u91 Z970 91),Z1859,Z2825,Z4026⟩⟩,⟨⟨⟨Z141,(R (R Z4130 u107 107) u124 124),Z141,Z141⟩,Z1193,Z2055,Z3417⟩,⟨(R u12 Z470 12),Z1507,Z2356,Z3670⟩,⟨(R u12 Z794 12),Z1723,Z2610,(R Z3952 u78 78)⟩,⟨Z1022,(R u37 Z1885 37),(R u120 Z2908 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4081,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u37 Z1914 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z247,(R (R Z4153 u115 115) u127 127),Z247,Z247⟩,Z1229,(R (R Z2168 u105 105) u122 122),Z3517⟩,⟨(R u12 Z566 12),Z1541,(R Z2408 u15 15),Z3773⟩,⟨Z897,Z1761,(R u120 Z2692 120),Z3995⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4099,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1104 85),(R Z1983 u167 167),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z372,(R (R Z1336 u89 89) u122 122),(R u37 Z2284 37),Z3598⟩,⟨(R u79 Z657 79),Z1606,Z2477,Z3898⟩,⟨Z930,Z1821,(R u120 Z2790 120),Z4013⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1156 85),(R Z2034 u56 56),Z3326⟩,⟨(R u1 Z417 1),(R u21 Z1458 21),Z2341,Z3639⟩,⟨(R u79 Z772 79),Z1655,(R (R Z2563 u58 58) u178 178),Z3916⟩,⟨Z990,Z1867,(R (R Z2858 u115 115) u127 127),(R Z4031 u124 124)⟩⟩,⟨⟨⟨Z151,(R Z4134 u115 115),Z151,Z151⟩,(R Z1205 u56 56),(R u57 Z2070 57),Z3443⟩,⟨(R u12 Z474 12),Z1513,Z2367,Z3692⟩,⟨(R Z801 u15 15),Z1728,(R (R Z2618 u59 59) u179 179),(R Z3956 u78 78)⟩,⟨Z1036,(R u101 Z1891 101),(R u57 Z2923 57),(R Z4049 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4085,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z272 u5 5),Z4159,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1256 u27 27),Z2188,Z3524⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1553,Z2435,Z3813⟩,⟨Z901,Z1771,(R u37 (R u21 Z2716 21) 37),Z3999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4103,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u120 Z3304 120)⟩,⟨(R Z379 u136 136),(R u91 Z1372 91),(R u37 Z2291 37),Z3604⟩,⟨Z683,Z1620,Z2485,Z3903⟩,⟨Z936,Z1834,(R u120 Z2794 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4121 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u120 Z2045 120),Z3352⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),Z2345,Z3645⟩,⟨(R u79 Z776 79),Z1659,(R (R Z2588 u113 113) u122 122),(R Z3943 u78 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R u120 Z2898 120),Z4036⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4139,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1215 120),Z2086,Z3475⟩,⟨Z479,Z1517,(R Z2379 u78 78),Z3742⟩,⟨Z823,Z1735,Z2650,Z3981⟩,⟨Z1040,(R u101 Z1896 101),(R u57 Z2927 57),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4073,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1048 21),(R u37 Z1906 37),(R u57 Z3112 57)⟩,⟨⟨Z174,(R Z4145 u124 124),Z174,Z174⟩,(R u120 Z1221 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3496⟩,⟨(R (R Z507 u76 76) u78 78),Z1524,Z2387,Z3750⟩,⟨(R u21 (R u1 Z847 1) 21),Z1752,Z2661,Z3988⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4090 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u79 Z331 79),(R Z4167 u127 127),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2260,Z3550⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u91 Z1580 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨Z920,Z1785,Z2753,(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R u101 Z2000 101),Z3317⟩,⟨Z402,(R u91 Z1425 91),Z2330,Z3611⟩,⟨(R Z693 u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2541,(R Z3908 u107 107)⟩,⟨(R Z962 u27 27),(R (R Z1844 u44 44) u164 164),Z2806,Z4023⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4126 u107 107) u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,(R u120 Z2051 120),Z3375⟩,⟨(R u12 Z462 12),Z1503,Z2351,Z3665⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),Z2600,(R Z3949 u78 78)⟩,⟨Z1019,(R u37 Z1879 37),(R u120 Z2905 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4078 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1057 21),(R u37 Z1910 37),Z3166⟩,⟨⟨Z186,(R Z4149 u115 115),Z186,Z186⟩,(R u120 Z1226 120),(R (R Z2164 u105 105) u122 122),Z3503⟩,⟨(R (R Z538 u15 15) u27 27),Z1533,Z2399,Z3756⟩,⟨Z883,Z1756,(R u120 Z2685 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R u37 Z1971 37),Z3227⟩,⟨(R u79 Z346 79),Z1328,Z2276,Z3557⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨Z925,(R (R Z1817 u107 107) u115 115),(R Z2774 u56 56),Z4008⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4113 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),Z2022,Z3322⟩,⟨Z406,(R u21 Z1449 21),Z2336,Z3633⟩,⟨(R u79 Z759 79),Z1647,Z2553,Z3912⟩,⟨(R u91 Z979 91),Z1862,(R Z2829 u56 56),(R Z4027 u115 115)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4131 u107 107),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1194,(R u120 Z2056 120),Z3427⟩,⟨(R u12 Z471 12),Z1510,Z2358,Z3689⟩,⟨(R u12 Z795 12),Z1724,Z2613,(R Z3953 u78 78)⟩,⟨Z1027,(R u37 (R Z1888 u5 5) 37),(R u120 Z2909 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z258,(R Z4156 u124 124),Z258,Z258⟩,(R u57 Z1242 57),(R Z2169 u122 122),Z3519⟩,⟨(R u12 Z567 12),Z1544,(R u79 Z2412 79),Z3774⟩,⟨Z898,Z1763,(R (R Z2697 u115 115) u124 124),Z3996⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1105 85),(R u101 Z1985 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z373,(R (R Z1337 u89 89) u122 122),(R u37 Z2285 37),Z3599⟩,⟨(R u79 Z660 79),Z1608,Z2482,Z3899⟩,⟨Z931,Z1822,(R u120 Z2791 120),Z4014⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4117 u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R Z2035 u56 56),Z3327⟩,⟨(R u1 Z420 1),(R u21 Z1461 21),Z2342,Z3641⟩,⟨(R u79 Z773 79),Z1656,(R (R Z2565 u58 58) u178 178),(R Z3917 u127 127)⟩,⟨Z992,Z1868,(R u120 Z2886 120),Z4032⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4135,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1206 u56 56),(R u57 Z2074 57),Z3446⟩,⟨(R u12 Z475 12),Z1514,Z2369,Z3694⟩,⟨(R u79 Z811 79),Z1729,(R (R Z2619 u59 59) u179 179),(R (R Z3958 u78 78) u124 124)⟩,⟨Z1037,(R u101 Z1892 101),(R u57 Z2924 57),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),(R u101 Z1938 101),Z3204⟩,⟨⟨Z286,(R Z4160 u127 127),Z286,Z286⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3525⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1557,Z2437,Z3816⟩,⟨Z903,Z1773,(R u37 (R u21 Z2719 21) 37),Z4000⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4104 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u120 Z3305 120)⟩,⟨Z385,(R u123 (R u91 Z1387 91) 123),(R Z2299 u173 173),Z3606⟩,⟨Z684,(R (R Z1627 u28 28) u160 160),Z2486,Z3904⟩,⟨Z942,(R (R Z1839 u44 44) u164 164),(R u120 Z2795 120),Z4019⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),Z2046,Z3357⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),Z2346,Z3649⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R (R Z2589 u113 113) u122 122),(R Z3944 u78 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1874 37),(R u120 Z2899 120),Z4037⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4140 u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1216,Z2117,Z3488⟩,⟨Z484,Z1518,(R Z2381 u78 78),Z3743⟩,⟨(R (R Z829 u76 76) u78 78),Z1737,Z2651,Z3982⟩,⟨Z1041,(R u101 Z1898 101),(R u57 Z2928 57),(R Z4069 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4074,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1049 21),(R u37 Z1907 37),(R u57 Z3117 57)⟩,⟨⟨Z177,Z4146,Z177,Z177⟩,Z1222,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3498⟩,⟨Z512,Z1525,Z2388,Z3752⟩,⟨(R u21 (R u1 Z849 1) 21),Z1753,Z2662,Z3989⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R Z3210 u122 122)⟩,⟨(R u79 Z334 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3551⟩,⟨Z625,(R u79 Z1582 79),(R (R Z2457 u44 44) u176 176),Z3824⟩,⟨Z921,Z1787,Z2770,Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4109,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),Z2011,Z3318⟩,⟨Z403,Z1431,Z2332,Z3612⟩,⟨(R Z697 u142 142),Z1635,Z2547,Z3909⟩,⟨(R u91 Z967 91),Z1855,Z2823,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4127 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2052,Z3380⟩,⟨(R u12 Z463 12),Z1504,Z2353,Z3666⟩,⟨Z792,(R u101 (R u65 Z1698 65) 101),Z2606,(R Z3950 u78 78)⟩,⟨Z1020,(R u37 Z1880 37),(R u120 Z2906 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4079,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),Z3167⟩,⟨⟨(R Z188 u76 76),(R (R Z4151 u115 115) u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1227 120),(R (R Z2166 u105 105) u122 122),Z3505⟩,⟨(R u91 (R u79 Z550 79) 91),Z1537,(R Z2404 u15 15),Z3757⟩,⟨Z894,Z1758,(R u120 Z2686 120),Z3993⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4097 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1102 u150 150),(R u37 Z1972 37),Z3231⟩,⟨Z353,Z1331,(R u37 Z2278 37),Z3559⟩,⟨(R (R Z644 u5 5) u15 15),(R u91 (R u79 Z1591 79) 91),Z2467,Z3868⟩,⟨Z927,Z1818,(R Z2776 u56 56),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4114 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),Z2026,Z3323⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),Z2339,Z3635⟩,⟨(R u79 Z766 79),Z1653,Z2560,Z3913⟩,⟨(R Z985 u115 115),Z1865,(R Z2830 u56 56),Z4028⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4132 u107 107) u127 127),(R u12 Z149 12),(R u12 Z149 12)⟩,Z1196,(R u120 Z2057 120),Z3428⟩,⟨(R u12 Z472 12),Z1511,Z2361,Z3690⟩,⟨(R u12 Z796 12),Z1726,(R (R Z2615 u59 59) u179 179),(R (R Z3954 u78 78) u115 115)⟩,⟨Z1028,(R u101 Z1889 101),(R u120 Z2910 120),(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4083 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z262,(R Z4157 u124 124),Z262,Z262⟩,(R u57 Z1245 57),Z2181,Z3521⟩,⟨(R u12 Z570 12),(R Z1547 u78 78),(R u79 Z2417 79),Z3810⟩,⟨Z899,Z1765,Z2700,(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4101 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z376 u136 136),(R (R Z1338 u89 89) u122 122),(R u37 Z2287 37),Z3602⟩,⟨(R (R Z669 u69 69) u78 78),Z1609,Z2483,Z3900⟩,⟨Z932,Z1824,(R u120 Z2792 120),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),Z2042,Z3328⟩,⟨(R u1 Z421 1),(R u21 Z1464 21),Z2343,Z3642⟩,⟨(R u79 Z774 79),Z1657,(R (R Z2567 u58 58) u178 178),(R Z3941 u78 78)⟩,⟨Z1001,Z1869,(R u120 Z2888 120),(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4136,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1213,(R u57 Z2076 57),Z3447⟩,⟨Z477,Z1515,Z2372,Z3696⟩,⟨(R u79 Z812 79),Z1732,Z2647,(R Z3959 u78 78)⟩,⟨Z1038,(R u101 Z1894 101),(R u57 Z2925 57),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),Z1957,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z289,(R Z4161 u127 127),Z289,Z289⟩,Z1296,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3545⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1562,Z2439,Z3817⟩,⟨Z904,Z1774,(R u37 (R u21 Z2720 21) 37),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4105,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1110 85),(R u101 Z1997 101),Z3306⟩,⟨Z396,(R u91 (R Z1388 u89 89) 91),(R u101 Z2317 101),Z3608⟩,⟨Z687,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2487,Z3905⟩,⟨Z943,(R (R Z1840 u44 44) u164 164),Z2796,Z4020⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4123 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R u120 Z2047 120),Z3359⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1496 u89 89) u125 125),Z2347,Z3651⟩,⟨(R u12 Z788 12),(R u37 (R u1 Z1672 1) 37),(R Z2590 u113 113),(R Z3946 u78 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),(R u120 Z2900 120),Z4038⟩⟩,⟨⟨⟨Z160,(R Z4141 u115 115),Z160,Z160⟩,(R u120 Z1217 120),Z2122,Z3491⟩,⟨Z495,Z1519,Z2382,Z3746⟩,⟨Z830,Z1749,Z2655,Z3983⟩,⟨(R u21 Z1044 21),(R u101 Z1901 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
