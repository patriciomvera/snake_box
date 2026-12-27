import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2643757 : Store4 := (node (node (node (node (node (lf 57349) (lf 126457663250566) (lf 136905775325369) (lf 57349)) (node (lf 99516339658901) (lf 119311307415701) (lf 3383707) (lf 99516339658901)) (node (lf 126455515504774) (lf 139103053652125) (lf 3211631) (lf 126455515504774)) (node (lf 103915996995749) (lf 991273) (lf 117661971955796) (lf 103915996995749))) (node (node (lf 1543577607) (lf 7315497029) (lf 17114816731) (lf 1543577607)) (node (lf 118207768879251) (lf 9076798002144061571222) (lf 3195179) (lf 118207768879251)) (node (lf 1532077) (lf 8523604055) (lf 3416479) (lf 1532077)) (node (lf 16845889723) (lf 1957999) (lf 139653278580836) (lf 16845889723))) (node (node (lf 92919001325701) (lf 16040730831) (lf 1153060608667254972) (lf 92919001325701)) (node (lf 88521223397525) (lf 6376104027) (lf 3522881) (lf 88521223397525)) (node (lf 3288719375) (lf 123709622460577) (lf 126454038577176) (lf 3288719375)) (node (lf 139100905971869) (lf 17248919729) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 46732801122323) (lf 6107619411) (lf 17249050873) (lf 46732801122323)) (node (lf 10773348923201055662084) (lf 68725987057741) (lf 3490135) (lf 10773348923201055662084)) (node (lf 11879702673) (lf 127008828350631) (lf 136350717116456) (lf 11879702673)) (node (lf 1613893) (lf 2056419) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1204359) (lf 663623) (lf 1153058410315055288) (lf 1204359)) (node (lf 117110136316053) (lf 990909030104334484) (lf 3408153) (lf 117110136316053)) (node (lf 101716168335525) (lf 53332690034775) (lf 3391859) (lf 101716168335525)) (node (lf 846777897163571348) (lf 1639370194458083372) (lf 139652204838996) (lf 846777897163571348))) (node (node (lf 13355786375) (lf 15906513101) (lf 2072701) (lf 13355786375)) (node (lf 1253401) (lf 123709622509781) (lf 3211569) (lf 1253401)) (node (lf 4094042157) (lf 140202833862871) (lf 3383707) (lf 4094042157)) (node (lf 68723570860085) (lf 17114718439) (lf 138555109113976) (lf 68723570860085))) (node (node (lf 3422740499) (lf 1712209) (lf 1720444884831944766) (lf 3422740499)) (node (lf 8117414155484147122316) (lf 16846151899) (lf 3162443) (lf 8117414155484147122316)) (node (lf 12819243183) (lf 9445746396616225063072) (lf 98966515908636) (lf 12819243183)) (node (lf 1564735) (lf 1153052362329948336) (lf 1564735) (lf 1564735))) (node (node (lf 29138736029701) (lf 14295916691) (lf 3162371) (lf 29138736029701)) (node (lf 125906229469349) (lf 105181121517887267174711324) (lf 3318163) (lf 125906229469349)) (node (lf 3959857203) (lf 1071983720075411622) (lf 117659824472116) (lf 3959857203)) (node (lf 125908377247941) (lf 1859763) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 11074084997) (lf 1477224662940811272) (lf 8523849851) (lf 11074084997)) (node (lf 6641530511650192507012) (lf 1540282755446358038) (lf 3326235) (lf 6641530511650192507012)) (node (lf 828759099802173604) (lf 69825498701911) (lf 3424633) (lf 828759099802173604)) (node (lf 101716973658265) (lf 16980484301) (lf 138552827412566) (lf 101716973658265))) (node (node (lf 22541666164743) (lf 15906611405) (lf 1711436585126035516) (lf 22541666164743)) (node (lf 153933305774088) (lf 123709622509721) (lf 3424565) (lf 153933305774088)) (node (lf 12685025453) (lf 1843297) (lf 3539327) (lf 12685025453)) (node (lf 8389107757) (lf 17114718383) (lf 8389107757) (lf 8389107757))) (node (node (lf 10403111059) (lf 6510223377) (lf 9445881521099733975230) (lf 10403111059)) (node (lf 1288081174635397134) (lf 53332555817045) (lf 3293515) (lf 1288081174635397134)) (node (lf 12819226767) (lf 7315693605) (lf 125354795368476) (lf 12819226767)) (node (lf 8523341871) (lf 1007667) (lf 8523341871) (lf 8523341871))) (node (node (lf 46732801122309) (lf 1744981) (lf 3260675) (lf 46732801122309)) (node (lf 125906229436549) (lf 139103053766813) (lf 3490145) (lf 125906229436549)) (node (lf 12550824083) (lf 843877) (lf 1736788) (lf 12550824083)) (node (lf 1630279) (lf 16712130791) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11074183301) (lf 1794253) (lf 8523833403) (lf 11074183301)) (node (lf 1677910023) (lf 122610110881991) (lf 3227941) (lf 1677910023)) (node (lf 828759099802157192) (lf 8523620447) (lf 3187075) (lf 828759099802157192)) (node (lf 101716906541208) (lf 139104127590573) (lf 139653010145376) (lf 101716906541208))) (node (node (lf 1677860873) (lf 7449731143) (lf 1153060609606910172) (lf 1677860873)) (node (lf 102265051635858) (lf 136903762026649) (lf 3375425) (lf 102265051635858)) (node (lf 15906218149) (lf 193520556802128) (lf 1245208) (lf 15906218149)) (node (lf 139100906021045) (lf 17248936173) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 15944596496403) (lf 15101206673) (lf 17249067261) (lf 15944596496403)) (node (lf 29140078370853) (lf 68725718605853) (lf 3490133) (lf 29140078370853)) (node (lf 3288703017) (lf 129757741858980) (lf 139648446742556) (lf 3288703017)) (node (lf 175926021685296) (lf 2056439) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 117108257235091) (lf 1531270608053633044) (lf 3416479) (lf 117108257235091)) (node (lf 96218610196615) (lf 139103322218653) (lf 3424613) (lf 96218610196615)) (node (lf 1387137825643986964) (lf 843817) (lf 1884262) (lf 1387137825643986964)) (node (lf 56630687948871) (lf 16577781975) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 141838207991812) (lf 126458200121478) (lf 141303956054201) (lf 141838207991812)) (node (lf 117108525703317) (lf 990910679573217476) (lf 3178773) (lf 117108525703317)) (node (lf 1384489) (lf 8265136760400524181660) (lf 3285391) (lf 1384489)) (node (lf 103916265447589) (lf 1941613) (lf 126458065109076) (lf 103916265447589))) (node (node (lf 4764803079) (lf 7315628109) (lf 17114816699) (lf 4764803079)) (node (lf 118207768879239) (lf 9076770979996205891734) (lf 3244331) (lf 118207768879239)) (node (lf 1532079) (lf 123710025195735) (lf 3441021) (lf 1532079)) (node (lf 1548349) (lf 69826438291535) (lf 136354877866086) (lf 1548349))) (node (node (lf 112710479126669) (lf 14966972615) (lf 2089087) (lf 112710479126669)) (node (lf 103914654638235) (lf 14967087323) (lf 3547567) (lf 103914654638235)) (node (lf 7449485359) (lf 9445746397716005191888) (lf 136349643374616) (lf 7449485359)) (node (lf 139100905906333) (lf 140753462198480) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 15944596496389) (lf 5839151123) (lf 141304224751841) (lf 15944596496389)) (node (lf 99517413531813) (lf 68725987057693) (lf 3178845) (lf 99517413531813)) (node (lf 11879686313) (lf 131407143297191) (lf 139649252048936) (lf 11879686313)) (node (lf 5704884293) (lf 2056403) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 9798992004) (lf 5436399625) (lf 136905708208312) (lf 9798992004)) (node (lf 99516339626117) (lf 990910679573102740) (lf 3424537) (lf 99516339626117)) (node (lf 101716705222823) (lf 69825498701915) (lf 3252619) (lf 101716705222823)) (node (lf 828761849185206420) (lf 16980484325) (lf 125358687682646) (lf 828761849185206420))) (node (node (lf 11208417415) (lf 14027432077) (lf 1711436586065690716) (lf 11208417415)) (node (lf 153933305790484) (lf 136903762043093) (lf 3244337) (lf 153933305790484)) (node (lf 7315267629) (lf 140202833862863) (lf 3408255) (lf 7315267629)) (node (lf 4094074925) (lf 16040911055) (lf 139654620758136) (lf 4094074925))) (node (node (lf 10134659219) (lf 6510223439) (lf 1720444884026638398) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 16846119067) (lf 3195211) (lf 8117414157133615890572)) (node (lf 12819226791) (lf 194620404039779) (lf 1277980) (lf 12819226791)) (node (lf 516155) (lf 140753461969072) (lf 516155) (lf 516155))) (node (node (lf 46730922074117) (lf 14698602707) (lf 3187075) (lf 46730922074117)) (node (lf 125905424130181) (lf 139103322218715) (lf 3375457) (lf 125905424130181)) (node (lf 3557187603) (lf 1108012517094375590) (lf 125356405981236) (lf 3557187603)) (node (lf 125908377182341) (lf 1728691) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 13221568645) (lf 647245) (lf 8389615707) (lf 13221568645)) (node (lf 1237015) (lf 1540278906820018198) (lf 3359007) (lf 1237015)) (node (lf 792726454291169416) (lf 6510338135) (lf 3449251) (lf 792726454291169416)) (node (lf 136901614280873) (lf 16980484269) (lf 139652339056726) (lf 136901614280873))) (node (node (lf 1677795335) (lf 1695823) (lf 141304224653501) (lf 1677795335)) (node (lf 119307280490633) (lf 136903762043033) (lf 3506485) (lf 119307280490633)) (node (lf 15906250925) (lf 1585320401457348688) (lf 1179664) (lf 15906250925)) (node (lf 8389107741) (lf 16040714415) (lf 8389107741) (lf 8389107741))) (node (node (lf 12013723795) (lf 15101206735) (lf 9445881521099197104318) (lf 12013723795)) (node (lf 88521223381137) (lf 68725987057755) (lf 3342667) (lf 88521223381137)) (node (lf 16040583343) (lf 13134568224772871192612) (lf 126454307012636) (lf 16040583343)) (node (lf 1040447) (lf 811091) (lf 1040447) (lf 1040447))) (node (node (lf 83418980732527781374738436) (lf 51132995510293) (lf 3293443) (lf 83418980732527781374738436)) (node (lf 810742502202318980) (lf 123709890928845) (lf 3514795) (lf 810742502202318980)) (node (lf 1482805) (lf 6913040425) (lf 1753174) (lf 1482805)) (node (lf 5839118407) (lf 16712130775) (lf 5839118407) (lf 5839118407)))) (node (node (node (lf 13221666949) (lf 1794255) (lf 17114833147) (lf 13221666949)) (node (lf 5838675991) (lf 119311441649815) (lf 3326247) (lf 5838675991)) (node (lf 385069) (lf 69825364451415) (lf 3219847) (lf 385069)) (node (lf 12819341499) (lf 130307497500845) (lf 126459138850916) (lf 12819341499))) (node (node (lf 2751668233) (lf 7449862223) (lf 1153060609606910140) (lf 2751668233)) (node (lf 119859250946194) (lf 136904298930329) (lf 3408193) (lf 119859250946194)) (node (lf 15906349229) (lf 123710025212121) (lf 116558433779736) (lf 15906349229)) (node (lf 139100906021021) (lf 16040960177) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 29138736029715) (lf 1728595) (lf 141304359002337) (lf 29138736029715)) (node (lf 55528894308389) (lf 53332555767885) (lf 3539285) (lf 55528894308389)) (node (lf 3288670225) (lf 125909249589412) (lf 1376296) (lf 3288670225)) (node (lf 21475344444) (lf 2023651) (lf 21475344444) (lf 21475344444))) (node (node (lf 99516339626131) (lf 1531274456545656852) (lf 3449251) (lf 99516339626131)) (node (lf 127005338443943) (lf 139103053717709) (lf 3178861) (lf 127005338443943)) (node (lf 1387141674136010772) (lf 991333) (lf 2031736) (lf 1387141674136010772)) (node (lf 127008023109831) (lf 2039929) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1106053) (lf 581701) (lf 140754200477912) (lf 1106053)) (node (lf 99516071190661) (lf 990910679573217428) (lf 3277077) (lf 99516071190661)) (node (lf 10920688686960707141640) (lf 9298167940976811278492) (lf 3309935) (lf 10920688686960707141640)) (node (lf 101716973625493) (lf 68726792429645) (lf 136353669906516) (lf 101716973625493))) (node (node (lf 1543626759) (lf 14027432133) (lf 16846119099) (lf 1543626759)) (node (lf 83573018345606) (lf 9076798002144061472918) (lf 3309867) (lf 83573018345606)) (node (lf 12483674284) (lf 140202833862875) (lf 3506557) (lf 12483674284)) (node (lf 4094124085) (lf 69826438291503) (lf 138553901154406) (lf 4094124085))) (node (node (lf 7674638247921714299016) (lf 16040845519) (lf 1720444884832075870) (lf 7674638247921714299016)) (node (lf 103914654638229) (lf 16846135515) (lf 3408201) (lf 103914654638229)) (node (lf 7449600047) (lf 9445746397716005191840) (lf 138548666662936) (lf 7449600047)) (node (lf 851282596235411612) (lf 140753462198448) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 29139004497941) (lf 14430150867) (lf 17249050849) (lf 29139004497941)) (node (lf 125905692598437) (lf 68725718556749) (lf 3277149) (lf 125905692598437)) (node (lf 11879653521) (lf 1108016365720846534) (lf 1474612) (lf 11879653521)) (node (lf 6778691653) (lf 2056371) (lf 6778691653) (lf 6778691653)))) (node (node (node (lf 2483101701) (lf 663621) (lf 140754200232120) (lf 2483101701)) (node (lf 117110136348821) (lf 1761367) (lf 3490073) (lf 117110136348821)) (node (lf 97318121824393) (lf 6510338139) (lf 3375481) (lf 97318121824393)) (node (lf 846776247694688404) (lf 15906676941) (lf 126458199326806) (lf 846776247694688404))) (node (node (lf 13355901063) (lf 14832738501) (lf 1711436586065690684) (lf 13355901063)) (node (lf 1261021641035644936) (lf 119311441764505) (lf 3375413) (lf 1261021641035644936)) (node (lf 7315365933) (lf 140202699612375) (lf 3441023) (lf 7315365933)) (node (lf 4094074909) (lf 16040911023) (lf 139654889193596) (lf 4094074909))) (node (node (lf 10403094675) (lf 6510223437) (lf 9445881521099734106334) (lf 10403094675)) (node (lf 1288081174635429910) (lf 9224371956933029675162) (lf 3244363) (lf 1288081174635429910)) (node (lf 11745419407) (lf 15504023779) (lf 116558702215196) (lf 11745419407)) (node (lf 8523341883) (lf 140753327751344) (lf 8523341883) (lf 8523341883))) (node (node (lf 46732801155093) (lf 14430134419) (lf 3227907) (lf 46732801155093)) (node (lf 99517413499013) (lf 139103053766869) (lf 3408225) (lf 99517413499013)) (node (lf 12550840499) (lf 1108016365720617126) (lf 126455917625396) (lf 12550840499)) (node (lf 116561924366468) (lf 1126035161941164210) (lf 116561924366468) (lf 116561924366468)))) (node (node (node (lf 11074117765) (lf 181425459019852) (lf 8389615675) (lf 11074117765)) (node (lf 1677910035) (lf 1540282755446259734) (lf 3522847) (lf 1677910035)) (node (lf 828755251310133384) (lf 69825498701903) (lf 3506553) (lf 828755251310133384)) (node (lf 136901614280857) (lf 15906480301) (lf 125359358771296) (lf 136901614280857))) (node (node (lf 22541666164741) (lf 5436465223) (lf 141304224522429) (lf 22541666164741)) (node (lf 7969822186296669536392) (lf 136904298930389) (lf 3522869) (lf 7969822186296669536392)) (node (lf 12684992677) (lf 193520556818524) (lf 136349106503696) (lf 12684992677)) (node (lf 68723570810925) (lf 140203773452495) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 7748434236364146507923) (lf 15101206733) (lf 9445881518900173848766) (lf 7748434236364146507923)) (node (lf 123705863938201) (lf 53332555816989) (lf 3391829) (lf 123705863938201)) (node (lf 1450033) (lf 130307497435301) (lf 136349911810076) (lf 1450033)) (node (lf 8523341871) (lf 679987) (lf 8523341871) (lf 8523341871))) (node (node (lf 83418980840616371454885892) (lf 1531274456545771588) (lf 3326211) (lf 83418980840616371454885892)) (node (lf 1026915284316102788) (lf 139103322218709) (lf 3539297) (lf 1026915284316102788)) (node (lf 1387141674136125476) (lf 991335) (lf 1835104) (lf 1387141674136125476)) (node (lf 6912925767) (lf 17114783975) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 13221798021) (lf 14631420108) (lf 16980599003) (lf 13221798021)) (node (lf 47830433718279) (lf 9076798002144061571270) (lf 3522857) (lf 47830433718279)) (node (lf 163831125229612) (lf 6376087639) (lf 3375485) (lf 163831125229612)) (node (lf 12685107355) (lf 139104127393965) (lf 136354743648356) (lf 12685107355))) (node (node (lf 92918464454791) (lf 14027448519) (lf 1153060609606779068) (lf 92918464454791)) (node (lf 1286173) (lf 1008925627905638552) (lf 3440961) (lf 1286173)) (node (lf 1433647) (lf 123710025179345) (lf 117657945423896) (lf 1433647)) (node (lf 103915996946589) (lf 17248936113) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 46730922074131) (lf 5839167571) (lf 17249067257) (lf 46730922074131)) (node (lf 55528894341157) (lf 68725987057749) (lf 3359063) (lf 55528894341157)) (node (lf 11215841098488869093392) (lf 129757741613220) (lf 125355600674856) (lf 11215841098488869093392)) (node (lf 21475344432) (lf 2023635) (lf 21475344432) (lf 21475344432))) (node (node (lf 117108525670547) (lf 119311307530437) (lf 3514795) (lf 117108525670547)) (node (lf 127004935774343) (lf 121510330736797) (lf 3244397) (lf 127004935774343)) (node (lf 103916265447603) (lf 8120999977) (lf 2064508) (lf 103916265447603)) (node (lf 127008023044231) (lf 3080313) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 1204357) (lf 4765294601) (lf 140754200477880) (lf 1204357)) (node (lf 117108257235077) (lf 972894631594852500) (lf 3375385) (lf 117108257235077)) (node (lf 97318121824421) (lf 1826911) (lf 3342703) (lf 97318121824421)) (node (lf 846777897163571364) (lf 68726792429613) (lf 138552693194836) (lf 846777897163571364))) (node (node (lf 11208302727) (lf 14832771277) (lf 1144052860663316666) (lf 11208302727)) (node (lf 117657878806662) (lf 9076798001593970114710) (lf 3326251) (lf 117657878806662)) (node (lf 3288703013) (lf 123710025162959) (lf 3359103) (lf 3288703013)) (node (lf 8389107771) (lf 1648378493358686254) (lf 139653412798566) (lf 8389107771))) (node (node (lf 1812127763) (lf 8781650092566125265038) (lf 1720444884832075838) (lf 1812127763)) (node (lf 8117288054694580748428) (lf 14967070931) (lf 3424585) (lf 8117288054694580748428)) (node (lf 11879702695) (lf 9445746397716005126304) (lf 139648178307096) (lf 11879702695)) (node (lf 1135011022429847708) (lf 130857723101360) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 46731190542357) (lf 14698586323) (lf 17249018081) (lf 46731190542357)) (node (lf 99517145063557) (lf 68725718556701) (lf 3293533) (lf 99517145063557)) (node (lf 1466419) (lf 1108016365720846502) (lf 116560312827956) (lf 1466419)) (node (lf 5704818693) (lf 1859795) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 2483200005) (lf 663561) (lf 2056315) (lf 2483200005)) (node (lf 117110136283269) (lf 1540282755446358086) (lf 3522841) (lf 117110136283269)) (node (lf 101716705222821) (lf 53332690001999) (lf 3408249) (lf 101716705222821)) (node (lf 846777897163456660) (lf 15906676909) (lf 136353804124246) (lf 846777897163456660))) (node (node (lf 13356032135) (lf 15906480325) (lf 1711436586065559612) (lf 13356032135)) (node (lf 153933305790472) (lf 136904298930391) (lf 3391797) (lf 153933305790472)) (node (lf 11879686309) (lf 140202699579599) (lf 3506559) (lf 11879686309)) (node (lf 8389107765) (lf 17114718415) (lf 8389107765) (lf 8389107765))) (node (node (lf 12013707411) (lf 53331750395921) (lf 9445881521099734106302) (lf 12013707411)) (node (lf 1288081174635429902) (lf 1810525) (lf 3260747) (lf 1288081174635429902)) (node (lf 16040452263) (lf 1876069) (lf 123155772080156) (lf 16040452263)) (node (lf 516143) (lf 1007699) (lf 516143) (lf 516143))) (node (node (lf 29139004465157) (lf 14698569875) (lf 3252619) (lf 29139004465157)) (node (lf 125906229502117) (lf 121510733455517) (lf 3440993) (lf 125906229502117)) (node (lf 12148170899) (lf 8121016421) (lf 139650057355316) (lf 12148170899)) (node (lf 125358017388676) (lf 17114800375) (lf 125358017388676) (lf 125358017388676)))) (node (node (node (lf 13221601413) (lf 1695949) (lf 8523833435) (lf 13221601413)) (node (lf 47830433718291) (lf 119311441748167) (lf 3195173) (lf 47830433718291)) (node (lf 828759099802173576) (lf 6510338127) (lf 3539321) (lf 828759099802173576)) (node (lf 136901614182553) (lf 139104127590605) (lf 126458870415456) (lf 136901614182553))) (node (node (lf 1677795333) (lf 7449747535) (lf 139104127525053) (lf 1677795333)) (node (lf 10404369013426366930962) (lf 123709622493337) (lf 3350935) (lf 10404369013426366930962)) (node (lf 11611185293) (lf 193520556818512) (lf 139647641436176) (lf 11611185293)) (node (lf 103916399665309) (lf 140203773452463) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1220629) (lf 14027432081) (lf 141304359002361) (lf 1220629)) (node (lf 1351717) (lf 68725718605909) (lf 3424597) (lf 1351717)) (node (lf 3288719401) (lf 129757741859012) (lf 138548935098396) (lf 3288719401)) (node (lf 12819316910) (lf 1666398938913718322) (lf 12819316910) (lf 12819316910))) (node (node (lf 99516071190675) (lf 1531274456545771540) (lf 3350935) (lf 99516071190675)) (node (lf 1324114368627269638) (lf 139103322218701) (lf 3309923) (lf 1324114368627269638)) (node (lf 1387141674136125460) (lf 8121016361) (lf 1867876) (lf 1387141674136125460)) (node (lf 5839052807) (lf 17114783959) (lf 5839052807) (lf 5839052807)))) (node (node (node (lf 1105927) (lf 6241787981) (lf 16980598971) (lf 1105927)) (node (lf 5838659591) (lf 8191327264458147414166) (lf 3162411) (lf 5838659591)) (node (lf 1433773) (lf 69825364418639) (lf 3391869) (lf 1433773)) (node (lf 16845873339) (lf 1135037413527748780) (lf 138553766936676) (lf 16845873339))) (node (node (lf 92919001325703) (lf 14966989007) (lf 1139548160517701820) (lf 92919001325703)) (node (lf 51129237069845) (lf 1794139) (lf 3506497) (lf 51129237069845)) (node (lf 4228259887) (lf 123710025113761) (lf 125354526933016) (lf 4228259887)) (node (lf 139100905971885) (lf 17248919761) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 29139004465171) (lf 6107603027) (lf 17249067233) (lf 29139004465171)) (node (lf 55528894275589) (lf 53332555767837) (lf 3424599) (lf 55528894275589)) (node (lf 11879702697) (lf 1892455) (lf 126455112319016) (lf 11879702697)) (node (lf 21475328048) (lf 2023603) (lf 21475328048) (lf 21475328048))) (node (node (lf 117110136283283) (lf 121510599237829) (lf 3547567) (lf 117110136283283)) (node (lf 95668787273862) (lf 139103053717661) (lf 3342701) (lf 95668787273862)) (node (lf 101716973740197) (lf 827433) (lf 2080894) (lf 101716973740197)) (node (lf 117661570228358) (lf 141303956299961) (lf 117661570228358) (lf 117661570228358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3a2d7c1f5051d 0x13ba0fcc1f9061e 0x63a2d8c48b0a26 0x1122045c08b01ce) (w 0x97414845b38822 0x10ac1e782748b6b 0x16e61e784488b6f 0x121c24084dd0529)) (q (w 0xc4c14a45bb815e 0x16fe03681768b7b 0x17061fb832f0539 0x147a2e1c52909b9) (w 0x171e27685c58a42 0xe1417083350856 0xf7c1f48366870b 0xf741f1844c8b93))) (q (q (w 0xe2c00d81ee8b97 0x107421c8283050a 0x13405c45cd84ce 0x67405d404d8182) (w 0x121a060c0c70196 0xf5414845cf8b86 0x6c03e800a8ba3 0x10e203ec283050a)) (q (w 0x21400545d38836 0xfe4100408580ee 0x149a2eac29f0542 0x176628e85d78a52) (w 0xa7e14f83dd0549 0xf540d6806502ed 0x16f604d85bc854b 0x10e22edc4570ba5)))) (q (q (q (w 0x14a428645dd87b2 0xa122efc3fd0a4e 0x148425d45e18112 0x132e28d84ca8977) (w 0x13aa2f1c41b0879 0x179e29385e58a52 0x148426a45e9866e 0x13722f6c4ed0bd7)) (q (w 0x13cc27845e58bca 0x12ba2f8c4bf0bdf 0x144c26b45f38976 0x17de29084ec8beb) (w 0x12e22fcc41b0875 0x116c2f145fb8a52 0x17f607181248bc7 0x11022ffc3df0311))) (q (q (w 0x13a426846018716 0x180e08e8215094a 0x2a302c16f0311 0x68c21e460780fe) (w 0x11dc2534609859e 0x148428744a7823a 0x10f2305c3fd095e 0x7240ee460d8382)) (q (w 0x184617f82848c1f 0xbbe17782fd0439 0xbf62b281910ab5 0x1102309c521095d) (w 0x12ca30ac3010722 0xce230bc4d909e6 0x17ec29346198bda 0x17ee30c827a8a4f))))) (q (q (q (q (w 0x151230cc4f309b1 0x64c203454585ba 0x12f428985108c37 0x9e42f5850e8a23) (w 0x112230ec25d07fa 0x10741664417882e 0x188617b83428c3f 0x9e2311c2f10439)) (q (w 0x129408e462587aa 0x189e07e8116894b 0x872314c2f90c19 0x1f2315c2c3045a) (w 0x23c303407d85de 0x181e1cf83c685df 0x10bc208845d0b25 0xa1c31582848c5b))) (q (q (w 0x18be0ca85648c57 0x12ec28f46318a72 0x18ce21283ec8977 0x140231ac4610809) (w 0x132e1d382150996 0x1174202450183a2 0x137e28984de8c6f 0x74c0ee46398a5a)) (q (w 0x13bc28984c68c77 0x18fe20d844c8c7b 0xc251850b08d9 0x6e40df81248c83) (w 0x11e428f842e8373 0x171e2e3842e8c87 0x10b2322c5fd0315 0xc4414746478346)))) (q (q (q (w 0x135429084c48c93 0x192e0b68124898b 0x70e0dd81c30249 0x1122311c3010c45) (w 0x11dc23a464d8bce 0xd641e0811888eb 0x61a23bc19301d2 0x4940b683ed033e)) (q (w 0x1382327c11902c6 0x13ac19a44e189e6 0xa3a329c2dd0ca3 0x974329848109ba) (w 0x1ee03d86048ca7 0xa3c26e84810ca1 0x1946208842a8c0b 0x107c10e839d0249))) (q (q (w 0x70c220843d083a 0xaf4202439d8c46 0x195e1c183c48cab 0x76a2fbc5f7095d) (w 0x10122f8c3350be2 0x17cc0ed46598532 0x87232dc1770be7 0xf2c1e2823d072a)) (q (w 0x171e2e38334872b 0x4ce1e581330785 0x1154211814b03ad 0xbc0ff8243089a) (w 0x197e32c84548cbb 0x75c0d086590899 0x68632e865f0296 0x68232cc2ab0809)))))) (q (q (q (q (q (w 0xe7a0d0c36307e2 0x49232ec3c30266 0x12ec216465f8846 0xf2c08580fe8977) (w 0x19840a383ca8cc3 0xbc0ff823d0cc3 0x8f41e5466386c6 0x123a333c1ff0ccb)) (q (w 0x19642b8448f88fe 0x198e1f886630cd3 0x101a335c093015d 0x9ea331c3f10cc6) (w 0x79413a466d83ca 0x13b412483388cdf 0x10ac28f84790796 0x42c2b786570822))) (q (q (w 0xd8c1f884070326 0x17d4291465785ba 0xe0c0f0842b04f6 0x9da2fac35906b6) (w 0x148c26c842f079e 0x12c4259847b08fa 0x149430c866c88fb 0x6bc2fa842f0aee)) (q (w 0x101c084857f0822 0x195c03682dd06c2 0x11b400144b187e2 0x17d42d0446d88de) (w 0x5ec1e880d701b6 0xb740d7847d02ee 0x11ec26b827688df 0x10bc0bb852307aa)))) (q (q (q (w 0x131410844b388fa 0x122405844c584f6 0x11bc2b144d988f2 0x1b40d084b106c2) (w 0x12ca237c6630a72 0x1b416e85f5835e 0x11bc20886630a72 0x109c165805488df)) (q (w 0x61407883ed0016 0x66432bc12302fe 0x19b6203842901fe 0xf141e58229073d) (w 0xec058439f828e 0x3fc08f839e8ce3 0x19b41ac439f8852 0x19b6208842b0706))) (q (q (w 0xd6c1c181e10b6d 0x15bc07f865706b2 0x10a426a851f0cda 0x9241e545b785ba) (w 0xb7407f81470672 0xa6c2db847909da 0x9c420282bd052e 0x12c4237839f0662)) (q (w 0xd840d086630a72 0x101c1f8802f06c6 0xc44329429b87e2 0x11be11281ec873f) (w 0xe0c1ac83c701e2 0x122433544b18856 0x147c13584790cae 0xe0c1c6842b043a))))) (q (q (q (q (w 0x110c214835706b6 0x96c2ea45b78822 0xcd413a8093060e 0x122427684d7015e) (w 0x147c291847908f6 0xec2db81e10962 0x104407f81990ab6 0x11ba12dc2dd04e2)) (q (w 0x11be1ac83c7003a 0x874258c26b0c65 0x16de1c7838d024a 0x3fa2eac46f06ad) (w 0x100c1f8825b028e 0x15ae0f2856a84b7 0x15da2fac06d0be9 0x198e2ad865786fe))) (q (q (w 0x19ae1248383078d 0x13b429183390856 0x135426b847908f6 0x7942bb44d785ba) (w 0xbc12d86628cdb 0x14e40fd836106c6 0x64c2b2425b8536 0x10442fa825b0ce7)) (q (w 0x10aa12dc53905ba 0xd5c33642218442 0x83419c467583c2 0x10ac28f847909da) (w 0x104416e86750706 0x1b42b2420d86c2 0x135c092827b02da 0xb741e0838f0b6e)))) (q (q (q (w 0xd64083846e8b6f 0xfc407d85b706ae 0xc6419a446f84e2 0x19d623c84ed0b6f) (w 0x17541c1842b0a3e 0xbc23780ff028e 0x7ec208836106c6 0x11be10682dd04e2)) (q (w 0x12722eac05704f5 0x17d42b2449d88fe 0x193a33bc41105ba 0x842083c107021a) (w 0x2a086c3390c7a 0x624045863d82de 0x147c21781a30c9f 0xce42a584ed08f2))) (q (q (w 0x9ec124805700ce 0xb7408384d7078e 0x842083c41101f6 0x13bc23d84c70076) (w 0xf1c12483390ab6 0xa5c08380ff028e 0xfc40f886770816 0xb741b08363005e)) (q (w 0x3ec0924107841a 0x131e0de81b70423 0x35c1bf818f0ab6 0x15942bb854b06a6) (w 0xf4c02b806709f2 0x148c13a827b08f6 0xe0c1e0842b09ae 0x83423785f5020e))))))) (q (q (q (q (q (q (w 0xa6c29c836304b6 0x12d2083c2dd0822 0x190408e420d88fe 0xd4e1c1842a84b7) (w 0x4c1e9c22f03d9 0x3a423b835906b6 0x109c09180fe88df 0x9b40b7821907da)) (q (w 0xd6400e800b03da 0x3a422e802f06ae 0x24c02a447786b2 0xb2c05880af00ae) (w 0x158c01d838d043a 0x147c23c848908ba 0x5bc1f6840f0856 0xbc078800b04da))) (q (q (w 0x94408640558706 0x158c022803b0a6e 0x5340a3845d077e 0x7b4009801701fe) (w 0x1541ad81e1045e 0xbc0f8847708de 0x11f40bb40178852 0x6bc036804587a2)) (q (w 0x43616e80558bea 0x4340a6c45d0add 0xd841f88107002e 0xb740fd82710a72) (w 0x15429c40178536 0x128c08e42cb85ba 0x122410780b0877f 0x9ec2fd84d508f2)))) (q (q (q (w 0xb7422e85a103ca 0x11be2668214841f 0xa6c29c8107041d 0x6dc092420f802e) (w 0x64c32781bd837a 0x624073863c88ef 0x11742ac447b831e 0x67c322447d837a)) (q (w 0x11f423d447f87ca 0x11f601780fb0326 0x10ba251c2510a6d 0x135428f8275079e) (w 0xdfc2b144b588f2 0x15c23e845d0b42 0x83c083814d00ce 0x14e414d80170596))) (q (q (w 0x41e09081d6802f 0x1222090c38b06b1 0x5e20a6c4af0a42 0x11e425784d50c4a) (w 0x83e09a818883af 0xf2a0bcc06d02f1 0xe2c336447d88c2 0xb7c1e282490bf6)) (q (w 0x101c2a5810b0cc2 0xbc0368461073a 0xd8c29c81fb01f6 0x15ac2fd44cd87e2) (w 0x92416f80670716 0x42c3308549078a 0x13342308407073a 0x7ec1b1802f07e2))))) (q (q (q (q (w 0x186a1cec0fb0a72 0xe761f8839d08c2 0xd62266c5b10671 0x118420344d78732) (w 0xa5e14b863489df 0x131227cc3f109dd 0x1316336854b00ce 0x188c262803b0ab5)) (q (w 0x6640be843d059e 0xe2c10e841d07da 0x19841e282490722 0xd8c1f881f10806) (w 0xbc07f814703f6 0xd8429c839d09f2 0x13161e88448873b 0xa5c1f8839d0c69))) (q (q (w 0x17ac244429787e2 0x148e16d8274873b 0x11a623584690005 0x5e00b82970af9) (w 0xe7c14bc45d0afd 0x15f414d857303e2 0x11dc07f446b802e 0x152628f862c88ef)) (q (w 0x11aa245c5130915 0x106c227446b88c2 0xfc423586548a27 0x5e1988271002e) (w 0x7fa235c2df0a95 0xbc2b5c6650cd2 0x51c1f8801706c6 0x17d601b80b08adf)))) (q (q (q (w 0x120624084dd0b79 0xd8c017810b0ad5 0x3fc1f88407002e 0x1376230802f0ade) (w 0x5bc14480130015 0x4c40c5811907d6 0xfae177847b01c6 0xfb407382690015)) (q (w 0xfac32582ef0316 0x85c10d8477060a 0x102c23f82ab03fe 0xfc407d819308f6) (w 0x39e01782ef06c2 0xfc4213845d08a9 0x90c10d84dd06c6 0xd6a182c02f03fe))) (q (q (w 0x2c30381eb83d6 0xc141f6826907d7 0xd8c1f8817d0306 0x48c08f84dd06c2) (w 0x8f410b81470296 0xfaa0bec02f03fe 0xbbc0c5830582de 0xfae0ff823d042e)) (q (w 0x2c23bc0f10c0d 0x85c1f6826908ff 0xfac0c081ff047a 0x137408f814702fa) (w 0xfc4017836306c2 0x60422e84268303 0x13741f8817d080e 0xbc0ff821b0246)))))) (q (q (q (q (q (w 0x99403e81c682fb 0xbc0be81fb0556 0x5f6091811f09ba 0xb141f6816f0149) (w 0xa1c150822d043a 0xaac132862b050a 0xbbc1b083f103f6 0x100c33240a5805e)) (q (w 0x60601781ff06c6 0x6240c7816f08fd 0x5fe0bf830487d7 0x9a41438355078d) (w 0x63423b800b01ea 0xd8c1f5818102fe 0x137407382ef06c2 0x5f40a3811f0662))) (q (q (w 0x2940ff823d042e 0xcc407380ff005e 0x5c2b884dd005e 0x5e00b8570814b) (w 0x39e23c851f0855 0x2c20bec1af0859 0x554335417f80d2 0x14740ef8337085a)) (q (w 0xa820c0c4b909d6 0x2ac19a8093060e 0x147c23c848909da 0x152c03282e3085e) (w 0x9942be81af00fa 0x15f203ec2ab005e 0xfc40fd807d0822 0x5e00b84dd0a72)))) (q (q (q (w 0xc440d784810301 0x5c2be84110ae6 0x137429c836303e2 0x1f60f885bc802f) (w 0x147c0bb83d1085d 0xa5a177c479095e 0x179419b4017802e 0x5c2b24297852a)) (q (w 0xa6c2be4017814a 0x7fa00bc4dd002e 0xae420540a58cb2 0xfc415986348537) (w 0x65c2774305802e 0x11f21b0c01707e2 0xd8c1b080ff028e 0xbc18281ff047a))) (q (q (w 0x17cc0ba43058afa 0x74c2244361835e 0x11de0cb829a884f 0x74c22485d70301) (w 0xd8c18c8411035e 0x18120c0c57f060a 0x11fe12e84798626 0x13c427984bf03bd)) (q (w 0x11740c044818672 0x12be0ca840a8303 0xfc4159862f0815 0x194a26ec181002e) (w 0x18bc00b44f18626 0x7c4278451f8302 0x147c14d8567060a 0x13742b483f1002e))))) (q (q (q (q (w 0xa6c2b841818302 0xa6e00b83f10a3e 0x3fc076814707d5 0x63c0c4816f0016) (w 0x19d42a440ed88f6 0x11fc22e82dd0b26 0x3b40d1829b05ba 0x2140ff8217047a)) (q (w 0x7c426e851f0302 0x10a400b8363005e 0x65c2034085860a 0x5c01783f101fe) (w 0xae420240ed810a 0x101415986668303 0x2140768147005e 0x5e1f88363002e))) (q (q (w 0x15fa042c3f10809 0x136426a40ed8342 0x5c23385988343 0x3b6076845d01da) (w 0xf1214dc321084d 0x102a182c3cb0452 0x19c2a543638556 0xfc41a6836a87d7)) (q (w 0xe8c1d28602884f 0x11fe1f8840a88f7 0x62226ac4670819 0x170c28644d987ca) (w 0x10ee1c5843a89bb 0x61a278c3e1089d 0xfa40c5451f87d2 0x11d623a80028a93)))) (q (q (q (w 0x112a2b3c123038d 0x83c0c545698a4e 0x1c00280a6841f 0x130626184c0814f) (w 0xc8414d86390521 0x1044217456b8822 0x179617a82848adf 0x12522f9c34d06c9)) (q (w 0x104422344958986 0xa6e208829a8987 0x188e1fe851103b9 0x18ae2be81b30a95) (w 0x114e22983d908a9 0x5600a813701e9 0xd8a09bc3f30cb1 0x11cc001436387e6))) (q (q (w 0xe238800288ab 0x472238c49f0239 0x132410a411d8942 0x127e267821488e7) (w 0x852250c4d10429 0x13dc1a5421589a6 0xf5e28483d68697 0xf5a249c5290925)) (q (w 0x13cc24643d78a42 0x11c628c8470891b 0x125a239c51908e5 0x146c08e44978a36) (w 0x12662858498823b 0x127a001c5030005 0x13a4273449f8a06 0x115627484548993)))))))) (q (q (q (q (q (q (q (w 0x1242250c4e90941 0x12dc24d4491896e 0x86610c85cc8937 0x5ae0b5816904b5) (w 0x62c107801101e9 0x107c0b181c48023 0xe2c2208439079a 0x5b41c781c684b7)) (q (w 0x15240c7818b06b2 0x9541e144b781d2 0x4ec21e44cf871a 0xff428881da89a3) (w 0x2a273c1d309a7 0x139a043c079010e 0x7dc23644e7835a 0xa56148829504c6))) (q (q (w 0x1682274c1d30afd 0xdec2bb44f386f6 0x140e129834289ef 0xff2284c37b0b3d) (w 0x19c2fd450b8a22 0xe7413d451185be 0x5da1cec0b104f7 0x146630985eb0c4a)) (q (w 0x1142022c0450965 0xc2c20b44b38836 0x146e1868334882f 0xc2c20b85e70669) (w 0xc2c19a452185a2 0x12ca294c2d10617 0xb4428d459f87ee 0x17404a80aa8a37)))) (q (q (q (w 0x175c2dc82768b9b 0xcd427684eb0bd6 0x18b6196821c8c4b 0x121231cc41f0879) (w 0xb5418540038006 0x8c6118843c85ab 0xcdc27a84c10c75 0x16422a430b8632)) (q (w 0xc404c80ae890b 0x18ee01d80ae8063 0x112a20ac415085d 0x18fa31ec13f0286) (w 0x11642cf464188b2 0x191609484308b3f 0x1d220ac1a70829 0x1ac05840038006))) (q (q (w 0x123c28b4075806a 0x12ae23684aa8c97 0x11ba327c3a90795 0x16417446538496) (w 0x127c23684e500ba 0xf9421e405988de 0x106422443e5831a 0x68c0ed4655839a)) (q (w 0xcdc11b84448cb3 0x7340ed4661862a 0x69c0e581da8ccb 0x191609586448ccf) (w 0x18fa334c1cf03b9 0x141c1d3466b875e 0x19de2d880ae8ceb 0x199233cc3a906cd))))) (q (q (q (q (w 0x5642524665834e 0x175c224467b82ae 0x68c2b7467d8972 0x1a0626081da8cff) (w 0x9d233ec67d03b5 0x12f40ed425f84be 0x175c22546838916 0x15a62b481dc8d0b)) (q (w 0xdac1b2814f0249 0x10f41c983e1083e 0x118409b46878882 0x1a2e1d6836c8d13) (w 0xc42e6807508d9 0x1a3620885c68063 0xd9a347c45d026d 0x11741d4844d07c2))) (q (q (w 0x1a4e1f083648d23 0x1a441d48017089a 0x12ec0ed469188ba 0x1a1634284ea8977) (w 0x1a5613282ab0509 0xcda127c24f0671 0x15f234bc0b10b62 0x53c07f469985ba)) (q (w 0xa1a07fc36b06ca 0x9b4005469b80fe 0xcd42f384448d3b 0x1a7e20884448bcf) (w 0x32a32ec3af0cb9 0xbec2e940438086 0x6f40c440cb8722 0x74c2b446a1811a)))) (q (q (q (w 0xfbc31b46a38632 0x1a9611781ee8c6f 0x10c2353c317066d 0x143c1fe46a98706) (w 0x3b607683668d57 0x1ab61f7844306ca 0x1022357c251066d 0x119421c440988c6)) (q (w 0x1ace1c584388d63 0x1ad615082430401 0x9b61f9826d0546 0xd6235bc3750abd) (w 0x101a077c38f01de 0x5c1b346b987e2 0xc4c19b401786ca 0x1af61a683588d77))) (q (q (w 0xd5a35fc45d080d 0x99415146c1869a 0x193632683348d87 0x1b161f8834d002d) (w 0x1b1e04b809d08e9 0xa562378215052a 0x17761c585dd09dd 0x77a364c2f50881)) (q (w 0xff2322c1b10c8a 0xd341f644dd89ba 0xa0c00d82848d97 0x9ee13d80aa8d9b) (w 0x9d2367c06705be 0xadc2f046d18bd6 0x1b4e26e82928bc3 0x1b560c880e9031d)))))) (q (q (q (q (q (w 0x1b5e1fa83a90899 0x143a36cc1af03b5 0xa8a368c3fd0da2 0xd5414446db87f2) (w 0x18a6231862886ab 0xa8236ec5cf0155 0xa4a36fc3f30556 0xad42f246dd8dba)) (q (w 0x135615d84d48dc3 0xa82145c2f30515 0xaac016c29d005a 0x18d2179c3f304ca) (w 0x119c202463587e6 0x3ca371c3f3055e 0x60c1ac439b8736 0x1b841ee84048dcb))) (q (q (w 0x1ba601c80ae8dcf 0x10f2375c0830c21 0xf8c01646ed87c6 0x30c21e46ef87b2) (w 0x1bce28a83fc8de3 0xf0a285c50b03bd 0x5241e446f58752 0x1bde1a6835a8793)) (q (w 0xb3230fc3230c3d 0x114a37cc3250842 0x10e237dc23f0482 0x894114828307c6) (w 0x1bfe23383428dfb 0x5d2218c1af0861 0x17a42254701835e 0x1c160e086008e07)))) (q (q (q (w 0xf12383c0d706b9 0xebc1e547098766 0x1c3618983348e17 0xa82387c2010539) (w 0x1194300471184d6 0xe2c22c84388e27 0xbd414147158836 0xbd422d85d28e2f)) (q (w 0x1c6e044818a8e33 0x1c7607480770315 0xd6a335c32b0cd5 0x94c32e42818502) (w 0x1a7232ec45f042e 0xfe414f82a103fa 0x3a40b681868d3b 0xeb40af83c48e3f))) (q (q (w 0x45a390c4410386 0x1b4a08bc0fb02be 0xfd41b246d384ba 0x1c9615a84048e47) (w 0xd5c09a801d01e5 0x180421c83e106b2 0x179a09ac4610716 0x11d2393c2dd0822)) (q (w 0x12d2394c06100e2 0x9ac30f472b85ba 0x66c092426b85d6 0x4ee21e84390276) (w 0x10ba0b5c16b02ed 0x177c2dc41b5836a 0xc840e984dd0522 0xb8c0d985c689bb))))) (q (q (q (q (w 0x177e34180aa8b8f 0x187e1fe864b0161 0x192e055848d0de5 0x1af226ec09b09b9) (w 0xfd428946838716 0x92419b46f38752 0x1cbe00281ee8e5b 0x1cc620883110889)) (q (w 0x1ab2345c0fb0d15 0xaec20646ad8752 0x1cd61a686ac8e67 0x5d239bc2f90879) (w 0x8fc1a4460b8c16 0x1ce60e981da847f 0x192239dc21f05d1 0x1cf63308235079e))) (q (q (w 0xf3239fc01d03d9 0x1b7a3a0c39104aa 0x116437946df84ca 0x1d0e1fa86be8de7) (w 0x5a348c3f50d21 0x89c37e401787e2 0x177623085dc8dfb 0x86238ec1910e39)) (q (w 0x24136421985da 0xda41ed836c84db 0xdb61f786be86d3 0x166a35fc16f0e39) (w 0x8521bbc37706fa 0x12121bec2d105b6 0xbe4382406380c6 0xf941f18354890b)))) (q (q (q (w 0x70417f843d0882 0x743524355811a 0xf9422083e30512 0xbfc04681c10c1a) (w 0x1ade1c086b68e0b 0x2ea30bc61702f5 0x5407a80c9000e 0x1074178860c802b)) (q (w 0x32611784408177 0xd64117c22d0e7d 0xe2c2ee83570c1b 0x2ac2e785b48e3b) (w 0x12ae255815c8b9f 0x6fe1c981bf0881 0xa4a3a2c0970521 0x88413a474783ea))) (q (q (w 0x8862e285eb05ca 0x164a3a4c1ef0511 0xda22c9c3190626 0x8fc1a2474b876e) (w 0x1d3622b863e847f 0x10ba38bc2a90e2d 0xc74148474f8362 0x5a42df431d8136)) (q (w 0x1d4e1f382888ea3 0xcd23aac09b015d 0x180a10fc337043e 0xab42c747578496) (w 0xae429e47598a86 0x14ea29ec7590556 0x196a2c0c5810566 0x1d660e98319098a))))))) (q (q (q (q (q (q (w 0x1d6e2bb836f0af1 0x11d224fc49f09c9 0x17c06680cf004a 0x33a02fc06f017e) (w 0x1ca405b80cd004a 0x138c02f873b00c2 0x8dc10a84730922 0x124c19a8337043e)) (q (w 0x76c25f85ef0972 0x106420b85b30896 0x1d640e983190892 0xfec29e8580804b) (w 0x94340853080bf 0x4bc1e3402583a6 0xfbc2bf406f8272 0xfbc3a640bf880e))) (q (q (w 0x4be2bf857d019b 0xf1e1f783f10b4d 0xf321fdc4750429 0x8b406444198716) (w 0x11ce10883688193 0x712249c09b0b9d 0xdaa271c11f0246 0x13961fc80fd03fa)) (q (w 0x7fa1fdc1e307f5 0x99438b40298052 0xbd413286cc8b03 0x6940d584a68b9f) (w 0x175c2dc85ae8d03 0x118420647178b86 0x183e0aa860e8e77 0x142a0c3c3df030d)))) (q (q (q (w 0x1044216474d835e 0x1d762e187468eb3 0x9e228cc06d0a31 0x5a40ba475f83ca) (w 0xc541d184448ec3 0x79416b825e8ec7 0x1d9623884fa84bf 0x12960e881cd0949)) (q (w 0x180a110c25d0441 0xb841274237846e 0xa3c11c869e849f 0xfd431f4239863e) (w 0xe1c216431f8752 0x10fc2078444870f 0x121623284848d3f 0x3760d580dd02f5))) (q (q (w 0x5ea1c3c1b1070d 0x1c8a3b3c0d90356 0xd2a3b4c3a9069a 0xb5c237434b8942) (w 0xe2c1ae476b85ca 0x1d860d487608edb 0xefe0e581cf077d 0x19e61fa834d0cf1)) (q (w 0x19ba3b7c3e106ad 0xe3c1ac47718bd6 0xe3c1ae477381ca 0x1b429c477581ca) (w 0xf440ba47778aca 0xa4a3bdc42f0ef3 0x3a437b477d83ee 0x1e0604d80aa8eff))))) (q (q (q (q (w 0x1e0e0af81630249 0x14e204fc09f0ef9 0x49c0ef477d87d6 0x1b1c11a82148f0b) (w 0x1ac19b8529043e 0x79c1fd45298622 0x174035847483cf 0x1194129834680bb)) (q (w 0x1acc1c5876e80d7 0x16d4294828e87f7 0x138612e84e10bde 0x1cda294c09b0ad5) (w 0x39426b456b88c6 0x1cde1d683668b6b 0x1aca3b7c03f0015 0xe64092478788ca))) (q (q (w 0x147c26b81248f13 0x4640a381b90e3e 0x1043b744d7822a 0x1dbe1e983588e3f) (w 0x1e2e04081bd031d 0xd622f6c5ed0cdd 0x10ce0c785490866 0x136226bc0e909ad)) (q (w 0x19c2a886290382 0x6c1e944d980ae 0x62c00dc35b06b2 0x186a1e9c3db07be) (w 0x16ca337c3ef08ae 0x5b42fe45b383a2 0x17f60de8189031e 0x186a3aec75d090d)))) (q (q (q (w 0x135a3c6c0e907a6 0xc0a35fc6bf0e3e 0x64c3c643038586 0x49410887368e3f) (w 0x1e3e1f0841f0f1b 0x4022e8c5d102ed 0x1d941c44791828e 0x1e4e23683be8ecb)) (q (w 0x1da23cac19709a9 0x1d1c149857903e2 0x121c28c85c30cda 0x97404d80ab0912) (w 0x1d0c2bf429380da 0xbdc10e45198af2 0xf84090479785d6 0x124a3cdc7870f33))) (q (q (w 0x95410e43218642 0x10743cec2530927 0x165a12dc78704b6 0x65c35c840d0576) (w 0x1a2c0e186868f3f 0x15e418f857e8d0f 0xa4c0d185e2863f 0x10142bf85750676)) (q (w 0x10f2149c3c7063e 0x1ae42bc431f8386 0xcce2f683328677 0x10f22f6c20d02f5) (w 0xac1b547a1883a 0xdae1db83668057 0xdaa0a6c14d02f5 0xdae1fa81250422)))))) (q (q (q (q (q (w 0x4921dbc3910799 0x58423e43938726 0x1e8e0a383c482c3 0x15e23d2c3910439) (w 0xecc1e1437386e6 0x53e0a787a28f4f 0x1b02262c5270989 0x1cfa306c34d0c1a)) (q (w 0xf841ab83590192 0x1e8e1c584610876 0x18343d4c3790af1 0x195c138838b026a) (w 0x168a306c57b0ab6 0x107c3c447ab86f2 0xe5c18084388f13 0xaec06a83488603))) (q (q (w 0x10f43c484408f5b 0x66c0e247898386 0x1e2617c87888f5f 0x173a262c4c50cb5) (w 0x116c33545cf8552 0x19ae23287408cb7 0x1afa18ec2610639 0xd5438246bf8322)) (q (w 0x70404085fe86ab 0x13bc1ed871c8bff 0x15dc0d0875e8e0b 0x60c35e41a18076) (w 0x13e40d0838b0f46 0x68612e87a904e2 0x18c413887050cad 0x1cca0d0c1a102e6)))) (q (q (q (w 0xde42a0471d832a 0x18340d0855a8e83 0x2fe23080be8343 0x10f4220841f0725) (w 0xecc1e543938386 0xa4e1b882928ebf 0x15dc32d87970e29 0x101415e83310526)) (q (w 0x15942bf83ef08ae 0xa4e054828d04e2 0x2fc3d8c1970a71 0x2c205fc1a10526) (w 0x118c15e42938072 0x1ed60af83cc8f67 0xcea3dbc7050aed 0x1eda3dcc37108c2))) (q (q (w 0xc843d887b904e2 0x1cee15e873a8643 0x2fa399c1970e65 0x13ba05fc1a10642) (w 0x1eca190c371078e 0xf4c219840b0166 0x64c26b80e90e3e 0xc8619085a08167)) (q (w 0x64c05987b90aed 0xa3413881a1017e 0xeb40dc40bf8af6 0x7b412a80c90786) (w 0xd3435e835701e2 0x17e20d0c38b08ca 0x13140ed42318462 0x156c1b985768787))))) (q (q (q (q (w 0x9c423087a3010a 0xaf429c83eb0382 0x2fc306828d04e2 0xfae1bc85a686e7) (w 0x10ce0ca84f90f51 0x10cc2af83710ab9 0x9c40ca870509f2 0x4121b9c3730c1a)) (q (w 0xdcc2bd41058cf6 0x15441b8855286e7 0x13b43b8859a8867 0x974302833503ea) (w 0x52e0a58678898b 0x5226bc4d90a7d 0x11041f2841f0272 0xbe431481c10176))) (q (q (w 0xdcc306877d08c6 0x3d200ac0bf00ae 0x62c10780b5014e 0xaec20483df0022) (w 0x15c1468015032a 0x463068373017e 0xdcc05f84850ef9 0x118c38e80110c1a)) (q (w 0x1582008c60d06e6 0x56008859d06fe 0xdcc13881a10f55 0x183400880150ac2) (w 0x5623080848023 0x1eda053c777017d 0x65c138833b06e2 0x29e23080a70022)))) (q (q (q (w 0x64c14682710e75 0x131205ac011014e 0x2ee188843305be 0x2ec3cf83710b29) (w 0x118427c84ef0bfe 0x9c414680b30326 0xa3433780b30642 0x44053819304e2)) (q (w 0x19c2a940b3816a 0xdc426b40678a82 0x186c1ec862900ce 0x9c438f80bf0e66) (w 0x64c05984630d72 0x462bd8011014e 0xddc2ae836f0abd 0xe041bd855c80cf))) (q (q (w 0x10fc16786d0814f 0xf6439b40b38716 0x2ee1c0855a816b 0xe541b540bf8022) (w 0x13dc00840f58f06 0xb3c38a857e8273 0xff428785eb04ea 0xd5c0f0801104ba)) (q (w 0x65609c838b069a 0x170c32482090d75 0x15d428a85ef0a1a 0x440ca825d07fa) (w 0xe2c17c8720832b 0xbdc0f641a188ca 0x65423281a104b6 0xd3435e835701d6))))))))) (q (q (q (q (q (q (q (q (w 0x4e41c580bf04e2 0x6861ba85a6832b 0x15e2107c1d30895 0x654008825b86ea) (w 0x9d61bd8594832b 0x170c05882070c91 0x187428b850d091e 0x1872103c25d07fa)) (q (w 0x78405981c10efa 0x3a4090876d07c2 0x4412e81390d7e 0x492008c195017e) (w 0x14fa059c1b90c72 0xa423940bf86f6 0x45e09183ad022e 0xf0a09cc1ad0049))) (q (q (w 0x1984280419583a6 0x14c410f85b9088a 0x82c19b42f789ea 0xbde1e782f68417) (w 0x13e2190c4650e49 0xdae2bd833b8332 0x3740bd80df02d5 0xbb417d821c81bb)) (q (w 0xdbe1d683ca85f7 0x174a1b9c09b0c95 0xdaa1bbc41b09a2 0x16621b5c53906e6) (w 0xbda1cac46508b2 0xa46188829104c2 0x4ea0a4c1490249 0x4bc25983b505f6)))) (q (q (q (w 0x15fc20d83f10852 0xbde09d86f2825f 0x106c1838335059e 0x1d2a097c57f025e) (w 0x15fc09780fb00fa 0x123c2e184f50522 0xd7c04d80ab090e 0x15d423080110ae2)) (q (w 0xc8203ec36b0af6 0x1f42bd857107e2 0x3ac0f5407d8022 0x9641b7412f869a) (w 0x966232839302ca 0x1f2148c22503dd 0x5a40bb407d86e6 0x1f603e853885f7))) (q (q (w 0x5ee0d5878502f5 0x152a18fc2ff063d 0xdce07d836b8726 0x8721f2c7830cd5) (w 0x13742bd440983d2 0xcc0fb85ba8867 0xbfc2a541f7813a 0x7bc00280a4887f)) (q (w 0xe2c23e8753047a 0x2960af87370722 0xe4c3908687075a 0x10fc23083730a96) (w 0x1f403283f100ae 0x7be00885710866 0x7be0f7833b0865 0x1c8434380fb0149))))) (q (q (q (q (w 0xbfc1c983ad07e2 0x1592052c19908c2 0xc9410e41ef83de 0x1c6436b865b0722) (w 0x153c19dc41b07ea 0x14da1b9c3950ab2 0xec01c856304b2 0x145c247875484b3)) (q (w 0x16ac1fe82ff04b2 0x7bc03e806506e6 0x15d40f783950676 0x1620f7c0110ae2) (w 0xcdc10f8023046a 0x16f418e870d015e 0x8e14685930136 0x152c17f86590879))) (q (q (w 0x106c22c86f30392 0x123c2e185ef0046 0x145c28685150982 0x1a4032842907fa) (w 0x15c42bd81ef00fa 0x29427c40238022 0x1f403280570a96 0x159400885710046)) (q (w 0x1660ce81c48047 0x1ca03ec3d90d25 0x194a039c4690906 0x29610f833705aa) (w 0x152a011c0230a71 0x86424941c589ce 0xadc17a8349047e 0x3540e241ef88ca)))) (q (q (q (w 0x15ec011857f03de 0x8d62538674838b 0x7162b281c50ae9 0x5212cc19708fd) (w 0x71601181c50572 0x174216ac0110ae2 0x122424386130b86 0x47c083431d8156)) (q (w 0x1b343528282820f 0x19418e433b8872 0xe561ea864886e7 0x2c2219c3e10875) (w 0x6b4032814d829a 0x10fe12885328877 0xe2c2ee827f06ad 0xf74200833a88d3))) (q (q (w 0x1074204433b87b2 0x1aca1fdc6b307f6 0xeac13f8409083a 0x541c586c50d82) (w 0x100619286d684ff 0x492239c03b0ea9 0x107c2da87830e12 0x1b2223ec38b07c2)) (q (w 0x106c17b44838f4a 0x120c27184f30eb6 0xadc0f7821901aa 0x1d2205fc0bf05ea) (w 0x1be405c800700fe 0xd54065821d04ce 0xbd40df80b30246 0x1cbc144400789e6)))))) (q (q (q (q (q (w 0x1ebc12380c50406 0x114c035813b02a2 0xddc19583dd07ea 0x106c2f1865b075e) (w 0x13cc129821705ea 0x57c3af4151851a 0x5440df82530166 0x11f41fd415185ea)) (q (w 0x1784375805883df 0xbd42f182670df2 0x17843d74059856e 0x35412086fb0b96) (w 0xcac15b823f0686 0x80e025809081ab 0x1b9206dc0db0875 0x1774300813507c2))) (q (q (w 0xc8209ac38b0d66 0xad4373421987b2 0xbd410c843c848f 0xa260df80b28433) (w 0x8520b0c3b102c1 0x77215bc24d0496 0xba20abc1d102ae 0xd436342f7893e)) (q (w 0xd601a817e8643 0x175c2e1873d066d 0x14542f7850d06ef 0xe9a1eec31107fa) (w 0x16e40a2c445028a 0xe9e2508505079e 0xe9a0eac1d50895 0x16c23a43a784c2)))) (q (q (q (w 0x1c543ad43fb80d2 0x17bc1af8335059e 0x10ee18983fd0a2a 0x5542f7872d0795) (w 0xc1c1fe86230a2a 0xea437986d70392 0x112e20d84590af2 0x11f6114822506ad)) (q (w 0xa3a21dc43b0895 0xcdc10f8209074e 0x17bc2bf831107ba 0x143428a85c30bae) (w 0xa3e1ba843b07fa 0xdbe144815f06dd 0x2fe2328151017d 0x2fc2328151000d))) (q (q (w 0x2fe1318744800f 0x54617a81ef0f0d 0x116c06a80590439 0xe641cb82f50bc6) (w 0x11940a840598e32 0xa3c2cb86b70eb6 0xa3c13a40d586ea 0x2a4221800682a3)) (q (w 0x8c14782d502a2 0x17d422a400781aa 0x48c144406380c6 0xa40c181128247) (w 0xeb41298369022e 0x10f4144836f0f06 0xbd40df81230422 0x1cdc059402988ca))))) (q (q (q (q (w 0x84401483d907c2 0x119417a81bf0246 0xa400380a68053 0x29c0a880d5051a) (w 0xa61478574800f 0xa3c01180590389 0x2d202cc00701aa 0xd343c3838b029e)) (q (w 0x1c06a81b908ca 0x1c4c014805905ea 0x1e003802905ea 0xa628785c502f9) (w 0x5f202cc3ab0be5 0x118413f40b38bb2 0x1dac16c8072816b 0x2e2039c46d08de))) (q (q (w 0x30e028819d0186 0xdc42c540d5887a 0x543c386350b1a 0x802091c41d05d6) (w 0x30c05c829f0012 0x13da05cc43d033a 0x30e175841d0f0e 0x9aa0a7c37b0b15)) (q (w 0xbac20e83450de2 0xfe406a871082a3 0xd1420e821b0172 0x2e60a8826b05d6) (w 0x4405c81230b1d 0x67402640b98186 0x107413385e5059a 0x107421e857105d6)))) (q (q (q (w 0x13605c82eb068a 0x13205cc23d0439 0xec33b40c38646 0xed40fd872281ab) (w 0x5461f885f28247 0xbe3b4802f0cf1 0x3c6078854903d5 0x15c20cec2d30429)) (q (w 0x920dfc5730022 0xde42c141c5835e 0x170c152874683df 0x2ac24484870c26) (w 0x6bc305421180ca 0x32406283488437 0xfcc157829c8193 0x9ae16b842e84c7))) (q (q (w 0x1c8a13ac2ab050d 0xf84210842301ea 0x3d622f86d70752 0x1dea026c45b0099) (w 0x12ba13fc6130b8a 0xf431342898566 0x9341708338807b 0x1660fd8058851f)) (q (w 0xa5a14fc1af0299 0x9d2166c30f0496 0x66132801d0032 0xa8c16182430811) (w 0x9d61fc82650d3a 0xfe41b282450539 0xae01580fe848b 0x4b6096812b0a15))))))) (q (q (q (q (q (q (w 0x1bfa134c2690d35 0x20c2ac429d84a6 0xf1c07681508547 0x117c32740ed869a) (w 0x180c33d866882a3 0x146c126824b0942 0x13d420a86450672 0x123424785c5097e)) (q (w 0xe22161c2dd0912 0x97c209842b0e9e 0xb74126824b08de 0x97e2e285eb09fa) (w 0x130432283bf03b9 0x19ec12f833909ea 0x77616e85c5082a 0x13b419c851b056d))) (q (q (w 0x26422a847503ba 0xc42e680750c76 0x1a32018c2dd0586 0x35419b40758622) (w 0x7760f4828a81ab 0x101420382b30331 0x95e12b83b683d3 0x94612884cd0525)) (q (w 0x24212cc2b304b1 0x13c400b4091800a 0xb241f6425f87de 0x13e025804f0542) (w 0xb1413a805307d9 0x9940278285050e 0x162027c34d07f2 0xe34360405387f2)))) (q (q (q (w 0x7ec12240598812 0xdc019846c848b 0x1da401781fe84eb 0x8f42e585c0805f) (w 0x7e430142418482 0x83e18c820e83f3 0xebc19783f70c81 0x78e0f18522850f)) (q (w 0x1b6a0a2c1450891 0xc34301428b83fa 0x1b7c025800a8527 0x24048404b85e6) (w 0x24622c80ca8013 0x114409d81530c7d 0x12c34a40cb8836 0x12e13282ab0d9a))) (q (q (w 0x32a09dc24b0d4d 0x14f4142415388b2 0xb0e1a685b4856f 0x522162c31106ed) (w 0x181a098c19b0262 0x1a2c08b8217047a 0x5c1f486a102be 0x45e1f8819306c6)) (q (w 0x52604a80990f25 0x26604a809908d9 0x66e0e781cb08e1 0xd5a11ec26f0c65) (w 0xe6c37b426f8812 0xb261a6840904de 0x50c11d82c10995 0x13040ec8449088e))))) (q (q (q (q (w 0x88c28685d70a2e 0x6bc2b7841102fa 0x1a0a11dc50f0b8a 0x8be1c586c1045e) (w 0x1b5425b84c706cd 0xd34074801b07a6 0xb4c3ab41918322 0xb0610f8335066e)) (q (w 0x6c40ec812b0859 0x76630b82788257 0x3b2144c3f30511 0x117404240ed86be) (w 0x136192804c85ab 0x862123c463048d 0x23c078421988c6 0x3c61978240811f))) (q (q (w 0xcea120c3d90f1d 0x7cc16642d987fe 0xb361ba85a483e7 0x10c413f83830e0d) (w 0x6bc2e281e104e6 0x117c210840084e7 0xbae25a850e84ff 0xff428685d70535)) (q (w 0x197c0a3836685e7 0x4ca0a3c3f507c2 0x117c1d4827f0f3a 0x4c0808112861b) (w 0xf3412a81ed000a 0x58c1c7877501ca 0x47c18686b70eb6 0xbc27b400588be)))) (q (q (q (w 0x44e146832b04b6 0x114c053814b0cbd 0x117c1d480f50dae 0x9c4002811304b6) (w 0x29e1a583d6800b 0xd343bf80e90edd 0x51418d821481eb 0x6d41c441138a0e)) (q (w 0x1ca403984ff0ca2 0x186208807100c2 0x13cc00882f30a11 0x1240f34071800a) (w 0x81416b86d3014e 0x17ac12e861d04ee 0x27a024c37b0442 0xff428685c304ba))) (q (q (w 0x1044024850e80e7 0x14342eb85c30472 0x44a024c25d07fa 0x8e41af804900ba) (w 0x97428685d70b86 0xff428784110442 0x176002857f00e6 0xd6400983bb0231)) (q (w 0x1dfc07480f50322 0x142bf4013869a 0x159417e8012813f 0x12403080bb0a72) (w 0xd3c1af801104e2 0x170c11c83810b8a 0x88412e850d0bae 0x27c1fe850f0822)))))) (q (q (q (q (q (w 0x15f4038805d00e6 0xbcc16640138022 0x4c00281a10022 0x4e08f8566800b) (w 0x12614d85270e71 0xb61fb83290059 0x17600880070b05 0x1b840d180570329)) (q (w 0x134163843d0b4e 0xd1410e8307083a 0x15b415a82f9047e 0x1742d1846306aa) (w 0x1362c680110b06 0x13412380c50431 0x168c15a84630dfa 0x1634008858300ba))) (q (q (w 0x15ac1ec8724809b 0x118c0268349018a 0x1742d182b505f2 0x91c2c680110b06) (w 0x4402e85830b46 0x1bf4064404d8b1a 0x12c34a8327043a 0x118c06182f90b02)) (q (w 0x98a025c04d055e 0x87419383430172 0x15ac22083e30722 0x30c17c80c500c3) (w 0x1c6231804d055e 0x1c41a4823f0925 0xabc23180c305f2 0x1441364071809a)))) (q (q (q (w 0xabc19f80c1018e 0x1bbc100826280a3 0x8ac21c83e300a2 0x118c06182f90452) (w 0x169a028c217055e 0xc1c194806d032a 0xbe43d683430a82 0x68c0268463055e)) (q (w 0x12c2c181c10ada 0x874193829c8097 0x30c17c804b00a2 0x1c402682af08c6) (w 0x118c15780c300c2 0x1c3a025c04d05f2 0xf8c1ec82170dde 0x1860e9867c80a3))) (q (q (w 0x14418386150346 0x134207841b0b4e 0x6ec1f2806680a3 0x12c2d183010c2a) (w 0xc9c281405180a2 0x30c0288067843a 0x136232804d05f2 0xbe412a806b0439)) (q (w 0x10743c3875a80a3 0x168c232834700a2 0x1ed2028c2f90096 0x1d6c35b87890716) (w 0x134232834100d7 0x1aa038c04b0b46 0x11940388051067a 0x12e02585a3009a))))) (q (q (q (q (w 0x3fa026c1af09a5 0xea412f405183fe 0xc84058406b88ba 0xc442d940718156) (w 0x74c18c864c80e7 0x1ca053c411013f 0xb12055c1570a4e 0x2e625c84bf0bde)) (q (w 0x2ee0d982e30901 0x181427683cf0c85 0x3dc08240c18e1a 0x1c40558665001e) (w 0x1812000c0010936 0xcda038c30904c2 0xb4c26540ab8496 0x31e0138100818b))) (q (q (w 0xd3421287730f19 0xcdc09482368193 0x18f420b8655043e 0x175c2f78739041e) (w 0x145c28685150982 0x3ba07ac1d30c46 0xa040c740f7869a 0xb7c2c340ff8a3e)) (q (w 0x41623286208203 0xa2a089c10d0ac9 0xea407640a38146 0xb74171854c81db) (w 0x17602e858c8253 0x15ca0a2c34d0ee5 0x7f42eb814b8e62 0x5c40ba800b095a)))) (q (q (q (w 0x99c21383ed02ce 0x4bc06b81090192 0xeac2b8835904de 0x5c08683a10772) (w 0x15fc2be8575035e 0x117423084670f1a 0x64c3d88565028a 0x11fc042834d07e2)) (q (w 0x5160e2857e825f 0x1594042857508ba 0x64604284670afa 0x614142826704dd) (w 0x1c9c1ac82cf0ae2 0xe841dc83ab0bce 0x15d42088311002e 0x64422e84670afe))) (q (q (w 0x21423f834d0ae6 0xac14541858afa 0x9a4164402b83fa 0x2c027821d0812) (w 0x4bc132802b048a 0x7aa015c3f1069a 0x661a6802b0032 0x18c2015c0310ab5)) (q (w 0x15fc2ba802b038a 0x642b8845d08ce 0x11fc042857d030a 0x1aca00cc015025e) (w 0x7a41618241045e 0x118405a81bf07e2 0x186c11781348057 0xfc405a802b08c2)))))))) (q (q (q (q (q (q (q (w 0xad415781be8057 0xae00c802b0aea 0x97435685290afd 0xabc2b885390ae6) (w 0xd342ba82b50576 0x13e015857d0032 0x1ae430d81130f61 0x13c015857d07e2)) (q (w 0x964295814a810b 0x4340d785390e56 0xd640f080e90aca 0x1ab42bf83b906ae) (w 0x5c1d0802b0afa 0x15c4042834d009e 0x15940b38700810b 0x35c07480c90d96))) (q (q (w 0xd64137820d04fa 0xeac1dc853106ae 0x15f41f8857f0e62 0x13c00b83a10056) (w 0x2141558573069a 0x6420187430032 0x10440598730816b 0x15f41c186ad0afe)) (q (w 0xe540ba40b38aca 0x14c4296820d09be 0x3b42bf40c98e62 0x109c0f880c901db) (w 0x2cc1ac80d70212 0x1ae430d8565035e 0x2141558573016a 0xac2be801907e2)))) (q (q (q (w 0xd3402780170742 0x15fc0e28564810b 0x13c015857d0e6a 0x14e401885708167) (w 0x15f400c82b30556 0x2142ad804f0056 0x15fc18885e6816b 0x13c00b83a10d5a)) (q (w 0x2d605a8573069a 0x15f405a841101d9 0x410a40b58056 0x2c412580030942) (w 0xeac028801f066e 0x127426f85ef017e 0x14b429784c1091e 0x15fc39883110a62))) (q (q (w 0x14e42b9803b0e6a 0xb842b882b90556 0x2d416e82e305a6 0x15f400c83f106be) (w 0x13c00b83a10056 0x5cc042855b069a 0x6943a840018166 0x6611e821c8007)) (q (w 0x14a200fc3d102f9 0x19b413c402b84ba 0x5cc0cc404f8eee 0x216000865680a3) (w 0x5da059c1b1094d 0x834292801f803e 0x2d60d784db0c32 0x6bc05a835103b1))))) (q (q (q (q (w 0x15dc2b28777009e 0x122027c66d04ba 0x13c2be40b5835e 0x1b8c2b88573037e) (w 0x15d423387250152 0x156a027c00107e2 0x13c30d80bf86fe 0x15d423380010aee)) (q (w 0x1e5405f404f87e2 0x15d42bb804f0a72 0xc44199404f8002 0xb540a240bf84ba) (w 0xe7a064c5730556 0xa242b980bf0412 0x15c416e81c50aca 0x14e43d8851908ee))) (q (q (w 0x15dc02783f106be 0x2fe042855b0002 0x73406e85f70581 0x3760d783c303a2) (w 0x85425280b90db1 0x1a402d847508aa 0x7dc208838501ba 0x6bc03a82d30622)) (q (w 0x1cc433084ca8173 0x147429285d70bde 0xb4c05c811b070e 0x15cc1888075070a) (w 0x6bc086857106c6 0xe1406240dd8822 0x1cc403982c5066a 0x14742eb84110622)))) (q (q (q (w 0x16da039c5250bde 0x15cc1b1857105ba 0x146429285ef00e6 0xf421f85fa818b) (w 0xda40c483bd00ae 0x3f427281fd07d2 0x18ac045807b0016 0xb740f2842f0346)) (q (w 0x104421483630ae2 0x146406e85650c36 0x156c05f80c507e2 0x13c0008577010a) (w 0xeb408b403d86be 0x152c04685fd023e 0x15cc15e83110b8e 0x3742b2847f007a))) (q (q (w 0xcc41af85190822 0x156c00085770852 0x13c05f80a9010a 0x2e40398386807b) (w 0xcdc12486f480e7 0x12ec25f83830bde 0x1ac18381c90db2 0x1cc2bf869108ba)) (q (w 0x2fc000857706be 0x64c2b281af009e 0x1ce042855b007a 0x170c2f780ab0529) (w 0x12e425f82e101be 0x72436c85f106c2 0x15fc348806b060e 0x1cc1e884110826)))))) (q (q (q (q (q (w 0x13c05f80010aee 0xf40c98565035e 0x152a035c0850ab6 0x1ac06440738b8e) (w 0x64c2b2810d0ae2 0x2142ad80bf007a 0x64c011403d809e 0xa340df86630572)) (q (w 0x541f884ef0002 0x1892035c03d0afa 0x13a418c80250c12 0x21620e857f00f7) (w 0x1594042832d0d21 0x195c2ad81930eee 0x13bc000804f08c2 0xaac2b882b307e2))) (q (q (w 0x15f400a806b0ae6 0x42c1824085807a 0xcbc14c8369043a 0x156c27786910752) (w 0x1ac23085730cae 0x13c01e857d002a 0x22e04283f10002 0x14cc21c82cf04a1)) (q (w 0x2ae0b181650482 0x14cc12480390d2d 0xe440558257079a 0xeac03e807a8073) (w 0xc1c14c8039043a 0xb3c1b540398afe 0xa9c049827b0d9e 0x7ec00b868b07ce)))) (q (q (q (w 0x22c01c81e50756 0x64c2b28777010a 0x42bb86570ab6 0xaac2b882b30a72) (w 0x13bc00a806b0ae6 0xf42be846107e2 0x14441b54017809e 0xc141248227075a)) (q (w 0x8741c880ab079a 0x64c3bb8085002e 0x14e40f286570ab6 0x15cc15582b30ae2) (w 0x1184277801500d6 0xfc42bb803d0afa 0x1592000c04f0002 0x115c06540158512))) (q (q (w 0xe63428334802f 0x9d200cc1710031 0xa0a01ec0af00b6 0x1a4056404f8812) (w 0xc6407a406b806e 0x54c048862c80f7 0x159203ec3f7050e 0x9540824085811a)) (q (w 0xec41e4844e8117 0x1c61698070811b 0x7e2049c27502fd 0x77c1ea8169027e) (w 0x5dc0bd82d30db2 0x184c17785c3097e 0x6bc2448487091a 0x20604085648157))))) (q (q (q (q (w 0xbba022c1af0089 0x2ae24480ab05c2 0x78a056c16f0ac9 0x1940bd40b98bd6) (w 0x5f40938778817f 0x3160d5812d03be 0x1592064c0e30ac9 0x2242b240dd8316)) (q (w 0x37e0c685648113 0x1592071c18f0ac9 0x1fc2b2407780ee 0x3b60b6856480ff) (w 0x159207ac1b70ac9 0x5cc07940e981d2 0x3f60c1856481e7 0x1592082c1c10ac9))) (q (q (w 0x6e42b24109837a 0x44e28f8564821b 0x159208bc5490ac9 0x61c2b2411f8e36) (w 0x4b63c58564824f 0x1eba097c3d30ac9 0x23c2b2413582e6 0x8e0b98022811f)) (q (w 0x15920a2c1730405 0x5cc00440ef81de 0x3fe07f85648013 0x5e207bc0f70ac9) (w 0x160a0a5c27907aa 0xd720b3c5850002 0x5b61c683cd044a 0x5be20282d90819)))) (q (q (q (w 0x5c60b380110b19 0x5ce21180ed07d9 0x5d607680f501bd 0x13e1548265009d) (w 0x171a059c1a70165 0x171400f4179879e 0xcb4226401f8c26 0x15f20c1c3f70842)) (q (w 0xf7c06e40118022 0x5f41118388830b 0xf120bec1af085e 0x1caa098c5130262) (w 0xb7402281af04e6 0x1ee03d83fc808b 0xd720c3c09b0ae5 0x4320c4c5c50d52))) (q (q (w 0x8720c5c4350f4e 0xfbc00b418d80b2 0x68c2df8104802f 0x63e222869f07a2) (w 0x9fc22f84cf0439 0x11435541918752 0x78406b814a808b 0x52e036835706b2)) (q (w 0x59a0c9c5d501bd 0x104c135419586f2 0xb0409d82928333 0x6c634c85708343) (w 0x40609481010aad 0x143a094c46b0ae1 0x1b441fe83cf01ce 0x16002857281cf))))))) (q (q (q (q (q (q (w 0x1c120dac5750ae2 0x5ba07ec7a301fa 0xbac1fe416f8d66 0x46608c855a836f) (w 0x372074c0e90ab5 0x156a03bc077015a 0x4542ad403f807e 0x113c3078304822b)) (q (w 0x7340ac84a68373 0x55c34081db03be 0x2fc09f816a82af 0x84260820d03b6) (w 0x187c325850b0a2e 0x8603281ad07fa 0x6fa05fc41b0461 0x5c20acc573000e))) (q (q (w 0xe7c008416b80ba 0x16610b805882e3 0x138200fc1af003d 0x116409841bb8622) (w 0x62e21b818a8263 0x10340cbc1970ab5 0x58e0b1855a837b 0x156a064c0c90ab5)) (q (w 0x57c2ad416582ca 0x42e085855a82bf 0x156a020c0410ab5 0x3ec2ad40f981f2) (w 0x396072855a81f7 0x156a075c0eb0ab5 0x19cc2ad410f821e 0x446088855a8383)))) (q (q (q (w 0x142079c10301e5 0x6bc05540518206 0x40e074835a8157 0xfcc15981970815) (w 0xff41e880288393 0x65c26a40298436 0x145c00685ec832f 0x6b41fe80210c3e)) (q (w 0x57c092400d80ca 0x1c0b5402182c6 0x382011c28d0046 0x1d84007c177001e) (w 0x125c08e81a902d2 0x58e0e9823a823b 0x7aa0b4c6b50d85 0x102a075c34d01d6))) (q (q (w 0x9940b4416b8382 0x4643c8811482d3 0x5de0d482fa822b 0x10e408682270119) (w 0x23620d8391017e 0xfdc19682f10195 0x4940648118817f 0xf2a013c0f9004e)) (q (w 0x1cda064c3af01e2 0x19ac39f40f181f6 0xf8401083570242 0xe2c30086b3033e) (w 0x67e219812081f3 0xfdc194802d0e1d 0x5440998146805b 0x94c38541338752))))) (q (q (q (q (w 0x9e0138110828f 0x396072838f0d79 0x2a0a8c08d0439 0x57c01381190082) (w 0x1dc040812d02ea 0x154a040c0e905fa 0x2fc3d2404b8096 0x5b40a3821c817f)) (q (w 0x7a096c45f01d2 0xa200fc1770eca 0xefc3b2849901c2 0x171410680c50cce) (w 0xff428b84c10a1e 0x574127801f00d2 0x76c09f811d0952 0x31428a85ef0a16))) (q (q (w 0x130428785c5041a 0x7e0d783fd0a2e 0xd640f083e90325 0x7840c4402986ba) (w 0x6cc1fe81b70a1e 0x3860af811880d3 0x15d208ec22f0e29 0x96c08e857d008a)) (q (w 0xb2c2ba404589ee 0x15f408e814e828f 0x124a08ec25b0022 0x1b5c1f081330246) (w 0x48e13f845f0652 0x1612d8045000a 0xd6c1c181e101cd 0x1161a680e906b2)))) (q (q (q (w 0x116404681830439 0x3b406e408d850e 0x3a4078801b024a 0x13da073c34d01ee) (w 0x15d40d88045808a 0xfd41d4808d0afa 0x23608e800504b6 0x96c00282dd0089)) (q (w 0x542022c575011a 0x39a046c45f0cb6 0xfd433c812d0216 0x13040dc40e784fe) (w 0x4cc1fe845f0a2e 0x39c32e821d04aa 0xea413f845f011a 0x114002825b07ea))) (q (q (w 0x34c02140058ae2 0x1160b981248087 0x12046c0ed0961 0x116420c40058702) (w 0x39e0e581a081a7 0x54c085c2ed0439 0x4761fb8091050e 0x76c09f828f01cd)) (q (w 0x834260874d018a 0x17bc28785c50a2e 0x4b60d783fd0a2a 0x15f209fc2330439) (w 0x13da08ec005023a 0xa84050800b01d6 0x9941fb82ad0146 0xdec00f40a1800a)))))) (q (q (q (q (q (w 0x96c08e80a10a72 0x3ec022401f8aea 0x13dc33c834d01ee 0x9941fb825b003e) (w 0x84064401f800a 0xb41d7844d0846 0x7c22f82a90246 0xe04002826507ee)) (q (w 0x13dc02c825a803f 0x7c196832f043a 0x11c05b401f800a 0x15fa016c0d1019e) (w 0xd340a54045803e 0xdf2023c5eb0716 0x180a02cc31502ae 0x176a050c47b03aa))) (q (q (w 0x2de2308287017e 0x6ac30a813f0c05 0x8340bd40bf8346 0x1e8405f40c98982) (w 0xe4c09e81a3034a 0x50424a802c817f 0xe9405085690a62 0xe8c381402d8236)) (q (w 0x15fa050c3150496 0x11f410e40b7816e 0xf341e283e10766 0x2fe05f8024819f) (w 0xb6c2bd8461016e 0x8d205bc2cf05a2 0x4dc2b840d18286 0x2de2bd80b708c2)))) (q (q (q (w 0x155403e81390b55 0x1e4051800a8237 0x46c2c2407984ca 0x2dc167855505be) (w 0x5c19687a48237 0x4a200bc2870bb6 0x240b4411d816e 0x1a5436681c9028a)) (q (w 0xfcc08e82650556 0xb3c05b811b0002 0xf601e85de8013 0xf404a80930131) (w 0x122c2f7813b08de 0x6bc36c84bd097e 0x24e347857e807b 0x7142bd80090362))) (q (q (w 0x522004c0090afa 0xc5c24780d5006a 0x39c30184f50496 0xd601e81cb039e) (w 0xd201ec0530319 0x15c01d829f01b2 0xb4c2bd81950d2a 0xb3c00482dd05c2)) (q (w 0x7141518546806b 0x17c0d886950c6e 0xb74171857b006a 0xd6167828d0852) (w 0x92c264867b0615 0xc2a02fc2f705d2 0x84c126870301a2 0xf42ce409583a6))))) (q (q (q (q (w 0xb3c03e403d86fe 0xf203ec0350b52 0x69404a805f057e 0x16ac18c80250356) (w 0x168c138803500fa 0xde4004403d8012 0x167201ec03d00bf 0x53406d80d70d06)) (q (w 0x1eac03281ad0076 0xd42d48009007a 0x16743098046807b 0x1b4338837f0912) (w 0x16a401e85850b46 0x63a023c009006a 0x1d9c2d5847b00b2 0x12fc38a838b0006))) (q (q (w 0x12342ce86130bae 0x19c41bf8489090e 0x1b416d82d1059e 0x161402382df0aaa) (w 0x2401a85a9007a 0x1b3403c87aa8007 0x1614132853d056e 0x150c00482cf051a)) (q (w 0x56c351403d8006 0x11f403785350742 0x7b407981a30086 0x1b042d5801d004a) (w 0xd3434187150716 0x9c42d4837f0b3a 0xd400482cf00ae 0xb7c2aa80030a86)))) (q (w 0xe841074003807a 0x3cc295847d00de 0x78400e81d703da 0xe2c36080d70b56) (w 0x16741a686830e2a 0x16a400482cf06fe 0xc01e8271006a 0x1c05f0b46))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,9150553400457030246453),(2,17114497145),(3,139102516093015),(4,7932640436982947160104),(6,66524010487833),(7,6247705145133016491029139992936485),(8,8322211925),(9,138551150108828),(10,136903627317300),(11,1148557009912299735),(12,9076816011044274528403),(13,1031448573710205077),(15,17114521721),(16,12483698728),(17,9334737114967692730421),(18,69825498415157),(19,56221839806623085169639464),(20,841870561786871402707760619572),(21,572025877991956505),(22,383859613470572621433385585990679965065244),(23,1148544913942167758),(24,563003285439848473),(26,7932662967625736495157),(28,4685968444013859799102),(31,84121834545192),(32,84121834528808),(34,14429438073),(36,69827377684540),(37,1139537164662259740),(38,68727597416501),(39,69219305198682468769243342),(40,101715026550825),(41,127008962699471),(42,563000536660877337),(46,1139537163924217958),(48,69827176415292),(49,14943123723544997019654),(51,77379554481081215765635276),(52,69217054268010177034362909),(53,1261037034399776773),(56,563003285842878534),(57,702630269534609502),(58,4686035998008136097852),(59,828752501658509364),(61,8523817057),(63,117107988783156),(64,1031410636598706216),(66,117108525670452),(67,117108257235078),(68,117108257234996),(69,1139534415682797773),(70,9076816018191838306356),(71,1031441425005322292),(72,140204712829133),(73,136903627808894),(79,69827176439900),(80,572013784035090494),(81,8523368657784918974599),(82,14611406643272297988125),(83,69827377766492),(85,84931650977870220683026452),(86,12013690932),(89,224858516987950),(90,69827377684533),(92,1878054376632369229),(93,563003285104361501),(95,5192923322691418959403829724545077),(96,37782510954696409709330492),(97,9445872500154771898583),(98,114859760166774358537576493),(99,126455515504777),(100,238047824551956),(101,9445881522749001416924),(102,1148557009912447198),(103,77380513783836690148098223),(105,1148557008570024112),(110,828760198978109492),(111,846774597487591476),(112,828758549710569512),(113,846777896022474804),(114,127008962355240),(116,125905154768936),(117,1040457422299242536),(118,12550823988),(119,125909249400884),(120,1108012517094187048),(122,103916399468596),(123,127008962355252),(124,77380587539285588705968168),(125,127005338427432),(126,9335174023512558182452),(127,69219010019235597269631028),(128,1135023664799686749),(129,1031448572635545640),(130,139100905775156),(131,1564845),(132,103915527053364),(133,1139532216055480524),(134,139100905914420),(135,101716705189928),(136,828759099600830504),(137,1022420481855488052),(138,8486331026406911295528),(139,1022418281489924148),(140,828759099466383400),(143,7859141735599247138868),(144,139103590695076),(147,1112492474402897972),(149,14020966716627682312237),(150,68727597703221),(151,9113723013287768260660),(152,9408979023553500119229),(153,9445881521648483180752),(154,860291444220592181),(156,69825498357789),(163,1008889887804006453),(172,16980295801),(175,11879702568),(176,9408979025200753795217),(177,1697926886896484405),(178,11879456808),(179,116556286443604),(181,1121531561641410600),(183,77380587633874375020314837),(184,572010484829167686),(186,842263300809064500),(188,563003286044172317),(190,114861382656092462492590124),(191,1261037034399662085),(192,1153058410315030681),(194,1112490274037334068),(195,14361501719),(197,9335047911177784369204),(200,1148544913942257870),(203,136904298405928),(204,1711436583985127484),(205,26105864236),(206,15053106167432971141196),(207,1153060608197230756),(216,138552692973661),(218,117661972242528),(221,129661980063560699528552469),(222,1153058408301273128),(223,16980295892),(224,136901613223976),(225,139100905914525),(226,69827377766453),(238,8449622214436684669076),(247,126458064961577),(249,53332153065494),(251,51682885181447),(259,38387859321727312323616788),(261,1585320401457176585),(262,3547445),(264,3800421121490753363990),(266,224306412503116),(269,563016477431971876),(279,1139537714687484116),(285,13909417057456000319541),(301,1884281),(314,218254735982601),(328,125358352932996),(331,3579091736498750930966),(338,1387154318519672857),(358,138553901154425),(382,101715093651496),(385,8265145769249046364316),(398,28412966764657727445843988),(399,9445872513898264248477),(425,1711498158918287452),(438,17114800312),(441,28412966764657727714304022),(457,1153060607593136285),(462,3394583752915957219336),(479,26575626284),(501,139653412798505),(509,1842001386330562566),(516,1031444175731146949),(564,76473745600622576703021240),(569,153937466695705),(572,436899747228958790),(573,38387490413869084560539692),(583,3547417),(584,3350811),(588,3252517),(593,1143993478645817425),(594,222109872152620),(597,121332028120386467543837097988),(608,3547457),(609,1720444885033402430),(618,136904298659993),(628,2080831),(635,1867897),(656,572010485097603134),(674,9297843613625530097688),(704,1139534415213011140),(719,1148557008100319422),(727,1540287703718486098),(728,2892057),(734,1540284404713701401),(737,3383639),(738,3416445),(740,130857387319462),(743,1139534415213011077),(747,3383679),(756,210562987049040),(757,3416405),(759,3514721),(769,3320765255823988736044),(770,3579091739247999860806),(776,9335025395928627650708),(777,3416373),(789,16912711741),(791,136901614051380),(792,136901613223960),(794,139104932790487),(795,17114800344),(803,1711471770639220844),(819,21475860539),(831,1711471770773463132),(833,139103724937380),(836,139104932782293),(839,140204444410069),(850,130307430326404),(855,193520556818449),(856,1139548160517742812),(857,1153060609606852828),(862,129757876101284),(867,1842020078028251140),(875,1153061709118496990),(878,3210102802479491235860),(881,16711950551),(884,153933305790481),(886,1153060607593439420),(898,1139547610292060344),(907,15237582618667923464254),(914,1153058410315129045),(928,126454038077464),(938,153937466564616),(940,1711437685778645052),(941,15436906617),(942,1265568125979082774),(945,14093884496543895789647),(948,140203236565190),(958,85772108210197),(960,153937466564628),(971,139103322218702),(972,139105067114660),(973,1139536614907412644),(977,1139547610292060348),(980,1884201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2643757,get4 s2643757 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2643757 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xb4416f80bf0aa5 0x5c2d3846105b6 0x1a240b38001059e 0xc00080350b4a) (w 0x18d2001c00906f2 0xc2ba40098566 0x1b8c2ba40038dc6 0xe001857a803b)) (q (w 0x119404580c300cd 0x1acc1c580ce806b 0x10e2a2853a807b 0x1d8a01ec41d0079) (w 0x13a023c24b0bd2 0xbd401a8323064e 0x2e430140358552 0x2841e784ed074a))) (q (q (w 0xcd401c81ab034a 0x940e9809f0a42 0x1542c440398632 0x15609c8552809f) (w 0x15e08880c70231 0x15fc02cc1c50af9 0xaac31a857500bf 0x42bc40678dc6)) (q (w 0x68c012857e80df 0x16b203cc0670f46 0x13a01cc5870072 0x1bc03c8039038a) (w 0x14e4371857500ce 0x15e41b885768073 0xe601c804f8002 0x19e2b881470af9)))) (q (q (q (w 0xe00180390af5 0xd7201cc1070269 0x89c11680d3021e 0x70c01c859f0606) (w 0x1e8c1c581310762 0x1a3c19883f3002e 0x1a3c198806706da 0x1441b64017809e)) (q (w 0x742bd8003002e 0x2402f40038af6 0xc1598637003a 0xfec18e40038af6) (w 0x260fb81f3042a 0x1aba00bc1ad06e5 0x16ba00ec6e90b62 0x121c30985c3054a))) (q (q (w 0x129438b40398912 0x29427a84eb0192 0xe4058806304ea 0x25c04e80650622) (w 0x2ac0bf40398422 0x2436383fb006e 0x11c0fb82e1042a 0x6bc208831100ea)) (q (w 0xb8c0bc8604806f 0x94c09986d6809f 0xc5402340518656 0x17e0018572808f) (w 0x1aca031c7990d65 0x57c1b88577007a 0xe42a582ff0726 0x15d42bd80010af2))))) (q (q (q (q (w 0xebc085403980be 0x2441f780cd0196 0x9240b0831e807b 0x7414b854b0a66) (w 0xf4183809b002e 0xe42bf841b03ea 0x42bc85710afa 0x5e02f85750af6)) (q (w 0x2200ec31300bd 0x7406082e1030e 0x5c0d781f500e2 0x17c00185750af2) (w 0x5ba004c57b0002 0x5e39282f507b2 0x15f200ec57b056a 0x15fc00e8039816a))) (q (q (w 0x242b882b50c6e 0x1b72004c57b00be 0x97400181f5030e 0x24000857900da) (w 0x15ea004c57b00be 0x1c401b401d80de 0x119c2be857503ea 0x15ec02f800908c2)) (q (w 0x2422e857f003a 0xde400e40098af6 0x7ba004c009006f 0x11a4206403d8002) (w 0x6f202fc40707b6 0x19600485390572 0x118402c40678af6 0x15c42bf857b00ce)))) (q (q (q (w 0x118417f86ec80b3 0x20c2d281a30c22 0x15415c81c5004a 0x242bd80010a82) (w 0xfac02c857106f2 0x962bd800100b2 0x15ec012845d00c9 0x6042a040558ae2)) (q (w 0x117400085830012 0xde42bd802507de 0x5c2be402580aa 0x15d42bd82b508ce) (w 0x6bc024857e802f 0xc0128573002e 0x942ba82b50c6e 0xf40cb40178af6))) (q (q (w 0x5c2bd80090a76 0x11e200bc0250aea 0xb7412e801d03ea 0x5c00185730022) (w 0x15d40cb85388007 0xdc2bd80090006 0x2602e85a48007 0x462bc86bd0aed)) (q (w 0xa006c00d0005 0x762ba801780f6 0x165a012c0450ae5 0x163201bc00300f6) (w 0x12a01ec5a7003e 0xc1668037001a 0xf3420f8020801b 0xd435282910d62)))))) (q (q (q (q (q (w 0x11942c082f50b9e 0x3e2010c57d0ae6 0x13dc01ac465045e 0x74010857d0006) (w 0x90c3b4400d801a 0x11642c586d7005e 0x762bf801f0836 0x742d6801f0b21)) (q (w 0xc01e800306f6 0x8c2be400d801a 0xc1c08003001a 0xc1fe8163001b) (w 0x740128002803b 0xc4c10580ae803b 0x12aa010c09b0b7a 0x77c062805b039e))) (q (q (w 0x1ac374803303b6 0x6bc04d87550f02 0x83424784c1001a 0xff428785c50a2e) (w 0xc1c08003003a 0x760ac857c801b 0x14e400183750019 0x8e170819c801b)) (q (w 0x62017c4f70005 0x28c043800b03ba 0x3ac0728265024a 0xd3407880530562) (w 0x13a411d401987f2 0x94001801f07fa 0x15f200fc5730006 0x15d40068019006a)))) (q (q (q (w 0x15e40178573003e 0xc0038038801b 0x3414681b5001a 0x1440c840078006) (w 0xbc2bf801988be 0x1d6c003c0070aea 0x3c10d401f8006 0x126427d817d07a2)) (q (w 0x13406283bf0336 0x13041a78009035e 0x143c2e28517041a 0x1c146801f07fa) (w 0x92003c003001a 0xd7c0038003002e 0xa34096801c801b 0xc006835f000e))) (q (q (w 0xc1c0800304b6 0x1024092808d0007 0x3dc02980f10206 0x1e00183f9069a) (w 0x1a004c3750011 0x362c882cd0702 0x36006828d0039 0x22003c00704b5)) (q (w 0x3400380e90d06 0x5aa003c3810006 0x3a43cd40098006 0x1c2bd400d8006) (w 0x704230805e800f 0x3e2be80070006 0x3c00bc0010f51 0x7042034007800e))))) (q (q (q (q (w 0x3bc0e3400f8006 0x38c07680030102 0x37200ec11f022e 0x7e00180ad00fe) (w 0x10a404482fd0039 0x14e400180e9000e 0x1ec2ba401d8702 0x170c010402f804a)) (q (w 0x123c28a85ef0a1a 0xbc2ba83fd0a2e 0x172406f401d803a 0x1d6407d83ad0346) (w 0x440728383024a 0x5d4003834f0af2 0x18ac00180e9010a 0x641c1857f0eb2))) (q (q (w 0x17141ba825b0022 0xd3c07483fd0a1e 0xc00e80070852 0xc6403040118702) (w 0x124401680b28033 0xb841698023034e 0xc640e9809f0032 0x442bd401d8822)) (q (w 0x7605e801c8023 0x11c00e862b0031 0x421485790aea 0x1b8c00384110022) (w 0x24c00840198022 0xf0402b40198032 0x6141ac80850026 0x24093840d07b6)))) (q (q (q (w 0x1c21480e90382 0x2600180110002 0x9a00cc0190ae5 0xc08480f502be) (w 0x59425180ba803b 0x1564009805702aa 0x10a41b68599003a 0xad407f8001000e)) (q (w 0x3a400f800b0012 0xc00881c1011e 0x13c00e854a8027 0x15d400981f50622) (w 0x23c15a800b0af2 0x704004801f01fe 0x400c800701d2 0x42003c0030022))) (q (q (w 0x14e2003c007002e 0x452004c00305fa 0x1562005c00b0082 0x1ec012401180d2) (w 0x43200bc57b0027 0x2c089803f01c2 0x3a403b86830242 0x1044039400b8006)) (q (w 0x442c440198622 0x2c2be81010032 0x1407480090102 0xe040018017000e) (w 0x1452004c57b0a72 0x15fc10383fd0376 0x2400980050ae2 0xd4c0144009800e))))))) (q (q (q (q (q (w 0x2e00185eb0b8a 0x1c12004c0090af5 0x24003857d0c62 0x1c2b840118006) (w 0x15fc0fa81708027 0x15cc1b680130af2 0x24000862f002a 0x10c05340138006)) (q (w 0x4400380130852 0xdb43a081c08023 0x400980110a8e 0xe72008c0030012) (w 0xb3c3be803b03c2 0x18c08281c106ba 0x1c141c5846101fa 0x1c2b8857d0f46))) (q (q (w 0xc00480110152 0xdb4053857e8027 0x2421481b10382 0x15c40188003000e) (w 0x2600880070026 0x4ba008c00301bd 0xc07b40138006 0x5e001862e802b)) (q (w 0x62a00cc00302e9 0xc0e0401d8006 0xe00180e8803f 0x119c00f8013001d) (w 0x4e00b84d4801f 0x67c3cb82530039 0x360018465001a 0x6c1c186470021)))) (q (q (q (w 0x1c1ed83df06b2 0x171433f800a8023 0x1c00740178822 0x68c005400f8006) (w 0x2e2e282d70332 0x4ac261866708f5 0x145c260841103a6 0x2c28685d70b8a)) (q (w 0x143c00b82e50822 0xc371857b07fa 0x242ba800d0afa 0x492005c0070ae2) (w 0x54078801b0032 0x440058579069a 0x104400b82e70a96 0x1714001800d0afa))) (q (q (w 0x1c2b883fd0a1e 0x242ba86e30af6 0x15d4371857b0702 0xac29c40038012) (w 0x6d42be857b0026 0x15c400181bf0ae6 0xe0048575000e 0x15cc0c3875d08e5)) (q (w 0x15e42b9853904ba 0x43718013001e 0xc2bf80050af6 0x2400385710aea) (w 0x161b885788007 0x13da003c0030aed 0x1a001c57b0006 0x18001000a))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h58 h59 h64 h79 h91 h100 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2643757 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1814 u97 97) u100 100),Z3088,(R u1 Z3 1)⟩,⟨Z497,Z2158,Z3341,Z497⟩,⟨(R (R Z988 u81 81) u91 91),Z2375,Z3820,(R (R Z988 u81 81) u91 91)⟩,⟨Z1319,(R u52 (R u36 Z2667 36) 52),Z4114,Z1319⟩⟩,⟨⟨(R u1 Z90 1),(R u37 Z1911 37),(R u121 Z3143 121),(R u1 Z90 1)⟩,⟨Z542,Z2219,Z3519,Z542⟩,⟨(R u85 Z1062 85),(R u15 Z2401 15),Z3875,(R u85 Z1062 85)⟩,⟨(R u85 Z1488 85),Z2806,Z4147,(R u85 Z1488 85)⟩⟩,⟨⟨Z181,(R u101 Z1987 101),(R Z3210 u122 122),Z181⟩,⟨Z698,(R u37 Z2278 37),Z3619,Z698⟩,⟨(R u21 Z1132 21),Z2479,Z3933,(R u21 Z1132 21)⟩,⟨Z1545,(R u120 Z2900 120),Z1545,Z1545⟩⟩,⟨⟨Z469,(R u57 Z2076 57),(R u120 Z3301 120),Z469⟩,⟨(R Z906 u17 17),Z2343,Z3722,(R Z906 u17 17)⟩,⟨(R u120 Z1218 120),Z2636,Z4031,(R u120 Z1218 120)⟩,⟨Z1712,(R u121 Z2939 121),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u52 (R u36 Z1824 36) 52),(R Z3101 u122 122),(R u65 Z25 65)⟩,⟨Z501,(R Z2168 u122 122),Z3433,Z501⟩,⟨Z1017,Z2383,Z3835,Z1017⟩,⟨(R Z1337 u122 122),(R (R Z2776 u53 53) u56 56),Z4123,(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1934 101),Z3158,(R u65 Z118 65)⟩,⟨Z565,Z2250,Z3546,Z565⟩,⟨(R u21 Z1078 21),Z2414,Z3881,(R u21 Z1078 21)⟩,⟨Z1507,(R u120 Z2837 120),Z4165,Z1507⟩⟩,⟨⟨(R u1 Z420 1),Z2011,(R (R Z3234 u59 59) u64 64),(R u1 Z420 1)⟩,⟨Z722,(R u101 Z2316 101),Z3661,Z722⟩,⟨(R u85 Z1157 85),Z2487,Z3944,(R u85 Z1157 85)⟩,⟨Z1553,(R u120 Z2909 120),Z1553,Z1553⟩⟩,⟨⟨Z473,(R u121 Z2100 121),Z3317,Z473⟩,⟨Z924,Z2354,Z3756,Z924⟩,⟨(R u57 Z1242 57),(R Z2643 u116 116),Z4040,(R u57 Z1242 57)⟩,⟨Z1755,(R u121 Z2943 121),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u36 Z1840 36) u44 44),(R u57 Z3106 57),(R u65 Z64 65)⟩,⟨Z506,(R (R Z2193 u44 44) u59 59),Z3449,Z506⟩,⟨(R Z1037 u116 116),Z2388,Z3860,(R Z1037 u116 116)⟩,⟨Z1434,(R u120 Z2793 120),Z4131,Z1434⟩⟩,⟨⟨Z149,(R u101 Z1939 101),(R (R Z3184 u58 58) u64 64),Z149⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2256,Z3566,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1104 85),Z2435,Z3886,(R u85 Z1104 85)⟩,⟨(R u32 Z1515 32),(R u120 Z2841 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u36 Z2029 36),Z3260,(R u65 Z443 65)⟩,⟨(R (R u15 Z749 15) u16 16),Z2330,Z3668,(R (R u15 Z749 15) u16 16)⟩,⟨(R u85 Z1169 85),(R u52 Z2554 52),Z3953,(R u85 Z1169 85)⟩,⟨(R u32 Z1562 32),(R u57 Z2925 57),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨Z479,Z2117,Z3323,Z479⟩,⟨Z929,Z2365,Z3762,Z929⟩,⟨(R u121 Z1280 121),(R u52 (R u36 Z2650 36) 52),(R (R Z4054 u27 27) u91 91),(R u121 Z1280 121)⟩,⟨Z1765,(R u121 Z3027 121),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1891 101),(R u57 Z3118 57),(R u65 Z69 65)⟩,⟨(R u15 Z517 15),Z2201,Z3491,(R u15 Z517 15)⟩,⟨(R Z1041 u116 116),(R u15 Z2392 15),Z3866,(R Z1041 u116 116)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2797,Z4140,(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R u36 Z159 36),(R u37 Z1970 37),(R Z3205 u122 122),(R u36 Z159 36)⟩,⟨(R (R Z665 u69 69) u79 79),Z2265,Z3614,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1109 85),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z3924 u27 27) u91 91),(R u85 Z1109 85)⟩,⟨Z1533,(R u120 Z2887 120),Z1533,Z1533⟩⟩,⟨⟨Z460,(R u120 Z2057 120),(R u120 Z3292 120),Z460⟩,⟨Z894,Z2339,Z3713,Z894⟩,⟨(R u32 Z1193 32),(R (R Z2589 u116 116) u122 122),Z3960,(R u32 Z1193 32)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2935 121),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨Z489,(R (R Z2141 u44 44) u58 58),Z3331,Z489⟩,⟨Z968,Z2371,Z3778,Z968⟩,⟨(R (R Z1312 u28 28) u58 58),(R u52 (R u36 Z2657 36) 52),(R (R Z4058 u27 27) u91 91),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1782,(R u121 Z3039 121),Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1815 u97 97) u100 100),Z3097,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z498,(R Z2164 u122 122),Z3412,Z498⟩,⟨Z989,Z2377,Z3823,Z989⟩,⟨Z1325,Z2753,Z4117,Z1325⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1913 37),(R u121 Z3144 121),(R u1 Z92 1)⟩,⟨Z547,Z2220,Z3521,Z547⟩,⟨(R u85 Z1066 85),Z2409,Z3876,(R u85 Z1066 85)⟩,⟨Z1500,Z2823,Z4151,Z1500⟩⟩,⟨⟨Z288,(R u101 Z1995 101),Z3211,Z288⟩,⟨Z700,(R u101 Z2304 101),Z3620,Z700⟩,⟨(R u21 Z1133 21),Z2482,Z3937,(R u21 Z1133 21)⟩,⟨Z1546,(R u120 (R Z2906 u116 116) 120),Z1546,Z1546⟩⟩,⟨⟨Z470,(R u57 Z2080 57),Z3302,Z470⟩,⟨Z920,Z2345,Z3742,Z920⟩,⟨(R u120 Z1221 120),Z2639,Z4033,(R u120 Z1221 120)⟩,⟨(R u36 Z1723 36),(R u121 Z2940 121),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u36 Z1825 36),(R (R Z3102 u116 116) u122 122),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z502,(R Z2169 u122 122),Z3434,Z502⟩,⟨Z1020,Z2385,Z3854,Z1020⟩,⟨(R Z1338 u122 122),(R u120 Z2790 120),Z4125,(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1935 101),(R (R Z3179 u58 58) u64 64),(R u65 Z128 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2252,Z3547,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1080 21),Z2416,Z3882,(R u21 Z1080 21)⟩,⟨(R u32 Z1511 32),(R u120 Z2838 120),Z4166,(R u32 Z1511 32)⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z2016 36),(R (R Z3236 u59 59) u64 64),(R u65 Z434 65)⟩,⟨Z723,(R u101 Z2322 101),Z3663,Z723⟩,⟨(R u85 Z1166 85),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3945 u27 27) u91 91),(R u85 Z1166 85)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R u120 (R Z2910 u116 116) 120),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩⟩,⟨⟨Z474,(R u121 Z2102 121),Z3318,Z474⟩,⟨Z925,Z2358,Z3758,Z925⟩,⟨(R u57 Z1245 57),(R Z2644 u116 116),Z4042,(R u57 Z1245 57)⟩,⟨Z1758,(R u121 Z2944 121),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1873 37),(R u57 Z3111 57),(R u65 Z65 65)⟩,⟨Z512,(R (R Z2194 u44 44) u59 59),Z3460,Z512⟩,⟨(R Z1038 u116 116),(R u15 Z2389 15),Z3861,(R Z1038 u116 116)⟩,⟨Z1435,(R u120 Z2794 120),Z4132,Z1435⟩⟩,⟨⟨(R u36 Z150 36),Z1958,Z3199,(R u36 Z150 36)⟩,⟨Z606,Z2259,Z3569,Z606⟩,⟨(R u85 Z1106 85),(R (R Z2456 u44 44) u64 64),(R (R Z3902 u27 27) u91 91),(R u85 Z1106 85)⟩,⟨(R u32 Z1516 32),(R u120 Z2842 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u65 Z446 65),(R u120 Z2045 120),Z3261,(R u65 Z446 65)⟩,⟨Z814,Z2332,Z3670,Z814⟩,⟨(R u85 Z1170 85),(R Z2566 u58 58),Z3954,(R u85 Z1170 85)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R u57 Z2926 57),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩⟩,⟨⟨Z481,Z2135,Z3325,Z481⟩,⟨(R Z930 u81 81),Z2366,Z3763,(R Z930 u81 81)⟩,⟨Z1288,(R u52 Z2651 52),(R (R Z4055 u27 27) u91 91),Z1288⟩,⟨(R u36 Z1770 36),(R u121 Z3028 121),(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1895 101),(R u121 Z3132 121),(R u65 Z70 65)⟩,⟨(R u15 Z519 15),Z2205,Z3506,(R u15 Z519 15)⟩,⟨(R u21 Z1044 21),Z2394,Z3868,(R u21 Z1044 21)⟩,⟨(R u85 Z1475 85),Z2798,Z4141,(R u85 Z1475 85)⟩⟩,⟨⟨(R u36 Z161 36),(R u37 Z1972 37),(R Z3206 u122 122),(R u36 Z161 36)⟩,⟨(R (R Z670 u69 69) u79 79),Z2268,Z3615,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1111 85),Z2462,Z3929,(R u85 Z1111 85)⟩,⟨Z1536,(R u120 Z2889 120),Z1536,Z1536⟩⟩,⟨⟨Z462,Z2064,Z3293,Z462⟩,⟨Z898,Z2340,Z3715,Z898⟩,⟨(R u32 Z1199 32),(R (R Z2591 u116 116) u122 122),(R (R Z4018 u27 27) u91 91),(R u32 Z1199 32)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z2936 121),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z491,(R (R Z2143 u44 44) u58 58),Z3333,Z491⟩,⟨Z969,Z2372,Z3810,Z969⟩,⟨(R (R Z1314 u28 28) u58 58),(R u52 (R u36 Z2661 36) 52),(R (R Z4062 u27 27) u91 91),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1808,Z3052,Z1808,Z1808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u52 (R u36 Z1821 36) 52),(R (R Z3099 u116 116) u122 122),(R u65 Z19 65)⟩,⟨Z499,(R Z2166 u122 122),Z3417,Z499⟩,⟨(R Z1010 u28 28),Z2379,Z3824,(R Z1010 u28 28)⟩,⟨Z1328,Z2770,Z4121,Z1328⟩⟩,⟨⟨(R u1 Z99 1),(R u101 Z1932 101),(R u121 Z3150 121),(R u1 Z99 1)⟩,⟨(R (R Z559 u79 79) u91 91),Z2221,Z3524,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2411,Z3878,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1501 32),Z2824,Z4152,(R u32 Z1501 32)⟩⟩,⟨⟨Z402,(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64),Z402⟩,⟨Z709,(R u101 Z2310 101),Z3653,Z709⟩,⟨(R u21 Z1144 21),Z2484,Z3938,(R u21 Z1144 21)⟩,⟨(R Z1547 u96 96),(R u120 (R Z2907 u116 116) 120),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z471,(R u121 Z2093 121),(R u120 Z3304 120),Z471⟩,⟨Z922,Z2346,Z3746,Z922⟩,⟨(R u120 Z1227 120),(R Z2641 u116 116),(R (R Z4034 u27 27) u91 91),(R u120 Z1227 120)⟩,⟨(R u36 Z1726 36),(R u121 Z2941 121),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u52 (R u36 Z1830 36) 52),(R (R Z3104 u116 116) u122 122),(R u1 Z38 1)⟩,⟨Z504,Z2170,Z3437,Z504⟩,⟨Z1021,(R u15 Z2386 15),Z3858,Z1021⟩,⟨(R Z1339 u122 122),(R u120 Z2791 120),Z4126,(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64),(R u65 Z129 65)⟩,⟨(R (R Z589 u28 28) u44 44),Z2253,Z3563,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1085 21),Z2420,Z3883,(R u21 Z1085 21)⟩,⟨(R u32 Z1512 32),(R u120 Z2839 120),Z4167,(R u32 Z1512 32)⟩⟩,⟨⟨(R u65 Z437 65),(R u36 Z2022 36),Z3258,(R u65 Z437 65)⟩,⟨(R (R u15 Z747 15) u16 16),Z2325,Z3665,(R (R u15 Z747 15) u16 16)⟩,⟨(R u85 Z1167 85),(R u121 Z2516 121),Z3950,(R u85 Z1167 85)⟩,⟨(R u32 Z1557 32),(R u120 (R Z2911 u116 116) 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨Z475,(R u121 Z2106 121),Z3321,Z475⟩,⟨Z926,Z2361,Z3759,Z926⟩,⟨(R u121 Z1268 121),(R Z2645 u116 116),Z4043,(R u121 Z1268 121)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R u121 Z2945 121) u122 122),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3112 57),(R u65 Z67 65)⟩,⟨(R u15 Z513 15),(R (R Z2195 u44 44) u59 59),Z3467,(R u15 Z513 15)⟩,⟨(R Z1039 u116 116),Z2390,Z3863,(R Z1039 u116 116)⟩,⟨Z1436,(R u120 Z2795 120),Z4133,Z1436⟩⟩,⟨⟨Z155,(R u37 Z1959 37),Z3200,Z155⟩,⟨Z615,Z2261,Z3570,Z615⟩,⟨(R u85 Z1107 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3915,(R u85 Z1107 85)⟩,⟨Z1518,Z2849,Z1518,Z1518⟩⟩,⟨⟨Z455,(R u120 Z2051 120),Z3262,Z455⟩,⟨Z816,Z2333,Z3708,Z816⟩,⟨Z1182,Z2586,Z3958,Z1182⟩,⟨(R u15 Z1573 15),(R u57 Z2928 57),(R u15 Z1573 15),(R u15 Z1573 15)⟩⟩,⟨⟨Z484,(R (R Z2138 u44 44) u58 58),Z3327,Z484⟩,⟨(R Z932 u81 81),Z2367,Z3764,(R Z932 u81 81)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u52 (R u36 Z2655 36) 52),(R (R Z4056 u27 27) u91 91),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u36 Z1773 36),(R u121 Z3036 121),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3137 121),(R u65 Z71 65)⟩,⟨Z521,Z2217,Z3515,Z521⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u15 Z2395 15),Z3873,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1481 85),Z2799,Z4145,(R u85 Z1481 85)⟩⟩,⟨⟨Z173,(R u101 Z1985 101),(R Z3207 u122 122),Z173⟩,⟨Z671,(R Z2271 u100 100),Z3616,Z671⟩,⟨Z1129,Z2466,Z3930,Z1129⟩,⟨Z1543,(R u120 Z2894 120),Z1543,Z1543⟩⟩,⟨⟨Z463,(R u57 Z2067 57),(R u120 Z3295 120),Z463⟩,⟨Z901,Z2341,Z3716,Z901⟩,⟨(R Z1205 u56 56),(R (R Z2593 u116 116) u122 122),Z4026,(R Z1205 u56 56)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z2937 121),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z492,Z2145,Z3337,Z492⟩,⟨Z972,Z2373,Z3813,Z972⟩,⟨Z1315,(R u52 Z2662 52),(R (R Z4063 u27 27) u91 91),Z1315⟩,⟨Z1811,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z1811,Z1811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u36 Z1822 36),(R (R Z3100 u116 116) u122 122),(R u65 Z21 65)⟩,⟨Z500,(R Z2167 u122 122),Z3432,Z500⟩,⟨Z1016,Z2382,Z3825,Z1016⟩,⟨(R Z1336 u122 122),Z2771,Z4122,(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1933 101),(R Z3155 u117 117),(R u65 Z117 65)⟩,⟨(R (R Z564 u79 79) u91 91),Z2222,Z3525,(R (R Z564 u79 79) u91 91)⟩,⟨(R u21 Z1077 21),Z2413,Z3880,(R u21 Z1077 21)⟩,⟨(R u32 Z1504 32),(R (R Z2829 u53 53) u56 56),Z4153,(R u32 Z1504 32)⟩⟩,⟨⟨(R u1 Z417 1),Z2009,(R (R Z3233 u59 59) u64 64),(R u1 Z417 1)⟩,⟨Z719,(R u101 Z2313 101),Z3654,Z719⟩,⟨(R u85 Z1156 85),Z2485,Z3939,(R u85 Z1156 85)⟩,⟨(R Z1550 u96 96),(R u120 (R Z2908 u116 116) 120),(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨Z472,(R u121 Z2096 121),(R u120 Z3307 120),Z472⟩,⟨Z923,Z2348,Z3747,Z923⟩,⟨Z1235,(R Z2642 u116 116),Z4039,Z1235⟩,⟨(R u36 Z1727 36),(R u121 Z2942 121),(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u52 (R u36 Z1837 36) 52),Z3105,(R u1 Z43 1)⟩,⟨Z505,(R (R Z2191 u44 44) u59 59),Z3439,Z505⟩,⟨Z1026,Z2387,Z3859,Z1026⟩,⟨(R Z1340 u122 122),(R u120 Z2792 120),Z4130,(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64),(R u65 Z130 65)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2255,Z3564,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1103 85),Z2425,Z3885,(R u85 Z1103 85)⟩,⟨(R u32 Z1513 32),(R u120 Z2840 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u65 Z440 65),Z2026,Z3259,(R u65 Z440 65)⟩,⟨(R (R u15 Z748 15) u16 16),Z2329,Z3666,(R (R u15 Z748 15) u16 16)⟩,⟨(R u85 Z1168 85),Z2541,Z3952,(R u85 Z1168 85)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R u57 Z2924 57),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩⟩,⟨⟨Z476,(R u121 Z2109 121),Z3322,Z476⟩,⟨Z927,Z2362,Z3760,Z927⟩,⟨(R u121 Z1271 121),(R u52 Z2649 52),Z4049,(R u121 Z1271 121)⟩,⟨(R (R Z1761 u97 97) u100 100),(R u121 Z3026 121),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1889 101),(R u57 Z3117 57),(R u65 Z68 65)⟩,⟨Z516,Z2198,Z3489,Z516⟩,⟨(R Z1040 u116 116),(R u15 Z2391 15),Z3864,(R Z1040 u116 116)⟩,⟨Z1440,Z2796,Z4134,Z1440⟩⟩,⟨⟨(R u36 Z156 36),(R u37 Z1961 37),Z3204,(R u36 Z156 36)⟩,⟨(R Z643 u5 5),Z2262,Z3613,(R Z643 u5 5)⟩,⟨(R u85 Z1108 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3917,(R u85 Z1108 85)⟩,⟨Z1532,Z2850,Z1532,Z1532⟩⟩,⟨⟨Z459,(R u120 Z2053 120),Z3291,Z459⟩,⟨Z883,Z2335,Z3710,Z883⟩,⟨(R u32 Z1187 32),(R (R Z2588 u116 116) u122 122),Z3959,(R u32 Z1187 32)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩⟩,⟨⟨Z488,(R (R Z2140 u44 44) u58 58),Z3328,Z488⟩,⟨(R (R Z962 u17 17) u27 27),Z2369,Z3773,(R (R Z962 u17 17) u27 27)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u52 Z2656 52),(R (R Z4057 u27 27) u91 91),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u36 Z1774 36),(R u121 Z3037 121),(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩⟩,⟨⟨⟨Z88,(R u37 Z1907 37),(R u121 Z3138 121),Z88⟩,⟨(R u15 Z530 15),Z2218,Z3517,(R u15 Z530 15)⟩,⟨(R u85 Z1060 85),Z2399,Z3874,(R u85 Z1060 85)⟩,⟨(R u85 Z1482 85),(R Z2804 u117 117),Z4146,(R u85 Z1482 85)⟩⟩,⟨⟨Z175,(R u101 Z1986 101),(R Z3209 u122 122),Z175⟩,⟨Z678,Z2276,Z3618,Z678⟩,⟨(R u21 Z1131 21),Z2470,Z3932,(R u21 Z1131 21)⟩,⟨Z1544,(R u120 Z2899 120),Z1544,Z1544⟩⟩,⟨⟨Z465,(R u57 Z2070 57),(R u120 Z3298 120),Z465⟩,⟨Z903,Z2342,Z3719,Z903⟩,⟨(R u120 Z1215 120),Z2594,Z4027,(R u120 Z1215 120)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u121 Z2938 121),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z495,Z2154,Z3339,Z495⟩,⟨(R (R Z983 u81 81) u91 91),Z2374,Z3817,(R (R Z983 u81 81) u91 91)⟩,⟨Z1316,(R u52 (R u36 Z2663 36) 52),(R (R Z4064 u27 27) u91 91),Z1316⟩,⟨(R (R Z1813 u97 97) u100 100),Z3085,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
