import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2753600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966515908636) (lf 57349) (lf 57349)) (lf 88255274378863047984037892) (lf 127008023060679) (lf 468429893160960036)) (node (node (lf 84122371432583) (lf 14362894422) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 6376005711) (lf 130307497500845)) (node (lf 46732801187861) (lf 483379) (lf 119311307415701) (lf 1144052309766652090)) (node (lf 102814874558611) (lf 103915996946589) (lf 53332555702301) (lf 3211591))) (node (node (node (lf 4630585349) (lf 1573027) (lf 4630585349) (lf 4630585349)) (lf 3154452519) (lf 468418346611163204) (lf 495453140528414790)) (node (node (lf 7379454313395251101828) (lf 126457259802696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 16040714383) (lf 1941713)) (node (lf 117110136316053) (lf 6936804533563976614036) (lf 135804653084887) (lf 9408965512754617893054)) (node (lf 8117414157133615890572) (lf 12953526449) (lf 53332690034775) (lf 3178845))) (node (node (node (lf 1543577607) (lf 98967321215016) (lf 1543577607) (lf 1543577607)) (lf 26940786663461) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 14027432137) (lf 2007219)) (node (lf 188435) (lf 136901614280857) (lf 136903762043033) (lf 3293443)) (node (lf 53328528777233) (lf 55530236715013) (lf 123710025195735) (lf 3187075))) (node (node (node (lf 1122313) (lf 1597632) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 6241787981) (lf 15638012073)) (node (node (lf 7748434236364146507923) (lf 16643981419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 14430150867) (lf 16443416757)) (node (lf 84122774184073) (lf 16845856923) (lf 14832853147) (lf 3162411)) (node (lf 417827) (lf 8412670170696942895236) (lf 53332488618016) (lf 92369177608216)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 118211393151111) (lf 130307497435301)) (node (node (lf 110512261111943) (lf 15302418532) (lf 110512261111943) (lf 110512261111943)) (lf 1417261) (lf 5302181903) (lf 69826438291503)) (node (lf 83418980840616371454885892) (lf 12550824083) (lf 8117540287063797563540) (lf 8188166204)) (node (lf 119859250946194) (lf 516155) (lf 6241820701) (lf 3195211))) (node (node (node (lf 2508919334607006007301) (lf 14227767331) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56627600613383) (lf 114912455614661) (lf 9076870068535266394310)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 53331750412305) (lf 1071986469257216176)) (node (lf 6641530511650192507012) (lf 9002857884217955877012) (lf 9076798002144061571270) (lf 17114603713)) (node (lf 6375612439) (lf 581699) (lf 69825498701911) (lf 3228003))) (node (node (node (lf 4764917767) (lf 117659019165736) (lf 4764917767) (lf 4764917767)) (lf 57727649128487) (lf 876635) (lf 66527500509225)) (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 15101206729) (lf 2023603)) (node (lf 712727) (lf 1116998273120764056) (lf 119311307448473) (lf 3211529)) (node (lf 123705863938201) (lf 97926681079912863791333380) (lf 140202833862863) (lf 10939924496))) (node (node (node (lf 40133852209159) (lf 15033958496) (lf 40133852209159) (lf 40133852209159)) (lf 6789194545579406164104) (lf 7315628109) (lf 876643)) (node (node (lf 46730922074131) (lf 139654620758136) (lf 46730922074131) (lf 46730922074131)) (lf 11879686313) (lf 14430134419) (lf 16577781975)) (node (lf 119307280507017) (lf 4094124061) (lf 16846119067) (lf 3309867)) (node (lf 1466531) (lf 56630151028807) (lf 1859683) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 8486430125394151096454) (lf 9003056068993060733092)) (node (node (lf 110511187370117) (lf 1597547) (lf 110511187370117) (lf 110511187370117)) (lf 7315267629) (lf 14027448519) (lf 16040911055)) (node (lf 99516339626131) (lf 32988906012708) (lf 9003002018649834291348) (lf 2089087)) (node (lf 51131384602653) (lf 8523341871) (lf 123709890977949) (lf 3178833))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 114912455614601) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 14227955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 12396576851988690042896) (lf 811091)) (node (lf 1677910035) (lf 4161159206) (lf 9076798002144061472918) (lf 1843393)) (node (lf 1318945) (lf 1630403) (lf 8523620447) (lf 3342701))) (node (node (node (lf 13355786375) (lf 11275165736) (lf 13355786375) (lf 13355786375)) (lf 468396903785332744) (lf 1794253) (lf 15638257865)) (node (node (lf 5570207763) (lf 139653010145376) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715618958) (lf 8265082710607389065360) (lf 1859795)) (node (lf 83573018345606) (lf 4094124083) (lf 9150593986187843141784) (lf 3178789)) (node (lf 106113677861009) (lf 125908377215173) (lf 1843297) (lf 117657408552976))) (node (node (node (lf 40134925950981) (lf 1925312) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 14832738501) (lf 1925347)) (node (lf 15944596496389) (lf 106114751733905) (lf 51132995510293) (lf 1040507)) (node (lf 119307817394313) (lf 4094009373) (lf 6510321755) (lf 3309873)) (node (lf 55528357437477) (lf 56630687948871) (lf 8634112179769926238370) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 136349911810076) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 40136939708425) (lf 57731273252903)) (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 3984766962290204639244) (lf 16040714439) (lf 140203773452495)) (node (lf 99516339658901) (lf 103915996995749) (lf 51682885648406) (lf 69827176415294)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 123709890863261) (lf 3342673))) (node (node (node (lf 13221666949) (lf 1925283) (lf 13221666949) (lf 13221666949)) (lf 783718705347707014) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 113261375774854) (lf 123159664394326) (lf 113261375774854) (lf 113261375774854)) (lf 4228243471) (lf 15101206735) (lf 2023669)) (node (lf 5838675991) (lf 106115288703145) (lf 119311441764505) (lf 3195139)) (node (lf 6509830169) (lf 46734412161093) (lf 69825364418639) (lf 3285391))) (node (node (node (lf 11208417415) (lf 116560312827956) (lf 11208417415) (lf 11208417415)) (lf 101716168335525) (lf 1925339) (lf 15638241481)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 1369121227842879504) (lf 5704933395) (lf 16712114389)) (node (lf 17593863946260) (lf 12685107355) (lf 6376087635) (lf 3326245)) (node (lf 864779649611399312) (lf 125907840311429) (lf 53332555735073) (lf 136349106503696))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (lf 876589) (lf 15906480269) (lf 7315693613)) (node (lf 46730922074117) (lf 1466419) (lf 50583239688212) (lf 8523833403)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 53332555767885) (lf 3195205)) (node (lf 29140078338053) (lf 98531217821735768159698950) (lf 59930430971941) (lf 139648178307096))))) (node (node (node (node (node (lf 286725) (lf 12886179868) (lf 286725) (lf 286725)) (lf 88255274414894044026257412) (lf 118210990497927) (lf 486445941139210276)) (node (node (lf 110510650499207) (lf 15033172035) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 7449747535) (lf 1067481769849749676)) (node (lf 46732801122309) (lf 417811) (lf 134705007206597) (lf 8255283261)) (node (lf 120407060603027) (lf 864795044787683500) (lf 6510321693) (lf 3227975))) (node (node (node (lf 2483200005) (lf 1335363) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 468414498119122952) (lf 495453140528414758)) (node (node (lf 7379454317793297612932) (lf 13422649416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906218149) (lf 8781650092566125265038) (lf 1941681)) (node (lf 117108525670533) (lf 9002857885867424759972) (lf 119311441649815) (lf 2089209)) (node (lf 2214813719) (lf 7121298999747529801888) (lf 69825498701915) (lf 3342685))) (node (node (node (lf 2617319431) (lf 12886278184) (lf 2617319431) (lf 2617319431)) (lf 22542605918217) (lf 876621) (lf 66527500738633)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 114912724066449) (lf 2056439)) (node (lf 5838659603) (lf 106115288604825) (lf 123709622493385) (lf 3326211)) (node (lf 53328528744465) (lf 55531042086981) (lf 140202833862875) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 13423345736) (lf 13745036271623) (lf 13745036271623)) (lf 101716168319113) (lf 7315529805) (lf 9150634525732254580904)) (node (node (lf 1220629) (lf 16644923512) (lf 1220629) (lf 1220629)) (lf 12953460911) (lf 14698586323) (lf 16712130775)) (node (lf 88520954929289) (lf 1548349) (lf 14967070931) (lf 3195179)) (node (lf 811043) (lf 8412670172895966150788) (lf 123710025179297) (lf 12886147096)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 127007486173319) (lf 9003074085041039229124)) (node (node (lf 84122371432581) (lf 15435874371) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 7449862223) (lf 13503516619794991923246)) (node (lf 86321931657363) (lf 1482805) (lf 9003002018649834406036) (lf 8188035132)) (node (lf 1286173) (lf 8523341883) (lf 6241755165) (lf 3244363))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (lf 6912598055) (lf 119310502125765) (lf 9076870068535266394278)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 53331750395977) (lf 1007715)) (node (lf 7822230220957683957892) (lf 9002857885867424645268) (lf 8191327264458147414166) (lf 2040033)) (node (lf 6375858209) (lf 680003) (lf 6510338135) (lf 3178861))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (lf 26940786647049) (lf 12175328519692063703106) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 15033262176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 123709085524113) (lf 2056419)) (node (lf 5838659591) (lf 1116998273120665752) (lf 136903762026649) (lf 3326217)) (node (lf 106113677893777) (lf 97926681115943859833552900) (lf 140202699612375) (lf 12886081552))) (node (node (node (lf 40134925950983) (lf 15302393956) (lf 40134925950983) (lf 40134925950983)) (lf 8560118009301034123428) (lf 14027432133) (lf 1007723)) (node (lf 29139004465171) (lf 106114751766673) (lf 14698569875) (lf 2039929)) (node (lf 88520954912905) (lf 33538661785629) (lf 9224371956933029675162) (lf 3326251)) (node (lf 1859747) (lf 56630687899719) (lf 6913040483) (lf 117657945423896)))) (node (node (node (node (lf 1597575) (lf 126454307012636) (lf 1597575) (lf 1597575)) (lf 125906229436549) (lf 8486466157489704943750) (lf 9003074083391570215076)) (node (node (lf 110512261111941) (lf 16644595832) (lf 110512261111941) (lf 110512261111941)) (lf 4094009381) (lf 14966989007) (lf 16040911023)) (node (lf 117108525670547) (lf 32988906012692) (lf 1761367) (lf 69826438225983)) (node (lf 3394471143134332141580) (lf 1040447) (lf 121510733455517) (lf 3211601))) (node (node (node (lf 11074117765) (lf 15302156388) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 119310502125705) (lf 9076870067985174806694)) (node (node (lf 113811198713999) (lf 15772319828) (lf 113811198713999) (lf 113811198713999)) (lf 4228243495) (lf 12396644407632502292496) (lf 811059)) (node (lf 47830433718291) (lf 4161159190) (lf 9076798001593970114710) (lf 139654621561024)) (node (lf 2214830105) (lf 1728707) (lf 69825364451415) (lf 3211631))) (node (node (node (lf 10134610055) (lf 139649252048936) (lf 10134610055) (lf 10134610055)) (lf 468400752277372936) (lf 1695939) (lf 15638257833)) (node (node (lf 3422740499) (lf 126459138850916) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 1728595) (lf 1859763)) (node (lf 117657878806662) (lf 8254906427) (lf 9150593986187708924056) (lf 3195173)) (node (lf 123705863905425) (lf 117111478853765) (lf 53332690051153) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 16644571256) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 15906480325) (lf 2056427)) (node (lf 29139004497941) (lf 12953460905) (lf 50583239802948) (lf 1007707)) (node (lf 6789122479188201341064) (lf 11658617006051033448476) (lf 53332555816989) (lf 3178813)) (node (lf 29139809902597) (lf 56630687883271) (lf 1876069) (lf 10201423896)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 8412526037914533249156) (lf 44535120453641) (lf 61029808365607)) (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 13893165199) (lf 140203773452463)) (node (lf 117108525703317) (lf 99517816152213) (lf 47834259308566) (lf 69826371108926)) (node (lf 8117288054694580748428) (lf 139650796044462) (lf 121510330736797) (lf 3227987))) (node (node (node (lf 13221798021) (lf 16644333688) (lf 13221798021) (lf 13221798021)) (lf 1035920284480454790) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 123709085573265) (lf 2056437)) (node (lf 1677910023) (lf 106115288703129) (lf 123709622509769) (lf 3227907)) (node (lf 6509830161) (lf 55530505183301) (lf 6376054863) (lf 3309935))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 92919941079177) (lf 1053962173398220994) (lf 15638241449)) (node (node (lf 10403111059) (lf 15435915366) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 6107619411) (lf 16712114357)) (node (lf 13745371906056) (lf 12819325083) (lf 4501428942933745877018) (lf 3211559)) (node (lf 1008911880453062800) (lf 125908377182341) (lf 53332622934096) (lf 139647641436176))) (node (node (node (lf 79790579942186610048679940) (lf 14227767363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 385059) (lf 8707854109071898083468) (lf 13429720636300764741676)) (node (lf 46732801155093) (lf 434227) (lf 121510599237829) (lf 17114816731)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 6510321749) (lf 3227973)) (node (lf 55528894341157) (lf 118211393167559) (lf 59930162274341) (lf 10469269532))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 127007083520135) (lf 125909316706469)) (node (node (lf 92919001325703) (lf 15033983072) (lf 92919001325703) (lf 92919001325703)) (lf 1532067) (lf 6375989319) (lf 1957999)) (node (lf 83417800140907063963435012) (lf 12550840499) (lf 121510330671253) (lf 7315628093)) (node (lf 102265051635858) (lf 864795044787617948) (lf 6241820749) (lf 3342663))) (node (node (node (lf 4630683653) (lf 1597603) (lf 4630683653) (lf 4630683653)) (lf 2751782919) (lf 468418346611163144) (lf 468430992672604198)) (node (node (lf 1155085) (lf 136352864600136) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 1712209) (lf 15906513073)) (node (lf 117110136348821) (lf 9002857885867424759956) (lf 135804250415255) (lf 2089185)) (node (lf 4228128795) (lf 1597507) (lf 6510338139) (lf 3318163))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 57727112241189) (lf 745551) (lf 66527500738601)) (node (node (lf 7674638247921714299016) (lf 139652339056726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 123709085556881) (lf 2023651)) (node (lf 188423) (lf 136902151184537) (lf 123709622493337) (lf 3350935)) (node (lf 88521223381137) (lf 55531042021381) (lf 123710025162959) (lf 83572547584016))) (node (node (node (lf 22541129293831) (lf 14228652116) (lf 22541129293831) (lf 22541129293831)) (lf 128105521160357) (lf 6241755205) (lf 893035)) (node (node (lf 15944596496403) (lf 17046683755) (lf 15944596496403) (lf 15944596496403)) (lf 11879702673) (lf 14295916691) (lf 17114783975)) (node (lf 101715631349911) (lf 33539064504349) (lf 16846151899) (lf 3244331)) (node (lf 1351843) (lf 1630279) (lf 15101304993) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 127008023044231) (lf 9003074085041039229092)) (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 7449731087) (lf 13503584176538449985582)) (node (lf 99516071190675) (lf 33538661834789) (lf 9002984002601856041108) (lf 67077457805372)) (node (lf 33537319477269) (lf 8523341883) (lf 105180088500219139439820828) (lf 3293515))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 6912532487) (lf 110514274869385) (lf 8781695141208057757862)) (node (node (lf 918828891648401540) (lf 125358553464916) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 53331750395921) (lf 1007699)) (node (lf 1237015) (lf 3422871575) (lf 9076798002144061571222) (lf 2040001)) (node (lf 6375858203) (lf 811075) (lf 69825498701903) (lf 3244397))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 216195324652584968) (lf 1695949) (lf 128108608659657)) (node (node (lf 1204243) (lf 15772418144) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 14027399313) (lf 2056403)) (node (lf 118207768879251) (lf 1531963) (lf 123709622395033) (lf 3178773)) (node (lf 123705863938193) (lf 117111747322053) (lf 140202699579599) (lf 13087408144))) (node (node (node (lf 22541666164741) (lf 15436611686) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 14832771277) (lf 1941739)) (node (lf 46731190509587) (lf 12953460909) (lf 1744981) (lf 9187586568371679461560)) (node (lf 119307817394325) (lf 4094074925) (lf 1810525) (lf 3178801)) (node (lf 1351717) (lf 47833655336967) (lf 106993846205060452603936802) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 10469859356) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 1646665) (lf 9003074085041038983332)) (node (node (lf 92919001391241) (lf 17046683715) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 16040730831) (lf 17114718415)) (node (lf 117110136283283) (lf 29140413874196) (lf 52232641372183) (lf 69827176546398)) (node (lf 88521223397525) (lf 8523341871) (lf 123709890928845) (lf 3244369))) (node (node (node (lf 13221601413) (lf 15436374118) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 119311039013001) (lf 1908841)) (node (node (lf 95667176464518) (lf 136353669906516) (lf 95667176464518) (lf 95667176464518)) (lf 3154436111) (lf 123709085573321) (lf 679987)) (node (lf 1677910023) (lf 3355754518) (lf 123709622509781) (lf 3162371)) (node (lf 6509830173) (lf 1859779) (lf 6376087639) (lf 3244399))) (node (node (node (lf 11208351879) (lf 12886376500) (lf 11208351879) (lf 11208351879)) (lf 468400752277356552) (lf 1794255) (lf 128108608430249)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 5839167571) (lf 1728691)) (node (lf 1253401) (lf 4501284810151336230938) (lf 1794139) (lf 3227941)) (node (lf 123708011454617) (lf 125907571875973) (lf 53332690051105) (lf 125353990062096))) (node (node (node (lf 40133852274697) (lf 17047224446) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 13758931085) (lf 1941613)) (node (lf 46731190542357) (lf 11879653521) (lf 50583239802900) (lf 1007675)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 6241869909) (lf 3350935)) (node (lf 55528894308389) (lf 98530627489893313900199942) (lf 59930162520101) (lf 15771828248)))) (node (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (lf 8412526040113556504708) (lf 44535120437257) (lf 56631493189671)) (node (node (lf 6198790635083801870468) (lf 123158724870216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 16040845519) (lf 9372022478413690945710)) (node (lf 99516071190661) (lf 101716973625493) (lf 51682885550102) (lf 17114587327)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 1008927827197264028) (lf 3277139))) (node (node (node (lf 7231862348606289805445) (lf 17046683683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583015338118) (lf 8560262138234951729288) (lf 66527500755017)) (node (node (lf 44533509398541) (lf 126458199326806) (lf 44533509398541) (lf 44533509398541)) (lf 4058562945784431820814) (lf 14027448465) (lf 2007267)) (node (lf 47830433718279) (lf 136902151184565) (lf 123709622509721) (lf 3252619)) (node (lf 18143888220177) (lf 55531042054213) (lf 8523604055) (lf 3342703))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 128104447402149) (lf 1679437) (lf 128108474212521)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 5839151123) (lf 16443547861)) (node (lf 17593863946248) (lf 16845889723) (lf 14967087323) (lf 3227943)) (node (lf 303139) (lf 7822338331541218279556) (lf 53332622934048) (lf 85772107743256))) (node (node (node (lf 79791760533807327459983364) (lf 14228676692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 483375) (lf 1695823) (lf 15906676941)) (node (lf 29139004465157) (lf 3959857203) (lf 134705007239381) (lf 17114816699)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 53332555767837) (lf 3293509)) (node (lf 55528894275589) (lf 127007486189767) (lf 486445941139456068) (lf 10940022812))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 110511187370119) (lf 15301640259) (lf 110511187370119) (lf 110511187370119)) (lf 1053944579064430754) (lf 7449731143) (lf 69826438291535)) (node (lf 83418980732527781374738436) (lf 12148170899) (lf 9003002018649834406084) (lf 8188166236)) (node (lf 119859250954395) (lf 1564735) (lf 51132995575837) (lf 3162443))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (lf 6912548903) (lf 468418346611146760) (lf 495453140528185382)) (node (node (lf 86321394720901) (lf 139651399532616) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 53331750412361) (lf 1908913)) (node (lf 117110136283269) (lf 9002839869819446395028) (lf 135804653068439) (lf 2089153)) (node (lf 4228128791) (lf 565315) (lf 53332690001999) (lf 3195235))) (node (node (node (lf 2617434119) (lf 116559507521576) (lf 2617434119) (lf 2617434119)) (lf 26940786663433) (lf 876623) (lf 57731139051561)) (node (node (lf 7674638256168252850316) (lf 125359358771296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 14027432081) (lf 2023635)) (node (lf 5838659591) (lf 1116998273120764072) (lf 136903762026697) (lf 3178761)) (node (lf 106113677893785) (lf 97926090784102505085681668) (lf 140202833862871) (lf 85771570872336))) (node (node (node (lf 22541666164743) (lf 14362869846) (lf 22541666164743) (lf 22541666164743)) (lf 128104447385737) (lf 7315497029) (lf 909419)) (node (node (lf 29138736029715) (lf 17047576702) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 14698602707) (lf 17114783959)) (node (lf 101715094462601) (lf 4094124085) (lf 14967070875) (lf 3260715)) (node (lf 1368227) (lf 47834058006599) (lf 8302034753247350751392) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 7896134315035445444742) (lf 8707908163813707907236)) (node (node (lf 92919001325701) (lf 876611) (lf 92919001325701) (lf 92919001325701)) (lf 3288702989) (lf 4058707078566841466894) (lf 17114718439)) (node (lf 117108257235091) (lf 33538661720085) (lf 9003002017000365523092) (lf 7248511036)) (node (lf 51129505521685) (lf 516143) (lf 123709890978005) (lf 3342667))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 119311039013063) (lf 9076843046387410583718)) (node (node (lf 918828892453732493) (lf 126458065109076) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228259887) (lf 53331750363153) (lf 1007667)) (node (lf 1677910035) (lf 4228177943) (lf 9076770979996205891734) (lf 16711950529)) (node (lf 6375858199) (lf 1614019) (lf 6510338127) (lf 3309933))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 468400752277372964) (lf 1679555) (lf 128108608659625)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 15101206673) (lf 2056371)) (node (lf 118207768879239) (lf 4228358203) (lf 9150593986187843240136) (lf 3277077)) (node (lf 123708011454621) (lf 125907840344261) (lf 1144037465621479630) (lf 116557896908816))) (node (node (node (lf 40133852209157) (lf 1572971) (lf 40133852209157) (lf 40133852209157)) (lf 8560118005452542083208) (lf 15906513101) (lf 1958123)) (node (lf 46732801122323) (lf 11879686289) (lf 51132995625029) (lf 2056315)) (node (lf 119307280490633) (lf 4094074909) (lf 53332555817045) (lf 3211569)) (node (lf 29140078370853) (lf 56629748359175) (lf 15504023779) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 15771861020) (lf 1597587) (lf 1597587)) (lf 8412526040113757855906) (lf 44535120453701) (lf 1892455)) (node (node (lf 110511187435657) (lf 17047249022) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 14966972615) (lf 17114718383)) (node (lf 86321931657349) (lf 32988905898004) (lf 51682885648454) (lf 69827176546366)) (node (lf 121508719763613) (lf 140200686117051) (lf 123709890928797) (lf 3293521))) (node (node (node (lf 11074183301) (lf 1335403) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 8560262142083443769540) (lf 66527500755045)) (node (node (lf 113261375783055) (lf 139652204838996) (lf 113261375783055) (lf 113261375783055)) (lf 7449468967) (lf 14027448521) (lf 67076786634802)) (node (lf 204823) (lf 4161060886) (lf 119311441764553) (lf 3187075)) (node (lf 2214797329) (lf 1613893) (lf 8523604059) (lf 3260783))) (node (node (node (lf 13355835527) (lf 109963242962996) (lf 13355835527) (lf 13355835527)) (lf 97318121824421) (lf 1794243) (lf 16712016101)) (node (node (lf 10403094675) (lf 136354743648356) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 6107603027) (lf 9224480056518695862450)) (node (lf 13745439023113) (lf 12819341499) (lf 6376104027) (lf 3309861)) (node (lf 123708011454609) (lf 125908377247941) (lf 53332689952801) (lf 126453501706256))) (node (node (node (lf 40134926016521) (lf 13422362691) (lf 40134926016521) (lf 40134926016521)) (lf 483373) (lf 15906611405) (lf 7315693645)) (node (lf 29138736029701) (lf 12953460881) (lf 46734747664404) (lf 8523833435)) (node (lf 7969822190145161576596) (lf 106115557187741) (lf 6241869853) (lf 3178821)) (node (lf 55528088969221) (lf 98531217785703672605851654) (lf 55531981545509) (lf 136349643374616)))) (node (node (node (node (lf 2483101701) (lf 1572899) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 57729796874249) (lf 61029808136231)) (node (node (lf 7379382255801213173892) (lf 125357748158536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992677) (lf 14966972559) (lf 1958121)) (node (lf 117108257235077) (lf 134702322458773) (lf 122610110881991) (lf 140204578824383)) (node (lf 8117414155484147122316) (lf 12953559201) (lf 1826911) (lf 3293523))) (node (node (node (lf 1105927) (lf 17046986878) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 8560262142083443769480) (lf 66527500754985)) (node (node (lf 44533509529617) (lf 14362173526) (lf 44533509529617) (lf 44533509529617)) (lf 11879702695) (lf 123709085556937) (lf 2007251)) (node (lf 5838675991) (lf 101716973658265) (lf 119311441666201) (lf 3260675)) (node (lf 53328528777241) (lf 46734143692805) (lf 8523604047) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 1572931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 5436448837) (lf 16712016073)) (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (lf 11879702697) (lf 102157552558725185994768402) (lf 16443547829)) (node (lf 17593863929864) (lf 12550824091) (lf 16846135515) (lf 3309863)) (node (lf 319523) (lf 8412634141899923931268) (lf 53332622835744) (lf 10939990040))) (node (node (node (lf 79791760605864921497911300) (lf 14362001475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 5436465223) (lf 15906676909)) (node (lf 46731190509573) (lf 3557187603) (lf 121510599237781) (lf 16846119099)) (node (lf 3959660571) (lf 106115557073053) (lf 6510321741) (lf 3342661)) (node (lf 88253503491431971867082756) (lf 113812943986823) (lf 486445941139456036) (lf 92369446043676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x145a475c3eb0a2d 0xcaa476c3f10b4e 0x1c62190c3210d82 0x23be1c9832b8de2) (w 0x13ca478c4d50a31 0xa1a479c7070d5a 0x1c621cbc3970732 0x16ac28e43998d5a)) (q (w 0xdf419d832491eb 0x1b9c2e6852891ef 0x1894359833491f3 0x23f61f5851c91f7) (w 0x185247fc5b111dd 0xcc2307c60f0d7a 0x80413f83910442 0x1cdc39e87510eca))) (q (q (w 0x185600287350e76 0x622480c13f02b1 0x240e0cd81a106b2 0x1c64482c6af0665) (w 0x242635a8518920f 0x142628886bf0a11 0x524288c2fb0665 0x243626a84f49217)) (q (w 0xc92487c6e70a59 0x146a131c32904c6 0x16f428c49118292 0x14c226ac4d50292) (w 0xfec295c52b0d8e 0xf4c28645318b8a 0xc4a48ac1271227 0x4e447a491781e6)))) (q (q (q (w 0x2466162823c91eb 0x246e19f833b1085 0x219248ec5eb0c41 0x247e43988630a8e) (w 0x1e22490c1210a15 0x14fc45c49238f86 0x153444d4925913a 0x1802492c9250a7a)) (q (w 0x197430549278d62 0x24ae200852e9253 0x145c496c6ad0e29 0x1f8419c87e2925f) (w 0xf3428349319236 0x229c2a688d09267 0x24863708920926b 0x231a49bc4030a55))) (q (q (w 0x48440549398c6e 0x1b2419248019002 0xb9e17382869277 0xad615c82b50661) (w 0xc5215cc3cd0a11 0x48442b493d85f6 0xd0c420493f9132 0x22da420c91b10aa)) (q (w 0x1e3248dc85d0242 0x9fc22587690f4a 0x19bc34b82869283 0x250e18383248d2f) (w 0x12344974945822a 0x100c00c44898912 0x9fc3a2876a891b 0x24be270850a8ed7))))) (q (q (q (q (w 0x21624a3c6b30c01 0x200640081190236 0x216621e846b087d 0x20ee41d88930031) (w 0xf342cd81130a11 0x25262b385ce9127 0x219a246c3b10919 0x9ca4a5c8b903aa)) (q (w 0x71c434494d85e6 0x170449b494f8392 0x254637b8718926f 0x9fa4a9c6b509ed) (w 0x8d413847698ed2 0x126434e49558caa 0x13ac0c1856a92af 0x71c08c817c92b3))) (q (q (w 0x1984179827092b7 0x160c1b7870a92bb 0x25862af86d692bf 0x5d24b1c59b0571) (w 0x1842204965812e 0x25c0bd4967894a 0x25ae2b6870a92d3 0xe8a4b6c6f10e15)) (q (w 0x5f24b7c2c5057e 0xf443084971822e 0x25d637f86d692e7 0xf344bbc4c10881) (w 0x25ee1c3833092f3 0x248e22589230f65 0x1efc39d497d8d16 0x2606002876512ff)))) (q (q (q (w 0x1e2a4c1c56d0a1d 0x25fe225800512fe 0x1e2a4c2c2fb0621 0x1aac2ff49878f7e) (w 0x262e1de84f29313 0x177a4c6c2fb0661 0x1d143a1498f8b62 0x1d1618380e08e87)) (q (w 0x1c1a4c8c0e309f1 0x1ac42fe49938cea 0x79c11c499589e6 0x250a4ccc05d132f) (w 0x7d412741118222 0x15f408084f49287 0x21ac1de88629337 0x267e37e8286933b))) (q (q (w 0x26862d4813f0a39 0x6e44d1c13902b9 0x269e47f88b6934b 0x17824d4c12d02b9) (w 0x264c30649ab894a 0x1cf439d8004935b 0xc5435a84f48e77 0x26be32384228e7b)) (q (w 0x5724d8c5b10bb9 0x4b419b49b380e6 0x25d62738974936b 0x1c1a4d7c079135d) (w 0xec1f049b788ce 0x26e6119828687c3 0x26ee1e283bf113d 0x1c1a4c0c98104fd)))))) (q (q (q (q (q (w 0x12bc2f049bd8dde 0x21d24e0c7db137f 0x271639689c38e46 0x9fa4e3c72d10e9) (w 0x1acc19847658eca 0x272e1c387209393 0x273627a86ad0e0d 0x17f24e7c6af0e0d)) (q (w 0xef427c49d18d56 0x1e2e3c5844a93a7 0xa1a4eac375050d 0x1c2a1c0c38106f2) (w 0x276627989d78d5a 0xc524edc29f0649 0x4dc19b49dd81f6 0x2786357871893bf))) (q (q (w 0x1cd639b87350009 0x146a39bc39313bd 0x15f42ee49e3827e 0x279e0df85dc93cb) (w 0x267a4f4c1b91201 0x167c2ee499f8ce6 0x27b647f88c493d7 0xcd24f7c13b02b9)) (q (w 0x15b428549f185f6 0x1ad419a49f381c6 0xf6c30849f58a36 0x27e635a851a93ef) (w 0x5724fdc6090d51 0x4dc0ae49fd80f2 0x280607b815e93ff 0x280e0fa864704a1)))) (q (q (q (w 0xc4c502c6af0e15 0x27d609f89f4940f 0x1422177c2ef018d 0x38c2874a0987b6) (w 0x280a506c3131417 0x16a44294a0f80f2 0x1b643764a119092 0x262c45346d98a96)) (q (w 0x2712509c8d90ddb 0x6d42ee49c591fe 0x285e270852c942b 0xd7e1b0835f0dad) (w 0x200a1b0c3590705 0x1ab428b438386de 0xd041a288549433 0x27561bd89d4868b))) (q (q (w 0x1c3a50dc29f0709 0x16ac2ee4a1d8cea 0x28861db8508943f 0x1432511c72b11a1) (w 0x1acc2ff4a2589c2 0xb1c05c4a27862a 0x146c3588620858f 0x28ae2c4890c9453)) (q (w 0x10e2516c58909e9 0x14a2517c53b0992 0x17042944a318b8a 0x249c27b4a3389ce) (w 0x178c2974a35877a 0xdfc14345e38a66 0x1f0c3bc437786ee 0x864191437f8f26))))) (q (q (q (q (w 0x25023bcc283060a 0x189251bc6870d12 0x13242204a398d62 0x28f6027817a9477) (w 0x4740be802f064d 0x29062de88ee947f 0x1c361b886790e19 0x5da521c09112e1)) (q (w 0x1422522c17b005a 0xd5c50d4a478ada 0x146a1abc327064a 0x16244b64a1b9472) (w 0x285e29a8a169473 0x2926016802f0641 0x292e324863f1141 0x8e616280590471))) (q (q (w 0x18ba526c3eb0a35 0x4842864a4f80a2 0x294e1cd83a294a3 0x295635e86d30645) (w 0x295e35e86d3064d 0x296637084e114a1 0x1252dc4790161 0x1b9431547438e86)) (q (w 0x297e2e0852a94bb 0x192c530c6e90c5d 0x1dc2134a638bde 0x1b7c109832694cb) (w 0x29a62f5862294cf 0x54a4edc9db064d 0x1892535c009000e 0x29be1f58a6d8bd6)))) (q (q (q (w 0xc9c28683d10431 0x1324328843e94e3 0x29d62f7862894e7 0x1c5a53bc0310a19) (w 0x10145394a798de2 0x112c4c3877a94e7 0xc1c0a949878792 0xcc150821894f7)) (q (w 0x15602a82c694fb 0x29f211cc1e70471 0x79c11d42c783ca 0x19ce33987008477) (w 0x104a34ec66f0d39 0xec420844138762 0x17c61da85f08823 0xf8a207c3b1081d))) (q (q (w 0xebc1ee43e3875e 0xf7e1d783de87bb 0x8f2298c53b0a61 0x19b4341423d83ce) (w 0x8660f282188cdb 0x86a10ac1e50429 0x79410e421b83ca 0x85e0f28216843b)) (q (w 0x255a341c1e71231 0xebc1f0466f8cde 0x1c0629c8a5887c3 0x19ea47bc11911ed) (w 0x77c117467b8cca 0x137e1d584de845f 0xf221e5c3a70795 0xea41fa43c9874e))))))) (q (q (q (q (q (q (w 0xfe61d483f887eb 0x7fa1fbc3a907ed 0x199c34641ff83ba 0xf1e1d383c68d1b) (w 0x17b2345c6670d15 0x77410045ed8cd2 0x80e0ee82028403 0x255248cc33b12b5)) (q (w 0x1b744b949558112 0x256e36e89f692af 0x29ba4b9c6e114a1 0xa143bc49f78c72) (w 0x12262dc84888ef3 0x28da528c5831429 0x77430a4a378cce 0x1d063a080048c2b))) (q (q (w 0x1239cc7390009 0x1d8413f40058e7e 0x1d863b1827e8e7f 0x112a13fc76704fd) (w 0x1e2422547638f0e 0x1e1e3c6844a8ecf 0x137a225c78f0895 0x1e6c26f47898f3e)) (q (w 0x137e3ce84de8f1b 0x17b23c7c7a90bd9 0x1f0439f45ed8f4e 0x1d8e3e087628e7f) (w 0x1ce23a9c7c30ea5 0x1f0c3b047398f86 0x1d9e3e187668ec3 0x1d522f6c7c30bd9)))) (q (q (q (w 0x1efc3ae47558f7e 0x1dee3df877a8ebb 0x1e323c1c7bf0f05 0x1efc3c7478d8f7e) (w 0x1e6e3dc87b68f1f 0x9fa002c7b90009 0x1e943be427f8f72 0x1e5e3d287968efb)) (q (w 0x1e1a3a0c7a50e81 0x1e943c447878f4a 0x1d663ba87588f13 0x623a5c7750e95) (w 0xecc00c445388a6 0xebe1d780188767 0x623bac8910031 0xec400c43a5874a))) (q (q (w 0xed61da80188763 0x62227c44f0031 0x211400c445788ae 0x1e7e44480188f3b) (w 0x623d2c8790031 0x218400c47a790fa 0x1ede44b80188f53 0x623dcc8810031)) (q (w 0x1f9400c47bf911a 0x1f0e44280188f83 0x623e6c7cd0031 0x5c22d4019900e) (w 0x1f96412845a802f 0x116a006c00d08b5 0x20e43f240138026 0x17c60f585f088b7))))) (q (q (q (q (w 0xe923bac8370ee9 0x7ac1da43a59046 0x17b60f185ec876b 0x1e723c7c1e30f1d) (w 0x20cc3cf479d903a 0x1e9641387a48f3f 0x1ea23d3c82b0f4d 0x20fc3db47a99042)) (q (w 0x1ee641687b88f6f 0x1f023dfc8350f7d 0x20bc3e147c18fbe 0x1f263e487cc8f87) (w 0x289a00cc7fd0031 0x19d430947cd83ea 0x14342b686d10e1e 0x180a3efc6dd0a12))) (q (q (w 0x251c18847e583ea 0x21c53947fd83ea 0x1924322889e900f 0x19641e88440903b) (w 0x862412c4c91047 0x20de19389db005e 0x3400980171075 0xe4c485483991c6)) (q (w 0x276c1c28324908b 0xc4a430c6cf0dfa 0xc1c193487985f6 0x198421f487d8416) (w 0xfb439d48818992 0x221628c851d09ba 0x222646c83bd114d 0x2362446c209064d)))) (q (q (q (w 0x2182448c8a70c86 0x13941d748618d76 0x238e2848921112f 0x143a513c1370665) (w 0xdc1914a59876e 0xf1a3bcc779060a 0xb1c0d04a6f8eee 0x1aac3834a738642)) (q (w 0x135c4bf4a7d8bfe 0x7b43004a7f89b2 0x38c35883211503 0x29fa541c4f909e6) (w 0x254c1894a8580ce 0x88c1148980950f 0xc143bc83249513 0xbac17082868ef3))) (q (q (w 0x2a2e098873a85d7 0x2542546c3870745 0x3c40af49518b46 0x2a3e1138a6881e3) (w 0x94a548c5a50bb9 0x241a549c15d065e 0x93a54ac393026e 0x2a1254bc1df03ba)) (q (w 0x3d40af84f500da 0x119c27c4a858afa 0x3a409d87429533 0x2a6e0af815d01f2) (w 0x2a7609880e902b1 0x2a6c03680670e85 0xc0c1994a9b953a 0x168c2ee4a9f8262)))))) (q (q (q (q (q (w 0x2a42551c56f1543 0x4bc0ac456f8ade 0x2a9e35a8332954b 0x1d3a554c13702b1) (w 0x42409d8005800a 0x95454f80230e9f 0x2a4e549815f02ba 0x8622b9c5731541)) (q (w 0x11d40584aa18536 0x2ab61e386029557 0x1c6a557c2270c49 0x142a38dc3930b62) (w 0xfec47c4ab1824a 0x4c00b87a89567 0x1abc1984ab5801a 0x2ae61128334956f))) (q (q (w 0x239c00680130f6d 0xe361c687189577 0x1b407c83c50051 0x19c4f7402983ee) (w 0x13be27786b6957b 0x260a545c13b1515 0x15ec2f0498381c6 0x19943358708957f)) (q (w 0x2b0e3b983729583 0x143c23a803507bd 0x2b1637081250342 0x142a563c66b0e0d) (w 0x2b2e0928ac98a6e 0x1384370880310c6 0x2b3e18086b6959b 0xda4568c6f50e15)))) (q (q (q (w 0x2b56373872095a7 0x1c5a48ac6e11229 0x13ca56bc2af0562 0x25fa56cc3ab074e) (w 0x2b6e2b7897f826a 0x94256ec07313fd 0x2b7e033815d008e 0xabc1568ab715ad)) (q (w 0xb6439f876c956f 0x2b8e3b1879095c3 0xe2c1984ae58962 0x1ba4200852895cf) (w 0x2b9e1808ae695d3 0x941e387430efd 0x14dc2964aeb874e 0x91c19a4aed89c2))) (q (q (w 0xe9c4d74aef82ba 0x1e44ff49af8752 0x2bce33485fe95e3 0xcda57ac6b30c49) (w 0xcc257bc2af055a 0x19945634af9855e 0x77c0ee8250958f 0x2bf6146870e95f7)) (q (w 0xf0c4ca4aff8cf2 0xdcc4ec4b018cee 0xb64258827d077a 0x1d8c3b687730f22) (w 0x2bfc5638a850ade 0x2c0456c85e10902 0x1dc43cb84b084fb 0x9ec57d82d900f2))))) (q (q (q (q (w 0x17842408aff04fa 0x3a456d427d9602 0x57c0ae8afb0052 0x2c0413e8073017a) (w 0x17842408ac715b2 0x26bc2d287668053 0x1e5c38386770962 0x2b843b787710dea)) (q (w 0x120457f8ac705b2 0x7dc39d40bd8bc2 0x574128812f026a 0x1e2c3c884b100f2) (w 0x1c9c44a427d8ec6 0x9f23b6c85f06e7 0x1db42408ac70b4a 0x2744383427d8bc2))) (q (q (w 0x9f23b6c67708be 0x17843b680bd055a 0x1df43b840bd8372 0x180416c8079078e) (w 0x7740f1827b15f6 0x1db457f80bd0006 0x12c2001c1b90bc2 0x17d435b40bd86fe)) (q (w 0x16002810884f7 0x16c40148add0005 0x1772001c30b0372 0xe00180298372) (w 0x57a084c0490c49 0x17fa13ec06d01f2 0xf0c53f42d98bd6 0xdfe56c84f509f2)))) (q (q (q (w 0x12142fac48b0c41 0x42602381088edf 0x29823b8c45f078d 0x229c46f86510802) (w 0x1e5e2f585fc8ee7 0x180a530c07904a1 0x1c52542c46508d2 0x2baa56dc66b0cce)) (q (w 0x2b3443244f189e2 0x1e42788600959b 0x5740ac86b30606 0x4dc5428adf15de) (w 0x2bee200862895bf 0x143a57fc68f0ca2 0x133421d4b0389c2 0x2c1e03c8424960b))) (q (q (w 0x16b42ef84830e29 0x2bce3328af29613 0x2c2e33c828d0e11 0x5740af80cf0e9d) (w 0x1b842708aca8e9f 0x21ec40288771597 0x49452c4805935e 0x1fec30086e109c2)) (q (w 0x78e0ee81e31052 0x1d3a3fdc9d10e11 0x20140f1830b0372 0x92c2b6857b0b06) (w 0x33c002424b83ee 0x20a601d83ae8e9f 0x57a43bc7050c05 0x12bc213487b80f2)))))))) (q (q (q (q (q (q (q (w 0x160c0f18ade935f 0x2c2a0f1c56d0af6 0x78a4c4c6791312 0xe001824b0372) (w 0xfe40f1c22704a1 0x1243a787830046 0x129c0ae815f0f16 0x1e421384230bb2)) (q (w 0x2c0c29b83b7113e 0x1b8427081250a16 0x15c42c188ad1022 0x2354185857b0afe) (w 0x15b400188871062 0x100c08a879e8093 0x14dc29789150a16 0x2b2444f424b89c2))) (q (q (w 0x5740ac807901c6 0x8c12845d989c2 0xa340d6819293a3 0x145708337051e) (w 0xc0c0368073048e 0x2bbc0ae81590602 0x2af42ee813715ee 0x221c41888d50616)) (q (w 0x64e00180490372 0x13ca0d6c29115f9 0x2bbc22586b508be 0x120454d81370ade) (w 0x20c446a85dd0bc2 0x1240c981b9110e 0x1a3c39040038006 0x7dc03682548093)))) (q (q (q (w 0x138429b892a8327 0x57c023874e848f 0xa3e54b825302ba 0x206c45b8acb114d) (w 0x2b262d8832a94b3 0xcaa56fc0e302b1 0x1c9c52c4aef8b3e 0xa3c03c8acd11fe)) (q (w 0x15b41858583100a 0xa3e2bd80030326 0x201627081250a1d 0x20a2147c1b9051d) (w 0x6bc0ac482983ca 0x2b362cf852a94b3 0x6bc2ee4afd825a 0x2ad64388ab49617))) (q (q (w 0x2c3622f84631329 0x29fa566c3e51599 0x2b642798665008e 0x129c4ca815d04a6) (w 0x57c07c8427161a 0x1e41de825503ba 0x265617b87da83bb 0x1e442d2885f0ec5)) (q (w 0x177424080730962 0xa3c2f0876d158e 0x169442f897e8f23 0x2a5c0ae815f019e) (w 0x2b1c2ee84810326 0x1e423b6c5e10eda 0xa3c001876d00f2 0x1dc422f80bc8edb))))) (q (q (q (q (w 0x1e4c1b98766817b 0x17f23b8c0730962 0xcd23c8c6650cd2 0x1acc1218793826e) (w 0x1dc423185fd0c06 0x27fc03980bd0f22 0x12040c985b10b4a 0x1db457885e10bba)) (q (w 0x167205ec28f0006 0x12c23b6c50d08e2 0x120454d879915ba 0x2b642f085dd161a) (w 0xa3c00181dd152e 0x92a05ec1b9017a 0x77637085d9025a 0x21aa125c0170761))) (q (q (w 0x118c479428f817a 0x1e444f45d988be 0x49428585371526 0x221c418830b1022) (w 0x1dc627086e109da 0x1dc4418c5831361 0x1e1c3d7867a8ee3 0x1764549c29712ff)) (q (w 0x15ec2f0896d0e0e 0x25fa54bc6f11546 0x1c1c2d1829708c6 0x15b42f085dd12da) (w 0x2c2454b88ad0ee2 0x236444388d50de2 0x1ef434547718e4e 0xa3c0dc8770910f)))) (q (q (q (w 0x1cca001c003017a 0x15ec2ee40bd8ba2 0x1dc64d888d8851f 0x2a5e001864510d5) (w 0x15ec3b8c7270ee1 0x77637481dd115a 0x2a5c0ee856d0ee1 0x2074322863f11a6)) (q (w 0x1c2a001c1b90006 0xc43341dd8de6 0x3400987b88ee3 0x27b2460c8c1002e) (w 0xe00187710e4e 0x1a3c29986d10c51 0x109a3b8c6510802 0xc43949ed80f2))) (q (q (w 0x22d45658818952f 0x2a6e2b6857b0b06 0x29c2565c6cb0e41 0x1b84183811513b6) (w 0x13842994a71922a 0x2c3626b84f295bb 0xc587c72711d1 0xf042114b11952e)) (q (w 0x2c562f586009627 0x1f62588c5b11621 0xdf456284af0396 0x22d440c84e10bbe) (w 0x22942b6857b0b06 0x2a5c4618b110bba 0x1eec34547d98006 0x2a3c24386248f77)))))) (q (q (q (q (q (w 0x2a5e11385eb0c76 0x2ba254dca9b0bb9 0x2a6a58bc53709c2 0x1f6400188c31622) (w 0x1f6600780b88007 0x194454dc401087d 0xe0dc80029623 0x142c286847107bd)) (q (w 0x2c6e00481151633 0x2af454e827d0e75 0x2c76009882884fb 0x1434238800d07bd) (w 0x168c3c34b1f8a16 0x5c55d4b218b5a 0x12643904abb91ce 0x2c9625685e09647))) (q (q (w 0xa1a593c5830bb9 0xc8a171c2ed05c6 0x1f3a594c1e903ca 0x1ef43464b2b895e) (w 0x2cbe1f28532965b 0xd8c4ec4b31825a 0x49c00c4b339506 0x100c1254b35824a)) (q (w 0x270c001424b87f6 0x4541d84b3791fe 0x2cee27089149673 0x14aa59ec6f30e0d) (w 0xf8c21e4b3f8802 0x45459a4b4190b2 0x18a41648996966b 0x133421f42c98c5e)))) (q (q (q (w 0x19c42f84b438106 0x10fc01884368be3 0x2d1611387368ce3 0x14325a3c3e3086d) (w 0x13421c4b49822a 0x26d64da852a9697 0x1c525a6c4e90765 0x1cb459b4b4f8de2)) (q (w 0x2ac0d040038006 0x4941c08324966f 0x2d4e03a89ae96a3 0x17d25aac4850bbd) (w 0x19dc2fe45f587d2 0x16bc2ef4b578776 0xfa42104b59894e 0x1dbe3b785de96b7))) (q (q (w 0x19ec1e4877d0f5d 0x19dc1e188f296bb 0x2d7e11683348787 0x1da43b287411516) (w 0x120c23f862096c3 0x1a323b7c76f16c7 0xac0634b658f66 0x172c2944b678192)) (q (w 0x2dae14a81fe96d3 0x2db634786510c51 0x13e257fc6e715fd 0x10425b7c3c501f2) (w 0x36c0c44b718932 0x2dd61e8821896e7 0x2dde0e184af0bbd 0x31c064802b0161))))) (q (q (q (q (w 0x127c02980b88057 0x2dee24b841296f3 0x2df6048811d02f9 0x25aa5bfc59f0a2d) (w 0xef4211496b86c6 0x2e0e33a860e9703 0x2942527c04f149d 0x22c0be4b858b62)) (q (w 0x2e2604383b2970f 0x2e2e29684970821 0x5f25c6c14911e1 0xc825c7c177009a) (w 0xec0be8b91873e 0xf4c5ba4b938062 0x2e5652b861096eb 0x2e5e39a87770791))) (q (q (w 0xc9c5ccc9db0431 0x2e7624d80b89737 0xc925cfc4e30a1d 0x8443064ba18dc2) (w 0x16ac2ef4ba38cfe 0x2e9e2f7860c974b 0x1d0a5d4c4e10a5d 0x112c4428133027a)) (q (w 0x122424748858f16 0x123e27085068913 0x141a5d5c3bd0c01 0x24ba5d6c54307a2) (w 0x16842ee4baf8a6a 0x7841984bb18ae2 0x17bc36b41df83be 0x141c01c850a83c3)))) (q (q (q (w 0x2ed60dc815c9767 0x2b625dbc1bf0bc1 0xc1c4144ad98af6 0x24425dcc321064a) (w 0x2852488c3ab0752 0x15144904bbb8b56 0x48c1e98508977b 0x14b435c850a977f)) (q (w 0xdce47f83729783 0x11ea024c6e50091 0xff43144bc3898e 0x2f1e3728699178b) (w 0x1ada5e4c6450c01 0x1b7c43e4bcb85f6 0x2f360fa8b1490fb 0x14ba5e7c6490845))) (q (q (w 0x7d45e44bd18dd2 0x8525e4c3ad074e 0xf443ef4bd38546 0x2f5604d81788fbf) (w 0xc82495c6e91255 0x14325ebc20b0672 0x13243384bd987a2 0x19c45a34bdb8802)) (q (w 0x6261ad8188968f 0xd6e29684970a5d 0xc925eec4970b9d 0xbec513433d867a) (w 0x245e1b7891697bf 0x11c42864be185f6 0x1db42854be38a16 0x23e620388f88edb))))))) (q (q (q (q (q (q (w 0x2f7a5f2c6850c41 0x16c2964be78726 0x10242954be98a52 0x2fb602c852e97d7) (w 0x9c219ec6db0679 0x2f6236dc0850686 0xdcc42f4bd98dba 0x2fbe1b7831286e7)) (q (w 0x2fba5f8c4b70881 0x1cc442f4bef85f6 0x179a1b9c3731106 0xf3c21c4bf3897e) (w 0xf442844bf5897e 0x13a40704bf78242 0x2fe60a6810d060e 0x24de29889370025))) (q (q (w 0x2faa5fdc4e50a15 0x2fd449b4bfd829e 0x24de043814f0806 0x18425fac4e517b1) (w 0xe4c1994bff8bde 0x1ba420086309803 0x30162738be89807 0xcca603c4e91255)) (q (w 0x2ac0654c09825a 0xf4421b4c0b898e 0x30361fd84b70cb2 0x14ac04384930871) (w 0x10442944c0f829e 0x2f8c2ce84550aba 0x2fde2a48bf69823 0x24be0908539125d)))) (q (q (q (w 0x14b2247c3d1091d 0x2f4c3054c1389ce 0x2f4e35f86d10c22 0x5ea60ac10f17e9) (w 0xadc3464c17810e 0x48437083269833 0xc401c81789837 0x307e22885ce983b)) (q (w 0x1b7c105810d064d 0x308e15082149843 0xcd2612c63d0c41 0x5c3d34c279212) (w 0x22ce4598013001a 0x14ac296840d1699 0x45c3d34b4d8dd2 0xc141914c298216))) (q (q (w 0xb6c1734c2b8416 0x8cc16f827085cf 0x30be3728628985b 0x18ac31686e9081d) (w 0x11a42ab844a9863 0x91e37482469867 0x30d634786e50c61 0x30de1c583911281)) (q (w 0x1d0a61cc03b0429 0x276261dc0ef0206 0x5c3e04c3d8af6 0x1fd63fa800d0026) (w 0x1d1627281150e89 0x30ca61fc9090665 0xc4c38480230e86 0x123a619c3110e16))))) (q (q (q (q (w 0x139c5b4448f8dba 0x1bc44af4b698dce 0x26c2a4817c92bf 0x310e0dd85de9883) (w 0x25c2a74c45895e 0x14aa623c17302ee 0x16544994c498a7a 0x52c55c82009267)) (q (w 0x1da43b287410eaa 0xc4414a870e9897 0x12c28d4c4d86da 0xfda627c14b066a) (w 0x16ac4784c5188fe 0x314e3d9868a91e3 0x223637081271119 0x245259dc5371675))) (q (q (w 0x10045314c558a92 0x24b6496851898af 0x57a62cc5ef15fd 0x1b541934c5b80e6) (w 0x138429b8bd898bb 0x1d2e3a5807c98bf 0x108257dc5ef15f5 0x15b42ed4c6188ce)) (q (w 0x11ce23983dc98c7 0x319639086cd0a65 0x319e36c86c91835 0x31a637885a90e29) (w 0x2cce1de86431665 0x31020efc39303bd 0x29c2635c1d50242 0xdd46154a7189ca)))) (q (q (q (w 0x57a615c3390dbe 0x105c2ed4c6d837a 0xbcc3298270882f 0x1b741e8850e98df) (w 0x287e0dc8a1e98e3 0x31ce11a84050c5d 0x177a510c0e31441 0x12942ef4c758372)) (q (w 0xd0c047817c98ef 0x301e0a68c0698f3 0x77c41e8727103d 0x1e3e1d6878e83bf) (w 0x123a1d6c3ad0bd9 0x152460a448f8a6e 0x207e370892e8bdb 0x209241ec53f180d))) (q (q (w 0x153440348258a86 0x201637088048a9b 0x29a2403c63714d9 0x1b745d6492f8c6e) (w 0x29b63298c2c94d3 0x30825d6c5371819 0xd04633433f867e 0x1dc637387708683)) (q (w 0x2c6a603c63705b1 0x545384b1b8dc2 0xf0e2c283c294e3 0x238a49bc53f126d) (w 0x1b845a848e38242 0x2e4e01c8b9296a3 0x2622606c63b1629 0x1b1431849898516)))))) (q (q (q (q (q (w 0xc1c19f462d8c5a 0x18c631d8a8e867f 0x2c02547c4e51635 0xcec5c94b018b0a) (w 0x17662c285d89637 0x2e4e21e80391681 0x305631f864511a5 0x2c72610c1f51279)) (q (w 0x18dc5e64b1d802e 0x33c0848980979b 0xc5418882af069e 0xbec4c68335049e) (w 0xc424c0c1df044e 0xbec4c0824f051a 0x7418a4981844e 0x26061b982fb1302))) (q (q (w 0x17ac113863b04a2 0x18c43338c2d83ea 0x18c4333898098cf 0x17ac113863b04a2) (w 0x31ee0fe83149303 0x31f6114806704a1 0xcd25cbc1df172d 0x4cc28d4c7f844e)) (q (w 0x320e1f58c8189ba 0xccc115834f16c1 0xcc2642c1df066a 0x188a1a8c34f06a2) (w 0xac415789c99392 0xec30383de990f 0x2141d94c8997c6 0x79436a802f106e)))) (q (q (q (w 0x322e1f58620906f 0x4fc0ad4c8d8bd6 0x324635884f4991f 0x57c0ae80cf15d5) (w 0x4cc28c4c9383be 0x325e328843c992b 0x32660a7814d0f6d 0x14bc29684971291)) (q (w 0x326e32288529293 0x31042d58b8d116d 0x234249ac8a7126a 0x327e2d58c9d8e62) (w 0x18cc46f893511fa 0x4b40a7805b118a 0x21411882cd02e6 0xc6c3db8287171e))) (q (q (w 0x20fc4738209040a 0xc1c36986c90676 0x105c312405b860a 0x153c2998c910b3e) (w 0x105e27c86eb082a 0x2434453853f1189 0x1cc4468857d082e 0x17431a88df02f6)) (q (w 0x9cc10f823500b2 0x206c3db808504d2 0x46408e81211236 0xc1c02d832101c6) (w 0xe8c18586c90daa 0x49c59c405b8676 0x143c215850a882f 0x15d4279442b882e))))) (q (q (q (q (w 0x77c3a18b970896 0x50c1818334921b 0x16144db84f2926b 0x1cd43a681049673) (w 0xa2c101410583be 0x2e1e08e8b869943 0x328e0a6810d02ed 0x306a652c13f184d)) (q (w 0x2e6609086e11732 0x329e2a281d502f9 0x9a44ea82331821 0x1db41ce845914d6) (w 0x1b840be8bb302f2 0x1b2404780070016 0x484104832106fa 0xcec44686d518aa))) (q (q (w 0x202441888a6911b 0x4841048b909063 0x7042f04b918676 0x5ca608c583095e) (w 0x223429c8b9114d6 0x223619d8121011e 0x115c1d7859d0a1d 0xbcc1344b91889e)) (q (w 0xc1c5c880591953 0x1b8419381e90daa 0xf7c2874cab86fa 0x16c42d588c4995b) (w 0x1c9c0da8830995f 0x32ba418c37d1012 0x29b44094cb18e4e 0x205c40689d511fa)))) (q (q (q (w 0x20c46588a5106fa 0x32ac096853903ca 0xcec446854902d2 0xe7c0b948178242) (w 0x32ae5c880851063 0x82c19381e90daa 0xcec09086e1067e 0xcfe40b837d111a)) (q (w 0x7a436a83071955 0xcec09086e1064e 0x20c2655c37d111a 0x20c609088170676) (w 0x61c22885611959 0x32b637084e50e8a 0x48437088371721 0x160c3e3483783ca))) (q (q (w 0x21465688369963 0x205c19f8cab1062 0xcec090837506fa 0x16a19fc549111a) (w 0x23fc474405b8656 0x20c60dd85dc902f 0x484192805b102d 0x1c9c657854b0dc2)) (q (w 0xbcc1d183870a72 0x160c404405b8676 0x177465885df095e 0x16c0d881c703a2) (w 0x14e42a48727195e 0x32bc2ee405b867e 0x152e39388d0867f 0x14e445c8cab9482))))))))) (q (q (q (q (q (q (q (q (w 0x8c4134405b80b6 0x9c436d8836995b 0x82c1be888d0676 0xe7412f817c8db7) (w 0x1b6c04d8a8e873b 0x16c1ce820b04e2 0xa1a1cec1210676 0x116404282e7195a)) (q (w 0x1b54183876d1722 0xdec1ba837d03d2 0x4843708321064e 0x116602d888d0676) (w 0x96c36dc39f02f9 0x16c19d812108b2 0x2ee43808a7a906f 0x5e402c8837064a))) (q (q (w 0xcec09086e104b6 0x257241bc45900b6 0x14341d783df010a 0xc9436a830717c6) (w 0x223419d81210dc2 0x116410581e500b6 0x99c36d488d906e 0x116441b888d073a)) (q (w 0x16e02d833b0242 0xe760da81bb0f8d 0x116637385c70a65 0x2a3a26fc55909bd) (w 0x14aa2acc11510fa 0x28ca36dc04d00a2 0x1c5241bc6e90802 0x24b237bc6f70b66)))) (q (q (q (w 0x14622dec1390b7a 0x1c5a2dac1390b6a 0x1e141fb488d920a 0x16cc2dc89408f0b) (w 0x190c2104a3383be 0x1af4368850e94f7 0x177c23085dc9723 0x28de0ef8a36995b)) (q (w 0x1cd2544c1df1511 0x77c39c473583be 0x29fe0ef8a7e8e73 0x1cea3a1c1df0e85) (w 0x77c3a0473b83be 0x1da60ef87688e83 0x1d923b5c1df0ed5 0x77c39f476583be))) (q (q (w 0x1d860ef87608e7f 0xdfa13fc1df04fd 0x77c4a0437f83be 0x2b860ef8ae09283) (w 0x13c213ec1df04f9 0x77c00244f183be 0x1d3e0ef874e800b 0x2a2a575c1df15d5)) (q (w 0x77c5b04a8b83be 0x22160ef888496c3 0x30ca61bc1df186d 0x77c61d4c3383be) (w 0x77e0ef8c4a9877 0x17f2625c4a71281 0x8ba1ddc9410776 0x173a3afc7410ebe))))) (q (q (q (q (w 0x193457d4cb38aba 0x32d632c895695f7 0x1ed265bc7410ed1 0x32ee3458cb98e76) (w 0x1aa265ecc3b0895 0x1d1a65fc2a30536 0x1d5a03fc07f0e6a 0x2eaa660c2010e82)) (q (w 0x4c3e14cc38bd6 0x33164668017001a 0x1082663c7430895 0x1f02664c4a707ce) (w 0x332e1918a49060e 0x333619a86b30c45 0x333e11583911319 0x26e2668c1f50629))) (q (q (w 0x1b6c0ba49b983ce 0x1e842c64cd3829e 0x104429547a18ec6 0x8c6604cd5969a) (w 0x2df2660c3110626 0xc4c42e4b7d8676 0x335e38586af0de2 0x250453c82b71319)) (q (w 0xd9c2c28575186e 0xf9c28b4cd986da 0x10343174cdb8b72 0x259266ec6e9046a) (w 0x33c08249658a7e 0x169c2d0878a99bf 0x16240808a0699c3 0x339615380ae99c7)))) (q (q (q (w 0x1422673c3b9198d 0x33a61e9811f0a92 0x33ae37081270a1d 0x33b617d813f0665) (w 0x24f2677c1390a31 0x192c3154cf181c6 0x33d60fa825499e7 0x25ca67bc64f0c19)) (q (w 0x2e3c1928bb90daa 0x18a267cc6e10242 0xfda67dc62b00ba 0x94a67ec78b0f06) (w 0x3540be4cff844e 0x89c4c64d0182f6 0x341611389de9a07 0x28da683c5b11989))) (q (q (w 0x342638b832b0b6e 0x56a685c1b702b9 0xe4c19b4d0d81f6 0xcda688c2271a1f) (w 0x31545cc4d138e26 0x315608f8ca69733 0x16a68ac36710f1 0xf943164c6b98d6)) (q (w 0x346610f87369a2f 0x1c1a3c2c7430f09 0x1dac4434d1b8de2 0xcd435a89e2910f) (w 0x87c1f289f49a3b 0x182a68fc62b0c52 0x146261cc60d1872 0xd8c51c4d218286)))))) (q (q (q (q (q (w 0x28f602c8a3c9a47 0x34960a6810f02f1 0x35e01c80d70761 0x278a4f0c9e10661) (w 0x7fa693c13f154e 0xa5c2ff4d298046 0x52c50d4d2b8526 0x1d543b24a1b87e6)) (q (w 0x1bcc2ba87069a5b 0x34c62a28b8e9a5f 0x2bd61138af50661 0x34ce35c86c90645) (w 0x2fb269ac07904a9 0x1dac3de4bed80ba 0x1c2269cc68d1a6f 0x15c451b4d3b8de2))) (q (q (w 0x34fe2d485da9a7b 0x67a543c0fb150d 0x46c0bb4d4196e6 0x3516040817a9a87) (w 0xc42523c3b7148d 0xef427b4d4783ea 0x3dc0738b609a93 0x35361c38ac89a97)) (q (w 0x3216073836d1909 0x17f26a7c57b1665 0x239a5b5c60116d6 0x1cc4466872711fe) (w 0x239e0738cc6919b 0x21c26a8c2fd0621 0x2b9c5704871919a 0x2b9e0968518919b)))) (q (q (q (w 0x354e2d686870e29 0x35563a1877f0795 0x2c326abc989196d 0x35661de8b0d8aea) (w 0x18926adc73f0f55 0x2b8c2594d5d9512 0x7dc1e286008967 0x8a41f9880695c7)) (q (w 0x109c23285e08453 0xadc3b54d5f8956 0x358e26585e69ac3 0x35963b282250e75) (w 0x359e37985570e0d 0x4ce099813d0e85 0x35a637a83670e11 0x279a6b5c28d1281))) (q (q (w 0x15e42f049e78b06 0x1140218d1c8af3 0x1d843ad4d1d827e 0x167c4774d6d845e) (w 0x35c601885089adf 0x3002504c1231411 0xe4c6814d73825a 0x35de10f83369aeb)) (q (w 0x2c926bcc6ab0c45 0x5244784b258afe 0x286e1168a1a91e3 0x35ee15982bb0c45) (w 0x27926bec11f02f1 0x14fc5ea4d7f836a 0x36062bd870a97ab 0x25026c1c65b0439))))) (q (q (q (q (w 0x129421c4d85855a 0x350e0e38d429b0f 0x14ca493c3bd124d 0x40c39d4d898daa) (w 0x36360f6893c9b17 0x145a243c487169d 0x15d40ee4c5198a2 0x364602582509b1f)) (q (w 0x32861288ca104a5 0x2e5e0108419172d 0x24026c9c705062d 0x132421b4d958322) (w 0x29ca6ccc6511b2f 0x71c19d811906fa 0x274600e89d094e7 0x366e00e802304a9))) (q (q (w 0x367633586690d6d 0x23526cfc6511869 0x1be41c647918f22 0xbec0f78614871b) (w 0xd3c38c461583ea 0xa341274da18df2 0x1a3c2f78c2e9b47 0x15d43c54c2f8c96)) (q (w 0xd9c6a84da58b0a 0x40c0f9893c9aa3 0xd4e1a986b69b4f 0x367c3f84da98662) (w 0x36b619d83209b57 0x36426d7ccaf11a1 0x36460a3851b008a 0x146a019c0331845)))) (q (q (q (w 0xdac18b4147828e 0x50c28d4c2383de 0x36ce233867a9b63 0x1a3c6794db58e1e) (w 0x189a679c6e50bde 0xa5412a4db7844e 0x51e1f681469b73 0x23926ddc77d0ead)) (q (w 0x36f646d88d519e6 0xfda6dfc64b0c15 0x17bc6df43f7844e 0xe5e43883969b7f) (w 0xe02143c871050d 0x21c44ea438190e2 0xdde438837693ab 0xbaa006c8710019))) (q (q (w 0x21c400942eb90e2 0x5e43880168027 0x2d4258fc871163d 0x21c41714b5190e2) (w 0x92e438824a85c7 0xb9a49bc871126d 0x21c458e42e790e2 0x21c643889b8963b)) (q (w 0x20d24dcc3011b51 0x79c419883f19e6 0x2b3e37a8ace9b53 0x37060e381d5101d) (w 0x203a6e1c6df11ed 0x1fb442d886914e6 0x2b0e39f8ac29b8b 0x2aea6e3c6af0e11))))))) (q (q (q (q (q (q (w 0x1efa25ac4bf096a 0x372600680170026 0x372e24284810841 0x2e526e6c72510d1) (w 0x2e56105865b0dbe 0x327a6e7c72710a5 0x16ac6e64c9f8e4e 0x1e7264fcc9f10ea)) (q (w 0x24ea3cec00d002e 0x1a5c390493b8d72 0xc4234bc6cf060a 0x193c5ff4dd18d5e) (w 0x37466e8870a97ff 0x306648e8c19100d 0x4fc6e9c1b302b1 0x375e39388689bab))) (q (q (w 0x2ffe36f820b17fd 0x376608581170f85 0x376e0ea81c91005 0x23446eec73110e9) (w 0x37866ea881a9bbf 0x57c2ef80611b0d 0x2e3664f8b8c9b0f 0x623ccc7990961)) (q (w 0x327e00680170026 0x1e726f1c6f30ab5 0x15f440d479d8026 0x379e159822e9bcb) (w 0x30ac32e82e704e5 0x2141344de98416 0x360c1384deb8462 0xefc6734d8384d2)))) (q (q (q (w 0x3a407c874299cf 0x37b615d868a81d3 0x2e326f7c461084d 0xa541884b8d9482) (w 0x118623084209be3 0x37ce40780f50fd9 0x37d615d82971585 0x21ca6fbc6930c55)) (q (w 0x72c1d14df98e4e 0x37f62bd84f49bf7 0xe0608c83810641 0x11ca6ffc0e90895) (w 0xe6308860d0072 0x11ce36286c9064e 0xa1a700c6af0e2d 0xc941908305040a))) (q (q (w 0x38162d4832a9c07 0x1d7a703c2b70e2d 0xf3c3074e098086 0x295401c4e0b8cfa) (w 0x1a143164e0d97ae 0x1ae436286109c1f 0x384e15f823c9c23 0x21a270ac73110e5)) (q (w 0x15d44a04e178e5a 0x17dc27b4e198b0a 0x2a361b18a8c8bef 0x25026adcd5b0cf5) (w 0x31442ed4e1b95a6 0x1841f2843a98a3 0x27a607d89e89c3b 0xfce1f983f1198d))))) (q (q (q (q (w 0x383a65bc22d196d 0x34b41004e0f87ca 0x18560f986149a5b 0x299270fc2d304a9) (w 0x7d42ff4a65895e 0x388e62287ca9c43 0x316a4d9c1c31365 0xe9c6734e258386)) (q (w 0x389e348862c99cf 0x38a61ea82130c21 0x363264dcc9b11b1 0x82c7064e2b8202) (w 0xff47134e0d8672 0x1a3c3488aba9c4f 0x2f163488bc49c5b 0x383a16cc63b05b1))) (q (q (w 0xbf46ae4e0f843e 0x237a6aec6b305fe 0x2e9a4c0c1f51302 0x12a42ef4ba78c96) (w 0x19e033815c9c5f 0x2aaa718c1ef0621 0x11e46724aab806a 0x30a608d8c2899cb)) (q (w 0x2bea41bc53b106d 0x19647054afb8dd2 0x389e3288e269c17 0x31aa278c46509e1) (w 0x14e46924c6b8676 0x38a636f8e289a4b 0x29fa5e2c6511789 0x136c2da4a7f8756)))) (q (q (q (w 0x4161b981048b6b 0x337a67fc63f19fd 0xea43c24cdf86e6 0x2e5e1d48b968f0b) (w 0x380a6f4c3391bd1 0x1b842154b299652 0x261e1d389868857 0x1a5a67ec3a919f9)) (q (w 0x1ae423946978d92 0xea61d483f288e7 0x321a1f9c6df1c19 0x29fc4864c878456) (w 0x18e631c8c8c921b 0x338a5cbc045172d 0x7a434b4c8d86de 0x338e03c8c8e8d2f))) (q (q (w 0x10ea701c4910c51 0x7cc18a4e0d87fe 0x574030843a9c67 0x213431b884e9c6b) (w 0x18fc464484d982a 0x18fc3f8484f9096 0x18fc46f4c158fc2 0x11ac1ee4e3790a6)) (q (w 0x18dc46f44298852 0x24e4464446b91b2 0x20cc31b88349273 0x190c31b88a09c73) (w 0x227c31e88d29c77 0x1a3c52e4e3b9c76 0x29760f381eb107e 0x4c00b800d0769)))))) (q (q (q (q (q (w 0x38fe20d85de9c7b 0x256c720c0370a11 0x6d43ee4e4387b6 0x17bc32689569c8b) (w 0x33de2f78cf68c9b 0x256a723c56d143d 0x1da2724c5ef041a 0x251a725c36506d6)) (q (w 0x251e0fe8c7b0782 0x22343428d171a4d 0x345e09f8d77027e 0x1d6c26e8d9d0ec1) (w 0xa4c1a7822f0ebe 0x21e4159801f1a3a 0x24f46768335191e 0x8be09f837305f6))) (q (q (w 0x14726bbce0f1259 0x383e0a583350096 0x116c0098017075d 0x108a726c3db07ae) (w 0x4f40334e4f88be 0x7d40f781de80cf 0x146209ec37305f6 0x1d3408341df89b6)) (q (w 0x74083c3730e6a 0x348626e8d208e9b 0x39461c882211319 0x102c31984a100bd) (w 0x2ae60a58ab88817 0x28863fe8a21062d 0x392c07580fd0e81 0x395617d8d469ca7)))) (q (q (q (w 0x2e6636386c91731 0x309a72bc0fd18f5 0xe3c6b64e59844e 0xbec11387929cb7) (w 0x31fe17d8c7e9cbb 0x397e1a1809b12b9 0x228272cc1491cb1 0x14723ebc7d7095e)) (q (w 0x398e1f58e618292 0xc8a732c13f18fd 0xe6a733c339040a 0x1f921cdc2810506) (w 0x6c456f47e5876e 0x7dc1e086009cd3 0x136c4754e6b8c8e 0x39be25b843e9cdb))) (q (q (w 0x27d2738c22713e9 0x4a24fac22707d6 0x1dc3e94e7381aa 0x39de22d83b29ceb) (w 0x1da273cc3b716d5 0x287c7224e7b8716 0x16042f04e458bba 0x6e43fc45818956)) (q (w 0x39fe0da881a9cfb 0xaa740c1b51005 0x6fc480402b8166 0x1f740e087c48167) (w 0x3a1669081069d07 0x141a743c0970871 0x2f62744c3d10a92 0xcec67c4e8b8a92))))) (q (q (q (q (w 0x4ce03681329d1b 0x2802078c06d01e1 0x2b6c4724e8f80da 0x37b66f6871495b7) (w 0x14221ccc6ad0732 0x6e43f14e918236 0xf9428a8e349d27 0x1b5c18d8c708a2b)) (q (w 0x79c72f88269c6b 0x199c31c88da9cbf 0x1d9c15b8b649d2b 0x2d9674a863913ee) (w 0x109421080210795 0x1ce426e8db09d2b 0x1094010807b0e92 0xdcc1f58a1b0842))) (q (q (w 0x1d26365863280f7 0x36c607b80e70e85 0x3a5e32e83d10875 0x21aa74cc65d12ad) (w 0x218a74dc86d0c6e 0x204274ec86b0c86 0x18f44314e9f8c86 0x18f44534ea190da)) (q (w 0x15247484ea391be 0x3a9608f8bd29d23 0x3a9e2208051086d 0x2932754c91b0ff1) (w 0x49c3e04aa7954e 0x12dc260800c9d57 0x2c4e0378b129d5b 0x3252757c0250845)))) (q (q (q (w 0x7346b14c9589ba 0x28a419786269ac7 0x28a4389851c9d63 0x31ca759c13f1a4e) (w 0x31ce36886c70caa 0x209e4198643104d 0x23a2419c0cf020d 0x14ec2944eb59482)) (q (w 0x388446a4eb78b8e 0x100432a862e91ab 0x3ae65b48eac9c43 0x14a2093c12714cd) (w 0x188a75dc4e10a6a 0x3af633486670c7e 0x14a253ac69114e9 0x6ac52c4ebf8d7e))) (q (q (w 0x3b0633883ae94b3 0x309633486671849 0x3592761c0f70e75 0x15dc0834d658442) (w 0xdcc39d878b1b4a 0x5fe0bf83549d8b 0xd562848ea50a0d 0x3dc6b28a8b0669)) (q (w 0x18a2752c2fb01ce 0x6124ccc62b1332 0x1ae42964185850a 0x5745988424850b) (w 0x4bc09a87429d8f 0x1cc636412f8896 0x3b260db87ca826b 0x14a20c2c0150309)))))))) (q (q (q (q (q (q (q (w 0xab412a4ecb87f6 0x280e0fa80791406 0x30e630682a11871 0x3b2e2e2853b1d95) (w 0x56c03c81b31011 0x1cc6854ecd82b2 0xebc1258d989d9f 0x4c00b800d1b92)) (q (w 0x191445d4dc98a76 0x18ca424c8491186 0x3b4637485290da2 0x3b4e24880130821) (w 0x3ada75fc6b91d7d 0x19641f14eb78dce 0x173a76ac439087e 0x158e295852f0ac6))) (q (q (w 0x3b5e1e8865d0c1d 0x3b660ae801d02b1 0x33ca064c1d70191 0x141a76dcc2f00ba) (w 0xdb47184edd8b2a 0x1b7c20b850a9c63 0x1040108a7e9dbf 0x5640af84f909ea)) (q (w 0x1b840928bae9dc3 0x1b2436a8528975f 0xec41d985289dc7 0x1e9c40280189dcb) (w 0x3b9e2b6857b0b06 0x2ce07180b31669 0x2c9a774cb8d10cd 0xce46544eeb8b56)))) (q (q (q (w 0x79c0f5862e9953 0x20b437484011ddb 0x10dc5f68ec09ddf 0x1004374883d0a7e) (w 0x1e044dc876097db 0x93a4dcc3f514fe 0xa460f882d90522 0x1ecc19a83010ec1)) (q (w 0x2e344dc868d0212 0x23ae2fa88ea85b3 0x3bba230c46508c1 0x15b438749b98ca2) (w 0x165c0d04ec18a12 0xedc2fd8ec09de3 0x2d6e5b18b5a9d83 0x362a2ccc59917e5))) (q (q (w 0x543d44b6381de 0x13d25f9c0110016 0x32d26c5c0ef09b2 0x620f5c1eb03ca) (w 0x1c9c5f94cb586de 0x16c4398882e9de7 0x2fcc779883f11de 0x3bce39387b6905f)) (q (w 0x3bd62ed81ab0bc1 0x176a77bc9d709e9 0x15c459e4ef98b5e 0x3bee2cb8508967b) (w 0x7940f4833b1835 0x306e2cb8bae83d3 0x3bf62ca858f08b5 0x4b4600c2fb1801))))) (q (q (q (q (w 0x3b9429e8d069dff 0x341e227845308ae 0x141a780c0791a19 0x2cd42874f038dc2) (w 0x2cd6370856d0b06 0x3524301830f0ff5 0x30a428447fb877a 0x15dc6628c9f0a8a)) (q (w 0x3bea782c56d0ae2 0x17145f44efb8a8a 0x3c262e08be89e0f 0x2e7a785c6ad0a35) (w 0x36e43844b9f8dc2 0x14326dcc37105ae 0x4845d04f0d823e 0x3c3e2c48b329743))) (q (q (w 0x3c4604580810f71 0x351a789c0e70e71 0x131455d4f15940a 0x42452644bb8976) (w 0x3b5c66088a71d46 0x237c11f88950be6 0x1b7433a8ba6898b 0x229c2a487de9daf)) (q (w 0x38dc544862507d6 0x7d446c8ed711be 0x1aac44a88e510a6 0x1c3c14a81ed0e16) (w 0xea465785168fbf 0x237c26288d90cee 0x1aac357851311ca 0x7b438586f30d5a)))) (q (q (q (w 0x1f7c3878675052a 0x3f407580f30ff2 0x37441858cd701c6 0xdbc5698c8d116e) (w 0x332462844c58b06 0x1ce43c58ce10f02 0x17ec33b8c4f0e76 0x185c44a88e50bf2)) (q (w 0x236436e8cf68a2f 0x1fe43ef84c50a2e 0x38c07980fd01d6 0x1ab437981ed0cea) (w 0x37443878cd70d5e 0xdbc569870b116e 0x13161858583191a 0x23a228bc92709e5))) (q (q (w 0x15fc2f045f9938e 0x101c53a47df8956 0x38b425b8cbe924f 0x322428649c7963a) (w 0x322601d8e4098a3 0x33265ec83d117a5 0x294a66bcead0881 0x294e1408283053e)) (q (w 0x24f2670c0e70ebd 0x15b46e84cf781e6 0x39062a281ed1912 0x10e406a804d02a1) (w 0x92c55d84b50a62 0x138441f89330b1e 0x337442944b58a6e 0x18d475186490bde)))))) (q (q (q (q (q (w 0x3b7455d4ed7914e 0x13842e285c11c9a 0x8343db4edd8dba 0x229c3248ed710a6) (w 0x361c57e81589daf 0x24f47544afd837e 0x22dc62f80e303da 0x1edc2018afc9b0f)) (q (w 0x217409281151036 0x55425a88d119e2 0x14dc36e81ed1b0e 0xdc071848f07a2) (w 0x21ea247c8b718be 0x206c24788a70366 0x22dc105812510a6 0x24f442e44b581c6))) (q (q (w 0x38c0f687f9096a 0x12d449e891a896b 0x31a25ac1ed01c6 0xcec05083a11872) (w 0x7540bb81750686 0x3b4c204849b10ea 0x163c2958b4d1c9a 0x2f8c285883f1dba)) (q (w 0x1824302848f18a2 0x14e4286803b1932 0x22dc36e84b509c2 0x102653188de8743) (w 0x108c10f822707ca 0x184429864904a2 0x246e0bb81750686 0x6c40e889c1114d)))) (q (q (q (w 0x15b41db81ed1236 0x143401d8c990a16 0x229c36e84e10a72 0x22dc24784b510ea) (w 0xe861d088d10bf2 0x14bc2ae84971c99 0x246e37484e1169a 0x1b5c2af89271c99)) (q (w 0x3b5c374891b01ba 0x1b74270883f1d46 0x217257ec6050076 0x1e2c105873b01ce) (w 0x1a425585a510a6 0x3b642f085dd00f2 0x2254472815902ba 0x123c285856d114e))) (q (q (w 0x12d427081b9025a 0xe843fc88b70dba 0x82c03c88529873 0x6cc42e815d1b0f) (w 0x7b42cb881b19ee 0x1782769c6dd0a16 0x6e42b68c39094e 0x142c0968ed311a2)) (q (w 0x12d4270848f114e 0xe843fc88b70dba 0x1aa44ca87329873 0x126424e852a9da7) (w 0x1f6c25e8ed29e2f 0x108456685da897b 0x2c436d80c4959b 0xa0417282cf19aa))))) (q (q (q (q (w 0x2c7434e85930aba 0x2b342528ed31e2e 0x1bac2e88b530fb6 0x2f8c1d087f9114e) (w 0x2bf42b68609076e 0x246c2fc848f18a2 0x1434285803b1872 0x22dc36e84b509c2)) (q (w 0x361c42e42e5907e 0x206c1f28be10846 0x234476e85970a56 0xedc57e8c3905ca) (w 0x1384286850b18a2 0x229c25a88b70dba 0x17e41d087f9091e 0x2b3603c81e285cb))) (q (q (w 0x12ac2aa80cd198d 0x1edc034806f094e 0x10342118421163a 0x1ba429983e5080e) (w 0xec1db889511ca 0x26140ab8c8495fb 0x82c42e82fb127a 0x239403c806f10a6)) (q (w 0x30e646f81ed112a 0x1eb43c5867b1679 0x39c07b836d0e76 0x214a3d6c93d130a) (w 0x1eb442e820b03c6 0x108c25384ab07de 0x22544728c39084e 0x237c1db85f303da)))) (q (q (q (w 0x14d446883d715fa 0x229c1d087f905ca 0x1eb645b84e1091e 0xbe418c831110b9) (w 0x127425e43198dae 0x6740e58732897b 0x6e42ee85831036 0x234425e8b1d0ace)) (q (w 0x1824375859f0fb6 0x2bf646883b716a6 0x12f458e85650631 0x1eb42908afd06c6) (w 0x138437581ed16a6 0x12d424788a70dba 0x23442fc83a10ff2 0xf5c30283b70a6a))) (q (q (w 0xb9445b84fb0c12 0x38b418489748633 0x1ba4531862910e2 0x60c36780e0897b) (w 0x147c2038b1d12b2 0x24f4079881b097a 0x214c105820710ba 0xc647518ed70c92)) (q (w 0x7b430283d709f6 0x123c45386dd09c2 0x17e41d087f9096a 0x206a18cc8b705ca) (w 0x24f455d80f30b26 0x82c25e885d080e 0x36fc42982a30cfa 0x3a8c76b86490bde))))))) (q (q (q (q (q (q (w 0x12f645386dd03da 0x2504429822114c1 0x178442e84810416 0xdbc2c083710bba) (w 0x7b444a88e5037e 0x25040dc8d5e89f7 0x94469a82ad051a 0x1a44f7428d80f2)) (q (w 0x12ac3c5873b0a3f 0x225447281b90bc2 0xc5407380f708fa 0xa34429820b10ba) (w 0x206c2c98abb08fa 0x1c3c37986f509f6 0x239433a8707139e 0x15b445381ed112a))) (q (q (w 0x12d436e8b03097a 0xb9429a88d10632 0x17e424783a10ff2 0x11c0ae428d916e) (w 0x39c76144fb80d2 0x1a343da84fb127a 0xf943128621056e 0x17742cf85f50a66)) (q (w 0x2254105885d0372 0x14862b684e103da 0x214c03c81ed03c5 0x17a46df88df0a42) (w 0x12f4146860b0d8a 0x234436e83191606 0x17e425a82e50a6a 0x1fe424788a7116e)))) (q (q (q (w 0x2cbc310428d8742 0x3b4c2ee86850b3e 0x17a446f85e1095e 0x182c6df81bf0d8a) (w 0x166c23b846d1036 0x229c27086eb051a 0x1b7458184bd0ada 0x14d44688319096a)) (q (w 0x123c1d087f905ca 0x39f2146c8b70bf2 0xb9429a88d10742 0x196c4294319916e) (w 0x1ba446f8635159a 0x1fe424788a703da 0x355225ec28d0742 0x108c0ae8025019e))) (q (q (w 0xf9403c887b18fa 0x167c32d853310a6 0x22542f085dd0956 0x229c2f984e103da) (w 0x23441d087f9091e 0x15b431a82e50a6a 0x1b7414686071606 0x12f418c84b5116e)) (q (w 0x12d603c8ec68633 0xa34325831911bd 0x6e409689fc851b 0x234424788a7051a) (w 0x1fe445b82e50a6a 0xdb45b043198742 0xbec4c2834f071e 0x56403780e717be))))) (q (q (q (q (w 0x214c105885d02ba 0x225447281b90632 0x1fe424788a703da 0xb9429a88d10742) (w 0xc66146812d116e 0x12f617d821f0669 0x82c327885d0c5e 0xa342918525025a)) (q (w 0xc6446f85ef05ca 0x148603c8bb48633 0xa34096831910a6 0x1fe4172853511a2) (w 0x22dc24788a70742 0x166c2c9800c851b 0x280c1b38ae085cb 0x15b46e889b31a6a))) (q (q (w 0x148c2008c89114e 0x326c46c81ed11ca 0xa2410d885d025a 0x144c4298003042e) (w 0x1f6c0d880c08633 0x2de42b689b30bba 0x13842948c890b3e 0x229a060c02f025a)) (q (w 0xc6406085370a42 0x86c10b82810536 0xb1c42985130006 0x662060c6e9025a) (w 0x21d42c981c716e6 0xa7c6e8836f1036 0x1c0442e82170506 0x322401d80370ada)))) (q (q (q (w 0x3043fc85391932 0x28c2060c2c703da 0x3218cc6e9080e 0xe8664485950b1e) (w 0x2f8c5d780e31d99 0x4b427085951266 0x3c0a247c6e10a6a 0x2aec41b858f07be)) (q (w 0x326410d87f9091e 0x234429a83190742 0x30642984e10182 0x3c0c247c3b71819) (w 0x181629a88d909c2 0x6cc56f848f0a19 0x1b8430285971036 0x7b464c821b0ff2))) (q (q (w 0x214c09688d909c2 0x123e29a80c111be 0x124424c8663197d 0x1b8475f8ecb042e) (w 0xe8428685c50d72 0x14d4247803b006e 0x123e06084e10dd6 0x214c46c898110b9)) (q (w 0xc3fc40c18182 0x181628987010933 0x2344429803b0182 0x126410d40c1891e) (w 0x123c46880c11932 0x237a060c8530a26 0xedc495848f962a 0x1fe429c87011632)))))) (q (q (q (q (q (w 0xc2c37080031d52 0x138428981ed0436 0x30464d885311b2 0x126645b85f9051a) (w 0x14bc296855d17b9 0x14e4644850d0d72 0x181e01b803b09c2 0x206c310c36f1ba1)) (q (w 0x157424b8abb0b36 0x15b435c852f0a5a 0x13840f68c890a1a 0x2aea331c0370076) (w 0x279c40d47ad9786 0x26062cf8567033e 0x1eb424f84930189 0x167c5bb87db1302))) (q (q (w 0x1f6c5ce80c4893f 0xf9458384a5095e 0x1ae427e849f0a66 0x127e29b88a709c2) (w 0xd9c57081c3137d 0x23946e88d351406 0x229c24f8b030ada 0x181c3fc86630a6e)) (q (w 0xa2414d82a3053e 0x181442e82170502 0x1c017803b006e 0x23640f685d10932) (w 0x30464d82c710a6 0x85e45b85f9051a 0xe8428685c50509 0xa1629a84e1006e)))) (q (q (q (w 0x2aec3db85c517d5 0x14342ca858f022a 0xa1410d86e11e06 0x237a142c53509c2) (w 0xb1e41f8b4d181a 0x6cc499887b114d 0xb1c2e285c1163a 0x38c75481251036)) (q (w 0x214c46c84e103da 0x1b8418583b70a6a 0x2344142803b0436 0xa342fc80c1042e) (w 0x14c458e42c7916e 0x2f8c58c858f0743 0x86c37082c70a16 0x234429a82850076))) (q (q (w 0x13842fc80c1042e 0x2f02060c28d116e 0x85e27085c10b1e 0x61c0d081cf10e9) (w 0x123a0e7c7b701c2 0xf3444881cf081a 0xa0c14f82a1163a 0x14bc296821d092e)) (q (w 0x1ae436086e10a06 0xec1db88d903da 0x2c620e7c21709c2 0x85c0e78be30742) (w 0x1eda0e7c03b09c2 0x14b420186c901c2 0x85e2ae85610a56 0x86e46f846b1629))))) (q (q (q (q (w 0x236427081ed1256 0x173c2964285876e 0xf7c35c844d08a2 0x13840e782851632) (w 0x350440d41cf8076 0x87467b8283053e 0x140c228847510ba 0x7b458c83df0dc2)) (q (w 0x33dc40d42858076 0x2dcc0cfc19f058f 0xec64c87f903da 0x159c5f487b68743) (w 0xa841d0819f01b6 0x217410e8283053e 0x7b435c86e10a06 0x138401d8c990ff2))) (q (q (w 0x157458b821a833f 0x7b410d428391b2 0x96c31643a191b2 0x1954249849d087e) (w 0x92c58e83a1162e 0xf340cf850b0506 0x73c64c87f9050a 0xedc27081ed107e)) (q (w 0x194c317419f8076 0x17ac3c988df043e 0x148c30086b30bd2 0x1eda0e7c3b70a4a) (w 0xacc206875f019a 0x289c2998ed909f6 0x173c0dc81370f26 0x237c37488d1112a)))) (q (q (q (w 0x7b430086b30bd6 0xec1db823f09c2 0x113422881cf0ff2 0x1fe4453889107be) (w 0x67c29c85370a6a 0x67e01d88d903da 0x44c42e82c70ff1 0x10343db8417021e)) (q (w 0x7b441f86e90a5e 0x67c280803b09c2 0xedc46c81ed0436 0x22dc2fc828d0182) (w 0x86e10d88d8839f 0x206c0d98adf033d 0x1fe46c6885d024a 0x38c0e7812d1932))) (q (q (w 0x17e445b803b033e 0x2e420cfc0c1051a 0x1edc710855d01aa 0xbc026825b1576) (w 0x10dc21e84b70982 0x1ba41238401162e 0x18d4448846b0a6e 0x38c10b8508839f)) (q (w 0x70c0ae815f025a 0x13242608abb11a2 0x85e2708437096e 0x96e140866f197d) (w 0x874141c6e11691 0x85c200843104b6 0x2243fc87db0f6e 0x184017809b0132)))))))))) (q (q (q (q (q (q (w 0x178210bc66109c2 0x70c49e822d09e2 0x9c439983430ff2 0xa0c42e821d0536) (w 0x1bac0f687b7019a 0x96e10f88d111be 0x1df46e88e4b1035 0xf1c42e856d0b26)) (q (w 0x96c00d82091912 0x189448e8467056e 0x2aec2f586010bfe 0x133426088df0fb6) (w 0xfec2008403094a 0x10f42208a3b07ca 0x7b44728661042e 0x67c0e788d909c2))) (q (q (w 0x22dc2fc828d0182 0x35ec4ef4217882a 0x134138425b8456 0x194c20682350a5e) (w 0x2a2c6e942858dd2 0x18041e0825b0eca 0x237c2f5889511ca 0x19e443a82f3050a)) (q (w 0x1edc40d8a7d15a6 0x45418e81250ada 0x33c442e8ea91e06 0x13840f680e3006e) (w 0x67c0e78217114e 0xa3446c88b70182 0x72c4e0425b8bf2 0x5f43fc42858362)))) (q (q (q (w 0x177435481b904ce 0xb1e2cf8493093a 0x189448e82b71a71 0xf9420388df0bd6) (w 0x1aa21d0c47d11ca 0x124c24e82c704ca 0x2aec14283a11d7e 0x166c2c982f311a2)) (q (w 0xd9c40d88750b2e 0x19d433c8dd106de 0x15b43708a7d10ba 0x7b412d85090a1a) (w 0x73c10b88a709c2 0xa3446c80c1033e 0x261210bc8b70bf2 0x2c0c370885d0e0a))) (q (q (w 0x180420e85e10ada 0xe243b0425b8bfe 0xcd41598de70eb6 0x38c12d86b30bd6) (w 0x8fc472815902ba 0x73c45381370a3e 0x14d446881ed11b2 0x85c29c87f90a6e)) (q (w 0xa3445b80c1033e 0x4dc3fc42658bf2 0xa1645b82170a72 0x57435980e304b5) (w 0x994142833302b2 0x229c29c87f903da 0x85c29a88d10a6e 0x3040cf81cf11b2))))) (q (q (q (q (w 0x99645b85f9051a 0x206c19c837d1bf5 0x1d7c07380e510ba 0xbc41998335070e) (w 0x96c3ed86b30bd6 0x5640ae80e300ea 0x147c11f88951db2 0x7b41328275026e)) (q (w 0x14dc45385390ff2 0x236410b853511a2 0xa34060819f039e 0x6e443a88b70bf2) (w 0x14d446885390ff2 0x2342060c8b7042e 0x67e2a1856d143e 0x73e2728bf518e2))) (q (q (w 0x8c41d18e691651 0x2ca210bc33904ae 0x206c1d1812505b6 0x1b840ac8dd50362) (w 0x1544628425b8672 0x184138873112ba 0xb6c1d181b102ba 0x38c1928b290daa)) (q (w 0x554375821704b6 0x17e406088c5027e 0xce437089450f6e 0x378210bc209116e) (w 0xbe419280e3024a 0xe1c370813f0666 0x22dc06088c5042e 0x122c34642178672)))) (q (q (q (w 0x2bac20c8c8b0a3a 0x86c2f58c0708ce 0x1ce453687b311be 0x3b6407280611a3a) (w 0x7b444a815902ba 0x231415588d9027e 0x327210dc5f90182 0xce410d825b8372)) (q (w 0x20fc4ea837d1036 0xa0a10dc20b042e 0x10b4219826589ca 0x29b4349862d0f6e) (w 0x2244235895510e2 0xdd416d821b0c6a 0x82419c821713aa 0x22dc41f820b040a))) (q (q (w 0x12c47a42178bf2 0x33b419a82b30ebe 0x1cc449e88d101ce 0x2d8417d813f112a) (w 0x39c07b836d06ce 0xcd449e89850566 0x4fc44a88e519da 0x21740f682fb047e)) (q (w 0x9d60d5851c8437 0x30446282170435 0x86e1b38d64842f 0x261471880e701ee) (w 0xa1617d8335127a 0x7b444a88e510ba 0x10ea146c853027e 0x73a041c4050106)))))) (q (w 0x133404187b70166 0x1cc446889b30fb6 0x326c453821307a2 0x4fc31a8e370c92) (w 0x59c28d10a6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,53332622934041),(21,4219253766397522438099373705625745),(25,98967322140813),(28,604184865318429938479321612437),(36,1148555359436914878),(42,13825794191),(45,8265100717857529208985),(51,391835709717291015),(61,257522661221307970810777108496),(63,178283314408939000453610389508),(65,70126220870269782511984775),(89,42207309497312292907069839869525811225),(94,139654621298785),(96,1144032513926086740),(100,68009752068149049088393352),(107,7342691439533838475398),(116,15089819494548301324294),(120,184665178854596613),(130,15717068780756244143063044),(131,25388475337673277540712452),(132,468430992672219143),(136,9002857885867424587923),(147,8449568153646822473861),(151,262470492037476332790977060868),(153,123615875086324775648419849),(154,184663529318678545),(158,2150150837085292667578302660231172),(163,47834259333127),(191,4501284810151336230941),(194,10940022939),(196,119859586490514),(201,3837377657284981891077),(207,628940341115353193130607960089),(214,6174416941),(231,5152299080248233144058707830300697),(238,6174761020),(239,51683154124822),(240,75566940623003906559590578),(241,468430988847120392),(244,959372835650035865),(245,125908377215139),(255,10773132750418941878276),(256,10773348923201055662084),(257,10773348927599370608644),(266,810742502202318980),(267,76773910749940459672076313),(268,1026915284316102788),(269,2150098844510337037310529657520132),(270,1026919682631049348),(276,4464575992130506661895),(279,3763527633344072458260),(284,105014636109975),(285,126455112851590),(286,126455515504774),(291,1040449725718405270),(293,65894390187793823386845316),(301,1144020416680173593),(305,73751411787513494880026761),(306,972894630655205523),(314,391851654716334102),(317,4501496501875354517541),(318,14647097636780345917465),(319,1806001728584532012),(321,7969952822025031950483),(322,32038969428718725445656598),(323,102266259734690),(326,76773431130090943596388377),(327,53332622876704),(328,3837386693621563334694),(346,3355828239),(348,8117540287063462060180),(356,74357498236005667501834374),(364,772460822341068900767429617575910729557109185769000714244),(369,106115355779234),(370,995412629462950021),(371,869296994543542434),(373,869296994543485073),(375,7674624745369370738828),(396,8523409190731657134287),(400,846777897163456660),(405,8523595838),(414,9187347846801680384148),(415,1144031959606591520),(416,9187523500931043066009),(418,136901614051380),(424,4094124070),(425,441397847687389234),(426,40546159957511018193840255936633307289),(427,604172774658092074357392375956),(429,9076770979996205965462),(431,9076897086833086128283),(432,864795044384964763),(441,67),(443,869298643609600157),(447,262473817100029646078455365636),(448,55617266207344130883035289),(449,105563585749045),(454,8523595835),(459,1148524020670759074),(460,13503588675189469765710),(461,17047216301),(462,85771571437601),(466,80273342496835),(468,262474421489161483201370275844),(470,216060880781411),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,1204384537726240838788763832915610642992709676),(481,6778691661),(483,11953868503918762827780),(484,11953940561512800755716),(485,11953940565911115702276),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404133),(497,1026937276964839556),(505,574473397053909698367259582633),(506,12027664488512367419398),(507,98530332314965985013850118),(508,12027736550504854511622),(516,76775239122697494245392486),(517,609136323133350497794323972231),(519,963883583378350214),(520,1035941177416278150),(521,1035945575865442438),(523,7859209291242790887558),(532,954878033323925636),(533,544758000333999643855835906182),(549,15053020595190753755202),(551,923326993851793540),(553,932334193106534532),(555,986377388634980484),(556,9408852905719624155286),(557,119860593524899),(560,468425493705203782),(565,9371981942711529709673),(569,611612505554079163135789801636),(579,69825297244231),(580,38387453479846891496267846),(582,7933005284632488460420),(601,262472305868950137102397882384),(602,40878264097695863098152565068404097049),(605,9371959419221404950654),(606,11207614486),(610,76771438670024414465531933),(618,8523538517),(623,14757823148216879308818),(631,4501446957881608413234),(637,328784215422476295),(644,990910679573102740),(648,4161183766),(650,4706034071859284243751928628248601),(651,31435797966661147733557284),(655,40134322102279),(656,436889298781020182),(661,999917878962077846),(664,1013428127551529110),(677,123158255353952),(678,1040455222470844551),(684,65289853472986468395065491),(689,628947897159993720095716720790),(695,53332421550112),(697,572010485097168925),(700,436895898468458528),(704,436891499951816733),(716,68010268680581851062206621),(730,6107619353),(734,69826371051545),(748,5704917069),(753,74357239909522245437104278),(758,1031441426146336915),(760,15436906723),(762,3837386691975651647561),(763,3726688205987186515988),(764,17046683768),(775,1062977070777794724),(778,2576128482901506729126833940480006),(784,50581091942429),(790,1071984270166769830),(792,60480052568105),(796,495452590638293065),(806,1040457422299799716),(822,130307430383788),(824,8560262142083443769477),(825,139654822838458),(829,1639370194458083372),(833,126456656355462),(837,1648378493358686254),(838,1648386740299874350),(843,9408839381174900383916),(846,1144045712428351662),(876,9187586561773334364313),(877,999917878961578119),(886,76774168810667520975085650),(891,69826371084375),(896,968391031027835033),(902,549494686050787357),(909,8523726945),(922,1751936540138848260),(923,8523137049),(925,1787965337157812228),(926,414377898519330836),(927,1751958533056086060),(928,1823994134176776196),(929,1842008532686258180),(930,959366236768223379),(932,9261373541367915528358),(933,123615321494837635043082244),(934,25388475337673277540737030),(935,207993875794555024665588318212),(937,3219749),(938,3252517),(940,3350821),(942,3252519),(943,252559716987521837668862312452),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(950,604182447060917304153515196564),(951,3837386691975785865248),(952,9408879931166014644374),(953,76775128442215457117487176),(954,80273342496875),(956,73752887558569537844977832),(957,3252549),(961,3252551),(962,30830486416546749686530052),(963,14942340130748496445506),(964,14942268070955837972498),(965,14610298737421724516418),(966,14647120165776485146642),(967,218259904036963),(968,125351507066948),(969,3355754521),(971,486445941273698372),(972,15052907998602865475600),(973,3285359),(974,981897982156013608),(975,1026900988382969956),(976,2150173130585465956269840052797468),(978,900800198816596040),(979,954843394345042004),(980,105562915258500),(987,1143994578694602878),(988,963850593599782998),(989,1819515279198765102),(991,1035908187637710950),(992,684627416702812184),(993,1008886589873487968),(996,657604719426961424),(998,3984965149811403989012),(1003,8486403073003550941265),(1004,113261375807631),(1007,53331481927712),(1010,7268503610982702424105),(1018,981897982155882520),(1021,32644834507272616415928373),(1022,3837377668281373466665),(1024,689132662241525788),(1026,8117535783463230546077),(1027,544992186539229222),(1035,139654620708961),(1038,1026930674324283433),(1039,990910129817165977),(1041,8449581680390435315848),(1042,1031448024021803144),(1043,1026930677142986857),(1044,108312969494662),(1047,163),(1048,53332622934033),(1049,25388475337674377253666820),(1051,1040455223679312073),(1052,1117012568181407864),(1053,1116972980930379896),(1054,1040449724912705683),(1056,101715093651496),(1058,8523538485),(1060,9150611998933997396054),(1062,1035953269896061033),(1063,8486511172590022500448),(1068,8560262140434176327816),(1072,77078282130749907755303060),(1083,3837377682025805750308),(1084,4026966036),(1085,328785314934104084),(1086,8449437547607555735699),(1088,8302007721203017785480),(1090,17614177713508382658974751463701684228),(1091,33551602663459632861003820),(1092,9371972920119111884869),(1094,69826370846742),(1096,9371972920119112179817),(1097,7969952819276588228755),(1099,7859263343234412232836),(1113,981901280825409620),(1120,981902380337037398),(1126,38387305703209776183558160),(1130,68912756696696125531791401),(1137,544758907138954726934582444164),(1139,17614096554156082120614521895129235460),(1141,31435871780660140451684425),(1142,463924093772251215),(1143,1040478),(1144,6510272597),(1145,59379802611780),(1146,53332152991769),(1147,9002880402216092672153),(1148,9408879927867479834831),(1149,468430990793293846),(1150,463922444504735766),(1151,1040481),(1152,47830903496724),(1153,66498963579883003948712076),(1154,8254898198),(1155,69825297104918),(1156,51682885394454),(1157,5838979125),(1158,17614299395583884019244364937715302404),(1159,9408839395470833500310),(1160,712771),(1161,73752444949314405024301189),(1162,7969952822025367494789),(1163,29140413816857),(1164,7969862734086948462728),(1165,38386103597323469354081110995491799172),(1166,495453140528439366),(1167,977386680309416008),(1168,8117540287063797440665),(1169,13540387581146570522690),(1170,977365238222078024),(1171,9076843046387612049615),(1172,73753182891143743537709225),(1173,8523368657784919367830),(1174,572017632124526614),(1175,544996034964398118),(1176,101716972601368),(1177,73752777004220180550230217),(1178,5838782483),(1179,8449622213886123122823),(1180,8486529217774857560160),(1181,1112492474403037332),(1182,3557064724),(1183,7379386762146062336052),(1184,262470492037476332793191841836),(1185,3837377660034230853670),(1186,9002970478057333629075),(1187,3837377671029682503685),(1188,628947897159993720095984803990),(1189,963858841211764822),(1190,8560158546095726952584),(1191,88521223381088),(1192,69825498669118),(1193,46733808001044),(1195,8560320698775009566884),(1196,9224371956933029240979),(1197,8560320698775009263749),(1198,7416460413525734768776),(1199,69825498357789),(1200,74357940935342691024781490),(1201,7969952819276588228756),(1202,64987179116064012466552977),(1203,8560262138234816569353),(1204,65289410679057909309161617),(1205,14832607354),(1206,8523579452),(1207,7121289990348647751840),(1208,65288783381671362859958405),(1209,7969952822025031950489),(1210,74357940935341591244529842),(1211,8560262140434176311432),(1212,8560262144832491298952),(1213,12818202662),(1214,274854729019115366590001463342),(1215,269902968788186869195566759980),(1217,9002970490152766119957),(1218,4026966052),(1219,262473514794756239832910438404),(1220,57181383041069),(1221,454914145604223049),(1222,4161183782),(1223,69825498578976),(1224,81919790981188),(1225,15905800284),(1226,1144020420103487504),(1227,95668787273862),(1228,74357719601440902301991080),(1229,436895898602479645),(1230,1026930679088848965),(1231,1148555905367113890),(1232,572010484829044761),(1233,47830903496712),(1234,53332152623112),(1235,139652204601428),(1236,83015275585544),(1237,114905475416096),(1238,73753035317191151377662044),(1239,3837359656632179630088),(1240,69825498677280),(1241,436871705521209361),(1242,8191327264457340993574),(1243,67076383940677),(1244,127007083225174),(1245,1026930671908069381),(1246,16845209692),(1249,16711680126),(1250,2039905),(1251,4706091022239321729953967820284030),(1252,495453140528119846),(1253,9408965512754617892927),(1254,59379802611732),(1255,7248511027),(1256,468396903785209861),(1257,454914145604149268),(1258,869298644079460514),(1259,6174695484),(1260,50583239688252),(1261,9002839869819446468756),(1262,382835108740366361),(1264,69825297104934),(1265,47834259308569),(1266,436900846605959197),(1267,53332622417945),(1268,436896998315434009),(1269,122602056810528),(1270,3837283095438514528281),(1272,3557081110),(1273,9002984002601855197205),(1274,463918595274252313),(1275,463926292795432998),(1276,47833453846550),(1277,71939646587759314225987749),(1278,328785314934104086),(1279,2147688456),(1280,238708374114467845),(1281,31435797881075160882421785),(1282,6174507059),(1283,50581561843732),(1284,8449599696438547423365),(1285,9003002017000365522965),(1286,604181237950603217833564741682),(1287,3726571094801937383449),(1288,9371909852130196578344),(1289,76775202161615765030740050),(1290,53332622934045),(1291,9076811516241478590614),(1292,67626274054214),(1293,57181517570055),(1294,15905554492),(1295,53332488675353),(1296,4462664967279476049690038114787364),(1297,139654687866976),(1298,9002984003701568995476),(1299,4161159193),(1300,4058752127208035762198),(1301,47834460299284),(1302,46734747344916),(1303,8302003217603390636168),(1305,2576128491667288936085707345477676),(1306,3837377677628094578708),(1307,314470321470415540720478142508),(1308,69824693108765),(1309,8560302678878136598664),(1310,7969822193993922060423),(1311,604180027954741832651149353093),(1312,1040471),(1313,65289410679057909577621637),(1314,7969822190145161576581),(1315,972894627433259077),(1316,846777897163235461),(1317,1035937873579024425),(1318,463918595878494230),(1319,9076843046387410083975),(1320,6510329885),(1321,76773910817500504551366816),(1322,1022420481855627428),(1323,1022418282630906004),(1324,52231030382612),(1325,1067447680156934276),(1326,127558852305022),(1327,8302021240249378193558),(1329,1040457422433992870),(1330,3837359656632179826705),(1331,8449437547608159715461),(1332,8449622216635707965641),(1333,14362534021),(1334,1040432680737775752),(1335,14315051745353585434628),(1336,65289853477490068022427795),(1337,68916889154720540321357977),(1338,9076843046387611984070),(1339,73752444949314401467441285),(1340,8523726910),(1341,4464566973385440542788),(1342,486445941139406884),(1343,32039670540121858879045636),(1344,743151119899574340),(1345,465521072037195040879723323460),(1346,468429892825489444),(1347,382843355748802585),(1348,2150190453584585897409895756611588),(1349,1787965337627713540),(1350,7121271971551084273725),(1351,8412688192242479177875),(1352,53332488708128),(1353,269902968788186869195566759997),(1354,8523595801),(1355,56631627472937),(1356,490942942623146004),(1357,70126220906306276918108296),(1358,46731391868947),(1359,4160954387),(1360,1026918033095172228),(1361,572010485097603104),(1362,17593863929875),(1363,463918595274424342),(1364,2147688468),(1365,108313439338637),(1366,6571768138067424790125690472398852),(1367,468430992672604201),(1368,73752592536779443454517405),(1369,9408812373322977894601),(1370,119860593524928),(1371,8523227183),(1372,47832111587335),(1373,1144034165945630846),(1374,22542136057863),(1375,53332018855968),(1376,876604),(1377,32038784983802034472189980),(1378,4624934147632914851794182187778205),(1379,876636),(1380,8523620414),(1381,9408947493957323702462),(1382,3837386678228132069401),(1383,6577340475),(1384,6174507067),(1385,6174498845),(1386,9408965508355497582782),(1387,69827176046639),(1388,6510256195),(1389,17046528094),(1390,9076798001594171441302),(1392,3910970979345934680080),(1393,3837377684775725506565),(1394,262470492148165809933201719312),(1395,83019436843090),(1396,8523395679932775022793),(1397,25390246441303524251942918),(1398,9076798001594171465878),(1399,14966317118),(1400,40134926139417),(1401,58830852235300),(1402,468430990793490473),(1403,3288719382),(1404,27491079413798),(1405,1071983720276877513),(1407,1148544913740849353),(1408,57181383336013),(1409,9003002018100078477460),(1410,8560194582591139094664),(1411,3837283095438648746009),(1412,572024229395554336),(1413,436899745617936407),(1414,6107603012),(1415,136352394887288),(1416,8523368657784785150088),(1417,3837377671030823395333),(1418,468430992873914404),(1419,1040453574143418569),(1420,604183655912936430039030988932),(1421,7969880755084138324101),(1423,4949472509843348838667799039115412),(1424,122408425186410819356295234),(1425,77078245480477032680317118),(1426,53331481591825),(1427,53332622442525),(1429,7822068058931142991945),(1430,1837537924649435182),(1432,9076798001593969074199),(1433,55617265968618711317913673),(1434,64383048409795003325096029),(1435,66498484090639526938181777),(1436,67075914219597),(1437,968391031363379333),(1438,7248552027),(1439,8523395679932774949014),(1440,574473094970082794893887996036),(1441,8560262138234951311495),(1442,69825900912665),(1443,574473094970082798742581878982),(1445,65289669010057028514799751),(1446,69823657410009289765077124),(1447,8523726942),(1448,64382089111547529435299997),(1449,3837359656632179695633),(1450,436893149622231072),(1451,468429893161033801),(1452,53331616145440),(1453,3837386691974577856580),(1454,32946918275626545650696196),(1455,56628204453895),(1457,14647097636781151133702),(1458,38217860717472568246997265673957744706),(1459,7674638256168252850309),(1460,1148538315999994054),(1461,722988418740655753939327975428),(1462,9408947490108965724358),(1463,454914145603756037),(1464,1076486768202145926),(1466,7859218307238809895077),(1467,436900845800595473),(1469,1035950524204638342),(1470,65289410719601851297374341),(1471,122601385640006),(1472,3837377677628094857224),(1473,1044961020786016365),(1474,8523620381),(1475,65288783476248604302254213),(1476,63778253305456582278062212),(1477,4990042280206309504225034221305990),(1478,712789),(1479,7969822190145161560199),(1480,1022438075987951764),(1481,574473094970082794893888102536),(1482,8449491592453157101716),(1483,3689691127350883926025),(1484,611611296037914189755713912985),(1485,604183654732200676539210301572),(1487,8117553797861740028052),(1488,7859159753297432559769),(1489,9003056068993060610221),(1490,53332153073696),(1491,1099008066954502308),(1492,9076770979996407218326),(1493,3837377684775725768740),(1494,1031442526463713481),(1496,53332421566496),(1497,9003002018649834406021),(1499,436899746758762521),(1500,73751743860435318383739014),(1501,53332488675357),(1502,8302025742199402438809),(1503,8117540287063193264261),(1506,1108012517094449353),(1507,9408884439714182586569),(1508,544991084745760809),(1509,67076786634805),(1510,4464575992129231691817),(1511,4464440867097980248072),(1512,8523368657784919343254),(1513,70126147096801536703266948),(1514,64987179224159199817810068),(1515,8449478083853298245780),(1516,8449581680390569533588),(1517,70126220946839223790018693),(1519,4161183769),(1520,3557007385),(1521,9002984002601856114836),(1522,1076417492459208774),(1523,8523259929),(1524,9076798002144061571207),(1526,4706091021332848757699276466045081),(1527,3557007380),(1528,8560262141533687939208),(1529,1573027),(1530,8449581680389965119635),(1531,8449599694788474871961),(1532,968373436022988947),(1533,9003002018649833898131),(1534,8191327264457945718919),(1535,1040457421158785193),(1536,8523259926),(1537,8781695141207319584934),(1538,9076798003793396162695),(1539,544994935452770340),(1540,10133946418),(1541,7563957791726800871560),(1543,534855084371945943980223701127),(1544,53331213131793),(1545,9076798003793396162710),(1546,8486258962214796730392),(1547,65289410679057909309161607),(1548,906210194384796718875747663942),(1549,1013428127954018461),(1550,7969880750134456926341),(1551,1144037465621381325),(1552,55528894308372),(1553,238715522013962260),(1554,544994385696727110),(1555,51682885287958),(1556,707149264137011284),(1557,1031430430090764457),(1558,477438192128532521),(1559,140203236565190),(1560,589329584920792348176835461254),(1561,20272877106370138091793196425368715270),(1562,1148545463832068262),(1563,314468809833471633322033012780),(1565,15089819494550180372486),(1566,53332018757692),(1567,51682885484566),(1568,64382716314351885700243604),(1569,53332622835729),(1570,53332622778385),(1571,41210611658986026705897795244264685713),(1572,8302034750497363271830),(1573,17614238560735380151456110419145769004),(1574,50581092057133),(1575,47834259144711),(1577,1765472083670319150),(1578,68009936535594184767242373),(1579,1040457422434017446),(1580,1148544913942175945),(1581,184665178586120209),(1582,9002961468658854166676),(1583,1031442526463664276),(1584,4021858626415561875526),(1585,121502545199184),(1586,631423777755100336306609701014),(1587,56631627259945),(1588,69826371133527),(1589,7859218305040390627481),(1590,130618134431408136),(1591,8523265057948307865736),(1592,8449599694789079015572),(1593,1040447525889581191),(1594,53332622835737),(1595,114905475432480),(1596,65289115463598735545761925),(1597,454892702778163205),(1598,3837386660635610390535),(1599,56628405936150),(1600,47833453633555),(1601,463918595274121235),(1603,57181517258799),(1604,990910679572848773),(1605,4058752127208774099017),(1606,5704687645),(1607,47830433693704),(1608,54432000286740),(1609,207996898847158476719700115462),(1610,51682885181459),(1611,8523368650087532626056),(1612,9371914347487110922366),(1613,9371972902526926135401),(1614,139650929770592),(1615,981897982155915292),(1616,722988418703555085364703068164),(1617,65289927187903518518485139),(1618,51682885287961),(1619,68009936535594184767340680),(1620,7121258456904314945672),(1621,123158255108183),(1622,53332622811168),(1623,139652338819167),(1624,702640713217318928),(1625,1144037465621504206),(1626,5756041750219114127413),(1627,2150190453584585906418744278794244),(1628,1652857348336697348),(1629,274853519207743932435632537604),(1630,2150158272886700134584118252052486),(1632,2028404386586195586886435954900998),(1633,3837386693624247951396),(1634,1008926177124515936),(1635,262470492037476332790507159556),(1636,4706086069875033720009534223843460),(1637,4949373464363045048728027246149656),(1638,495453140527923222),(1639,69825901010991),(1640,454892702778335252),(1641,67103352950413652806238343),(1642,4503229787095005882048728666259588),(1643,70125741290952663082532997),(1644,314468809944183624061193527349),(1645,572004986935435337),(1646,8560329705974398263431),(1647,15717068780757343856017412),(1648,16948995716527066676862577939511820292),(1649,391853302507315220),(1650,130302598054029),(1651,262470492295739760873408970758),(1652,990909029500002437),(1653,8117526774614708363397),(1654,47832916992025),(1655,51682885648409),(1656,9999654948),(1657,140203236565158),(1658,3837377660034230853640),(1659,29139474292761),(1660,65289853418943272866545817),(1661,9076870068535266394247),(1662,262474119257666047147497807878),(1663,544992182982221832),(1664,7969822190145161552008),(1665,56629010014249),(1666,56629009915929),(1667,40878264097681357796395379858462466143),(1668,314473646016356425058098823212),(1669,13745371881480),(1670,382835107062530056),(1671,8523137046),(1672,69825900912662),(1673,572018181947047958),(1674,3959857172),(1675,8560329651539981877273),(1676,11208220697),(1677,8523710556),(1678,47830433603591),(1679,74357719601440902301278233),(1680,6308945939),(1681,103912372346909),(1682,7933059319581075726472),(1683,47833453936665),(1684,10773132750418941878293),(1685,468429893160902701),(1686,262473513614020486333089488900),(1687,7248502869),(1688,68009936495048593981472903),(1689,1112492474403037348),(1690,3837251556495415607321),(1691,1652879341253935148),(1693,8523710524),(1694,2576140873485902440565880637571116),(1695,572010485164728400),(1697,65289853441461269392728214),(1698,65288783381669163635449991),(1699,454896551270432809),(1700,454910297112125460),(1701,17614360195764928003663795611616092181),(1702,12818833505),(1703,55617265968618711653457993),(1704,3959857188),(1705,572024229798355023),(1706,247613398103503846055725809668),(1707,17614380564832752441413005195878645764),(1708,55531444805705),(1709,32947139744644019507281964),(1710,17614380569785721819540063253036343300),(1711,3837359658831538552840),(1712,15089936610131060293671),(1713,68010268698602296885616785),(1714,262463237744544753136515039236),(1715,7248535643),(1716,7248240693),(1717,2150158270771006118243477641109550),(1718,262474118076930293647676858374),(1719,1826943),(1720,8117540287059636330629),(1721,10134478898),(1722,69825901010985),(1723,574473998380395573308752715798),(1724,554003234286264358),(1725,468430992672546863),(1726,65289853400911829846261893),(1727,53332622876701),(1728,67076719550524),(1729,455616342612931225477283119236),(1730,2150158270771006118241827769647143),(1732,9076798001593164652694),(1733,50583239565331),(1734,11073396756),(1735,6107603004),(1736,3837314625581896466439),(1737,490943490231140372),(1738,3431486244414608842772),(1739,8560302678878136615108),(1740,8523409190730717511876),(1741,468400752277233669),(1742,7181320242),(1743,1148544912062988454),(1744,69825297096763),(1745,3837197511650619736100),(1746,14610298739071461736514),(1747,46732801286149),(1748,89618654216292),(1749,77076437483354237013114904),(1750,7121289988698641997972),(1751,1144037465016746079),(1752,15089733919008555704326),(1753,1639370194458026028),(1754,13429680096205456506924),(1755,495453140528185385),(1756,36876074623698046581612552),(1757,2662693),(1758,747666814557536356),(1759,1099008066954502340),(1760,869283249036984348),(1761,8449478080004806123673),(1762,564568365877355874537433169944),(1763,7248248883),(1764,557138912068617926376649146470),(1765,468426593351049284),(1766,17114333280),(1767,106114147401768),(1768,50581561843748),(1769,15944596504596),(1771,17114595424),(1772,8264848494286016135264),(1773,123705863905308),(1774,17047494782),(1775,17046683744),(1777,423388948615282714),(1778,9371648620262064889941),(1779,10847144917140509089798),(1780,69218419633349396719222920),(1781,55617081744409742328144007),(1782,110621398517228527652814911),(1783,3837341644433029365768),(1784,490925348289396781),(1785,8264843990133075779605),(1786,274855635860932423614562992156),(1787,9076843046387410395302),(1788,17114792056),(1790,53332018872340),(1791,2150158272886700134584116373004294),(1792,69826370846771),(1793,74357719601440902302277839),(1794,69825498636350),(1795,572024227046481959),(1796,252559716987521837668862337028),(1797,125907840344228),(1798,70125372315538792245166215),(1799,51682885386247),(1800,1112516666678870180),(1801,126455716831366),(1802,16644841592),(1803,16711942240),(1804,262471398990104467996261335084),(1805,2150163226158014550623503847358493),(1806,8560226109437797523465),(1807,797194311400980488),(1809,864770299802665033),(1810,436871705521192977),(1811,127007486189734),(1812,8560320698774204096645),(1813,90715413979165),(1815,436900846203306001),(1816,29140413947945),(1817,238718270792957957),(1818,340323245631283837767893022109068359540901),(1819,9371981909726180876393),(1820,1035953269560516713),(1821,1035953272043544681),(1822,124809201172684),(1823,3579091728801565245449),(1824,68009936409476351427838005),(1825,70126147164368727669645445),(1826,5756068751473363353687),(1827,121502545141785),(1828,8560329707623531487365),(1830,1031444175731146949),(1831,3837287601237500936200),(1832,69822545518633),(1833,262463237855265752723526688774),(1834,55529364168745),(1835,454892702778236933),(1836,56631157776425),(1837,262474118261451777580300820486),(1838,56628405936153),(1839,869287647755051080),(1840,6308945990),(1841,56631157776457),(1842,463918593932075033),(1843,73751596286481079238762665),(1845,454917443333464069),(1846,463922444773285961),(1847,8560262141533687955592),(1848,463918595072925721),(1849,6641530511650326749316),(1850,8264789916149677891593),(1851,65894242622850078675615876),(1852,723016526376655785801453731844),(1853,14905541226988338266156),(1855,1144000075715584033),(1856,105563586043937),(1857,5756068777312087449624),(1858,232759024621407228233905127428),(1859,65289669010057028514816145),(1860,73752924596187168736092313),(1861,8449568167941815607444),(1862,65289853441463470026653849),(1863,238713322386694149),(1864,8117526769666905841817),(1865,105563317608481),(1866,802216581217963559589350285382),(1867,69218862422772157221511304),(1868,8449626716386238996644),(1869,1035953271506673769),(1870,1026930679089143913),(1871,8412417925680925843484),(1872,1035937878343884905),(1873,9371981927318366920809),(1874,8052379075887457743594241323638805),(1875,8560262142083443753095),(1876,9371617095063800545304),(1877,64381978300462753186365464),(1878,119860794826885),(1879,3837251568588701106181),(1880,4058752127208035762239),(1881,4685941425714160517145),(1882,139654620708951),(1883,9408852905719624179910),(1884,77076990962261284754079877),(1885,9076811516241478590662),(1886,544994385696464934),(1887,1103503968993730758),(1888,65289853238753650522161189),(1890,2150165698411241641351949769031684),(1891,40878264097695863098152565067800059912),(1892,105562780213273),(1893,9076811512392852299977),(1895,22541666271249),(1896,71939609662750368669941926),(1898,534854177714488233604045406340),(1900,17593863946245),(1901,140203236565127),(1903,4645216558143371612435587165077638),(1904,262471096758649569834780794900),(1905,999917878962077875),(1906,609133602681357510002217107588),(1907,532373460936253588940776022109),(1908,14362869845),(1909,53332152680477),(1910,1108013067185733795),(1911,1044962120633180246),(1912,68009936513062992759390348),(1913,869275001425002622),(1914,53332488618047),(1915,50583239622676),(1916,53332488618063),(1917,8301994207652605010068),(1918,1013431426489106595),(1919,10134478901),(1920,3136275284443231625238),(1921,8117540287063797563573),(1922,36225783548477493976618863814165356628),(1923,74357239914028594649227399),(1924,74357239927539943622721671),(1925,67625804152854),(1926,73752444949314404688797829),(1927,55617265968618710848053277),(1928,7895895594564756512854),(1929,118779396986059571631013892),(1930,454914143926263849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753600,get4 s2753600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73e4628115039d 0x2bdc0368cb90d19 0x24d41278251199a 0x4fc738822707e2) (w 0x20e2668082858f 0x1f6c39889b311a1 0xfc16388df0106 0x19641e881cf0f6e)) (q (w 0x4fc0f688950426 0x150c6cc41cf918a 0x20c3ed89b311a2 0x33f2041c4050ca2) (w 0x146428d83a1890a 0x1ac433b85550783 0xf343008603138e 0xfc10c8083076e))) (q (q (w 0x214c0f688e5000e 0x194430b88d9082a 0x155455c83c08107 0x271c35986b10cee) (w 0x2dd41e686010c06 0x185c20a81ed076e 0x67c14143c18ca2 0x1edc27281150a1e)) (q (w 0x14720cfc6e1041e 0x11041f285431b5e 0x23143ed84cd0876 0x23442a18a3a841f) (w 0x864017820f1366 0x194404183c1033e 0x73c46c813f11ca 0x214c462828d0166)))) (q (q (q (w 0x237c11482c68107 0x22540e788d90106 0x2cc146885303da 0x96c0ae4083918a) (w 0x4fc04188a700f2 0x22dc10b88c510a6 0x20e43a85f90182 0x192445383d11b7d)) (q (w 0x2ce11f86dd1c6e 0x326a0cfc6491a69 0x12c2059c8530166 0x73e2f085dd0902) (w 0x7b407183171d51 0xa84555420f8106 0x66c1b081a0842f 0x8a601b8c788337))) (q (q (w 0x165c40d836f1309 0x294c10e86dd0a16 0x54c272855910ba 0x329c6208b8f04be) (w 0x754114834303da 0xd0c6c1425b8a8a 0x754114820705e6 0xa6c529425f8a8a)) (q (w 0xd0c12d81768507 0x87212dc1d50a8a 0x21451e812104be 0xa0c12d810f0f6e) (w 0x22dc2a281d50452 0x1fe443a83430182 0x31143ed42298106 0x396a12dc095195e))))) (q (q (q (q (w 0x309c707836d06ce 0xbec4c2890b11fa 0x231411f88e5195e 0x310445381ed025a) (w 0x206c0e383430236 0x231402d885d098a 0x5ca12fc87511a2 0x3104453825f04b6)) (q (w 0x131440d811b038e 0x8a4468805b10ba 0x22dc06088c50686 0x21d404187f90bf2) (w 0xd9c0dd8ae08453 0x15b41568dd10bba 0x2cc0d0825504a2 0x206c14482a3053e))) (q (q (w 0xc2c2628033042a 0x2ce42981ed11ca 0x23dc12dca511035 0x2043db874501be) (w 0x15244538c450fb6 0x2174370833b02ee 0x37e03088750166 0x348455c8071020d)) (q (w 0x1314059893d05f6 0x152419d88a710ba 0x32bc06f817502e6 0x21d404187f903da) (w 0x17e445b822910a6 0x1c646880c1118a 0x2ae408385ab1a41 0x2174262893d05f6)))) (q (q (q (w 0x6c01781730676 0x20c3fc81ed00e2 0x2344114885310ea 0x1c606088c50bf2) (w 0x3aa408d84c51035 0x17e445b80c1118a 0x1d3206fc0830ff2 0xbec0598d211572)) (q (w 0x20c0f68caf127a 0x131406f822910a6 0x17e445b80c1118a 0xb8a059c0c114d6) (w 0xdf447b83a3060a 0xccc1c3825b0676 0x21743708caf1212 0x20c3fc883f0166))) (q (q (w 0x30446288b710ea 0x234406f8071025a 0x206c6578b2680e3 0x234403881b1038e) (w 0x21d404187f90182 0x12ec170802a80e3 0x16542c780a11576 0x1edc47182190bda)) (q (w 0xa7c4ea837d005e 0xcec7468ca7171e 0x8a441f885d1d52 0x1c40ea88b70a8a) (w 0xae04187f910ea 0x26141b78ef11035 0x7540f68215053e 0x3902059c30b0066)))))) (q (q (q (q (q (w 0x32242cb881b06de 0x83a059c5450166 0x2cc08d881b06de 0x21d411480710056) (w 0xae45b80830ff2 0x3662038c5c11825 0xf4c78640838802 0x3062c9850a8167)) (q (w 0x142a06fc11b1df5 0x83e37084e5022a 0x5f42858031112d 0x7242cb80df171e) (w 0x15ec2ec85e08453 0x97e590876884b7 0x1672141c14d0a5d 0x3352146c44d08aa))) (q (q (w 0xfec006429b8b3e 0x2004285424b8496 0xa86276856d0b06 0x4a2163c2cf0171) (w 0x6cc4ff4361800e 0x10b603b8cfe8783 0x3592218c1ed1755 0x15a433944518602)) (q (w 0x17821afc35f0dae 0x6bc5a7448f8376 0x159436b449994f2 0x36606a80d90a5a) (w 0x157c48d80dd0dad 0x138406c850b0a1a 0x3662f786e90dba 0x36fa06ec6e9124d)))) (q (q (q (w 0x2406c449f8cfa 0xe4c2d8890681b3 0x104225dc1370963 0x9b2262cb69180a) (w 0x128416344f18d46 0x1bc034873a858f 0xf7e36e83de8943 0x13f627085390a51)) (q (w 0x103a280c20d1d31 0x2152281cc2f1db6 0x359419a45258e4e 0x21722acc6b509b2) (w 0x19fc6df45258a4a 0x159611389e08abf 0x263a084c10916bd 0x16c44f245678376))) (q (q (w 0x17e601289868ad3 0x31d2302c5b11429 0x20a421e46078b62 0x19be0488b888cc7) (w 0x13da339c44d183d 0x80e10183bf0046 0x1c6206ec64b01b9 0x1141fc43bf9bda)) (q (w 0x176a1fcc421084e 0x1ce62d686c1894e 0xd3c3838df5169d 0x1d36378832b12da) (w 0x1a72058c2a50161 0x2f42152c6a90e4e 0xffc74b475b881a 0x47c53b477d8112))))) (q (q (q (q (w 0x215639888548f5b 0x123a42ec11f1ae1 0x16944a0448f895e 0x74417b80ca90e3) (w 0x238e374852c912f 0xa2301c2930c05 0x24262b680298b62 0xd8238bcd7b0e2d)) (q (w 0x35c2b54361801e 0x38c0af40d78a0e 0x249e5ac878a9237 0x11d41ee49558e76) (w 0x4643f34981806a 0x3c4a42bc8571012 0x1004331498f81ee 0x24f2331c53f107a))) (q (q (w 0x26fe50080f7003e 0x27063f580f31019 0x34da4e3c61716c9 0xcac1df8da10576) (w 0x277e37885b30dee 0x2c8a4f7c021078d 0x2582207c40f092e 0x1b7c5d144eb89d6)) (q (w 0x27fe03c8bce92c3 0x1b7c10983d90c25 0x1b74726860a87b3 0xce019847a9463) (w 0x1434283859306c1 0x15d46f1447b89c6 0x47c2294a3b89ae 0x16543ce4a53821e)))) (q (q (q (w 0x454755479d8b1e 0x1b741e8855e94c3 0xec41d78c968abf 0x29de0798c6c94d7) (w 0x7820a3c6b5028d 0x15c462541e18dba 0x2aae65685dd0bbe 0x2b7e1998de70669)) (q (w 0x1bbc3558be50e41 0x346c2318c6095ef 0xaec5a74afd88c2 0x3922591c32b163b) (w 0x1b844a24b298c9e 0x29860908a60928b 0x3a22597c37b1ccd 0x150c4994b498dba))) (q (q (w 0x29d63258a749267 0xa0a5afc4e71e11 0x14ec041428389d2 0x2d863218b808107) (w 0x3722443c667110d 0x79c5f64b6588b6 0xa4631d829096e7 0x145a31dc6411599)) (q (w 0x6e45d24517877a 0x2b362d58e448c83 0x341a1aac6dd06a9 0x1b7c71a4b758b3e) (w 0x2e062ba8f0496f3 0x2e21d5c3ab0ab1 0x2e606580c30586 0xce33e80331c15))))))) (q (q (q (q (q (q (w 0x13cc27a8ac70bf1 0xb0e1e7849e8187 0x1aa431582bf1331 0x15663928ddc893f) (w 0x21b22fcc7310fc5 0x1a142de49998e62 0x267c15f862a8b7b 0x128a15fc6e50d96)) (q (w 0x1cc443544b98972 0x34ec14a89849713 0xf3c5b24b9d86da 0x185c04180dd106e) (w 0x22bc31f88468107 0x1bcc2ab870a906f 0x57409d80e88aaf 0x12ac2bc484782be))) (q (q (w 0x1d0c0748aa48af3 0x3a6423806f00d2 0x93a423cee910c9 0x120c4434aa595f2) (w 0x2d3c2ed8a370576 0x53c3e14af98656 0x44c5fd4ba3829a 0x82c214849e9757)) (q (w 0x17bc37486290426 0x1b7c3258dbf174e 0x278c1d085188853 0x3e40ad43a1827e) (w 0x1c94453406d80da 0x121e242848681f3 0x6360c6818f12d9 0x63e2418481169d)))) (q (q (q (w 0x127e15982bb0c4d 0x2efa313c64719e9 0x89c47d4baf8b2e 0xd4c54f4bb58c7e) (w 0x1cfc39a830101a2 0x8c14a8b6b0ea2 0xd4e2f58b150f2e 0x29a22ccc5990495)) (q (w 0x2cfa534c4e30b1e 0x117c4c34b3f8a7e 0x18b402b82d09783 0x28fa02bc64b046e) (w 0x24f2168c7ad0daa 0x1c6a51fc9851ca6 0x31c25e1cafb0d0a 0x163c5de4bcf8b26))) (q (q (w 0xbc62e4bd189c6 0x1eb637081210f5a 0x339a5eec6bf18b9 0x13e427a84d709b2) (w 0x53c29f8c1697cb 0x241e1c9890697d7 0x1c1a5f6c5af0f15 0x18dc3cb4bfb8afe)) (q (w 0x30361c98a268f2f 0x29fa60bc72710cd 0x16142594c1f95c6 0x1cc445c4c398aea) (w 0x1ac45ab8c1e9883 0x1ac44c54c1f8c8e 0x57a625cb570b0a 0x5f2099c1590266))))) (q (q (q (q (w 0x34ac69d4c518236 0x16a45914c5d8cf2 0x31866b087bc9647 0x1d9c2508e4f0849) (w 0x1ed634687b30f6a 0x29ba4b4c1d112d1 0x27e41994a6f8ec6 0x31b62d7894093f3)) (q (w 0x1b445e9802f12ad 0x3a6074844a98eb 0x1ec4225867b1a5d 0x322636e8ba6990b) (w 0xbba64bc649160d 0x18c39d42ef8152 0x134c5bf872080c7 0x160c5db4b7f8d9a))) (q (q (w 0x1a063408a30976f 0x3a2154c9810551 0x3a62b7857916b2 0x1c1a1d4ced90751) (w 0x26062bf85db08c6 0x23d409c8c950751 0x3a5a64dc5ab0372 0x3a265cc4cd0132)) (q (w 0x2cc431240e98372 0x1ad426986b1066a 0x8401382549663 0x216c47f8524997f) (w 0x216e33e86a88a4b 0x1492153c2a714b5 0x1d4685452590aa 0x166629d859890ab)))) (q (q (q (w 0x296e09f8d131949 0x92a66aca7f09ed 0x32bc6bf4cf588b6 0x22e46bf880c99fb) (w 0xc1c086833c9a0f 0x342e657832a867b 0x22fc6578cfd0e99 0x15ec39388c50616)) (q (w 0x1cc445c805b1152 0x2a961108aa48e9b 0x14924eac9d50a49 0x11944db4c2b9856) (w 0x170c2e488c088cb 0x2d7c78380128b87 0x26de0128a6e8b93 0x2d7e2f7864b12c1))) (q (q (w 0x23620a3c1471571 0xe3c7044caf8e4a 0x344e0a7875a99fb 0xb42430c8610a49) (w 0xb46370816902c6 0x1ea2228c30308a1 0x34de370820f1766 0xdfe2bd8b6f06fd)) (q (w 0x308269ccdb309f1 0x260461b4d4181f6 0x35863788b9d0656 0x1a241158c870579) (w 0xaf26b8c391056a 0xad4344822b156e 0x25642464ab78722 0x2b424acc6fb0b96)))))) (q (q (q (q (q (w 0x7d41424ad186ce 0x35ee2338b5c850b 0x31346e8870f0bf6 0x281c356810309e6) (w 0x360e17d857b1b02 0x15b438287e50a11 0x1d263a487208fcb 0x13e401385fb16b9)) (q (w 0x32da5aec93d139a 0xbec28883350566 0x2adc6a989408567 0x1b9c2e58c12956f) (w 0xae62ca82b8996f 0x28926c3c3ff086d 0x2f526ccc6e11772 0x28125eac10d029a))) (q (q (w 0x281648b836f0b06 0x11fc0228c9b0f09 0x2ec447a85df195a 0x6e476c815d0b56) (w 0x96c2d78ee08f0b 0x6e407d857b051e 0x11de23b866c9763 0x19c632884010ce1)) (q (w 0x326e1fd85c50945 0x1faa656c36f1a75 0x3ec39e4daf971a 0x23145c688b69b93) (w 0x20345c6880a9bab 0x23045c688b29bc3 0xae62a182b89167 0x28ea064c2f70191)))) (q (q (q (w 0x17744c08af9034a 0x1bc42d8832b1b42 0xbde2bd8d1b052e 0xc5a460c6dd1605) (w 0xdb469d8af9852a 0xcac546896c9bc7 0x15ec2c1880a951b 0x37b601684529bcf)) (q (w 0x301c58a846713dd 0x301e2338aea93df 0x2ad269ec57f1a79 0x1a064cf86fb0d02) (w 0x29f43e680e30fc9 0x7d451047cd83ea 0x1f942b68f148fcb 0xe00185248fcb))) (q (q (w 0xca24cfc3631879 0x77a510c307022a 0xc6458f41df8b42 0x2c6e58d85249beb) (w 0x52e0a583ed0a39 0x1a141f6c39314f1 0x271439588689bf7 0x114419b49c58e5a)) (q (w 0xeea228c3730666 0x366429243bb9a56 0xdcc1b6821a9a57 0x86a6ccc3110437) (w 0x30210dc0ef0206 0x3473b40c189c6 0x1ee44d08a5c9c13 0x26861f283b10f86))))) (q (q (q (q (w 0x337413785e91501 0x87c61a4a81846a 0x33760098e08986b 0x366617d8d990669) (w 0x338a704c72d10c5 0x8841b987651d4a 0x388617d813f066a 0x1c22716c36f0e11)) (q (w 0x38826f8c36d1be2 0x13ba710c2fb1c62 0xdf4292430d861a 0x13be726850686fb) (w 0x38d637184e11d95 0x1e2a67cccf90a49 0x313c39d8cc10cee 0x1ab437980eb01fa))) (q (q (w 0x313438588790e1e 0x2eea660c2fb06de 0x11fc50c4bbb8b06 0x28661b78cc10e16) (w 0x1e2a720c10914fd 0x2a742d78ae500c6 0xa3c55f80e90ade 0x57412d8ed90372)) (q (w 0x258a031c1b9026e 0x2cd42924a9d8236 0x3bd40d48510966b 0x325409c87848353) (w 0x28562cf8a148f0b 0x391635d86cd0a19 0x392603780f702b5 0xa9242ac13710a9)))) (q (q (q (w 0xbdc4b64e4b8cfe 0xcac6e742f78af6 0x1cc442585b10726 0x28ec4a04dcf9b9e) (w 0xa5c1ca81a5031e 0x1c2c2ee85db1302 0x15ec3788d1b0656 0x300a1c6c5b1071a)) (q (w 0x24c429243958ca2 0x300e1fd8c0e9263 0x1acc35885f713b9 0x16ac3c245f781f6) (w 0x210e6e788428f0b 0xd562a483d106a9 0xccc0968aef0a59 0x306c2924aef85f6))) (q (q (w 0x4960928524981f 0x131208cc1190a49 0x149222ac4550b96 0x15c42ee4307860e) (w 0x306e0da880a898b 0x373e1f5863d1d65 0xfca19dc33b0a49 0x3a3429243f38c9e)) (q (w 0x394e0a782469c9f 0xc76136831d04e1 0x1492102c2050a49 0xc8c29248f791ee) (w 0xc9e19385248647 0x1492192c3250a49 0xdec292437586ea 0x486090852486f7)))))))) (q (q (q (q (q (q (q (w 0x1492194c3290a49 0xc2c09443218642 0x4ae185812a8253 0x1492086c10d0a49) (w 0x4742924115822a 0x1b863708524823b 0x149236fc6df0a49 0xce4292431f863e)) (q (w 0x82610485248673 0x1492131c2630a49 0xc14292431b8636 0xde61bc8524860b) (w 0x1492105c20b0a49 0x84c29242118422 0xd2618583488427 0x8521a3c30b068d))) (q (q (w 0xc2c10e42158616 0x24864908524843b 0x149248cc9190a49 0x25cc2924a499492) (w 0x1c06380852492e7 0x14924edc9db0a49 0x299c292435786ae 0x295652a852494cf)) (q (w 0x149252bca570a49 0x2a0c29247798ef2 0x21f643e85249507 0x1492402c8050a49) (w 0x2a3c2924ac5958a 0x29c65388524951f 0x149248ac9150a49 0x2fdc2924b5196a2)))) (q (q (q (w 0x2f5e5eb852497ef 0x14925dccbb90a49 0x2fe42924bbd977a 0x1d163a2852497f3) (w 0x14925e9c30b17a5 0x207c2924b3b9676 0x10ae2158524903f 0x14921a0c3410a49)) (q (w 0x328c292405b80b6 0x2e1e5c385249947 0x1492599cb330a49 0x31ac2924417882e) (w 0x2df65be852498d7 0x1492665cccb0a49 0x34cc2924ceb99d6 0x353e6a785249a67))) (q (q (w 0x1492539ca730a49 0x370c29246978d2e 0x37a66f485249b87 0x14925ffcbff0a49) (w 0x24ec2924b95972a 0xe061c085249277 0x1492239c4730a49 0x38a429241118222)) (q (w 0x2cbe59785249c53 0x14925cccb990a49 0x32a42924b7996f2 0x399e77385249953) (w 0x1492734cedf0a49 0xc2c73941e983d2 0x36b66d685249ce3 0x14925d0cba10a49))))) (q (q (q (q (w 0xc2c0cd420f841e 0x39ce78185248337 0x14925cdcb9b0a49 0x2514292426584ca) (w 0x2e7e5cf8524928b 0x1492019c30b0065 0x258429243d987b2 0x11ee185847a92c3)) (q (w 0xd82530ca610a49 0x49c29243618616 0x2f465e88524824f 0x31d2214c4290a49) (w 0x2f742924c758616 0x1eb63d6852497bb 0x149273bcf0f0a49 0x1d342924d379a6e))) (q (q (w 0x288651085248e9b 0x1492168c2d10a49 0xc2c664433d867a 0x2f565ea85249993) (w 0x14925afcb5f0a49 0xc2c1aa4ab19562 0xd561f985248617 0x31ea18ec31d0a49)) (q (w 0xeca1e2c3c512a6 0x10921f9c4e518e6 0x942292c18f090e 0x1da24a9c93d0436) (w 0x31ce3a08389071e 0x3bda73ec0f51ba5 0x3dc7194e898b12 0x33062c18cc09c67)))) (q (q (q (w 0x33042d38a190bb5 0xdcc2c1870b0cd6 0xc1436b466b86de 0xd8c19446fd8dfa) (w 0x2a6e29d8a9a9433 0xde618283790651 0x13ba660c561030d 0x13be29a84e10dba)) (q (w 0x8a2746ca570c21 0x1b9c56e42298a8a 0x3b4411c872095bb 0x14ac5e386990caa) (w 0x1ba429486d10d9a 0x7c69642398802 0xbec19a83150456 0x34b60ea8b7c978f))) (q (q (w 0x2ace27085371565 0x1efc0298dfb1935 0x2d2e5a58ba89937 0x23bc6ee4e978806) (w 0x43c41783b09d33 0x20bc2274eab99d2 0x3a62759cce9021e 0x3540a84e998e4a)) (q (w 0x3acc74c859f142e 0xae449986b91d2e 0x138429d84bf079a 0x5406b80168573) (w 0x39c409485310a56 0x14ec35c86c31766 0xc8a06bc2b909c2 0x1a9c06280b1042e)))))) (q (q (q (q (q (w 0x22045a180530696 0x100c36d86c90a56 0x1cc4264853b0b92 0x1c467a852e8163) (w 0x14ec76585c902a2 0x116c2e0856a842f 0x5441d78531030a 0x4a0c2c2170d86)) (q (w 0x100c29d853114be 0x1cc405881d8897f 0x2ecc15c84c90bce 0x149c29d84e10a0e) (w 0x141c0948185097e 0x85c35c86e31766 0x2c615c84e10a76 0x5c2e080d71825))) (q (q (w 0x3c10780d50a62 0x3e05882b90a76 0xebc5d48161145d 0x138429d85c91d56) (w 0x20bc0878ce90572 0xebc0a784be8163 0x20bc05886b90a0e 0x138429d8ce9021e)) (q (w 0x12e400940b18572 0x10fc0ca869f0ad6 0x13402984c90bce 0x14ec20184bf0a4e) (w 0x2c400782b909c2 0x1cc43d440d78d86 0x14ec5df80d702c3 0x85c058800f0226)))) (q (q (q (w 0x1384058800f0226 0x20bc1d7400f8572 0x172428483d30163 0x1384007850b0d72) (w 0x15aa06bc53b0572 0x5c2e08c1301b6 0x1ae435d8ecb01ae 0x14ec15c800f0a16)) (q (w 0x1994159400f89c2 0x7f443c879706ce 0x35e17d831503f6 0x35c0798be71035) (w 0x35c60087f881af 0x20445f087ee81af 0xdbc50340d781ae 0x35e1b980d6830b))) (q (q (w 0x35c3fb8be11031 0x6563788d0881af 0xd8c398896d10e9 0x35c771888104c6) (w 0x4b475f850d076e 0x38d455985c509c2 0x15b42cb80cd0496 0x53406a8c5f0a76)) (q (w 0x542c780170a62 0xd2a0ecc00f0b2a 0x76453882178e62 0x3afc28683b701ae) (w 0x1714270812d029a 0x541258e351566 0x317c29d8597019a 0x163c00b853101aa))))) (q (q (q (q (w 0xc644cc800f0b2a 0x16542c780170a76 0x37b206bc4e1001e 0x76628284390db6) (w 0x76428683d31935 0x35c00788df106a 0xc642988ab30992 0x14ec1fd85c51d7e)) (q (w 0x85c5cd426389c2 0x22041f6885318fe 0x44003804d03b2 0x132406b800f02a2) (w 0x4b45d68ab30e56 0xfec2e28ebf0a62 0x138476586c90a76 0x244c229404d84c6))) (q (q (w 0xfec75f84e103b2 0x12e4029815083b3 0x14c406b804d0d0a 0x762026c3fb0b8a) (w 0x17140268bfd105e 0x132406b800f0a76 0x1c045a287f4809b 0x1bc43ce870b06de)) (q (w 0x3adc21b8abb0cc2 0x3464f83b1075e 0x1345b280131dfa 0x16542cb80d70992) (w 0x1384007856d0b1e 0x2c4c33d400f8a76 0x1da46b387ab0e82 0xc0457e8a370e7e)))) (q (q (q (w 0xcdc199861f045a 0xcac54f8a790d12 0x35dc28e404d8c7a 0x296c6664053984e) (w 0x1c4c02940d7844e 0x22da029c13f1a2e 0xf6405741d98e4e 0x71c0e8837b19ca)) (q (w 0xf546d6803d14ae 0xcec1098b7d0122 0x2be2e88dcc807b 0x2bc10bcbe710e9) (w 0x85e2e38216815f 0x200c09680e31ba5 0x1b84607875b0a16 0x2ad42ca82171a6e))) (q (q (w 0x138429a83190b82 0x16542c78ab4842f 0x98c0578d3684c7 0x14d418c821717d2) (w 0x21d2057c6e909c2 0x21aa10bc5c71ade 0x59419342638106 0x59675f8ee30a56)) (q (w 0xae61f2861f1369 0xc9a0e9c1d3170d 0x2d7218cc6b90d92 0x2c921ecc9cd1532) (w 0x39bc55a43ed8382 0x31ca25cc8210496 0x1ad426c83310212 0x68c0d28332897f))))))) (q (q (q (q (q (q (w 0x8940a283348347 0xef443b85168a0b 0x19f432c860a8a4f 0x1c9c4624531879e) (w 0x172615182148ad7 0x183a234c4690cf5 0xe8a2f3c65d0416 0x2032170c2e103a2)) (q (w 0x219c0e3894b1822 0x16c42a288b88d87 0xe4c361832b1c9e 0x22e2361c89b10ce) (w 0xb8465383871a16 0x3a2c36187d11e22 0x84436a8305050e 0x20b41908325128a))) (q (q (w 0x231419d81210dba 0x22e2361c8670e4e 0x1b8e2b68583177a 0x230a3cec96d1189) (w 0x1b8c3ce48358e5a 0xdf440683630e4e 0x22e44a58d308dc7 0x49c3dc879d0b06)) (q (w 0x48437186d509ca 0x20341b187270676 0x49e43386c306fa 0x7442f084af0fa1) (w 0x196466b46c38362 0x1e7617c83268dc7 0x263241ac83510cd 0xc9215dc2b70576)))) (q (q (q (w 0x4640be4853860e 0x6d44d8856a90ef 0x311c08c880d0afa 0x1cc445c88a90dd6) (w 0x219c0e88835024e 0x4b4258856a9103 0x219c39888b91102 0x21c6b981728963)) (q (w 0x84c3dc8b8f0a9e 0xdf417c83071b5a 0x1b7c375811911ee 0x15ac41a81270e62) (w 0x2a4c385454f90ce 0x178425686f11a36 0x15f40e085ad0b46 0x21fc45f880d1a0e))) (q (q (w 0x22a42f9854f1172 0x12c43e881270e62 0x25fa0e0c8670ad6 0x1ab4385870706e2) (w 0x15bc2d784ad0186 0x15f468386c30bc2 0x7040d881c7101a 0x1cc445c84b10fa2)) (q (w 0x22fc09388a910ce 0x11a2061c5f310fe 0x9dc6a88d6903ea 0x2c540738c06824f) (w 0x18dc4ee85ff127a 0x3a2a0e0c2fb0bd6 0x152441142778236 0x11a62f681eb0cde))))) (q (q (q (q (w 0xc2a258c46d0b39 0x12dc66e430b8cb2 0x138c234846d88da 0x160c503454f8bda) (w 0x153c18546c386de 0x11bc2488cdc8617 0x1b7432e8929087a 0x138c368854907a2)) (q (w 0x11a42f681eb0cde 0x11b45fb430b8616 0x17b427184690616 0x10dc04383b08617) (w 0xe742f044698882 0x11b40c2880e88db 0x15b45ec80e304ee 0x13342648b49094a))) (q (q (w 0x1b74059865908d2 0xc2c4b981eb0bda 0x1782059c3d10a92 0x6163ee87c70386) (w 0x1fb213bc96d11a1 0xc2e40787d314ee 0x2814237ce830bc1 0x133418581850166)) (q (w 0x10dc03084a50992 0x196405983d1087a 0x33c45ec41858ada 0xb0c0f6859d09c6) (w 0x144c14684130c9a 0xc2e2e881850dba 0x153e05989090fb9 0x17b62f0896702bd)))) (q (q (q (w 0x200c2a787271035 0x19be07186c28a9f 0x153a2f6c1bf0bd9 0x1faa2a7cc5f0cde) (w 0x153c4e0880d0bda 0x196405983d10616 0x7b467b430b8ada 0xa34209864d0a9f)) (q (w 0x614059880f0fda 0x3b240af45ed8616 0x85404c87310cdf 0x2f6401782a301c6) (w 0x1b143638e110c16 0x18432c83d10dba 0x5c1d846c3904a 0x17bc3268bc5005e))) (q (q (w 0x264337482383d6 0x1794063466f80c2 0xa9c337809d0d46 0x2fd40718d8d0c1e) (w 0x132405981eb0762 0x126c39883d10cb2 0x165436188230826 0x6142f6882514d2)) (q (w 0xb463a8bd8813b 0x17e2063c3d10126 0x17b441280c7013a 0x38b204ec6590166) (w 0x234430586f10cea 0x1b74576890f0d8a 0x61600784e107a2 0x15742ce854f1c15)))))) (q (q (q (q (q (w 0x19640638e71030a 0x2cc3f6880f18be 0xa9e185809d001e 0x35662f80d50309) (w 0xdc0c2c6a10c1d 0x12c42ae80d508ae 0x3c40782a70882 0x7ac185809d18be)) (q (w 0x167204ec65907a2 0x1b440448531104a 0xd8423d8bd91992 0xf4436e809d000e) (w 0x4a204ec6590166 0x142436884e51c86 0xf4436e809d0a0e 0x4a04ec6590166))) (q (q (w 0xecc298808917e2 0x2eac36884e317a6 0x1b740f585071412 0x35604e865907a2) (w 0x2f4c1d984b70ef9 0xf440f584e519ba 0x12dc6c341298cb2 0x1a8430542a78026)) (q (w 0x44c1d883b5086e 0x1b740f5812917b2 0x3542cd8593054e 0xc2e1e88659013a) (w 0x164c18580c70dc5 0x19641e8809d01aa 0xa9c7148452813b 0x2f6406086d119ba)))) (q (q (q (w 0x1b740f5812512c6 0xf4404e82650cb2 0x39cc264859c818f 0xec422783b3086e) (w 0x274132865903d6 0x3a9a06ac0c707a2 0x2452153c2a70982 0x352185ce290da2)) (q (w 0x27418583d1054e 0x11bc3f640d58cb2 0x1f4c09a884a854f 0x1294153846d101e) (w 0x38c53480c70166 0x3a9c266856d17b2 0x7ac32c830b08ae 0xf4404e8e7304ca))) (q (q (w 0xc7209ac0d509c6 0x17409a85e70d4a 0xc2c22b8ea700a2 0x138c5ec826503d6) (w 0xf4432c809d01aa 0x6dc1ce87d2826b 0x18425282a702be 0x31c0598135087a)) (q (w 0x15b45ec80e314d2 0x3a9c26684e31ce6 0x7ac18580d508ae 0xf4432c809d04ca) (w 0x6e40dd87c4813b 0x3560928bce818f 0x4d605980c70bc1 0x31e26680b3018d))))) (q (q (q (q (w 0x305a153cba50fd5 0x16a43ed430b8c82 0xc2c5088e250fa2 0x138c63880e30bbe) (w 0x4d406382a70ada 0x27429b84a5099a 0x172430542a78166 0xa9c7568e3d12ae)) (q (w 0x130432c83d10dba 0xecc59a42a7896e 0x13047568013002e 0x316c3ff430b896e) (w 0x49465885830fba 0xa9c1858b9f01c6 0x7ac09a856d018e 0x133425280b307a2))) (q (q (w 0x15b46788c70818f 0x193409ac1ed1a36 0x2ca4015867507e6 0x2ffc3268c2f1b7e) (w 0xf4436e81eb09da 0xa9e063809d085e 0x19d406381350415 0x2e440718de2826b)) (q (w 0x34fc63485931a7a 0x181c3f587f10fba 0x182c71e895f1aa2 0x196405986dd026a) (w 0x12dc26084a50a6e 0x2741b982a707a2 0x31e063820b03da 0x1e1209ac7270fc5)))) (q (q (q (w 0x4d460b872710de 0x27429b80b3082a 0x31e27680c70056 0x17843ed81c30ff1) (w 0x31c0c242a79a36 0x3372063c3d10cb2 0x203a0c2c4e509c6 0x38c0798c710b26)) (q (w 0x2f1a079c0b30fda 0x24f4647829306ce 0x3cc09f822f10f2 0x2cc3f688cb0be6) (w 0x31c45c823f198a 0x14dc26084b7030a 0x21a2185c09d0a86 0x7ac185831d9bd2))) (q (q (w 0x12dc0c280c7086a 0xc2e04e85430982 0xd8603981bd1345 0x22e41b080d5101d) (w 0x14dc26687d3198a 0x61406387ed1096 0x2742a184c1096e 0x6dc0af40d58166)) (q (w 0x212c03980d501e6 0x1f4c66280b30fda 0x12dc0c280c7099a 0x31e04e85430982) (w 0x3562c9811318e1 0x9b2063c30b018d 0x22421d805d1b1a 0x35463881230f86))))))))) (q (q (q (q (q (q (q (q (w 0x21a417980c70b26 0x150c1e8865901e6 0x2e0c38440f3813a 0x245c67b86af03da) (w 0xf44079880f06de 0x150c05987ed0cb2 0x22418e40f3813a 0x31c467581150f86)) (q (w 0x2742a183d103d6 0x13fc50c870e8617 0x27436e830b0ada 0x1b4c1e885e70cea) (w 0x1964079820b12ae 0x2e5419c886881e7 0xf4404e8543024a 0xc760448e0c8617))) (q (q (w 0x31c4675811508a6 0x382c662830b051a 0x19641e881eb0416 0x3cc04e8543018e) (w 0x1c9c69d88d0851b 0x150c407836f10d2 0x44c229430b813a 0xc740f5830b0246)) (q (w 0xc2e1e88659018e 0x346c1b0cdd711a1 0x19d41858c710ada 0xf44705860f198a) (w 0x150c14680f30cb2 0x150c6eb430b813a 0x16f435443f3813a 0x31c42b68d1b0cea)))) (q (q (q (w 0x21a440782f30226 0x14dc45c88d119ee 0x2742a187ed051a 0xc7422981ed0166) (w 0x7ac1e88659018e 0x44e1f9830b041a 0x4fc5ce8a331259 0x1a141558a790716)) (q (w 0x1c9c35482a511a2 0xb0c33e886905e6 0xa340898cc508ba 0x31c32c86dd01e6) (w 0x2cc3f688cb1106 0x2742a185371172 0x1404094820a81e7 0x1b4427189570a62))) (q (q (w 0x3ce32c86dd01e6 0x2f14089ce651191 0x1394271853119ba 0x22e436e86c70da2) (w 0x1fb4079884b0a6e 0xa36059809d0a86 0xbc21d83fd0225 0x19641e8867f042a)) (q (w 0x1fb4079884b018e 0x150c29b88b90166 0x36fc089430b813a 0x212c1e886dd0616) (w 0x22e405987ed01e6 0xc2e04e85430a6e 0xcc2cd8cf7101d 0x1fb407980c707a2))))) (q (q (q (q (w 0xce059809d0a86 0x85414082ed1c95 0x203c2c98c710246 0x21a4063865919ee) (w 0xa3405987ed01e6 0x150c0f68033198a 0x152a019c30b013a 0xdc638856d1a36)) (q (w 0x36fc2af8675042a 0xf4436e88690066 0xa3404e854301e6 0xcc32681128067) (w 0x3cc42585371172 0x2cc04e85430fda 0x1bec2988cc48067 0x2ed446440378d96))) (q (q (w 0x3962089c3e507fa 0x23240ae8d050356 0x44c21d8c2f00c2 0x212c063865907a2) (w 0x14dc45c813f01e6 0x2cc04e85430fda 0x167c4e583368227 0x89c6668ca50d0a)) (q (w 0x4fc42588c9109e 0xec418386d6851b 0x3b6c6178e29030a 0xdc14685ef0586) (w 0x196436e81eb0226 0x14dc45c80b30fda 0xcc079809d0a86 0x19fc108860e806f)))) (q (q (q (w 0x2ed470e82508227 0x2324427813f044e 0xdc70886e503da 0x212c29b88b9018e) (w 0x2742a187ed01e6 0xde1e886590166 0x38c0928d95101d 0x346c384856d18e2)) (q (w 0x1b14363860b0cea 0x22e432c83d10dba 0xdc46886f10066 0x2742a187ed0a6e) (w 0x213c06b428d8166 0xc2e09f884b1192 0x1f0c11bc2371bed 0x31c437f8115050e))) (q (q (w 0x61468d856d16f2 0x2f147148675198a 0x17bc32682c31b7e 0xdc468828d0616) (w 0x22e407980330226 0xf4436e81eb0fda 0x150c29b86590166 0x35a455b4033813a)) (q (w 0x1bc41b982fb173a 0xde68d85710afe 0x14dc05984bb0fd5 0x3ce5208033013a) (w 0x89c1288e1d0c49 0x4fc31f80d68227 0x1fc460a811281af 0x236c3c2428d8fc2)))))) (q (q (q (q (q (w 0xf4420a81130617 0x210c01980c70cb2 0x2cc32c80c7051a 0x18fc185411387a2) (w 0x105414681131086 0xcc063865907a2 0x2fec1d041138166 0x278c19a81df0c3a)) (q (w 0x1ac435586b3027e 0xd446b5428d8cd2 0x1c24127857f0ae2 0x89c4768aa50e0e) (w 0xa343f087f1182a 0x17a4627860b0cea 0x1acc35586b10cd2 0xf4436e84150226))) (q (q (w 0x2cc1b980330cb2 0xa3609a87f88227 0x273c4f185d50a29 0x4fc65283350d6a) (w 0xe8620a87848617 0xe8446d822710a1 0x183c14686750616 0x2cc1e8811303da)) (q (w 0x3cc01980c70cb2 0x1c9c18587e28227 0xac33a8cf3043e 0x13b4089864d1b7e) (w 0x31c32c83d10dba 0x44e05980f30066 0x2312185c6c51595 0x14dc08983a1982e)))) (q (q (q (w 0xe82089c0f3013a 0xfce079809d0a6e 0x1843f18ec91345 0x2dec393843b1972) (w 0x27429b80b30616 0x44c18e85ef07e6 0x1a541e88659018e 0x128c16580b487fb)) (q (w 0xf4432c831d1972 0x31c04e84330e3a 0x1a0c27881130d2a 0x44c063831d07fa) (w 0x19641e8860f0bde 0x38c2b68b90816b 0x10ec0448456863b 0x14745c883e50246))) (q (q (w 0x2eec3ee859301aa 0x196405983d103d6 0x16ac3688113018e 0x56206ac03307e6) (w 0x3540dc85dd063a 0x2d471e83d10292 0xcc1f985ab1c16 0x15b450f8134816b)) (q (w 0x82c49e80e31722 0xcc05980b503da 0x2d61f9811307a2 0x14542eb8cb9054d) (w 0x1ab4785851907ca 0x4fc01980c70e0e 0x183c33a80b30ff2 0x19641e884ed0056))))) (q (q (q (q (w 0x31e08983f301e6 0x21e46b4836d178d 0x206c071812502b6 0x31c2b685831722) (w 0x1fe4307813f0cea 0x2d401588e511be 0xf4427685f30bde 0x3cc01986590166)) (q (w 0x2d61f98113047e 0x31c2063c4e30251 0xcc49e80e31c8e 0x255c10580c703da) (w 0x14c408985010cb2 0x4d41f986dd016a 0x3cc05a89570056 0xce32c80b309da))) (q (q (w 0x1f8a05aca1d0c1d 0x13b448f40c78f0a 0x35620a809d0066 0x14dc46187271d69) (w 0x2742a3803301aa 0x4cc0338db08067 0x2762d184c480cf 0x1cfc5908b1d12a1)) (q (w 0x1ce43d587af12fe 0x2cda06ac7050cf6 0xa5c06a40f38b36 0x15ec68d8981069e) (w 0x356378832b1b02 0x44e4a08e1903b9 0x16fc1c9897d14f1 0x3ec6c98dc88247)))) (q (q (q (w 0x4ce3c083f88253 0x7762db85bf0895 0x7ae56b82ad1af1 0x1442153c03f17c9) (w 0x2f92156c98d008e 0x2644194431d96c6 0xfce6b7852a87a3 0x4ca1fcc0e30651)) (q (w 0x40c1e241338ece 0xff60f68b14878b 0x180a209cdcb0d81 0x30ec6a4442f852e) (w 0x109c23f8b608867 0x11b638284f8886b 0x20e2237c3431085 0x2f9c45b447b938a))) (q (q (w 0x125624a8e0288ff 0x126e19c82090641 0x242a251c2ad0ebd 0x6e455444e38712) (w 0xe44703898c89e3 0x61e65b818689ff 0x1e2c259877b1d29 0x1a1c2dc84888a03)) (q (w 0xb45124489831e 0x141e4f9870a805b 0x21c228ac36314a9 0x412298caab16b2) (w 0x109c210801d008a 0x109e2bd89cc808b 0x153e098813b0e69 0x157e1c88b9d1cf5))))))) (q (q (q (q (q (q (w 0x31e21a1c3431299 0x1f922dec53d03aa 0x1d3442445c98c8e 0xcec06188350dd6) (w 0x179e1b982f68bcb 0x29e4198822712f9 0x2a3439c83870b46 0x7b4552889b0746)) (q (w 0x36b417c854905c6 0x19dc5d08cf90ef2 0xdcc4b68d1b06c6 0x22ec2f2882d117e) (w 0x484370833b0186 0x179c454805b1086 0x2032171c5d10742 0x30c2b6858314e6))) (q (q (w 0x179c454805b0676 0xcfa2f2c5d10742 0x1c442f282e30362 0x2ea2171cc410742) (w 0x3c1d78ba30806 0x2cc5cc8a71122a 0x1c040f4833b18d6 0x2c6219fc4e10a72)) (q (w 0x14e409086e11636 0xb8c19f870109c2 0xdd46608bf8867f 0x7a45dc83af06fa) (w 0xcec380881f0dc2 0x15742ce41e98242 0x5e46a181d50db6 0x48419d814f171e)))) (q (q (q (w 0x207c38084710a72 0x7a41ed833e8bcb 0xcfe17187010bca 0x19dc2df85b712f9) (w 0x17b61cf83208bd3 0x180e08e833b02fa 0x29e411382210bd1 0x232c6878d1b11de)) (q (w 0x16244218393118e 0x3704301820906e6 0xcec0bc812d02fa 0x17a62a588ab023a) (w 0x17b2301c2731085 0xcec0be85e90426 0x25b42a545e9823a 0xdf440785890bdb))) (q (q (w 0x17a4524860786c6 0x37122f4c8ab0676 0x231c5998e770ada 0x5546d6849b0426) (w 0x203a312c11d0676 0x18941b1837d1472 0x1504467872711a2 0xb8c45585e9124a)) (q (w 0x299c50945e9867e 0x307a312c2f90d6a 0x222446c84f3086a 0x184a320c8e50c92) (w 0x189428286410dbe 0x295c4b6870f0cea 0x23bc11381228c4b 0x162440a881b1a1e))))) (q (q (q (q (w 0x48e31285850aea 0xbe43868a6711ad 0x238400d833308a2 0x206437883930b12) (w 0x210c397812311d2 0xdf41b1803100c2 0x1ca452489d50556 0x229a312c00b005e)) (q (w 0xd8c31288091472 0x18963948a4906fa 0xe4c3248db908a1 0x22d444c880b0de2) (w 0x189445b88b10f9e 0x184524837d0e52 0x210c0bb817d025a 0x75429e8d2d03a6))) (q (q (w 0x4742f4872f0b7a 0xb8c19d83730036 0x21f446341d3867e 0x16f632486431086) (w 0x231c36f85ef06bd 0x1ba429983e516c2 0xc94691880e8bd3 0x189619d86df1b86)) (q (w 0x7b4326c37d0641 0xef473b8b15101e 0x17a44648625118e 0x13a418388ef0b3e) (w 0x16f40b9806117f2 0x152c388833b021a 0x328c49288ab1746 0xcfc0e987310f86)))) (q (q (q (w 0x17b22dec33b05c6 0x24944a445e986c6 0x24ec27487111cee 0x17a419286df118e) (w 0x22ac2de8dc10b12 0x4341838ba317f2 0x74c398833b0f86 0x1cc42a582e3067e)) (q (w 0xcf41cf8ca28b7b 0x1f0c2de88cf0a82 0xb8c19d81d30e62 0x227459988c683a7) (w 0x158c3688bc501ba 0x1c44374875b081a 0xfce0a783f2867b 0xe4c1b483710329))) (q (q (w 0x227431e896d15fa 0x23241f983e50806 0xcec1b98589067a 0x1cb44678dc1029e) (w 0x2bd219ec54b1156 0xcf40e943698c7a 0x78a19ec33f05c6 0x9421f9c84300ee)) (q (w 0x87c11a884300ee 0x210c1aa88c68a83 0x18f432486431192 0x17a673b88c68b7b) (w 0xc840f6863d1985 0x82c1f945ed8676 0xc840f685ed118e 0x23241cf863d0676)))))) (q (q (q (q (q (w 0x1cb446781d10fa6 0x1af4369832487e7 0x18cc16780b68bdb 0x17b42a0805f0816) (w 0xcec1cf832103da 0x275205bc1d10fa6 0x19242de884314da 0xfcc374840d016e)) (q (w 0x14fc492816d02e2 0x53c008833b067a 0xcfc455872d119e 0x387a05bc2e303a6) (w 0x181c19083a303da 0x18404288430c92 0x233c44e833b02e6 0x1b540f6832282db))) (q (q (w 0x210c3ad82550d7e 0x53c030808502de 0x1ba4353862e859f 0x17a219eca55081a) (w 0xbac73a43f38dbe 0xc8c10f830504a6 0xb4c44e8011067a 0x87c531433d9086)) (q (w 0xcf40f68aa1049e 0xb4c20680071086 0xc8c1308a80867b 0xb9c4638305077a) (w 0xb3c1f9833d06aa 0x442de83a305a6 0x46440788cf113a 0x1cb419d8beb02da)))) (q (q (q (w 0x22ac303814f1156 0x1f4c216884282db 0x98616982e105b6 0x203c18283f30645) (w 0x7b43e9838105d6 0x89c67f824f00ee 0xb3e31e82d30676 0xb3c170c2f31085)) (q (w 0x232430383a304c2 0x2fac44e801102da 0x22ac39688cf0676 0xc8c1de83fc82db) (w 0x9866158305118e 0x174299871d0735 0x2cbc6998ca90daa 0xfcc1308287040a))) (q (q (w 0x2140b98119101e 0x2fac44e814f0022 0x98639688cf0676 0x13dc1288587172d) (w 0x38c0f68be51a92 0x232c1f983250646 0xe0421888c6859f 0x1ad4167880f1b86)) (q (w 0xcc406982f90d66 0x89c1b483e9066e 0xfc00882611086 0xe1c19d8beb113a) (w 0x18ca069c72d119e 0x17b40278a4f0d3e 0xcec08c826182e6 0xb3e20686e9029e))))) (q (q (q (q (w 0x1ba40a7833b04c1 0x134c5164261881a 0x844143835d0dae 0xc6c51a88c70bde) (w 0x7b413080e3063e 0xb3c40786e90022 0x84619d8beb113a 0x295436f864b0071)) (q (w 0x29fc121843484c3 0x1ad40fb85870662 0xef46a48a351506 0x36b40718261118e) (w 0xfc167880f0422 0x34c46483871196 0xcec5f5889d0b7a 0x22ac0b6872d119e))) (q (q (w 0x21411a8c6e8423 0x34c46482111086 0x2fac44e85bd02da 0x22ac39688cf0676) (w 0x17b40b7852e81a7 0x1034319805f0da2 0x210a108c14f0dd2 0x78e030808503c6)) (q (w 0x231c121c20b1085 0x38c1f28a3506d2 0x7b40f1817300be 0xcc417c832280bf) (w 0x210c407822707e6 0x17c6d68deb0232 0xb2c16082111192 0x53c069896f059a)))) (q (q (q (w 0x22742de816d070e 0x1cb4467833b17d6 0xcfc0e980b71156 0x162413b405f85c6) (w 0xdf41bd880f072e 0x2dc0b6805f06c6 0x4419f82e31156 0x1f6a02fc73103a6)) (q (w 0x17742ed8a8d017e 0x2045c781191bce 0x2de169833b0bca 0x2fc3db808b0fb5) (w 0xb4c2ee85db151a 0x34c2bd89a681a7 0x5b63d681e881a7 0xcec65180b701a6))) (q (q (w 0x34e19d816c816f 0x229a0b6c8ff0f6d 0xaac4b688b70246 0xdf44ea812d1bce) (w 0x29240188a4506c6 0x5b4005811d005e 0x2dc2cf86db01a6 0x18419d83731946)) (q (w 0x1f6c608881a816f 0x74e4b68123914e 0x22c1b1837d1bce 0x2b820f1c33b1492) (w 0x206c4ea8ad30556 0x236436f8dc3064a 0xc1c2bd8d4f035a 0x22dc45388e5107e)))))))) (q (q (q (q (q (q (w 0x2ec47f833b0f6e 0x14e40f1816f0142 0x3622050c843016e 0x176c6e1859f0d92) (w 0x304425786411036 0x22dc45387db0af6 0xfc040805111fe 0x2dc29c81690142)) (q (w 0x48a050c84300c2 0x71c0e880b791fe 0x1f6a050c7270142 0x386c40d416991fe) (w 0x15bc2f081c70952 0x22dc651857b04b6 0x23fc0dd88e50f6e 0xb5c16a833b06e6))) (q (q (w 0x34c393853f02d2 0x24429f8087012e 0x17c42182e30142 0x28647f88de812f) (w 0x21c393816d107a 0x3bdc45641e38122 0xa546b28d9b03ee 0x379c385870f0dea)) (q (w 0xd8c1be86df1582 0xc1c0f48dad064e 0xdcc00480cd021a 0x5b2004c1ed0676) (w 0x44c0ec40cd8e4e 0x1bd414a848108c6 0x1c2c38785dd0bc2 0x2b046f3839d12da)))) (q (q (q (w 0x22c1b1837d0e02 0xcec1b98a490062 0x22c00480cc8117 0x18412a82530442) (w 0x5bc5ee40099086 0x167c37486db0a66 0x53c2f085dd0fae 0x36b2028c0510102)) (q (w 0x142045c11906fa 0x17940408de7073a 0x33fc0f1833b0012 0x210c12a81ed0116) (w 0x17c171809700c2 0xc40f483dc8013 0x293c5d386110cfa 0x292c36f85ef0dd2))) (q (q (w 0xb22028c635103a 0x1ba441e8401076a 0x43418383268103 0x21343df86df012f) (w 0x14404880870102 0x210c31f86350676 0xdd40c38e3680a3 0x370c19281b11362)) (q (w 0x4341838bf91946 0x1efc2bd86df029a 0x34c0408837109a 0x18d419d853f010e) (w 0x14401788430c7e 0x13a41af8bf88103 0x293c3d28727060e 0x292c36f85ef0dd2))))) (q (q (q (q (w 0x1440178081103a 0xb8c00486350c92 0x10e2004c84300be 0x53429f81651052) (w 0xe343b9402f829e 0x12940174051915e 0x89c47d83e50bc2 0x10541b9872700a2)) (q (w 0x2df40d885f1025a 0x47401e884d158e 0x246459d8de71086 0x240a7823b0a7e) (w 0x6c44f5805f05c6 0x246459d8b7d1bce 0xb8c02f80090a7e 0x6d44d58438805f))) (q (q (w 0x641d883af1bce 0x2464417802f03d2 0x53402f80090a7e 0x29aa017c2e3029e) (w 0x198c52b403d9372 0x194420086e90592 0x53c017803d023a 0x2429f833b029a)) (q (w 0x27ac295402f85c6 0x4346f3882f091a 0x5e41ce811d0242 0x14fc48c802f12d2) (w 0x2402f82e30676 0x13e44e98db2805f 0x2060da885680a3 0x4846f38a151001)))) (q (q (q (w 0x25fa069c05f0232 0x2040b2c9d3094e 0x118c14b84f509ae 0x17741b989cd0cca) (w 0x38c77b859f0bb6 0x176c23181648103 0x55404080d282cb 0x4640908de7005e)) (q (w 0x2abc450408180be 0x1b9c29983e5081a 0x16bc5f240d3914e 0xfc0a780d302ca) (w 0x1ac4269866506e6 0x34e14b84f509ae 0x39dc4bf85af02c9 0x179c06980190f4a))) (q (q (w 0x1994171833b06e6 0xa5c26b84f908ce 0x273427a86ad0e16 0x1b7c6df40d380be) (w 0xedc069881d1496 0x38c4e6867509f2 0x4846f3810d023a 0x3aa2069c05f0232)) (q (w 0x20040aa87270c0a 0x34c08c81211bce 0xbc421805f0102 0x74439381d28103) (w 0xa8448c817d06c6 0x14e427085e51a56 0x1782069c33b0dc2 0x5960d881d11656)))))) (q (q (q (q (q (w 0x34e06988ff03b1 0x10220b7c38d11b1 0xcd44b6821f044e 0x299c6d682f906c6) (w 0x334393816f0426 0x2b1c19d83731a9e 0x229a066c57b1086 0x3341c6816f8e4e)) (q (w 0x4b40a6814f0a46 0xcec1b9817302fa 0x336069857b158e 0x5a4257838d114d) (w 0x1784393857b158e 0xdcc06681b103a2 0xbc04080d30af6 0x2602f82e30012))) (q (q (w 0x2364408857d0c09 0x2063028808805f 0x2d02066c59f18c5 0xd0c6f48209091a) (w 0x14fc04d86611cbe 0x34e19d841517aa 0x1e9c3e4857b091d 0x1bb445b41878f4a)) (q (w 0x74e4b689d711b2 0x22c1b1865b1bce 0x474104849b0686 0x28da0ecc5d100b6) (w 0xee43118ad306e2 0x204446c88d309ae 0x2ccc27a84f91922 0x1a2412f8a8c83c7)))) (q (q (q (w 0x2b4c1b8892f0cee 0x22b445781651a36 0xdcc0f188b71016 0x5966f38ac70676) (w 0x354c01f89bb14fd 0x13d427c86f11602 0x229c44f88a10f4a 0x38c0868165127e)) (q (w 0x2b1c0e983630642 0x9a4329865b043e 0x764179833b0686 0x379c39382e301a6) (w 0x17c2e8800900b6 0x20604088a682cb 0x2044d38b33005d 0x82c017cde70676))) (q (q (w 0x174402d80d302ca 0x17c004872705c6 0x181474f88088103 0x18d4139820b1122) (w 0x1c9c19d8de70102 0x16c17180d305e6 0x20602f85d10012 0x1e943cf8b330f4d)) (q (w 0xf840a6814f1cce 0x71c0458bd702e6 0x764040811906fa 0x16c06987270676) (w 0xb8c004805f0ba2 0x13a44a48bf88103 0x5c41cf893b030e 0x34c19d816b02c6))))) (q (q (q (q (w 0x23c04285d100b6 0x34c0174163812a 0x43443e85d100b6 0xbdc3d3402f8676) (w 0x11e40d040d38f6e 0x129435484770cda 0x99c14382cd0bc2 0x22c0c083a3040a)) (q (w 0x2fe443e802f06fa 0xdcc0698015021a 0x21402d82f30676 0x240408163011e) (w 0x17c2e8872705c6 0xbc0dd8168805f 0x243938081012a 0x35341d1402f80be))) (q (q (w 0x15ec1be81c7116e 0xcec179802f1bce 0x17c2e8800900b6 0x1cb440b40098e4e) (w 0x214a004c05f0012 0x2dc4390402f821a 0x26393800880b7 0x93202fc1d11a89)) (q (w 0x2e343d340818046 0x34e52080088117 0x58e0048a4111a1 0x58c06988f10055) (w 0x1cc439380091b5a 0x1cc4388816281a7 0x206a0b1c7310a96 0x58c3938a411776)))) (q (q (q (w 0x34e069837d0012 0x22aa0b1cb8d0011 0x240b188011776 0x2639880d30242) (w 0x21e2042c0851085 0x46c11440d38a0e 0xdbc2c1870e82c7 0x202462287c682cb)) (q (w 0x5a6004887906de 0x210a0b5cbef1b81 0x2dc0b5417184de 0x350c487800901c6) (w 0x53c0bd817900be 0x17c6a18168816f 0x167c0a7817901c6 0x38c5f7405f816e))) (q (q (w 0x5ec6e0800902f2 0x210a02fc05f029e 0x5a610f80b792ba 0x204c1c989e10aca) (w 0x38c6a18bef1036 0x1b9c295859f0012 0x44692848d1752 0x344c02f814f02f2)) (w 0x144c41e803c80bf 0x524613403d8a7e 0x2d7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412152194057900466201),(2,207993875794555023565875363844),(4,12953264180),(6,119860593524869),(7,123709488275657),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,69825498677273),(21,139649050722388),(22,73752444958323253210849413),(23,9002857885865545457716),(25,15369674953),(27,4685959441763011403829),(28,604184865318429938479321612437),(30,69823399088004176815374468),(34,2109568691251464584298080327868434),(36,1148555359436914878),(38,21103948867122002196346836104033542166),(40,110016271389517223442087956),(41,8560329651541592694809),(42,13825794191),(43,71939609694261269792940167),(45,5172633493308243056726681073467526),(47,35893517131683446139917663330385322116),(49,477434892520013849),(51,123615875086331373792002073),(54,382828509992763397),(56,9076811514592278274198),(61,257522661221307970810777108496),(63,178283314408939000453610389508),(64,1771072099552969424901),(65,1040457423105220809),(66,84121834545192),(69,954843394345042007),(75,9002839860471919697972),(78,69825498669088),(80,139653412601953),(87,8523409190181766955033),(88,108311694327940),(89,125908377215129),(90,8560320682279045922876),(91,7416460413525533196328),(92,62871743399174749788635270),(94,139654621298785),(96,9002997515050206601364),(97,8449572657244570042420),(99,7084234329728454680648),(100,8301971688004395319432),(102,122610378350672),(105,73752444949314399721979957),(106,314468810202492093086023884866),(107,4686017986907825578009),(108,571997517233665424539738456211),(110,127008962699471),(111,1013427027301343385),(116,3911146639524423548953),(120,184665178854596613),(121,64382863906313925882445969),(124,123708480929864),(130,15717068780756244143063044),(131,25388475337673277540712452),(132,468430992672440327),(134,84122639949876),(136,9002857885865813893172),(137,2150145891370613264440178894028844),(138,117107988783156),(140,86321931657268),(142,84122639835188),(144,117108257234996),(145,9371846795141497995361),(146,117108525670452),(147,1639361395613409321),(148,490939092184629273),(149,7822122130718134927413),(151,262470492037476332790977060868),(153,144297005607451747189217286823832900370498),(154,17114005528),(158,2150150837085292667578302660231172),(163,47833655091207),(165,51682885574663),(176,123704857116804),(177,73752776990693435527897241),(178,59380137893917),(180,7416460413523519143975),(181,6308945958),(182,1143994578694602849),(183,109964115820616),(184,8560118003803140194344),(191,4501284810151336230941),(194,117112150016204),(196,119859586490514),(198,69821203193877),(199,8523489359),(201,3837377657284981891077),(202,38387195144353520189653036),(205,544751652071309446774061629493),(207,4464440855001540362265),(209,3355713563),(212,3579096242847157231649),(214,6174416941),(224,299612623073483694428811108358),(231,101553347930352102320373776),(238,15053115179580162408514),(239,53332421566486),(240,75566940564456010818404530),(245,4685968447862754123823),(255,10773132750418941878276),(256,10773348923201055662084),(257,722987209224468274106188791845),(258,95119098552372),(260,92919806599220),(263,990910679572701236),(265,125905155432500),(266,774711505958502453),(267,123710025162944),(268,1026915284316102788),(269,32039670441028920833007637),(270,1026915284114505781),(279,3763527633344072458260),(283,9076843046387410395271),(284,77077544396112542662516937),(286,126455515504774),(289,125905154768936),(291,1040449725718405270),(293,8043748802220925706402),(301,53332018831392),(305,8523409190180961648740),(306,972894630654926900),(314,391851654716334102),(317,4501496501875354517541),(318,14647097636780345917465),(319,1806001728584532012),(321,9076770979995400216723),(322,32040260759357277675397142),(323,102266259734690),(326,10201579544),(327,53332622876704),(328,463926289976598566),(333,4381532850872712662539311218983007),(336,604180029024783579567373393972),(338,584377824726676274136057512110),(339,40805157536115261268631572),(340,584371778990724007074964283556),(342,4161183751),(345,2150190453584585937943940529537028),(346,3355828239),(348,67103352950386711415283774),(349,7449518127),(351,631425288912419899384035377314),(353,1099005318041018569),(355,16040190086),(360,64382088985431893978685492),(364,772460822341068900767429617575910729557109185769000714244),(368,12953460776),(370,995412629462950021),(375,7674624745370176069774),(379,69825498619970),(386,12550823988),(387,12013690932),(389,1148548762098712766),(390,302086991699690587105714937893),(396,1112490274037334068),(398,8052379083746471807875246555832326),(400,846777896022474804),(401,9002857885867223318580),(402,9002857885867223187508),(403,9002839868169239298100),(404,9002857882567748780084),(405,8523595838),(412,106115288604724),(416,9187523500929902125108),(418,136901614051380),(419,1116998273120665653),(420,1116998273120534581),(424,4094124070),(425,1182081070102621274382749052140319357108658182),(427,604172774658092072706648473652),(429,9076770979996205965462),(432,15033417824),(436,4464575976736203194409),(441,67),(443,869298643609600157),(444,9002853371271070253108),(446,106115556941876),(447,262473817284497086815886540806),(448,55617007907890002828402740),(449,105563585749045),(454,572015433302581314),(458,1071983719337238694),(460,13503588675189469765710),(464,14362329174),(466,80273342496835),(468,17614360255194815450199050153248342034),(469,262468981064588178354757353476),(470,216060880781411),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,1204384537726240838788763832915610643194134574),(479,13503588686185123004494),(480,1946361864),(481,6778691661),(482,55531041890309),(483,11953868503918762827780),(484,11953940561512800755716),(485,11953940565911115702276),(488,604171565252566992884712636468),(492,3394583755116859719700),(495,9039863975001919627396),(497,1026937276964839556),(502,53331481567249),(506,12027664488512367419398),(507,98530332314965985013850118),(508,9002857882567747993621),(519,631424986976031819071848169606),(520,1035941177416278150),(521,3837359667078278750276),(523,7859209280796557885492),(531,59380138156052),(532,71939794170730649237487668),(533,544758000333999643854560608308),(535,468429891147636781),(537,1012665480648702162090817134598),(538,299612925304997159177395142664),(549,15053020595190753755202),(551,923326993851793540),(552,3910988990995329368068),(553,932334193106534532),(554,77078097834465200302645448),(555,986377388634980484),(556,9408852905719624155286),(557,119860593524899),(560,468425493705203782),(562,8187912261),(564,4706053881015717916507464719810692),(565,9371981942711529709673),(566,490939093191467028),(567,106115288473640),(569,611612505554079163135789662260),(573,119860593524856),(575,1144030859222229017),(579,8523472967),(580,572013783364001862),(582,7933005284632488460420),(586,9076843046387410673871),(588,8523726871),(591,468430990793498671),(592,14647043593583743614985),(593,2068969206397961819525047444979716),(600,1008927827197304988),(601,262472305868950137102397882384),(602,40878264097695863098152565068404097049),(604,574470072655547270769302569096),(605,8523620377),(606,11207614486),(607,17614380569794185001388756693380546564),(610,53332622925856),(618,8523538517),(623,14757823148216879308818),(625,5838954549),(629,74357940935342691024519315),(631,69219305198682468769243342),(632,6509764628),(637,328784215422476295),(638,9076798001594171441305),(639,69827176079407),(640,1182081069604059418390190195560087866774667280),(641,9408879935014238273736),(642,3355779079),(644,990910679573102740),(648,4161183766),(650,1022418281489211444),(651,3837377681477190885412),(655,40134322102279),(656,436889298781020182),(658,572014332582895624),(659,3837377677628094783524),(661,999917878962077846),(664,2150175601326982523293919311396896),(678,1040455222470844551),(679,1751936540608749572),(683,6376087612),(684,1843326),(687,1819524075560099893),(689,628947897159993720095716720790),(691,69825498578961),(692,572010484694515741),(693,117660697215062),(695,53332421550112),(697,572010485097168925),(700,436895898267099168),(704,436891499951816733),(716,4564091872093458728512109260570781),(730,6107619353),(737,9408852910117939150934),(740,65289853027069074268921897),(748,5704917069),(753,74357239909522245437104278),(755,8523620437),(760,15436906723),(762,3837386691975651647561),(763,454917993894682649),(764,15100739608),(769,8560118009300698333224),(770,69825498677277),(775,1062977070777794724),(778,2576128482901506729126833940480006),(784,50581091942429),(787,3726571094802407170056),(790,1071984270166769830),(792,60480052568105),(796,495452590638293065),(797,463910896545333273),(806,7121271964953813876788),(821,436896996167843869),(824,8523368657784785150085),(825,139653010940109),(832,42374233824928107588562347179885576354),(837,1648378493358686254),(838,1648386740299874350),(843,9408839381174766108724),(846,1144045712428351662),(876,9187586561773334364313),(879,16443547700),(880,16443416628),(891,69826371084375),(894,77078097897519442973646900),(896,968391031027605556),(907,38387896273771601955930159),(909,8523726945),(923,8523137049),(924,572010485164662857),(925,1787965337157812228),(926,414377898519330836),(927,1751958533056086060),(928,1823994134176776196),(929,1842008532686258180),(930,959351393092788276),(932,631423777755140872551546732710),(933,123615321494837635043082244),(935,207993875794555024665588318212),(937,3219749),(938,3252517),(940,3350821),(941,8523368657784918950023),(942,3252519),(943,252559716987521837668862312452),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(950,604182447060917304153515196564),(951,3837386691975785865248),(952,9408879931166014644374),(954,80273342496875),(957,3252549),(961,3252551),(962,477434892654280729),(963,14942340130748496445506),(964,14942268070955837972498),(965,14610298737421724516418),(966,14647120165776485146642),(967,218259904036963),(968,125351507066948),(969,3355754521),(971,544994935452770372),(972,15052907998602865475600),(973,3285359),(974,9002839860471583375411),(975,1026900988382969956),(976,2150173130585465956269840052797468),(978,900800198816596040),(979,954843394345042004),(980,105562915258500),(986,1405098050492722692196226897592938316041494546),(987,1143994578694602878),(988,963850593599782998),(989,1819515279198765102),(991,1035908187637710950),(992,684627416702812184),(993,1008886589873487968),(996,657604719426961424),(998,534854476256143907571915726889),(1004,113261375807631),(1007,53331481927712),(1010,65289853040595266313822249),(1018,981897982155882520),(1021,32644834507272616415928373),(1022,3837377668281373466665),(1026,8117535783463230349364),(1027,544992186539229222),(1038,1026930674324283433),(1039,990910129816936500),(1043,1026930677142986857),(1044,108312969494662),(1047,163),(1048,53332622934033),(1049,25388475337674377253666820),(1053,1116972980930379896),(1054,1040449724912705683),(1056,101715093651496),(1057,1376296),(1058,8523538485),(1059,14363033792),(1066,4899151889),(1068,8560262140434176327816),(1069,8781695140107338227888),(1070,8117540287059971874949),(1072,77078282130749906077515828),(1083,65288783381671362859958324),(1084,4026966036),(1085,328785314934104084),(1090,17614177713508382658974751463701684228),(1091,4095636594410358423596),(1094,69826370846742),(1097,7969952819276588228755),(1099,7674714813513627435144),(1113,981902380739707084),(1120,8449599695888791928980),(1126,38387305703209776183558160),(1130,68912756696696125531791401),(1137,8523395679932775022742),(1139,17614096554156082120614521895129235460),(1141,31435871780660140451684425),(1143,1040478),(1144,6510272597),(1145,59379802611780),(1146,53332152991769),(1148,9408879927867479834831),(1149,468430990793293846),(1150,463922444504735766),(1151,1040481),(1152,47830903496724),(1153,66498963579883003948712076),(1154,8254898198),(1155,8523595798),(1157,5838979125),(1158,17614299395583884019244364937715302404),(1159,9408839395470833500310),(1160,712771),(1162,7969952822025367101492),(1165,81915763957768),(1166,495453140528439366),(1168,8117540287063797211188),(1169,13540387581146570522690),(1170,977365238222078024),(1171,980480551227314681445693800480),(1173,8523368657784919367830),(1176,101708315557912),(1178,5838782483),(1179,8449622213886123122823),(1180,8486529217774857560160),(1181,1112492474402766900),(1182,3557064724),(1184,262470492037476332793191841836),(1185,3837377660034230853670),(1187,3837377671029682503685),(1189,963858841211764822),(1191,88521223381088),(1193,262474723536031839884859965448),(1194,17614238560733868883469583798646128644),(1196,5172559208745083154613084496306308),(1197,8560320698775009263749),(1199,69825498357789),(1200,1044961022799355956),(1201,7969952819276588228756),(1202,64987179116064012466552977),(1205,14832607354),(1206,8523579452),(1208,65288783381671362859958405),(1209,7969952822025031721012),(1210,74357940935341591244529842),(1211,8560262140434176311432),(1212,8560262144832491298952),(1213,12818202662),(1214,274854729019115366590001463342),(1215,269902968788186869195566759980),(1216,67076719624269),(1217,9002970490152766119957),(1218,4026966052),(1219,262473514794756239832910438404),(1220,57181383041069),(1221,454914145604223049),(1222,4161183782),(1223,14499438108649850052614),(1225,15905800284),(1226,1144020420103487504),(1227,95668787273862),(1228,15436882022),(1229,436895898602479645),(1230,1026930679088848965),(1231,103910359081028),(1232,4706091024053079385222146354610201),(1234,53332152623112),(1235,139652204601428),(1236,83015275585544),(1238,73753035317191151377662044),(1239,3837359656632179630088),(1241,436871705521209361),(1243,2150158272584468679683760567369749),(1244,127007083225174),(1246,16845209692),(1247,29139205824517),(1249,16711680126),(1250,249),(1251,2555838656236901012812690897838146),(1252,495453140528119846),(1254,59379802611732),(1255,7248511027),(1256,468396903785209861),(1257,454914145604149268),(1258,869298643609600052),(1259,6174695484),(1260,50583239688252),(1261,9002839868169843277876),(1263,314468810276252043934337310764),(1265,47834259308569),(1266,436900846605959197),(1267,53332622417945),(1268,436896998315434009),(1270,3837283095438514528281),(1271,6571800324508520073554724399644681),(1272,3557081110),(1274,463918595274252313),(1275,463926292795432998),(1276,47833453936662),(1277,71939646587759314225987749),(1278,328785314934104086),(1279,4464440867097980248089),(1280,238708374114467845),(1281,31435797881075160882421785),(1282,53329870954521),(1285,9003002017000365522965),(1286,604181237950603217833564741682),(1287,3726571094801937383449),(1293,57181517570055),(1295,53332488675353),(1296,9002970478055991173172),(1297,139654687866976),(1298,9002984003701568995476),(1299,4161159193),(1300,4058752127208035762198),(1301,47834460299284),(1302,46734747344916),(1304,71335183677961896652873934),(1305,2576128491667288936085707345477676),(1307,314470321470415540720478142508),(1309,51683154108442),(1310,7969822193993922060423),(1311,32038969428721474224758790),(1312,1040471),(1313,65289410679057909577621637),(1314,7969822190145161576581),(1315,972894627433259077),(1316,846777894210412596),(1317,1035937873579024425),(1318,463918595878494230),(1319,9076843046387410083975),(1320,6510329885),(1321,7859245309593845407878),(1322,1022420481855488052),(1323,1022418281489924148),(1324,52231030382612),(1326,127558852305022),(1328,959348643239198744),(1329,1040457422433992870),(1330,3837359656632179826705),(1335,2150158272584468679683760567369732),(1338,1108012517295775942),(1340,8523726910),(1341,4464566973385440542788),(1342,486445941139406884),(1343,32039670540121858879045636),(1346,468429892825489444),(1347,382843355748802585),(1348,2150190453584585897409895756611588),(1349,1787965337627713540),(1350,58337459990946486665592924),(1351,8412688192242478899252),(1352,53332488708128),(1354,8523595801),(1355,56631627472937),(1357,70126220946838673564442760),(1358,7969952819276588228761),(1359,4160954387),(1361,572010485097603104),(1362,468401852191678500),(1363,463918595274424342),(1364,2147688468),(1365,2150175606767148711559750597574688),(1366,6571768138067424790125690472398852),(1367,468430992672604201),(1368,73752592536779443454320692),(1369,1148536116775346377),(1372,47832111587335),(1374,22542136057863),(1375,53332018855968),(1377,32038784983802034472189980),(1378,4624934147632914851794180778467380),(1379,876636),(1380,8523620414),(1382,702645111263821911),(1383,6577340475),(1384,6174498869),(1385,6174498845),(1386,9408965508355497582782),(1387,69827176046639),(1388,6510256195),(1389,17046528094),(1390,9408839394920943370390),(1391,10847144909993683369990),(1392,3910970979345934680080),(1393,3837377684775725506565),(1394,262470492148165809933201719312),(1395,83019436843090),(1396,8523395679932775022793),(1397,25390246441303524251942918),(1398,9076798001594171465878),(1399,74356907868128913899634741),(1400,40134926139417),(1401,58830852235300),(1402,468430990793490473),(1403,631423777164660360175984369734),(1404,490925348289355796),(1405,1071983720276877513),(1406,572014332448677958),(1407,1148544913740849353),(1408,57181383336013),(1409,9003002018100078477460),(1410,8560194582591139094664),(1411,3837283095438648746009),(1412,572024229395554336),(1413,436899745617936407),(1414,6107603012),(1415,136352394887288),(1416,8523368657784785150088),(1418,468430992873914404),(1419,1040453574143418569),(1420,604183655912936430039030988932),(1423,4949472509843348838667799039115412),(1424,122408425186410819356295234),(1425,69825498636335),(1426,53331481591825),(1427,53332622442525),(1430,1837537924649435182),(1432,74357129228999522687541286),(1434,64383048409769162318782516),(1435,66498484090639526938181777),(1436,67075914219597),(1437,968391031362986036),(1438,7248552027),(1439,8523395679382079217814),(1440,574473094970082794893887996036),(1441,8560262138234951311495),(1442,69825900912665),(1443,574473094970082798742581878982),(1445,4990007617582904262690735348285575),(1446,69823657410009289765077124),(1447,8523726942),(1448,64382089098034530724585524),(1449,3837359656632179695633),(1450,436893149622231072),(1451,468429893161033801),(1452,53331616145440),(1453,3837386691974577856580),(1455,127008962355252),(1456,4464566976134219612168),(1457,14647097636781151133702),(1459,7674638256168252850309),(1460,1148538315999994054),(1461,722988418740655753939327975428),(1462,9408947490108965724358),(1463,454914145603756037),(1465,574474001627545014367587459225),(1466,4990005125682344693487488872734815),(1467,436900845800595473),(1471,77078097870489597529219142),(1472,4422092718320006588942732399190107),(1474,8523620381),(1476,15302664292),(1477,4990042280206309504225034221305990),(1478,712789),(1479,7969822190145161560199),(1481,574473094970082794893888102536),(1483,3689691127350883926025),(1486,8523259949),(1489,8265109703064537825376),(1492,9076770979996407218326),(1495,8302007727800288780421),(1496,477434892519907353),(1498,544992184458616854),(1499,53331682893849),(1500,73751743860435316169031732),(1501,6510272541),(1503,8117540287063193264261),(1504,262473514794769751731304177668),(1505,8523427204579470598241),(1506,1108012517094449353),(1508,544991084745760809),(1509,67076786634805),(1510,4464575992129231691817),(1512,1013430326977044532),(1517,70126220946839223790018693),(1519,4161183769),(1521,9002984002601856114836),(1523,8523259929),(1524,9076798002144061571207),(1525,7933005276386017091719),(1526,119687567288493311418531906),(1527,3557007380),(1529,1573027),(1536,8523259926),(1537,65289927291497307480203399),(1538,9076798003793396162695),(1540,10133946418),(1541,7563957791726800871560),(1542,8523235353),(1543,1013428127953821748),(1544,53331213131793),(1547,17114513494),(1548,906210194384796718875747663942),(1549,954848889419759649),(1550,7969880750134456926341),(1552,55528894308372),(1553,238715522013962260),(1554,544994385696727110),(1556,707149264137011284),(1558,477438192128532521),(1559,140203236565190),(1560,589329584920792348176835461254),(1561,20272877106370138091793196425368715270),(1562,1148545463832068135),(1563,314468809833471633322033012780),(1564,262472305979648617592566333456),(1566,53332018757692),(1567,51682885484566),(1569,53332622835729),(1570,53332622778385),(1572,8302034750497363271830),(1573,468429892288618569),(1574,50581092057133),(1576,65289853400915678606860424),(1577,1765472083670319150),(1578,68009936535594184767242373),(1579,1040457422434017446),(1580,1148544913942175945),(1582,572014334059495469),(1584,13540410107939457957927),(1586,631423777755100336306609701014),(1587,56631627259945),(1588,69826371133527),(1590,2150175607070007400802309141545004),(1592,8449599694789079015572),(1593,32038969473756369778688004),(1595,114905475432480),(1597,454892702778163205),(1598,3837386660635610390535),(1599,56628405936150),(1600,47833453633555),(1601,463918595274121235),(1602,1010191112280821755587106193452),(1603,57181517258799),(1604,1062976521022120100),(1605,4058752127208774099017),(1606,5704687645),(1607,47830433693704),(1609,207996898847158476719700115462),(1610,51682885181459),(1611,4464472393944773500953),(1612,9371914347487110922366),(1614,139650929770592),(1616,722988418703555085364703068164),(1617,65289927187891973176582196),(1618,51682885287961),(1621,123158255108183),(1622,69826236555293),(1623,125359426093156),(1625,1144037465621504206),(1626,5756041750219114127413),(1627,1148538315999994006),(1629,274853519207743932435632537604),(1630,2150158272886700134584118252052486),(1631,468412297619251205),(1634,1008926177124515936),(1635,262470492037476332790507159556),(1637,4949373464362417805378079053742104),(1639,69825901010991),(1640,454892702778335252),(1641,67103352950413652806238343),(1642,262468980880201815603684622340),(1644,314468809944183624061193527349),(1645,572004986935435337),(1647,15717068780757343856017412),(1648,16948995716527066676862577939511820292),(1649,391853302507315220),(1651,262470492295739760873408970758),(1652,990909029500002437),(1654,47832916992025),(1655,51682885648409),(1657,140203236565158),(1661,9076870068535266394247),(1662,252559717614711136174987091972),(1663,544992182982221832),(1664,7969822190145161552008),(1665,56629010014249),(1666,56629009915929),(1670,382835107062530056),(1671,8523137046),(1672,69825900912662),(1673,8523368657784918974599),(1674,3959857172),(1675,8560329651539981877273),(1676,11208220697),(1677,8523710556),(1678,47830433603591),(1679,74357719601440902301278233),(1680,6308945939),(1683,47833453936665),(1684,10773132750418941878293),(1685,534855084593248318369779728436),(1687,7248502869),(1690,3837251556495415607321),(1692,110016271425549869557055508),(1693,8523710524),(1695,572010485164728400),(1696,454910295165706265),(1697,65289853441461269392728214),(1699,454896551270432809),(1701,17614360195764928003663795611616092181),(1703,55615052269255674131193908),(1704,3959857188),(1705,572024229798355023),(1706,247613398103503846055725809668),(1707,17614380564832752441413005195878645764),(1708,55531444805705),(1709,32947139744644019507281964),(1710,17614380569785721819540063253036343300),(1711,3837359658831538552840),(1712,314468810091798115645391388725),(1713,68010268698602296885616785),(1714,262463237744544753136515039236),(1716,7248240693),(1718,262474118076930293647676858374),(1719,1826943),(1720,572014334193319983),(1721,10134478898),(1722,69825901010985),(1725,4021840607618468773892),(1726,65289853400911829846261893),(1727,53332622876701),(1728,67076719550524),(1729,436895897931448373),(1730,2150158270771006118241827769647143),(1733,50583239565331),(1735,6107603004),(1736,3837314625581896466439),(1739,8560302678878136615108),(1740,32038489759326863750217732),(1741,468400752277233669),(1742,7181320242),(1743,1148544912062988454),(1744,69825297096763),(1745,3837197511650619736100),(1746,14610298739071461736514),(1747,46732801286149),(1748,89618654216292),(1749,77076437483354237013114904),(1751,117657945415704),(1752,15089733919008555704326),(1754,13429680096205456506924),(1755,495453140528185385),(1757,2662693),(1758,747666814557536356),(1759,1099008066954502340),(1760,869283249036984348),(1763,7248248883),(1764,414377898519330841),(1767,4686017986907825840153),(1768,50581561843748),(1770,139652339761278),(1771,17114595424),(1772,8264848494286016135264),(1773,123705863905308),(1774,17047494782),(1775,17046683744),(1776,117661972529180),(1778,9371648620262064889941),(1783,3837341644433029365768),(1784,67073766473773),(1785,8264843990133075779605),(1786,332153976198160758330770122894113783742612),(1787,9076843046387410395302),(1788,17114792056),(1789,1958015),(1790,53332018872340),(1791,2150158272886700134584116373004294),(1792,69826370846771),(1794,69825498636350),(1796,16711745608),(1799,51682885386247),(1800,1112516666678870180),(1801,126455716831366),(1802,16644841592),(1803,16711942240),(1804,262471398990104467996261335084),(1808,32039744282051160784052249),(1809,864770299802665033),(1811,127007486189734),(1812,8560320698774203703348),(1813,90715413979165),(1815,436900846203306001),(1816,29140413947945),(1817,238718270792998917),(1820,1035953269560516713),(1821,1035953272043544681),(1823,3579091728801565245449),(1824,17614380569794185001388763292597895172),(1826,1130522268021588116),(1828,328791911534084101),(1830,1031444175731146949),(1832,69822545518633),(1833,8523364153085175996551),(1834,55529364168745),(1835,454892702778236933),(1836,56631157776425),(1837,262474118261451777580300820486),(1838,56628405936153),(1840,6308945990),(1841,56631157776457),(1843,532373459644927459483718492212),(1844,4645216558143371612435585889779764),(1845,454917443333464069),(1846,463922444773285961),(1849,8117540287063797563444),(1851,55615052269249076255948829),(1852,723016526376655785801453731844),(1854,46731190542358),(1855,1144000075715584033),(1856,105563586043937),(1858,232759024621407228233905127428),(1859,65289669010057028514816145),(1860,46733270949908),(1862,604184865318294815094921658420),(1863,238713322386694149),(1864,8117526769666905841817),(1865,105563317608481),(1869,1035953271506673769),(1870,1026930679089143913),(1872,1035937878343884905),(1873,9371981927318366920809),(1874,8052379075887457743594241323638805),(1878,119860794826885),(1879,3837251568588701106181),(1880,4058752127208035762239),(1884,77076990962261284754079877),(1885,9076811516241478590662),(1886,544994385696464934),(1887,1103503968993730758),(1888,65289853238753650522161189),(1890,2150165698411241641351949769031684),(1891,40878264097695863098152565067800059912),(1892,105562780213273),(1895,22541666271249),(1898,534854177714488233604045406340),(1900,17593863946245),(1901,140203236565127),(1906,609133602681357510002217107588),(1909,53332152680477),(1910,1108013067185733795),(1911,1044962120633180246),(1913,869275001425002622),(1914,53332488618047),(1915,50583239622676),(1916,53332488618063),(1919,10134478901),(1920,3136275284443231625238),(1925,67625804152854),(1930,454914143926263849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcdc0c0c3e51869 0x347c18583871a4e 0x61e372868f027e 0x68646386431139) (w 0x20ca07ac0f51d11 0x76615681d38046 0x1e5a0f1c543175d 0x3a1a0f4c67708ca)) (q (w 0x1cc45f941f7899a 0x209c7778e388417 0x155c26242118c6a 0x4c401187428453) (w 0x2740ae815f0896 0x16d476c8884813b 0x8ee0dc81390b56 0x30f427c836307f1))) (q (q (w 0x1c9c3d4425f8af6 0x99e330884284c3 0x170a137c6e11441 0x133c06442738b8e) (w 0x59e0b382d08193 0x300a13bc6e11561 0x1b9c22a42c18a7e 0x8e62e682388593)) (q (w 0x15a165c6471405 0x19946ad40578d26 0xb3e36f8e8c859b 0xa82168c0b11ccd) (w 0x199c4be42a18dc2 0xb5e332897e85ab 0x26da171c3a714dd 0x40c63d42e7874e)))) (q (q (q (w 0x7ae15881ea85d7 0x3062158c5551701 0x15ec61c42f38c6e 0xc7e3638b7e8637) (w 0x122219dc6430869 0x7cc09e433d87e2 0xcfe4108680827b 0x277a1a1c37318e5)) (q (w 0x1f343f24355888a 0xba6174884286bb 0x210a102c2051085 0xbc442142db85b6) (w 0xd7e32d884285e3 0x210a1bac64f1085 0x194c421437b8cba 0xe6e32a8842872f))) (q (q (w 0x210a19cc3391085 0x95c42142f585ea 0xb7e16f884284af 0x210a16ec2dd1085) (w 0x2644214095812a 0x26e04d88428133 0x210a047c08f1085 0x224421408d811a)) (q (w 0x82610488428113 0x210a118c2311085 0x8d442142338466 0x81e1038842846b) (w 0x210a106c20d1085 0x96442140938126 0x97612e884284b3 0x210a135c26b1085))))) (q (q (q (q (w 0x9c4421426984d2 0x9b6136884284e3 0x8621cec23f132d 0x8fc10a4219847e) (w 0xd2e11f834a842b 0xd1a051c23f0145 0x199c3da423f847e 0xe7e00487a8868f)) (q (w 0xe943ba80e90f82 0x9cc68787b6874f 0xec42978ee5025a 0xebe289844f0766) (w 0x343c477812d0535 0x33144f883a68537 0x1b9c29783af025a 0xecc1d8829b0f6e))) (q (q (w 0x1e942298457089e 0xf763df8227074f 0x54439b84590f6d 0xecc1d887c10aa6) (w 0x6bc1c78aaa87c3 0x38c41f9c1a70712 0x89c17d8d0313e2 0x3314130816c87f3)) (q (w 0x113c11383e10a7a 0xf743df845308ae 0xd7c32586570f4e 0x15c4548416d8cb2) (w 0xe943ba83f887c3 0xa6c37387b687fb 0xff43e18535075e 0x5b432c87a508a6)))) (q (q (q (w 0xd7c32587bf044e 0x1e4c1808ae08537 0x18ec14583af90aa 0x1f0403c8253190e) (w 0x5b4113829b0e02 0xd7c32587a50f7e 0x2c43ba86350cb2 0xa6e29d8d9682db)) (q (w 0x102636f82430c21 0x102e2b68a0b1279 0x1164294853d02a1 0x54628986e704e6) (w 0x87c531863b0f7d 0x18440f683b104a2 0x5b405883b50dbe 0x1ea400487c100f2))) (q (q (w 0xa8e151821484e7 0x16142ba83e91b09 0x354469a82511b92 0x12940f687a7160e) (w 0x19fc152860f1462 0x1dd4140828905da 0x185c2298457074a 0xa261da80b100f2)) (q (w 0x15d46868a370931 0x1e9c6b4836d0b0a 0x1b7433a8d1b1a76 0x1c9c308860f0f6e) (w 0xe9403c8289042a 0xed4058816d04e6 0x14f41fc8cc4842b 0x1dd436e87a707ba)))))) (q (q (q (q (q (w 0x114c22b844f074a 0x1f041398617082a 0xa8c3054215842a 0x8543d442898c22) (w 0x2c40b682730512 0x3c043e04215876a 0x29e45a781af16ea 0x30bc31487b70d0a)) (q (w 0x1b743d382150f7e 0xed413982890d72 0x6be0b683b10162 0x14443e0812d1891) (w 0xcac3e1859f17be 0x10241d883931592 0x6bc1da80b102da 0x9ce23787a8842b))) (q (q (w 0x854151c2610f6d 0xbb64e2883a854b 0x115c77282610b9d 0xe3415143dd88a6) (w 0xf7429c82a38f4e 0xf762e883a50eea 0x1ba43db80370f7d 0x182c33a83dd0dce)) (q (w 0xed405884090eea 0x1b74151403782da 0xde1d28775006e 0x1efc6178be70f6d) (w 0xa94324863d0812 0x5b41d880b1076a 0x37ec3db42a38f82 0xed461786e90c52)))) (q (q (q (w 0x8540a887b6854b 0xec415287bf0c7a 0x5460b6844f0766 0x1f0a10ac649035d) (w 0x18c662415182a2 0x1e94019829b0f4e 0x2c41d287750546 0x114c22b844f0762)) (q (w 0x11ea151c7c102da 0xa96227845308ae 0xf76152839f0545 0x15ec3e4859f1061) (w 0x14fc66281f71dca 0x113c1d880b10536 0xa8c0b6845308ae 0x1b743d386b9054a))) (q (q (w 0x7dc10a87a483ef 0x2c41da83dd0512 0x5420fbc2a502da 0x7dc15282a3006e) (w 0x14fc04d843c806f 0x7dc01b87a502a3 0x2c40b682a50546 0x246c51240378762)) (q (w 0x1ae44d4852e82db 0x2c455f87a702da 0x14ca0b6c3b30762 0x5443e083b31352) (w 0x2c41d887a504ce 0x2a8c6ff837e83ef 0x1b9c0ae87b70276 0x12b4147859f03ee))))) (q (q (q (q (w 0x14dc3e487a70952 0x10ec21b80610132 0xe943ba85e1094a 0xa6c66280370f3e) (w 0x1f04227845308ae 0xec43d2826702a2 0x26458241f78162 0x12940b6421584ce)) (q (w 0x14dc21e843700c2 0x70c0fb857b0f4e 0x5443e082150f92 0x1e94133829b198a) (w 0x115c22783b10162 0x29fc219416d88a6 0xcec1d3804b0896 0x2c046ac83c516c2))) (q (q (w 0x10541d28775073e 0x1e7c0b683bd0c86 0x33475f41f7806e 0x646148b1f0a12) (w 0x58466284af1822 0xec405881f70f4e 0x114c22b844f0766 0x33601b816d082a)) (q (w 0x1e9c66283bd135d 0x27c06685390a7a 0x114c22b844f0176 0x1e7c0b68643082a) (w 0x7fa04fc061006e 0x274c3ac80fb0006 0x112c293842f16de 0x2c345808c3d0af6)))) (q (q (q (w 0x1c5a05dc6430be6 0x2cc43240cd8d12 0x10f20fbc86b10c6 0x18420ffc09b04ce) (w 0x1ee214dc35f0dba 0x8f2151c7a513ee 0xa8a11ec6170502 0x8744b987010a92)) (q (w 0xecc3cf80b1047a 0x346a11ec21f03ca 0x30bc33a87b70816 0x2410e86dd1462) (w 0x7b41da80b10f52 0x114c22b83b10766 0x71c65a42a383ca 0x26341c383a3130a))) (q (q (w 0xa7c10287a9054b 0x95c12c821f03da 0xcec12e82a28677 0xa941b1898484bb) (w 0x90c11e42a38f52 0x7b412e87bf0546 0x8f612b8259043e 0x1ee212bc6e516d9)) (q (w 0x30b43cf4259971a 0x2e343dc803702da 0x1efc20a8775073e 0x9761da83b104ae) (w 0x1e7c4b98c6703fd 0x9743d380b30a92 0xed405882570f7e 0x1d9212bc3b10766))))))) (q (q (q (q (q (q (w 0x33c2c1873b15a6 0x21e40fe81fb03a6 0x3b045ad41d3930a 0x1ee437985391282) (w 0xe9452686b7159e 0x18f42f58b570eea 0xa8e2c1810684bb 0x972152c0d113ae)) (q (w 0x7ec3ba83a503a6 0x26140fe82a501c6 0x17ac17d810910f2 0x74e0aa84ed0c7a) (w 0x97615d822b0c45 0xa966e88983062d 0xd8c1d181890331 0x71c287856d0e1e))) (q (q (w 0x1f0c0b280190236 0x9c404a80ad0e62 0x115c3d4846f05c2 0x81c33a867d0766) (w 0xa6c30581e5047a 0xed405886dd06be 0x71c2d88a8c815b 0x643db846f05c2)) (q (w 0x5961b782610f52 0x143c3dc856d1a7d 0x62605886b90dd2 0x31a438a8b750f71) (w 0xed40c486290d0a 0x62637883b10766 0x874139809f0c05 0x18e414082df0f72)))) (q (q (q (w 0x114c3cf86850d3a 0xeec69d409f8f7e 0x1aa433a8b3d1ad2 0x33404f873305c2) (w 0x6243df85eb1aa6 0x1bc460880190236 0x1dd41d282610f6e 0x2b43cf86430dd6)) (q (w 0x114c2e8844f09a2 0x27e3e484af082a 0xd9c0b282b11281 0x113c0588775074a) (w 0x2d5c0668c5d08a6 0x1bc46a985eb0c86 0x2b43cf82610f6e 0x1edc37880cd03a6))) (q (q (w 0x190c3df85eb04c2 0x1cca066c0ad0f3e 0x2a410e860308de 0x7140c484a50196) (w 0x2544af80190236 0x98404f87b705ea 0x2b437580cd072e 0x15240ff409f8ba2)) (q (w 0x2b60b087c28153 0xec405487a5013e 0xefa04fc0b1105e 0x37c3e187391642) (w 0x1da43b580190f7a 0x319c1b787050cee 0x2a942e4835d1aa2 0x1c9c3db86f1173a))))) (q (q (q (q (w 0x2c43ba83a503ea 0x1ee429c82fb013e 0x1e7c41781ae8153 0x2a63dc809f0152) (w 0x2bfc3748bc51965 0x38c3df8509162e 0x3c3cf8cd118ce 0x2c405487a50166)) (q (w 0x14e417d809f076a 0xcc3d240a98f72 0x33632286490f3e 0x27c06680a90f51) (w 0x364415187c28153 0x1ad417f8545004a 0x1f943fe8f15062e 0x13b40aa81f51a8e))) (q (q (w 0x15b43578a0c82cb 0x184c33a870f0e12 0x62636e82a503da 0xa2432583fd0f7d) (w 0x1e941da80b10dba 0x35720ccc09f0066 0xc5c1898c2303e6 0x64286836f01c6)) (q (w 0x6643e180df0a8a 0x20bc3df83b307d6 0x1b743d282890c96 0x2c43ba83a50066) (w 0x2a404f80cd076a 0x27c06687e48333 0xdbc2a281990f3e 0x37e05880df0032)))) (q (q (q (w 0x27c0cc8c670f3d 0x79c713845a835f 0x1edc2528d3e83a7 0x19440e9825708d2) (w 0x3a444b1856d0b26 0x74e08d80b10a92 0xb520ffc2c50739 0x87653e86770e72)) (q (w 0x1c1466d86b10bfd 0x31a41aa821d110e 0x74c3d28ef31646 0xdb400c81af0f7e) (w 0x1f0c0b28d5106de 0x3343ba83a501be 0x1e7c0fa87a90152 0x661cf809f0332))) (q (q (w 0x1eda04fc35f0811 0x20bc01b40a99a36 0x643d38b8d0f72 0x171c3db40df8f3e) (w 0x34443df41659ade 0x1b9c374812d0f6e 0xec40b28ee50a56 0x22c3dc853d105e)) (q (w 0x1041a1408b8032 0x86c6cc898d0333 0x29f46e8829712a6 0x15ec39e810301de) (w 0x19140fa808b0f86 0x643d3877501be 0xc3c4e9408b873e 0xef42bd8517187a)))))) (q (q (q (q (q (w 0x1e7c0d7c64301bf 0x20bc12c816d006e 0x643d3839f0116 0x4b460087b68117) (w 0x594772852b0dce 0x22c3e188b30a7a 0xec4227845708a6 0x6600c839f105e)) (q (w 0xbb2045c72d0f51 0x35043e040198032 0x39743e041658032 0x19d469d41d38032) (w 0x192c0f28da90c1e 0x1efc05885f3006e 0x33642408c96843b 0x19d43428d1b169e))) (q (q (w 0x183c61887a507ca 0x79c6d489b91dda 0x192c06e821d03ca 0x20ec0b2879f006e) (w 0x74c3df89c50dd2 0xed40588775074a 0x59628980190f82 0x1ea42bd87310f85)) (q (w 0x183c33a80fb139a 0xd7c058803703ca 0x74e00c87c102ca 0x144c321821102d9) (w 0xec4314421d8f3e 0x1edc1da868f14ba 0x17ec2368a86847b 0x34ea094c0fb0252)))) (q (q (q (w 0x1edc3788d1b061a 0x17f421387c30e4a 0x8742fb81290bfe 0x59400c87c101f6) (w 0x4a617681d30f3e 0x189c6a880471aad 0x1e40fa8a0f0596 0x94454487be808f)) (q (w 0xdb41b3830f0c96 0x1e7c36e81890512 0x21ec4fe80e7008e 0x2c43ba83a500f2) (w 0x33474784e1076a 0x22c41d81290f4e 0x73a023c0190f82 0x324c3bd80730f2a))) (q (q (w 0x1efc5e68c7d078e 0x1c142ee859f162e 0x1f941ae81f50cee 0x1e9401985370f3e) (w 0x1e9c0668e8f008e 0x20ec00c87c10252 0xfd417940478116 0x7043c087b3013a)) (q (w 0x4ec4c78b250ede 0x17ac0af815d0f92 0x9b43df80610132 0x79c1088eef0f3e) (w 0x5b4019826703ca 0x144c3ba83a50f4a 0x643e081290f4e 0x11c170808b1076))))) (q (q (q (q (w 0x1dd41d2812e80e7 0x109204ec0190f82 0x8a404e84a716aa 0x57c0ae8d5f061e) (w 0x22c41d80730c86 0x4ee0fe80190f82 0xc3c2508229124d 0x1f043ba83a501ce)) (q (w 0x1ca0b2c0730032 0x169404e416d96b2 0x17742b8809c8313 0x643e081590312) (w 0x7f40b2816d0313 0x1c142ff413b8276 0x59618a83170d66 0x1ae476384a1124d))) (q (q (w 0x59407180e71606 0x177c2b685710b3e 0x2c43ba83a50bc2 0x4ec09487a709c2) (w 0x643e086430fbe 0x5b6045883b00e6 0x39c250809d02b9 0x5943c5809d81ee)) (q (w 0x4ec3ba83a50ae2 0x643e086430fbe 0x5b4253808b1076 0x2743e0413b80e6) (w 0x1dd41d2878b0032 0x2744a38188813b 0x129c09d85dd0b4a 0x20ec32187df02da)))) (q (q (q (w 0xda039c0730116 0x1cc3cf829b03ca 0x1e9c1da80b1008e 0x1f043d481b90252) (w 0xe5c11e40378032 0xde01b80ac808f 0x1ee400c8a1f0f81 0x1ce0b087c3006e)) (q (w 0x1e1411d81b916b1 0xe94039808b8afe 0x1ee400c87c10eea 0xde0b087c3006e) (w 0x3bca023c6e5008d 0xb4400c87c10052 0x1ea401b81610f86 0x1eda04ec25900e7))) (q (q (w 0x29043dc4047808e 0x1efc023c04700e6 0x1e9c17680cd0c6e 0x17d44e340ad813a) (w 0x278c28e871309b6 0x322c1f5813f13f2 0x17ac1d28b570bd6 0x1f0405680470f7e)) (q (w 0x33603987b90032 0x323a094c2e316d5 0x1f0401b8d29003e 0x4ee03987b90032) (w 0x2c544f782e7191d 0x1d5c3bb81290276 0x1dd41d287870ec6 0x3174066809d006e)))))))) (q (q (q (q (q (q (q (w 0xcf437881e90bd6 0x1ee405680470f7e 0x643e082ed00e6 0x136c2d98cee8253) (w 0x1ee400c87c10252 0x150c6cb412980e6 0x1cc2da87b88277 0xea20b0c0190f82)) (q (w 0x4ec3e181c303d2 0x278c1f282150f92 0x1dd435786b50606 0x99c04e87a70162) (w 0x1efc06681610f4a 0x1ee409f82ed008e 0x59600c87c100e6 0x240459282e706a5))) (q (q (w 0x4ec3e487c30386 0xe941f283f1042a 0x1e9c01b80b10eea 0x5843d28267013a) (w 0xcd41158a1b019a 0x11c3df813f02ca 0x1ee400c87c1015a 0x248c17940cd80e6)) (q (w 0x3c2c28e848b03d2 0xe9409f80cd1452 0x1efc09481610eea 0x643e080ad008e) (w 0x33617680730f72 0x1acc16a8b570f49 0x16e42d98651056e 0x345c44683370666)))) (q (q (q (w 0x4fc05683a5187e 0x9843db80d70f7e 0x33417680730f72 0xb52094c0190f82) (w 0xf9c35884db16ae 0x194428e85190f4a 0x4fc1d280530e26 0x643e080730f72)) (q (w 0x2b0a029c3910f7e 0x346c69d858b085e 0x4ee378867708ca 0x1ddc0c9819f1559) (w 0x1d8c33c898903e2 0x2d3c2dc813b1466 0xe441c580530dee 0x9843db80d70252))) (q (q (w 0x1dd41d280ad019a 0xbb403987b9006e 0x1e7c04e80190f82 0x30bc2b680a880a7) (w 0x7941d983b10a1e 0x36fc32586750c22 0x27d467187bf01c6 0x14c019809f0f4a)) (q (w 0x1ee404e87a70dc2 0x643e0803700e6 0xc52029c0b1076a 0x7e07b815b003e) (w 0xca2039c4c91535 0xba430140a98dc2 0xba416f8286815b 0x5d411f809a8163))))) (q (q (q (q (w 0x99c21f40cd82ee 0x49432640d78136 0x278c30e89f08253 0x315209dc6b1027e) (w 0x8c1004161811e 0xd9c17e8d510626 0x1fd20b2c7530ec2 0x17a0b6c58f0b2a)) (q (w 0x43c029405f810a 0x64e057886c8313 0x25620cfc2e5177d 0x2acc0cf8b690b26) (w 0xd8c4a7819c8383 0x166c1eb8508839f 0x7961c3804883a7 0x1a14359897b15a9))) (q (q (w 0x79e1138db7155e 0x7f620282350c59 0x312100c08f1af9 0x9c4220805508ea) (w 0x130c226826705ea 0xbd430140c583b6 0x8565c58ba88423 0xdd42f7820d12b5)) (q (w 0x8761ed8a24841b 0x1b84285896b0649 0xe4c7008a268453 0x142442e83de8477) (w 0x8f63398cb30a16 0x1c270846f00bd 0x95e170860280bf 0x9661e7865912ed)))) (q (q (q (w 0xc82130c3db0e01 0x852139c11d0412 0xc4016421589c2 0xc1c1218326805b) (w 0xc63708841151e 0x376214dc0331139 0xa8e0bb817b010a 0xa963018e1302e1)) (q (w 0xac601380251279 0x24f443c83670279 0x146c2428518858b 0xb4665588688597) (w 0x17fa046c08d0421 0xa6a171c67903f6 0xa6e46489390c7a 0x250c128806515c1))) (q (q (w 0xd9451f80eb1aca 0x7d46688aa506d6 0x19617d8e571caa 0x7d4080857d0e79) (w 0x99c34781fc85cb 0xa1c102860283fb 0x5aa173c231009e 0x16ac73042ed8b56)) (q (w 0x148217fc3eb05fb 0x8cc6fb430d826e 0x89c4e44315872e 0xe4c57a82b9062f) (w 0x9cc01787a88573 0x90c307402f9082 0x9ce726867d06be 0x201c48e8c6105e5)))))) (q (q (q (q (q (w 0xb9e173826a85e7 0x5c009800d00a5 0x81c33f8c88801b 0x21404780368027) (w 0xde16888b8802f 0x180a0d4c1a90bc1 0xedc4cf4329812a 0xd7c12182cf0642)) (q (w 0xcee0478052859f 0xde416f82e70c06 0x25c1af81190702 0xb9e12188410dbe) (w 0xc7438386ab0211 0x313431e878b05ae 0x129c2b7810985f6 0x21bc42f85790bc2))) (q (q (w 0xcf631e80df0af6 0x28ea1aac4a71df1 0x6a42ed436b8b4a 0xdac08485d906f3) (w 0xcf417d81a306aa 0x18f4437885f01be 0x21942bd886310da 0xe428a8e8881bf)) (q (w 0xb9c167880301c6 0x21ac1af82430dbe 0x208406f88411a9e 0x1f8a06fc86310ca) (w 0x219406f810980c6 0x37e434885f10de 0x37a061c8410185 0x8b447d40df8e4a)))) (q (q (q (w 0x37a167c3ef028a 0x71c4b840df8e4e 0xbec62683d8867b 0x5142408cbc86ff) (w 0x96c2f085dd0ade 0xacc09680cd0362 0xdfc07180ef0206 0x15ec6c18c4d06ce)) (q (w 0x1054375886f10da 0x37c17d83730a7e 0x87c13440cd90d2 0xe062bd837e81df) (w 0x37c3f180fb082a 0x219439280cd10d2 0x82404e40cd908e 0x21040a7814d054a))) (q (q (w 0x2b610280ac8723 0x14fc420839102f5 0x31425c439f8136 0xe440bc8cb70232) (w 0x24c404d853f073e 0x21a403182670fc6 0x33406f837310de 0x16442cc40c5908e)) (q (w 0x2646b181cd087e 0x33629d820b0996 0x18341db86d307a1 0x19d406fc6df0c1e) (w 0x31639280c4839b 0x272105c1c910ed 0x2e00a800b0022 0x462bd89d71bf9))))) (q (q (q (q (w 0x564ec83b70169 0xa9204ec0c510c9 0x73202ec17100ba 0x1c9c04e40b586c6) (w 0x2e005882a813b 0x18ac317840d058d 0xf5401e405580aa 0x10041cd809b02a2)) (q (w 0xcc2062cc57046a 0x15ec62689f107e6 0x274679821f05f6 0x736431886f10be) (w 0x21a40e681af10d5 0x3ae401e41af90c6 0xe5c04d853f16e6 0x1004347839503fa))) (q (q (w 0xe020e6caff0da2 0x7343f1886901f6 0x211c04e81af082a 0x69c58541af8e4a) (w 0x6be39381ae834f 0x184433a83b711e5 0x17bc12186df0c1a 0xa1c182832683fb)) (q (w 0x90c36f83150072 0xe5c00585ef16be 0x7f61ba81fc8017 0x190c49884130175) (w 0x7f4435899d1a9e 0x2ee437857b10c6 0x21bc05d81cd0211 0x2741b98513035e)))) (q (q (q (w 0xb7c11982708177 0x2ec4344109872e 0x17bc68f40bb908e 0x1c9439380ba835f) (w 0x52c690875e8177 0x242c2d5816b071e 0x5740738cfc8297 0x2f7c09b87931db2)) (q (w 0x5ae17d81b909e2 0x2ec0e6c72710c9 0x1b341f281e68177 0x4b4373852d0a56) (w 0x71459b41e798fe 0xd9c37a8d8083fb 0x1cec5688764858f 0xa1a16fc3731b16))) (q (q (w 0x337c6fe43818dfa 0xe241c787648723 0x2d9c051439f88a2 0xe9652a80388147) (w 0x14c21d3c30512e9 0x2a9451f43a98fbe 0x274449e43b185f6 0x89c0a0834303e6)) (q (w 0xbec2828d0318fe 0x55c3a88ca083e7 0x3a921a1c9d10a9e 0x2f7c1cf815b0712) (w 0x41c16243b3826e 0x1e1a083c2fb1572 0xed62b7857916b2 0xa3c12d83e117d9))))))) (q (q (q (q (q (q (w 0x9f656c81b904fa 0xeee2bd8db51879 0x201c1488ae305b1 0x89c3188a970bd6) (w 0x362c6d381988523 0xdfa0ccc2fb1c62 0x9343248d83061e 0x35944f8819904a6)) (q (w 0xbec1638d8b1c62 0x15ec56383731b4e 0x1d641018aa48333 0x1eac3d88d7b0e7e) (w 0x275c6cd86af0dea 0x1c2c61e83bb0e1e 0x80e2bd8ac71dee 0x6d427983b50791))) (q (q (w 0x2b0c1d585d90eee 0x69c77a873f0ed2 0x15ec5638373071e 0x34e421342d9869e) (w 0xb64101430f8af6 0x32fc6cd84f88407 0x1d1c254807c85b3 0x1cfc08982251dea)) (q (w 0x17ec552824f04aa 0x1c3c35786f5077a 0x2b1c1b9870b187a 0x1f6580857b05b2) (w 0x6d41f08c6d13c9 0xd3c1b9838f1586 0xc0c06783348227 0xc089807c876b)))) (q (q (q (w 0x2b1c10185f31602 0x1f62bd82d90332 0x261c3bf84a90e95 0x9f477a841d0792) (w 0x894089c57b158e 0x119c14a824f04aa 0xb6461e8d8f0e1e 0x176408942038af6)) (q (w 0x23cc112857b1dea 0xa5c12782551a5e 0x15ec16c82030526 0x7c433c8a7c8227) (w 0x1f62bd807d0226 0x30f438780251af5 0xf22008c57b0022 0x1dec0da84f304b6))) (q (q (w 0x69c1cf8ac30756 0xd3c2bd8ac7071e 0x192432280110332 0x3fc187402580fa) (w 0x3fe39f8ac30f56 0x8601380210499 0x8427c801d0101 0xd3c01280ff0442)) (q (w 0x6642bd8ac70022 0x4603e86450c92 0x207200ec72710d9 0x743478cf3072a) (w 0x860d38335043e 0x18fc2bd870b0d5e 0x15ec01040258176 0xa5c4e780bb0c7e))))) (q (q (q (q (w 0x1f4008857b004a 0x305a008c0bb0a26 0x46008802191e2 0x22744638c59006d) (w 0x18fc32486451192 0x446eb40258176 0x2cc41c840118e4a 0xb6467f82270082)) (q (w 0x4b463240418af6 0x2bd419b868507ca 0x1f63738227062e 0x26341638d8b1ac9) (w 0x2062bd8ac706e6 0x267429381ed04bd 0x1c1c33a842910d6 0x1b3c37788630e16))) (q (q (w 0x1c9c02487710d76 0x4b4040801d0d1e 0x15ec56382d908a2 0x2ec388807d06c2) (w 0x2041b0407d8022 0x4dc3f840ff9b4e 0x218a089c86d0012 0x273408c805112ca)) (q (w 0x41440187cb0f5e 0x5140da81bb0e82 0xdcc74981370282 0x167c2bd85dd0362) (w 0xb642288727025a 0x2ec008857b158e 0x1c4403e80ff1bae 0x7fa028c0110176)))) (q (q (q (w 0x2e5a03eccf31db6 0x273c59c84f30bf6 0x2cc451680ed0d5e 0x2bd40208331049e) (w 0x1062bd8cff044e 0x1040ab8b311bf9 0x331a020ccff044e 0x51458683550786)) (q (w 0x2674431886b0282 0x3b6393857b06e6 0x104089807d0ee2 0x15ec16c8ac70dce) (w 0x1c7409680bb0022 0x3fc56382d908a2 0x14400887110af6 0x305c38883610176))) (q (q (w 0xbec7184041971a 0x1c2c14b870680a3 0x416024801c81ff 0x1a3c679839501d9) (w 0x87c1138c170226 0x3fc35789050662 0x442bd82d900a2 0x2ec5c6804104f2)) (q (w 0x106392871106c2 0x3b64e78b390599 0x44e4c2821b1279 0x18fc46d898d048a) (w 0x2403187f082af 0x236c43681570333 0x104012863f0022 0x44a0ffc0bb06e6)))))) (q (q (q (q (q (w 0x263410f82451b7a 0x191431f80110e22 0x218a008c0bb0082 0x80e62c81138e4e) (w 0xc10dc0090fdd 0x1924289820310d6 0x8601080bb0c8a 0x10401281ff0022)) (q (w 0x69c4f840118e4a 0x362c0408d650083 0x2b1c1b98da7058e 0x3212040c57b035a) (w 0x2b843b584ad0952 0x2b1c1b983891dea 0x3b20d3c57b035a 0x3b635786b50602))) (q (q (w 0x321c07681a70661 0x3b62bd81ad044e 0x6661b9819910d9 0xa4457184bf1315) (w 0x321c07683c30bd6 0x6b40408199044e 0x44388857b158e 0x3b66eb80bb06e6)) (q (w 0x3b405d863f0039 0x34252885a81db 0x6662cf85cb0bb6 0x66433a89bd0209) (w 0x192c06e807d0852 0x3b4347861705a6 0x440408c170af6 0x21aa082cb8d0176)))) (q (q (q (w 0xabc57041998436 0x90435a83510662 0x145c4c58c3d14ca 0x320d3c57b077a) (w 0x8e45b48b730982 0x2bfc200853f0da2 0x1f8c4318651072a 0x6640d387270d1e)) (q (w 0x6b460b81050006 0x2ec2bd8081158e 0xd845c680ed0022 0x1044c640818e22) (w 0x924076857b0042 0x9405d80110102 0x4ba008c7250102 0xf844fe8b590fbe))) (q (q (w 0x440e640218372 0x1e450080208023 0x2fa402d40218372 0x14e427086e709fa) (w 0x106c4d48adc804b 0xb40be404187ca 0x16746958053032e 0xb245f4803108e2)) (q (w 0x1c0440f81211082 0x1b8427086e70a72 0xf6c179886a805b 0x9457b8e451be2) (w 0x11f452983870712 0x53420880530a22 0x2fa41f282fb025a 0x14e427e802d0a5a))))) (q (q (q (q (w 0x21b443187e30c7a 0x1384373871110de 0x9b2012c011105e 0x3aba016c24306be) (w 0x57c763874f0082 0x138437384ed02ba 0x1f7c663405b8022 0x392407383e116b2)) (q (w 0x4dc16784f10372 0x183414e826a8103 0x7841848287040e 0x1a6c38f8349008e) (w 0x14cc3158539081a 0x2634096821f121e 0x138437386eb0a22 0x17bc00886dd041a))) (q (q (w 0x1d22023c82f070e 0x14444f88387043e 0x1a642038533025a 0x2ee00884e10dce) (w 0x218c437808110d9 0x39e4348373004a 0x70424688930495 0x20bc5598537033e)) (q (w 0x313456982b281db 0xbec43c80fd01d6 0xdbc2c1886f10da 0x3f643483731006) (w 0x2bb4294812d01da 0x138437380e70a6e 0x309404040e78022 0x1c9c073408182d6)))) (q (q (q (w 0x87c1858c3081cf 0x4b419989f1070e 0x1b9c29c8d130a5a 0xbec0088b1709c2) (w 0x5ac3f141058176 0x1a3c30b8373020a 0x1c441b08727072e 0x106448e40e781ce)) (q (w 0x1a34016886b06a6 0x2a7c1da838f043e 0x1e2c3b3873b0f66 0x1f7c5ac82f500c2) (w 0x1f2c76c815d07c2 0x215409b81b909e2 0x21bc4368863059e 0x39c1b98711004a))) (q (q (w 0xc1c275876c804b 0x123420b80ed0856 0x2cec5f485290be2 0x1b9c29b802d8066) (w 0x41641786e109c2 0x39c082802510d1 0x5f2012c7270022 0x304047808d03b6)) (q (w 0xc400680191052 0x48442088f917c6 0x138429c8d130e02 0x4d439383970dc2) (w 0x2b7a046c011162e 0x143c583030eba 0x218c28f8b590fbe 0x4dc76c83e109e2))))))))) (q (q (q (q (q (q (q (q (w 0x147c4aa41058372 0x414431858101ca 0x13c41f08ed910de 0x234072c1b9026e) (w 0x1c9c30b837309da 0x440738025162e 0x3a84012c71106c2 0x2340198e9a811b)) (q (w 0x2363938011004a 0x11c119833f0091 0x21ac67985ef01ba 0x9431a88630c86) (w 0x440468b170e4e 0x2d7c1198380808f 0x39e4178cf30bde 0x4427086e11d3a))) (q (q (w 0x11c082c7270dce 0x44012808d162e 0x1b7410e40258e4a 0x1aec37d8b1e808f) (w 0xe1c43680bb0092 0x9432481e70a22 0x6408f8047025a 0x1b9c5f4852d029a)) (q (w 0x1c9c008853909c2 0x82024c113026a 0x218c1b9802510de 0x3f2010c0490e4e) (w 0x14a409680ed0e4e 0x8429b8b1715da 0x8600884e10dce 0x1264018a050fc5)))) (q (q (q (w 0x3552010c0211bad 0x4c402d89ff01e2 0x27f46af8abd0082 0x138427686e7096a) (w 0xc2f980790022 0x792020c0250a26 0xc0c00683330df6 0x112c4368743080e)) (q (w 0x4843708be307c2 0x4b45da82a1158e 0x5345f480530036 0x129c27085390a5a) (w 0x108c03584210956 0xf940108701076e 0x1924373801109fa 0x101c05c405b804a))) (q (q (w 0x16c43687cb0362 0x29940b38035094a 0x5340298421176a 0x2fa41f283b7025a) (w 0x14e427e87010a5a 0x8400884e10dce 0xdcc3f180250c92 0x6e402040358e4e)) (q (w 0x840128649006a 0x96393886306e6 0x1b9c29b8b170059 0x9441786e109c2) (w 0x1c9c43480210022 0x46c0fe40218e4a 0x6608f8018804b 0x302a016ce4d1181))))) (q (q (q (q (w 0x29444014035838a 0x1f2c17a8095006a 0x342cf8869188a 0x842e385cb0b9a) (w 0x13ec47340358fc6 0x26fc1f08b5902b2 0x21a474981370f26 0xbec01a815510de)) (q (w 0x172c006845d0b8e 0x1c9c1b980210b9a 0x107c20d80808083 0x4dc0dc815d0bbe) (w 0x1ae593880280b7 0x138429c812117c5 0x1d5473c40818dc2 0x1e2c40285eb1db2))) (q (q (w 0x200c43580e5026e 0xf842ee856d10de 0x167c27689e716b2 0xdcc139841508ba) (w 0x17342e5800d0082 0xd40dc80110042 0x9cc0828e3a806b 0x842e685cb001a)) (q (w 0x10420a80350022 0x1c9c01085c710d2 0x4941be80f2806b 0x21aa020c7c50fba) (w 0x9401683630fca 0x12bc03587cb0236 0x167c2ee856d0bbe 0x172c00680350c92)))) (q (q (q (w 0x4429c80210b9a 0xbba012c7270fc6 0x66c48182810fb2 0x131c055859b0236) (w 0x31140da87cb1006 0x1f8c2cf81b1001a 0x17342e580250e4e 0x2b12012c0110042)) (q (w 0x311401687c50396 0x160c3ee812506fa 0x13843f185dd0ada 0x9404084150b3e) (w 0x842e685cb001a 0x1043f1406b8022 0x1ac0d881bb036a 0x3400880250102))) (q (q (w 0x9601085cd0b96 0x940dc803515e2 0x9601085c71bae 0xd6133809b12f1) (w 0xd4020c02510c5 0x17342e5800d0a72 0x1c9c3f180110042 0x7d42c1862080d7)) (q (w 0x9427681f71006 0x3429c8041153a 0x4401085cd0b96 0x1ae393806b0fc6) (w 0x298424684b11695 0x2f8c1328e73024a 0x1f9c29b8b3b079a 0x1b9c03586e10102)))))) (q (q (q (q (q (w 0x342e3801109c2 0x9401085cd0b96 0x3b4024406b905e 0x38c0ac812d0a5e) (w 0x1b9c2ee856d0a12 0x1ac0aa859f09c2 0x3402083cd0a6e 0x4401085cd0b96)) (q (w 0x1c9c02040498e4e 0x12345a580528083 0x39cc13281250962 0x14dc59d83cd17c6) (w 0x6e402486e10082 0x4427086e700d6 0x17342e5800d0b8e 0x171c6eb882f0042))) (q (q (w 0x379445b40218042 0x42c08b87b68083 0x129c20e8cd48093 0x11bc43a406b8bbe) (w 0xc7401f804902e6 0x326447285a50f16 0x71417a80cb014e 0x129c2e987db012a)) (q (w 0x8455f84a5095e 0x129c18d403f8af2 0x2362ef85dd095e 0x239445b87f9007e) (w 0x23201fc3730042 0x23fc01f408d95b6 0x8447280e8807f 0x2b6c03540ab86e6)))) (q (q (q (w 0x1bc03480ab0b62 0x8407d857902be 0xfe010803f08fe 0x1a601085b1114d) (w 0xfe01f8899051e 0x16c40108c8d1035 0x841b9808d007e 0x844af88b680d7)) (q (w 0x1ae01f806b1016 0x226445385691011 0xfe010803f00d6 0x239407182a70091) (w 0x17542eb81a88093 0x5cc0538c9880d7 0x1f6c0248095112e 0x176c25284af094e))) (q (q (w 0x1ac43a846f0af6 0x179c0d880210ff2 0xb845464049807e 0x218c237857b00d2) (w 0x8402488a70fce 0xfc0dc803f0362 0x39fa024c021134e 0xfc02485e70042)) (q (w 0xfe01f80491836 0x112c2b781a306d5 0xd541bc87430956 0x362c6d382fb0a0a) (w 0x15ec17b802111ca 0x1eea024c03f06e6 0xde43a08d030906 0xbec282871b0726))))) (q (q (q (q (w 0x229c2bd8d8b1ca2 0x369c1b980210092 0x50439d4049807e 0x1ae1ba860c80d3) (w 0x19fc10382a90c1d 0x3404029406f85d2 0x23604d8a4317d6 0x29e432857b10d1)) (q (w 0x22da055c57b0fd1 0x36c40ac40b98af6 0x13ba05dc1370896 0x622072c5c10b8a) (w 0x3a629e805f02c2 0x3b62cd85930019 0x3ce1b3836d0ec9 0x1c1c26b83b905ad))) (q (q (w 0xa1a07ec4f509f2 0x20bc4ea4105905e 0x4c64178376825f 0x2d420afc82f08a5) (w 0x20bc5a64167905e 0x626417841682fb 0x3620cdc82f1cd1 0x20bc15f40d9905e)) (q (w 0x58e4178162833f 0xb9a0d1c82f0919 0x20bc05841a7905e 0x6a608780168163) (w 0x5a023c11f008d 0x47e0bd81770216 0x233c43988ff161d 0x12dc1fd80d6835b)))) (q (q (q (w 0x51403441b58a7e 0x21cc39881ac80d3 0x29d425b8b46828b 0x94a0d6c651089a) (w 0x320e0c22303d6 0x3962e280e50b2a 0x57e0af814f06b5 0x1aa0a2c9c50289)) (q (w 0x3142035c5ef0dba 0xedc70841c58a92 0x6608780188397 0x43e3f880b311a5) (w 0x24e049808900a5 0x786453803311b1 0x7962d085a7138d 0x79e3f380330fdd))) (q (q (w 0x3b1a0f5c2ad1ad9 0x22da0fecb770b3e 0x52a0ffc1450092 0xd1a07bc22f01ee) (w 0x1441d942038b4e 0x2b1c656858c840f 0x1994221844911ca 0x8766e383128437)) (q (w 0x36c456887b1024d 0x49e67181471c42 0x70e0e184af03f9 0x514455803f1151) (w 0x237c01088bc83fb 0x8ce2e0800c8447 0x8e6332866911a9 0x1e3426f84450731))))))) (q (q (q (q (q (q (w 0x199c63488ca8483 0x36c43d1821a848b 0xdcc0a3812719c6 0x844334127971a) (w 0x1d40e1421b90ea 0x1f7c27d80ba80eb 0x16c0dc85a50b5e 0xe8401088e50f26)) (q (w 0x32740a282fb06e6 0x5141d080210436 0xbec719820680b7 0x239402d889500f2) (w 0x5145f383a10042 0x22e401088d080b7 0x327444a80f68177 0x22c50f40f790ea))) (q (q (w 0x22e46d888b1192 0x16ac0dc8e3f02b9 0x375a0e1c13911ea 0x3dc0e182078e4a) (w 0x49a07bc05b17ce 0x3dc0e182070386 0xbec6a540f780b6 0x22fc01088e4824f)) (q (w 0x21fc01088948493 0x9366e781448497 0x8761b68af90439 0x127c26d85f5068d) (w 0x4ec4f188fd1452 0xfac31e813f19da 0x244412681451906 0x1fe202dc0f700b6)))) (q (q (q (w 0x1fac0a2802111fe 0x1cc43f640f780b6 0x16c3f180f7049b 0x1adc068824081ef) (w 0xd343b2827f0f1e 0x9062768013020a 0x4d207bca4101ed 0x3dc3fc413580b6)) (q (w 0xcca02dc05b026a 0xbec1c58d5103b2 0x1ab44758ec481ef 0x37c40fc84610d56) (w 0x8744c28143189a 0x18f41f582fb1436 0x37c209ac36d028a 0xfac17d81351e16))) (q (q (w 0x50e251898c826b 0x24a0ecc27b0621 0x85c294843f09d2 0xe6c374853b0992) (w 0x7ac4c640938802 0x236401088ba83d7 0x12c13a815c83f3 0xa6c455404b9a3a)) (q (w 0x234400788b6842f 0x1e1212ac021114e 0x84453425f848a 0x84406426d9136) (w 0xdcc0b542739036 0x9d600888b682d7 0x7e213cc4df0d6d 0xdb44c281fb0066))))) (q (q (q (q (w 0xe240ac822b024e 0x6e409b8793144e 0x9b4124837305f6 0xdfa0acc14511fe) (w 0x4445b80b901f6 0x16c0a288ff02b2 0x174412f40b982d6 0x2bac638879082b3)) (q (w 0x32542b684d301c6 0x228c6ce89010c32 0x23d42d58a1f0886 0x27c411687850372) (w 0x56413a82fb027e 0x5ac05c814513d2 0x1cc443340b980b6 0x219a0b5c8b902b3))) (q (q (w 0x2ea049c86d0126 0x2f9c0fdc21b0e62 0x12a12fc0b9028a 0x3384117404b8272) (w 0x325403f422f9222 0x24046478a59036e 0x3a6c171812680ff 0xcc398886f10d6)) (q (w 0x218a0dbc617028a 0x24440db827b8e62 0x51407d82750276 0xcc17188c6836f) (w 0x232c44e8217024e 0x4ec07d8275036e 0x12c117807f0c2e 0x138c3c9801f071e)))) (q (q (q (w 0x2f9c17d891119da 0x51402d825f0272 0x98c436401f8172 0x88a025c63f0c8a) (w 0x308463f81f90106 0x51413683a1026e 0x3ec12a83a080ff 0x16c5f3801f00fe)) (q (w 0x26ca03fc5d1028a 0x16bc3c58ae51516 0x1c1433b85dd0bc2 0xe8429b87e506ba) (w 0x7e43228e8f07c2 0x9b412582490066 0x22da05cc1b9028a 0x92405c80111762))) (q (q (w 0x16c03f80bb028a 0x1fe5f3801f028a 0x191457981390509 0x2e60a28bc903ea) (w 0x2e3413a8033195d 0x16c07c80b9028a 0x2e65f3807f003e 0x2f9c02d878506c1)) (q (w 0x1e6207cc07f0172 0x16ac0dc85df00ce 0x111c221888f1196 0x16c09c8ecf01f2) (w 0x7e05c807f003e 0x33412c85c50465 0x16e29d82670132 0x1fb2033c01f0bf1)))))) (q (q (q (q (q (w 0x843fc807f91fe 0x19c00f81450fd6 0x7c3f140679482 0x7c03387f90e4e) (w 0x19e5c687e8803f 0x6d401e8cb319d1 0x847298b1700e6 0x7c04cc09b028a)) (q (w 0x290a05cc63502d6 0x203c434894f08de 0x1cc5a088ab191a 0x26c31a816b0802) (w 0x2e400f8415124a 0x5143988e9c8173 0x51405c81a10172 0x3364cc88c88173))) (q (q (w 0x3140b540b98172 0x16fc62940f9803e 0x3ee4778a7902ca 0x21bc5ce84ff0726) (w 0x86c093c7310de2 0x4e60a285f30e62 0x2e8c5f78d43101d 0xc5410685390482)) (q (w 0x11bc17d86e90bde 0x5943d9801f10d2 0x2e742f986f109fe 0x4ee0a288cb0176) (w 0x4141c3834d03d5 0x3704098806f0746 0x4ec0fe8c8d101e 0x13fc434846f05c2)))) (q (q (q (w 0x232c3788b9d062a 0x18d400f81390176 0x1ba405c80f90bde 0x1be066814502d6) (w 0x53c00b833d00a5 0x1ca00bc11f029a 0x2bba039c3970136 0x2e600f853d0726)) (q (w 0x262c3fd870503b1 0x2e426984e110ca 0x1cc4435886305f6 0x7c03986e90de2) (w 0x47e398821a81f3 0x5ac037814501f2 0x1e242af406f9332 0x25b40ec81430aee))) (q (q (w 0x323472b8cad01d6 0x232c1b98bef06de 0x2ec37884ff05f6 0x14fc04640f9828a) (w 0x7c77f82a2811b 0x121c0c78a7a8263 0x30dc16a8a788273 0xf0c6ac83bd0272)) (q (w 0x2274098853903fa 0x3e44078dc1011a 0xdcc3788b9d09fe 0x11bc0a280bb1196) (w 0x1bc463801f10d2 0x11bc00b406f82d6 0x58464c8176802f 0x11bc0ea853d01d2))))) (q (q (q (q (w 0x3a62f98126811b 0x2e7437884ff01f5 0x3a403740f98726 0x5140b580211bba) (w 0x5e00b801e81d3 0x232c05d85f301f1 0x1be074814500de 0x1c9443a40e99482)) (q (w 0x5dc0d4817a81f3 0x2fbc40140fb803e 0x49e00f80e30236 0x1bc16880e90ab1) (w 0x2661cd809881d3 0x4c629c84e111c5 0xe5c17083290245 0x37440f683a1004a))) (q (q (w 0x11bc0c5858306de 0x185c074801f0436 0x5a012c14504da 0x7c0e3856b0a72) (w 0x9404c83a08273 0x7c10d813904e6 0x4b425e4025828a 0x254178817304d2)) (q (w 0x3a1204cc01f08de 0x8c00f81551c1e 0x16ac17d83130622 0x52a011c0e90cd6) (w 0x9443180e906e6 0x396c4f8413b8c2e 0x40a1c1491216 0xd9c1b6886f0276)))) (q (q (q (w 0x185c27680250046 0x16ac70781428003 0xdb409dc0e905f6 0x13b4012802306ce) (w 0x1c9c47241438c2e 0x600081430297 0xd9c1b6886f0275 0x7120a1c4ed0046)) (q (w 0x4ec40a8161838e 0xdb41b3814308de 0x13b4074866b0046 0x4011c01f0136) (w 0x3a2000c617004a 0x4012c61711fe 0x5e0e380168003 0x21d209dc2b705a9))) (q (q (w 0x442341438022 0x514000814282cb 0x4b42cf89068287 0x3ab4273892b15d2) (w 0x26c5a08859168e 0x7c20080c50a7e 0x40b2803f0736 0x50c0a2861701d2)) (q (w 0x22dc47888c48287 0x3a40a2801102cb 0x9601280010c2e 0x5445a0803b04ad) (w 0x31404d839b0802 0x11bc012803f0a7e 0x185c074801f0286 0x21b4000c1450002)))))))) (q (q (q (q (q (q (w 0x52447e8862804b 0xaf201dc0250b56 0xad464382bb093e 0x28a20a1c2fb0456) (w 0x5242dd876b165a 0x7c0aa813509c6 0x39841f5814310de 0x514750886307d6)) (q (w 0xee01d80e90002 0xbfc000872711bd 0xda074c03b02de 0xec07481358e62) (w 0xec2b588670077 0x112c35689808077 0x1dac28c81df07e2 0x138c2d5814905fa))) (q (q (w 0x3a62f5825d05c6 0x13b41b98e9b03ee 0x21bc00f80b3082a 0x960128001028a) (w 0xec01280f9006d 0x205431b80e8804b 0x5141b9866b1022 0x3a409a802481d3)) (q (w 0x9423781610046 0x7c01d809b0166 0x8c2b588670047 0x8a012ca410047) (w 0x35cc07d403b91fe 0xec45c894b0a8a 0x94433846f0046 0x3752011c2fb003e)))) (q (q (q (w 0x5140008023013a 0xe3401b40259482 0x22fc454837302b2 0x8c04e8025118a) (w 0x86a011c1450002 0x960a280230a26 0x165c1c1403b91fe 0x49c35c850b01a6)) (q (w 0x7c29c80b90de2 0x8c01d886909c2 0xd7c3064025804a 0x1b1433a886b03da) (w 0x346c175893d0d72 0x38640348b630172 0x2f2c1b380f309a6 0x16fc0a0861b1866))) (q (q (w 0xccc4c682ad14f2 0x21bc1b9839311de 0x333c0118b9d05f6 0x9443288690de2) (w 0x8c289803b00de 0x51401185130436 0xe4c0b4898c804b 0xee00f809b08de)) (q (w 0x142c07085610ed9 0x85402986b90d92 0xccc09682011a86 0x174417d80010726) (w 0x17c00c846f09c2 0x514011803f0a72 0xee012803b003e 0x5e0118017003d))))) (q (q (q (q (w 0x1ac4158845f1c81 0x266c2f085af09f2 0x22dc0208d7f0202 0x8447288df05f6) (w 0x8c28982730002 0x99c1524041828a 0x104276805f0056 0x14fc04d80171cfe)) (q (w 0xec00f802508de 0x51400080230042 0x48c0e880988083 0x17c09c802b0032) (w 0x10401f84ed0a72 0x9401180210a26 0xfe01d8145003e 0x22dc00b8c8d04e5))) (q (q (w 0x3a8c059853f0083 0x7c01d803f08d6 0x8c01085130002 0x13e201dc145004a) (w 0x1e342c284650206 0xd9c079819500d2 0x186c0a086b71866 0xab42df85b70cce)) (q (w 0x23bc53c898d0666 0x35c428983730726 0x8c5ce86f105f6 0xfe011851300de) (w 0x1cc43018e2b042d 0x7c23780010136 0x203c0a282e10c6a 0x18f449280170e62)))) (q (q (q (w 0x8c289814500de 0x1cc444e4001803e 0x1bc01f863d002f 0x40118513028a) (w 0x2340204001807e 0xec00080bb0a7a 0x8c0108513003e 0x7da000c025028a)) (q (w 0x400f837300ca 0x2cc08d82391006 0x1054000801f09da 0x177c2528ed48047) (w 0x68c295859f0ce6 0x5e4010810b022e 0x8fc00f817b0362 0x9600081450dd6))) (q (q (w 0x16b443782b11781 0x279455185e109f2 0x200c43282e50afa 0x6c420a8023004a) (w 0x8fc0bc80e302f6 0x7c00081450dd6 0x239410e81f28047 0x38c010802311be)) (q (w 0x514375823f02f2 0x92011c01f0002 0x31dc21c4025848e 0x5e4012812b183a) (w 0x1bac11f817b0362 0x20f41238001028a 0x7c59f859f0802 0x31fc43640238046)))))) (w 0x124c65940258002 0x2c5c1e98ce90872 0x3b8802 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434216),(1,8412152194057900466201),(2,207993875794555023565875363844),(4,12953264180),(5,609136323244053498928696819752),(6,14631420108),(7,123709488275657),(8,17114497145),(9,1040457422299570216),(10,8560320664682027982908),(11,109964115574856),(12,117108257235078),(14,17114644582),(15,1245237),(16,17114521721),(17,37222765414827005701492662639124029493),(18,126456722530326),(20,69825498677273),(21,139649050722388),(22,69219120722232883017269396),(23,73751559392977535703089192),(24,534854479650565519360508985384),(25,15369674953),(26,7969952819276588195880),(27,15034138720),(28,604184865318429938479321612437),(29,42207674657451950027732688036114268293),(30,69823399088004176815374468),(34,2109568691251464584298080327868434),(35,8449581681490282094725),(36,64987585124560023428177973),(37,68010010358603672523186217),(38,21103948867122002196346836104033542166),(40,3557138473),(41,9798992004),(42,74357498236005668642996367),(43,8523427190833897922695),(45,69219305176155120890683432),(46,70126183936239890450153512),(49,477434892520013849),(51,116558433804312),(52,218257487486980),(53,8707903660213207859240),(54,382828509992763397),(56,9076811514592278274198),(57,8523409190180961329192),(58,609131486839312320218980884497),(61,257522661221307970810777108496),(62,1148544913941979177),(63,123155503898648),(64,968391031631585332),(65,1040457423105220809),(66,84121834545192),(68,110510113611816),(69,1035951066443341849),(71,84121834528808),(73,8301940162254361772072),(74,84122371432488),(75,9002839860471919697972),(77,110511187370024),(79,1031448572635545640),(80,139653412601953),(81,34563984808131799499285513377219133481),(83,123159530963037),(84,7859159749997756579892),(85,954846690396577816),(86,8560118007649551155240),(87,8523409190181766955033),(88,12483698728),(89,125908377215129),(90,574473395282612384192801513524),(91,7416460413525533196328),(93,1008875593884500054),(94,139654621298785),(96,9002997515050206601364),(97,8449572640197643239464),(98,8523427204579470811176),(99,7084234329728454680648),(100,1013416028762390664),(102,15435874400),(106,314468810202492093086023884866),(107,7969930299079226761256),(108,69823915677937673894011027),(110,127008962699471),(111,584377824689692690899568074804),(114,8449622218285310992597),(115,631423777976501805285156225064),(118,121510330744989),(119,6789194542828612812839),(120,184665178854596613),(122,46733270949913),(123,38386494091510376453832725),(124,15101067390),(126,2474701587461791016726453662613524),(127,8188035117),(130,12483674284),(131,17614035721775599575641224739968663556),(132,1040432680737505320),(134,84122639949876),(135,8486461651134788173848),(136,9002857885865813893172),(137,17114398792),(138,117107988783156),(140,86321931657268),(142,84122639835188),(143,123703514832982),(144,117108257234996),(145,9371846795141497995361),(146,117108525670452),(147,117110874480693),(148,7859182271294428389428),(151,106115557081140),(152,8523395679382884524182),(153,144297005607451747189217286823832900370498),(154,14362878048),(157,33551455035463848864268327),(158,262469584605138265085242023954),(162,120),(163,47833655091207),(165,12953043051),(171,69517699212831709536362537),(172,15101247574),(175,609131789255712106652380577924),(177,9003024534996757225625),(178,1144031967324389473),(179,7859141735599918260276),(181,14362083414),(182,8302030245798761136152),(184,8560118003803140194344),(190,8523395679932774531204),(191,4501284810151336230941),(192,1148545463831027751),(194,117112150016204),(195,9408884439713913167897),(196,959376132037197876),(198,69821203193877),(201,8302003224200056979481),(204,125351036878872),(205,567043036882735792533640626228),(207,77078282337941882249027756),(209,968384434159108228),(211,1031410636598706216),(214,74357461274955829695029446),(215,74357719601440902502604825),(224,4685941425711475925000),(225,53332153016345),(226,64382716314346937696592008),(229,1112516666678607941),(230,17114497108),(231,66496713050082214595526717),(233,8449581680390233628820),(238,15053115179580162408514),(239,53332421566486),(240,1144031411797000264),(241,1013427027636887685),(242,2555838656237159303263467652849730),(243,959350290225102872),(244,549505681905721421),(249,3911178174616077434921),(251,864775247806234696),(252,1026889992394014806),(253,69277353508950),(255,76774722600353728322871349),(257,11510563226912962386049434046537831381753271623698),(258,95118829191208),(259,2089056),(260,90718635196456),(261,68010047175511386971242548),(262,1040457422299242536),(263,990910679572701236),(264,8560118002702353498152),(265,125905155432500),(268,1026915284114505769),(269,105561572974678),(273,1035897191648772182),(276,534854480019640028915890602036),(280,96218475716648),(282,127004801294376),(283,9076843046387410395271),(285,8523726873),(286,345764107699067652617572151408804045684873),(287,1116998273119723561),(289,125905154768936),(290,123153826013271),(292,69277353599062),(294,106113073414168),(301,53332018831392),(304,8449577176787116400692),(306,972894630654926900),(307,15638011944),(309,8560118009300832780328),(310,900789202827526216),(311,959370085729984564),(312,8560118009300832550952),(313,702630819223224348),(314,116556689252436),(315,8117540287063797243956),(316,990388907281792193805437779986),(317,15101132872),(321,9076770979995400216723),(324,604184865318429929678664278057),(326,10201579544),(338,70126183868674899044253736),(344,4630945797),(348,67103352950395507575676969),(352,7933032307332046069895),(353,1099005318041018569),(354,32039744191972570361397266),(357,47834259382294),(358,4021840609816753848364),(359,57181517455367),(360,15033172055),(362,33551455035463848864268334),(363,32946918338680239438708780),(365,106114751782952),(366,97318524297256),(367,262471096758536963352227266564),(368,12953460776),(374,6510272550),(378,11879456808),(382,6510272582),(383,56631359103049),(386,12550823988),(387,12013690932),(390,53331213230105),(394,1108012517094187048),(396,1112490274037334068),(397,32039965697035886888763408),(399,9408911450314413629510),(400,846777896022474804),(401,9002857885867223318580),(402,9002857885867223187508),(403,9002839868169239298100),(405,8523595838),(412,106115287646248),(413,689131016531525672),(416,9187523500929902125108),(417,2109618206736825469839018255638549),(418,136901614051380),(421,1116998273120534569),(424,4094124070),(426,53332488609865),(427,604172774658092072706648473652),(429,9076770979996205965462),(430,65289853058611316842209321),(431,15638241320),(436,4464575976736203194409),(441,67),(445,128108474212392),(446,106115556941876),(454,572015433302581314),(459,15638257704),(462,95668719894569),(463,14610298712130473607172),(464,14362329174),(466,40546159957508599751792619730750316596),(467,74357940935341591244529716),(468,262472607473148177262026522656),(470,216060880781411),(471,32039227665124108185944089),(472,262474722835019529689472671750),(480,1946361864),(481,6778691661),(485,11953940565911115702276),(497,1026937276964839556),(502,53331481567249),(507,98530332314965985013850118),(519,631424986976031819071848169606),(532,71939794170730649237487668),(562,8187912261),(569,611612505554079163135789662260),(579,8523472967),(586,9076843046387410673871),(591,468430990793498671),(601,262472305868950137102397882384),(605,8523620377),(618,8523538517),(625,5838954549),(640,1182081069604059418390190195560087866774667280),(641,9408879935014238273736),(642,3355779079),(648,4161183766),(658,572014332582895624),(678,1040455222470844551),(684,1843326),(689,628947897159993720095716720790),(691,69825498578961),(697,572010485097168925),(753,74357239909522245437104278),(755,8523620437),(764,15100739608),(769,8560118009300698333224),(770,69825498677277),(778,2576128482901506729126833940480006),(797,463910896545333273),(824,8523368657784785150085),(825,139653010940109),(837,1648378493358686254),(843,9408839381174766108724),(876,9187586561773334364313),(879,16443547700),(880,16443416628),(896,968391031027605556),(923,8523137049),(924,572010485164662857),(925,1787965337157812228),(929,1842008532686258180),(930,959351393092788276),(941,8523368657784918950023),(946,1783483730447679532),(961,3252551),(962,477434892654280729),(965,14610298737421724516418),(969,3355754521),(973,3285359),(974,9002839860471583375411),(976,2150173130585465956269840052797468),(1038,1026930674324283433),(1039,990910129816936500),(1054,1040449724912705683),(1056,101715093651496),(1058,8523538485),(1059,14363033792),(1066,4899151889),(1072,77078282130749906077515828),(1084,4026966036),(1085,328785314934104084),(1091,4095636594410358423596),(1094,69826370846742),(1126,38387305703209776183558160),(1143,1040478),(1150,463922444504735766),(1151,1040481),(1152,47830903496724),(1157,5838979125),(1158,17614299395583884019244364937715302404),(1162,7969952822025367101492),(1168,8117540287063797211188),(1176,101708315557912),(1178,5838782483),(1179,8449622213886123122823),(1181,1112492474402766900),(1182,3557064724),(1184,262470492037476332793191841836),(1191,88521223381088),(1197,8560320698775009263749),(1199,69825498357789),(1200,1044961022799355956),(1206,8523579452),(1216,67076719624269),(1218,4026966052),(1220,57181383041069),(1225,15905800284),(1226,1144020420103487504),(1228,15436882022),(1230,1026930679088848965),(1232,4706091024053079385222146354610201),(1234,53332152623112),(1238,73753035317191151377662044),(1249,16711680126),(1250,249),(1251,2555838656236901012812690897838146),(1256,468396903785209861),(1259,6174695484),(1261,9002839868169843277876),(1267,53332622417945),(1270,3837283095438514528281),(1272,3557081110),(1274,463918595274252313),(1277,71939646587759314225987749),(1297,139654687866976),(1299,4161159193),(1301,47834460299284),(1310,7969822193993922060423),(1312,1040471),(1314,7969822190145161576581),(1315,972894627433259077),(1316,846777894210412596),(1317,1035937873579024425),(1319,9076843046387410083975),(1322,1022420481855488052),(1323,1022418281489924148),(1340,8523726910),(1346,468429892825489444),(1354,8523595801),(1358,7969952819276588228761),(1359,4160954387),(1363,463918595274424342),(1364,2147688468),(1372,47832111587335),(1374,22542136057863),(1377,32038784983802034472189980),(1382,702645111263821911),(1387,69827176046639),(1392,3910970979345934680080),(1395,83019436843090),(1396,8523395679932775022793),(1400,40134926139417),(1405,1071983720276877513),(1406,572014332448677958),(1412,572024229395554336),(1415,136352394887288),(1416,8523368657784785150088),(1419,1040453574143418569),(1420,604183655912936430039030988932),(1423,4949472509843348838667799039115412),(1434,64383048409769162318782516),(1436,67075914219597),(1441,8560262138234951311495),(1442,69825900912665),(1449,3837359656632179695633),(1451,468429893161033801),(1455,127008962355252),(1474,8523620381),(1476,15302664292),(1478,712789),(1479,7969822190145161560199),(1481,574473094970082794893888102536),(1492,9076770979996407218326),(1499,53331682893849),(1500,73751743860435316169031732),(1501,6510272541),(1505,8523427204579470598241),(1512,1013430326977044532),(1517,70126220946839223790018693),(1524,9076798002144061571207),(1527,3557007380),(1536,8523259926),(1538,9076798003793396162695),(1540,10133946418),(1542,8523235353),(1543,1013428127953821748),(1544,53331213131793),(1552,55528894308372),(1559,140203236565190),(1567,51682885484566),(1569,53332622835729),(1573,468429892288618569),(1582,572014334059495469),(1600,47833453633555),(1601,463918595274121235),(1603,57181517258799),(1607,47830433693704),(1612,9371914347487110922366),(1616,722988418703555085364703068164),(1617,65289927187891973176582196),(1618,51682885287961),(1629,274853519207743932435632537604),(1637,4949373464362417805378079053742104),(1641,67103352950413652806238343),(1651,262470492295739760873408970758),(1652,990909029500002437),(1661,9076870068535266394247),(1663,544992182982221832),(1665,56629010014249),(1666,56629009915929),(1673,8523368657784918974599),(1674,3959857172),(1675,8560329651539981877273),(1676,11208220697),(1677,8523710556),(1680,6308945939),(1693,8523710524),(1712,314468810091798115645391388725),(1714,262463237744544753136515039236),(1719,1826943),(1722,69825901010985),(1728,67076719550524),(1735,6107603004),(1741,468400752277233669),(1743,1148544912062988454),(1744,69825297096763),(1745,3837197511650619736100),(1746,14610298739071461736514),(1747,46732801286149),(1749,77076437483354237013114904),(1751,117657945415704),(1757,2662693),(1767,4686017986907825840153),(1770,139652339761278),(1771,17114595424),(1773,123705863905308),(1774,17047494782),(1775,17046683744),(1776,117661972529180),(1783,3837341644433029365768),(1785,8264843990133075779605),(1786,332153976198160758330770122894113783742612),(1788,17114792056),(1794,69825498636350),(1796,16711745608),(1802,16644841592),(1803,16711942240),(1809,864770299802665033),(1811,127007486189734),(1812,8560320698774203703348),(1815,436900846203306001),(1830,1031444175731146949),(1832,69822545518633),(1833,8523364153085175996551),(1834,55529364168745),(1836,56631157776425),(1841,56631157776457),(1845,454917443333464069),(1846,463922444773285961),(1851,55615052269249076255948829),(1854,46731190542358),(1856,105563586043937),(1870,1026930679089143913),(1872,1035937878343884905),(1878,119860794826885),(1880,4058752127208035762239),(1885,9076811516241478590662),(1886,544994385696464934),(1892,105562780213273),(1895,22541666271249),(1900,17593863946245),(1901,140203236565127),(1909,53332152680477),(1919,10134478901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8c0968c010435 0x21b2011c1450a26 0x20f401fc0011aea 0x2440438053003e) (w 0x144c10d801f0046 0x108a011c869028a 0x1840d885dd148e 0x5e40bb859f07ca)) (q (w 0x6437481311752 0x3bfc00f84e11a26 0x4375823f10c6 0xfe011803f028a) (w 0xfc020c04910c9 0x144c10d8023028a 0x14fc0204023828a 0x7c43480230a72))) (q (q (w 0x368430a4023828a 0x5f443c893d0b3e 0x21b40bb8a4501c6 0xccc681812d0282) (w 0x8fc17d83930a0a 0x8c29e83730dd6 0x8443a886f003e 0x17444a781450002)) (q (w 0x5fa011c01f0046 0x50430a86f906ca 0xe4c28283330762 0x21bc000837305f6) (w 0x200c0a2802110ea 0x43c52540238046 0x19140aa84e10eb6 0x53c00081450c7e)))) (q (q (q (w 0x20f4029403f803e 0x2f6c01e40418122 0x2f0c43a403d8082 0x21b4322886b0042) (w 0x218c02588690c7e 0x51400080230c92 0x8462187da8047 0x2ec6ba88c88093)) (q (w 0x2025c001028a 0x368c4c2405f9aea 0x23940f9822703de 0x514000802100be) (w 0x84289804b0142 0x2bec1f1405f828a 0x158c339849d0582 0x1c0a78e5302fa))) (q (q (w 0x1e20086e90a7e 0x1ba40d68eff0ac5 0x20f4029803b0802 0x8429f80070082) (w 0xee02f801f028a 0x124273859f15d1 0x2c4425284cd1d5a 0x104029803b11a2)) (q (w 0x14fc02f883d000e 0x1cc40a28021003e 0x1cc4011403b8046 0xe4c0ab88ae8093) (w 0x7c0aa88df021e 0xec31f86450042 0x231a02fc1450002 0xf543ea81f90ace))))) (q (q (q (q (w 0x19c421e84a5099a 0x100400380530082 0x84289805f107a 0x191431a801f0a7e) (w 0xee0a280010076 0xea01ec54d0079 0x12a01dc0230e62 0x8c28988ff0e62)) (q (w 0x23940f988de8083 0x401080510082 0x8f40ba4041828a 0x64374835b0262) (w 0x6629c84e11a26 0x7c0e381d10245 0xec01181450042 0x156c1aa89408097))) (q (q (w 0x34438187050cee 0x30841ae81ab034a 0x35940fc83a91caa 0x6c023838f0712) (w 0x4b464c851113e2 0x2394453804b0032 0xec289837311fe 0x174400f85390082)) (q (w 0x514000802100a2 0x1046b781308033 0x2ea00dceff003e 0x514289801b0092) (w 0x23fc0ff40198032 0x640a2803b0042 0x16fc0348da48037 0x1414477851105be)))) (q (q (q (w 0x232c7288da70726 0xbec1b988d11156 0x6c024800100a2 0x660a280210032) (w 0x14c14480d91c99 0x14e401f80470dba 0x3742f78635003e 0x51400c8a4b103a)) (q (w 0x227200dc03b0002 0x228c1b98731071a 0x2264289826d0046 0x64324803b0036) (w 0x219c00cc1450002 0x21ac15886008037 0x30bc083813d0d62 0x941f28d210a32))) (q (q (w 0x138c2d58bbb071e 0x554485814905fa 0x21bc00d8875003e 0x8e47f84ed0002) (w 0x21ac06d81cf1ca9 0x5dc5c786dd02a6 0x200c6ed859702c6 0x40a286eb047e)) (q (w 0x7c00c80370a8a 0x3ac09e4025824e 0xe3c0128bef0762 0x2ae41b9890b09c6) (w 0x21bc011801b05f6 0x23fc1d0401b8002 0x3dc68a40238032 0x3582012c01f02aa)))))) (q (q (q (q (q (w 0xcbc0ef851d090e 0x1d94162873b13a2 0x16a412280251a42 0xdcc728895f1c0a) (w 0xbec55c85d100a2 0x6ec71740258002 0x366c4c08ae11282 0x34846b286ad058a)) (q (w 0xe3c4f881df0a32 0x242c0a484e30b56 0x8c000805106e6 0x13b401180250296) (w 0x6e00d8019026a 0x8e45380b311b1 0x4400c88ff02c9 0x6c01b8145004b))) (q (q (w 0x211400c81590032 0x6400d80111baa 0x2cc45d401b828a 0x192400c801f1136) (w 0x40a2801b0c8a 0x1c9c0fb403b9482 0x191401d802309da 0x400d801f0c92)) (q (w 0x5140128001828a 0x375452081588037 0x4400c801b006e 0x57a000c1450002) (w 0x90c42080310632 0x138429c80b30242 0x14a00cc00104c2 0x1ba468984070506)))) (q (q (q (w 0x7e00083a68037 0x27c7268023820a 0x17bc5af80dd062a 0x9600086df0dd2) (w 0x83407384e51341 0x30bc37286df06be 0x3012018c0011db6 0x25c00680530aba)) (q (w 0x14e440f82610632 0x6609088410032 0xde00080c30fd5 0x412186df0031) (w 0x1f8c00cc0010102 0x2e14126403b806e 0xec19c81290fba 0x412180370032))) (q (q (w 0x69c4b083848033 0xc9c182800106be 0x4844208a570642 0x6201dc2430dbe) (w 0x1c4405e40199482 0x36400d8e4c807f 0x14e42708d1300a6 0x6e00082610e02)) (q (w 0x2f4407282b910d9 0x21a432485390036 0xfc43981f710ce 0x400c84ed0be6) (w 0x1fa00dc7e31482 0x66a01fc0010012 0x37475d8be902da 0x167c15c87f10dd2))))) (q (q (q (q (w 0x192401f853511de 0x1fac27085f303ce 0x1fdc52080010012 0x400c801b0012) (w 0x4004803a8033 0x4004821a8037 0x2405988628077 0x1824054403f8002)) (q (w 0x1c243838363166a 0x1bbc0cf86a90cea 0x1244207831f0d2e 0x1b9434783e5092e) (w 0x140c6178edb00fa 0xbfc4368b5f0c96 0x2cc004812110ea 0xfc000803b0a26))) (q (q (w 0x3e200dc0190036 0x6c16880010012 0x21ca00dc0190076 0xfe000803b8012) (w 0x106000821312b5 0xa3200dc01b007d 0x227200cc01b0032 0x6e019826d11fe)) (q (w 0x11e03a81cb16a5 0xc9a024c4bb0031 0x9aa025c307022a 0x21a419c82e11a32) (w 0x64121804906be 0xce409440498002 0x17e024821a80a3 0x9cc032c0610781)))) (q (q (q (w 0x17c19c81290c06 0x8402387db05ea 0x2ec00c801b09c2 0x4121804906be) (w 0x2312023c0490742 0x18f411180250062 0x6400d8049008e 0x9600080508037)) (q (w 0x6c01988a30f09 0x127c10140478032 0x320c55388fd1d62 0xc4750886d07d6) (w 0x77c289837310ea 0xc65208415027e 0x323c19a80e30f39 0x180c1358061043e))) (q (q (w 0x90c36f835f05c2 0x1460008339027e 0x6400d80470062 0xc402888688063) (w 0x9ea00dc01b0032 0x2bf428040318066 0x21542df85b70c3e 0xdcc477823b0e6e)) (q (w 0x2bc0c98ea1008f 0x17cc10d816b10de 0xc420a85d109da 0x6c39880190036) (w 0xcc02888628063 0x2c402b810480bf 0x24040c8880280af 0xc1405480e3024a))))))) (q (q (q (q (q (q (w 0xd8c137805300ae 0x19d41c38d1b1a76 0x1ac10680131a2e 0xd7c1218dcf10da) (w 0x17c02880f90002 0x4e00d80190062 0x1e4a00dc19310cd 0x4bc17c82db01de)) (q (w 0x1840718321064e 0xce40d983c11552 0x37e447440318002 0x4c70a80130092) (w 0x126000804a8027 0x226a025cc0f1025 0x4404889d181e 0x320416583f680a3))) (q (q (w 0x1e0c39d84dd126a 0x6ba02bc13f06e6 0x192c46886e50d1e 0x3fc23182d680bf) (w 0x9b425d805080d3 0x15cc0348d1a80a3 0x1bc45848583176e 0xdcc2f98051002e)) (q (w 0x5e019826d10c6 0xcc00b81b300a1 0x1e6c1d68278802f 0x29e4195868b0f66) (w 0x88c028c6f10a4a 0xcbc19682270442 0x21ec0ae80cf0686 0x403c864906e6)))) (q (q (q (w 0x3af414588cc80d3 0x89c31d8cff0382 0x11a035c0790c92 0x13b42f988c91196) (w 0xf2a023c0170c92 0x9c2328ca11b76 0x33fc03580bf13da 0x1e432482270c76)) (q (w 0x22f2013c0010de2 0x12ec02380270096 0x17cc276801700d2 0x321c1d740278002) (w 0x89c31d8cff0516 0x9c1248223008f 0x9e00b80790c92 0x6f4066806b03f5))) (q (q (w 0x17cc0348027037e 0x5a013c01709da 0x8dc029401795e2 0x67400f8183020a) (w 0x4941be80ed005a 0x192c0208b5f0dbe 0x437480dd0bde 0xb60578868803f)) (q (w 0xb400f8731101d 0x6cc0d884bb02d6 0x7c0d98272805b 0x6c401683a10436) (w 0x14200bc027002e 0xd0c110832f065a 0xdcc43d815d019e 0x7e00080790c92))))) (q (q (q (q (w 0x5e00980170031 0x9e3d084651bdd 0xb5c231846513d9 0x19243788d1b01fe) (w 0x12e5208016805b 0x17cc019811303c1 0x5c02581c300a3 0x7446f40698032)) (q (w 0x742ac805e803b 0x4c034805113ea 0x5e0258019002e 0x2064607830d119d) (w 0x6445280130002 0xf0200ec0170066 0x229400c801d00f2 0x230c00980170066))) (q (q (w 0x67c4fd401d802e 0x2684207804904ca 0x30bc03e834b092a 0x23a439386e51db6) (w 0x192c34880411482 0x27d446e85ef16be 0x30400688a50026 0x17442a881d30dbe)) (q (w 0x640aa801d0a26 0x409280170066 0x10470a88ce8083 0x290400e4041802e) (w 0x624430840e8093 0x3b6c617807d0696 0x12447487270dca 0x27d446e851302aa)))) (q (q (q (w 0x22940098019003a 0x402080170066 0x5e2c18acc8027 0x1bc403c80270059) (w 0x4e4e280128033 0x76000859704ed 0x54013c0b51a35 0x2d0c0ed8a3c805b)) (q (w 0x26c02e8171054a 0x69c1af8243018a 0xa92019c53f0002 0xb2020c053011e) (w 0x1c029402d8002 0x19642f7883d1c52 0x136402240078002 0x40048032808b))) (q (q (w 0xdf430287dc8067 0xb8430180891996 0x1b7c01980ab0fc6 0x24c412185d10026) (w 0x3602019c00106be 0x4c43280a7004e 0x9e00086f10ba2 0x304404282110f95)) (q (w 0x25c43188030082 0x2c36f8009034e 0x4c1af824308e6 0x13c665400b8002) (w 0x25b4301826b06c6 0x2c05587e305c2 0x24c41af82430dbe 0x2e01980010026)))))) (q (q (q (q (q (w 0x410d80090ff1 0xcc00580368067 0xb32005c0130022 0x321c5618ae107da) (w 0xa5c0f6824f06a2 0x18fc1138d1b004e 0x21bc43680a71b02 0x17cc004800710ca)) (q (w 0x4c32c80110ba2 0xe32003c0010de2 0xcc00387e90fe6 0x112003c0130022) (w 0xee42558b39031a 0x168c07e82d704b6 0x35439c8d1b01fe 0x21bc05380278c92))) (q (q (w 0x17442f9886510c6 0x11600080130de2 0x1fcc05580270fcd 0x1bc402280090fd2) (w 0x1c00080130be6 0x4c008803306e6 0x2443340078016 0x1c005c0010fd6)) (q (w 0x1c01d87f6800f 0x144c42340078002 0x9e00080130012 0x1c013801300cd) (w 0x4425d88b6800f 0x8c00640278026 0x8e57d82c30d26 0x18a019c4bb000d)))) (q (q (q (w 0x4c008803b91ca 0x1c1b980270066 0x4445248052804f 0x22d2019c00106fa) (w 0x37a022c0130af6 0x1261b180011326 0xe2025ca551359 0x295430180330112)) (q (w 0xdf417083390642 0xd7c12180130dbe 0x1b7c02540338002 0x114014404b8002) (w 0x1c0138873161e 0x9e1d28320800f 0x1a014c3630095 0x1b7c0134007938a))) (q (q (w 0x2192013c0010026 0x400987e90012 0x12e0008322808b 0xc92027c001064d) (w 0x409240518002 0x18e000810c80bf 0xc1a033c0010239 0x437040698002)) (q (w 0x1be00086de80d7 0x248203ac0010609 0x4498407d8002 0x20600089da80ff) (w 0x2182043c00106ad 0x448a40898002 0x160008004811b 0x59a001c0010005))))) (q (q (q (q (w 0x45dc408f8002 0x26600087448123 0x328a04ec0010681 0x449d409f8002) (w 0x29e0008ac28143 0x83a054c00108e5 0x421440ab8002 0x2ce0008e76815f)) (q (w 0x2f4205ac00116bd 0x41a240b98002 0x2fe0008118817b 0xdf2061c0010241) (w 0x412140c58002 0x260008008819b 0xce2067c0011081 0x410440d18002))) (q (q (w 0x356000820481a7 0x69a04bc001012d 0x410540d98002 0x2b600080ac81b7) (w 0xba06fc0010451 0x40cc402f8002 0xdec49b80408003 0x33403780cf012e)) (q (w 0x203c2c4801481c3 0x1b442f14015819a 0x38451e80a90072 0x16402e80130a7a) (w 0x25c020808502e2 0xe606680cf00de 0xe401b8a2b1bc1 0x13c1b180e3002a)))) (q (q (q (w 0x180c05880750096 0x36404b8041010a 0x1c009806f019e 0x561af80cd0c2e) (w 0x11400a85f90fd9 0x1cac3fb4015800e 0x240038868806f 0x18fc6b782b88073)) (q (w 0x144c004821b0083 0x211c395803f0a7a 0x5400980090072 0x4402087f88073) (w 0x1fb439587f70026 0x1d0c4e884f6807f 0x2ce42db81dd19ce 0x121c1f786b50606))) (q (q (w 0x89c1b4832b0662 0x1f9c1c9863f0de2 0x443fc803f0a76 0xdcc009872b0fee) (w 0xe43f687f3008a 0xe46d78015000e 0x244344015808a 0x1c201cc0070fda)) (q (w 0x87c0068337025a 0x1a14057862b0cfa 0x374374839314f2 0x86c43685ef0c96) (w 0x2400a80130a7a 0x211c01c8045171a 0x21ca00ac0090026 0xe401fc0090e56)))))))) (q (q (q (q (q (q (q (w 0x5601c85f9002a 0x203c2c480290e15 0x3341af80d10066 0x2d14014c0131156) (w 0x4446886f110d2 0xe600380150026 0x2d42f7806f0045 0x29a011c6e901ba)) (q (w 0x94415583510526 0x19d410f839d1a76 0x4c0578cfb0c56 0x116374864b0bde) (w 0x62c02286850475 0x8c44e864900f2 0x1bc446588690052 0x1c009801111a2))) (q (q (w 0x162407f80fc808b 0x1494022880f1be6 0x8c44e80790c92 0xdcc2f988690052) (w 0x1bc4455801502aa 0x4446880391192 0x22e2011c0070026 0x44468802309aa)) (q (w 0x8e00380131156 0x8c46780071c2d 0x3b2476c4023800e 0x200c59c805b121a) (w 0x4dc5138e7d0d6a 0x1bc443784150be6 0x86c0098865153e 0x8b439b40298a26)))) (q (q (q (w 0x86c53c86870052 0x86c43683930a26 0x144c1b980830e62 0x180c032880a8053) (w 0x219406882e10066 0xe61af80cd0026 0x187c07f831b0841 0x1cdc167804d19ce)) (q (w 0x3a8409b88550b6e 0x1bc438c861710c6 0x29e43438667153e 0x1161c980390e62) (w 0x1262ba80491b1d 0x8c01483730089 0x4ec39b4045802a 0x1bc438c8a790916))) (q (q (w 0x161402283930097 0xdcc3788049005a 0x5401c835f019a 0x9cc1b180f4805b) (w 0x86c0688033004e 0x540148039005a 0x8c1af80cd0a26 0x9e011872b1c2a)) (q (w 0x20c4cc853b0081 0x9c2898023023e 0x8842df8cba8053 0x1b44468a9f044a) (w 0x4dc1c98737152a 0x545a28026805b 0x6cc2db80188067 0x192403c8525152a))))) (q (q (q (q (w 0x17cc4588899003e 0x9c289800706e6 0xcc00980150052 0x9c1b98033005a) (w 0x9240234007802a 0x66136864900f2 0x6c42678a4f0145 0x5743ed89950192)) (q (w 0x55409b8ecf00aa 0x1ba4289826d00f2 0x237c2f7864b01ba 0xa4003821b0032) (w 0x144c01180130022 0x1cac70a8015004e 0x4c42340078046 0x1e00380230e62))) (q (q (w 0x412009c0c500a1 0x9d445a401580ea 0x7e05d88ce8033 0x443fc402385a2) (w 0x86c43940278fee 0xb638887328053 0x18c03381a31725 0x14fc133809b02f2)) (q (w 0x34405b4033800e 0x11606980528073 0x4e035805f0025 0x227431a8b570f15) (w 0xb8401c82710e76 0x6cc03080431db2 0x87c009880f0782 0x16fc2db82f90d66)))) (q (q (q (w 0x23bc6068737153e 0x220c06881370726 0x231c00487ed1196 0xb447f88ab000e) (w 0xf04002815a8073 0x2c5c44e80791cd6 0x1acc2cf82251192 0x2a5439b8a9f1a0a)) (q (w 0x22ac09b8393181a 0x1fb400388c71106 0xe447f802d0012 0x12a01cc5e7000b) (w 0xf0c4a08c5d0c6e 0x16fc51383010d66 0x223415b8a950b6e 0x10e39b8393026e))) (q (q (w 0x1fb44658883118e 0xe400280070012 0x12ec45c4005805a 0x233a002c0050016) (w 0x164e2800511fe 0x2ac0c283ff00a5 0xd467480d700fa 0x54047402d8a92)) (q (w 0x561cb8109015a 0x862002ca410009 0x28436c40358102 0x23410c4039817a) (w 0x27401c86c7053e 0x30c05e85470db2 0x2c6201cc65f000e 0x17c00980d30daa)))))) (q (q (q (q (q (w 0x1c068806b004a 0x11e16e82708027 0x1e2c0f88a8501fd 0x15a024c6450eca) (w 0x12e09f8abd1db2 0x100c02e814d0089 0x35c133809b0066 0x33c29e800f0992)) (q (w 0x30c05c8df48067 0x14f403584e1001e 0x194401e4045800e 0x2e24002403d8a7a) (w 0x1cc4002404d800e 0x334c04f833a80a3 0x33c05f81c901b6 0x1cc01940558a7a))) (q (q (w 0x15e0f489408067 0x1b2417c8c0906b5 0x30c05c80df163e 0x2cc432806b09c2) (w 0xcac2cf80551006 0x1fc01988630726 0x1bc4002853d0012 0x1dc1294033800e)) (q (w 0xb54259822115ae 0x218c4ce8c4b0266 0x21b4022803d10ca 0x10453c85bf0b6e) (w 0xdcc2e8839311de 0x1bc443780050a7a 0x2c00480330c8a 0x1f8a005c007009a)))) (q (q (q (w 0xda005c00b00a2 0x2e002800b007e 0xc0462e8057110d 0x16fc2db82b70d66) (w 0x23bc39b8c0d0cce 0x1bc402683730476 0x6e00d88648067 0x6a019c0330015)) (q (w 0x24a00dc0050e62 0x10a01bc0050e62 0x191400d80371146 0xdcc01986370c86) (w 0x21ca005c00b009a 0x14395800b00a2 0x2440140059482 0x24437400b8fba))) (q (q (w 0xd4027401b8fe6 0x243fb4033800e 0x26c0e2403590e6 0x843fc4037819e) (w 0x24201ec0050fd6 0x35c220819707fe 0x30400684b7005a 0x152454e80370136)) (q (w 0x99c02f806b019e 0x271c0f28e6c805b 0xf946cf4037894e 0x167c652851d043e) (w 0x147201fc13f030e 0x61c2cf8ca50302 0x11a020c13f072e 0x34c08280530462))))) (q (q (q (q (w 0x10e03a806901aa 0x206a022c0051445 0xac03580250062 0x21d400487f90032) (w 0xec3fc4025800a 0x1443a88950012 0x960028ddf004a 0xae7408eeb1005)) (q (w 0x21bc0638863005a 0xe8439380050032 0x37e400280250042 0x70c03f402d804a) (w 0x2542d58e228063 0x7947314015802a 0x5443685eb16ae 0x21ac01083a10fc6))) (q (q (w 0x1c00284151d3a 0xe841b980310386 0x5600280250042 0x279c43684ab03c9) (w 0x1fc018c041176e 0xee003800510d6 0x17ac03d8b57006d 0x167c5734037800a)) (q (w 0xd6439089d70132 0xbc029808706c6 0x41411a80d30086 0x1a3c05682710c06) (w 0x21b408483970dca 0x30c04a8089006e 0x841d0806b0fc6 0x160c20a8e9d10d6)))) (q (q (q (w 0x1c3e582f51006 0x304401d8031000a 0xdcc43580151006 0x1401280210742) (w 0x5c0054015800e 0x1400480210742 0x242a880130386 0x9401083a1002a)) (q (w 0x37e400284150ba2 0x1400c802d004a 0x37e2005c025040e 0x9400584ed0022) (w 0x4e00289c30017 0x2e009872d0015 0x22dc00480390e65 0x2c00287f9114e))) (q (q (w 0x5600280288027 0x2c00bc22705d9 0x87c1764019802a 0x2a74006886d1c4e) (w 0x17c03585490182 0x73400a801910c6 0xac011400d8fc6 0x4c0068005002a)) (q (w 0x36aa006c0050046 0x147472c821f07ca 0xf40a485ab05da 0x2401a87e70016) (w 0x140118013001a 0x21d2006c0130e46 0x4e00287f90012 0x3600987250019))))))) (q (q (q (q (w 0x78c1a586d50065 0x1ac398805f003a 0x22da009c00b0a86 0x23943c24015839a) (w 0x1c00580050006 0x29414c4019801a 0x19e40f883711312 0x1841cf81d70196)) (q (w 0x3c402587db132a 0x21d40d98ecf0782 0x1bac32280131036 0x132446c88e502aa) (w 0x229c00788c5027e 0x3e00380050016 0x34007804511d1 0x3e002801911a2))) (q (q (w 0x1944009c0170115 0x5e003800b0006 0xc00b803f0025 0x3400780070016) (w 0x37e2009c00f1bae 0x1e1413640178e46 0x4c44e88a3001a 0x3824452400d800a)) (q (w 0x3a006c013001a 0x1400a800d0e4a 0x1e44d28002801b 0x234443a80090ff2) (w 0x340058005000e 0x124735873a801f 0xe241f386ad0d62 0x30fc28e85191a42)))) (q (q (q (w 0x5242d5822103be 0xe84005814705da 0xdcc37580210046 0x1c00280010036) (w 0x439180348003 0x375a000c00f001a 0x1401083a10386 0x3c0068001002e)) (q (w 0x1c940028ddd0003 0xc00f40018002 0xe0058007000a 0x21d2003c4ed0001) (w 0x44439400b800a 0x144e180070016 0xa004c0090017 0x1cb40138b8d0e62))) (w 0x4003800b000a 0x12 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h62 h64 h91 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3944,(R u1 Z3 1),(R u1 Z3 1)⟩,Z906,Z1799,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z172,Z4084,Z172,Z172⟩,(R u85 Z1060 85),(R u37 Z1960 37),Z2798⟩,⟨Z478,(R u57 (R u27 Z1248 27) 57),Z2158,(R Z3155 u126 126)⟩,⟨Z650,Z1543,Z2344,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3988 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z941 27),(R (R Z1839 u44 44) u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z190,Z4107,Z190,Z190⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨Z501,Z1335,Z2202,Z3263⟩,⟨Z723,(R u128 Z1650 128),Z2383,Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4017,(R u1 Z90 1),(R u1 Z90 1)⟩,Z990,Z1870,Z2657⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,(R u85 Z1157 85),(R u120 Z2049 120),(R u121 Z2934 121)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1436,Z2259,Z3325⟩,⟨Z792,Z1728,Z2409,Z3866⟩⟩,⟨⟨⟨Z141,(R Z4066 u32 32),Z141,Z141⟩,Z1028,(R u37 Z1907 37),(R u120 Z2692 120)⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,Z1216,(R u121 Z2093 121),(R u121 Z2982 121)⟩,⟨Z593,(R u85 Z1493 85),(R u101 Z2311 101),Z3517⟩,⟨(R u21 (R u1 Z847 1) 21),Z1762,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3949,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,Z1809,Z2586⟩,⟨⟨Z177,Z4088,Z177,Z177⟩,Z1076,(R u37 Z1971 37),Z2824⟩,⟨Z484,(R u121 Z1280 121),Z2165,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),(R u27 (R u15 Z1565 15) 27),(R u62 Z2348 62),Z3663⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3995,(R Z61 u130 130),(R Z61 u130 130)⟩,Z946,Z1845,Z2641⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,Z1128,Z2020,(R u120 Z2908 120)⟩,⟨Z506,Z1339,Z2217,(R u128 Z3300 128)⟩,⟨(R u15 Z731 15),(R u37 (R u1 Z1672 1) 37),Z2388,Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4024,(R u1 Z103 1),(R u1 Z103 1)⟩,Z996,(R u37 Z1885 37),Z2667⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,(R u85 Z1168 85),(R u120 Z2054 120),(R u121 Z2938 121)⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z1443 u91 91),Z2264,Z3352⟩,⟨Z816,Z1735,Z2416,Z3899⟩⟩,⟨⟨⟨Z150,(R Z4070 u32 32),Z150,Z150⟩,Z1036,(R u37 Z1913 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z463,Z4166,Z463,Z463⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨Z600,(R u62 Z1510 62),(R u101 Z2322 101),Z3524⟩,⟨(R u85 (R u65 Z873 65) 85),Z1771,Z2488,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,Z927,Z1814,Z2591⟩,⟨⟨Z182,Z4093,Z182,Z182⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R u120 Z2838 120)⟩,⟨Z491,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2169,Z3211⟩,⟨Z687,(R u27 Z1571 27),Z2359,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,Z1851,Z2645⟩,⟨⟨(R Z298 u69 69),Z4118,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨(R u27 Z515 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2221,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u15 Z2392 15),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2679 120)⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1180,Z2059,(R u121 Z2942 121)⟩,⟨(R (R Z559 u79 79) u91 91),(R u21 Z1452 21),Z2274,Z3488⟩,⟨Z820,Z1752,Z2435,Z3908⟩⟩,⟨⟨⟨Z157,(R Z4074 u32 32),Z157,Z157⟩,Z1040,(R u101 Z1936 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z470,Z1225,Z2135,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z609,(R u62 Z1520 62),(R u62 Z2332 62),Z3550⟩,⟨Z896,Z1782,Z2537,Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3958,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,Z1822,Z2604⟩,⟨⟨Z186,Z4103,Z186,Z186⟩,(R Z1102 u150 150),(R u101 Z1996 101),Z2849⟩,⟨Z497,Z1319,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z718,Z1588,Z2370,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z983 u91 91),Z1866,Z2650⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4124,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1143 21),(R u120 Z2045 120),(R u121 Z2930 121)⟩,⟨(R u15 Z519 15),Z1431,Z2253,Z3319⟩,⟨(R u15 Z784 15),Z1723,Z2399,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1017,(R u101 Z1901 101),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1206 u32 32) u56 56),(R u57 Z2074 57),(R u121 Z2975 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1481 85),(R u37 Z2287 37),Z3496⟩,⟨(R Z824 u79 79),Z1757,Z2450,Z3915⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,(R u21 Z1048 21),(R u101 Z1941 101),(R u62 Z2771 62)⟩,⟨Z474,Z1235,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z615,Z1532,Z2340,Z3633⟩,⟨Z900,Z1791,Z2554,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3946 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,Z908,Z1800,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z174,Z4085,Z174,Z174⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R Z2804 u126 126)⟩,⟨Z479,(R u57 (R u27 Z1251 27) 57),Z2160,(R u62 Z3167 62)⟩,⟨Z651,(R Z1548 u126 126),(R u62 Z2345 62),Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3991,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,(R (R Z1842 u44 44) u164 164),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z191,Z4108,Z191,Z191⟩,(R u85 Z1109 85),Z2009,(R u128 (R u120 Z2900 120) 128)⟩,⟨Z503,Z1336,Z2205,(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u15 Z725 15),Z1653,Z2385,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4019 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,Z992,(R u37 Z1876 37),Z2661⟩,⟨⟨Z401,Z4130,Z401,Z401⟩,(R u85 Z1158 85),Z2050,(R u121 Z2935 121)⟩,⟨(R u27 Z528 27),Z1437,Z2260,Z3327⟩,⟨Z795,Z1729,Z2411,Z3868⟩⟩,⟨⟨⟨Z146,(R Z4067 u32 32),Z146,Z146⟩,Z1029,(R u37 Z1908 37),Z2697⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,(R u120 Z1217 120),(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨Z596,Z1500,(R u101 Z2313 101),Z3519⟩,⟨(R u21 (R u1 Z849 1) 21),Z1763,Z2468,(R Z3925 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3950,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,Z1810,Z2588⟩,⟨⟨Z178,Z4089,Z178,Z178⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R Z2829 u56 56)⟩,⟨Z486,Z1288,Z2166,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z671,(R u27 Z1566 27),(R u62 Z2349 62),Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3996,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z954 27),Z1846,Z2642⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,Z1129,Z2022,(R u57 Z2923 57)⟩,⟨Z510,Z1340,Z2218,(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u15 Z734 15),(R u37 (R u1 Z1677 1) 37),(R u15 Z2389 15),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1001,(R u37 (R Z1888 u5 5) 37),(R u120 Z2674 120)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,(R u85 Z1169 85),Z2055,(R u121 Z2939 121)⟩,⟨(R u27 Z532 27),(R Z1445 u91 91),Z2265,Z3359⟩,⟨Z817,Z1737,Z2420,(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z151,(R Z4071 u32 32),Z151,Z151⟩,Z1037,(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z465,Z1222,(R u121 Z2109 121),Z3052⟩,⟨Z602,Z1517,Z2325,Z3525⟩,⟨(R u85 (R u65 Z875 65) 85),Z1773,(R u57 Z2490 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,Z1817,Z2592⟩,⟨⟨Z183,Z4098,Z183,Z183⟩,(R u21 Z1081 21),(R u101 Z1986 101),(R u120 Z2839 120)⟩,⟨Z492,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2170,Z3231⟩,⟨(R Z695 u142 142),(R u27 (R u15 Z1572 15) 27),Z2362,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,Z1853,Z2646⟩,⟨⟨Z336,Z4119,Z336,Z336⟩,(R u21 Z1140 21),(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨Z516,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2222,(R u128 (R Z3313 u126 126) 128)⟩,⟨(R u15 Z778 15),(R u101 (R u65 Z1703 65) 101),Z2394,Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1894 101),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1182,Z2064,(R u121 Z2943 121)⟩,⟨(R (R Z564 u79 79) u91 91),(R u21 Z1462 21),Z2275,Z3489⟩,⟨Z821,Z1753,Z2437,Z3909⟩⟩,⟨⟨⟨Z158,(R Z4076 u32 32),Z158,Z158⟩,Z1041,(R u101 Z1937 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z471,(R u120 Z1226 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z612,(R Z1521 u32 32),Z2333,Z3598⟩,⟨Z897,Z1785,Z2541,Z3934⟩⟩⟩,⟨⟨⟨⟨Z35,Z3960,Z35,Z35⟩,Z933,Z1825,Z2607⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z2850⟩,⟨Z498,Z1322,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z719,(R (R Z1605 u79 79) u91 91),Z2373,Z3701⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z986 u91 91),Z1867,Z2651⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,(R u21 Z1144 21),Z2046,(R u121 Z2931 121)⟩,⟨(R u27 Z520 27),Z1432,Z2254,Z3321⟩,⟨(R u15 Z786 15),Z1724,(R u15 Z2400 15),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1018,(R u101 (R Z1904 u69 69) 101),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,(R u57 Z2076 57),(R u121 Z2976 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1487 85),(R Z2299 u173 173),Z3500⟩,⟨(R Z827 u79 79),Z1758,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3917⟩⟩,⟨⟨⟨Z162,Z4081,Z162,Z162⟩,(R u21 Z1049 21),Z1957,(R Z2776 u56 56)⟩,⟨Z475,(R u57 (R u27 Z1239 27) 57),Z2154,(R u121 Z3143 121)⟩,⟨Z616,Z1537,(R u62 Z2341 62),Z3635⟩,⟨Z901,Z1796,Z2560,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,Z1801,Z2577⟩,⟨⟨Z175,Z4086,Z175,Z175⟩,(R u85 Z1069 85),(R u37 Z1969 37),Z2806⟩,⟨Z480,(R u121 Z1268 121),Z2161,(R u62 Z3178 62)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1550 u126 126),(R u62 Z2346 62),Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z944 27),(R (R Z1843 u44 44) u164 164),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z247,Z4111,Z247,Z247⟩,(R u85 Z1110 85),Z2011,(R u120 Z2901 120)⟩,⟨Z504,Z1337,Z2206,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u15 Z727 15),Z1659,(R u15 Z2386 15),Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,Z993,(R u37 Z1879 37),Z2662⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,(R u85 Z1166 85),Z2052,(R u121 Z2936 121)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1439,Z2262,Z3328⟩,⟨Z814,Z1732,Z2413,Z3895⟩⟩,⟨⟨⟨Z147,(R Z4068 u32 32),Z147,Z147⟩,Z1030,(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,(R u120 Z1218 120),(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨Z597,Z1506,(R u101 Z2316 101),Z3521⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R u128 Z2477 128),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3951,(R u65 Z23 65),(R u65 Z23 65)⟩,Z925,Z1811,Z2589⟩,⟨⟨Z179,Z4090,Z179,Z179⟩,(R u21 Z1078 21),(R u37 Z1974 37),(R Z2830 u56 56)⟩,⟨Z488,Z1293,Z2167,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z683,(R u15 Z1569 15),Z2351,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z956 27),Z1848,Z2643⟩,⟨⟨(R Z296 u69 69),Z4116,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),Z2026,(R u57 Z2924 57)⟩,⟨Z512,(R u27 Z1355 27),Z2219,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u15 Z740 15),(R u37 (R u1 Z1678 1) 37),Z2390,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1889 101),Z2676⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,(R u85 Z1170 85),(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨Z542,Z1447,Z2267,Z3412⟩,⟨Z818,Z1749,Z2425,Z3905⟩⟩,⟨⟨⟨Z155,(R Z4072 u32 32),Z155,Z155⟩,Z1038,(R u101 Z1933 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z466,(R u120 Z1223 120),Z2117,Z3102⟩,⟨Z604,(R u62 Z1518 62),Z2329,Z3545⟩,⟨Z883,Z1774,Z2511,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,Z1818,Z2593⟩,⟨⟨Z184,Z4101,Z184,Z184⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R u120 Z2840 120)⟩,⟨Z495,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z698,(R u15 Z1573 15),Z2366,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z1862,Z2647⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4121,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1141 21),Z2042,(R u57 Z2928 57)⟩,⟨(R u15 Z517 15),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2250,Z3317⟩,⟨(R u15 Z781 15),(R u101 (R u65 Z1704 65) 101),(R u15 Z2395 15),Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4035 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),Z2683⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨Z565,(R Z1470 u157 157),Z2276,Z3491⟩,⟨Z822,Z1754,Z2439,Z3910⟩⟩,⟨⟨⟨Z159,(R Z4078 u32 32),Z159,Z159⟩,(R u21 Z1044 21),(R u101 Z1938 101),Z2753⟩,⟨Z472,(R u120 Z1227 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z613,Z1527,(R u62 Z2335 62),Z3613⟩,⟨Z898,Z1787,Z2548,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,Z934,Z1831,Z2610⟩,⟨⟨Z188,Z4105,Z188,Z188⟩,(R u85 Z1106 85),(R u101 Z1998 101),Z2858⟩,⟨Z499,Z1328,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3247 128)⟩,⟨Z720,Z1646,(R Z2379 u126 126),Z3703⟩⟩,⟨⟨⟨Z87,Z4015,Z87,Z87⟩,(R Z988 u91 91),Z1868,Z2655⟩,⟨⟨Z369,Z4126,Z369,Z369⟩,(R Z1154 u151 151),(R u120 Z2047 120),(R u121 Z2932 121)⟩,⟨Z521,Z1433,Z2256,Z3322⟩,⟨Z788,Z1726,(R u15 Z2401 15),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1019,Z1905,Z2689⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,(R u57 Z2080 57),(R u121 Z2980 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1488 85),(R u101 Z2304 101),Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),Z1760,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨Z163,Z4082,Z163,Z163⟩,(R u21 Z1050 21),Z1958,(R u120 Z2791 120)⟩,⟨Z476,(R u57 Z1242 57),Z2155,(R u121 Z3144 121)⟩,⟨Z617,Z1538,Z2342,Z3639⟩,⟨Z903,Z1797,(R (R Z2562 u58 58) u178 178),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3948,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1808,Z2583⟩,⟨⟨Z176,Z4087,Z176,Z176⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),Z2823⟩,⟨Z481,(R u121 Z1271 121),Z2164,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u79 79),Z1553,Z2347,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z945 27),(R (R Z1844 u44 44) u164 164),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z284,Z4113,Z284,Z284⟩,(R u85 Z1112 85),Z2016,(R u128 (R u120 Z2903 120) 128)⟩,⟨Z505,Z1338,Z2215,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u15 Z730 15),(R u37 (R u1 Z1666 1) 37),Z2387,Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R u1 Z102 1),(R u1 Z102 1)⟩,Z995,(R u37 Z1880 37),Z2663⟩,⟨⟨Z403,Z4133,Z403,Z403⟩,(R u85 Z1167 85),(R u120 Z2053 120),(R u121 Z2937 121)⟩,⟨(R u15 Z530 15),(R Z1442 u91 91),Z2263,Z3351⟩,⟨Z815,Z1734,Z2414,Z3896⟩⟩,⟨⟨⟨Z149,(R Z4069 u32 32),Z149,Z149⟩,Z1031,(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z462,Z4161,Z462,Z462⟩,Z1219,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨Z599,(R u62 Z1507 62),(R u101 Z2317 101),Z3522⟩,⟨(R u85 (R u65 Z868 65) 85),Z1770,Z2483,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1813,Z2590⟩,⟨⟨Z181,Z4091,Z181,Z181⟩,(R u21 Z1079 21),(R Z1983 u167 167),(R u120 Z2837 120)⟩,⟨Z489,Z1305,Z2168,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z684,(R u27 (R u15 Z1570 15) 27),Z2356,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,Z959,Z1849,Z2644⟩,⟨⟨(R Z297 u69 69),Z4117,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1131 21),Z2029,(R u57 Z2925 57)⟩,⟨(R u15 Z513 15),(R u27 Z1358 27),Z2220,(R u128 Z3309 128)⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1692 65) 101),(R u15 Z2391 15),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1890 101),Z2677⟩,⟨⟨(R u1 Z408 1),Z4138,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨Z547,(R u21 Z1449 21),Z2270,Z3417⟩,⟨Z819,Z1750,(R Z2432 u79 79),Z3907⟩⟩,⟨⟨⟨Z156,(R Z4073 u32 32),Z156,Z156⟩,Z1039,(R u101 Z1934 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z469,(R u120 Z1224 120),Z2122,Z3105⟩,⟨Z606,(R u62 Z1519 62),Z2330,Z3546⟩,⟨Z894,Z1775,(R u121 Z2516 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3956,(R u65 Z32 65),(R u65 Z32 65)⟩,Z931,Z1819,Z2594⟩,⟨⟨Z185,Z4102,Z185,Z185⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u120 Z2841 120)⟩,⟨Z496,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z713,Z1583,Z2368,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4007,(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,Z1865,Z2649⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4123,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1142 21),(R u120 Z2043 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2251,Z3318⟩,⟨(R u15 Z782 15),Z1712,(R u15 Z2398 15),Z3822⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1016,(R u101 Z1898 101),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z437 65),Z4145,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨Z567,(R u85 Z1475 85),(R u37 Z2278 37),Z3495⟩,⟨Z823,Z1755,Z2444,Z3911⟩⟩,⟨⟨⟨Z160,Z4079,Z160,Z160⟩,(R u21 Z1046 21),(R u101 Z1939 101),(R u62 Z2770 62)⟩,⟨Z473,(R u120 Z1228 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z614,Z1529,(R u62 Z2339 62),Z3632⟩,⟨Z899,Z1788,Z2551,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3987 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,Z936,Z1837,Z2613⟩,⟨⟨Z189,Z4106,Z189,Z189⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨Z500,Z1334,Z2201,Z3252⟩,⟨Z722,(R u128 Z1648 128),Z2382,Z3704⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,Z989,Z1869,Z2656⟩,⟨⟨Z373,Z4127,Z373,Z373⟩,(R u85 Z1156 85),Z2048,(R u121 Z2933 121)⟩,⟨(R u27 Z522 27),Z1434,Z2258,Z3323⟩,⟨Z790,Z1727,(R u15 Z2402 15),Z3854⟩⟩,⟨⟨⟨Z139,(R Z4065 u32 32),Z139,Z139⟩,Z1027,(R u37 Z1906 37),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1215 120),Z2086,(R u121 Z2981 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1490 85),(R u101 Z2310 101),Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),Z1761,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3921⟩⟩,⟨⟨⟨Z164,Z4083,Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u120 Z2792 120)⟩,⟨Z477,(R u57 Z1245 57),Z2156,(R u121 Z3150 121)⟩,⟨(R u15 Z621 15),Z1540,(R u62 Z2343 62),Z3641⟩,⟨Z904,Z1798,(R (R Z2563 u58 58) u178 178),Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
