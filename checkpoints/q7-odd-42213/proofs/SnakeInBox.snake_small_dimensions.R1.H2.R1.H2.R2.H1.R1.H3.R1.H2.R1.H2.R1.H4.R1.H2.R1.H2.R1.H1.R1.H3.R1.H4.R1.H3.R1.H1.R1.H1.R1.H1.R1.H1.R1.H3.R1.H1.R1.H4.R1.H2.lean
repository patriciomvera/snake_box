import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2751601 : Store4 := (node (node (node (node (node (lf 57349) (lf 1035923583082487942) (lf 123709622493337) (lf 3252619)) (node (lf 112710479126669) (lf 7583703057) (lf 123710025162959) (lf 3293509)) (node (lf 30238247673875) (lf 1024053) (lf 57731273498665) (lf 126453501706256)) (node (lf 855771900466610318) (lf 6241755149) (lf 141303419347121) (lf 1867876))) (node (node (lf 2508919334607006007301) (lf 385069) (lf 68725987057755) (lf 3293461)) (node (lf 97316511015053) (lf 11289668611578937106450) (lf 53332622934096) (lf 3244369)) (node (lf 118207768879239) (lf 12819325111) (lf 1117024664621449384) (lf 136349643374616)) (node (lf 10625756950164750401552) (lf 7449862223) (lf 1892567) (lf 126458199326806))) (node (node (lf 2617434119) (lf 15906218149) (lf 105181121531399715324264476) (lf 3309861)) (node (lf 46730922074131) (lf 34088551759894) (lf 59930162520101) (lf 3162467)) (node (lf 6789122479188201341064) (lf 1459221259950268420) (lf 132507057823917) (lf 98967321215016)) (node (lf 55528894275589) (lf 12396716473473078771728) (lf 8389501021) (lf 131956831289446))) (node (node (lf 9739988966106397196292) (lf 16040468655) (lf 139103053652125) (lf 3227955)) (node (lf 99516071190675) (lf 1116994424628641944) (lf 1062977070777794724) (lf 3252619)) (node (lf 6241361947) (lf 647245) (lf 13503584177088541343790) (lf 131953475846196)) (node (lf 30239321546759) (lf 120960776315076) (lf 141304359002353) (lf 30239321546759)))) (node (node (node (lf 1106053) (lf 22542605918217) (lf 1117012018962530456) (lf 3326211)) (node (lf 9731956871) (lf 132503030849681) (lf 17114603743) (lf 3227975)) (node (lf 47832447000599) (lf 3557138461) (lf 66528037642341) (lf 139647641436176)) (node (lf 999903581619536014) (lf 14832738501) (lf 9445818463007429755056) (lf 2064508))) (node (node (lf 13221568645) (lf 12483674284) (lf 53332555767885) (lf 3277079)) (node (lf 7674638256168252850312) (lf 12349513892) (lf 53332488618016) (lf 3178845)) (node (lf 14429905047) (lf 1144019321196298414) (lf 62129722662957) (lf 98966515908636)) (node (lf 10805780625) (lf 16040730831) (lf 141303956054201) (lf 139652339056726))) (node (node (lf 11208302727) (lf 3288719399) (lf 139103053766869) (lf 3227943)) (node (lf 29139004497941) (lf 855785096552431766) (lf 59930162274341) (lf 3342691)) (node (lf 7969822190145161576584) (lf 125358017388676) (lf 139104127590573) (lf 123156577386536)) (node (lf 99517413531813) (lf 132506252353741) (lf 17181941980) (lf 138554572243056))) (node (node (lf 92918464454791) (lf 1450033) (lf 69825498701915) (lf 3195197)) (node (lf 117110136283283) (lf 4228341811) (lf 61029808365639) (lf 3277179)) (node (lf 6241361933) (lf 1794253) (lf 140203907735727) (lf 116560447045686)) (node (lf 56628540137479) (lf 990910679573102740) (lf 141304224751841) (lf 56628540137479)))) (node (node (node (lf 1409359877) (lf 468400752277372936) (lf 8255152219) (lf 3227913)) (node (lf 13892706439) (lf 132503030800529) (lf 17114587351) (lf 3162443)) (node (lf 10256777027746147745798) (lf 4228341815) (lf 132506789404901) (lf 100065759117336)) (node (lf 2214830105) (lf 15906480269) (lf 8188084274) (lf 125358553464916))) (node (node (lf 13221666949) (lf 7315267629) (lf 53332555702301) (lf 3277083)) (node (lf 3422724115) (lf 101167217803412) (lf 9445746397716005126304) (lf 3342685)) (node (lf 18143619768329) (lf 401441) (lf 68726792429645) (lf 117658213859356)) (node (lf 123705863938201) (lf 62128917192783) (lf 8389615675) (lf 136354475212896))) (node (node (lf 11208417415) (lf 3154436111) (lf 139103322218709) (lf 3162411)) (node (lf 46732801155093) (lf 101717107875993) (lf 486444291670442020) (lf 3309933)) (node (lf 1270064576834265106) (lf 56630687883271) (lf 69826572574823) (lf 138549740404776)) (node (lf 99517413499013) (lf 1080987069898670284) (lf 69827243532351) (lf 139654889193596))) (node (node (lf 92919001391241) (lf 7583703087) (lf 69825364451415) (lf 3211583)) (node (lf 99516071190661) (lf 12752216218) (lf 495453140528414790) (lf 85771570872336)) (node (lf 121506572230797) (lf 5436448837) (lf 62129856716849) (lf 126456051843126)) (node (lf 100617059377319) (lf 6308945942) (lf 1157564759124410592) (lf 100617059377319)))) (node (node (node (lf 4630618117) (lf 8560081976655523119240) (lf 14967070875) (lf 3293455)) (node (lf 44533509398537) (lf 3557187603) (lf 53332690051153) (lf 3293515)) (node (lf 10268893319) (lf 8523341871) (lf 132506789388457) (lf 123155503644696)) (node (lf 2214797329) (lf 6376005711) (lf 2039991) (lf 138552693194836))) (node (node (lf 1543577607) (lf 892973) (lf 68725718556701) (lf 3178789)) (node (lf 84672462880915) (lf 34638307581975) (lf 194620404039779) (lf 3277151)) (node (lf 17593863946248) (lf 46734412128261) (lf 13429788193594314162220) (lf 131951865233436)) (node (lf 55528357437477) (lf 62128917192721) (lf 13946306041455445753914) (lf 131956697071716))) (node (node (lf 22541666164743) (lf 4058562945784431820814) (lf 139103322218653) (lf 3309867)) (node (lf 83417800140907063963435012) (lf 136901614280857) (lf 129757943210180) (lf 3260783)) (node (lf 14698373275) (lf 118211393151111) (lf 69826572574767) (lf 116560312827956)) (node (lf 1368103) (lf 6174711876) (lf 69827176415294) (lf 1368103))) (node (node (lf 1155085) (lf 3288702993) (lf 12913288357382577635406) (lf 3178821)) (node (lf 117108525670533) (lf 3959857181) (lf 1071984270166769830) (lf 116557896908816)) (node (lf 990879889489084556) (lf 6241755205) (lf 508967238012370992) (lf 139650191573046)) (node (lf 127005875314855) (lf 123709622509781) (lf 3187075) (lf 127005875314855))))) (node (node (node (node (lf 155653) (lf 1035927981531652230) (lf 136903762026649) (lf 3260675)) (node (lf 95118293049477) (lf 91882494582086001678942224) (lf 15101321431) (lf 3342661)) (node (lf 47830433718291) (lf 368669) (lf 66528037642343) (lf 131951059927056)) (node (lf 999887088542466190) (lf 3984911095072614285324) (lf 9445818464107210014928) (lf 1884262))) (node (node (lf 9463472261) (lf 483375) (lf 53332555816989) (lf 3326229)) (node (lf 6493974569610265067656) (lf 1482805) (lf 53332622934048) (lf 3260753)) (node (lf 12282159251) (lf 17114325179) (lf 1941613) (lf 138548666662936)) (node (lf 10805813401) (lf 6375989263) (lf 1892535) (lf 131955757547606))) (node (node (lf 4764917767) (lf 15906218125) (lf 123709890978005) (lf 3326245)) (node (lf 46731190509587) (lf 105015777091735) (lf 55531981545509) (lf 3195235)) (node (lf 7969714099905612644488) (lf 125908377247941) (lf 139104396091597) (lf 100066832859176)) (node (lf 10773132750418941878276) (lf 132506252353743) (lf 68727664902236) (lf 138553901154406))) (node (node (lf 9740061023700435124228) (lf 11745419407) (lf 8265136760400524181660) (lf 3277107)) (node (lf 117108257235091) (lf 516155) (lf 1892455) (lf 3187075)) (node (lf 2214830101) (lf 745549) (lf 13503584176538181550126) (lf 138550545711156)) (node (lf 56628540153895) (lf 120960776315028) (lf 141304359002337) (lf 56628540153895)))) (node (node (node (lf 1204359) (lf 26940786647049) (lf 1117015867454570648) (lf 3350935)) (node (lf 11745239183) (lf 97318390276241) (lf 14967070935) (lf 3260743)) (node (lf 47832446984211) (lf 8389042221) (lf 62129454227497) (lf 85772107743256)) (node (lf 999903581216882830) (lf 15906480325) (lf 1007715) (lf 2080894))) (node (node (lf 11074117765) (lf 1417261) (lf 68725987057749) (lf 3293463)) (node (lf 7674638256168252833928) (lf 12349513876) (lf 9445746397716005191888) (lf 3244381)) (node (lf 1253401) (lf 516145) (lf 68727060930637) (lf 100066027552796)) (node (lf 15100813465) (lf 13893165199) (lf 1153058409375531192) (lf 125359358771296))) (node (node (lf 13355786375) (lf 4228259887) (lf 121510733455517) (lf 3260711)) (node (lf 46731190542357) (lf 101717107974313) (lf 486445941139456068) (lf 3178861)) (node (lf 7969822190145161560200) (lf 125358554259588) (lf 1080994217999302828) (lf 125355600674856)) (node (lf 125905692598437) (lf 123709085556881) (lf 16980476124) (lf 139654083887216))) (node (node (lf 92919001325703) (lf 3288719401) (lf 53332690001999) (lf 3277117)) (node (lf 86321931657349) (lf 4228341787) (lf 61029808365607) (lf 3309947)) (node (lf 3394345040695296950284) (lf 1794255) (lf 140203773452463) (lf 117659958689846)) (node (lf 10846928735012546469894) (lf 1761367) (lf 141304224686305) (lf 10846928735012546469894)))) (node (node (node (lf 2483101701) (lf 468400752277356552) (lf 8255168603) (lf 3293449)) (node (lf 13892968591) (lf 1080961229026328744) (lf 17114587343) (lf 3195211)) (node (lf 10256777044238822162438) (lf 8523341883) (lf 128108608659625) (lf 1245208)) (node (lf 53328528777241) (lf 8707854109071898083468) (lf 2089209) (lf 126458065109076))) (node (node (lf 13221798021) (lf 368677) (lf 68725987057693) (lf 3293467)) (node (lf 1812127763) (lf 1499191) (lf 9445746397715736690848) (lf 3162463)) (node (lf 18143619751945) (lf 4161142816) (lf 68726792429613) (lf 123155772080156)) (node (lf 123705863938193) (lf 53331750412305) (lf 8523833435) (lf 138553498501216))) (node (node (lf 13355901063) (lf 7449468967) (lf 123709890928797) (lf 3195179)) (node (lf 46731190509573) (lf 136901614297241) (lf 486445941139210276) (lf 3342701)) (node (lf 10537361555) (lf 1468220762757849094) (lf 62129856897103) (lf 139649252048936)) (node (lf 125906229502117) (lf 1080978823360118928) (lf 69826438225983) (lf 125906229502117))) (node (node (lf 756688309476966532) (lf 3288703017) (lf 69825364418639) (lf 3277119)) (node (lf 117108257235077) (lf 483381) (lf 495453140528414758) (lf 92368640737296)) (node (lf 720662262378037388) (lf 6241787981) (lf 62129722499121) (lf 131953610063926)) (node (lf 96218610196615) (lf 5839044630) (lf 1157564758855909600) (lf 96218610196615)))) (node (node (node (lf 2483200005) (lf 8560118005452542083208) (lf 122060556427418) (lf 3178773)) (node (lf 1771031555610981269512) (lf 3959873587) (lf 53332690051105) (lf 3342667)) (node (lf 12282175639) (lf 69823216705591) (lf 136904835899561) (lf 125354526933016)) (node (lf 53328528744465) (lf 7449747535) (lf 2089191) (lf 139652204838996))) (node (node (lf 2617319431) (lf 11879686309) (lf 105181121531399715726983196) (lf 3195173)) (node (lf 1220629) (lf 34088551858214) (lf 1876069) (lf 3293535)) (node (lf 17593863929864) (lf 55531042021381) (lf 13429788191944442740780) (lf 136349911810076)) (node (lf 29139809902597) (lf 12396716473473078771788) (lf 2072701) (lf 136354743648356))) (node (node (lf 13745036271621) (lf 11879702695) (lf 139103053717709) (lf 3326251)) (node (lf 83418980840614172431630340) (lf 136901614182553) (lf 129757943210148) (lf 3285391)) (node (lf 981886983818403986) (lf 127008023044231) (lf 69826438291535) (lf 123157382692916)) (node (lf 30239724216359) (lf 6174711828) (lf 69826371108926) (lf 30239724216359))) (node (node (lf 9887797121270329483268) (lf 7583703085) (lf 123710025195735) (lf 3195205)) (node (lf 117110136348821) (lf 8389091381) (lf 1908841) (lf 117657408552976)) (node (lf 990879889489035404) (lf 7315497029) (lf 508966138500743216) (lf 1736788)) (node (lf 127004935774343) (lf 119311441764505) (lf 3195139) (lf 127004935774343))))) (node (node (node (node (lf 155655) (lf 1384489) (lf 136904298930329) (lf 3293443)) (node (lf 918828892453707908) (lf 97318524493969) (lf 140202833862863) (lf 3162439)) (node (lf 30238247673863) (lf 1024045) (lf 62129454243881) (lf 136349106503696)) (node (lf 999903581619568790) (lf 14832771277) (lf 9445818464107210014896) (lf 1966192))) (node (node (lf 10000343173) (lf 163831125229612) (lf 68725718605909) (lf 3211543)) (node (lf 7674566190327676371080) (lf 3557072917) (lf 436900847076114464) (lf 3293521)) (node (lf 14429642899) (lf 12819292335) (lf 68727060930661) (lf 139648178307096)) (node (lf 10805813393) (lf 14027448519) (lf 1761463) (lf 136353804124246))) (node (node (lf 4765048839) (lf 1062946280693858444) (lf 139103322218715) (lf 3162407)) (node (lf 46732801122323) (lf 12416639143) (lf 59930430971973) (lf 3228003)) (node (lf 7969822190145161576596) (lf 125908377182341) (lf 139104396091565) (lf 1376296)) (node (lf 10773348923201055662084) (lf 123709085573265) (lf 140754468831452) (lf 139653412798566))) (node (node (lf 9740061028098481635332) (lf 12819226767) (lf 1826911) (lf 3309875)) (node (lf 99516339626131) (lf 483379) (lf 61029942616135) (lf 3195259)) (node (lf 6241394717) (lf 745551) (lf 132507192058063) (lf 139650057355316)) (node (lf 56627600613383) (lf 118761551593620) (lf 141304358904033) (lf 56627600613383)))) (node (node (node (lf 9798992004) (lf 468400752277372964) (lf 1794139) (lf 3178761)) (node (lf 13892722831) (lf 132503030833321) (lf 17114587355) (lf 3293511)) (node (lf 47832446984199) (lf 11658900732827557789724) (lf 66527500738601) (lf 92369177608216)) (node (lf 1318945) (lf 13758931085) (lf 1007667) (lf 117661971955796))) (node (node (lf 13221601413) (lf 3288703013) (lf 53332555767837) (lf 3326231)) (node (lf 1204243) (lf 101167217803412) (lf 8302034753247350751392) (lf 3277149)) (node (lf 18143619768341) (lf 516129) (lf 68727060930605) (lf 1277980)) (node (lf 15100813457) (lf 8781650092566125265038) (lf 8523849851) (lf 126458870415456))) (node (node (lf 11208351879) (lf 7449485359) (lf 139103053766813) (lf 3309863)) (node (lf 29138736029701) (lf 101717107974297) (lf 486445941139456036) (lf 3244397)) (node (lf 1270046982634954770) (lf 1630279) (lf 1135039063399170220) (lf 126455112319016)) (node (lf 99517145063557) (lf 132505178579089) (lf 140754468831452) (lf 138555109113976))) (node (node (lf 84122371432581) (lf 26941189333009) (lf 69825498701911) (lf 3309885)) (node (lf 99516339658901) (lf 8254906427) (lf 56631493189671) (lf 3342715)) (node (lf 86322065875085) (lf 14631420108) (lf 1974385) (lf 123157516910646)) (node (lf 10847144907794660253702) (lf 52232641372183) (lf 141303956250849) (lf 10847144907794660253702)))) (node (node (node (lf 4630585349) (lf 128105521160357) (lf 6376087579) (lf 3326217)) (node (lf 927837190414786694) (lf 3691421747) (lf 9371954918371161194702) (lf 3244363)) (node (lf 10268893331) (lf 4228309039) (lf 132506789404841) (lf 116558433779736)) (node (lf 2214830097) (lf 1695823) (lf 2040039) (lf 131955623329876))) (node (node (lf 7231862348606289805445) (lf 7315234853) (lf 68725718556749) (lf 3326235)) (node (lf 3422740499) (lf 34638307680295) (lf 9445746396616225063072) (lf 3211615)) (node (lf 17593863946260) (lf 1613893) (lf 13429788193594314358828) (lf 125354795368476)) (node (lf 1351717) (lf 62128917192781) (lf 8523833403) (lf 139653010145376))) (node (node (lf 7305658333200028598407) (lf 4228243471) (lf 139103322218701) (lf 3244331)) (node (lf 46732801187861) (lf 101716973658265) (lf 130307766132933) (lf 3211631)) (node (lf 12550643867) (lf 1468229558850871302) (lf 62129856897071) (lf 100067638165556)) (node (lf 1026915284316102788) (lf 1744981) (lf 69827176546398) (lf 1026915284316102788))) (node (node (lf 756688309946753158) (lf 26941055115281) (lf 12913153249393756520526) (lf 3326271)) (node (lf 117110136316053) (lf 483357) (lf 468430992672604198) (lf 100065222246416)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 508967238281003088) (lf 136351656640566)) (node (lf 127005338443943) (lf 51682885550102) (lf 1157563659344281824) (lf 127005338443943)))) (node (node (node (lf 4630683653) (lf 8560118009301034123400) (lf 1810525) (lf 3227925)) (node (lf 2951623176328392572936) (lf 3691405331) (lf 53332689952801) (lf 3178833)) (node (lf 14429659287) (lf 69823216672815) (lf 136905372803241) (lf 126454038577176)) (node (lf 6509830169) (lf 6375989319) (lf 2089175) (lf 123159664394326))) (node (node (lf 4764803079) (lf 15906250925) (lf 105181121531399715726917660) (lf 3227941)) (node (lf 15944596496403) (lf 34088551858198) (lf 57731139264581) (lf 3318163)) (node (lf 119307280507017) (lf 1459221260487196741) (lf 139104396091621) (lf 138548935098396)) (node (lf 55528894308389) (lf 12396644407632502292496) (lf 68727732019293) (lf 138553766936676))) (node (node (lf 22541666164741) (lf 12819243183) (lf 121510330736797) (lf 3178801)) (node (lf 83418980840616371454885892) (lf 1116994424628740264) (lf 127558718357668) (lf 3309935)) (node (lf 1286173) (lf 126458200178887) (lf 69826438291503) (lf 125356405981236)) (node (lf 25841275035655) (lf 5704810516) (lf 1153061708313116862) (lf 25841275035655))) (node (node (lf 86321394720901) (lf 3288670225) (lf 140202833862875) (lf 3227973)) (node (lf 117110136283269) (lf 434221) (lf 62129454243941) (lf 123154966773776)) (node (lf 10403111055) (lf 5167947789) (lf 132507192107185) (lf 1753174)) (node (lf 100617059360903) (lf 123709622509721) (lf 3219847) (lf 100617059360903))))) (node (node (node (node (lf 141838207991812) (lf 26940786663461) (lf 1117015867454570708) (lf 3318163)) (node (lf 1216014783430647814) (lf 132503030849705) (lf 15101321423) (lf 3211591)) (node (lf 47830433718279) (lf 1024029) (lf 66527500754985) (lf 138548129792016)) (node (lf 999903581619568782) (lf 15906513101) (lf 9445818464106941382832) (lf 2031736))) (node (node (lf 11074084997) (lf 1433773) (lf 51133398294557) (lf 3227927)) (node (lf 7674638256168252850316) (lf 29140413874196) (lf 53332622835744) (lf 3342673)) (node (lf 12282159239) (lf 17114325167) (lf 62129722662989) (lf 92369446043676)) (node (lf 15100813469) (lf 14966989007) (lf 2039929) (lf 138552827412566))) (node (node (lf 10134560903) (lf 1433647) (lf 123709890977949) (lf 3211559)) (node (lf 15944596496389) (lf 12819292327) (lf 57731139018789) (lf 3309923)) (node (lf 7969822186296669536392) (lf 116561924366468) (lf 139104127590605) (lf 117659019165736)) (node (lf 10773348927599370608644) (lf 132505178595473) (lf 17181941996) (lf 136355548954736))) (node (node (lf 84122371432583) (lf 8781505959783715618958) (lf 53332690034775) (lf 3178813)) (node (lf 117108525670547) (lf 1007675) (lf 57731273252903) (lf 3219847)) (node (lf 6241361941) (lf 181425459019852) (lf 140203907735759) (lf 1490998)) (node (lf 56628540203047) (lf 120960574849172) (lf 141304224751857) (lf 56628540203047)))) (node (node (node (lf 1089541) (lf 468396903785332744) (lf 6376104027) (lf 3211529)) (node (lf 11745222791) (lf 132503030833297) (lf 14967038159) (lf 3342663)) (node (lf 10256632912558071889926) (lf 1564735) (lf 66528037642281) (lf 98966247473176)) (node (lf 18143888220177) (lf 15906611405) (lf 811059) (lf 123159530176596))) (node (node (lf 11074183301) (lf 401453) (lf 68725987057741) (lf 3162395)) (node (lf 1543675923) (lf 12148048020) (lf 9445746397716005191840) (lf 3293533)) (node (lf 13745439023113) (lf 4228259873) (lf 62129722466349) (lf 116558702215196)) (node (lf 88521223381137) (lf 1712209) (lf 8389615707) (lf 131956428636256))) (node (node (lf 13355835527) (lf 4228243495) (lf 123709890928845) (lf 3326247)) (node (lf 46730922074117) (lf 136901614297269) (lf 468429893160960036) (lf 3260781)) (node (lf 1270064576834273307) (lf 56630687948871) (lf 1957999) (lf 131952670539816)) (node (lf 125906229469349) (lf 132506252353681) (lf 2089087) (lf 139654620758136))) (node (node (lf 92919001325701) (lf 3288719377) (lf 69825498701903) (lf 3326269)) (node (lf 117108525703317) (lf 12819325083) (lf 61029808136231) (lf 83572547584016)) (node (lf 121506572230805) (lf 1679437) (lf 62129856946257) (lf 125356540198966)) (node (lf 10847144912193109417990) (lf 6308945990) (lf 1157564759124410608) (lf 10847144912193109417990)))) (node (node (node (lf 2483134469) (lf 6789194545579406164104) (lf 549490837760466970) (lf 3326221)) (node (lf 26940249612297) (lf 3959857203) (lf 1843297) (lf 3260747)) (node (lf 118207768879251) (lf 8523341879) (lf 136905372803301) (lf 117657945423896)) (node (lf 6509830173) (lf 5436465223) (lf 2040023) (lf 136353669906516))) (node (node (lf 1105927) (lf 368653) (lf 51132995575837) (lf 3244321)) (node (lf 225194276496244755) (lf 30239992635415) (lf 6913040483) (lf 3244383)) (node (lf 13745371906056) (lf 55531042086981) (lf 13429734148748914294828) (lf 126454307012636)) (node (lf 29140078370853) (lf 53331750395921) (lf 8255135803) (lf 126459138850916))) (node (node (lf 1122313) (lf 7449600047) (lf 123709890863261) (lf 3260715)) (node (lf 46732801122309) (lf 136901614280873) (lf 128108474179749) (lf 3244399)) (node (lf 14698127515) (lf 127008023109831) (lf 69826572574799) (lf 1474612)) (node (lf 1026919682631049348) (lf 51132995510293) (lf 69827176546366) (lf 1026919682631049348))) (node (node (lf 756688309946753156) (lf 62125695672361) (lf 12913288357932669026382) (lf 3350935)) (node (lf 99516339626117) (lf 1024059) (lf 495453140528185382) (lf 1179664)) (node (lf 990879889489084564) (lf 5436448781) (lf 508967238281003056) (lf 138550679928886)) (node (lf 100616656707719) (lf 999917878962077846) (lf 3162371) (lf 100616656707719)))) (node (node (node (lf 4630814725) (lf 8560118009301034107016) (lf 53332555817045) (lf 3277077)) (node (lf 2951695233922430500872) (lf 3959840787) (lf 53332555735073) (lf 3211601)) (node (lf 100615582834823) (lf 11732696719070832541742) (lf 1117024664621465768) (lf 131951596797976)) (node (lf 6509830161) (lf 7449731143) (lf 2089143) (lf 125358687682646))) (node (node (lf 4764852231) (lf 11611185293) (lf 105181121517887267174711324) (lf 3260709)) (node (lf 29138736029715) (lf 30239925518358) (lf 59930162520133) (lf 3342687)) (node (lf 119309428007049) (lf 1459212463857246212) (lf 132507057823949) (lf 139648446742556)) (node (lf 55528088969221) (lf 12396716465226540220432) (lf 8389615709) (lf 139653278580836))) (node (node (lf 22541666230281) (lf 11879702671) (lf 139103053717661) (lf 3309873)) (node (lf 86321931657363) (lf 1116994424628740248) (lf 129757741613220) (lf 3342703)) (node (lf 1946378261) (lf 126457663250566) (lf 13503521126143398363182) (lf 126455917625396)) (node (lf 56628003282983) (lf 50583239688212) (lf 141304359002361) (lf 56628003282983))) (node (node (lf 95118293082253) (lf 7583703081) (lf 15101321435) (lf 3260741)) (node (lf 1237015) (lf 434205) (lf 66527500755045) (lf 125353990062096)) (node (lf 12819062927) (lf 7315628109) (lf 141303419347177) (lf 1835104)) (node (lf 127005338427527) (lf 136904298930389) (lf 3227907) (lf 127005338427527))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4e1a7846b07dd 0x1f563b885030ee5 0x1f5e033806d0019 0x1f6607b81d10561) (w 0x3dc3edc1cd0561 0x1f7e2d685d88fbb 0x1a3f0c0d10269 0x4d23f1c05900ba)) (q (w 0x15442eb47e58212 0x14f401883488fcf 0x1fa62e283e107c6 0xdb23f5c58d0579) (w 0xaf23f6c48708fe 0x3c400647ef852a 0x46400647f181c2 0x1f43fac1150fe7))) (q (q (w 0x192e36d864a8fef 0x13c23fcc1ab0291 0x100c3bd47fb896e 0x1ffe38987fd8f0e) (w 0x20063c384050efd 0x3d41f148038e26 0x201e2c9878a900b 0x1b3a404c6e70d25)) (q (w 0x178c2e446cf8db6 0x203619382289017 0x203e3bf84010ef5 0x1df2408c5030af1) (w 0x1762409c77f07fa 0x13fc3d54815862e 0x2066312810e902f 0x206e39480f50e5d)))) (q (q (q (w 0xaea40ec6250221 0xa9a128c25504a2 0x148c2e54255852a 0x1e2a410c41d103f) (w 0x3d43ab48238bbe 0x1292413c77b104b 0x14f42e644a588ca 0x181e303862a9053)) (q (w 0x1a62315c1d90575 0x8941b386590d7a 0x20b62cb877c9057 0x3a4155482f8f0e) (w 0x20ce20e85c89063 0x182c32d483582d6 0x7dc164465b844a 0x20e60d18142906f))) (q (q (w 0x1d62313c6e10c4d 0x1d6640d80ed01de 0xdb240dc45f07c5 0x1d5241dc44b08ba) (w 0x1d0a41ec74105a2 0x20f641e82d5059a 0x8a2316c60b0c59 0x150c2e6483f8476)) (q (w 0x142438d484188c2 0x10ac39148438e3e 0x211e29185cc908b 0x1762424c48307ed) (w 0x1154255484b8b66 0x213e226836c909b 0x172232cc6590449 0x38c006485188b2))))) (q (q (q (q (w 0xc5c13f833290a7 0x215e18b833290ab 0x3242cc3170575 0x125242dc0eb01be) (w 0x163440a44198832 0x17fa24ac46d10b2 0x1c32a885d8dc2 0x1c42e869490bf)) (q (w 0xc642af485d86ce 0x7c10748618baa 0x17ec2fe881890c7 0x1b8434a45fd800e) (w 0x219e23683ee90cb 0x21a60ab844d0835 0xaea435c58f0575 0x1184427486d852a))) (q (q (w 0x21be0de84ce909f 0x6240c182ef0651 0x182630586088653 0x182e07b80e50019) (w 0xaaa438c55f0bad 0x6f4106487381ca 0x170a43bc50b10eb 0xc5c43648798b5a)) (q (w 0x10b406a83da90f7 0x21fe0ce84a290fb 0x1ca2440c3b9094d 0x17fc00348838196) (w 0x67409d48858c02 0x22260aa8184910f 0x222e3c085250f09 0x1b7a446c05f0271)))) (q (q (q (w 0xb5c3ab488f8cb6 0x224e1bd85c29123 0x1d5a44ac1f90e89 0x34412a489781a2) (w 0x226e0aa82289133 0x89244ec33b0f01 0x74c154485f90be 0x22861c58346913f)) (q (w 0x170a32ac6550449 0x10ac1ed48a38b1a 0x229e2c584ca914b 0x170a34ac69506cd) (w 0x55c20d48a98b5e 0xd1a456c48d1157 0x9fc43b48af8066 0x22c606882a690ef))) (q (q (w 0x220a459c5e70f09 0x1834031488381a2 0x22d600385f70bf2 0xbc245bc07d02f5) (w 0x17fc3f142f182aa 0x152426d45ff8c02 0x1f8e19a83dc8c03 0x216445cc58d0bb1)) (q (w 0x22f621483d89177 0x17de2fc85f7000d 0xf6a2fcc19d0271 0x10b425148bf885a) (w 0x230e08483f29183 0x4e2462c33507b1 0x55c1b648c7820a 0x157c189888e9193)))))) (q (q (q (q (q (w 0x232e2ea85d904ae 0x1df2466c0cd0275 0x11241b648cf88da 0x15c425348d188b6) (w 0x234e0a981768ae3 0x18ba46ac07f014d 0x87c3a2462f8dc6 0x236614780a691af)) (q (w 0x1d1e3a3846d0ea5 0x2e246dc46d0f15 0x237e07388dd82a6 0x28c054808107a1) (w 0xb643ab43d1835e 0x238e03680a491c3 0x170a472c15702ed 0x223c2af48e78a4a))) (q (q (w 0x10cc0cb84a291d3 0xd9c40486b491d7 0x238a476c4791013 0x1bc00648e380fa) (w 0x16b440a48ef82a6 0x12b2479c46d11e3 0x148c2bb48f5874a 0xa9c2c784cc91ef)) (q (w 0x23ee065872a91f3 0x32c47ec43907b5 0x240604580a891ff 0x1bda481c5510ba9) (w 0x12dc279490580be 0x19ee373867a920f 0x6d415849098d3e 0x156c2ae882a9217)))) (q (q (q (w 0x243e2a88906921b 0x13c2013c0270559 0x148c2e349118b16 0x24562d685d49227) (w 0x51248bc4830965 0xac248cc149004a 0x9401342b181da 0x9e0aa8176804b)) (q (w 0x171a48dc5070f05 0x97441f491d8a7a 0x247e07a83e4907f 0x1a490c3870969) (w 0x14343dc46098c12 0x22c0c449238a1e 0x249e2a88576924b 0xc9416482630311))) (q (q (w 0x24a6015817a84c7 0xa4a495c4b709e9 0x134051492d8476 0x11441f1492f8092) (w 0x24ce19a80349263 0xf9249ac0d511f9 0x16b42eb49378052 0x24ee183872a9273)) (q (w 0x24f63e183070e6d 0x1e2449fc3070e59 0xd9c432867c9283 0x143c3c248658682) (w 0xac11f81d49287 0x247e1fd891e928b 0x243a471c1af11c5 0x1814003490f89fa))))) (q (q (q (q (w 0x17ee2fd80068c0b 0x892003c603000d 0x194c11246038ca2 0x89632b82248ca3) (w 0xa82329c6610541 0x199415046578cc6 0x198634883668543 0xd9a331c69306cd)) (q (w 0x1a641b346658d2e 0xd9e34d83668d23 0x12e2349c6c50971 0x1b0c25c46978d92) (w 0x1a6e36384b88d33 0x16e225cc6c10971 0x1bb42dc46c18dd2 0x1b1637285b88d87))) (q (q (w 0x19122dcc6eb0b71 0x1b8c34246458dc6 0x1ace37186b28d0b 0x1982301c6e30c05) (w 0x1b8c25c46618dc6 0x18ee373863a8973 0x17ea334c6e70cd1 0x1b9c32845fb8dce)) (q (w 0x198e37386628ca3 0x1b1234cc6e70d31 0x1b8430846c58dce 0x1876370861c8c23) (w 0x192231ec6e10c79 0x1b8433e46498dc2 0x1a2637086888cfb 0x1a4a329c6e10ca5)))) (q (q (q (w 0x1b6c31f46938dc2 0x1b1e36d86d88c7f 0x1a2a33fc6db0cfd 0x1b6c351468b8db6) (w 0x1e36d80068d47 0x1992112c6db0449 0x1af430946658db6 0x186635e86188c27)) (q (w 0x18ca310c6bd0c41 0x1af434046338d7a 0x1a3635e868c8d03 0x1aba352c6bd0d49) (w 0x1af435d46af8d7a 0x181635e86048d77 0x19d2348c6bd0d21 0x19dc32146758cee))) (q (q (w 0x18d633b86348c87 0x1852327c6770c9d 0x19dc31146158cee 0x19be33b866e8c47) (w 0x1fa230bc6770c2d 0x6f447c436986d2 0x1af60de84d28cef 0x1b2617f83010e79)) (q (w 0xab236cc50d0f01 0xdec41546db839e 0x1b8626684cf0462 0x1e02371c2810665) (w 0x14243e046e58a12 0x7dc00646e789fe 0x1bae1e184aa8dd3 0x2052376c4510b91))))))) (q (q (q (q (q (q (w 0xbc15447e98b6a 0x23e633c833e805f 0x13342658661037e 0x13342c585c2928f) (w 0x252e1da84a89293 0xaa41c782410a95 0x217a4a6c5c70b92 0x15da4a7c1df03ca)) (q (w 0x254e29189518a9e 0x19624aac1011109 0x11a442549578372 0xec41da83669097) (w 0x5ec4a282ae92b3 0x2576063813a92b7 0x44a4afc1e3120d 0x15ea4b0c0070c52))) (q (q (w 0xc7a410c4a91042 0x8424b1c6510ce2 0x217a4b2c1390572 0x122c43449678536) (w 0x54c09280b88917 0x34092c0e50173 0x1044b0486980fa 0x4e410880cf0182)) (q (w 0x32c1ed49618276 0x1b742b14969885a 0x1a44368853a92d7 0x84c26483d892db) (w 0x304082860892df 0x25c609d8139019e 0x25ce08080c10269 0x25c402e80590c11)))) (q (q (q (w 0xa7415e497592e6 0xf724bcc10112ef 0x142c3dd497b8176 0x107c1ec47bb8a1e) (w 0x25fe23484a292fb 0x7bc1064981883e 0xf6a4c2c4c31307 0x221406089879066)) (q (w 0x1a544b0805d00b2 0x26264c083b50762 0x12a42bd841d108d 0x263625f85909317) (w 0xf6c4c7c0bb0555 0xb844ba8959083e 0x2646102812b0566 0x26442ce859f0ed5))) (q (q (w 0x1eec3bd819d1042 0x26264c4898a9327 0x26243bc85a50f51 0x17cc0ce898b1322) (w 0x1eec2b684971326 0x89433549898ef6 0x10a44a54991861a 0x117c07d895a9297)) (q (w 0x2656003861e9327 0x7524bfc42312fd 0x6fc19f49978476 0x162c4ccc4cb099a) (w 0xb8c18c865a9337 0xccc4bf89590606 0x267e22f85c8933b 0x267c396899d0f15))))) (q (q (q (q (w 0x15b424b85f31316 0x26264c487bb033a 0x262e08080bd0269 0xc544b285ff0ca9) (w 0xc0c19983110bff 0x8e44c8498b9316 0x268622f872c933b 0x26224d1c1e309e9)) (q (w 0xf8a4c4c77d0b3a 0x269e22f89a581f6 0x13c24d4c0bd0c09 0xaea4d5c4b70aa2) (w 0x148c2ba49ad8b1a 0x22403f80a2935f 0x26ce1d085749363 0x26224aac10512a9))) (q (q (w 0x10ac254498984fe 0xb9c32d8958936b 0x26de2e184a90b5e 0x26e6292842b1291) (w 0x5ec0e8838f0489 0x21a4114836d01ee 0x22c0ab8155001a 0x6240c28089011a)) (q (w 0xa6c32c4245824a 0x12fc106859103b6 0x1641ec86050992 0x25644b7841300ba) (w 0x21a629484a30952 0xd9c2bc83a1094d 0x16bc4a3496f92b2 0x74401a49478b16)))) (q (q (q (w 0x8a405d833500fa 0x5541ed83d9001a 0x6240c280890116 0x49409481a500ae) (w 0x11941dc870712c2 0x7463bb84a30952 0x26ee26684b703dd 0x88429481b9041a)) (q (w 0x19bc4b0830d00b2 0x74420f896f0c9e 0x25a439e894b0546 0x1774434895083a3) (w 0x1f444b78491083e 0x74418b897312ea 0xccc4a5830f05c6 0x26da0e8c7bd033a))) (q (q (w 0x6e42bb833304ae 0x124621589b90a4a 0x24b400680bb1265 0x97c04483db07b2) (w 0x15c12281890142 0x25840928129034a 0x11942b682050ede 0x1cd41dc86ff0946)) (q (w 0xccc18784a912d2 0x2844b985fe8143 0x124419982f7060a 0x2860e8842b033a) (w 0x196c4db842112dd 0xbdc18283b504ae 0x674199857b0aee 0x2843cc87910a4a)))))) (q (q (q (q (q (w 0x15b424b827f0bea 0xd22050c7bb1312 0x5ec1f3838d005a 0x17419f402d81f6) (w 0x1f7a0e8c21309a6 0x9162b1865b05c6 0x6e412282570665 0x1b544cc84b703a2)) (q (w 0x25bc33086630cf2 0x170c210849f0932 0x15dc1d883b5128e 0xfda122c5250af6) (w 0x9143c0425f891e 0x2841ea827f0f12 0x1242050c7bb1312 0x1e9c13f8245033a))) (q (q (w 0x26243dd80a10f3e 0x92c12685d68143 0x92c12685da848b 0x1246331869e871b) (w 0x16409c8041041d 0x124624883be8beb 0x17fe33086cb0a71 0x1e2a337c23106ea)) (q (w 0x8c42ff47998b3a 0x9244d682448f7b 0x7426948698496 0x163c10382ba925b) (w 0x14e2499c4cb09a6 0x182434149478462 0x1dc24a8c01d067e 0x16943b349618b42)))) (q (q (q (w 0xc5c1b8893292df 0x2844b784910cde 0x1952499c4690732 0x1e624bac2e90ca6) (w 0x12a4251827d1266 0x163c27a4933833a 0x92c12482c09313 0x26b625b85909333)) (q (w 0xefa4dbc33707b1 0x170a4dcc6590d4a 0x229e2988371114e 0x12a445383991371) (w 0x24241df49b985ee 0x8bc13589b89213 0x265406e49b9833a 0x28413e89b8932b))) (q (q (w 0x6d415749339266 0x24ce499887e9373 0x241a4dec04309e9 0x4ea4dfc24d0492) (w 0x13324e0c05d019e 0xe8427849c3896e 0x26f24e3c39d138b 0xdc419f49bd8082)) (q (w 0x272e25b84ca9393 0xefa496c1bf1259 0x134a4e6c36506c6 0x10fa4e7c37906fe) (w 0x221435680c1017a 0x1ef24e8c6950cca 0x2ec15749d386fe 0x6d4105813b13ab))))) (q (q (q (q (w 0x1b5443849d7833a 0x162c41586630626 0x21c64e784cd1386 0x103c23789d313ae) (w 0x9cc13589330142 0x251c32d86d293b3 0x274c189884a93b7 0x162c46549dd93b6)) (q (w 0x27764ee84cd1386 0xc4c2c589db0999 0x27741cd85db0baa 0x276425389d706e6) (w 0x9ac0ce89330142 0x16d42ec49d784e6 0xf5c4a849d98626 0x27761bf84ca93b7))) (q (q (w 0x2f433e86ab087d 0x276e1eb89db067e 0x25824efc4b71379 0x17843c249618b4a) (w 0x275e4eb879893c3 0x11bc253839b0ba9 0x374330861a93c7 0x6fc09c813b015e)) (q (w 0x170443840dd8416 0xa8c0ce89e301ba 0x10cc210842f0856 0x3762d6822f048a) (w 0x13062de84c10b21 0x1e62438c0af1329 0x28449989d701ba 0x15140ea40dd8f02)))) (q (q (q (w 0x231e02c88c683ab 0xf6a499c01b041d 0x278c18f49d78182 0x20ac328867113cb) (w 0xaba4f3c33305c6 0x1cfc3cd89e981f6 0x93c10681b50b3a 0xccc4f389eb8632)) (q (w 0x108421985bf060a 0x17d44dd49e7885e 0x192c0dc8239041a 0x192e33886730ca2) (w 0x1a4429c899b13c5 0x1b2c18684230862 0x180c32c86670cf2 0xccc171864b063e))) (q (q (w 0x7bc32786828ce7 0x273c2fa89c303a2 0x19cc0dc8239041a 0x6fc02e82128ce7) (w 0x103c4e684a69337 0xdcc23c84a69377 0x1abc4dd843f06c2 0x19ac33686b30d46)) (q (w 0x20d24f6c30d0cce 0x5843c4878b0bc2 0x27b40b4878502ce 0xc64127821100be) (w 0xccc17182a30442 0x5a615189e70ce6 0xa740808209057d 0x196433c860503a2)))))))) (q (q (q (q (q (q (q (w 0x1704182899b0c06 0x26ec4ed4673885e 0xae433d81350d3e 0x83426989cf03a2) (w 0x231c4cd81b90472 0x7444c589ec83a3 0xc5418b805f0ce6 0xa8c0b488c712ca)) (q (w 0x198a0b4c33305c6 0x17d40f7864713ca 0x8344e184cd0b16 0x192c4c881b90472) (w 0x10b4214842b05c6 0x25820e8c2a3083e 0x74412b824f120e 0x28406e81690666))) (q (q (w 0xae41eb813483a3 0x6e411c820d09a6 0x231c003866b061a 0x10ac21681d112e6) (w 0xccc171899b02d2 0x5a606e80a10546 0x4ec10980bb1371 0xf9e07d83e683a3)) (q (w 0xfda0b4c19d02d1 0x6d426945f588ca 0x30444286a08c97 0x16402f83db077e) (w 0x1a861b883d88ce7 0x170a2fac34d0be9 0x1a541ec84130992 0x8444eb8041110a)))) (q (q (q (w 0x270433981390426 0x6e44c849618732 0x84c10882e3049e 0x258433989690666) (w 0x12a425186a10732 0x21c04d46739382 0x26e23785d8810f 0xbdc18289eb0ca1)) (q (w 0xefc34f80dd0666 0x12a42518399114e 0x17c18380a102d2 0x19543138112914f) (w 0xccc17b8965049e 0x4ec05782110082 0x229c10981b90272 0xdc448448a781ba))) (q (q (w 0x93c4ce49099392 0x2586171820d09a6 0x273423c83191321 0x199c33586b30d46) (w 0xe644b081b9061a 0x262c0f7447985c6 0x93c32a84b70c92 0x19ae199820d099e)) (q (w 0x1ec1df86170d4d 0x1c31846a386ee 0x5ac059841502a2 0xabc05d81350d46) (w 0x11e4181866b036a 0x74402c805f1212 0x266c151833305c6 0x28425484a30732))))) (q (q (q (q (w 0x2ce453816901ba 0x19ca0e8c5b50bad 0x171a050c0a10546 0x37405044158a8a) (w 0x29a050c0b302d2 0xeb2059c08d078e 0x2341e3856506ae 0x117c38340dd891e)) (q (w 0x67405041698de2 0xd5e2f085c88143 0x14da050c0a10f01 0x217a1d6c6910da2) (w 0x1b640504479860a 0x6fc26740a18efa 0x9ac1398658891f 0x19ae18c83328acb))) (q (q (w 0xcca050c0a10f0d 0x27644154673862a 0x57e0af84168d47 0x157a359c4b7099d) (w 0xe7c27a48a78dba 0x78c25b850112be 0x3fc1a683f69213 0xf941c4834892c3)) (q (w 0x165c050496587c6 0x105620a82288143 0x1a424b9c1b909a5 0x19ca4c5c46f08d2) (w 0x11a434a467384d6 0x163442c499d88de 0x275e21584a29377 0x15ea4edc5990ecd)))) (q (q (q (w 0xedc25449e58a4a 0x27ae215877693cf 0xaaa4f6c289014d 0x2040bd402f805e) (w 0x150c22d85c493df 0xa2404580a693e3 0x27d607d82aa93e7 0xaa2050c0a10ef9)) (q (w 0x7562e3802f03aa 0x27de3a582cb0edd 0xcca262c4c507b1 0xa1c11449f9937e) (w 0x271c2534287851a 0x27ee0228352938f 0x14dc1a086810da1 0xf6c11c801d0a6f))) (q (q (w 0x27fe101821893fb 0x280618a81e70575 0x18144aa81e9057d 0x13c2501c6590caa) (w 0x271e4e3839b072e 0x28160548023014d 0x281e19d80cf07bd 0x113c221c44306d9)) (q (w 0x2a401180849413 0x65c4604023814e 0x60c1328094810b 0xdac23f8095830a) (w 0x282e2a8891484cb 0x32506c5eb0b89 0x14243a74a0f82a6 0x1b40a5474b8e96)))))) (q (q (q (q (q (w 0x284e033800c9423 0x253250ac5510bb5 0x11c0a541d583aa 0x4740a2494d828a) (w 0x17dc33c8340942f 0x286e03f80aa9433 0x136a50ec39f06a9 0x50250fc54103a6)) (q (w 0x32510c0eb00da 0xf8a511c123024e 0x96c1004a2587f2 0x28a622885cc944f) (w 0x28ae25b84fd0999 0xaf44bc81e712cd 0x103c1ed49678582 0xf8401883e2945b))) (q (q (w 0x28c60ce8134945f 0x1772519c46d0109 0x10044024a358ad2 0x28de11286c0900b) (w 0x17ac51cc3cf0961 0x24e04981889477 0x1b6a06dc0db02d5 0xebc256416b85aa)) (q (w 0x23d624088f4947b 0x1772049c4870125 0x172a51fc5670926 0x17a44284a4188be) (w 0x291606587e49487 0x291e0d480710281 0x29261f1838907c9 0x175a525c27d0665)))) (q (q (q (w 0xd641fb4a4d862e 0x294629e84da949f 0xaf2529c1a7095d 0xd2252ac295062e) (w 0x62252bc53d0a86 0x78c24a4a598232 0x296e077881a892b 0x8541574a5d87f6)) (q (w 0x24842e642158556 0x297e14a85909243 0x293e2408121149d 0x4d22a6c2430a99) (w 0x15c0a14a618322 0x11f420d4a6381fe 0x299e0848a5494cb 0x2aa534c27f0af1))) (q (q (w 0xf62535c3cd0102 0xfec1f14a6d8856 0x6c40a24a6f81ea 0x29ce291857a94e3) (w 0x17ac4144a758b96 0x14f42f085c494ef 0x29ee22883e094f3 0x51a53ec1ab0289)) (q (w 0x7ba0a3c0290062 0xb2c1554a7f8c92 0x2a0e16586da9503 0x2a16114832305e1) (w 0x217a543c28f0512 0x280415f8311015e 0x73c1544a898576 0xdfc20783669517))))) (q (q (q (q (w 0xc6c18e882a951b 0x13d412981ea951f 0x4c42534a9189e2 0x31406b86088263) (w 0x8f412180a69527 0xbbe177815a847b 0x60a41cc1191071 0x101c0a242ef85de)) (q (w 0xbf41808a36952b 0xfcc27685910826 0x1141f94a3787e2 0xd5254bc10d057e) (w 0x11b41f84a99872e 0x2a7634885b89537 0x1f6a40cc6631031 0xc941644a9f81fa))) (q (q (w 0x1a2436b41f183e2 0xefc35286dc9543 0xdcc2ea89e30abe 0x11b40ce84a70946) (w 0x2a9602f813a9547 0xb82553c45114dd 0x18540304aa9840a 0xee40cf88209557)) (q (w 0x11942ee4aad8502 0x11b42ea4aaf8a9e 0x1ac0a04ab18b5a 0x10142d54ab3823e) (w 0xe44121854a956b 0x18c30a8958956f 0x1c414289009573 0x2af620089309577)))) (q (q (q (w 0x164255fc3a70969 0xdcc21f4ac18b66 0x21fe236887e9587 0x2482562c39710cd) (w 0xfe4498492188aa 0x15361c8854c9263 0x241a495c4ff1255 0x13fc4ef4ac789fe)) (q (w 0x2b2e2f388289593 0x2aca48ec5e11239 0x11241b44ab385a2 0x26ae27e89aa86d3) (w 0x19ba566c4ff1385 0x10d44db45738ae6 0x2b3e2f186ec8cdf 0x1da568c1991495))) (q (q (w 0x257a03ac0750012 0xdcc35040778a02 0x2b4e21a86a092bf 0xd9a56ac1bd04a9) (w 0x21ba56bc41f0852 0x31c4d4486f896e 0x2b6622c88289353 0x5ea56dc91b0e89)) (q (w 0x2b762e68ab7956e 0xb8c05789bd10bd 0xafc10682a70496 0x2b7e0f1829510da) (w 0x78c56f822f0419 0x2b7c00882a695bf 0x14a42b04adf852a 0xa9a570c6d70caa))))))) (q (q (q (q (q (q (w 0x179451c4ae38382 0x113622685c89473 0xb64572c0f50555 0x136c1c488ae95cf) (w 0x22be29e8acb09b2 0x12ba565c10307e5 0xb9415d4ae98812 0x13ca576c2e315d7)) (q (w 0x21ae126824b10d6 0x135e01984d70691 0xdb2577c109026d 0x1f4222ac44508aa) (w 0x2542578c7770b3e 0x254609d8139015e 0x2172579c10307e1 0xfbc0818af5869e))) (q (q (w 0x1ad423b4af787e2 0x68c0ad4af98cc6 0xf620adc1890316 0x28640c5c367084a) (w 0xa7415f4afb8c12 0x224c1ec4afd8216 0x7423c4aff886a 0x158a23cc3db07b2)) (q (w 0x186c06c4b0184a6 0xb5454a4b038bee 0x2c1e11681c6960b 0x512508c0f11421) (w 0xfc208bc11701c2 0x1b943c24b098212 0x2c2e08a800c8dcb 0x12ba586c3b90f09)))) (q (q (q (w 0x4345814abf957e 0x172a587c1090216 0x115c2584b1188b2 0x94c2bc4b138792) (w 0xfe453d4b158492 0x2c5e068867694f7 0xaf415d80410221 0x11c02583f69633)) (q (w 0x16cc23885d4808f 0x2c760d681829637 0xd5258fc7eb0bad 0xce41ee4b218d1e) (w 0x11c4239882a8673 0x2c961e2836c9647 0xdcc2514b278796 0x297439b4b29894e))) (q (q (w 0x181432681ec9657 0x1dbc27f8770965b 0x2cc633286ac965f 0x9e44154ac39586) (w 0xdec29c42798922 0x6f425b886f099a 0x2cd62fb860c9667 0x2cde0e286050c81)) (q (w 0x2ce60d780710291 0x2cee32a864903d5 0x2a7259ec4730bb5 0x2a762c883db0822) (w 0x1644360846d0bb5 0x2cfe1cb885c8d83 0x2d0615f858f09e5 0x50a5a1c24302f5))))) (q (q (q (q (w 0xfda023c121008e 0x21b2090c5a106be 0x2a3c415893904a6 0xc2c17d8435084a) (w 0x17541cc85748617 0xb2c1544a8f8aae 0x2d1e0578b02968b 0x2d2623584670d29)) (q (w 0x12b25a5c24d0abd 0x2a7a5a6c38f070e 0x42415e4a9f8596 0x1a241aa4b4f852a) (w 0x78c4364b518d2a 0x2d56086885c96a7 0x4da5abc5ad0fcd 0x14b44154b5981a2))) (q (q (w 0x2d6e0f182108a5b 0x13e25aec5d30581 0x18245904b5f869a 0x2d8607581409643) (w 0xca25b1c10b07e1 0x13c1944b65831a 0x67442b405380a6 0x2d9e2fe83f28653)) (q (w 0xb025b4c451145d 0x2db64958b6b87da 0x2dbe11982390999 0x2dc617982fd0cb5) (w 0x26260f1898910b1 0x2dce17b83051055 0x207614e85fb1039 0xfca59acb3500c1)))) (q (q (q (w 0xcca5bac351021a 0x10942e14b77833a 0x2db45844b798b5e 0x119445d4b7b83c6) (w 0x2dfe06285fc96fb 0xc5c4c48b6b1175 0xc5c2ed4b6b83c6 0xc5c5ab4b8188da)) (q (w 0x2e16210890c9707 0x2e1e29485271055 0x12b2027c04f06bd 0x2e26229848307f2) (w 0x84a5c5c4ef041d 0x237a5c6c1b904e6 0x30409b4b8f8246 0xcec2674b918206))) (q (q (w 0xd444954b93837e 0x7425cbc1e5172b 0xe5c1f74b998626 0x19540f088849737) (w 0x2e7e13f857a973b 0x2e862d7840f0b85 0x2e8e1f8812d07b5 0x2e9608181070c11)) (q (w 0x14ea5d3c30f0bb9 0x543044ba986ea 0x2eae09d8103020e 0x53a5d6c03d1185) (w 0x194432342eb85d6 0x2ec61b9857a975f 0x14ac2e183730ae9 0x2ebe5d781ec9767)))))) (q (q (q (q (q (w 0x2ed618c83130cb1 0x24462a889110fcd 0xd9a5dbcac907e5 0x7641604bb9873e) (w 0x2ef60768b049777 0x240c5dfc58b09e5 0x78c57e4bc18aa2 0x2d860378b609787)) (q (w 0x279a5e2c4671055 0x43444249e7885e 0x2f262038148978f 0x2f2e127825709e5) (w 0x1e58c80070c51 0x83a314c2390af5 0x2b7e0de84b715be 0x20e2525c19f1495))) (q (q (w 0x35c4424839880e 0x2f3e1cf8578979b 0x17ec3438a9906aa 0xfc41f78103020e) (w 0x164083813697a3 0x2f56022821097a7 0xfcc5ebc355007a 0x198c1b38687174a)) (q (w 0xe841cc857897b3 0x2f765168bd917b7 0x1f7c2ed85591321 0x2f7e5e8872513b2) (w 0x24e417b85591645 0x2f643548725087a 0x2f7c5168bdb0cc2 0x9fc1ed83dd06f2)))) (q (q (q (w 0x2f860cc86e297bf 0x2d1a5f1c3031769 0xfc41f78be58086 0x257c2948b2297cf) (w 0xc642e985790aee 0x2bc1f94be98626 0x188c34480d917ae 0x84a5f5c3670d2a)) (q (w 0x2f425f6c011037e 0xf6c1ee837917ba 0x16442ac898497a3 0x193c05a85b31636) (w 0x1a1c34785fb0cc6 0x2f3a4c2c04317ae 0x26161f789851736 0x26145e7c59f0e49))) (q (q (w 0x2f441ed837907e2 0x2f7a5eec3dd0676 0x2f443928be9060a 0x1984354843d0676) (w 0xf741bc827f17b6 0x11da5efc3db145a 0x199435c8bdf0b9e 0x9fc5ee8a2d17b6)) (q (w 0x2f761ee83db06f2 0x84a5efcb5107e5 0x58c1994bef803e 0x2fc61ce83f282c7) (w 0x4343044bf387e2 0xb8c119865897eb 0x8441098605049e 0x4b409781070666))))) (q (q (q (q (w 0x2fe611981c697ef 0x28641ec4bfb841a 0x15dc1ba8a8d17fb 0x19045fd84ef1022) (w 0x2f6c1a886050c12 0x33c5fb83f107e6 0xfca5ffc27f0182 0x2e943048c0186a2)) (q (w 0xd0420783d89807 0xfca602c68306ce 0xd44603c2110072 0x2ed459e41e583ca) (w 0xd0443286811813 0x303617282a09817 0xcdc1ec8a8d0995 0xfcc1ce84130d2a))) (q (q (w 0x3040678bf707e2 0x18144428c0d0b22 0x79406080cf1806 0x17ac4284c0f896e) (w 0xcdc4ee83d89823 0x1cac2cf873e93bb 0x30562cf87b49827 0x241c495839f0ac1)) (q (w 0x1b7c4a38acd040e 0x276260bc9bf0da6 0x156c32c836708e2 0x251c5668207120e) (w 0x300c30286d3182e 0x305e5cb826b04e6 0x33c30282f70cb1 0xd040c54c198182)))) (q (q (q (w 0x1584279418b8d06 0x307620885909837 0x18143588c0d087a 0xd3c4e24c1f9806) (w 0x2716601836715ee 0x82441585331599 0x6e4486420983be 0x824610c907041a)) (q (w 0x12dc2d68591053e 0xfc41f9839d15f2 0x10944e281031722 0x2452104cb97096e) (w 0x11cc1f78c23873e 0x2ede1a88bb6984b 0x2b32613c19900c5 0x82c516839d0f7a))) (q (q (w 0x40c5c883f107e6 0xcec1ed8379182e 0xa7c2c84c2987ba 0xe7456686e10b7a) (w 0x2e441f883f30416 0x30a421289c50206 0xf6c1bc84b7172e 0x82e13583dd0676)) (q (w 0x1b864e28427183d 0x307e33286ad0879 0x4d45ed8a2d0322 0x30a6370810307e2) (w 0x2e9451686b10879 0xf741bc83f307de 0xd9421e4c2b87b6 0x30be2df8590985b))))))))) (q (q (q (q (q (q (q (q (w 0x41c2618605181a 0xcec5c881370426 0x305660a876c9863 0x30ce21e836506a9) (w 0x30aa61ac3310275 0x64434786b11866 0x4dc09d8107174a 0x30ce1ed83dd06f2)) (q (w 0xde41518b910dc1 0x12d2370c3db07ba 0x2e4648283cf035a 0x8243c485eb0dc2) (w 0xde420e856d0416 0xfac204833b07b6 0x1dfc1ea812b0b4e 0x1b865cb84b707ba))) (q (q (w 0x1e1413f82091851 0xa8c25b8b970dc2 0xf7419d83db06f2 0x30cc2f58b908413) (w 0x1dfc1ed841d0f12 0xfbc611878a8dc3 0xf3c25684650912 0x10745ec8c31120a)) (q (w 0x2416212833b06f2 0x121c5c8c08106d9 0xf3c25680ab08fe 0x9f461a86f700ae) (w 0x1cb40d3890504d2 0xf6c20e86e111fa 0x169c1f584090676 0xf743bf83d50256)))) (q (q (q (w 0x1e1413f8bd08dc3 0xcec15182090dc2 0x12dc551420987ba 0x8845b7831f0b16) (w 0x1b865bb82e3061a 0x129c482ca9907dd 0xde4370820b1692 0x17c1ed842d0856)) (q (w 0x2e9434788850276 0x181433685fb0ce2 0x67409a81070206 0x2b5a105c3dd0676) (w 0x82c13f8bd10fa6 0xf6c0ce8135174a 0x824105c3dd0676 0x41c4e242098546))) (q (q (w 0x64421381350206 0x1b861ed83dd06f2 0x1d124e2c4891471 0x306460b42098412) (w 0x303c13f827304d6 0xa8c25b8b9713ba 0x28e610480c1019e 0x18241f9805917a9)) (q (w 0x88c1864aa3974a 0xfcc1ce835497a3 0xfcc1ce8bd697ab 0x2a8c3478bf707e2) (w 0x1eb25ecc0c1019e 0x305e3da8c0f8b36 0x30a609789b9041d 0x742618c0bb07e2))))) (q (q (q (q (w 0x2ed42398c339696 0x30a261bc655186b 0x7bc6188bd50176 0x18242fd868f0c8e) (w 0x2f5613580c1019e 0x30a636b8c330ca9 0x41c02c83310271 0x19525eacbd917aa)) (q (w 0x167c3e54bd985ee 0x82451c8bd49863 0xe5c20f86948413 0x129c1f78b290946) (w 0x2b5c4af84a89473 0x221451c846b1692 0x2f560ce8107174a 0x1d124adc45912b5))) (q (q (w 0x69c4ad42098412 0x78c57e885c92b7 0xcec5d68b511867 0xf745778a2d06f2) (w 0xfc4461839d07b6 0x6e45664c398212 0xc5418b8ae10caa 0x2dec03b88850622)) (q (w 0xe745904ae1972e 0x8425bdc0c1019e 0x78402c82c1065e 0x3045708b7b118e) (w 0x230c1ce8c39019e 0x259a570c10907e2 0x2b843a24b7b862a 0xba415042098412)))) (q (q (q (w 0x84c12481ee85d3 0x17c1094ae1841e 0x1aa41ce86609877 0xde4516843d1856) (w 0x2b5a615c3db07ba 0x11ac09a8c3d974a 0x4da61fc3db0936 0x31065d2860900b2)) (q (w 0x1a1c1f9800506a9 0xd9c3318ba51882 0x3116022820e9887 0x311e083805907e6) (w 0xa740c782eb016d 0x1854304806312f2 0xcec5d683670c6a 0x1f945778a2d06f2))) (q (q (w 0x230c1ce83db07ba 0x10f20c7c10907e2 0x40c50c4c498d52 0xde4626c1071897) (w 0x2b662f58ad8989f 0x31463df87b50f96 0x1de2629cc130b3e 0x31563b78773123a)) (q (w 0xcc41094c5398a6 0x5462bc01f1382 0x316e1ee8c4f18b3 0x7ba62ec3f107b6) (w 0x2c1c0e382110442 0x15945fb4c5f95c2 0x40c083860513b2 0x314c60c8af098c3)))))) (q (q (q (q (q (w 0x83c10981df04e6 0x28e45ff8c6117f2 0x2214323864118be 0x4b409785fb0c0a) (w 0xa8c62e80cb019e 0x41c08181090412 0x13ac2c84bff87e2 0x316a60cc2e503a2)) (q (w 0x2bc262dc3db0412 0x1744324c5398a6 0x316c1f98137073a 0xf6c1ee8a2d06f2) (w 0x159262dcbff0412 0x2d2421e8bf705ee 0x17dc35488850196 0x41c06780c10c0a))) (q (q (w 0x16d460c4c5d881e 0x2c1c2b2820f0626 0x10a45fbc47717ee 0x2ffc2078c5d06c2) (w 0x18143208c5f0d6a 0x4bc06085fb0c8e 0x4240838c5b019e 0x2fda60cc2a30412)) (q (w 0x18143208c5f0d6a 0x41c09785fb0c8e 0xdc425482a30212 0xf64626836106c6) (w 0x33c5ff82091832 0x2fde62d812d0182 0x2a8c3048b07188d 0x13bc2eb4aa38c86)))) (q (q (q (w 0x1594197820f0b6a 0x84a60cc641160e 0x2c843208c1917f2 0x30a25fcc39d0c0a) (w 0x2c1c197827f0c7a 0x311c5eb822d04d6 0xe7409c8bf906a2 0x8b6551868f07e6)) (q (w 0x74427482e50b21 0x9cc2b28bb50b6a 0x2fe627685908c7b 0xccc5fd8c0d0ba2) (w 0x181459086410c7a 0x4ce11680590266 0x30455186bf08ee 0xe741518209019e))) (q (q (w 0x2ffc2078bf707e6 0xfcc1ce8ad718b6 0x3045fb8aa317fe 0xa8c1048c5b019e) (w 0xb040f08b20845b 0x8b45fdc31716d6 0xfcc1ce840f08ee 0x2fdc55186bf17fe)) (q (w 0x82462d80cf0182 0x3045518ad70546 0xa8c1048c5b019e 0x2ffc5fb83f3073a) (w 0x11dc1b18c04845b 0xfcc1ce81329833 0xe7460c80cf0182 0x30455186bf07e6))))) (q (q (q (q (w 0xe745fd4133819e 0x4cc60c8bfb87e6 0x1afc5ff83f3073a 0x33c0608bf71546) (w 0x4ce151820918b6 0x78c5ad8b07041d 0x2fde3028b210c82 0x67425483710681)) (q (w 0x30455186830266 0xa8c1048c5b019e 0x1cfa099c22d07b2 0x842104c7d118a2) (w 0x2862116c20f160e 0x4cc3a24bff86f2 0x306600a8a188267 0x4dc1ce801510c9))) (q (q (w 0x5409d4c4787e6 0xf6c61f849b189b 0x28b46234c3f87ba 0xf6c1ee837907e2) (w 0x2c7c27782c098b7 0x318e277887498bb 0x27642b282a11636 0x319e17e8b3298cb)) (q (w 0x21da634c59f0ec9 0xa5c63382fd129e 0x31ae634875498cf 0x12dc2c88c6518ce) (w 0x10f41b284111642 0x170458b4c658c0a 0x17942448ae8962f 0x2f7448a87610eca)))) (q (q (q (w 0xd9c57b81a7073e 0x109458b87550eb6 0xfac1ea85a718ca 0x107408381090256) (w 0x1ac41ed83dd06f2 0x40c1f78c410da6 0x1f125eec15d07e2 0x313a633c5a30b3e)) (q (w 0xf6c1ee83f117ba 0x2f8e5f1833297bb 0x31be4ec8c6d8aca 0x64463782ff18d5) (w 0xf6c1bc810918ca 0x1b4c35881070c0a 0xfc408183ef1882 0x2c5c3944c4187ba))) (q (q (w 0x2f741ed8c4111fa 0xf6c1ee83f1189e 0x31a25eec3dd18b2 0x344067875518c2) (w 0x4cc1f8810917ba 0x24541cf882a97bb 0x31661a7882a9883 0x11cc62184b70dc1)) (q (w 0xde45168c6b1856 0x1b8661c83dd07b6 0x1b8637082ff1855 0x2f4e5e98c4b188d) (w 0xf741bc8a2d0dc2 0x2c5c3ab46e187b6 0x4cc5ee86e107b6 0xde45168bd28dc3))))))) (q (q (q (q (q (q (w 0x2f7437083db07ba 0xa8630282a08dc3 0x11cc2d68aff06cd 0x4cc3ab4b1788e2) (w 0xf72370c6e101a2 0x1b8402e80cf18ae 0x4241058c4e8dc3 0x82e1ed83dd07e2)) (q (w 0x82e105819d1381 0x28e245ec3371179 0x82c0678885025a 0x82e1f88103020e) (w 0x2bdc1cb813115c1 0x2e942fd8ad70c8e 0x40c084833b037a 0xf741f783f1020e))) (q (q (w 0x3441ed8429083e 0x2bde60c88868263 0xf6c1ee84290262 0x40c083820b01a2) (w 0x1642fc413187e2 0x2d241b38885174a 0x304067846708d6 0x82e45e8131187e)) (q (w 0xdc445ec19d0951 0x2a8c1b38ad707b2 0x30fc06780c10416 0x1b84098846708d6) (w 0x82c0688c3e8417 0x2ee2098c6e10262 0x2ed42ec85db0822 0x2e94370c6050417)))) (q (q (q (w 0x40c1bc833b05fa 0xcb445c4aa3820e 0x4ec627801f1162 0x167c3a98aa31832) (w 0x3441ed83dd06f2 0x41c08183ef0e82 0x4cc1f881090e86 0x95c6204bb98262)) (q (w 0x309a5e9c9150fbe 0x4dc09a8bdd807a 0x309e30a8ba507e6 0xd9c239859f0ea5) (w 0xcec0c78743184e 0x28b41ed83dd06f2 0x4cc3a080d11772 0xc0421e4c2b8262))) (q (q (w 0x1aa400a88cd0322 0x11cc1b38661174a 0x4243a1859f0ea6 0xf741bc8c2b18b6) (w 0x3445dc8a2d07b6 0x1aa609981310e82 0x40c0838c2b15ed 0xde43548c3f07e2)) (q (w 0x1d0406883db07ba 0x157a099c1330262 0x1a3436e8565130a 0x2d42c884b706aa) (w 0x2c6c40a83190bfa 0xfbc02189d90bb2 0xfc4099841106ca 0x31ba354c33b06f2))))) (q (q (q (q (w 0x1984624869102ca 0x26162d18782902b 0x7bc57bc1b90419 0x2764326820b0aca) (w 0x26164c287668417 0xe7c1a78b3d062e 0x20561f78379102a 0x1a2405a89ad06a9)) (q (w 0xe7c1b386950c12 0x205402189150b5a 0xfbc1ed83790d52 0x1aa61ee833b07e2) (w 0x1c8c40ac5e310a1 0x26b638c87250e16 0x30325dcc80b0f15 0x12dc2c880b50c0a))) (q (q (w 0x88c110830c981b 0x18413e820d03de 0x193c30a84c315c2 0x1a1c34785910cd2) (w 0x30345908355016a 0x30361f786698086 0x159410681b90619 0x12dc0f185910536)) (q (w 0x42c3028b210cda 0x10941f78043181a 0x4cc1b28411084e 0x1c42336c33b07e2) (w 0x17945744c0d8b3e 0x30e609987129857 0x1d9c620c59f0f15 0x31262f587ca9887)))) (q (q (q (w 0x1e2c625c59b0f05 0x1d9a62bc34f189f 0x315c1b34c618b3e 0xde4621810b0c12) (w 0xcec1f883ef0086 0xf741ed86a90cda 0xd5427485908cdb 0x1aa61b284111636)) (q (w 0x31bc62f819500c1 0x1aa4432843d069e 0x1a1432186150d56 0x1a0c340867d0c8a) (w 0x28641a080b50cf2 0x315e1f7804306f2 0xde462b810b1431 0x315e1f883ef0086))) (q (q (w 0x2d4223ec47d06d9 0x219400a801f1716 0x2e2e2128915073e 0x3b4632c2cd0555) (w 0x7bc3548c5898d3 0x194432386550ca6 0x2dac50e85da98b3 0x15943468c59062e)) (q (w 0x83c12489d904e6 0xc00a801f0426 0xfbc021837918ae 0x10c1bc8b8b07e2) (w 0x310a50ec3f107de 0xde40218a190216 0x315e2cf876c9717 0x43a629c42718a5)))))) (q (q (q (q (q (w 0x2b843268c598c0e 0x10c6298819069e 0x1a6a40cc21304fe 0x10441aa85910d1a) (w 0x78c6274c5386ca 0x5400f820f1032 0xde41f88b8b0006 0x30ba40cca1d07de)) (q (w 0xd3c05a86790972 0xde44328a190682 0xbdc4154b8b8086 0xbdc3284c2f884a) (w 0xd3c570864718df 0x83c1248273185e 0xde400a801f0426 0x10940218b8b18e3))) (q (q (w 0x78c4318a189717 0x42c62788639832 0xde450e88191716 0xfbc02183db07ba) (w 0x19b6099866d07e2 0x1a0c322864318bd 0x1b82322c3410cf2 0xcbc59e46e18c12)) (q (w 0x20ac1cb839f094e 0x20aa40cc9d904d6 0x195250ec34f03be 0x2cf418c8a7f94fe) (w 0x84450e8b51073e 0x2e2e4ec8b8d1032 0xae432c81b9041d 0xe7c59e831d0636)))) (q (q (q (w 0x42c304860515ae 0xfc41f780431716 0x9cc40c4b8b883e 0x30845b78a1c9033) (w 0x82a5b7c41f096e 0xc6403086150c26 0xe7c2538b3d033e 0x20645b78b51072e)) (q (w 0xfc41f7804313b2 0x1952105cb8b083e 0xc6c15c8af795ee 0x129c59e8097063a) (w 0x221456b8397073e 0x82c0858b350c12 0xfc41f780431716 0x1de204bc33b06f2))) (q (q (w 0xd5c105c73f18d2 0x2e2e2cf877296df 0x2dbe578820b16de 0x19a4610c2e70b71) (w 0x29a45b746698d22 0x19a63348397073e 0x19645b7c2e70b21 0x84c0ed82b70986)) (q (w 0x2cd45c683310422 0x22143028a39033e 0xde420e86690216 0x107c1f883ef0086) (w 0x25c19d842d0856 0x25e0998c390eae 0x21943168003021d 0xae459e466995ae))))) (q (q (q (q (w 0x2d4400f839f041e 0x42c4318c191432 0xde43344c5f8086 0x2aac3414669883e) (w 0x2fba322c3410c8a 0x129c0cf8645002a 0x206433487d3072e 0xde420f8c5f0086)) (q (w 0x82a322c3f107de 0x29a45788c550b3e 0x10c3348397073e 0x1e2240cc42d0856) (w 0x2aae3c5878506ae 0x2d441cb839f14d2 0x107440c810b10c6 0x10ac20f804306f2))) (q (q (w 0x25c38986450eae 0x19b41f883ef0266 0x192a04bc3db07ba 0x19162e682af0a46) (w 0x34c213843710b9 0x192e0088932884f 0x19b6008801b0425 0x9fc139888f1695)) (q (w 0x94c2138be70cda 0xc5c2ed88bb073e 0xfbc02180af16d6 0x159240cc9d907e2) (w 0x2bc336885d98b2 0x2064431c5fd0086 0x25c057813313b2 0x24ce1f883ef0086)))) (q (q (q (w 0x2fbe044806700a9 0x31663b688150e55 0x16ec4d6820b0b3e 0x31ce606872498bf) (w 0x10d4633834f185d 0x9cc62f8af10ece 0xfbc5f3866d04d6 0x317c06985fc98bf)) (q (w 0xfc41f78043015e 0x31442f5864498bf 0x19163da873f0f96 0x1bc439c81ab1389) (w 0xd5c3d74c518e66 0x1916322880b18cf 0x1bbc38f81b31389 0x31d638c87250e16))) (q (q (w 0x6c43c289c50ded 0x31d43c58c510efe 0x2f9c336827d04fe 0xc9c49249c5883a) (w 0x24cc0b389c498a3 0x1c92499c0970266 0xd5c38f4c758416 0x31e602185fc98ef)) (q (w 0x9b432a4c7b87de 0x84c19588b884db 0x31f600a801f054e 0x2dfa63fc0830019) (w 0x31f43704b7f81ae 0x31f61ee82fd06f2 0x2214640c2fd0ca9 0x2bc02188629907)))))))) (q (q (q (q (q (q (q (w 0x74590486393b2 0x176c1ec839f190b 0x218c18b8b6b1032 0x10c0998097015e) (w 0xd9a40cc3f107de 0x176c2ec839f0b66 0x16cc1cf8c1e90c7 0xd02643c5d90bb6)) (q (w 0x321c5da8c898d02 0x6f450c4c8b85fe 0xfbc021810b04aa 0xf6c1ee837907e2) (w 0x21ec0ed8c82991b 0xfc41f7804313b2 0x320e40c80c501ae 0x323e33b82390a71))) (q (q (w 0x323612a81bb1919 0xa9c14c8c7b07e1 0x31ee1ee81bd0676 0xf741bc8c8b07dd) (w 0xbec5e94c8b87b6 0x6f40db8c8b084a 0xf741bc83ef0376 0xa6463e42fb87b6)) (q (w 0x10c17d8bd3854e 0xbee1ed83f107de 0xbec63ec04316fd 0x323217dc3f107de) (w 0x4cc40c82fb1906 0x320e044805485f7 0x1754174839f0d21 0x2192174c58d1172)))) (q (q (q (w 0x107c5a845d58fa6 0xe7c6054c8b8852 0x6ec0db85d51916 0xf741f883ef0086) (w 0xf6c63d8429083e 0xfbc02183db17a6 0xfbc0218b7f07e2 0xe7c59045d587e2)) (q (w 0x35c18b8b530bb6 0x20642ea810b191a 0xfc41f780430266 0x202c3d742fb85f6) (w 0x1dbc2cf87be8bab 0x10c0dd85fc9033 0x5442e821297a7 0x2f4c153829718f2))) (q (q (w 0xfbc1ee885d8086 0x17543e54bd387e2 0x14f462984e90aee 0x107440c84df0a46) (w 0x1e242088591066a 0x9ac18081bd036a 0x1ab433f83408bab 0xd02605c379087a)) (q (w 0x1754629c6550cfa 0xbfc17983011816 0x17560db81bd06f2 0xa9a63cc6910d35) (w 0x2f4c00182990baa 0xfbc02183db07ba 0xbec099809707e2 0x10d421286948bab))))) (q (q (q (q (w 0x9b613a826c97a7 0x9d63bf84590e59 0x9b41248b35041d 0x30b2136c8850caa) (w 0x9b41064c2d86c2 0x4cc63e494f929e 0x31ee1f883ef0baa 0x10c646c0af0bf9)) (q (w 0x1d5a648c3f107de 0x324400e83d918be 0x31ec2ea82fb0266 0x8340ed86548bab) (w 0xf6c5ff83dc98bf 0x2a260f18a8897ff 0x2ff61b08c2d17f9 0x31ee20882e70d85))) (q (q (w 0x6ee06b81bb04a9 0x32460dd8ad517fd 0xbf4179856518bd 0x18243588bfc9927) (w 0xa540db8a8897fb 0x6de06a8bfd1642 0x8341178aed04d9 0x2ff459081e3036e)) (q (w 0x6f464941b781aa 0xc044428605036e 0x42c09981bb1922 0x166c3db41b7821a) (w 0xbb42c84a898f7e 0x8cc32a42ed8576 0xae418a8311041a 0x434085888502c6)))) (q (q (q (w 0x28625fec3f117ce 0x24cc5fb83d906c2 0x434085827d166a 0xfbc0db809717fa) (w 0x24ce09985d507e2 0x57e21c85af02bd 0xae418a831115ed 0x2f9c499888502c6)) (q (w 0x4341f781b7012e 0x4cc2ea83f10216 0x181417a85649267 0xfbc0db809717ce) (w 0x17541f8810b021a 0x2712499c9330266 0x741ec80d30266 0xfbc0db80971266))) (q (q (w 0x6de2ea82fb07e2 0xbcc19684b90d81 0xd0425386790cfe 0xa643e98397073e) (w 0x10c42e86690006 0x10a420f83f107de 0x42c64845d587ae 0xfbc1f885d50086)) (q (w 0xa9464945d587ae 0x181444285fd0cd3 0xfbc02180af01ae 0x17562ea83dd07e2) (w 0x35c50c83710941 0x17541ed83d9015e 0x6dc1f883ef0086 0xdc40c545d58266)))))) (q (q (q (q (q (w 0x128406b8a93072e 0x175421583db07b2 0x6dc1f883ef0086 0x84c13f8aaa8317) (w 0x4cc5f380110036 0x10b4215841d05f6 0xbee0c58097036e 0x128c00e819717cd)) (q (w 0x19fe09985d587b2 0xf641f7801d17c9 0xbec33f46c187e2 0x62e0db818b012e) (w 0x21d454c8b15191d 0x1964136868f0da6 0xa5c3048605129e 0x10ac19d82390532))) (q (q (w 0xf7433b82a70852 0x17f217dc1bd07b6 0x10c30288851926 0x35c06283f107de) (w 0xfbc1f8804305f6 0x62c09981b7037a 0xe5c19884a685f7 0x2fb4496827f0f7a)) (q (w 0x107c214842d17ce 0x25c0c581b70266 0x6da42ec3ef05f6 0xbec04b885d0cfe) (w 0xcec0af8b3e8cff 0x19bc1ec86c10942 0xfbc021867f0856 0x6dc09983f1015e)))) (q (q (q (w 0x25e17d80970316 0x1eba0afc8291715 0x1dba0c5c5e30bc2 0x17845c541b78b3e) (w 0xdb20dbc1b702be 0x1abc61642fb811a 0x17fc17f86d108d6 0x28b417e89cf0a72)) (q (w 0x14e60de83db0cee 0x1dc22ffc03d1889 0xe4107467f8b36 0x17fe2ff83f30082) (w 0x199435682ff0879 0xf6c1ee83790ccb 0x1e0413a882890bb 0x24ce06a877f0bd6))) (q (q (w 0x6ac51d88290dfd 0x24cc42e46ff8bd6 0x25c236847108e6 0x21763c487851886) (w 0x18241b389cf136d 0x14e42ff80d7018a 0x11c4239885d037a 0x1f2a29cc0971886)) (q (w 0x57e3e487b902be 0x1992366c8850d99 0xde44b6857b0932 0xf6c1ee8a2d05fa) (w 0x15ea332c27f17b6 0x21941b8885d86f6 0x307c1bf8bb09267 0xd9a4dbcbdb081e))))) (q (q (q (q (w 0x17fa42ec95910ba 0x21744e2ca93054a 0x119c332827f17b6 0xf644e28ad69533) (w 0x199413f8bdb1532 0xdec17e896c9533 0x2aae13f8bdb0af6 0x2aac1b889c506cd)) (q (w 0x26dc62183d908e2 0x2f6c33280d51532 0x199629c809704fe 0xcec54682990c11) (w 0xf6c1ee8677054e 0xe745b349c5837a 0xa9c4e2833b0532 0x253a4e2c1bd07ba))) (q (q (w 0x104c2c88529052e 0x2c841b384b7159a 0xcdc2fe83f3073a 0x271454980c501ae) (w 0x10f214bc1bd0bfe 0xf644e7840f1692 0x2a4c44286b1052e 0x271406a80d7018a)) (q (w 0x14e433281bd0bfe 0x2da14bc0970266 0x5845ff85398216 0xf6c14a8a970376) (w 0x253e23588648ccb 0x28b41bc86651816 0x19960dd83db07ba 0x31444286050cd1)))) (q (q (q (w 0x6ec14a8a970cca 0x324a332c297012e 0x9540628605110a 0x6ec54b8665037a) (w 0x164214bc297052a 0xc0414b46658826 0xe7408783f2852f 0x27160f184f68cd3)) (q (w 0x2be254ccae90e31 0x20a40af4aab86f2 0x62c62487b482bf 0x2bc440c8a6902be) (w 0x107455583990742 0x9f40ca8be282bf 0x13bc5da81d09033 0x83c1f982730aca))) (q (q (w 0x540878ae10426 0x21943268003003e 0x11cc34886630c4a 0x25c516813302be) (w 0x57e1ed83dd06f2 0x8b41a086810c81 0xe741f980390082 0x44328aab8002)) (q (w 0x28b41bc815f15ef 0xa5c04b83db07ba 0x2cfe13f882082bf 0x31ac5b3cc75036e) (w 0x107421684990936 0x57c2368af107b6 0x57e14b80970266 0x24ca5d8c437136d))))))) (q (q (q (q (q (q (w 0x59c4db49338cda 0x2f9613f893307b2 0x1e125f3c01d10c9 0x30c30288190dfe) (w 0xab40da85ff0e5a 0x1c4c05d82cd18d2 0x18f410946ff803a 0x20641f9806106aa)) (q (w 0x18142fe860d0d0e 0x6d42ff85f70bf6 0xb3439682ad0186 0x116438984730176) (w 0x1dfc00e84650dfe 0x17ac3c2463d8ece 0x1db42f587728dff 0x109e061842697ef))) (q (q (w 0xab40da85ff0e5a 0x2ff605d82cd18d2 0x2ff438d8a770e3d 0x1eba5fec3d9083a) (w 0x10745fe87ab1052 0x109a5fec76707b2 0xab439981b50bfe 0x1bfc38c82cd18d2)) (q (w 0xf645fe8bf70176 0x1d5c62184730c7a 0x310c239847117ca 0xa5c04b81330f12) (w 0x11b4635463d82be 0x24ce13f89328dff 0x12a40cb859f18e9 0x11b42358be706e2)))) (q (q (q (w 0x31525f2c3d708ce 0x11b42358be51266 0x126c5b3493388ce 0xf6420e842d0932) (w 0x2bc437f846d1266 0x4cc0af863d08da 0xcca0afc297012e 0x17442c8416582ca)) (q (w 0x1bfe2cd87c08c7b 0x24ce0c58a891052 0x14f4544c51109b1 0x24cc3df87c50f96) (w 0x2d9c13f8bda96cf 0x2be41ce83a1138a 0x25de085897696cf 0x9cc13f8c350ac9))) (q (q (w 0x182400f80150426 0x2bdc34883670dba 0xc5c5b5897708e6 0x25da5b3c33516ce) (w 0xfca31ec29d0c7a 0x541078355056e 0x18f42c88609003e 0x83a5f2c4730d36)) (q (w 0x2bf4304801f002a 0x10745168b6697fb 0x1e241ed83dd06f2 0x19b40b18b0296cf) (w 0xf41164c0b84fe 0xfca622c1e1186b 0x17ec08681e1186a 0xa5c3ab4c358c76))))) (q (q (q (q (w 0x31560f183549893 0x19e46228bfd0d0a 0xd8c60283410c86 0x43450c4c45803a) (w 0xd8c62283f3015e 0x311600e8297012e 0x42c57e8c5507e5 0x1ae461a868b000a)) (q (w 0x25c62284770d6a 0x2862622c01d052e 0xe7455583f3015e 0x2d9c00e8c4506c2) (w 0x311604b829702be 0x103c13f8bb115f1 0x163c18a8c1a9763 0x306e0f182bf0582))) (q (q (w 0x24cc57c84370411 0x1ae43638bb11836 0x10741ce83ed08ee 0x34c3224209881e) (w 0x11dc5d886b5186a 0x2bc207841d0176 0x2d9c1ec820907e6 0x29a4499878a8c8b)) (q (w 0x19141cc83a1138a 0x31141ec841d0412 0x312404b829702be 0xc5c4bb8bfa8413) (w 0x9ac1398c368c8b 0x302c442860502c6 0x1b54322810d161e 0xc5c4bb801d186a)))) (q (q (q (w 0x9cc328493396d6 0x157c58186d50cda 0x7840ed8c0b084e 0xaf41608b1f0536) (w 0x16d44c84bb1862e 0xadc61486930b22 0x19b4107826b04e6 0x59c58780110036)) (q (w 0xf645d8810d1816 0xc5c4bb8b6b1266 0x1e225b3cb6708e6 0xa5c0af8b670412) (w 0x1642104c133012e 0x16ec1044b678536 0xa6c1764209840a 0x2bf432580d885db))) (q (q (w 0xd9c1b884a897f7 0x745818609032e 0x12a41978bd69817 0x2bdc1f982c106e2) (w 0x1a1c605810d03c2 0x57c0988297186a 0x25c233846b0b76 0x741eb8209040a)) (q (w 0x1a6436285909837 0x1a6434383548d33 0x2c44bb83f30622 0x57c60d80050216) (w 0x119c236846b0b76 0x1a6610280970412 0x1642362c29b16dd 0x15942dc8333056a)))))) (q (q (q (q (w 0x1a6c5fd8b6f8d8a 0x10a456b86910c46 0x1a641ec842d0936 0x119c2358131052e) (w 0x16ec0af820908da 0x2ff234cc205012e 0x1a4457b869b16de 0xf7424d842915ae)) (q (w 0x57c14b869907b6 0x119c236846b0b76 0x1a661048205012e 0xf6425483711431) (w 0x192c581842d032e 0x10a45fe836696df 0x2dd45b783db07ba 0x119c34c81e315fa))) (q (q (w 0x16ec0af820908d6 0x8140988297012e 0x1a6611989828413 0x260e30f863f038d) (w 0x195a11ac235038d 0x18fc25c859105ca 0x104c5d082350c72 0x1400e815f17ce)) (q (w 0x25c14b8aab0bfe 0x12e42c842e5840a 0x2bec1a080b10cf2 0x57c04b8be70826) (w 0x12e6172801d040a 0xb9425c8c8d17e1 0x814098801d012e 0x10401c822c85cb)))) (q (q (q (w 0x2c1c5eb84b987e6 0xd541f946578bfe 0x1a2c32b8c8d0cf3 0x11dc35a86b90c76) (w 0xd841b1837b10f2 0xa5c04b813105ca 0x741eb820502be 0x18fc1ce84b882bf)) (q (w 0x36430d861f0cc2 0x2d42172c0050002 0x32341f984b9873a 0x198c30386688caf) (w 0x6c57086470c9a 0xb9432b80030022 0x175c13b8b4a8caf 0xa6c15a866d1646))) (q (w 0x1b7431e85911606 0x1a4434981e103b6 0x10d45e9862317f6 0xa5c58b85ad0872) (w 0x81404b840f0262 0x4ef 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,212944427136656475319624056836),(17,515044718053547161499015979150),(18,101167217582213),(19,990894733097410708),(22,8412706206639713419421),(23,12349513861),(35,67103352950413652806238343),(39,126457663250575),(41,76774980796214072717869191),(58,92369178460297),(59,495452590638030889),(66,53332622876701),(67,5476443726140886613743508215889926),(73,8301967182757513920662),(74,67102983767830900373586054),(75,50779349004306307181355049),(77,572024229395554366),(80,8412530502476195242009),(89,8892262985418631422092),(92,118208037290131),(109,375687020906518752339406540726118157221892),(110,1085494518219399313),(139,65289927187903518518485139),(144,8191327264457878585478),(146,118209647976595),(152,50779349004302458756079641),(153,6198651001501764984857),(163,7969880750134456926341),(173,549711270910478341008260219022),(175,164713947622732816820378305850189671637013),(177,34088081924117),(178,51131451834397),(180,8154420226473410658320),(181,1031423831812808852),(197,1157565308946219104),(199,30528587061574419704127508),(219,9408979009251392127030),(221,382836208453361669),(232,69826370846779),(234,9445872501801690243240),(242,3837386685925183266823),(248,828762948495548566),(260,76469022671120475678744617),(261,9371761225098101964828),(266,128105252724884),(274,220455974060076),(278,722988418703555085364703068164),(282,10773389486384832880644),(286,8744693534779314937998),(290,69827176046639),(296,30239925592079),(298,30240126828564),(303,972895730905170070),(305,8191183131675536392342),(306,68010157747887788702957702),(310,17281140446292341691412265411371122692),(314,139103052759068),(315,11602063207602897699920910255761478135278748377109),(316,277325772619590373231051546670),(323,132503634845865),(331,50779349004302458756177961),(336,17531416866987303042596868),(344,828761848245624985),(370,1159774879056768860979985685966444031096561671),(372,2576098779594782961546606078746642),(373,1270064577169817627),(374,53880029634598),(375,549711270947254737214635131022),(376,12752216221),(381,119860458823823),(389,38388006877664403509403701),(404,572010482681380889),(412,46734411726853),(427,140204713058524),(435,224306412503116),(436,9445872508950864920789),(454,69825296998447),(470,33853944789827131569438764),(488,4868332964280174423327107244474504),(499,990909029164687517),(522,1153060609002520750),(524,9371954918370892693659),(531,3431477246561202905094),(545,1013431426489106636),(550,140754468692125),(554,139103322218702),(572,37782326446704581517918214),(574,1148541615004565708),(581,139102919516317),(583,3837377684774584655877),(584,4132476041012858945552),(586,4685936918815998140457),(594,1004356049392238624),(604,3763563682484472832006),(608,4612176966318350024741),(610,490950090522591317),(619,128106796458149),(662,309519165997544756920166334510),(667,33853944789819434383802372),(668,3209981194294503047187),(678,138554573168781),(690,222105241526313),(696,4169464113549619372064),(697,4575283472122811891761),(732,14905536733288342437946),(746,240188780772717486578908463125),(762,972895727079120967),(763,213856219611140),(764,53327991848968),(765,216055242866692),(766,1992356458997280194564),(767,468422192754098183),(768,1139538264442904740),(769,213858904293420),(770,222652312633348),(771,3318039),(772,224851335888900),(773,99516339626118),(776,3252489),(777,3318025),(778,3350793),(779,3350797),(780,3318031),(782,3252501),(784,3318037),(785,3350805),(787,3252503),(788,508963937866612781),(789,91813382119474),(790,3350807),(791,3186971),(793,3318043),(794,3350811),(797,3219749),(799,3285285),(801,3350821),(802,314468205555069787594637361156),(804,3252519),(805,468396903785209861),(807,3350823),(808,216057927548972),(809,14646976032994075500562),(810,217707194990636),(811,9500898116784727206561789862697369946470985433109),(812,222105241501740),(813,224854020571180),(816,213861052039244),(817,216060075294796),(818,53882445848626),(821,69822209974304),(822,468400752277233669),(823,68726255427661),(825,30239724216352),(826,3350847),(827,3984965149811403989012),(828,12027736551054609924102),(829,3219781),(830,3252549),(831,140199947190326),(832,3318085),(834,3187015),(836,3252551),(838,3318087),(840,222657145061452),(841,218259904036963),(842,217709342736460),(843,224307217989731),(844,5963285945831363328468749383966726),(845,222108194734179),(848,50583239794765),(849,38386863166017186210103340),(850,3318097),(852,807175292440344976820114178054),(855,3318109),(857,468430992873914404),(861,3318111),(862,3984965149812410720297),(864,232760535889618931535023636501),(865,15053110685878018850874),(866,6577152055),(867,3285359),(868,16912711733),(870,200662080077828),(871,3285357),(876,125352446599209),(877,1031425481885687956),(880,2576098780501477326252078119567364),(881,62126567981073),(882,131956697145449),(883,1080990362527146085),(884,824251651749724292),(885,77380144799411771899838671),(886,140754468741333),(895,140203839586406),(931,9371909852130196578344),(933,8855464068462723014696),(940,689132662241525788),(972,1761406),(989,1117018059497611305),(990,37480832969667857997201457),(1001,56631359103055),(1002,8855473083358559150134),(1003,84122438606985),(1004,828761848849604741),(1005,828761848581095557),(1006,828761848581169285),(1007,69827377741886),(1008,382835107532316694),(1009,13221142548),(1010,391843406298685460),(1011,572024230469492798),(1012,69825297080375),(1013,67624126308374),(1014,15101321420),(1015,34088551882774),(1016,99516071190662),(1017,84122774159492),(1018,10268893316),(1019,707149264271319181),(1020,8302007711854148894856),(1021,495453140528439366),(1022,119307280253012),(1023,119305065365528),(1024,119307280253024),(1025,119305065463832),(1026,1013430876733087897),(1027,2039934),(1028,192970331111500),(1029,140204712927452),(1030,140200551858348),(1031,119307280056404),(1032,4464621033075656753200),(1033,119307280056406),(1034,140204712927389),(1035,8412724170455587283040),(1036,1819524071197745169),(1037,1139529467276009620),(1038,25993934493259411985842180),(1039,16980344941),(1040,76468727523213646588411936),(1041,141304224751742),(1042,117108257234996),(1043,84122639433780),(1044,1153060609002873052),(1045,3320765255823988736044),(1046,2039894),(1047,983126),(1048,117110337872019),(1049,17181941853),(1050,77380586651968696953765900),(1051,7010591510957722353799),(1052,5030592243528567591521250893168775),(1053,121510330744989),(1054,833250047327371304),(1055,105015844151461),(1056,1153060609002676381),(1057,8855464059666629992472),(1058,9297843613625530097688),(1059,140754468700269),(1060,1013428677844189334),(1061,69825498669118),(1062,77380587521269540660576461),(1063,139103053660317),(1064,140754468741277),(1065,959350843269759108),(1066,572019278774345760),(1067,69822679744544),(1068,69822679760934),(1069,86321931657350),(1070,1010193228048634083570570797104),(1071,2140029502323630850052),(1072,906210496653181138927253831743),(1073,15053115172981817532478),(1074,3689754181594427990020),(1075,69825498636358),(1076,69822679752751),(1077,3837386668333064380454),(1078,34088551882790),(1079,3837386693623106936873),(1080,25389360799404313821626372),(1081,101167217746067),(1082,3837377660034230853670),(1083,508962286787174438),(1084,69827377856604),(1085,69822679785510),(1086,53332018634781),(1087,572010485164728345),(1088,508960090515308561),(1089,810733700538114069),(1090,218254266122244),(1091,53327991832584),(1092,8191210155471317213334),(1093,131956697178221),(1094,184665178586136593),(1095,201764276387884),(1096,136901614182452),(1097,563017029805252677),(1098,127005875298344),(1099,98961750958101),(1100,382836208453320729),(1101,95669055627419),(1102,125350030385157),(1103,125906430894253),(1104,130306356584580),(1105,68726725247027),(1106,68725986992148),(1107,14905473675745324285998),(1108,68726725247067),(1109,122060556427421),(1110,140202498285725),(1111,9335174030110970650836),(1112,382835108740366361),(1113,141304224751728),(1114,1475820599486753849348),(1115,8117288054694178070661),(1116,69825297104947),(1117,572008833883758630),(1118,53332488618009),(1119,53332018438164),(1120,436900846605959197),(1121,47833453879321),(1122,13221199957),(1123,247720521641435143),(1124,113263389155483),(1125,38387896282777701094899756),(1126,238708374114467845),(1127,117656267792479),(1128,139103053717710),(1129,990879889489035411),(1130,62870636653085369849487502),(1131,8560118009300698333224),(1132,72845455256526777146785932),(1133,139644487065687),(1134,86321730322579),(1135,117108525678739),(1136,136901614051380),(1137,7674552683927042113669),(1138,990912325283455124),(1139,563017031214735452),(1140,33854018585804027250196524),(1141,68725987065885),(1142,4649007398023202455628),(1143,6235706647277745545350),(1144,69827377741879),(1145,572025878663061559),(1146,68010194893611054185111712),(1147,1067415241476603952),(1148,1747442840008957956),(1149,6715317451105014849557),(1150,68725181227028),(1151,68725181227033),(1152,7674638264415596716168),(1153,572024230469492830),(1154,12027736554903505084422),(1155,495453140528439334),(1156,463926292258414633),(1157,101167217672229),(1158,38387490413869084560539692),(1159,572019281996062758),(1160,4685981958661636407358),(1161,17181941869),(1162,69827377872990),(1163,9445746394417134698656),(1164,7969822190145161576581),(1165,126451958226985),(1166,140204713058533),(1167,968391031027835033),(1168,9445872500154570481824),(1169,1080989263015518249),(1170,8191210148874247389329),(1171,4685981960860727042096),(1172,8117310574342186369157),(1173,544992186539229222),(1174,3984965149810598518789),(1175,6494006103054195196039),(1176,1139534415213011092),(1177,172880724388258138615055789741003885445141),(1178,68725181423645),(1179,972894627433619589),(1180,69827377872958),(1181,100066028134454),(1182,138553901416550),(1183,1278077),(1184,2064540),(1185,131949516365865),(1186,125355601207437),(1187,13429788193594314162225),(1188,4612172464368527310884),(1189,508960089911697440),(1190,7969822190145161560199),(1191,247617327813488455542446268420),(1192,25390246427772384673071110),(1193,1076490610653593648),(1194,1787959290313760772),(1195,14905424107008606674981),(1196,1837530776884428881),(1197,76472970819332340091953300),(1198,144131132672245765),(1199,5704917069),(1200,999917878961037335),(1201,4648863265240792809516),(1202,1026939476591673476),(1203,255034388472332383618454306820),(1204,53332018438169),(1205,14905536726140107472942),(1206,37480722248671019093557292),(1207,1761334),(1208,15089819488501457166344),(1209,3984965149812410654761),(1210,19042574141505591390339090),(1211,47832917008403),(1212,34088551653395),(1213,9999917124),(1214,53332421550148),(1215,572010485097168925),(1216,572010485097603104),(1217,10219946605388084060164),(1218,835638),(1219,140754467594260),(1220,4685941425713019543593),(1221,1824027674583752780),(1222,549499084701474866),(1223,12349513749),(1224,4575053767648745979932),(1225,76472970765289144563531933),(1226,25389360799403214108672004),(1227,1026918033095172228),(1228,30239858483222),(1229,3837377657284981891077),(1230,1783495277937418316),(1231,140754468642973),(1232,139103053717532),(1233,3837386691973973729321),(1234,990910679572979869),(1235,1139529467276206237),(1236,1823973793681547270),(1237,572019281996062790),(1238,5608377720136915976216),(1239,1067415241476603984),(1240,53199119357155448965890183),(1241,4169450606599095320655),(1242,563003285440167968),(1243,307043285734533586578026397724),(1244,12147916837),(1245,69827243204646),(1246,468430992672219143),(1247,468430992873758767),(1248,382828510462550021),(1249,486445941273698340),(1250,4058752127206894788649),(1251,3837386691975785865248),(1252,1459212464192790532),(1253,486445941273698372),(1254,1513271053555212304),(1255,468429892825489444),(1256,2515249074903823188992562502352900),(1257,37480832969669508069965873),(1258,12148047893),(1259,563003286044188704),(1260,8523595835),(1261,2039862),(1262,468429893161099341),(1263,468430992873545735),(1264,141304359002224),(1265,572024229395554336),(1266,4612194982366664065072),(1267,563003284902903825),(1268,117110136406173),(1269,9297978721614351212598),(1270,72845455265533976401526924),(1271,8117490718327281189009),(1272,1153060609002741965),(1273,8892267488468502978700),(1274,117110337872029),(1275,8412548563055132721192),(1276,3837386693622704234528),(1277,1468220762757849127),(1278,33853944789828231550828613),(1279,4706088535477877643381044008779910),(1280,56628540227631),(1281,2089231806845254059076751080964100),(1282,7674638256168252850309),(1283,454914145603756037),(1284,123709890928846),(1285,572025879736934494),(1286,1139543212715417820),(1287,86322065752196),(1288,65288783476248604302254213),(1289,689131017068421252),(1290,572019281996005438),(1291,7969961814928219381908),(1292,3689691126247949647876),(1293,62870636653085369849487496),(1294,2089311044680134223620899460161575),(1295,1085495068914524333),(1296,55616491367525793297211525),(1297,12282159236),(1298,1013430876867567764),(1299,1035925232349929606),(1300,1153060608667295957),(1301,508966138433806372),(1302,52232909922324),(1303,120960776315013),(1304,53327991848980),(1305,572010484829167645),(1306,9445881516150320775343),(1307,2555838652004479899402988868132886),(1308,14610258207224705490976),(1309,76473450434700800018350225),(1310,8302034753247350358097),(1311,1153061708514320574),(1312,139104060350621),(1313,139104932864157),(1314,3210116305032505958425),(1315,6789163011584847675537),(1316,118761551667348),(1317,53330475032593),(1318,69827176546359),(1319,8302007728900203028615),(1320,1139543212447015076),(1321,9445746397716005191837),(1322,69822679785494),(1323,1139543212782297220),(1324,8191210140627440353415),(1325,1139529467276009625),(1326,1139528917520195737),(1327,67076786413621),(1328,15944596504596),(1329,7969714099905477402633),(1330,1148541614803345562),(1331,572004985123282969),(1332,508967238012370985),(1333,72845344589573134576918664),(1334,68725986992196),(1335,990910129817165977),(1336,68010047175511386971357332),(1337,1067415241073754160),(1338,9335043355344441573424),(1339,1139543212245655772),(1340,1148557009375502556),(1341,1139534415213011140),(1342,8302007711854148894868),(1343,30829748465705265861550086),(1344,100617462030484),(1345,1031424932129874068),(1346,140199410892957),(1347,1148550408010178705),(1348,1085497268072390852),(1349,125906430894249),(1350,1837528577726980174),(1351,4686022496006420889679),(1352,727940178971584252433408524294),(1353,1842018980395655174),(1354,5030592243528567713122289458528404),(1355,47832447205383),(1356,42540326452410889806135926146932146200),(1357,69825498636310),(1358,2555890648811672126099030318399508),(1359,959367338091946117),(1360,3006791),(1361,172880225806060309890126654625872573833239),(1362,184665178586120209),(1363,9335065929424987136153),(1364,1116994424628510761),(1365,17281992421399176030518632078587011079),(1366,1139472835111821329),(1367,1153061705090981983),(1368,572025879535558743),(1369,6752269527285920596103),(1370,9445854489604955504793),(1371,72544293960510360868069524),(1372,2292152472784079615701248995540996),(1373,7674633757517434527889),(1374,1139534415078301844),(1375,9445746396616225054880),(1376,69825565777970),(1377,307037240588872628475169177628),(1378,572010484829134927),(1379,544996034964398118),(1380,544992186538844167),(1381,47833453633555),(1382,544994935452770340),(1383,140204712927445),(1384,34087612129297),(1385,68725181653069),(1386,454893802491289620),(1387,1837521980522930254),(1388,1139543212245655709),(1389,126455112474729),(1390,633901773527669423096294776980),(1391,31435871794153345201283110),(1392,727940178934492589958258294790),(1393,454892702778163205),(1394,117110337872025),(1395,136903493329049),(1396,5192910944804581875748044407046296),(1397,34088820334630),(1398,3959873574),(1399,391843405828882440),(1400,138546921832502),(1401,51682885181459),(1402,255042852133805447216663412740),(1403,17281992421400083020031248229820866567),(1404,4649011904371877331020),(1406,47832447107091),(1407,68727664713805),(1408,13503584176538181550119),(1409,15717068780756244143063044),(1410,41210611658986026595257867047145750676),(1411,10773348927599706152964),(1412,51682885427225),(1413,84122774061188),(1414,131947905556497),(1415,26296165952668867930267652),(1416,139104060448925),(1417,77380144799411770892746909),(1418,508963937866604583),(1419,15053115190025522962517),(1420,84023517582450822507331602),(1421,69826371084375),(1422,8302034716959037333646),(1423,572017629976780822),(1424,3763487110841554223108),(1425,38386900045993434027507756),(1426,1013429776953213073),(1427,123709689569425),(1428,53332622811168),(1429,76473044561290229835415580),(1430,30829305680793252013326340),(1431,8486529194685113376822),(1432,191870819483724),(1433,7383104138712711144528213442920489),(1434,885524789128048197636),(1435,30224768984008543076139012),(1436,65288783422203759506407569),(1437,17531416839961858464342022),(1438,572017631654699070),(1439,76468727523213646588354592),(1440,4058752127205888016406),(1441,8744747577974843482260),(1442,100617462030500),(1443,15717068780757343856017412),(1444,1783478785128718412),(1445,13503521126143398363185),(1446,8744770122914773704864),(1447,391847256133115929),(1448,3763541157889266212870),(1449,463904850171043881),(1450,222855504085979446974875844612),(1451,572025879736934462),(1452,382835107062530056),(1453,3837386668332997222408),(1454,4685972946511357853718),(1455,1071984270166507591),(1456,55616823422432118175875205),(1457,51682885427219),(1458,76774980719648479395299361),(1459,67076786446391),(1460,1139534415280119941),(1461,4685941425714160394281),(1462,299612623073587295913683378214),(1464,27447959598),(1465,562999436679675950),(1466,56630687752199),(1467,53330475089945),(1468,68726725238869),(1469,255032272557000152838045745156),(1470,1004372540053184550),(1471,25691666153874806527926278),(1472,572017632325853239),(1473,572025879736934455),(1474,2576175538225075449395465706487852),(1475,34156176249234388490338350),(1476,8302003224201131196573),(1477,140203839586358),(1478,468429889603969032),(1479,117110270566547),(1480,981897979001708685),(1481,3837377684775725506565),(1482,4464575992130506637319),(1483,4464575992130506661895),(1484,8523726907),(1485,51682885640271),(1486,143617668984422448746939432964),(1487,508966138500743209),(1488,68726725271643),(1489,3468402264857574121497),(1490,1842020078028251140),(1491,1153061708313116735),(1492,13429788191944442781740),(1493,123615875099830626728206356),(1494,391843405828792327),(1495,30829748429675369062522886),(1496,11601829023915025209036952538284191876552371380242),(1497,4612235519711716900941),(1498,222109872152620),(1499,544992186539368455),(1500,139103322210430),(1501,91813382119446),(1502,41210611658986026595257867047414210710),(1503,554003234286264358),(1504,4685981958661636603942),(1505,463918594066292755),(1506,240189082819664412155060797484),(1507,14647106637931078631428),(1508,5030592243528567713122289458528392),(1509,468430992672546863),(1510,14647097629632178044934),(1511,100615515521048),(1512,11658900729528687362076),(1513,1783494178157273166),(1514,29319661241943296714096644),(1515,98531291680769657035685929),(1516,217711691284524),(1517,508963938873499696),(1518,79791723712386121001410564),(1519,30830929205962365309468678),(1520,62126567923729),(1521,1819524071667531805),(1522,306087041421726674669605844189980453956929199418974214),(1523,3689754181594427990037),(1524,2576145825548438619956475047960624),(1525,9500898103172103058312309229828830225322622492676),(1526,3837377657284981858309),(1527,7305658334849832984711),(1529,5839118358),(1530,15089828495700107870212),(1531,9482765964655509372982),(1532,549495784153169959),(1533,45860475440596568873227355220521189397),(1534,1012666387416795292665098059782),(1535,3689731631706561101828),(1536,56630687481863),(1537,15089900570886466060292),(1538,123314123377395616809844740),(1539,31435281358727548951117831),(1540,14905541229188972404780),(1541,16118755653428424583373481051856977926),(1542,140197933531160),(1543,140202765762656),(1544,139104395993245),(1545,85770363125788),(1546,123153758814262),(1547,123153758863456),(1548,3689691126247949672454),(1550,53882311630898),(1551,37480242601799905253621788),(1552,1819523527012737114),(1553,572025878461669447),(1554,69827377684559),(1555,15089828487453904896004),(1557,42374172999981008267325882664245002392),(1558,12839492374438441771036),(1559,37782363340203726066794540),(1560,131953677287536),(1561,2089311044680208033113542966165508),(1564,6198790622437203173461),(1565,3837138962656105013265),(1566,240188478356786131135161884676),(1567,3579096240098713477140),(1568,1499262),(1569,1032246),(1571,2028476196176672281756444364292116),(1573,2089062),(1574,310765968152494085),(1575,1032294),(1576,9408839372927153651857),(1577,30225949706245196432637956),(1578,98530332310453589293457414),(1579,140202765713462),(1580,9408978988359597080604),(1581,3689740674640413638676),(1582,4685936904520669257750),(1583,980479945325401194999694303268),(1584,2089014),(1585,274854124593148583168899940393),(1586,100617461899412),(1587,9408979011457663238240),(1588,100617461932185),(1589,98964502659124),(1590,14905541200598582689821),(1591,216062423842860),(1592,170158465310893956036769474049995140284421),(1593,83571339870232),(1595,9408979009254076579864),(1596,3763586205431351590988),(1597,1837537925522219101),(1598,25692293347692855265779733),(1599,779209056996925574),(1600,217707195047982),(1601,7305658333200229924999),(1602,30830486412042050748956678),(1603,2576173057811192995662985037332508),(1604,1824012829767278596),(1605,30831187487404843432730630),(1606,1992356458997481521156),(1607,7383104138712711135507270292807700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751601,get4 s2751601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c1a15ac5b116cd 0x187c2ff81e50c7e 0x4c414b80d91606 0x32341f941e5840a) (w 0x16c61b0839d1556 0x2ff434481e317c9 0x18f609382c88c3f 0x2f4c3488af70c3d)) (q (w 0x11cc2388297162e 0x10d42d68205012e 0x18fe0ef8bd68c3f 0x183c30686510d0a) (w 0x84c646806107e6 0x842334c5ff041a 0x2bc03083f30c7e 0x184c31080d9000a))) (q (q (w 0x18e432086850c06 0xc141988669038e 0xdc42548197033e 0x11ac14b813117ce) (w 0x10ac17b809708ce 0x184e536801d040a 0x302a31fcbc303c9 0x19064bb82c103c2)) (q (w 0x12a2334c467129d 0x19043348371065a 0x743098307161e 0x11ac233842b14da) (w 0x8140988297012e 0x71c0ef820c8c27 0x18ec2b283050ca2 0x57c23b86b50d76)))) (q (q (q (w 0xbdc3098297012e 0x71e10283d9003a 0x142ff898301b1 0x8d4135820c8c77) (w 0x301427686430cb6 0x2c418283f30b22 0xd8c2098ba1015e 0x25c0af81c703ca)) (q (w 0xbdc1838613052e 0x16c410283d9003a 0x25c09883d9003a 0x2be20afc205052e) (w 0x8d61f981c7873a 0x184c0988297168e 0x10d41028097081e 0x43c63786248b63))) (q (q (w 0x30bc1ce83f30c83 0xc336826b04e6 0x103c21a82e50b62 0x4c414b809702be) (w 0x11da0afc307040a 0x195435c86930cca 0x2c457e81db044a 0xfcc1ce863b1606)) (q (w 0xbdc3098305161e 0xa5c1ec801d0c7e 0x25c0af8131060e 0x2c3c11a45b1840a) (w 0xc1c0af8613052e 0x10d41028097081e 0x1a4c2c846138b62 0xadc17b85bf0caa))))) (q (q (q (q (w 0x30bc1ce83f3056f 0x192c135827303c6 0x16c421a86130cda 0x57e0af8205012e) (w 0x13a449c83051769 0x2d1c05883f30b22 0x11cc34882e503ca 0xc1c2d68aff0cae)) (q (w 0x4c40af829708e2 0x30ba0f2c205012e 0x794336826b04e6 0x11cc2388be707b2) (w 0x57c2d68aff012e 0x9dc1ec41e5840a 0x11cc0f2893316d6 0xa5c04b813102be))) (q (q (w 0x322434d415f840a 0x314a0f2c5bf0b22 0x2d40f284f703be 0xe741d083f30bfa) (w 0xc1417b8af715f2 0x28b41ee8131052e 0xf6c21a88a5012e 0x19020f2c20502be)) (q (w 0x84c1f9826b04e6 0xc00f801518e2 0xf6c21a83dd15ee 0x25c14b815f145a) (w 0x219213bc2050262 0xf7413b81e508e6 0xf6c21a8097145a 0x19620f2c20502be)))) (q (q (q (w 0x2bdc5ff4277862a 0xe741f9810b052e 0x28b41ee861f15f2 0x57c1ed8435114a) (w 0xb960f28205012e 0x83c1358273056d 0xb9400f80150426 0xe741d083f3138a)) (q (w 0x28b41ee861f15f2 0x7941ed8435114a 0x57e102809702be 0x7961ed8be707b1) (w 0x57e0af82090f11 0x832104c90b1291 0x2c0a107ca1d137e 0x12fc2ff85910162))) (q (q (w 0xade2098ba10992 0x834129824f1271 0x2b82172c5ad048a 0x4400d8b93096e) (w 0x1962264c0d90002 0x14cc2c8829f041e 0x83e25b84cd0b7a 0x84412b8a4b00c1)) (q (w 0x196c00281df120e 0x159418280d917d6 0xbdc19d86110c3a 0x22945a483670d22) (w 0x25c235846714da 0x57c3378131052e 0x2bc11a44cd840a 0xe740ee8c068a67)))))) (q (q (q (q (q (w 0x188433086030aca 0x77606c8b030c36 0x14cc2d6898d10f1 0xc1415b81dd0162) (w 0xf6c1ec82f70676 0x19bc14b80970262 0xade266820502be 0x2612299c40f15f1)) (q (w 0x14cc1ce83a10ff6 0x1334102866f012e 0x132a266c15f056e 0x83e25b820f0982) (w 0x130630e86490991 0x2f7a172c2e516e5 0x175c14f80b5121a 0x6e42618bb50b22))) (q (q (w 0x11cc34885ad05ca 0x25c207815f0cde 0x2d4214fc005040a 0x2bc05883f3041e) (w 0x1a44002829f07ba 0x103c0af866f08e6 0x81404b84cd056e 0x164417b8652841f)) (q (w 0xcec44285ff0986 0x1a5410784c107ba 0x103c26684730b5a 0x4c414b8097056e) (w 0xc1c102815f0cde 0xfcc0f184b8841f 0x19bc002810b15fa 0x25c207815f041e)))) (q (q (q (w 0x9b462f429f840a 0xc1c15b426d910a 0xbdc182826c856f 0xc5412c426d8bfe) (w 0x15941d183a103b6 0x22143028bd30caa 0x434322823485cb 0x6e426182b505ca)) (q (w 0x19bc098833b04da 0x103c215815f041e 0xadc14f8205012e 0x8d62e082b6841f) (w 0x24b417b830503b9 0xa7c10783dd046a 0x4c415b840f0872 0x19bc1028297012e))) (q (q (w 0x30cc33c41dd82be 0x1962107c0050216 0xb040dc8bd70496 0x17fc5cb83f30536) (w 0x22140868a9703c2 0x2d243488689041e 0x30ca107c46b08ce 0x24245cb89dd1726)) (q (w 0x152a11ac15f096e 0xd5c2e583911686 0x82c609824b82f6 0x12dc61085908417) (w 0x302c1f980b116a2 0x16e2136c691191a 0xbd4329429f85ea 0x364261829f0b22))))) (q (q (q (q (w 0x187413680050bfe 0xcec19b8b490d22 0x4c414b83db07b2 0x11b423581dd02be) (w 0x9b6102809708ce 0x304c07681a30415 0x10742168c6b18e6 0xa5c0988af104da)) (q (w 0x11b40ee815f0976 0x83a105c205012e 0x25c1ec833b066e 0x9b6105820502be) (w 0x81404b833b041d 0x9b4214820b02be 0x2fb44a3892c853f 0x2fec5808a69041e))) (q (q (w 0x1b4436e829f07ba 0x10a456b86910c46 0x8d4136842d0932 0x11ac23684670416) (w 0x57c0988297012e 0x17fa105c20503ba 0x1c2c06188851372 0x12ec387871912b6)) (q (w 0xcdc23986950676 0x310c3c4847107b2 0x82c0af83db0176 0x4c404b829703ba) (w 0x31943b6420f840a 0x2214061872c84db 0xb3415681b50bfe 0x1a5419d876718d2)))) (q (q (q (w 0x11c41ec833708e6 0x57c1ed80bb1886 0x1d5c1078205012e 0x1e22107c205052e) (w 0x25ec4ad429f83ba 0x12ec60f870b066e 0x2fa40b242b78e32 0x28ec38f816584fe)) (q (w 0x1a4440c86ef035a 0x4c438c82b7086e 0x82c0ee815f08ca 0x11cc107840f083a) (w 0xa7c6218205012e 0x172c2a285f2856f 0xc9419082290b92 0x340d480890312))) (q (q (w 0x206407080f10dfa 0x1ccc21b869104da 0x169c3b68c690236 0xf72136c5cf083a) (w 0x273c19b81b513aa 0x59404b42e5983e 0x1bda0b2c20502be 0x6ac0b287851476)) (q (w 0xb9421b86911032 0x57c23282b704da 0x103c20e820b03ba 0x81404b8473041e) (w 0xa5c3ab829f1886 0x8d46074165840a 0x83e10587b502ca 0x78c5cb8afd1605))))))) (q (q (q (q (q (q (w 0x2e5c2b1426d981e 0x148c30286df0aee 0xc0c2e586590cb6 0x58c18a831104fe) (w 0xade3da8c6704fe 0x2e5c106860512ad 0xc541888c0f03c6 0x171a172c27f02c6)) (q (w 0x118c1c782e50316 0x9b40ae80c3056e 0x1ed41078365081a 0x82c098829707aa) (w 0xcec1ed829f02ca 0x83e0af820507b2 0x2db2136c8510e59 0x1dc0f1854f174e))) (q (q (w 0x1e2c2f18c4b08ca 0x57c14f8165012e 0x92a107c205041e 0x305a15bc0ed0346) (w 0x103c11a820b1772 0x59414f820f083a 0x1912107c205012e 0x57c19d833716aa)) (q (w 0x25dc04b847308e2 0x594102820f062e 0x2c3c00d89ce846b 0xf745d88167183e) (w 0x2dac4bb823507b2 0x83c2388473062e 0xa5c04b820b02ca 0x7740af82050262)))) (q (q (q (w 0x193411181ea8037 0x13cc1a886050542 0xa8204bc4b70ff6 0x15841118253172a) (w 0x2c460186df012e 0x6c2c88a0707b6 0xd444424097896e 0x1a541f980d30186)) (q (w 0xf6a098c66f07b6 0x1d94392815f81a2 0x776292820882cb 0x26ca104c295152d) (w 0x14945d08af90732 0x83e1048a928417 0x88e0e7851909b9 0x14640e5854109c1))) (q (q (w 0xd841b18476846b 0xa7e1938a34852f 0x622172c4eb0d89 0x24608c809105de) (w 0xbbe3aa80d10e21 0x255409c8bad1109 0xbbc107870f0182 0x221408689988723)) (q (w 0x118e18a89770666 0xd9a25cc3050cb1 0xdc424e8b490722 0xe4600e846708d6) (w 0x22f439183010e1d 0xe461ec83db0722 0x118c25cc2f70971 0x13263a887430983))))) (q (q (q (q (w 0x133623184b90f11 0x25da299c01d0ece 0x2d2430e80d9065a 0x1e022b0c197003a) (w 0x1f401a45b1866e 0xc043a045bd839a 0xc043bb45bf8ea2 0x12e43b145c18eaa)) (q (w 0x742e0820f08c6 0x167c231c3db07b2 0x12745a483670d22 0xf64233846b06e2) (w 0x1c4203814a8973 0x17fe05d83d50dea 0x17fc309c20f0ac1 0x125c2d383eb06ce))) (q (q (w 0x4ac1ec846708d6 0x1faa2ffc19f031a 0x2c3c30fcaff065a 0xf6400e87630c43) (w 0x18fe18087888c77 0x158426446418c76 0x119c2358b490d22 0x2c3c3f544c9803a)) (q (w 0x2bfc2548197065a 0x1d44264c4c906e2 0xa8c16a82cd107a 0x190e09583d9003a) (w 0x118c30982d10b81 0x11ac5a483670d22 0x16fc168812b08ce 0x6c1ec83db0c86)))) (q (q (q (w 0x17040cb864088c7 0x1d0a309c3710952 0x4cc3a8859f0992 0xf6c1ec801d0036) (w 0x132601e83f28267 0x3045d281390c12 0x15842604641833a 0x190439187110c8b)) (q (w 0x11ac5a483670d22 0x195e1ec801d08ce 0xdc445e86db0e35 0x167c32b4665866e) (w 0xf6c1ec80bb0cca 0xf62332c2a30266 0x32299c3db0a66 0x45408c80710b7a))) (q (q (w 0x67c5828c130dea 0xf54299818d032e 0x2ec24b85a707d6 0x14ce1ec833507b6) (w 0xf6c1ec801d0999 0x2d2434885330ac2 0xf6c1ec846708d6 0x199409582a30266)) (q (w 0x14ce36d876e899b 0x3fc299861f0f11 0xdc4254818d160a 0xfac1ea84cd066e) (w 0xf6c05d84970b4e 0x1994151813307b2 0x17fc2df41338b3e 0xc541888a36899b)))))) (q (q (q (q (q (w 0xfcc3f782bf190a 0xc043838a4701fe 0x18ec0628209052a 0x65c0cf84cd0b82) (w 0x11ac1c884b90952 0xf6c09985bf0176 0x4ce2cf801b07b2 0x1c8c38881970c41)) (q (w 0x195c1b888bd0952 0x7400d82a30c86 0xe4225cc3db07b2 0x21721c8c4b908c6) (w 0xe42231c20f0662 0xf6c1ec84b90c26 0xb2c61c43918266 0xdc41b344b9859a))) (q (q (w 0xf6400e88bd0c82 0x1a4432244cd87b6 0x74233846b1692 0xcdc36d87be8ac3) (w 0x2ec15186430ac2 0x1f44392875307b2 0x16f618087648ac3 0xe443e887790ac2)) (q (w 0x119c26683db0036 0x2b24605439188d6 0x1f1439f80c30262 0x1efc58285a30346) (w 0x1d4c3928a830236 0xa8c25c8af10266 0x6c2d383eb07aa 0xf641ed80bb092e)))) (q (q (q (w 0xacc2358467099a 0x16f43e840c38722 0x2f3a098c0c30266 0xe442358467099a) (w 0x4cc16881308267 0x6c1c880c30b7e 0x4c646187128187 0x30c57c839d0ece)) (q (w 0x77404b867e8267 0x2ec15187110a66 0x2c8204bcc3907b6 0xbdc5d6847916f6) (w 0x2c820eec3f3060a 0xcb4160804512ce 0x3040eec1dd0272 0x25c58783f30e26))) (q (q (w 0x741518305060e 0x104c1b283db07b2 0x1d1204bc7890266 0xc1c58741338036) (w 0x74151839d07e6 0xb021c8c3db07b2 0x186c0228603062a 0x1a5a2b0c0d91606)) (q (w 0xc5425f84ed0cb6 0x2c44bb8afd0b22 0x2c3c1f985610b7b 0x104c5d08305060e) (w 0xbdc3b3839115f2 0xf6400e82a30186 0x1e241c8c12b07b6 0x1aec2604097812e))))) (q (q (q (q (w 0x2c3c23b861f0d6e 0xd8c1b0801d060e 0x14cc3c484c187b2 0xf6419b80bb0546) (w 0x1d4426087428a67 0x772299c2a30a66 0x230c084839d060a 0x1de41c887250182)) (q (w 0x6c29980970fa2 0xf6c1ec801d0186 0xe461ce8130812f 0xfcc2de81dd0ac1) (w 0x2e841828307161e 0x1d9c1c88af90826 0xf6400e82a30186 0x4ca0eec2f707b6))) (q (q (w 0x25e04b81dd05aa 0x30c04b84c10ecd 0x137204bc3db0546 0x25c3c440c38a26) (w 0x7761808756812f 0x13b40f64097812e 0xaf415f83150723 0xbf432c44c187da)) (q (w 0x25c3c4453385e6 0x1d6a04bc78b0b3e 0x13322b0c71901a2 0x1cda266c46b08ce) (w 0x178c13645bd8b36 0xf6c06580970efe 0x9b63c58713099a 0x133628c853d09c1)))) (q (q (q (w 0x16422dfcc030b79 0xfcc26083110b72 0x2c3c00280b112ee 0xdc443240b181b2) (w 0xaaa260c1970952 0x4cc05d85c185aa 0x1e022ffc3db04da 0x354387461382d6)) (q (w 0x12c230fc8830e16 0x2042a54621834e 0x18ee0bd85cb00fe 0x5540a98c7f0451) (w 0x32321c17b02ee 0x5dc03e81531072 0x2c2322c1a302f6 0xd9c30e8649041e))) (q (q (w 0x119c2358b490d22 0x6c0ae85b10c3b 0xf6c1ec801d0b76 0x25c13687670256) (w 0xd9c10787568b63 0x17fc1ed83d9066e 0x1cd232bc46708d6 0x16c432b875d10fa)) (q (w 0x1e122d8c5ff0ece 0x12a43ab8463123a 0x6c0ae861d06e2 0xf6c1ec801d0b76) (w 0x1d9c233846b0256 0x16c404b85ff04da 0x74260872884db 0x130643e872c88c7)))))))) (q (q (q (q (q (q (q (w 0x16c425d826d08c6 0xf6c1ec846b08ce 0xbb432a426d8bfe 0x9c413d84bf03da) (w 0xe845ed85750ff6 0x15da176c39d0732 0xc54138886d04a6 0x12fc17982fd0caa)) (q (w 0xbb457c84130b22 0x9d42e442ed852a 0x25c00d82ed0316 0x1afc14b888502ba) (w 0x824302864d041e 0xf6c06283d9003a 0xa5c1a0826d0ece 0x1d5c10786830d7e))) (q (q (w 0x17fc1ed83d9003a 0x1cb2136c76704da 0xbb63ab829781aa 0x9b62ff83db04da) (w 0x104e2ba82710ac5 0x118e0d181ab0e65 0x1bc2136c26d0f15 0x9b225fc1a30352)) (q (w 0x68c54a45b18b3e 0x187616884970236 0x50432bc8ef02ed 0x116455986658236) (w 0x1cfc30e87b50362 0xb441ed80bb01aa 0x16c43a981650eca 0xf5404b85ff04da)))) (q (q (q (w 0x25e00d85a707d6 0x1c4c0b2c0cf0c81 0x9b604b846b15ae 0x464006800f0161) (w 0x68c2d8cb05022a 0xfac3a8873d0eee 0x17fe09580bb0b4e 0x170430ec1a30e4d)) (q (w 0x341938a588c83 0x1bcc00782290116 0x2ab4058815502a6 0x5ac2a4874f0e86) (w 0x92c1ab85cb02ee 0x119405d86410256 0x19a6007800c8163 0x2c439585b10e4d))) (q (q (w 0x9b409585ff0c82 0x169c1f583d50176 0x10ac24b841d0036 0x10a42078691085a) (w 0x25c56b86230c9e 0x30fc39140b188d6 0x158c17282ba84db 0x196c2ba829b0622)) (q (w 0x172c138827b0a46 0x30fc3888c771042 0x1264215841d04da 0x1a4436e8ad70936) (w 0x25c214840f08d6 0x4643ee800c84db 0x3b40d18b05022a 0xb963a8873d05aa))))) (q (q (q (q (w 0xa6c188862b04cd 0x196c2a783270116 0x8a413482710de6 0x2084556827b0aea) (w 0x5ac3a1874f02aa 0x5dc12585231686 0x3b40d183570b96 0x4643ed800c8b63)) (q (w 0xb543208b05022a 0x10ac17285b10e4e 0xf541f585a7092e 0x126424d846b15ae) (w 0x6c04b842d083a 0x24bc10b45ff84da 0x9a42e581c90486 0xc9c19183330452))) (q (q (w 0x1bc40448189061e 0xd5c39c8aad097e 0x3c4006811900d6 0x1c9c16a85ff01c2) (w 0x2c413682e50b62 0x169c1f583d515ae 0x125c20e84650036 0x1264216842b08d6)) (q (w 0x2c62cf80970936 0x1e404e8b910de9 0x69c0bb817b02ae 0x1c443b6812d025e) (w 0xe8c1cc8395083a 0x2be41ce83f30176 0x4c404b8435081e 0x10d42078af9073a)))) (q (q (q (w 0x230c3854217812e 0x73c26f42438e56 0x82c2ba876f0a46 0x1db40d38c2b0ee6) (w 0xe841cc84650b4e 0x85c1ee83350262 0xf5457c839d0486 0x30e4207841d07d6)) (q (w 0x26da098c097086a 0x1b1c60187c90826 0x69c35c86bf1856 0x11942d383eb08ee) (w 0x1cf43d98723083a 0x103c60f837306fe 0xde41ee80cf0182 0x1c8c461839d183e))) (q (q (w 0x103c1ea81310eee 0x71c4614131812e 0x10e421b87770e46 0x4c604b840f0262) (w 0x1dcc1cc83a1135d 0x178c1ab8af90b8a 0x103c62c876d086e 0x71e04b841d0262)) (q (w 0x33c0608c030ac5 0x26dc1ee86c7049a 0xde435c86bf0aea 0xe7460f847706e6) (w 0x172c0c588c30a46 0x10740ae85c9135a 0x16ec0588097081e 0x33c06085be8317)))))) (q (q (q (q (q (w 0x11dc1bc86bf07ba 0x26b4461839d183e 0x82e2dd8097081e 0x178c38f89af0b89) (w 0xe84461871906ae 0x10dc57c839d0732 0x10740e3818b0416 0x2c40988097081e)) (q (w 0x1cb40b5824a8263 0xf7405d87890e8a 0x6c57c843506f2 0x118c04b840f083a) (w 0x2520b5c1310162 0x1c4035800d02a6 0x4cc16a814100de 0x3fc1ca846301da))) (q (q (w 0x1cb4232839d07e6 0x25609880b102d6 0xd5c3d7881f0ae9 0x4c61d083990f66) (w 0x4c40b5c80b0f11 0x25421c843715f2 0x2c404b840f083a 0x2c629284d2812b)) (q (w 0x252098c1cf0185 0x28a04ac7570b3e 0x47c41b418b8116 0x25c215877e823f) (w 0xbbc61f8710838f 0xbac29c420b8546 0xf7400f888512ee 0x82414a820f054e)))) (q (q (q (w 0x167c10542178c6a 0x2d242358ad7042e 0x25c207842d0852 0x42462d420b812a) (w 0x158460a818f831e 0xa8c00d820b0e32 0x2edc33f420b812a 0x314437a4243836e)) (q (w 0xd441f980ff155a 0x90c321859b0ee2 0xdc3bb872b0346 0xb8c12b831e8487) (w 0x9b614086e30af2 0x2ec549859f0485 0x2b5c2148695042e 0x82c216840f08d6))) (q (q (w 0x25c20e8095038e 0xbcc54e42e588ca 0xa643b884b705d7 0x6dc19d88850b36) (w 0xbaa0dbc77707ba 0xcec25b88850532 0xf5432242eb87ba 0x25c20e85a707d6)) (q (w 0xe8e00d874300e2 0x5ec0bb807f1135 0x1bd41d1872a8827 0x107417281b704da) (w 0x126424d8675038e 0x2b5c2148695042e 0x254216820b08d6 0x28a1d1c097081e))))) (q (q (q (q (w 0x5b419382290516 0x2240c1818902aa 0x37c075800d0232 0x9b437a80710746) (w 0x126420e8465036e 0x68c17286750936 0x71c00d87430e56 0x2b5c2148695042e)) (q (w 0x103c216820b08d6 0x90a0dbc095012e 0x1cac0db803710b6 0x85c0e3841d08ca) (w 0x11ac56b84290d2a 0x103c04a842d0416 0x315c0dbc59f012e 0x1afc54983dc8417))) (q (q (w 0x103c57c847706f2 0x1ac410b86aa8487 0x8242078243185a 0x6dc10582ff042f) (w 0x6de04a8097038e 0x16420e3c3010129 0x71c10b420b8722 0x31840db8497012e)) (q (w 0x130c0e241b7812a 0x17dc36186390b22 0x58418485390c12 0x9541ee801f05f2) (w 0xa540db80d50872 0x6c04a8c610412 0x2d1204ac097081e 0xc841144097839e)))) (q (q (q (w 0x2543c54161864a 0x6de1bc83dc812b 0x740218ba30bf9 0x2bc1ec83ef0946) (w 0xf720e3c3f107b6 0x5960b28ba5189a 0x594253839715ad 0xfc41f78c0d033a)) (q (w 0xf6a0b2c095038e 0xfc41f7804316fe 0x85e2ea83da838f 0x594121cb090e25) (w 0x31ec2c84165812a 0x2ffc136c6090986 0xa541ee8255003e 0xa9c571826c85cb))) (q (q (w 0x16dc640426d87ba 0xa5450084b70b22 0x221450c8b2106ce 0x2a4c1b88397038e) (w 0xf6410b80af003a 0xfbc02183db0942 0x68c5de41c787e2 0x1d4439e8763042f)) (q (w 0xdb217cc0ff07d6 0x22c0ad83098926 0x8a455683270de6 0x1d3c0aa815302ae) (w 0x17840bb85471686 0x172407682b70b96 0xade39387410c3a 0x1d5c24b85a7042d))))))) (q (q (q (q (q (q (w 0x169c24b82f9056e 0x107400d842b085a 0xfc407f812b038e 0xf541f58165012a) (w 0xc2624683088723 0x12fc37880711791 0xb541ab8739155a 0xbe415b83910e52)) (q (w 0x6c2d383eb07aa 0x10741f880ff092e 0x4ac0e3842d0856 0x21b215bc09502ca) (w 0x15e4138832f03da 0x71c215878885f3 0xcbe0b2812b012a 0xfba1c8c19f1101))) (q (q (w 0xbac5a843a398fa 0x67c2538a39072e 0x178441486f70f02 0xb4420387851672) (w 0xfac1ea83a30ece 0x3fc09584970b4e 0x50a175c3ef0086 0x67c20386f700e2)) (q (w 0x35c4428a39031a 0xbac08582e50176 0x125c2d383eb07aa 0x10ac20f841d01fe) (w 0xfbc1f880430852 0x4ac04a81c7056e 0xbae099832f02ca 0x101c37b82d11671)))) (q (q (q (w 0x169c1f583d50ece 0x5941f880ff092e 0x25417583910266 0x1f4c1cf82f8865f) (w 0x2b5c4ac8a390c8e 0x35c54988850bf6 0xbac197810b05ca 0x10c215841f0036)) (q (w 0x71c15b83ef07e2 0x1cb40b2812b012a 0x59409581c7085a 0x23ec3884165812a) (w 0xade305870a838f 0x1d9a172c5af082d 0x90c63042eb8972 0xc1c3604243812a))) (q (q (w 0x3217cc12b07b6 0x1ac32b432f91a6 0x107439680ff0282 0x3b439644078872) (w 0x10e42318133080e 0x101c16a8744880f 0x1d5c17c83f10036 0x2ec2e0874485f3)) (q (w 0x1d5c121801b07b6 0x103e20e8356880f 0x90c17c816b0efd 0x101c20e809502ca) (w 0x5960b2877e82d7 0x2dfa121c85b1529 0xbe61f7804301a2 0x21b20d0c09f0341))))) (q (q (q (q (w 0x101e2b18b01062a 0x59418088150f11 0x5ac06a872d02d6 0x7c17e8b3682cb) (w 0xa54085825504da 0x5941ed83dd1886 0xfc41f780430602 0x1e2c04a801b02d6)) (q (w 0xc541388332812b 0x9e013822882cb 0x93c0f6416b848e 0xd9a136cafd12ee) (w 0x26045948ba5072e 0x11b409680cf094e 0x11de0e482a8886f 0x18f2246c01b031d))) (q (q (w 0xc7410544c383ee 0x82e15e82bf0ba2 0x137e03581190281 0xd5229cc25303d9) (w 0x7b432685af8d1a 0x13bc12980450b63 0x11cc1f98b1f0582 0x16de00d8095062e)) (q (w 0xe7c27782530b61 0x6c18b85db1176 0x2541f883ef0086 0xf5c19d8c268b63) (w 0x2a0409945bf8036 0x30406786088bab 0xf6c2df8c468bff 0x16b457f8b1708e2)))) (q (q (q (w 0x17543b345bf812a 0x16dc08487128c3b 0x11dc0b0462b8c3a 0x1c4415b84b90986) (w 0x11de2df83dc856f 0x1d9c5d280971139 0xd9c47e82b708ee 0x11cc23883db06f2)) (q (w 0xade04a80bb07ba 0x11de19d80970e35 0x1c4c0c88bab0269 0xd9c23682b7183e) (w 0x11cc23883db06f2 0xade04a80bb07ba 0x2ec15b848d0e25 0x175a15bc1330c56))) (q (q (w 0xcbc396448d8ab2 0x7240b0432f80d6 0x86a25cc11f168a 0x12e22dfc1fb0a26) (w 0x3c43b3800d05aa 0x12e6099861d01c2 0xcbc0a0461d856e 0x34c1ec8463083a)) (q (w 0x34e00782d5003a 0x109c1ec83370c25 0x34c3048b0f06ce 0x184a069c10d01fe) (w 0xde41b386090676 0x11b406983db07ba 0x43418b89770266 0x11cc15b861d0b6e)))))) (q (q (q (q (q (w 0x1e0a069c09508e2 0x13342df87851222 0xcd43c4889d039e 0x10e416a800d00d6) (w 0xde41b386090e5a 0x38407883db07ba 0x43406980bb01da 0xc5c2db897707da)) (q (w 0x11c423982b70c3a 0x11e2069c133012a 0x43c18c862717a6 0xfbc02189d90fbe) (w 0x1d9a15bc09507e2 0x33c5d2432f9506 0x2bfc15b842506ce 0xf7405783d90b5a))) (q (q (w 0x24541cf809507e2 0x2a0215bc09507de 0x13361ee84278176 0xaba2dbc4b713b9) (w 0x16dc3b785bf839e 0x1aa4616843d1642 0x17fc150868f0d62 0x2ec38880cf0196)) (q (w 0x10c4ec8133099a 0x2bc1ec84b907de 0xadc04a83f107ba 0x175438842b781a6) (w 0xf7405d82b7086e 0x25406983ef07e2 0xf5c23c42b78972 0x2d41744479815e)))) (q (q (q (w 0x10945a884e90b22 0xc641cf847907b6 0x16b43ef891515fe 0xfc41f7804313b2) (w 0xbac4c742e9812a 0x6441968c8685d7 0xde400a84770276 0x1aa4181843c88ef)) (q (w 0xa84370868f0d62 0xfbc02189d90c12 0x4cc23b876688f3 0xde423c84b907de) (w 0xfc417482eb07b6 0xba615b809501a6 0xfc417481030e25 0x17f2174c0d30972))) (q (q (w 0x221c389447797aa 0x1c4c0818477002a 0x12e415b82eb05d2 0x34c1f883ef0086) (w 0x34e3ab80d30b62 0x2acc16886650e59 0xade05d80d508c6 0x107423680d307ba)) (q (w 0x118c0a042e9812a 0xf62175c0bb01aa 0x2ed449c42e985d2 0xf74068871288ef) (w 0xba63b382e901a6 0x17ac23cc3c30961 0x6c17487448973 0x584444822885d3))))) (q (q (q (q (w 0x307c17f80d2899b 0x11b406983010b6f 0x11c4174847306f2 0xc0406942e9812a) (w 0x35413a82b68bab 0x34c2ea878907b6 0xade174809508da 0x11cc23883790b6d)) (q (w 0x1d9a2dbc09508da 0x15642bb42b7856e 0xba40af87128bfb 0x6c3a280d3056e) (w 0x35c4428bd2856f 0xba61ee83d9018a 0x34c1f882f907b9 0xa6435442f9856e))) (q (q (w 0x181c3468691021e 0xbf43c18bb5069e 0x321c18782c903f2 0x4ac24b837905fe) (w 0xfbc02180ff05a2 0xadc069809507e2 0x4ea309c2f90baa 0x2a8c0818c19065a)) (q (w 0xf5e021837907ae 0x69c54c88410fd9 0x1c8c38f870b0bd6 0xfac1ea8c8707ae) (w 0x125c1bc841d0b4e 0x2f0461683548c3b 0x2ed459d868d0d5e 0x321c30e831905fa)))) (q (q (q (w 0x25400d89d905fe 0x10c24b837901a6 0x175415b83f107de 0x176a309c61305f2) (w 0x1a4417e8bb5121a 0x47c121461d86f2 0x1ccc643830f0346 0x169c1f583d5083e)) (q (w 0xd3c30e424385a2 0x7e425387ac8c3b 0x176c18782c9065a 0x18745a88397073e) (w 0xde44ec82ff0486 0x7e602180ff05a2 0xfba121c06b0019 0x34c04a83f103f2))) (q (q (w 0x184c17c85d5056e 0x1c641eb8c8683f3 0xcb42ed43d786f2 0xe5c1cf84a70c57) (w 0x107c30e8b510c7b 0xde44ec82ff07ae 0x17541f883ef0086 0xbe430981f901a6)) (q (w 0x1a520fcc095056e 0x1d9a17cc1eb0c92 0xe8c1f841f983f2 0x7e41ed815f056e) (w 0x712099c13301a6 0xd520fcc2a70466 0x1744346859109da 0x82c15f82bd0c9a))))))))) (q (q (q (q (q (q (q (q (w 0xcca105c47307da 0xc5c43482510342 0x183403281a18a66 0x18141b983810c6e) (w 0x35c60f88850bee 0xa5417f83dd05d2 0xadc18585b6856f 0xfcc085847308e2)) (q (w 0x25414a82090416 0xade09980d30036 0xba643685390bb5 0x11b410588c3056d) (w 0x25410482950036 0x4cc2d8813301a6 0xdc414a81a08417 0x11cc1b3806506fa))) (q (q (w 0x25400d846d08e2 0x83c06a83d902be 0x183444286370c0a 0x31410480d70bee) (w 0x34c099820b07b6 0x29f200dc1330b62 0x16643d840658236 0x13842a68034812b)) (q (w 0x34e00d8786806b 0x10dc1f741338b32 0xde460f415f87e2 0x82e2ef85c88343) (w 0x307a15bc1cb0c01 0x121c25c4373866e 0x1a44d8437d86da 0x14f428c84da8703)))) (q (q (q (w 0x1ac08c87f88747 0x67c25143d7801a 0x28cc3bf44378dee 0x1cd2276c8070e5a) (w 0x228426d4539860e 0x16c618b8a148a9b 0x16de23687850f06 0x1dfa1ebc40507ad)) (q (w 0xac405d872d117e 0xab407080f107ae 0x1cdc51987ac81e3 0x3841eb84ec8ba3) (w 0x3c40e682ab01da 0x154452640e181a6 0xf5e0cc86f681e3 0x17f2276c1091535))) (q (q (w 0x11459045d5848a 0x230a300c2c11186 0x42409a813717ba 0xd3c23883670c2a) (w 0x42410288c307e2 0x263c26783370676 0x1c4c3c58783096e 0x6d407081330ece)) (q (w 0x34c2ca85930552 0x2a6c40340e18f02 0x184e389877f0212 0x187628e85e70b55) (w 0x32e0658a430e59 0x18de39681910fc9 0x2282320c0cb1486 0xab426e84db0062))))) (q (q (q (q (w 0x38428d81cf0063 0x8a2070c0d307aa 0xc643ef451b848e 0xa2e14583808c87) (w 0x13ca1c0cbad0271 0x14b22aac55503ce 0x115c1b6452b8a56 0x3843ab452d888e)) (q (w 0x38416b80d281c3 0x19160c88a4481c3 0x195e2bd839b0aed 0x1d5a332c45914a5) (w 0x11cc1f740e181c2 0x9c42fe4679869e 0x19fe18080e08bfb 0xf72345c54f09f1))) (q (q (w 0x2e0c3c146a9803e 0x19fe33f87888d57 0x87c10d825b0405 0x96e0ec82be8437) (w 0x12d235cc9050941 0xd4457a46bb8792 0x1a2e1a6868a8d83 0x1b1e15386a917fd)) (q (w 0x107c0a7862f0c71 0x2dc17e82f3038a 0xa9c1ed80030216 0x2de43e82950d8e) (w 0xbfc1ee837307b5 0xdce19d83dc829f 0x219c2ed84ef05d1 0x6841ed42e990f6)))) (q (q (q (w 0xcec61e462f87ba 0x302219dc3dd07b6 0x68421e85570d5e 0x2b5c2ab8b3c887b) (w 0x9da368c609062e 0x16c46642778622 0x1b861e4836c8db7 0x34c371c5e90efd)) (q (w 0x11b441146f18cfe 0x1bc606986f10cfe 0x1bd633f88b301a5 0x1e0a099c1330ecd) (w 0x1bd42d886fd8b2a 0x1e2c09986f101a6 0x16c6069867f0bbe 0x177e0da83350185))) (q (q (w 0x15862b086650e15 0x12ca30ec61d0f09 0x9d42574665880a 0x200c2b084630efe) (w 0xa8c00d846508da 0x35406885b10cfe 0x2374399456181c2 0x1bc0358405001a)) (q (w 0xb6c23182eb028a 0x3fc38980d50176 0x38406880d307e2 0x2b5c21b42eb8ac2) (w 0x3fc0868a93148e 0x16643b38a9b0cf2 0x34c16d85950f06 0xbac2b080e10176)))))) (q (q (q (q (q (w 0xbae07080d10e26 0x4ac16d88030c39 0x1c4c33f80d30036 0x10dc53389da886f) (w 0x218a21bc0d301c2 0xcdc433860908da 0xa54363837307ba 0x2a6c085810d062e)) (q (w 0xbac07084370266 0x158613d8b3a886f 0x1b1a2d8c3130632 0x2954086810b029e) (w 0x19fc2dd847308e2 0x4cc070829505d6 0x182650a86fc829f 0xc5c21b80d3029e))) (q (q (w 0x1b441ed414f8266 0x43408586c706e6 0x4cc14a814f1536 0x38607082eb086e) (w 0x201a099c2db0e25 0x2d4a069c0d301c2 0x66c44640e1862e 0x66e0cd8aa4829f)) (q (w 0x2b8a175c47106cd 0x2a4c347443781ae 0x1d2a30ec3db0d72 0x250c3a246799246) (w 0x75e29e81d68cff 0xf72363c58b1205 0x6c263c255098e 0x1ee428187b68da3)))) (q (q (q (w 0xf742ef82548de3 0x1bd606886d08bbf 0x2402383c5950f0d 0xbc411447198512) (w 0x1e0c07087668e83 0x1d7628089c28e97 0x1c1c2cc874b100d 0x67c030474b8eae)) (q (w 0x1d2e3a587868ec7 0x1d123dbc1d90d15 0xc8c406474b8e96 0x1f761d984a68fb7) (w 0xb4e169811b0291 0x1cb2406c6050a65 0x5843a048159466 0x12ba3a0c5cb0a92))) (q (q (w 0x11b4304447d88fa 0x20661ba896c8c13 0x57a411c0590271 0x6bc0a0415f88da) (w 0x20de13885329053 0x2da241cc0eb116d 0xb4408f485187f2 0x2176280886e823f)) (q (w 0x249a431c1a71711 0x141c5ad486f8a06 0x220616a8a8a90fb 0x22ba005c00b0121) (w 0x79c43540918a2e 0x220e2808b3290d7 0x742136c00504d9 0xe645cd48898636))))) (q (q (q (q (w 0x13545178348911b 0xffc1f0838b0b56 0xe2e2f484510b8a 0xa2a26ac03d1831) (w 0xdac005428b834a 0xdae06f88d28017 0xaaa2e2c59b0f15 0xc8c20a48a181da)) (q (w 0x12c41c38b24915f 0x2b441f886f708ca 0x9d422681a70b9a 0x1dfc2f483170e5a) (w 0x1d9c32281091536 0x19162368a14870f 0xf542f3809103a9 0x16641c3871305b2))) (q (q (w 0x29a2048c74b100e 0x11940d584b3075e 0x191450a88030efe 0x16543c185050aa2) (w 0x1e141c38713062e 0x201c2cc87670122 0x17a4304877e83ab 0xc5c048878503aa)) (q (w 0x1d1440385990ece 0x75640c85788123 0x1d5a1c3c4fb01a5 0x131c05b460994ce) (w 0x2a6c086820501a6 0x131e37185aa81a7 0xe1c06988030266 0x24440389db0c12)))) (q (q (q (w 0x19043bf40d38eae 0x2052099c1091536 0x1c4c16b86419142 0x191440184c68c8b) (w 0xb5c4ed88070266 0x34e048838701a6 0x1e1a099c2db1569 0x10742e540d381a6)) (q (w 0x191611c8576898f 0x1b8e0b089250999 0x17722afcaa10abd 0x1414106474b8fb6) (w 0x200e44785628fb7 0x20560cb819d0e15 0x195240cc06d0285 0xf1425848a18536))) (q (q (w 0x24604887869167 0x180212ec25d0bb9 0x18064bb80cf0212 0x225e06988970e25) (w 0x2d8426f88dd0019 0xbb454d81a301fe 0x34c16d80bb0efe 0x22de4038091112e)) (q (w 0x22dc2f483870265 0x276a44bc091112e 0x190440346138c26 0x225c04882d70efe) (w 0x4cc38942d78c26 0x17a406983870196 0x2463c3809105ae 0x1d12065cb2d10f5))))))) (q (q (q (q (q (q (w 0x141c3d640d38db2 0x34c00d41338e92 0x18f443342d78122 0x322c30e438788da) (w 0x219c1c383f10086 0x1edc2ed438788da 0xc5c23688671176 0x18762f0878a8c27)) (q (w 0x136419a84c707b1 0x13ec16b84c78a7a 0x180216bc0910036 0x42462d84d988e6) (w 0xb5c33f46019612 0x1f1216bc0910036 0x1e0a31ec7bf09fe 0x24400d864189fe))) (q (q (w 0x1ede2e287810e93 0x134240bc8170f59 0x162c19b83d9151a 0x2cf42eb82a506ce) (w 0x2cb41298b1b0bb6 0x8244bb80d71526 0x1db418b887b0da2 0x1d6a19bc4e3070e)) (q (w 0x1dba1c3c7550c26 0xe1c19b87ab0c26 0x8142d1801b09f6 0xcde04887b705ae) (w 0x9a0b5c1a702d5 0x9d42e682470a8a 0x35c1768b2d0356 0x25dc38980bb01aa)))) (q (q (q (w 0x1bd443d86d10412 0xb5c1028767062e 0xcdc2f5849709c6 0x1d5c04887b70b46) (w 0xcde3c087490f02 0x131a1c3c2470195 0xcdc048801b09f6 0x131e27283ee866f)) (q (w 0x13462e2859f0c79 0x4e42358bad1641 0x67458481091186 0x2862272c0c1019e) (w 0xf4272837109fe 0x42446181390952 0x7400d80c1033a 0x1c72272c3db07b2))) (q (q (w 0x170437ac71b09fe 0x103c1ed80bb09ca 0x171431e8817165e 0xb5c048801b09a2) (w 0x184c3b3440f866e 0x1346048801b09f6 0x1dfa26cc4d91611 0x134620785a309a2)) (q (w 0x129c26a83970675 0x40c214813b10ce 0x6741ee81350946 0x13fc39a433b88da) (w 0xcec37a8c690ba2 0x24400d88171466 0x103c19b82d7084e 0x85c39b442789a2))))) (q (q (q (q (w 0x3fc4338a3309ce 0x13b454d88bb0dea 0x11b42138b2f062e 0xfac20784d1102e) (w 0x24400d85a707aa 0xe8a10bc33705ae 0xb5c10b83a3839e 0x19043c04217866e)) (q (w 0x24400d85a3081f 0x85c2f58986884f 0x71c18b84d889a3 0x138c2f585c908b2) (w 0x85c26884270b8a 0x24400d840f0e26 0xb544c784d0838f 0xe8c19b82d7038e))) (q (q (w 0x1bc20e3c2d7066e 0x82405b42178dce 0x1b9400d40b78da2 0x1eb219bc1c70122) (w 0x140c3af43a38b46 0x71c3c244278ec2 0x1356281878289a3 0x6c2d184d189a2)) (q (w 0x140c3d744d98122 0x9543b345d18f5a 0xcd416b80c3036a 0x13643ab833707ba) (w 0x107c1a083d88da3 0xbcc20fc6c306c6 0x83c341869714be 0x16ec06b87670c26)))) (q (q (q (w 0xcdc25d801b09f6 0x1b44271809109b2 0x14ca361c7570efe 0x35c30282951402) (w 0xba2368c0b7018a 0x297c20f831708da 0x1a0c32386d10d2e 0x35c10782f30bf6)) (q (w 0x82425d80b7018a 0x1b0c21387d50ba2 0x24400d85bb09b2 0xcdc0e382d7040a) (w 0x83e26a8784816f 0x22e402185af1769 0xd9423883f107de 0xbf44058779087a))) (q (q (w 0xde406181b5054e 0xf6c19a8773083a 0xb5c2dd83dd0bbe 0x138c05b8497038e) (w 0x30e19b84d905fe 0x82422c816b0195 0x814177861f0e4a 0xadc27184d9016e)) (q (w 0x6c27d833705ae 0x31406880bb0122 0x9a065c0c301ae 0x9d43c58463070e) (w 0x32c3b3820905da 0x138c05b8497040a 0xbfc27d82d7056e 0x31405d833709b2)))))) (q (q (q (q (q (w 0x24400d80c301ae 0x295205bc7570b36 0x140c3c240c381fe 0x6c05b820e8197) (w 0x4c205bc091038e 0xb5c19b80b70fc6 0x2dc05d85be82d7 0x13440b582d7066e)) (q (w 0xcca048c0910036 0x40c09a40b7976a 0x2de17e80b682d7 0x2da0e3c68d1209) (w 0x41c1f840b7906e 0x26842e44275838e 0x7ba16bc2ff056f 0x194432381ef8076))) (q (q (w 0x168c3b342e98426 0xbbe073881a85db 0x1ed219bc26b0cd5 0x19da1c3c5eb0bc2) (w 0x2443bd441f8a1a 0x1f407c817a884f 0x5f459380a4887b 0x2340c4417d82ae)) (q (w 0xe9c05444d1890e 0x146a26ac08d0312 0x5ec29981550106 0x3c07c860502ee) (w 0x114422c872e8107 0x1f40d3817c81f3 0xbd4181865882fb 0x11c42d9841689b3)))) (q (q (q (w 0x133e00a84ce882f 0x146e23681c7016d 0x29d2034c0691905 0x2d7c46145bf8662) (w 0x2eec0848b1f0a9e 0x39c46945d18212 0x99c44d818681cf 0x184a1d3c3a9074e)) (q (w 0xea62e785f30a2a 0x208a1a1c34306d9 0x187e4d485df820e 0xbb2361c45f1155) (w 0xa9410946098c12 0x1b462858780854b 0x18ea373c27f17c5 0x95c47b463b88be))) (q (q (w 0x182630485c48de3 0xa14045832704cd 0x694209856b03ea 0x1d0c5d688b483eb) (w 0x182630487128ad7 0xfc23a4c1a50825 0x1a2c43347b7991a 0x11b442c85db03b2)) (q (w 0x76c43647d5862e 0x117c0fa47e3863a 0xfcc235835483eb 0x1834057868507e2) (w 0x84c01d8061166a 0x2ab413f866d041a 0x29604480a4815f 0x3bc306c2ff0e59))))) (q (q (q (q (w 0x2af430446858c12 0x1cca342c7570d0a 0x1cca40dc0ef05fe 0x1d6c2f982ff133e) (w 0xbfc23146858d0a 0x2afc1b486e088c7 0x17ac2008451096a 0x182434283698356)) (q (w 0x290411f81d68dc3 0x1454143806b0432 0xb74407814483af 0x20c0aa800d03ae) (w 0x117c0bb80e702f6 0x206c04882ff0e66 0x3fc18b89770c12 0x21ec0ec8a55021a))) (q (q (w 0x182423185a30eda 0x20e34286e10f6a 0x20c3ad83690c11 0x109c041c5950d0a) (w 0x3e455f836c83af 0x2b7207cc2ff1242 0x161211fc0ef08be 0x14f428c88d10ace)) (q (w 0x10640c4428794f2 0x106604584d50302 0x1a0c2ee89c90949 0x2dd403b8bfd0a9e) (w 0x78c56681bf0996 0x28fa231c4b709fe 0x124c14f43238646 0x3345d68604894b)))) (q (q (q (w 0x2b3c3c544d5817e 0x1a1632486d68b0b 0xc5418884d50cb1 0x2d3c17e81350272) (w 0x114440244d58212 0x1b861ab878a8daf 0xdb240dc1e315bd 0xa7c22484150646)) (q (w 0xc8e4f8830906ae 0x12a220ac2fd1675 0x19cc26c48238862 0x25fc3488c6c8ce7) (w 0x3d607a8c64906f 0x20de2538ac5106d 0x276439681971652 0x1d143c5899f08da))) (q (q (w 0x22ba44bc77f0646 0x12964688a3f094a 0x81e3ae8207158d 0x94c1cf855f06a9) (w 0x22e415d886709de 0x2a6c18b810d0bb6 0x19b43db439f88da 0xa8402e8b8c8abf)) (q (w 0x129439f42a192ea 0x8a2252c45f032e 0x7bc10647b78512 0x21bc2a8820683df) (w 0x226e11f8726840f 0x27220c9c1930fc9 0x24b41b88b490cfa 0x1cb220fc41f0d7a)))))))) (q (q (q (q (q (q (w 0x9c426c47e581de 0x1d0c34882770666 0x12a42cf8467076a 0xe5411581970946) (w 0x117c468854b0e4e 0x171c2e4838f083a 0x20cc251474f8e9e 0x65c44d870c9157)) (q (w 0x1d1c455818d033a 0x1bfa3a3c3eb0e9e 0x275441a446388c6 0x20ac319837702a2) (w 0x25dc13582f509b2 0x1d84231830f0666 0x119c618841f0ee6 0x1ce41158241072a))) (q (q (w 0x152c1b684a30952 0xe3c20e845f0892 0x1f2c2e385c90a46 0x1d1c33c80910f72) (w 0x95c48985768483 0x119c1da827f1056 0x95c2bb437788d6 0x11264b6882b083f)) (q (w 0xdde171830306ed 0x1cfc2e389530bb9 0x107422f84a906ee 0xc3c45584650b92) (w 0x19e4120827f0666 0x8fc39c42418e8e 0xebc11e423f8e3e 0x23445cf854b011a)))) (q (q (q (w 0x1724291838f02d2 0x65c0cf823f0b8e 0x16ec120818d033a 0x1a4211ec7470cf2) (w 0x8fe59486e712fe 0x71c4c8864d0d31 0x219c1f880430a36 0x8f423688aa8483)) (q (w 0xade0cb82b6847b 0x1e1211ec897047a 0x4c59a4377912e 0x2ea42bc438f95fa) (w 0x972231c55110de 0x15aa12ec29304c2 0x64c09c80c7017a 0x8c0d4870d0212))) (q (q (w 0x167c1d7874304ba 0x65c249808d0952 0x117c46886f30e4e 0x2ab42a48547083a) (w 0x31e3a985c70b92 0x10742bb8aaf0945 0x1e2c2e385c90a46 0x258a0c9c27f061e)) (q (w 0x64c199426184ae 0xebc011419384fe 0x148c2a4825d173e 0x1cfc04685c70926) (w 0x117c22d88d102d2 0x65c0cf85c90b76 0x225c0638193031a 0x225c33f8377047a))))) (q (q (q (q (w 0x8fc43782408047 0xc5c20e83b1103e 0xcdc19984a3094e 0x143c4ec827f0b76) (w 0x8c3a282b708da 0x21ba011c77f06ee 0xed441140c7908e 0x8f63eb84188327)) (q (w 0x1a9430286db1399 0x212c18c819d0a66 0x92a11fc3f10206 0x10fa120c45f01f6) (w 0xa4e4e7825d9662 0x2ff457e848f0d81 0x12dc5cb81e309ea 0x1066033814086ef))) (q (q (w 0x123e22f8ab71481 0x124e1f88b6317e9 0x4d409c805913a1 0x1744ae4059974a) (w 0x15261a787fa8a37 0x2b14253454b8aa6 0x15ae12086088aa7 0x2ca42e3c9d9106d)) (q (w 0x187401145dd832e 0x1d142ee864d892e 0x1bc441546798f0a 0xc0c17a83330b96) (w 0x19e434cc27f0762 0x128c253841d0846 0x1d1428681971652 0x84c01d855e8cf3)))) (q (q (q (w 0x157e0de8c8f10ea 0x124207ac0f50e55 0x97425184a1033e 0x19e436dc0910b76) (w 0xf1c1b646e78ada 0xcac63181c6878f 0x129c18c850d0a66 0x1cb40d1802c8de3)) (q (w 0x128c20e86f10eae 0x18744258b1b065a 0x1b9c1f783f10086 0x19e43a284970046) (w 0x162c25b88ca8dcf 0xde426586f38372 0x134a37fc37f139e 0xdd41b884cb0de6))) (q (q (w 0x1b9c30e86ff0942 0x8c2b687450a1a 0xb43ab46e7892e 0x15941cf855f0e5a) (w 0x10fc35686af0d9e 0x2442dd84a1083a 0x15b409587450a1a 0x6344ec836506c2)) (q (w 0x8c2f0878b0aa6 0x2b143738679092e 0x8c2f086e70f16 0x92c396402d892e) (w 0x16fc3c2424b8eb2 0x128420e84a70a1a 0x19dc27780ae887f 0x9fc2bb8877037a)))))) (q (q (q (q (w 0x123c39640af8a1a 0x2b340e3896a8abf 0x95c05789910372 0x172c02185230aee) (w 0xccc17183ef07e2 0x14342dd841d093e 0x2ec33b40af84fe 0x92c2e5855f0a46)) (q (w 0xee425f89a10122 0x17cc21f850d0f0a 0xb424b80230b4e 0x1932016c7450cf2) (w 0x2e2a0e3c02d08da 0x10c43488673167e 0x92e0cb850d0952 0x1ec002815101b5))) (q (q (w 0x83410881bf00c2 0xc0c17a84d9049e 0x18d430a86230c2e 0xed44ac83330d22) (w 0x12643c2827f0772 0xbfc0e385f30496 0x8c2d38091032e 0x4ac3a2850d092e)) (q (w 0x186016846708d6 0x14ca03dc46d0c39 0x158a06dc877162a 0xd9c286837717a2) (w 0x198c36a86610cce 0x3d607a872882a3 0x54407a82410ead 0x29a45cf852901b6)))) (q (w 0x1a44254818d0f0a 0x11b404885bb04ba 0x169c2f9846708d6 0x1434016806100f6) (w 0x3d63a284970046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,212944427136656475319624056836),(5,8191286701821307068551),(13,66527433515093),(17,77380587516760990008942679),(18,101167217582213),(19,8117351113336103870612),(22,42041460283500834326684047428905844823),(23,12349513861),(24,8560320691076481851556),(26,5111761501465224958596606862622853),(35,67103352950413652806238343),(39,126457663250575),(41,76774980796214072717869191),(44,556722557203076941065802195634180407369732),(48,42041460283500834326684047428905787421),(50,8302007711856162185364),(52,7305671852795540676743),(58,92369178460297),(59,495452590638030889),(61,9482765997090095751255),(65,76776124638478873618284631),(66,53332622876701),(67,5476443726140886613743508215889926),(72,16979255381),(73,8301967182757513920662),(74,123157584216160),(75,125906363785385),(77,572024229395554366),(80,8412530502476195242009),(82,7674566190327542120583),(87,189328586768038730197335410034145707278237806444642328),(88,4612194982366663966756),(89,8892262985418631422092),(91,1819524076029780000),(92,118208037290131),(97,83021651173429),(99,633901772789344742156568158256),(101,131949516365927),(105,125355600846953),(109,122105677213668096956866601),(110,1085494518219399313),(112,572013781216305193),(115,990909026748571795),(120,572024230469492791),(122,344403642642438834804195716537596210970700),(124,633901772974222062689710669877),(139,65289927187903518518485139),(143,855784545856987271),(144,8191327264457878585478),(146,118209647976595),(152,1040457421158785193),(153,8486511172590022500448),(163,7969880750134456926341),(167,436871705521209361),(173,549711270910478341008260219022),(175,4685909891720541315093),(176,12819292332),(177,34088081924117),(178,62126098341920),(180,8154420226473410658320),(181,391830761445163027),(190,68007870329103000978653317),(197,6494042131851214160008),(199,3210116305033042796564),(201,508960089374457885),(205,436871705521192977),(208,37480242601799905253564444),(219,51132995575828),(221,382836208453361669),(232,69826370846779),(234,20605326119331164377508251374140653612),(235,9372085527155850346583),(238,1474685),(242,3689763195391356551244),(247,5963285945831363328468749115490313),(248,828762948495548566),(250,631425893116989687187566133393),(252,88255274419400942389723140),(259,38387859393796452442218537),(260,47832447229959),(261,140204713124060),(263,131956831363177),(266,128105252724884),(267,1080990369707925609),(269,574473698252265855907775185030),(273,1085493417432490153),(274,220455974060076),(278,722988418703555085364703068164),(282,1085493417432424617),(286,345764107516461582118808967107082911367313),(287,21103766303149929205259415406627725318),(288,77078356079871732097482909),(289,761192459464155268),(290,69827176046639),(296,30239925592079),(298,30240126828564),(301,91812912316438),(302,37480131907821365579317276),(303,972895730905170070),(304,4649079440771954163756),(305,8191183131675536392342),(306,68010157747887788702957702),(310,10847144930335655264275),(314,14942322118549614239769),(315,222105577119788),(316,277325772619590373231051546670),(323,633902378470253128073845538985),(325,779215654804922503),(329,2515276312909786936703886001733660),(331,85767611654165),(335,1153061708514443439),(336,1159776234868675442775563009772330284226854918),(338,3837161484502868074504),(344,828761848245624985),(346,68726053888055),(347,1153060607122743329),(361,9187451426842921345160),(363,140754468642869),(370,563001636642578458),(372,17282032894600845644896264636416188452),(373,15053115173532311601228),(374,1892406),(375,1139529467276009619),(376,12752216221),(380,222852783928999253625931096070),(381,119860458823823),(388,17114587340),(389,38388006877664403509403701),(401,1153061709319905493),(404,572010482681380889),(407,1031423831812767798),(411,69822142816288),(412,46734411726853),(413,4685909891720541315092),(417,1031444175731146949),(427,140204713058524),(435,224306412503116),(436,1139543211977121945),(437,990879889489076371),(441,55531041619973),(446,76473450434699700372865184),(448,3209981184398831304711),(451,1157564208629399648),(453,1139547610023633080),(454,69825296998447),(455,215418190967795064966951804934),(456,62128917299217),(463,572018731837481015),(465,123157584068704),(467,4239536171769933726358021428453518),(468,5213193356221695832838812788777015),(470,33853944789827131569438764),(483,1085487370991141009),(488,4868332964280174423327107244474504),(491,9663946777),(499,990909029164687517),(515,110621361574200783258705973),(519,126459139006569),(521,8117351106738832703633),(522,17531416871488155367563270),(523,572007736318550042),(524,55616491349509745386070151),(527,4169450606596947574831),(531,16980279383),(539,454910295165779973),(542,8117526747124300128389),(545,1013431426489106636),(548,168798831447844153805878347419242761420844),(550,140754468692125),(554,139103322218702),(561,60482449981279039897517304902351978540),(571,1819524076835553324),(572,77380144799411771899764896),(574,633902377437140877206640754848),(581,139102919516317),(582,572024230469156911),(583,76473413554718499652477076),(584,4132476041012858945552),(585,1842023930479960068),(586,4685936918815998140457),(594,633901773564531382195749396513),(604,76473450434700800018735264),(607,88520953921552),(608,85768417222709),(609,855785096552456327),(610,490950090522591317),(611,499957289911566423),(612,47830232276999),(614,67102135280663800793243798),(615,3837377684772436910085),(616,8301967182756507205777),(618,391843407708028953),(619,128106796458149),(620,27112357917),(623,6789163015433339699335),(626,36573585126071832366473241),(630,572010484828921881),(653,184665178854596613),(661,37783101318059662709833774),(662,123709890871453),(665,27112415278),(667,33853944789819434383802372),(668,125354795573348),(676,4058752127208975425615),(677,4169432591651232735311),(678,8560320691077354127492),(681,4685909895568966672416),(682,4169432591651031146543),(687,76473413554718499652403228),(688,279791980295349415884060155910),(690,222105241526313),(693,5172640916414933117922786527084631),(696,4169464113549619372064),(697,4575283472122811891761),(706,139103322153086),(727,1824013929413140486),(728,314470924457423677706564067334),(731,8855473053120378626103),(732,14905536733288342437946),(734,140198202359836),(735,9335043355344441573409),(736,99517144965268),(738,1892478),(739,314466089897991985391034695709),(744,70126220505415531538866201),(746,4686022496006420889647),(750,4685909895568966361117),(751,391835709717291015),(762,972895727079120967),(763,213856219611140),(764,53327991848968),(765,216055242866692),(766,572019282331631663),(767,1842018978516606982),(768,314467601276627437511229497369),(769,213858904293420),(770,222652312633348),(771,3318039),(772,127005673848919),(773,99516339626118),(774,1278005),(776,3252489),(777,8560329651540653170743),(778,3350793),(780,3318031),(782,141304224686206),(783,122406949154115208255578133),(784,9445746397716005126301),(785,3350805),(787,3252503),(788,508963937866612781),(789,69826371108897),(790,3350807),(791,37480242588286357592047636),(793,3318043),(795,702609374316797972),(797,626470203840253949153092206737),(798,9371981942711529709673),(799,2064437),(800,126451958227045),(801,69827377741871),(802,508967238012108845),(804,3252519),(805,468396903785209861),(807,3350823),(808,216057927548972),(809,14646976032994075500562),(810,217707194990636),(811,508966138500735024),(812,222105241501740),(813,224854020571180),(816,213861052039244),(817,216060075294796),(818,77380439947316950446899353),(820,9798991877),(821,69822209974304),(822,468400752277233669),(823,68726255427661),(825,1819484488779169821),(826,3350847),(829,3219781),(830,3252549),(831,131952670613609),(832,3318085),(834,3006759),(836,3252551),(837,1044962118283944007),(838,3318087),(840,222657145061452),(841,218259904036963),(842,217709342736460),(843,224307217989731),(844,344402311386043616272021978839704769134621),(845,222108194734179),(848,50583239794765),(849,38386863166017186210103340),(850,3318097),(852,46731727372293),(853,1035897741673111607),(855,3318109),(857,468430992873914404),(860,98531217871284161563254790),(861,77380144799410672119685280),(862,3984965149812410720297),(864,31133160660864922755940356),(865,1139532766214004893),(866,6577152055),(867,572019281996046430),(868,16912711733),(870,200662080077828),(872,125351909728297),(875,1139534415078531225),(876,125352446599209),(877,5131726957612592061352647315783708),(880,139104395952254),(881,67102135271650004267352209),(882,131956697145449),(884,824251651749724292),(885,77380144799411771899838671),(886,140754468741333),(888,11602018592500707399911764189628708605363252101126),(890,8486529178192438960152),(894,2039910),(895,2576143349668360044695623687577641),(899,1892472),(908,8892267488468502978696),(928,9335083946570262364317),(932,990887586070429841),(933,1153061708313116844),(940,689132662241525788),(942,486445391383175204),(945,79792682911547807630409732),(972,1761406),(987,1085469776657350801),(989,1117018059497611305),(990,37480832969667857997201457),(1001,56631359103055),(1002,70126220505421030774726706),(1004,828761848849604741),(1005,4169428057811008667684),(1006,436900846203306001),(1007,69827377741886),(1008,382835107532316694),(1009,571987392802971689),(1010,117108257234972),(1011,572024230469492798),(1012,69825297080375),(1013,67624126308374),(1014,15101321420),(1015,34088551882774),(1016,99516071190662),(1017,84122774159492),(1018,10268893316),(1019,707149264271319181),(1020,8302007711854148894856),(1021,495453140528439366),(1022,119307280253012),(1023,119305065365528),(1024,119307280253024),(1025,38085258954455229361668140),(1026,1013430876733087897),(1027,2039934),(1028,192970331111500),(1029,140204712927452),(1030,238716070226083844),(1031,119307280056404),(1032,4464621033075656753200),(1033,119307280056406),(1034,85772108308513),(1035,8486529217774857560160),(1036,65287897906426778783719557),(1037,3837386693622234521641),(1038,25993934493259411985842180),(1040,76468727523213646588411936),(1041,436893149487693853),(1042,117108257234996),(1043,84122639433780),(1044,55616380669045303128760456),(1045,3320765255823988736044),(1046,2039894),(1047,983126),(1048,117110337872019),(1049,17181941853),(1052,8117288054694513614981),(1053,121510330744989),(1054,833250047327371304),(1055,105015844151461),(1056,1153060609002676381),(1057,8855464059666629992472),(1058,9297843613625530097688),(1060,1013428677844189334),(1061,69825498669118),(1062,77380587521269540660576461),(1063,139103053660317),(1064,1139534415213011077),(1065,959350843269759108),(1066,572019278774345760),(1067,69822679744544),(1068,69822679760934),(1069,86321931657350),(1070,463926291520200745),(1071,2140029502323630850052),(1072,906210496653181138927253831743),(1073,1013428127954239645),(1074,3689754181594427990020),(1076,69822679752751),(1077,468430989786751023),(1078,34088551882790),(1079,4686017992406793510960),(1080,25389360799404313821626372),(1081,101167217746067),(1083,508962286787174438),(1084,69827377856604),(1085,69822679785510),(1086,4464575966839121977352),(1087,572010485164728345),(1088,125906229469337),(1089,901257829432699492432431382569),(1090,218254266122244),(1091,53327991832584),(1092,69826370822199),(1093,131956697178221),(1094,5839134799),(1095,201764276387884),(1096,136901614182452),(1097,563017029805252677),(1098,127005875298344),(1100,382836208453320729),(1102,125350030385157),(1103,125906430894253),(1104,1783455692431409196),(1105,68726725247027),(1106,68725986992148),(1107,14905473675745324285998),(1108,68726725247067),(1110,140202498285725),(1112,382835108740366361),(1113,77379554490089513927573649),(1116,69825297104947),(1117,572008833883758630),(1120,436900846605959197),(1121,47833453879321),(1122,13221199957),(1123,247720521641435143),(1124,113263389155483),(1125,38387896282777701094899756),(1126,238708374114467845),(1127,117656267792479),(1128,139103053717710),(1130,62870636653085369849487502),(1131,8560118009300698333224),(1132,72845455256526777146785932),(1133,139644487065687),(1134,86321730322579),(1135,117108525678739),(1136,136901614051380),(1137,7674552683927042113669),(1138,990912325283455124),(1139,563017031214735452),(1140,33854018585804027250196524),(1141,68725987065885),(1142,4649007398023202455628),(1144,69827377741879),(1145,572025878663061559),(1146,68010194893611054185111712),(1148,1747442840008957956),(1151,68725181227033),(1153,572024230469492830),(1155,495453140528439334),(1158,38387490413869084560539692),(1159,572019281996062758),(1160,4685981958661636407358),(1162,69827377872990),(1163,9445746394417134698656),(1164,7969822190145161576581),(1165,126451958226985),(1166,140204713058533),(1167,968391031027835033),(1171,4685981960860727042096),(1172,8117310574342186369157),(1173,544992186539229222),(1174,3984965149810598518789),(1176,1139534415213011092),(1178,68725181423645),(1179,972894627433619589),(1180,69827377872958),(1181,100066028134454),(1182,138553901416550),(1183,1278077),(1184,2064540),(1185,131949516365865),(1186,125355601207437),(1189,508960089911697440),(1190,7969822190145161560199),(1192,25390246427772384673071110),(1194,1787959290313760772),(1196,1837530776884428881),(1197,76472970819332340091953300),(1199,5704917069),(1200,999917878961037335),(1202,1026939476591673476),(1204,53332018438169),(1206,37480722248671019093557292),(1207,1761334),(1208,15089819488501457166344),(1209,3984965149812410654761),(1212,34088551653395),(1214,53332421550148),(1216,572010485097603104),(1220,4685941425713019543593),(1221,1824027674583752780),(1224,4575053767648745979932),(1225,76472970765289144563531933),(1226,25389360799403214108672004),(1227,1026918033095172228),(1228,30239858483222),(1229,3837377657284981891077),(1230,1783495277937418316),(1231,140754468642973),(1232,139103053717532),(1233,3837386691973973729321),(1234,990910679572979869),(1235,1139529467276206237),(1236,1823973793681547270),(1237,572019281996062790),(1242,563003285440167968),(1244,12147916837),(1245,69827243204646),(1246,468430992672219143),(1247,468430992873758767),(1248,382828510462550021),(1251,3837386691975785865248),(1252,1459212464192790532),(1253,486445941273698372),(1255,468429892825489444),(1256,2515249074903823188992562502352900),(1257,37480832969669508069965873),(1259,563003286044188704),(1260,8523595835),(1261,2039862),(1263,468430992873545735),(1264,141304359002224),(1265,572024229395554336),(1266,4612194982366664065072),(1267,563003284902903825),(1268,117110136406173),(1269,9297978721614351212598),(1270,72845455265533976401526924),(1271,8117490718327281189009),(1273,8892267488468502978700),(1274,117110337872029),(1275,8412548563055132721192),(1276,3837386693622704234528),(1277,1468220762757849127),(1278,33853944789828231550828613),(1279,4706088535477877643381044008779910),(1280,56628540227631),(1281,2089231806845254059076751080964100),(1282,7674638256168252850309),(1284,123709890928846),(1285,572025879736934494),(1286,1139543212715417820),(1287,86322065752196),(1288,65288783476248604302254213),(1289,689131017068421252),(1290,572019281996005438),(1291,7969961814928219381908),(1293,62870636653085369849487496),(1294,2089311044680134223620899460161575),(1295,1085495068914524333),(1296,55616491367525793297211525),(1297,12282159236),(1298,1013430876867567764),(1299,1035925232349929606),(1300,1153060608667295957),(1301,508966138433806372),(1302,52232909922324),(1303,120960776315013),(1304,53327991848980),(1309,76473450434700800018350225),(1310,8302034753247350358097),(1311,1153061708514320574),(1312,139104060350621),(1315,6789163011584847675537),(1316,118761551667348),(1317,53330475032593),(1318,69827176546359),(1319,8302007728900203028615),(1320,1139543212447015076),(1322,69822679785494),(1323,1139543212782297220),(1325,1139529467276009625),(1326,1139528917520195737),(1327,67076786413621),(1328,15944596504596),(1329,7969714099905477402633),(1330,1148541614803345562),(1331,572004985123282969),(1332,508967238012370985),(1333,72845344589573134576918664),(1334,68725986992196),(1335,990910129817165977),(1336,68010047175511386971357332),(1337,1067415241073754160),(1339,1139543212245655772),(1340,1148557009375502556),(1341,1139534415213011140),(1343,30829748465705265861550086),(1344,100617462030484),(1345,1031424932129874068),(1346,140199410892957),(1347,1148550408010178705),(1348,1085497268072390852),(1351,4686022496006420889679),(1352,727940178971584252433408524294),(1353,1842018980395655174),(1355,47832447205383),(1357,69825498636310),(1359,959367338091946117),(1363,9335065929424987136153),(1364,1116994424628510761),(1366,1139472835111821329),(1368,572025879535558743),(1372,2292152472784079615701248995540996),(1373,7674633757517434527889),(1374,1139534415078301844),(1376,69825565777970),(1377,307037240588872628475169177628),(1378,572010484829134927),(1379,544996034964398118),(1380,544992186538844167),(1381,47833453633555),(1382,544994935452770340),(1383,140204712927445),(1385,68725181653069),(1386,454893802491289620),(1387,1837521980522930254),(1388,1139543212245655709),(1389,126455112474729),(1393,454892702778163205),(1394,117110337872025),(1395,136903493329049),(1396,5192910944804581875748044407046296),(1397,34088820334630),(1398,3959873574),(1399,391843405828882440),(1401,51682885181459),(1406,47832447107091),(1407,68727664713805),(1408,13503584176538181550119),(1412,51682885427225),(1413,84122774061188),(1414,131947905556497),(1415,26296165952668867930267652),(1416,139104060448925),(1417,77380144799411770892746909),(1418,508963937866604583),(1420,84023517582450822507331602),(1421,69826371084375),(1422,8302034716959037333646),(1423,572017629976780822),(1424,3763487110841554223108),(1425,38386900045993434027507756),(1427,123709689569425),(1428,53332622811168),(1429,76473044561290229835415580),(1430,30829305680793252013326340),(1431,8486529194685113376822),(1437,17531416839961858464342022),(1440,4058752127205888016406),(1443,15717068780757343856017412),(1444,1783478785128718412),(1445,13503521126143398363185),(1446,8744770122914773704864),(1447,391847256133115929),(1448,3763541157889266212870),(1451,572025879736934462),(1452,382835107062530056),(1454,4685972946511357853718),(1457,51682885427219),(1458,76774980719648479395299361),(1461,4685941425714160394281),(1464,27447959598),(1466,56630687752199),(1467,53330475089945),(1468,68726725238869),(1470,1004372540053184550),(1472,572017632325853239),(1473,572025879736934455),(1474,2576175538225075449395465706487852),(1475,34156176249234388490338350),(1477,140203839586358),(1479,117110270566547),(1481,3837377684775725506565),(1484,8523726907),(1485,51682885640271),(1486,143617668984422448746939432964),(1487,508966138500743209),(1490,1842020078028251140),(1494,391843405828792327),(1495,30829748429675369062522886),(1497,4612235519711716900941),(1498,222109872152620),(1503,554003234286264358),(1504,4685981958661636603942),(1506,240189082819664412155060797484),(1507,14647106637931078631428),(1509,468430992672546863),(1510,14647097629632178044934),(1513,1783494178157273166),(1515,98531291680769657035685929),(1516,217711691284524),(1517,508963938873499696),(1520,62126567923729),(1527,7305658334849832984711),(1529,5839118358),(1531,9482765964655509372982),(1532,549495784153169959),(1536,56630687481863),(1542,140197933531160),(1544,139104395993245),(1546,123153758814262),(1550,53882311630898),(1553,572025878461669447),(1554,69827377684559),(1558,12839492374438441771036),(1565,3837138962656105013265),(1568,1499262),(1569,1032246),(1573,2089062),(1575,1032294),(1578,98530332310453589293457414),(1579,140202765713462),(1582,4685936904520669257750),(1584,2089014),(1596,3763586205431351590988),(1604,1824012829767278596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751601 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e140a8c527173d 0x1434016807b01ea 0x3d624b80230e8a 0x71e43b824f0a65) (w 0x12fc0e387590abd 0x1e1413f83b90666 0x119c23580910d22 0x8c3a2806100f6)) (q (w 0xb407a849d092e 0x1841da878480c3 0x8c016807b01ea 0x1641b3402d892e) (w 0x108c28d8b9b00b3 0x2ca425184a70e4a 0xefa030c1970bba 0x1a745d284a9029e))) (q (q (w 0x166330836700b2 0x16ec2f088db00c1 0xb43a284970046 0x146c5cd805880c3) (w 0x108c34c8b290e3e 0x2ca425184a7083a 0x3d60cb850d0b76 0x92e38f851b00b1)) (q (w 0x2f5c6068ba507e5 0x95c1068ac7037e 0x20ac3448673049e 0x11ac5a4869106ce) (w 0xbd4181833308ce 0x92c0cb827f0a1a 0x119c23581970b76 0x64c3c240f581ea)))) (q (q (q (w 0x65c03085f301ea 0x1d1424b80230b4e 0x15b436d8061805a 0x1c9419685d881eb) (w 0x129c250819d0822 0x92e0168712837f 0x220c4a880150d99 0xbf430487c510ba)) (q (w 0x93e04885bb0546 0x694384827d1875 0xabc0da894502f6 0x1cfc127876501f6) (w 0x12dc13a88a6849f 0xcdc37882a10b22 0x93c4ec884b1636 0x104412581090206))) (q (q (w 0x18428684a3083a 0x6fc1f783f10086 0x125c01185e101ea 0x6fe3a2802d0ada) (w 0x674392832d1095 0x178401680f5037e 0x93a07ac4970046 0x1c941fa81070206)) (q (w 0x129c562841d072e 0xb43a2850d0946 0x8c2f0856d00c2 0x15220dfc0f5092e) (w 0x264c304871d0ab6 0x6340ce87250e16 0x1d1428680f5037e 0x8c2f08061005a))))) (q (q (q (q (w 0xdc435e40f5892e 0x264c250870f06ea 0x674392870b0dfe 0x3d41b08b29031a) (w 0x18401687450a1a 0x125c01185e10ada 0x4ec3de892c81eb 0x143402c805d1336)) (q (w 0x6f44f4876480b3 0xdc426941bf836a 0xa4c125c4a906ea 0x1cfc0ce8059037e) (w 0x11b423584670e4a 0x16ec2b685e101ea 0x143424b80230122 0x3d6030802d0e8a))) (q (q (w 0x1c7c1f881091715 0x169c07a85f3005a 0x272a0dfc4970046 0x40c3418b211392) (w 0xfc45d285230086 0x2bc4cd85cb07de 0x24425184a7083a 0x3032057c27f0a1a)) (q (w 0x1824387871d1036 0x6340ce870b0482 0xb428681bf015e 0x17cc2e7874500c2) (w 0x125c01185a701ea 0x6944c98608815f 0xecc3fd87030f82 0x67425383970736)))) (q (q (q (w 0x1c720dfc7390e3e 0x6340ce870b0ad6 0x6fc1d8854b094e 0x125c01185a70be6) (w 0x5461da8150837f 0x1d1428681bf015d 0x2be07a8061005a 0x16638f819d00b1)) (q (w 0x6944c981c70e1d 0x6fe38586ef0d22 0x2724186852912e5 0x1a4433e8667038e) (w 0x119c2358b490cc2 0x12a40df899b05c6 0x2ab412e827f0666 0x11ac286802d00b2))) (q (q (w 0x119c030874501ea 0x6fe2dd8091015e 0x1c2c06d82410e1d 0x6fc0c6819d093a) (w 0x14342dd80590d22 0x17cc3a28061005a 0x125c01185a701ea 0x166057846708d6)) (q (w 0x6d40de89e90ec1 0x2bc4e7824a815f 0x54439c871f033a 0xb403080f500b2) (w 0x171a016c7450a1a 0x1e0202cc19708da 0x11b42a9402d805a 0xfc4083823e80c3)))))) (q (q (q (q (q (w 0x14f42e540af88da 0x3d605a859081b7 0x54623384230945 0xbd432d896d083d) (w 0x25641d883330606 0x6f659484a704fe 0x6f43c280590c39 0x1660a885bb1652)) (q (w 0x64c348867318c1 0x11ac3c585e10f0a 0x8c3a2805908da 0x54401684bb092e) (w 0x125c4f0802280b3 0x128c20e80da837b 0x169c0de85f3005a 0x6f446d84970046))) (q (q (w 0xc24046815a837b 0x3fc1b680e702aa 0x29040bb83f10a8e 0x6bc199840d061e) (w 0x1bdc13f8ac301de 0x10741d887450e5a 0x16ec25184a71652 0x2ab402c802d0122)) (q (w 0x8c2d3856d0be6 0x6220adc1bd092e 0x22c21e81bf8fe6 0x3bc1b58749064e) (w 0x12fc39686f708be 0x17cc556815b08ca 0x8c2d381bd0ada 0x1e120adc059092e)))) (q (q (q (w 0x154c3c5407b80f6 0x2ca404885bb04ba 0x2bc4d38756837b 0x102c389872d0f16) (w 0x129c24b85a707d6 0x1e142f084a3037a 0x1640ad84970046 0x174336802080b3)) (q (w 0x17ec19e82370466 0xc7c338867b0ca2 0x95c38981030212 0xfbc29180430aee) (w 0xccc17185cb07e2 0x17cc2e7874504fe 0x2ca420e80590ada 0x8c2d380910946))) (q (q (w 0x56c01684bb092e 0x15dc0f18b008043 0x19d436e831f041a 0x1a4411082330472) (w 0xed4171844912b2 0x1ec13f83331042 0x11b423584670e8a 0x125c01185bb0042)) (q (w 0x8f2010c02d0976 0xa2408d88df02c2 0x3bc3a48767044e 0x1cb437b839f08be) (w 0x65c0c683eb0f16 0x8c2f08021033e 0x6fa02cc785092e 0x172c2a380e70612))))) (q (q (q (q (w 0xc9c2df83af11c6 0x63437b87490116 0x125c2b685f3033e 0x65c39680ef0b4e) (w 0x8402c84970046 0x840cb89a1005a 0x1660ce8712805b 0x840ce802d0e25)) (q (w 0x1e2c1cf82ec8043 0x8c2f0856d15b6 0x8433f8021092e 0x128c20e86e08043) (w 0x1e2c25283568047 0x104a011c0230c3a 0x8a016c0ef1576 0x310c011c56d073e))) (q (q (w 0x2be303853280f7 0xbf42c884e91195 0x10c057810f016a 0x2c6c1f883ef0632) (w 0xbfc12e85b31096 0x128c2a9856d0256 0x2b943ab40af9652 0x2bc102883d01cf)) (q (w 0x8401185bb0122 0xaac3ab407b80f6 0x1cb40778a46815f 0x1d9c168811b0dee) (w 0x1ec087c197033e 0x1cb2011c0210046 0x12fc016c6f7005a 0x8417f87850772)))) (q (q (q (w 0x107425383af0046 0x17043ab407b8946 0x1a440b284d882b7 0x5443c283b1037b) (w 0x56a0dfcb29094e 0x24403d81bf0eb2 0x20a203dc0230042 0x1bdc39682d100e2)) (q (w 0x1f941f880ff0ece 0x56e25387850772 0x1bdc168811b148d 0xee417f88270ece) (w 0x129c03d815b0f0a 0x1ee01180210122 0x56e37b863b0e59 0x2c54500849f0d71))) (q (q (w 0x1814436868f0a66 0xdc571832d0926 0x1d640068735052a 0x2ec07980e301de) (w 0x65c3c2819f02b6 0x634011809116c6 0x8403d810f00f6 0x29e41cf878a8047)) (q (w 0x6fc0adc56d00f7 0x65c01184a3083a 0x1bdc0d7802c837f 0x1074396815b161a) (w 0x8425384a3075e 0x5a41488286838f 0xe7c3c5861d14f2 0x842dd856d033e))))))) (q (q (q (q (q (q (w 0x5a601181bf038e 0x3408c81f300d1 0x28c1d2807d06d6 0x1d24045828507a2) (w 0x3bc01686f700e2 0x5a44d0819f0e5a 0x125c0df81c7031a 0x209a051c0230042)) (q (w 0xbfc3ab416985fe 0x1d9c04881691506 0x5a601080230146 0x6fe08d81f10e81) (w 0x1d9c16881690e5a 0x8c01084a3083a 0x84051810f0146 0x1d5c413832e8047))) (q (q (w 0x42e0858bc68147 0x96a0b4c2d513e9 0x7ce13381c781fe 0x1b7c2fd864f04d9) (w 0x12dc10484070daa 0xdfc14984cb0382 0x15d43c0825d06f2 0xbfc3c2825d06fe)) (q (w 0x81404885bb06ae 0x119c235846d0042 0x826254841d0046 0x23419381f30311) (w 0x9a437b836d0826 0x15ec07786c30a9e 0xdfc25f872d0aea 0x1e1412e8aad06de)))) (q (q (q (w 0x1074104891d05fe 0x119404885bb0952 0xa54011846708d6 0x8262f082d683e7) (w 0xed40b286910a65 0x11ac0f982090f0a 0xada0f9c02308ce 0xe9a104c1f30bc2)) (q (w 0xa141e88189038e 0x1c411383270116 0x3bc37b802d0826 0x67c104872d08be) (w 0xa540f9818d032e 0x8c2328021092e 0x1d5c41385c0805b 0x64c0de41c78122))) (q (q (w 0xb40e380208327 0x5a60b4872c805b 0x8c236802d0f15 0x8c236878b18c2) (w 0x15d41bf825c8047 0xe5c21189d0805b 0x129c2518b2907ea 0x2d241db8822838f)) (q (w 0x17ec3078063038e 0x2f600880bd110a 0x1c4a0e3c40b134d 0x2fe41f941f38046) (w 0x18141f884670b72 0xc541888bad165a 0x4e415f80cd017e 0x7cc0848a31169e))))) (q (q (q (q (w 0x173c01082050b76 0x8260118059052a 0x2d8c25181671329 0x16ec05e41678022) (w 0x8de09c8021040a 0x178451f88d106ad 0x1d840e38738847b 0x26544bc830f047a)) (q (w 0x125c2d383eb046e 0x28c409c8bad0022 0x8c10481f30212 0x13bc2de42378122) (w 0x2ae401684a8847b 0xfcc3ab81c7047a 0x2ab405e899515fa 0x59c2358467046e))) (q (q (w 0x28c409c8bad0022 0xfac2dd81f30212 0x81424b85a70122 0xb610480230042) (w 0x65c38781c70e15 0xfac104802d033a 0xb601184970b4e 0x7cc05ec4ed0f15)) (q (w 0x59e3b3802d805a 0x4ec248805b0d81 0x3261a780c902a2 0x1e2a0a8c59f02cd) (w 0x3245618107047e 0x129c59483f10206 0x128c2dd8091069e 0x23340e084ce8193)))) (q (q (q (w 0x32606481f28383 0x2b0c20889030f15 0x1f4c1f780c905fe 0x129c59480910b76) (w 0x1e0c0a887570946 0x54446d80230c12 0x1604374821c8047 0x172c02b85f30afe)) (q (w 0x2ec074813b0b92 0x169c1658a9f1502 0x128c20e8167092e 0x8c0f9802102a2) (w 0x148c4dc8acc8193 0x58426141678b96 0xaa407481c9001a 0x71e1658a9f1502))) (q (q (w 0x32423681510ef2 0x8e011802d0042 0xb6009801509a5 0x8e0f9819d0045) (w 0x166c011891d081d 0x54610780228193 0x5420f9c6e50045 0x2cba064c0c90b36)) (q (w 0x140c271863d073e 0x10740ad87668413 0x8c10488db0946 0x32e06480230196) (w 0x13ec14a87d50f15 0x103c0adc7670046 0x1f12104c0c90046 0x1cfa11bc771073e)))))) (q (q (q (q (q (w 0xa543ea82ff1482 0x8dc3b3802309f6 0x32c06482090a7a 0x184c3af42098ada) (w 0x13ec10487550eca 0x32e06580c90046 0x32c0a880c902b5 0x220438940c98eae)) (q (w 0x138c010840f0197 0x1784191415b8046 0x82405e815a8413 0x8da05ec7670192) (w 0x184c3c5415b8ada 0x8240ad802309f6 0x171205ec767017a 0x7cc0a880cb09da))) (q (q (w 0x32405e87670042 0x1cb422f807a817b 0x2f420781970ada 0x43c388407b8046) (w 0x2f4010807b033a 0xa543ea85c480f7 0x1d9c01184fb0eae 0x169c1d440c980f6)) (q (w 0x267c3928711092e 0x3240b4870b0b36 0x840ce819700f6 0x7d437b407b817a) (w 0x3242f985c88193 0x169c396845f01de 0x83c0cf8197092e 0x84011807b017a)))) (q (q (q (w 0x182406588428193 0x1ec0ce820f0192 0x1ee0118021017a 0x8a05ec4c71635) (w 0xbfc05140c9881e 0x1cb422f81be8147 0xb4415980910146 0x28e010807b0192)) (q (w 0x2ca456180bd0f05 0x11b403084a3094e 0x167c3c582ff00b2 0x2442dd87570146) (w 0x32404b807b0046 0x1ec2d1807b0042 0x8e2f586ec8043 0x29da02cc0210efd))) (q (q (w 0x8c02c406188a2 0x202c063878a8047 0x11443a2878504fe 0x287203dc0590046) (w 0x26ac2798b1b1732 0x154410385290a4e 0x1e143c0878b096e 0x178c011867f0e8a)) (q (w 0x25b2051c05900f6 0x29a41ba888d0472 0x154413f8b1b10de 0x12ec3a287850f16) (w 0x16ec03d85e30146 0x1ee02c80230cfe 0x1e0a051c9a909b1 0x2f841de407b80f6))))) (q (q (q (q (w 0x1a443318bb50d3e 0x15dc2bc85290a4e 0x2c5429382f8817b 0xfb458f40c78aea) (w 0x32e18b878a8193 0x15444d580c91429 0x2b3c065878b0f0a 0x13c2064c05906d2)) (q (w 0x176c065c58b07da 0x154418b8b1f0bae 0xda456787b90f7e 0x32638980590192) (w 0x43e02c83690e25 0x524071c0e30485 0x6ac08d80651232 0x56e168840102a3))) (q (q (w 0x16403d8acf0ef2 0x5120b4c7130192 0xb4408f891910a6 0x10043b381ab0236) (w 0x28f4063411f861e 0x241c58d835108ca 0x26ac50a854b0356 0x47c0ad87730aa2)) (q (w 0x31e2288401040a 0x31c3b782d102a1 0x9ec43740c78802 0x2c6c1a88b3b170e) (w 0x15444d5854b120e 0x1c4a08fc3190626 0x3240878169018e 0x1bd2063c05900f6)))) (q (q (q (w 0x164063821706d2 0x32662e88c2818f 0x1052087c109062e 0x54648387fb06a2) (w 0xfba0adc3190626 0x174c0a8416989de 0x217a0a8c3190626 0x157417e8ac90206)) (q (w 0x6fe2ed89d907e2 0x22e40df80cd15c5 0x7ce2c28058837f 0xd441f881031019) (w 0x43c0ad816909ea 0x7020adc319096e 0x43c0a8815b065a 0xcb426a4151896e))) (q (q (w 0x29820adc7b518ae 0x3ec0b341698146 0x2dd40b4416788be 0x1ccc62b81c18212) (w 0x2f2c0ad875b02ce 0x56e01087b5096e 0x7043ad81670e65 0x8425b8555169e)) (q (w 0x56c01087af182a 0x31c01182170b0a 0x1eac56787be82b7 0x2cea0adc02102b6) (w 0xd4417e80bd137e 0x15444d5890703a2 0x6fc23984710f0a 0x43c102802102a2)))))))) (q (q (q (q (q (q (q (w 0x81408f878482a3 0x71c3b0411f821e 0x26fc2b041678ee6 0x241c0e88351017a) (w 0x15442a589ab1636 0x840a8811f02ce 0x56c3c0810f040a 0x1ec0638023042e)) (q (w 0x31e0838c00817b 0x15443f380cb1429 0x32e18b8a550f0a 0x51448c80e30ff1) (w 0x6ac3b3811b05a2 0x1840f984010196 0x32e03d80bd00b2 0x9ec331852f10dd))) (q (q (w 0x38e0f58b3b0c8e 0x1dfa065c0cb0e25 0x1d5a08fc20f00c2 0x8408f80cb100a) (w 0x1c4c05e805908a2 0x1b2c19584628197 0x1f9c17e82f30c06 0xbcc07184f30b16)) (q (w 0x7542fe411f8aa2 0x47c0a8c22104e2 0x47e2a88b1b069e 0x11cc0adc31901c5) (w 0x13c42c586c70fce 0x2c6c179811f09ee 0x299c3c28551018e 0x12ec10285bb03e6)))) (q (q (q (w 0x1ec05e805900c2 0xcbc3ab411f8196 0x1d5c07d872c837f 0x38a0e0c0bb14c2) (w 0xfb40a88bc113b2 0x38e2a88b1b069e 0x1f9c239831302b5 0x13dc278858b0d8e)) (q (w 0x2c6c0df81c101c6 0x43c0b38551018e 0x8142dd811f03e6 0x2f402c80610976) (w 0x18410780cb00f6 0x1e0c030c0bd00b2 0x2f60d3848e80f7 0x1742063c38102d1))) (q (q (w 0x2b3c02c40cb862e 0x38e03d802103ae 0x1cb2087c0590dae 0x43c389411f8322) (w 0x544065858482a3 0x8c290805900f6 0x59e621815b8b4e 0xbd419b82e90419)) (q (w 0x1e140c8827f0606 0xabc0da895b0e5a 0x56c0a881670e8a 0x164071807b09c6) (w 0x18dc176415b8046 0x2ec07d871302cf 0x43c071807b02b6 0x56e0118784821f))))) (q (q (q (q (w 0x42439f8191018d 0x5a618a859b018f 0x5a4530827102c5 0x202c05e873f018e) (w 0x164228807b02b6 0x2f60a881090046 0x1ec05e82150195 0xbb40a8810f01c6)) (q (w 0x3ec0b340bd80f6 0x1ec0a880bd0176 0x8c37240bd81c6 0x2b3c0414023817a) (w 0x1e2a010c07b0042 0x29dc405878510aa 0xb844fa872d0322 0x1d1422885a70566))) (q (q (w 0x8417686d70e26 0x8602c802300f6 0x25c041c0cb0ecd 0x1b5c389859b0f16) (w 0x164010851301c6 0x1e1c010c07b0046 0xa0c301865c8047 0x1ee27689da80b3)) (q (w 0x2f64fa85a9134d 0x832063c06d1615 0x76c5ce40e38026 0x14942858576821f) (w 0x56e0f3890682a3 0x17220b1c0210ef5 0x2efc2eb4167888a 0x6fe24184b082d3)))) (q (q (q (w 0x176a0e0c3a506d9 0x22b20e3c46f0aae 0x1a2c1f741d58896 0x4409a41eb922a) (w 0xd4446140118272 0xc1417b8b2283e7 0x81e1828bd883eb 0x5144a680c70ded)) (q (w 0x10841b340c78296 0xec01e84f4842b 0x124210bcac90272 0x2892110c26f04e2) (w 0x2664199423781f6 0xa6c01d885e8473 0xaf416080110272 0x1da211ec9790472))) (q (q (w 0x14ea11fc76b0122 0xaaa120c65b0da6 0x90e15183070eb2 0x92e04880210f1d) (w 0x93e1a986890ca9 0x6e43ae82310419 0x8c640484748373 0x1a12dc317163d)) (q (w 0x1e14a80c501ae 0xd7a06bc0c51799 0x27ec278425d874a 0x1084454426789e6) (w 0x9c622983e884db 0x249a13ac385095d 0xa26292828789fa 0x4da11bc453046d)))))) (q (q (q (q (q (w 0x4a437142938076 0xff408e88488543 0x3040678604856f 0x9c6200827085af) (w 0x2e24381ab0015 0xb865ed85571229 0xb8e25b8bcb13f1 0xba652484d707c9)) (q (w 0x24417cc42b0fa1 0xc3613f87da8613 0xefa189c44f0d75 0xc7e25484a30732) (w 0x16aa191c1a306d5 0x86a193c5ed0a2e 0x296c3e8421b8052 0xcbe18082ff0e7e))) (q (q (w 0x482138c0ef04e1 0x114c1f141218906 0x10ac56984a8867b 0x10cc3ac83e2869f) (w 0x110a1abc3d5083a 0x1fb433284af0786 0x17b40d584050626 0x97612e83f686bf)) (q (w 0xd8629284fd1395 0x17621b4c29b021d 0x694150436b90c2 0x3ce07989368543) (w 0xdde11e822f0665 0x292a1bfc19d062e 0x15440b44381862e 0x1c4a1cbc317070b)))) (q (q (q (w 0xe7e3ab872d01da 0xe963a882db0e45 0x2334066801304a9 0xea600a833e874f) (w 0xefe30186cb0a69 0xf4622083630875 0x1df21f2c3070e5d 0x11fc58e43e98036)) (q (w 0x74c15743ed82ae 0xfbe22d85ca83a7 0x1c5a1fac0210ef9 0x1df2203c7150122) (w 0x19fc3c3440d8122 0x1e5c04887a48823 0xb9621282e48827 0xb0208cc1190831))) (q (q (w 0x105608488c309ce 0x10665a58869111d 0xb4e0d5840505a5 0x18220fc155030d) (w 0x6bc41c406189c6 0x10c60d684d08847 0x1b8a219c5e90dd9 0x14040dc443b834a)) (q (w 0x8e618a82388373 0x85a110c22104f1 0x65c0c9421789fe 0x2de44fe83d88327) (w 0x188213cc363084a 0x79221ec44708fe 0x180221fcaff184a 0x105600d8317082a))))) (q (q (q (q (w 0x7d2220c58d15fd 0x110e34884770aba 0x1b02222c4c71229 0x33c06082bf0882) (w 0x9e41f9818f09ce 0x9e2060c1090036 0x6c2128b79098a 0x7942628878831f)) (q (w 0x2e942ff8372857f 0xb141014441820e 0x240148219043e 0x72c2c483c9068e) (w 0x103c1468541046a 0x13ec113859b15b6 0x17943a541cb8bca 0x6c1ea81cb0912))) (q (q (w 0x111c14b82548407 0x73c3ab815914ca 0x1d9c2078adb036a 0xdb42b482290b3e) (w 0x72c2cd82030ace 0x27fa0acc01b07aa 0xd1c014857d0012 0x13ec0ac84dd09b6)) (q (w 0x166c2078adb0b3e 0x80c2b4801b07aa 0x12ac0d584088053 0xf241f585a70962) (w 0xf5424480290bca 0x1d5c06a825482b3 0x1cb427081b5039e 0x14fc0ac84570712)))) (q (q (q (w 0x2b6c20787670052 0x6c27d859f0b36 0x1d5c46281308053 0x1b942d38411126a) (w 0xaba06ac439041e 0xa543ab81cf0c16 0x56637285a70822 0x6c014859b041d)) (q (w 0x2f4c0a684168053 0x1a6c34986330d22 0x56415d85910636 0x138c25d81d915fa) (w 0x168c3b3872d0b5a 0x2443c4820f0dca 0x31e42c841cb8036 0x7ac23881590407))) (q (q (w 0x13ec2d187670396 0x83c27186e50976 0x16b457f80d50e5a 0x6c0488789184a) (w 0x4c40e7854c81ab 0x80c14a82ec8263 0x7ac23881310eae 0x309406a800903f6)) (q (w 0x12ec27185ad15fe 0x1b9410787890f16 0x169c04883d50822 0x1e2206ac01b09f6) (w 0x63402941318122 0x106427c82470666 0x2934182854f11d2 0x16b415984e3062e))))))) (q (q (q (q (q (q (w 0x119423882030536 0x16b40f58c2515fe 0x15b4271801b09f6 0xa4048878901aa) (w 0x2d9419940538976 0x2164232829b0832 0xc5c4788a4d060a 0x764028804d03fe)) (q (w 0xa406a856d00a6 0xacc61285ad09c6 0xdaa026c0910f12 0xbb2028c6df05d6) (w 0x136014878b009a 0x137c029c2d50ead 0x34c01b80bb1526 0x12f407a888482b3))) (q (q (w 0x69c0ac83dd113a 0x10e4220872d0e26 0xafc34a836707e6 0x3094238878116a2) (w 0x7ec2d68aff03d6 0x13406987890f16 0x6c27d8091006e 0xfca01bc4e30052)) (q (w 0x1a545a88885016a 0x2d608682ec809b 0x1e404f83310139 0x3ac211817b0dee) (w 0x4dc3898323001a 0x2d41f9803f007a 0x227425e8591009a 0x10743c084e307ba)))) (q (q (q (w 0xeec15f84390e5a 0x2bfc0c786630d3e 0x1e24612856d0b5a 0x36201fc0910036) (w 0x1e600080050602 0x13ec03c85a30105 0x69c01f86610c36 0x2bfc15f84390e5a)) (q (w 0x30942b6818f0b5a 0x6c3c580910f12 0x125c01480d5006e 0x20e191866880f3) (w 0x17fc1f98713168e 0xfc03c8b511526 0x107421c872d034e 0x125c0c782bf06ce))) (q (q (w 0xdc27180d50ada 0x1e2c61285ad15fe 0x24400d87890052 0x1e611584cc807f) (w 0x163c06c8a5f05d9 0x80c311843907ba 0x2bfc02881e510ca 0x1e2c13c85ad184a)) (q (w 0x138c01480d50ada 0x4002803f0976 0x1e2c20a82ec80a3 0xfc25d802900a2) (w 0x2d4446182ec80a3 0x9e42d68c2515fe 0xa406a856d0f16 0x14401f84bb09c6))))) (q (q (q (q (w 0x134041872c813b 0xafc101841d0872 0x1c4c2d68c2515fe 0x14404e878b04f2) (w 0xa406a856d0036 0xfc25d803709c6 0x77201bc0910f12 0x2b6c0608767012e)) (q (w 0x19043c1840f1236 0x1e2401480d50ada 0xfe00d80370122 0x46c0f880790885) (w 0x69c2328adb05a2 0x10e43968783088a 0x30942d68aff057e 0x3542b6864104f2))) (q (q (w 0x2443c480290f16 0xfc389801b006e 0x146612830a809b 0x88c26f821b0019) (w 0x1d5c1cf82d5039e 0xc8c026876700a2 0x1cb40d3803f0e26 0x9e415f841d0872)) (q (w 0x1e242d68aff184a 0x2b6c207878b0c82 0xa406a856d006e 0xa600d809109f6) (w 0xe7a01bc45902f5 0x1d5c16c82ab060e 0x2443c4812b0602 0x169c573882f0ef6)))) (q (q (q (w 0x1e0c5c189da807f 0xfc3ab404d8b2a 0x1462f58a28807f 0xb0203cc7070f05) (w 0x201c3c3408383c6 0x120c13a8916813b 0x5240258120813f 0x47415b83fd0356)) (q (w 0x2d61e789ec8097 0x30604880210f25 0x308a069ca2d0461 0x18439e40d5873a) (w 0x6743b140618e5e 0x27c0e0891681b3 0x3d60f18396813f 0x84203bc55100ed))) (q (q (w 0x1414493405f80be 0x55c223841a821b 0x51450887f48243 0x70601c84c882b3) (w 0x4d208cc1a90231 0x19cc30289a90202 0x64a0e5c1910a36 0x4ec02d8283038e)) (q (w 0x180c30289a90cba 0x215c425886909b2 0xbd418181050202 0x64e18b819d06fe) (w 0x1f0a0e3c3a71019 0x72c0c941dd8b42 0x13b40ee87a68327 0xdfc08281928397)))))) (q (q (q (q (q (w 0x17cc41984a88327 0x1b7c5a5856d12b2 0x2e6404d81ed0c9e 0x72c4c882e715da) (w 0x212c2e785a7092e 0xdfc08281c7045e 0xc5c4bc885710d2 0x7762718193033a)) (q (w 0x20ac295842f0b85 0x24e417b809b0832 0x138c0ee81e58b5a 0x8bc18b884b10d2) (w 0x7920eec19d10ae 0x8bc18b884b10d2 0xd64034870083cb 0xdbc5a5836d0502))) (q (q (w 0x193c00686630dbe 0x2cb40f6800f0c8e 0x2bb45cc809b03b2 0x72c4c8848b05ce) (w 0x1cdc3a6812503ca 0x212c27687a10ebe 0x4140e380ff045e 0x25e442b886906fe)) (q (w 0x7740c9819d062e 0x1a622f83e6801f 0x190a0e3c4ff1395 0x198447c41cb88da) (w 0x7960ce89b483bb 0x7ae292826d12b1 0x19620f8c28f0f6d 0x68c0a541fb85ae)))) (q (q (q (w 0x80e03f88d883ff 0x170a10dc0eb1031 0x87e21784a106ea 0x141c4c489610581) (w 0x2c22111c31703c6 0x13a115c10916ba 0x121423c404f8756 0x9d61ce84f0846b)) (q (w 0x175a13cc3791125 0xa0618b81e31376 0x280a016c02d01b1 0x192c4ca40d98202) (w 0xaae2f5884c852f 0xe4a15fc44b11c9 0x3ca162c3cd0a86 0xa741b440f3827a))) (q (q (w 0xb5623689d6827b 0x962090c47f0241 0x9442ae81e710d6 0x2443ca4251863a) (w 0xe6425442598042 0x96612c87c885b3 0xbae3d480290f35 0xc0e39880290e5d)) (q (w 0x1e72060c0c10f41 0xdec1d4424b8496 0x2e12185cacd0d66 0x18243be431b885e) (w 0xd1e4c580b6863b 0x1c4a1acc3cb0969 0xc1432d4369807e 0x286050875686d7))))) (q (q (q (q (w 0x28ba1bcc8eb0e55 0x182c397437b9076 0x54613f815086ff 0xe2604888a50f11) (w 0x284a074c0e9055d 0xfc210dc1430436 0xdec4b2439388ce 0x1e020800686f7)) (q (w 0xc5c52a887b054e 0x1c15d4397852a 0xb02003c295057a 0x97a09ec2bd027a) (w 0x6a40ac425f823a 0xeae478878a82b3 0x1e2a1ddc3810df1 0x65c39643cd90ae))) (q (q (w 0xfc6213878887cf 0x1cc2208c8f30f11 0x6cc1ac4415860e 0x5d403e83d28367) (w 0xe8411843599192 0x105e21a88e687a7 0x14aa206c40d0f11 0x40451844198aae)) (q (w 0xc76151831c8837 0x1df2211cbaf10b1 0x25bc3be44278b42 0xd461a885b08873) (w 0x2812186c1e30619 0xd0c1f041f183e2 0xbe01787568687 0x12cc25a84851411)))) (q (q (q (w 0xf0c504847c87c3 0x7ea189c31307c2 0x1d5a0fdc1e703d2 0x3ec3ab4237846e) (w 0xc4e0d5831281f7 0x1d5a155c3c90555 0x108425140ed81da 0xdfc04488d48787)) (q (w 0x7243ab437f8e5e 0xaa615487568393 0x1d5a156c2ad0ead 0xb3c3ab43e18fb2) (w 0xabe1578756859f 0x1d5a07bc0f70ead 0x3f43ab40e581ca 0x7360e6875681fb))) (q (q (w 0x1d5a165c2cb0ead 0x73c3ab42cd859a 0xb7e15182de839f 0x1d5a16ec2a305b9) (w 0x247c3ab4025804a 0x49609287568843 0x1d5a220c9f50ead 0x227c3ab444393ee)) (q (w 0x11265538756888b 0x1d5a225c7f10ead 0x45c3ab444f94de 0x116e4398756822f) (w 0x1d5a04bc0970ead 0xc43ab42b18562 0x75e15181d68063 0x1d5a121c2430ead))))))))) (q (q (q (q (q (q (q (q (w 0x20c43ab40bd817a 0x118e50f87568547 0x1d5a0e9c1d30ead 0x1a43ab44678c16) (w 0x3a6074875680d3 0x1d5a0acc1590ead 0xdfc3ab4477934a 0x5600a83dc86ff)) (q (w 0x16b42eb83d30fbd 0xd0e1fc834287a7 0xdaa19ec4010679 0x69c589436b85ee) (w 0x8ae1158b4088f3 0x11f615d858f1345 0x1444288a5714f5 0x11f60f1847c80a3))) (q (q (w 0x123a181c3030e75 0x14dc5bc448581f6 0x2384156436386c6 0xa74088448f85d2) (w 0x11f442c82c10086 0x23a431381e30a0e 0x8aa23ec3170caa 0x8ae084850703c6)) (q (w 0x221425389e71691 0x124e02e88868923 0x2ca18dc31b10fd 0xf0a24eca8700fa) (w 0x11744f743c388d2 0x1160228b3a88bb 0x5ea250c27b0c89 0x1a0bdc07d01ee)))) (q (q (q (w 0x1a1c133400781a2 0x7442eb86510b16 0x9141248bbe83a3 0x13e0278188894b) (w 0x10643680410fdd 0x2dda255c8f30261 0x18c5da8b7104de 0x4ec17e83730072)) (q (w 0x9be0ce80d10fc2 0x22ca1b9c8ff0261 0x1045d744b5890e 0x116c017800c897b) (w 0x2c8a261c2cb0986 0x282c5d98b990632 0x16b4182855116ae 0x131e04b8744898b))) (q (q (w 0x40608081050bed 0x1ea2264c9eb0ed1 0x1daa267c79b0122 0x13463b687690052) (w 0x19aa269c05d0275 0xf0c1b3836b048a 0x13562d6819f13ce 0x1cb20e7c1cf0e89)) (q (w 0x2a1226bc77b085a 0x137e38c8a871436 0x6a270c50f0035 0x140c00d44e78a0e) (w 0x1ae035874489ef 0xdb219ec0ef0679 0x22450744f994d6 0x23a20c2c189030a))))) (q (q (q (q (w 0x146e52681898742 0x902290c58d1172 0x7bc109424186ea 0xbdc130815083df) (w 0x1c1401486f88427 0xc0c0ca82618df6 0x19c2cc80af104a 0x656166800b0096)) (q (w 0x149e24b80291025 0x149c20983070f99 0xb4c4128303104e 0x12c0ca81410292) (w 0x46c166818d0016 0x125c29388008017 0x112c03284010ef6 0x2ba005c2cd0016))) (q (q (w 0x1dfc00580ed059a 0x65c095839e8017 0x2e166800b015e 0xdb40b683cb0149) (w 0xb1c02484310302 0xdfa024c0890242 0xaa4014883f164e 0xb240b083210efa)) (q (w 0x1c4c0cc82610092 0x3dc0728a23001a 0x16940908441015e 0x169c0ae800b031a) (w 0x940be81728097 0x11043c7402580fa 0x1c4c0ce879d0036 0x196025800b0b4a)))) (q (q (q (w 0x19440b80970265 0x12c389819d0b46 0x1664390404b8016 0x2c0258095033a) (w 0xf2c29683588097 0x1f450280b5078a 0x196006808b01ee 0x63451180f70049)) (q (w 0x2c38940258096 0x94045c3d700fb 0xf8422d800c804b 0x2374032409582c2) (w 0xb242618201144e 0x19623380950b46 0x1261648049015d 0xa2c46a89970551))) (q (q (w 0x2c9c0248161088a 0x194004808907da 0x63402580250116 0x1cec0c887208013) (w 0x1c4c004811e804b 0x47c03e40098016 0x11642a28a0c8093 0x104c07d87488097)) (q (w 0x74c24240658e0a 0xa43be409581f6 0x194052c77b012f 0x25411384590b4a) (w 0x24167818d0096 0x12e024807d0332 0x11fc1b685470b95 0x116413084310876)))))) (q (q (q (q (q (w 0x151c1f7406582c2 0xafc013809306da 0x49c22c806501f6 0x294209402782c2) (w 0x283a013c027090a 0xdc15781770056 0x9a015c45908ce 0x12c608802b0b4a)) (q (w 0x66400482cf031a 0x5d2013c04900fa 0x99407b82a100fe 0x4a42238157001a) (w 0x5ea015c483024a 0x2cc04480730a5a 0xf3c14782030156 0x1bdc24182a100fe))) (q (q (w 0x63402481990016 0xde03e80090596 0x2cc0bf852d02f1 0x58403f828f0406) (w 0x27cc114404b879e 0x1fb410182f10102 0x3451181850112 0x19602583cf02f6)) (q (w 0x234511841f03e1 0x115c29687ed0862 0x3940bb4073879e 0x1cc032c06502a6) (w 0xdb2025c7050096 0x60a039c1270862 0x3203fc1870586 0x54c0aa807303e2)))) (q (q (q (w 0x234101807f02c2 0xcb43ef846506da 0x115c229878905d6 0x9c1e78065088e) (w 0x12403e81990096 0xdc0c68009059e 0xdb201bc08b0b3e 0x3ec21e804b88ba)) (q (w 0x1240c68453096a 0xb3c2cf80270bde 0x1fa032c0370012 0x340ab847f0112) (w 0x1941e5835906da 0x114c07d8b8f096a 0xdc2f78049031a 0x167c0138009059e))) (q (q (w 0x1fc044802a80cb 0xb3c0ab847f15d2 0xf2c0df84088057 0x14b4015836d0366) (w 0x8ec157402b859e 0x5bc20480a70542 0xf1403f84b302e2 0xac243808d096a)) (q (w 0x17bc024800b031a 0xb3c01380370b3e 0x66437b80650012 0x15bc49c400980fa) (w 0x12c420e832d10f2 0xb12005c18d075e 0x243bf40278696 0x8fa004c07d033a))))) (q (q (q (q (w 0x1a8a015c76b0042 0x152a01bc9e30786 0x4c4030404989fa 0x1960d78a2080c3) (w 0x2372039c5e50469 0xb54098407d8246 0x22605e899e80ff 0x56a045c3010485)) (q (w 0x63c098408d8aba 0x29e12684a4812b 0x52055c5590831 0x12dc10b4015819e) (w 0x2d616d87448167 0x14743a240bd8b56 0x47e146874481cb 0x1d12091c1c90e89))) (q (q (w 0x144c3a241298a32 0x54e28a87448267 0x1d120abc2910e89 0x1c43a2415b850a) (w 0x1be037874480e3 0x1d120b6c1cd0e89 0xb2c3a2416f85a2 0x5ce0fb874482e3)) (q (w 0x1d12029c0530e89 0x8743a241759122 0x5f610c874482f3 0x147a03ac20500e9) (w 0x81416e417f840a 0x60e14d847c8303 0x162073c2cd01cd 0x94c2904059848a)))) (q (q (q (w 0x61615e82c10536 0x2cc1718885040d 0x29341828184830f 0xa9a0c2c5ad062e) (w 0x63e06681370026 0x656564803b16b1 0x12a4253846f15ad 0x18e400181c48367)) (q (w 0xbf430386030222 0x7a4153853305e6 0xa5415d8007057a 0x1c8c0108714837f) (w 0x726035800c838b 0xf601e8043026d 0x2442021c04f07ed 0x1082027ca150bea))) (q (q (w 0x123c2d541cd868a 0x2f20f4c8e1104a 0x216a05ec5e701ca 0x3960a2814900d6) (w 0x5e644a815302f1 0x7c600f801d04a9 0x9cc2b2827715d5 0x22e166808a83ef)) (q (w 0x80618c855d1271 0x2942101c4810dd5 0x32102c129039e 0xaa2035c06b00de) (w 0x1dea037c1710246 0x18a210bc20f07d2 0x167410b4219845e 0x8762ce877c842f))))))) (q (q (q (q (q (q (w 0x48c15842278036 0x8d60e481408247 0x73c26e833514d9 0x24410e423b8252) (w 0x1e24180823a847f 0x85c113840f047e 0x73c02982b0842f 0x1dfc10b877a8477)) (q (w 0x85c014821c842f 0x4b40fd82c0842f 0x85e10b877a83f7 0x48e02981231509) (w 0x85a11fc52309b5 0x45403542178b36 0x231426e41158296 0xb640de4243839e))) (q (q (w 0x6f64a5842d010a 0x25c413b80990665 0x6741d983670d22 0x4cc1214099876e) (w 0x31606283da8267 0x27ba121c5a50ee5 0x24a41574245835e 0xa742c840f781ee)) (q (w 0x4bc31c822c84c3 0x21f2080c64b0202 0x78c5ba830d071e 0xee4248422d84fe) (w 0x8b457e8013033e 0x78c5ba830d10fa 0x203c0a1422d84fe 0x842132c21100ae)))) (q (q (q (w 0x38e15c810b01c6 0x17602e866d15dd 0x2d8c5658bdb06a9 0x9fc0f181e1021e) (w 0xc1413b868d0622 0x8440e086048217 0xc1413b810b15fa 0x4f4287827f00ba)) (q (w 0x143c13f830500ba 0x166c48d405d8212 0xe8a087c2170217 0x43c113413d8a0e) (w 0xcc41a7831e821f 0x10ac17b86590d4a 0x181416b841a842f 0x9ce2ce87a0844f))) (q (q (w 0x8bc13e826b042d 0x43e087877a842f 0x1b624e806d09f1 0xe4c348846b0fb9) (w 0xc5413b865501c6 0x9f452589e705ee 0x5f2071c19f060a 0x29aa0bec1cf0252)) (q (w 0x209452441af835e 0x2974399428587f6 0xa2e18082ff0f66 0x2ed419980a716e1) (w 0xd1c3c540a785fa 0x1e22146c7850b3a 0xa34251842b0916 0xa363c2894b06da))))) (q (q (q (q (w 0xe54147c691016d 0x26043c2894b051a 0x2302146c59d0f16 0x252c146872d068e) (w 0x16743bd878b0f0a 0x1e141b78346851b 0xa3a148c59d0f16 0x260414884a70762)) (q (w 0x16743bd878b0f0a 0xcca146c28d06de 0x1a443518bb5071a 0xbdc26a8058851f) (w 0x29ac17d80a880b3 0x5e43c140a9834a 0x98c26680a7023e 0x4740d1846502de))) (q (q (w 0x14ca053c59d0f16 0x1d9c18b833310d2 0xc8c4c5806b014e 0x12a40d9841d0852) (w 0x1f208fc59d0f16 0x1f6053806b01be 0x1d9c14a83171631 0x262c1b3862700fa)) (q (w 0x11bc38983eb133a 0x2a203ec59d0f16 0x1bdc03880a782ae 0x1e24245807d076e) (w 0x3141d789810602 0x1e2c389811f0932 0xbf4147407d8b3a 0x55c0d7411f9652)))) (q (q (q (w 0xecc1b686f700e2 0x1e24245811f072a 0x1f425384a30856 0x16743c589810e26) (w 0xf74137834080fb 0x18544ce898b0cfa 0x34425481b30852 0x12641ed416f8f16)) (q (w 0x1bda0b7c0d102de 0x47c1d9848b014e 0x16743c584a7075e 0x540b789d70f12) (w 0x1f4068813b00ae 0x16743bd878b1302 0x13043bd4015851a 0xf1c0544015802a))) (q (q (w 0x173203ec15714d6 0x107424f833114e6 0x122c03e85f30f0a 0x1bdc03883010f12) (w 0x169c2ce818d033e 0x1c1ed407d892e 0x1f42d28767062e 0x16743c5871307d6)) (q (w 0xf7c0f885fa80fb 0x10458c80070c4a 0x52053c0c5052a 0x1dec00a819d00fa) (w 0x83a00ac01507ce 0x29443c4407d8b42 0x18aa054c4fb081e 0x21a412983330936)))))) (q (q (q (q (q (w 0x1f405484e3175e 0xe5c0da823305e6 0xc0443d8041014e 0x541f58799062e) (w 0x9a41e6407d92de 0x4ec0da805711ae 0x3440ce88b105be 0x16742d3807d0256)) (q (w 0xa54159801509f6 0xf7200ac77b12de 0x1c2998ad51912 0x10a43f181bb062e) (w 0x1f62ce878b07d6 0x2a618b80411019 0x1e2c03e80c50fc6 0x544b781bb0b3a))) (q (q (w 0x3162cb878680fb 0x3208fc24d11d1 0x25ba08cc11900ca 0x30c027415781c2) (w 0x16743da40c3862e 0x11e425c836c82df 0x5e62f58483034e 0x1cc2f2847906d9)) (q (w 0x80c1b64073834e 0x6362f582ab02ce 0x1c520adc15b0315 0xbe43cd418b908a) (w 0x11ec24083428367 0x6361fc8451031a 0x280a0ddc3fd149d 0x80e14a897905e6)))) (q (q (q (w 0x27e0d5809f056d 0x1ce22981d500e5 0x1d22049c3250125 0x233c3c5424d88be) (w 0x9be2c9878684c7 0x41c05b84930c09 0x7fa05bc13502d6 0x1ec3bf410780d6)) (q (w 0x1e1c3be880700f7 0x3bc0834135818a 0x1ffc38982ef016a 0x1e1c306877d0262) (w 0x392083c0c5026a 0x100c072c1a3022a 0x41c39183a501de 0x41e3c3860d026a))) (q (q (w 0x2a6c09ac20b0f15 0x4bc152416b88be 0x9fc282819d016e 0x117c37e816b026a) (w 0x1e1c062877d0c1a 0x2de3bf8789020e 0x117c38980ef07c5 0x2dc30681310ffe)) (q (w 0x2de3c480c50efa 0x314083c3f10ef9 0x1e2205bc785016e 0x4c405b877b0866) (w 0x1343c380c50efa 0x1e143c388070f0e 0x274533882e809b 0x2de3c385990ece))))) (q (q (q (q (w 0x1dfa097c4ed0ecd 0x4c43c4877b0716 0x1cac07780e4826b 0x5ae062826281cb) (w 0x2dc38980bd0f11 0x1c4a05ec787009a 0xeac05e41ff816e 0x82e05b87ff02d6)) (q (w 0x2d42cc88eb01c9 0x5ac05e820b0e26 0x1dec05b87870ffe 0x1e2a05ac7870b26) (w 0x2d4062877d092a 0x1e63c389db00f2 0x1e1c03c85cf100d 0x1e1c1af81fe80f3))) (q (q (w 0x1dec03c877f009a 0x1341808130809b 0x1e6a026c0c50efa 0x1f0a03cc04d00fa) (w 0x8439840b58182 0x11427940b78e7a 0x122c0bc404589e2 0x30613987c4817b)) (q (w 0x1e6c3da807d0f51 0x1de2072c04d021e 0x1e4a0b5c76b0b3a 0x1e720bcc04d00fa) (w 0x944054416f82de 0x2a605f80cd052a 0x2fe14a8a0101b1 0x21ea066c02b0eed)))) (q (q (q (w 0x1e0a06cc317097a 0x16743e541ff884e 0x1e643be420b8f46 0x9ce2d0878284c7) (w 0x7fc1f5831d0169 0xbcc05f428d809a 0xe9c3c58a5505fa 0xa344b7859d033a)) (q (w 0x41c1fa804c817f 0x43c26740bf817e 0xf40ca892a851f 0x5a20cac04d01a2) (w 0x141c2ae81df0632 0xe0c560836682d3 0xa542ad84eb0782 0x162c13a41df90f6))) (q (q (w 0xc5c52681d10bb6 0x77c0cc83a683a3 0xf440e88551077e 0x1abc0f88ae3002e) (w 0x14cc5b886050d4a 0x9444bc804105e6 0xc5c17e80a904aa 0xd4a00bc3eb052a)) (q (w 0x1160228a910ab6 0x4089818f0b1e 0x196434686070006 0xe17986510c8e) (w 0xf44de829309e9 0x7e42c782990c0a 0x196430186390006 0x112001c2fd05e6)))))))) (q (q (q (q (q (q (q (w 0x194432386590d1a 0xbfc00b8002808b 0x24c43bd40a987d6 0x2a4089c0bb0efe) (w 0x4dc01d892a8153 0xbf402289df007a 0x12dc02683eb05e6 0xbfc00b80a90226)) (q (w 0x1ada00bc28d017e 0xe7413384750d12 0x176c2c585b309e2 0xee2ae83190bae) (w 0xbf444c86a90405 0xf6068803b062e 0x654022c2fd0089 0xbcc01e8003096e))) (q (q (w 0xfac01d801701a2 0x11200bc28d017e 0x1df2022c4b705e6 0x44e02680a982c6) (w 0xec00181950089 0x44c01480d1007a 0x2fc02680170496 0x2b643c24003851a)) (q (w 0xbfc3bf872d0f02 0xc28184ff017e 0x41a001c28d009a 0x55c05440178042) (w 0x55c1258097009a 0x13414680bf0006 0x1343cc80a88007 0xf6087878a8077)))) (q (q (q (w 0x134001803b07aa 0x1cc2001c3010f12 0x1e6a01dc73f0b3a 0x10bc10a4045821e) (w 0x9e429889ca812f 0x1ce2448072817f 0x712001c0030e25 0x59c04f40d18262)) (q (w 0x302089c5eb013f 0x75c3c440c18b42 0x313c2e781ff0602 0xc07786c8826f) (w 0x4de09b878282af 0x58e02680210c7d 0x3bc126418f84c6 0xc02680b70df6))) (q (q (w 0xccc0cf85a10f4e 0xbcc06c82470492 0x4dc17f82fd10b2 0xbb418b829509c6) (w 0x104205bc301031e 0x4dc0c780b70042 0x2de176804d09c6 0x2dc06cc301020d)) (q (w 0x138c09b80b7002a 0x100418940b7809a 0x23cc3b340ef8bca 0x3640b1877c826f) (w 0x1aa0b1c79901b3 0x1cf40d181430172 0xbfc00183fb02ae 0x58c06c8a5501fe))))) (q (q (q (q (w 0x1ac52e872c80d7 0xc0406c800305fe 0x5406c406b8ece 0x3e205cc04d00d6) (w 0x30c3ca85eb02ce 0x1cbc3c783fd0362 0x30b431740c38006 0x1abc13085b3014e)) (q (w 0x12dc21b85330c0a 0x1e240618007037e 0xc5c17f82510082 0x1ac001812b052a) (w 0x3641f580b903fe 0x13c5fb809e800f 0x6ac2418043061e 0x1ddc3b683fd023a))) (q (q (w 0x7fc05b8003000e 0x98c06c83eb0172 0x1e18080d907d6 0x543968a5d0f11) (w 0xbfc06c8003009a 0x83c089877e802b 0x13400a88130f12 0x3641f580b70006)) (q (w 0xf4a003c301000e 0x1a00ac435084a 0x1cda003c0d90b4a 0x106003872b01c2) (w 0x1cba021c3bb0ed1 0x3843b4406b85fe 0x134003817900fa 0xbfc59587c2814f)))) (q (q (q (w 0x1c00180e10602 0x2de2d080a70ece 0xc05b832f01c9 0x68205bc59d07d6) (w 0x1a5c1ee8c2d183a 0x1ac406b8ad507b6 0xa2c5b886550f1e 0xc0417f81e105e6)) (q (w 0xbf443d87e301c2 0xc3b6816f052a 0x2fba05cc00707d6 0x2c64056800d06b6) (w 0x1940ec85330c0e 0x21ec3f18317023a 0x1da4021806b052a 0xfec03e8079014e))) (q (q (w 0x169c0c080b9016e 0xfac00380030256 0x10e2d2804d0b3a 0x1c2d38181142d) (w 0x10c0d883fd009a 0xf242f740078006 0x23d425784ad06da 0xff4026859d0b4e)) (q (w 0x1362418003056e 0x132003c5a5000d 0xdb422b8b4d1622 0x340dd84830242) (w 0x6c400380df01d6 0xe001804307fa 0xc2d082ff0081 0xbfc01d40078b4a)))))) (q (q (q (q (q (w 0xe1f58003000e 0x1e1ea80a90f11 0x1e2201dc2bf0095 0xc06c40418042) (w 0x10e23282228007 0x1e0c4c4834d04bd 0x113c46883fb0ece 0x1e2c48d80030f12)) (q (w 0x14c156404b8b3a 0xc41281cf009b 0x16942d0804b00cb 0x1ae003804b818a) (w 0x1ff43c385e703d1 0x7a203cc00307aa 0x1f600185e70806 0x1e1c2ca85b713b5))) (q (q (w 0x1e63be809d00f2 0x209403c8abd0efd 0x1e24025806b0006 0x96c07f804e8097) (w 0x1c4a027c551062e 0x64c396406b8096 0xc102878880f3 0x17cc4cf8078813b)) (q (w 0x98c2ce85a70efe 0x13c3c140798042 0xfe42d0820f014f 0x1e14010826300f2) (w 0x25bc0358789013a 0x1cb203cc78907ea 0x169c0c98aa90882 0x1dfc056c0030566)))) (q (q (q (w 0x2de2ce818d0f16 0x2b601080ad04c5 0x1dfc1fc804f04e5 0x250c05687990f0a) (w 0x1e24025806b016e 0x1e003896f00f2 0x1c3c3404b818a 0x13e097877e800f)) (q (w 0x12c3be807b00d5 0x201c3c480070866 0x20940264007800e 0x12e00181cf0e26) (w 0x32026c8f3000d 0x119425f804701d2 0xfec41287df1496 0x972035c003060e))) (q (q (w 0x11c08e85830b42 0x153c29184bf05d2 0x21e4525806b08ca 0x209418387df1272) (w 0x1c1fd8357039a 0x1f02023c3170006 0xbdc2d082230156 0x24e443c846508d2)) (q (w 0xfec1ab83170fbe 0x11c3c38003000e 0x125c2f8804b0efa 0x11e00385bb0b9e) (w 0x88c3d682371279 0xc5c2dd87df08ca 0xfec2d087870006 0x11c025877d000e))))) (q (q (q (q (w 0x8340da82ae808f 0xbdc08f88e903b6 0xc5c49c8b6b060a 0xcf44a0404b8006) (w 0x1343bf80070b76 0xf1a023c713008e 0x3403384df035e 0x2a1c03687f511ba)) (q (w 0xc0ea81a3104a 0x1bdc08580e2809b 0x1c183872d009a 0x1e141168c4a80cf) (w 0x194131878b00ce 0xd2033c007008e 0x6ac0a187f5068a 0x21f40bf81b500ae))) (q (q (w 0x20942dd84e3061a 0x1c3c2827f0802 0x1e2c0778c4b0006 0x11c03280670efe) (w 0x2dda01ac7130f0e 0xc5c182809b00b2 0x13bc3c140478b5a 0x293406583f30582)) (q (w 0x16608485ad062e 0xc39680fb055d 0x1c0e78065860e 0x35412740678006) (w 0x1e0c4c4833705ee 0x231c182891b04c6 0xbdc28d88f080d7 0x98c036c5ad066e)))) (q (q (q (w 0x1c03584e3060a 0x1cb41e7886280d7 0x6643be86f70efe 0x1ce203cc191033a) (w 0x1e43d187af046e 0xc035819d0322 0x9fc42b826280d7 0x8dc3be406b80d6)) (q (w 0x1e6001872d0efe 0x1c183806b033a 0x3152035c03500ce 0x221457e8acb17e6) (w 0xc1432a81090d12 0x8e417b80110bbe 0x2b600381090157 0x8ac02c85110f05))) (q (q (w 0x1dfc39680730f16 0x2b40c8819d000e 0x16402e878480b3 0x19c01a806b000e) (w 0x1661ba83ac806b 0x1e1a035c003052d 0x16943be4035806a 0x2de01a8438815b)) (q (w 0x1d9a05cc52b173d 0xc0734035806a 0x35601a87130187 0xc6a06bc003098d) (w 0x1e0c6208ab105ee 0x2dc00383050b46 0x15206cc0d5006a 0x23c1ae803b00ea))))))) (q (w 0x554114809303fa 0x69c22980fb02ee 0x3dc0068003024e 0x168c0958b8f034e) (w 0x114c07d81d307d6 0x35c06c877f0006 0xd605b80d5006a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(3,15369674876),(4,12281348129),(5,633893310382394418246206496801),(7,38387859344250806005465113),(8,17593863946245),(10,38388006891179600975142974),(11,1139528361791397975),(13,66527433515093),(16,139102516093015),(17,139104865656919),(18,1116978479696379937),(19,5132046385739697410853281790525572),(20,123703179010133),(21,1139528365683712054),(22,653664985577188064356934426630),(23,12349120564),(24,8560320691076481712180),(26,136354811519133),(27,2576175541549400078886664677982240),(30,14228111481),(31,16711360564),(32,117106310848599),(33,534855081420106551982924685353),(34,116556689252436),(35,38388006963239391955583001),(36,508963389520404559),(37,3002111095893490111385885454295081),(38,9408924962210593317009),(39,1008906380612657177),(40,1139543211977138389),(41,101715093651496),(44,33853944789827131770781740),(46,37783396483977589761056793),(47,3837138962656239230993),(48,5755942663878540451868),(50,14295531645),(51,15369674792),(52,1139527816867717172),(53,257516917126375170616282202118),(54,314474553042879616898541363232),(55,100616924201000),(56,84122371432488),(57,1148550411231862941),(59,4685981958111746252841),(60,117104431513628),(61,1121519461041102873),(62,1139547611097374873),(63,572010484829167648),(65,463904850170945558),(66,53332622876701),(67,5476443726140886613743508215889926),(68,1139547609217867828),(69,824242852837621812),(70,4685941425715099918383),(72,16979255381),(74,544997133670604885),(75,1837537373954220110),(76,240187571588616416826824531985),(77,572024229395554366),(78,132506520092712),(79,9445872500154570563737),(80,8412152194057900466201),(81,207181527455539206),(82,123709421158521),(83,69521204589624766529077303),(84,139102583201876),(85,37782141844146508812984342),(86,1499222),(87,12349243444),(88,4612194982366663966756),(89,4464575992126815543303),(90,1035945570361876582),(92,2535581006340729383180014910292009),(94,9335137992517053243549),(95,4612235514763444789325),(96,118205956538454),(97,14295687321),(98,1761400),(99,7969822190145161560080),(100,38387195193890916597440534),(101,8560329651539981819929),(102,963870384137904182),(104,684615321202122776),(105,29017724939481407440912404),(107,15369429032),(109,139104396026076),(110,1085494518219399313),(113,37782769222621489598373905),(118,86321931657268),(119,1148550411231862937),(120,572024230469492791),(121,959350843404001413),(122,4685981958661636284457),(125,117108525670452),(126,117107988668468),(128,2109618203412279465898788025196565),(131,14363033724),(134,4685981960860659482665),(135,17114497145),(138,65288783381669163702583336),(139,65289927187891973176582196),(140,55616380669045303128768657),(143,33854018585804027250221100),(145,9408623190248964653096),(146,118208037281844),(148,132506789388328),(152,8322211925),(153,8523427136951720247336),(154,1121497470607294551),(155,819724959559196759),(158,8264965570281188622377),(163,7969880750134456926341),(167,436871705521209361),(168,563012083211083817),(169,132506789404712),(172,7969822186296535294004),(173,6457081081462711713832),(175,4685909891720541315093),(176,12819292332),(178,62126098341920),(180,572023680042131497),(181,100064014549046),(182,90718635196456),(184,101717106917416),(185,100616522227752),(186,136901613223976),(189,8117288054693976645684),(190,72846230033291969760231464),(193,1416262035383727805107924779632974452584947736),(194,4686036006255144132630),(195,2535600813381837659160630937141252),(196,33854018585813373099032620),(197,9298113859840010592280),(205,436871705521192977),(217,9372081013107238641757),(219,51132995575828),(220,463926289976598566),(222,34155733477834273237237789),(224,5838544903),(227,544994935452770372),(228,689131016531509288),(229,572025878663061551),(231,125905154768936),(232,314470019275912677502579228716),(234,140202431127709),(238,3320792278522472734724),(242,563003285440167961),(244,9445854480808056922164),(245,15053106176229601189969),(247,727940178934492593807220351012),(249,463918594066161671),(250,4686035996908288835630),(251,1819484489316114470),(253,2089298657723290842374773225496597),(256,69827377815599),(258,1139543212244238376),(259,26576134190),(260,140204713058517),(261,131949851967574),(263,131956831363177),(265,311998673001197845295252471849),(267,4612190474917672001577),(268,62129386946605),(269,534838459797035636284502196369),(270,2089046),(271,563017030140936269),(272,33853243727977340482306097),(273,549710667369640007405794680873),(274,220455974060076),(275,122407318287167710166040580),(278,2535600816101920735309386653966360),(280,3542202753600629358668),(282,455610297135183834202753761320),(283,1013428127953821748),(285,1031410636598706216),(286,2287643987310893277206),(287,127558718095469),(288,37480722248666069948809260),(289,131955824656438),(290,8117490716677745311889),(300,1080932088410931287),(305,1032278),(306,26587663495794422041945987962779279398),(310,68726725288027),(311,2089080),(312,1013427027301343385),(313,1761382),(315,222105577119788),(316,68727664648261),(320,572017632728244265),(322,968391031631585332),(323,4685981960860659916848),(324,4686036006804967432240),(327,1139528367697019001),(335,1153061708514443439),(337,117110337593396),(340,12349374516),(342,101166076821556),(343,11007066164),(344,828752501926993972),(346,68726053888055),(358,101717107744820),(363,1824004580007124998),(368,4686036006805034360880),(369,468430992873742368),(370,563001636575420442),(373,9371959417022582866041),(388,9371513496330056687701),(389,802221719300356454291347898377),(390,508963386433019940),(403,9187564042126735638712),(404,572010482681380889),(411,69822142816288),(412,46734411726853),(413,4685909891720541315092),(414,123709353599129),(423,563003285440143392),(424,21103786600412696970192212868498522151),(432,563012082741321796),(433,309518863434052967383548919812),(436,16710533144),(437,27448549422),(441,47834460299289),(443,279253415614423062),(444,6715317473098133651510),(445,8412688192242881634452),(446,76473450434699700372865184),(448,572010482681323537),(450,4685981958661636341798),(451,1157564208629399648),(452,53332153114644),(453,1139547610023633080),(456,62128917299217),(468,1459212463857246217),(483,1085487370991141009),(489,38388006891177951707627582),(498,116558702551124),(504,14228095063),(506,139102583955577),(515,1139528367697231896),(518,14362312789),(519,126459139006569),(522,117658214178902),(523,4612235519711112765517),(528,968391031027605556),(529,2576118576963230112882884507664390),(537,139104932864213),(543,314474553411805511517530153045),(544,117110337675316),(545,8412548518521824772136),(548,9335065929424986906676),(550,140754468692125),(554,139103322218702),(557,101165607051316),(561,1085495068914458676),(571,990910679572783156),(581,139102919516317),(582,572024230469156911),(590,77077913263409232224592005),(592,62129789796397),(597,572010484829167671),(607,88520953921552),(610,4686036006805034557527),(612,9298113876332685008950),(616,7896161326732369723446),(617,184665178586120197),(619,116558702321757),(620,27112357917),(623,77077913267912831851962504),(624,544997683157966889),(626,36573585126071832366473241),(627,544992185599828009),(630,572010484828921881),(635,544997684231725141),(668,125354795573348),(690,222105241526313),(696,4169464113549619372064),(697,4575283472122811891761),(727,1824013929413140486),(746,4686022496006420889647),(751,391835709717291015),(764,53327991848968),(765,216055242866692),(767,1842018978516606982),(769,213858904293420),(776,3252489),(778,3350793),(780,3318031),(783,122406949154115208255578133),(790,3350807),(804,3252519),(809,14646976032994075500562),(810,217707194990636),(811,508966138500735024),(812,222105241501740),(813,224854020571180),(822,468400752277233669),(823,68726255427661),(825,1819484488779169821),(832,3318085),(834,3006759),(836,3252551),(840,222657145061452),(848,50583239794765),(853,1035897741673111607),(866,6577152055),(872,125351909728297),(876,125352446599209),(882,131956697145449),(894,2039910),(908,8892267488468502978696),(932,990887586070429841),(940,689132662241525788),(972,1761406),(989,1117018059497611305),(1007,69827377741886),(1012,69825297080375),(1013,67624126308374),(1019,707149264271319181),(1023,119305065365528),(1024,119307280253024),(1025,38085258954455229361668140),(1027,2039934),(1031,119307280056404),(1032,4464621033075656753200),(1033,119307280056406),(1034,85772108308513),(1038,25993934493259411985842180),(1042,117108257234996),(1046,2039894),(1056,1153060609002676381),(1061,69825498669118),(1063,139103053660317),(1066,572019278774345760),(1067,69822679744544),(1068,69822679760934),(1076,69822679752751),(1080,25389360799404313821626372),(1084,69827377856604),(1090,218254266122244),(1092,69826370822199),(1093,131956697178221),(1104,1783455692431409196),(1105,68726725247027),(1117,572008833883758630),(1120,436900846605959197),(1121,47833453879321),(1123,247720521641435143),(1136,136901614051380),(1140,33854018585804027250196524),(1142,4649007398023202455628),(1144,69827377741879),(1145,572025878663061559),(1158,38387490413869084560539692),(1159,572019281996062758),(1164,7969822190145161576581),(1165,126451958226985),(1173,544992186539229222),(1180,69827377872958),(1181,100066028134454),(1182,138553901416550),(1183,1278077),(1184,2064540),(1194,1787959290313760772),(1196,1837530776884428881),(1199,5704917069),(1202,1026939476591673476),(1204,53332018438169),(1207,1761334),(1208,15089819488501457166344),(1212,34088551653395),(1214,53332421550148),(1216,572010485097603104),(1220,4685941425713019543593),(1221,1824027674583752780),(1224,4575053767648745979932),(1230,1783495277937418316),(1237,572019281996062790),(1246,468430992672219143),(1248,382828510462550021),(1251,3837386691975785865248),(1255,468429892825489444),(1257,37480832969669508069965873),(1259,563003286044188704),(1261,2039862),(1265,572024229395554336),(1266,4612194982366664065072),(1267,563003284902903825),(1285,572025879736934494),(1290,572019281996005438),(1297,12282159236),(1301,508966138433806372),(1309,76473450434700800018350225),(1318,69827176546359),(1320,1139543212447015076),(1328,15944596504596),(1329,7969714099905477402633),(1333,72845344589573134576918664),(1336,68010047175511386971357332),(1343,30829748465705265861550086),(1346,140199410892957),(1347,1148550408010178705),(1348,1085497268072390852),(1351,4686022496006420889679),(1355,47832447205383),(1364,1116994424628510761),(1379,544996034964398118),(1381,47833453633555),(1387,1837521980522930254),(1398,3959873574),(1401,51682885181459),(1407,68727664713805),(1408,13503584176538181550119),(1415,26296165952668867930267652),(1423,572017629976780822),(1425,38386900045993434027507756),(1443,15717068780757343856017412),(1445,13503521126143398363185),(1451,572025879736934462),(1461,4685941425714160394281),(1467,53330475089945),(1470,1004372540053184550),(1472,572017632325853239),(1473,572025879736934455),(1481,3837377684775725506565),(1484,8523726907),(1506,240189082819664412155060797484),(1529,5839118358),(1568,1499262),(1575,1032294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751601 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd601a893f000d 0x1c4438e80f10e3d 0x1df42cb80348077 0x1d6403803480ab) (w 0x23e001845308ed 0x1dfc2f681e90e25 0x20a049c00311e6 0x2de3c180838212)) (q (w 0x19c2ca80550126 0x24e01a8317000e 0x24c1ff804f0ffd 0x15401a85a707aa) (w 0x165401f803a809f 0x13c00385ad006a 0x165405b40078006 0x1c18b80350077))) (q (q (w 0x1e03a806700aa 0x1d9a027c00306d1 0x166401a4007800e 0x8fc43c4007800e) (w 0x29443c4818b006b 0x14c390810f0e4a 0xc09481cf000e 0x19e001820480ab)) (q (w 0xc203ac3070e7d 0xc09481cf000e 0x43c3c3405580aa 0xc02987128127) (w 0x1cb40cb81bc816f 0xc5c42580d58f0a 0x98c003877b0ece 0x15405b81cf0562)))) (q (q (q (w 0xc15840558006 0x15602a871281b3 0x10e18b80430fbd 0xc5c0f18b7d0445) (w 0x386003877a81bf 0xd4c088862d0d1d 0x156c274829d137a 0xa044c488590582)) (q (w 0x1c62072c31703c6 0x6a43a48245078e 0x98a073c00301da 0x16843c1891b01ca) (w 0x3b422d811881d3 0x3a43b340eb8006 0x1563be80550f0e 0x19cc25486a11315))) (q (q (w 0x2054385842d1182 0x3c60cb873681d3 0xde207bc5a10f81 0x1e2403a846d11e6) (w 0x1c087823b00ce 0x41a03ac00300aa 0x3e61f5800711e6 0x13242d68095087d)) (q (w 0x3e43b480cd0056 0x15b41f580070976 0x2fcc2d782768057 0xfcc1828a970fd6) (w 0x742e188a3161e 0x1f1454483890a46 0xc1c1ec8507066a 0x1de418487890036))))) (q (q (q (q (w 0x1d4015828f0f36 0x154003810f07d6 0x1c1f8401d8006 0x4cc3e2402b826e) (w 0x1e6c3e5830909ee 0xc003810f0056 0x1da427087728057 0x1e6c27087ca80eb)) (q (w 0x74015807501f2 0x76003810f00aa 0x1c4439288f301a1 0x154003810f003a) (w 0xc231401d8f0e 0x12a44b88ad68057 0x161c0be83af00ae 0x2bb44f1854f03b2))) (q (q (w 0x17c44c882e71112 0x21a41178969008e 0x125c42b8a5104d2 0x73c2b6819d021e) (w 0xc00380e10252 0x33c1b1897c80ab 0xc141cc83db11da 0x6cc0f289d7069e)) (q (w 0x38402a80670fa2 0x674003810f0976 0x19c26440558ada 0x19c3bb4075800e) (w 0x1540b58075006a 0xc09481cf003a 0x43c276879a80ab 0x139427681b280eb)))) (q (q (q (w 0x1d608780750122 0x1de4048c15f0675 0x1d608780750ed2 0x22240f189e31695) (w 0x215c2b281f705ce 0xf204ac6dd033a 0x27041138095000e 0x15b40ce80e1118e)) (q (w 0x74003807500aa 0x107406d84c8807b 0x2ec05740d1800e 0xf43b480d107b6) (w 0x1d409580551552 0xf60018007003a 0x7b402d85510505 0x1924442865f12e2))) (q (q (w 0x278c4ce898b15ae 0xb9c3f4888915da 0x8bc21584291322 0x197c14140558006) (w 0x2642ff82d712b2 0x41402a84a907b6 0x25e44b48869045e 0xc5c42b898106ee)) (q (w 0x43c3c58055833a 0x25203ac00701c2 0x2560ce885704fe 0x8cc1cd830d0ac5) (w 0x2ddc13b84a10432 0x1f2c0b2850f04fe 0x270411386dd012a 0x43c0708075118e)))))) (q (q (q (q (q (w 0xf43b3819d000e 0x11a402c401d803a 0xf64f184a30952 0x1e1a02cc1a509bd) (w 0x12ac3c5401d803a 0x165c3be80e10b26 0xc9a00ec767003a 0xc1544075880a)) (q (w 0x26600182ac812b 0xaba057c003015d 0xc07d40bb8006 0x36e00180fc81a3) (w 0x1d6207cc0030385 0xc21040fb8006 0x41e001812481fb 0x2642085c0030ca5))) (q (q (w 0xc43841118006 0x28600180a08227 0x110a08cc0030881 0xc01741218006) (w 0x45e0018116805f 0xc2092c003168d 0xc11b40318006 0x2260018088824f)) (q (w 0xfa097c0030545 0xc034403f8006 0x4ce001844880d3 0x238209bc0030599) (w 0xc0ac41438006 0x3b600180ec82ab 0x5ea0abc0031049 0xc0ba41598006)))) (q (q (q (w 0x58e00181ce82bf 0x5b2029c00300a5 0xc00441678006 0x5ae00181708013) (w 0x22a091c0030245 0xc037408b8006 0x406001810080df 0x1e12001c0030509)) (q (w 0x27a033c78900ce 0x5b62f5809f87fa 0x384098877d0efe 0x5be3898789003a) (w 0xff406f85970f8d 0x5bc3d7871f0f46 0x384098801d00ce 0x167404f87b480cf))) (q (q (w 0x741c381310efa 0x5be2ce8724813f 0x1e24003809f080e 0x19c105806701c2) (w 0xc2033c0e10262 0x4a40b18053000e 0xc20b8c713013f 0x743bf403182be)) (q (w 0x5de076821a82eb 0xff41f580df04c5 0x60a0bcc5970f0e 0x15742ad8859060a) (w 0x43c01482eb0502 0x50c193417b83c6 0x5ec00e88010f0e 0x5c40ba8179000e))))) (q (q (q (q (w 0x1d2033c0e100ce 0x19c38940758286 0x5b43c440678f0a 0x4c43be85a10e3a) (w 0xbdc18281888287 0xb020b8c7df1272 0x6c4076821114c6 0x5c449e826b03b6)) (q (w 0x168418b85bb1236 0x5d40a1809f07fa 0x19c06080e100ce 0x1df40ba80e10052) (w 0x27e07081750052 0x27c0ba80750f0d 0xa42d0871680eb 0x1d438e85950e42))) (q (q (w 0x1d60ba806701c2 0x1f1c01485a10f45 0x5d403a87c10b2a 0xf6a033c0e100ce) (w 0xd203ac0d3036e 0x74003877b002a 0x58c094809d062e 0x1dea00ac79907d6)) (q (w 0x22ec160810100ea 0x12ec14085070ab6 0xc5c1f5801d000e 0x9cc2cb878703c6) (w 0x19c00a83eb04c6 0xd600380a4802b 0xb040968aff01a5 0xd601a817480eb)))) (q (q (q (w 0x1c018409d802a 0x2743c3812902c6 0x19c041877c8063 0x1e1c2ca8783062e) (w 0xc600a809d0062 0x1224015829f1509 0x1c3bd83730e5a 0x145c2f6877d0f16)) (q (w 0x5404e80310f0e 0x1d9c3c2817500ce 0x12840f381d0802b 0x542a88317070a) (w 0x17ec2ff83388057 0x8c423a86b50d7e 0x162c2d984f1073a 0x175c4bc8a15020a))) (q (q (w 0xaa018c551163e 0x542b6820f07d6 0x16842cb87870f06 0x1c4c01f87868057) (w 0x1e1c0158034807f 0xd42ca86aa806b 0xac00a80e1081a 0xae0228796802b)) (q (w 0x1ed201ac01504c5 0xd43c3810f0052 0x1c00a802b003a 0x563b38015100e) (w 0x35c00a401d8b4a 0x4342508240806b 0x12ec19b8b991022 0x54282827f0012))))))) (q (q (q (q (q (q (w 0x21e2022c551006a 0xf62d6842b007a 0x1f3a033c3070e75 0x542d187c509ce) (w 0x20e003802b006a 0x5200ec01d0ef9 0x139c390409d8b32 0xd400a85a30e3a)) (q (w 0x2bc0768066813f 0x2403f877f0052 0x19e00a81370262 0x27c033859f0105) (w 0x19e00e801501c2 0x6c182803d0279 0xd400a80090976 0xf600e80e10262))) (q (q (w 0x19c01e80910f61 0x1e1a01ec01d01c2 0x38400e803d0052 0xf40498082807b) (w 0x542cc8007003a 0x14142628044807b 0x1e5c0158035007a 0x542d180070f26)) (q (w 0x13843c34007803a 0x740038035007a 0xcc05d4007813a 0x55c07e80030692) (w 0x2592001c713000e 0x3f41fd811d028e 0x8d200ac00702ae 0x41c07681a302ce)))) (q (q (q (w 0x76029811d01b2 0xce3be80030ef5 0x1c05080470f11 0xf60038780806b) (w 0x132c4e985730951 0x67400784eb007a 0x1142d0840e808b 0x16d457688890136)) (q (w 0x21a4425822f0222 0xc5c0ce80a110ae 0x5740348007066a 0x16c09d40458b76) (w 0x255432e80a30506 0x8f432a8603020a 0x215c434822f05ea 0x114396805b862e))) (q (q (w 0x1c0ce80a1006a 0x1dec01987870ece 0x7b43428b4a806b 0x22244f186c5096e) (w 0x8bc08885b515da 0x16c1bb8869020a 0x1e7c18b804716ee 0x2840ce80350ed6)) (q (w 0xce3bf80070066 0x36097802f0019 0xbe06d81670131 0x32019c5a50065) (w 0x1bc0b082c902e6 0xcc3be400d82d6 0x154413d81d08067 0x1b94007816516ee))))) (q (q (q (q (w 0x674050856d062e 0xcc0018767000e 0x1dfc3be877b0f0e 0x1c5a007c5a50007) (w 0x288c00640338186 0xcc050816b005e 0xc007878d0f3a 0x257c1104003800e)) (q (w 0x214254833308de 0x135c006c19705ea 0xc5c42583d50e5a 0x32007c003003a) (w 0x3618b884b085a 0x1d9c007c00f0e25 0x84401c8124805f 0xf6c0ed866d0582))) (q (q (w 0x10ac183821702e2 0x39a019c0e5062e 0x37409f836d08c2 0x1bdc3c180eb02ee) (w 0x122c08384bf023a 0x1e1439683810f12 0x564013400d801a 0x3741b6884f0102)) (q (w 0x1bbc38e848b034a 0x1e24006871f01d2 0xf541c080e50066 0x1d9c003802f0006) (w 0x3436c800e801b 0x363bf8767000e 0x212c2b6801d01a9 0x3d4139400f862e)))) (q (q (q (w 0x34007801d8f76 0x1d9c38980070006 0x1543b3400d8efe 0x343bf80070142) (w 0x1c4a001c7870006 0x1694001400d826e 0xe3be85970efa 0x3e3c483eb002d)) (q (w 0xa00bc5a30169 0x8c3c4402780f6 0x8e00183f10006 0x87c0e58305006d) (w 0x1d9a017c46d0b5a 0xc479802f0012 0x1c4a011c023005f 0xce3c4878500fa))) (q (q (w 0xbc01180270046 0x1d9c004807e804f 0x9c001877b0956 0xd612c87c6804f) (w 0x67419485711701 0xde013800308da 0x1c38d808b0edd 0x1dc0788854808b)) (q (w 0x55c0aa86f6808f 0x1ffc1c8871302be 0xf542d3800308da 0xde01b8023004e) (w 0x1e2404480470079 0xdc0118595004e 0x282a01bc02313b6 0xdc2ca878308da)))))) (q (q (q (q (q (w 0x8e00180270046 0xbc01183f10005 0x42c2c840038efe 0x2b2c5f983548047) (w 0xa013c5df0206 0x64402d402f82da 0x94c03a8332806f 0xc5c001849710d2)) (q (w 0x16b452688f10742 0x15608a8144808f 0x46202dc50716d5 0x1df2033c0070242) (w 0x4cc38f406980a2 0x2fa034c0690f46 0x1684398406f89fe 0x543be40758e6e))) (q (q (w 0x216200ac71300a6 0xe840f1808d0306 0xc1418b87df1272 0x2ea03bc03d0a1a) (w 0x1d40da807b81a2 0xcc418381db041a 0xc1403b806d02e2 0x1a43c480150a1a)) (q (w 0x5601e8003062e 0x1df409985a50e21 0x49c49d40698f12 0x22c38b40758ed6) (w 0x5403480750b4a 0x72200ac00307aa 0x47408b81491232 0x1a61fe80530356)))) (q (q (q (w 0x1de38980758006 0xff406f816d01ed 0x116405e407d8006 0x37422a8a3a80ff) (w 0x1f43894081835a 0x1de3be878900ee 0x1dc389802f0485 0x1df2017c7890efa)) (q (w 0xe440e407580ea 0x84410688590026 0x614135801383b6 0xbc18b804302e2) (w 0xff44b7803d0a1a 0x4a01cc0750006 0x5c403681850662 0xc14001831702f6))) (q (q (w 0xf403a850d005e 0x4e00a80390f1a 0x9f440980ed018d 0x6ac24b8333082a) (w 0x140a640438006 0x174c1a982e5060e 0x2b1c2ad890d1256 0x168c16487a103b2)) (q (w 0x46c3378043061e 0x195411286890c62 0x2409b833705ee 0xe43c6801309a2) (w 0xc24b8075060a 0x1c4c0178015007a 0x4e0768a70800b 0x1cb2002c005007d))))) (q (q (q (q (w 0xc01b878900fe 0x1443c44015800a 0x2554450402f8006 0x2e4c42c82c10372) (w 0xc5c25b81e302d2 0x9f442b40378a1a 0x120c04040398332 0x1e0c01c87890dee)) (q (w 0x54017877b006e 0x5601e80050006 0x33c15a81fb030d 0x19bc0b880d3096e) (w 0xe840018497008e 0x25e418289390fbe 0xbe18b8005007a 0x1dec24b830700f1))) (q (q (w 0x23a2017c003005e 0xc141e9836505ee 0x125c49c866f008e 0xc5c01e80050006) (w 0x1dec0938940800b 0x16ec01784ff000a 0x25bc01e8003002a 0x1164226837c800b)) (q (w 0x143be40158bd6 0x163be80c50f0a 0x6ac200815700a9 0x1c4c00180290ef6) (w 0xbe3c38005016e 0x13bc05a81530195 0xc5c58f82c11186 0xde1f580cd0212)))) (q (q (q (w 0x42418b80c90309 0x10e3b38039800a 0xbc0b58005006e 0x4ec0da830a808f) (w 0x136405180950d02 0xc01484ff0012 0x13fc00482e30166 0x52028c03d000a)) (q (w 0x69c3c485eb1082 0x168c05a805100c2 0x1400183eb006e 0x8e5798022802b) (w 0x1bc1008b230caa 0x16b41828039096e 0x1e0c01e800505ee 0x11c00a80430b46))) (q (q (w 0x24e200ac787005e 0x4241f982c109de 0x1cea017c005062e 0xde18380af01a2) (w 0x12a021c00f0009 0xf428688f108e6 0x2aa40ab8767000a 0x3600a8043001a)) (q (w 0x52c0a280f312c9 0x1c20081570356 0x36001800d0e26 0x3fc0ed80fb04c9) (w 0x11cc18382f7023e 0x23c4526818502e2 0xa424b805b062e 0x14342d683050006)))))))) (q (q (q (q (q (q (w 0x4a023c03d000a 0xc0148497101e 0x4dc08d83e5000a 0x1c540d5804709a2) (w 0xa41f58497001a 0x1400a80430006 0x1bc5918022801b 0x142d6803d096e)) (q (w 0x1ac26940138caa 0x29fc3478027110a 0x8e2ef865b0caa 0xcdc17b83070026) (w 0xc1400180290012 0xe4002803d0a1a 0x10c00680390ece 0x13c006c787002a))) (q (q (w 0x57c24b81348027 0x1d9c0178782802b 0x5400985990b2a 0x560018005001a) (w 0x1400a803b0019 0x163b38013062e 0x1e1400285990019 0x1a2006c0f5000b)) (q (w 0x1c0018005003a 0x2b43b3877d0e26 0x36006893c8027 0x29a009c82d0025) (w 0x56002800307f2 0x543bd80310f05 0x1418b8003092e 0xf428485a10026)))) (q (q (q (w 0x16943c38767000a 0xc5c5ab80048027 0x1df42cb8012802b 0x180c31c80f88027) (w 0x3e0078012803b 0x742c780010845 0x2c8c13c89cf0996 0x1f7c17b83050ab2)) (q (w 0x149428488791272 0x145c185ad0026 0x1c3c08317001e 0xbdc00580b8803b) (w 0x156423284710666 0x9fc49c87df05c2 0xc18b801d0a1e 0x142b685ef0026))) (q (q (w 0x173c2d3800f0b76 0x19c29c400b8ece 0x4c00180290f22 0x1c00582b3001e) (w 0x400c8086803b 0x15ec1de833f0752 0x1a9c30c87df0656 0xdac32c81f50d06)) (q (w 0xa424b80b1139e 0x175418282f70006 0x4c00785250b5a 0x252000c0050a12) (w 0x21e45478001036a 0x5ac00e85250a12 0x2400785ad000a 0x1ec38540018016))))) (q (q (q (q (w 0x6d404a81370e2a 0x1954011864903de 0xc1c17b8337098a 0x4287827f060a) (w 0x1400582b30012 0x3c00980030052 0x40af87868003 0x2c1c587868017)) (q (w 0xfa005c0010006 0x43c3400f8002 0xc1ff808e8033 0x1e2400a893c803b) (w 0x26ac1a88b568047 0x8c3b8890f0512 0x1e2400c8595003a 0xf400980050016))) (q (q (w 0xc2198aa88017 0x1dd40128856803b 0x400e838b0232 0x14005827f0006) (w 0x3200ec00f0256 0x1654002850b011e 0x1dc2001c00307fe 0x14942ca8003050e)) (q (w 0x9fc00e8789007a 0xda001c00b000a 0x743c480031552 0x4005800f0256) (w 0xe1f880128003 0x16b4002848d03e9 0x105c00988f1062e 0x1401e80150f26)))) (q (q (q (w 0xc3b385ad0b2a 0x62000c0010032 0x1c5a000c0010b32 0x98a001c00102de) (w 0xdc40ee40058002 0x3602080048017 0x34015813104c5 0x25a006c7870002)) (q (w 0xc145e2400f86d6 0x271c4f3800f0946 0x13fc25b82f705c6 0x1fdc0a0400f833e) (w 0x3c37b807102b6 0xcf43bf81a30246 0x34389878b00a6 0x13fc00d802b01a2))) (q (q (w 0x24fc0008005007a 0x18441034013801a 0x4e4008800f00c6 0x7cc084819d05c6) (w 0x6d4032400f89fe 0x1cc3c2888b1456 0x4007878b0efe 0x4c3b3893f000e)) (q (w 0x3427f801b0056 0x1e1c0008005007a 0x340008c40801b 0x3e000878a801b) (w 0x34008c001189d 0x342c9800e801b 0x4e10487a2801b 0x167400982090069)))))) (q (q (q (q (q (w 0x4e019800f0f12 0x3200ac04d0ded 0x34286801501c6 0x1dec01e821d0f0e) (w 0x4c49f87850e26 0x1d9c3bf800f0ef6 0x3c2cf800f0b26 0x4c07787848027)) (q (w 0x4e3bd8713001e 0x284084819d0155 0x17a00ac007001a 0x44a00cc00d04fa) (w 0x66c0a7827d0cda 0x187c530401b801a 0x3441bd401d8ce6 0x12744b24023800e))) (q (q (w 0x6c37b81a50046 0x2418380d10bbe 0x1e2400a8767127e 0x2a413186d90816) (w 0x4c09585a70b3a 0x1c3bf8785001e 0xf1a00ac001001a 0x694543805914d6)) (q (w 0x28408485f88037 0x6a011c007001a 0x8c02b894103aa 0x78c00c86f70412) (w 0x4c3c085010ece 0x543c386fd0efe 0x1c0068785001e 0x5600a87870b32)))) (q (q (q (w 0x1cc39681910039 0x343b382630212 0x3c3c280130002 0x1dec007859f002a) (w 0x42c9802a8027 0x8440e0802c802b 0x1b742b18b0102ca 0xed40f586910c2a)) (q (w 0x27940a8826d0cae 0x15b411687811116 0x14010878904fe 0x4006850f0efe) (w 0x9bc0098767000e 0x1b440064005801e 0x16740544019800e 0x7c005401b801e))) (q (q (w 0xd8451589e504da 0x1c6c00180490a4a 0x6400d87890186 0x34003801304fe) (w 0x2e2ce80168007 0x15dc32b82571005 0xc14199852505ee 0x1dfc001800b008a)) (q (w 0xacc009827f0032 0x4002800f0012 0x1dec007826f001a 0x71c19a82708007) (w 0x2a43c4888b1282 0x4c2b687810e26 0x400380030f32 0x1e6a001c03f0022))))) (q (q (w 0xe0008003002a 0x1e243c3859d07e9 0x16000878b0b26 0xc1400482130665) (w 0x1e1c131805d0ece 0x143c587810b26 0x4001801304fe 0xf543bd8007001a)) (w 0x4049800e8003 0xf0b26 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h36 h41 h44 h58 h59 h64 h79 h100 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751601 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z985 u81 81),Z2262,Z3322⟩,⟨Z288,(R u32 Z1202 32),Z2413,Z3639⟩,⟨Z515,(R u32 (R u30 Z1513 30) 32),Z2651,Z3911⟩,⟨(R u79 Z771 79),(R u37 Z1914 37),Z2900,(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1044 21),Z2332,Z3418⟩,⟨Z382,(R Z1256 u17 17),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩,⟨Z547,(R u79 Z1591 79),(R Z2699 u100 100),Z3937⟩,⟨(R Z799 u15 15),(R u37 Z1972 37),(R u123 (R u121 Z3039 121) 123),Z4126⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1109 85),Z2355,Z3495⟩,⟨Z463,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2548,Z3765⟩,⟨Z612,(R (R Z1735 u33 33) u36 36),Z2792,Z4017⟩,⟨Z903,(R Z2036 u36 36),(R u30 Z3178 30),Z4150⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1159 85),Z2375,Z3557⟩,⟨Z488,(R Z1445 u96 96),(R Z2593 u122 122),Z3854⟩,⟨(R u30 Z681 30),(R u37 Z1873 37),(R Z2830 u53 53),Z4046⟩,⟨Z944,(R (R Z2164 u105 105) u122 122),Z3292,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z992,(R Z2273 u100 100),Z3327⟩,⟨(R u79 Z331 79),Z1218,(R u79 Z2418 79),Z3645⟩,⟨Z522,(R u30 Z1517 30),Z2658,Z3917⟩,⟨(R u79 Z775 79),(R u101 Z1936 101),Z2911,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z65 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2340,Z3427⟩,⟨Z404,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u79 Z557 79),(R Z1601 u96 96),Z2766,Z3944⟩,⟨(R u79 Z808 79),(R u101 Z1987 101),Z3097,Z4132⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1130 21),Z2361,Z3501⟩,⟨Z471,(R Z1388 u89 89),Z2560,Z3774⟩,⟨Z616,(R (R Z1761 u97 97) u100 100),Z2797,Z4025⟩,⟨Z920,Z2051,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4163⟩⟩,⟨⟨Z173,Z1182,Z2385,Z3599⟩,⟨Z495,(R u21 Z1458 21),Z2606,Z3870⟩,⟨(R u30 Z691 30),(R u101 Z1891 101),Z2841,Z4054⟩,⟨Z956,(R Z2169 u122 122),Z3302,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1014 u28 28) u148 148),(R u37 Z2284 37),Z3353⟩,⟨(R u79 Z344 79),Z1227,(R u79 Z2427 79),Z3661⟩,⟨(R Z534 u15 15),(R u32 Z1554 32),Z2674,Z3924⟩,⟨(R u32 Z789 32),(R u101 Z1941 101),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4116⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1080 21),Z2344,Z3446⟩,⟨(R u1 Z414 1),(R (R Z1340 u94 94) u122 122),Z2485,Z3749⟩,⟨Z570,(R u32 (R u30 Z1620 30) 32),Z2770,Z3951⟩,⟨Z816,Z2019,(R u57 Z3112 57),Z4138⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1141 21),Z2367,Z3517⟩,⟨Z475,Z1428,(R (R Z2566 u58 58) u178 178),Z3816⟩,⟨(R (R Z644 u5 5) u15 15),Z1785,Z2811,Z4032⟩,⟨Z926,(R Z2058 u100 100),Z3227,Z4167⟩⟩,⟨⟨Z184,(R u32 Z1191 32),Z2394,Z3608⟩,⟨Z499,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2615 u59 59) u179 179),Z3896⟩,⟨Z706,(R u37 Z1906 37),Z2869,Z4058⟩,⟨Z967,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z3313 u96 96),Z967⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1038,(R u101 Z2317 101),Z3388⟩,⟨Z372,(R u57 Z1245 57),Z2437,Z3668⟩,⟨(R u79 Z543 79),(R u32 Z1562 32),Z2686,Z3931⟩,⟨(R u32 Z794 32),(R u37 Z1960 37),(R u123 (R u121 Z3029 121) 123),Z4122⟩⟩,⟨⟨(R u1 Z90 1),(R u30 (R u21 Z1085 21) 30),Z2348,Z3488⟩,⟨(R (R Z455 u89 89) u105 105),Z1358,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3754⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1730,(R Z2777 u53 53),Z3957⟩,⟨Z896,Z2031,(R Z3129 u53 53),Z4144⟩⟩,⟨⟨Z149,(R Z1154 u151 151),Z2371,Z3524⟩,⟨Z480,Z1436,(R (R Z2588 u113 113) u122 122),Z3822⟩,⟨(R u79 Z660 79),Z1809,Z2815,Z4039⟩,⟨Z936,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191),Z936⟩⟩,⟨⟨Z247,(R u32 Z1196 32),(R Z2408 u15 15),Z3632⟩,⟨Z503,(R u30 Z1506 30),(R Z2643 u113 113),Z3907⟩,⟨(R Z721 u94 94),(R u37 Z1910 37),(R (R Z2884 u64 64) u184 184),Z4064⟩,⟨Z971,Z2250,Z3318,Z971⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z988 u81 81),Z2265,Z3323⟩,⟨Z290,Z1205,(R u79 Z2415 79),Z3641⟩,⟨Z516,(R u32 (R u30 Z1514 30) 32),Z2652,Z3914⟩,⟨(R u79 Z772 79),(R Z1931 u166 166),Z2906,(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1050 21),Z2333,Z3420⟩,⟨Z400,Z1288,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3692⟩,⟨(R u79 Z550 79),(R u79 Z1595 79),Z2753,Z3938⟩,⟨(R u79 Z804 79),(R u37 Z1973 37),(R u123 (R u121 Z3040 121) 123),Z4129⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),Z2356,Z3496⟩,⟨Z466,Z1373,Z2551,Z3767⟩,⟨Z613,Z1755,Z2793,Z4018⟩,⟨(R Z904 u17 17),Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4152⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1167 85),Z2377,Z3559⟩,⟨Z489,(R u30 (R u21 Z1449 21) 30),Z2594,Z3866⟩,⟨(R u30 Z683 30),(R u37 Z1875 37),(R Z2832 u53 53),Z4048⟩,⟨Z945,(R (R Z2166 u105 105) u122 122),Z3293,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1001,(R Z2274 u100 100),Z3328⟩,⟨(R u79 Z334 79),Z1220,(R u79 Z2421 79),Z3647⟩,⟨Z528,(R u30 Z1518 30),Z2660,Z3918⟩,⟨(R u79 Z776 79),(R u101 Z1937 101),(R u57 Z2923 57),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z67 65),Z1076,Z2341,Z3428⟩,⟨Z405,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2482,Z3745⟩,⟨Z565,(R u32 (R u30 Z1608 30) 32),Z2767,Z3945⟩,⟨(R u79 Z810 79),(R u101 Z1997 101),(R Z3104 u122 122),Z4133⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1131 21),Z2362,Z3503⟩,⟨Z472,Z1422,(R (R Z2562 u58 58) u178 178),Z3810⟩,⟨Z617,(R (R Z1762 u97 97) u100 100),(R Z2802 u117 117),Z4026⟩,⟨Z922,Z2052,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4164⟩⟩,⟨⟨Z175,(R u32 Z1187 32),Z2387,Z3602⟩,⟨Z496,(R u21 Z1461 21),Z2607,Z3871⟩,⟨(R Z693 u142 142),(R u101 Z1895 101),Z2850,Z4055⟩,⟨(R Z957 u17 17),Z2170,Z3304,(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1015 u28 28) u148 148),(R u37 Z2290 37),Z3357⟩,⟨(R u79 Z346 79),(R Z1230 u96 96),(R u79 Z2428 79),Z3663⟩,⟨(R Z538 u15 15),(R u32 Z1557 32),Z2677,(R (R Z3928 u36 36) u100 100)⟩,⟨Z790,Z1957,(R u123 (R u121 Z3026 121) 123),Z4117⟩⟩,⟨⟨(R u65 Z71 65),(R u30 (R u21 Z1081 21) 30),Z2345,Z3447⟩,⟨(R u1 Z417 1),Z1341,Z2486,Z3750⟩,⟨Z576,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2771,Z3952⟩,⟨Z818,Z2020,(R u57 Z3117 57),Z4139⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1142 21),Z2368,Z3519⟩,⟨Z477,Z1430,(R (R Z2567 u58 58) u178 178),Z3817⟩,⟨(R u79 Z645 79),(R (R Z1787 u33 33) u36 36),Z2812,Z4033⟩,⟨Z927,(R Z2060 u100 100),Z3231,Z927⟩⟩,⟨⟨(R Z191 u100 100),(R u32 Z1193 32),Z2399,Z3610⟩,⟨Z500,(R u32 (R u30 Z1501 30) 32),(R (R Z2616 u59 59) u179 179),Z3900⟩,⟨(R Z718 u94 94),(R u37 Z1907 37),Z2875,Z4061⟩,⟨Z968,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R Z3315 u96 96),Z968⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1039,(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨(R Z374 u136 136),(R u57 Z1248 57),Z2439,Z3670⟩,⟨(R u79 Z544 79),Z1566,Z2688,Z3932⟩,⟨Z795,(R u37 Z1961 37),(R u123 (R u121 Z3036 121) 123),Z4123⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1103 85),Z2352,Z3489⟩,⟨Z459,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2541,Z3755⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1732,(R Z2778 u53 53),Z3958⟩,⟨Z897,(R Z2032 u36 36),Z3158,Z4145⟩⟩,⟨⟨Z152,(R u85 Z1156 85),Z2372,Z3525⟩,⟨Z483,Z1440,(R (R Z2589 u113 113) u122 122),Z3823⟩,⟨(R Z669 u69 69),Z1811,Z2823,Z4041⟩,⟨Z941,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),Z941⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1197 32),Z2409,Z3633⟩,⟨Z504,(R u30 Z1507 30),Z2647,Z3908⟩,⟨(R Z723 u94 94),(R u37 Z1911 37),(R (R Z2885 u64 64) u184 184),(R (R Z4103 u36 36) u100 100)⟩,⟨Z972,Z2253,Z3319,Z972⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z989,Z2268,Z3325⟩,⟨(R Z298 u69 69),Z1214,Z2416,Z3642⟩,⟨Z520,(R u32 (R u30 Z1515 30) 32),Z2654,Z3915⟩,⟨(R u79 Z773 79),(R u101 Z1933 101),Z2907,(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z63 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2335,Z3424⟩,⟨Z401,(R u30 Z1305 30),(R (R Z2459 u64 64) u176 176),Z3694⟩,⟨(R u79 Z551 79),(R u79 Z1596 79),Z2764,Z3939⟩,⟨(R u79 Z805 79),(R u101 Z1985 101),(R u123 (R u121 Z3041 121) 123),Z4130⟩⟩,⟨⟨(R u1 Z104 1),(R Z1128 u94 94),Z2358,Z3498⟩,⟨Z469,(R u123 Z1376 123),Z2553,Z3769⟩,⟨Z614,Z1758,Z2794,(R (R Z4022 u36 36) u100 100)⟩,⟨(R Z906 u17 17),Z2046,(R (R Z3205 u122 122) u125 125),Z4153⟩⟩,⟨⟨(R Z165 u36 36),(R u85 Z1169 85),Z2382,Z3560⟩,⟨Z491,(R u30 (R u21 Z1452 21) 30),Z2600,Z3867⟩,⟨(R u30 Z687 30),(R u37 Z1879 37),Z2838,Z4049⟩,⟨Z946,(R (R Z2167 u105 105) u122 122),Z3298,Z946⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1011 u28 28) u148 148),Z2276,Z3351⟩,⟨(R u79 Z335 79),Z1221,(R u79 Z2424 79),Z3649⟩,⟨Z532,(R u30 Z1525 30),Z2662,Z3922⟩,⟨Z777,(R u101 Z1938 101),(R u57 Z2925 57),Z4114⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1077 21),Z2342,Z3430⟩,⟨Z406,(R (R Z1338 u89 89) u122 122),Z2483,Z3746⟩,⟨Z566,(R u32 (R u30 Z1609 30) 32),Z2768,(R (R Z3949 u36 36) u100 100)⟩,⟨(R u79 Z812 79),Z2009,(R u57 Z3106 57),Z4134⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),Z2365,Z3505⟩,⟨Z473,Z1423,(R (R Z2563 u58 58) u178 178),Z3813⟩,⟨(R (R Z639 u5 5) u15 15),Z1765,(R Z2803 u117 117),Z4027⟩,⟨Z923,Z2053,(R (R Z3210 u94 94) u122 122),Z4165⟩⟩,⟨⟨Z178,Z1188,Z2388,Z3603⟩,⟨Z497,(R u21 Z1462 21),Z2610,Z3872⟩,⟨Z702,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,Z4056⟩,⟨(R Z959 u17 17),Z2188,Z3307,(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1030,(R u37 Z2291 37),Z3359⟩,⟨(R Z349 u69 69),(R u57 Z1239 57),Z2429,Z3665⟩,⟨(R u79 Z539 79),(R u32 Z1558 32),Z2680,Z3929⟩,⟨(R u32 Z791 32),Z1958,(R u123 (R u121 Z3027 121) 123),Z4120⟩⟩,⟨⟨Z87,(R u21 Z1083 21),Z2346,Z3449⟩,⟨(R u1 Z420 1),Z1352,Z2487,Z3752⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1712,(R Z2775 u53 53),Z3953⟩,⟨Z883,Z2025,(R u57 Z3118 57),Z4140⟩⟩,⟨⟨Z139,(R u21 Z1143 21),Z2369,Z3521⟩,⟨Z478,Z1434,Z2579,Z3820⟩,⟨(R u79 Z647 79),(R (R Z1788 u33 33) u36 36),Z2813,Z4034⟩,⟨(R Z932 u81 81),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z932 u81 81)⟩⟩,⟨⟨(R Z192 u100 100),Z1194,(R Z2404 u15 15),Z3612⟩,⟨Z501,(R u32 (R u30 Z1503 30) 32),(R (R Z2618 u59 59) u179 179),Z3902⟩,⟨Z719,(R u37 Z1908 37),(R (R Z2880 u64 64) u184 184),Z4062⟩,⟨Z969,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3316 u96 96),Z969⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1040,Z2329,Z3415⟩,⟨(R Z375 u136 136),(R u57 Z1251 57),Z2444,Z3689⟩,⟨(R u79 Z545 79),Z1571,Z2691,Z3933⟩,⟨(R u32 Z796 32),(R u37 Z1969 37),(R u123 (R u121 Z3037 121) 123),Z4124⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1106 85),Z2353,Z3491⟩,⟨Z460,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2544,Z3756⟩,⟨Z600,(R (R Z1733 u33 33) u36 36),Z2790,Z3959⟩,⟨Z898,(R Z2033 u36 36),Z3166,Z4146⟩⟩,⟨⟨Z155,(R u85 Z1157 85),Z2373,Z3545⟩,⟨Z484,(R Z1442 u96 96),(R (R Z2591 u113 113) u122 122),Z3824⟩,⟨Z671,(R (R Z1812 u97 97) u100 100),Z2824,Z4042⟩,⟨Z942,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z3261 u125 125),Z942⟩⟩,⟨⟨Z284,(R u32 Z1199 32),Z2411,Z3635⟩,⟨Z505,(R u32 (R u30 Z1511 30) 32),Z2648,Z3909⟩,⟨(R u79 Z761 79),(R u37 Z1912 37),Z2889,(R (R Z4104 u36 36) u100 100)⟩,⟨Z979,Z2256,Z3320,Z979⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z990,(R Z2270 u100 100),Z3326⟩,⟨(R (R Z326 u5 5) u15 15),Z1215,(R u79 Z2417 79),Z3644⟩,⟨Z521,(R u32 (R u30 Z1516 30) 32),Z2656,Z3916⟩,⟨(R u79 Z774 79),(R u101 Z1934 101),Z2910,(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1060 85),Z2336,Z3425⟩,⟨Z403,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨(R u79 Z555 79),(R u79 Z1599 79),Z2765,Z3943⟩,⟨(R u79 Z807 79),(R u101 Z1986 101),Z3052,Z4131⟩⟩,⟨⟨(R u65 Z116 65),Z1129,Z2359,Z3500⟩,⟨Z470,(R u123 Z1385 123),Z2557,Z3773⟩,⟨Z615,(R (R Z1760 u97 97) u100 100),Z2796,Z4024⟩,⟨(R Z908 u17 17),Z2047,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4162⟩⟩,⟨⟨Z172,Z1180,Z2383,Z3598⟩,⟨Z492,(R u30 (R u21 Z1456 21) 30),Z2604,Z3868⟩,⟨(R u30 Z690 30),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2840,(R (R Z4053 u36 36) u100 100)⟩,⟨Z954,(R (R Z2168 u105 105) u122 122),Z3301,Z954⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1013 u28 28) u148 148),(R u37 Z2278 37),Z3352⟩,⟨(R u79 Z343 79),Z1224,(R u79 Z2426 79),Z3651⟩,⟨(R Z533 u15 15),Z1553,Z2665,Z3923⟩,⟨Z788,(R u101 Z1939 101),(R u57 Z2927 57),Z4115⟩⟩,⟨⟨(R u65 Z69 65),(R u30 (R u21 Z1078 21) 30),Z2343,Z3441⟩,⟨(R u1 Z408 1),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2484,Z3747⟩,⟨Z567,(R u32 Z1614 32),Z2769,Z3950⟩,⟨Z814,Z2011,(R u57 Z3111 57),Z4137⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1140 21),Z2366,Z3506⟩,⟨Z474,Z1424,(R (R Z2565 u58 58) u178 178),Z3814⟩,⟨(R (R Z642 u5 5) u15 15),Z1782,Z2806,Z4030⟩,⟨Z924,Z2057,Z3211,Z4166⟩⟩,⟨⟨Z181,(R u32 Z1190 32),Z2390,Z3604⟩,⟨Z498,(R u85 Z1487 85),Z2613,Z3895⟩,⟨Z704,Z1905,Z2862,Z4057⟩,⟨(R Z962 u17 17),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z3312 u96 96),(R Z962 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1036,(R (R Z2299 u41 41) u173 173),Z3380⟩,⟨Z370,(R u57 Z1242 57),Z2435,Z3666⟩,⟨Z542,(R u32 Z1560 32),Z2684,Z3930⟩,⟨(R u32 Z793 32),(R u37 Z1959 37),(R u123 (R u121 Z3028 121) 123),Z4121⟩⟩,⟨⟨Z88,(R u30 (R u21 Z1084 21) 30),Z2347,Z3471⟩,⟨(R (R Z429 u41 41) u137 137),Z1355,(R u57 Z2490 57),Z3753⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1729,(R Z2776 u53 53),Z3954⟩,⟨Z894,Z2026,(R u57 Z3124 57),Z4141⟩⟩,⟨⟨Z141,(R u21 Z1144 21),Z2370,Z3522⟩,⟨Z479,Z1435,Z2583,Z3821⟩,⟨(R u79 Z648 79),Z1808,Z2814,(R (R Z4038 u36 36) u100 100)⟩,⟨(R Z934 u81 81),Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z934 u81 81)⟩⟩,⟨⟨(R Z193 u100 100),Z1195,(R Z2406 u15 15),Z3613⟩,⟨Z502,(R u32 (R u30 Z1504 30) 32),(R (R Z2619 u59 59) u179 179),(R (R Z3906 u36 36) u100 100)⟩,⟨(R Z720 u94 94),(R u37 Z1909 37),(R (R Z2881 u64 64) u184 184),Z4063⟩,⟨Z970,(R Z2218 u105 105),Z3317,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1041,Z2330,Z3417⟩,⟨(R Z376 u136 136),(R u57 Z1254 57),Z2450,Z3690⟩,⟨Z546,(R Z1579 u15 15),(R Z2698 u100 100),Z3936⟩,⟨(R u32 Z797 32),(R u37 Z1970 37),(R u123 (R u121 Z3038 121) 123),Z4125⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1108 85),Z2354,Z3493⟩,⟨Z462,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2547,Z3757⟩,⟨Z611,(R (R Z1734 u33 33) u36 36),Z2791,Z3960⟩,⟨Z899,(R Z2034 u36 36),(R u30 Z3168 30),Z4147⟩⟩,⟨⟨Z158,(R u85 Z1158 85),Z2374,Z3550⟩,⟨Z486,(R Z1443 u96 96),(R (R Z2592 u113 113) u122 122),Z3825⟩,⟨(R u30 Z677 30),(R (R Z1814 u97 97) u100 100),(R Z2829 u53 53),Z4043⟩,⟨Z943,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3291,Z943⟩⟩,⟨⟨Z287,(R u32 Z1200 32),(R u79 Z2412 79),Z3637⟩,⟨Z512,(R u32 (R u30 Z1512 30) 32),Z2649,Z3910⟩,⟨(R u79 Z764 79),(R u37 Z1913 37),Z2896,(R (R Z4105 u36 36) u100 100)⟩,⟨Z981,Z2261,Z3321,Z981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
