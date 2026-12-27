import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2505799 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 6376104027) (lf 17249067257)) (node (lf 11610988677) (lf 105015777091751) (lf 53332690051153) (lf 3195211)) (node (lf 14429642899) (lf 126457663250566) (lf 66527500754985) (lf 131952670539816)) (node (lf 15100813465) (lf 1728595) (lf 508966138500743216) (lf 15100813465))) (node (node (lf 9463472261) (lf 7449468967) (lf 1567305453124927564) (lf 3260675)) (node (lf 7674638256168252833928) (lf 136351858475160) (lf 9445746396616225063072) (lf 3244383)) (node (lf 101715631349909) (lf 7315628109) (lf 1080992019110461608) (lf 1966192)) (node (lf 125355869667493) (lf 50583239802948) (lf 67076786634802) (lf 125355869667493))) (node (node (lf 4765048839) (lf 3288719377) (lf 14832804045) (lf 3326235)) (node (lf 1677893637) (lf 12819292335) (lf 1062977070778040516) (lf 3252619)) (node (lf 10403094669) (lf 7449747535) (lf 15906676909) (lf 126458870415456)) (node (lf 100616656707719) (lf 51682885648406) (lf 2056315) (lf 100616656707719))) (node (node (lf 9740061023700435124228) (lf 3691405331) (lf 15101321435) (lf 3211583)) (node (lf 47830433718279) (lf 125908377247941) (lf 128108608643271) (lf 92369177608216)) (node (lf 855771900466610318) (lf 62127843434513) (lf 132507192058031) (lf 855771900466610318)) (node (lf 468400752277372936) (lf 123709622509781) (lf 2089087) (lf 468400752277372936)))) (node (node (node (lf 1106053) (lf 11879686285) (lf 8255168603) (lf 141304358969569)) (node (lf 13892722831) (lf 100617327796375) (lf 53332622934096) (lf 3342667)) (node (lf 14429905047) (lf 181425459019852) (lf 66528037642281) (lf 117659958689846)) (node (lf 123705863905425) (lf 6107619411) (lf 141303419314385) (lf 123705863905425))) (node (node (lf 10000375941) (lf 11879702695) (lf 15101305051) (lf 3350935)) (node (lf 3422740499) (lf 16845889723) (lf 15504023779) (lf 3162467)) (node (lf 7969822190145161576596) (lf 14832771277) (lf 1941613) (lf 123159530176596)) (node (lf 56628003282983) (lf 119311307530389) (lf 1859795) (lf 56628003282983))) (node (node (lf 13355835527) (lf 7583703057) (lf 53332690034775) (lf 3309861)) (node (lf 10182981044251920580612) (lf 1144019321196298414) (lf 1062977070777794724) (lf 3309947)) (node (lf 120957017735308) (lf 14027448519) (lf 69826572574823) (lf 126459138850916)) (node (lf 127005875364007) (lf 119311441748167) (lf 2056411) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 102266796662930) (lf 140202833862863) (lf 3178821)) (node (lf 10256632912558071889926) (lf 125358017388676) (lf 131407143297191) (lf 117657945423896)) (node (lf 999903581619536014) (lf 62128917192721) (lf 140203773452495) (lf 999903581619536014)) (node (lf 128105521160359) (lf 123709622509721) (lf 69827176546398) (lf 128105521160359)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 14832853147) (lf 141303956250849)) (node (lf 927837190414786694) (lf 855785096552431766) (lf 141302345490649) (lf 3293521)) (node (lf 13745439023113) (lf 14631420108) (lf 136905372803303) (lf 131953610063926)) (node (lf 55528088969221) (lf 14698586323) (lf 9445818464106941382832) (lf 55528088969221))) (node (node (lf 13221666949) (lf 11745419407) (lf 1810651) (lf 3326217)) (node (lf 10403094675) (lf 4228309039) (lf 55531981545509) (lf 3244397)) (node (lf 1269787) (lf 15906480325) (lf 200118431940684) (lf 136353669906516)) (node (lf 56628540203047) (lf 972894631594852500) (lf 2039929) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 97318390276241) (lf 69825498701903) (lf 3309863)) (node (lf 10268876933) (lf 401441) (lf 61029808365639) (lf 100065222246416)) (node (lf 12819112091) (lf 14966972615) (lf 69826572574767) (lf 131956831289446)) (node (lf 1035927981531652230) (lf 122609976631495) (lf 17249034477) (lf 1035927981531652230))) (node (node (lf 92919001391241) (lf 1499191) (lf 14967070935) (lf 3293509)) (node (lf 118207768879251) (lf 56630687883271) (lf 1071984270166769830) (lf 131951596797976)) (node (lf 53328528744465) (lf 132506252353743) (lf 1080995317645164718) (lf 53328528744465)) (node (lf 6789194545579406164104) (lf 136903762026649) (lf 141304358887647) (lf 6789194545579406164104)))) (node (node (node (lf 2483134469) (lf 4228259887) (lf 1810525) (lf 3195139)) (node (lf 7674566190327676371080) (lf 136901614297241) (lf 8302034753247350751392) (lf 3277149)) (node (lf 13745371906056) (lf 7315529805) (lf 132506789388457) (lf 1753174)) (node (lf 125905692598437) (lf 14698569875) (lf 1007667) (lf 125905692598437))) (node (node (lf 2617319431) (lf 8781505959783715618958) (lf 15101305037) (lf 3277079)) (node (lf 1220629) (lf 1432213954964668462) (lf 486445941139456036) (lf 3211631)) (node (lf 1794203) (lf 8707854109071898083468) (lf 16175177933) (lf 126458199326806)) (node (lf 10847144912193109417990) (lf 52232641470535) (lf 140754200363192) (lf 10847144912193109417990))) (node (node (lf 13745036271621) (lf 1080961229026328744) (lf 12913288357932669026382) (lf 3244331)) (node (lf 1237015) (lf 55530505150469) (lf 495453140528414790) (lf 123154966773776)) (node (lf 10403111055) (lf 16040714383) (lf 13503584177088541343790) (lf 10403111055)) (node (lf 57727112241189) (lf 999917878962176150) (lf 17181917420) (lf 57727112241189))) (node (node (lf 9731940485) (lf 34088551759894) (lf 17114587351) (lf 3227975)) (node (lf 100615582834823) (lf 118211393151111) (lf 66527500755045) (lf 116559507521576)) (node (lf 1319065) (lf 123709085556881) (lf 508967238281003088) (lf 1319065)) (node (lf 8560118009301034123400) (lf 1117012018962530456) (lf 1153061709118554302) (lf 8560118009301034123400))))) (node (node (node (node (lf 155653) (lf 1532079) (lf 6241869907) (lf 17249067249)) (node (lf 13758734477) (lf 105015777091735) (lf 53332690051105) (lf 3244363)) (node (lf 118209782145171) (lf 647245) (lf 66528037642341) (lf 139649252048936)) (node (lf 15100813457) (lf 5839167571) (lf 141303419363561) (lf 15100813457))) (node (node (lf 10000343173) (lf 4228243471) (lf 1567303803656110156) (lf 3293443)) (node (lf 1204243) (lf 136351858360472) (lf 1859683) (lf 3293535)) (node (lf 119307817394313) (lf 6241755149) (lf 1117020816129425576) (lf 2031736)) (node (lf 125355869642884) (lf 50583239802900) (lf 2056419) (lf 125355869642884))) (node (node (lf 10134560903) (lf 7583703087) (lf 1810645) (lf 3244321)) (node (lf 46730922074117) (lf 140200551833775) (lf 1062977070778040484) (lf 3187075)) (node (lf 87971266199692) (lf 6375989319) (lf 15906480301) (lf 131956428636256)) (node (lf 127005875314855) (lf 47834259308566) (lf 8523833435) (lf 127005875314855))) (node (node (lf 9740061028098481635332) (lf 12550856883) (lf 123710025162959) (lf 3277119)) (node (lf 47832447000599) (lf 117111747289221) (lf 131407277777095) (lf 100065759117336)) (node (lf 999887088542466190) (lf 62128917192781) (lf 140203907735759) (lf 999887088542466190)) (node (lf 468400752277356552) (lf 136903762043093) (lf 69827243663423) (lf 468400752277356552)))) (node (node (node (lf 1204357) (lf 15906250925) (lf 6376087579) (lf 17249018097)) (node (lf 11745222791) (lf 855785096552530086) (lf 53332622934048) (lf 3178833)) (node (lf 118209782145159) (lf 1695949) (lf 132506789404901) (lf 123157516910646)) (node (lf 1351717) (lf 5839151123) (lf 9445818464107210014928) (lf 1351717))) (node (node (lf 11074117765) (lf 12819243183) (lf 15101305051) (lf 3178761)) (node (lf 5570224147) (lf 12550824091) (lf 1876069) (lf 3309923)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 62129722662989) (lf 125358553464916)) (node (lf 30239321546759) (lf 121510599237829) (lf 1859763) (lf 30239321546759))) (node (node (lf 11208417415) (lf 97318524493969) (lf 69825498701915) (lf 3162407)) (node (lf 10268876947) (lf 516145) (lf 1892455) (lf 3342715)) (node (lf 120956615032972) (lf 14966989007) (lf 62129856897103) (lf 131956697071716)) (node (lf 127005875298439) (lf 119311441748119) (lf 2056379) (lf 127005875298439))) (node (node (lf 84122371432581) (lf 417829) (lf 15101321423) (lf 3195205)) (node (lf 10256777027746147745798) (lf 125358554259588) (lf 1071984270166999238) (lf 123155503644696)) (node (lf 999903581216882830) (lf 12396644407632502292496) (lf 140203773452463) (lf 999903581216882830)) (node (lf 128105521160357) (lf 136903762043033) (lf 69827176546366) (lf 128105521160357)))) (node (node (node (lf 1409359877) (lf 1062946280693858444) (lf 14967070875) (lf 1157564758855909600)) (node (lf 2951695233922430500872) (lf 855784546461073558) (lf 123710025179297) (lf 3277139)) (node (lf 18143619768329) (lf 1679437) (lf 132506789404841) (lf 136351656640566)) (node (lf 6778298373) (lf 14295916691) (lf 9445818463007429755056) (lf 6778298373))) (node (node (lf 13221798021) (lf 16040452263) (lf 123709890928845) (lf 3178773)) (node (lf 12013756563) (lf 8523341879) (lf 57731139018789) (lf 3260781)) (node (lf 18925436955) (lf 13758931085) (lf 16175177957) (lf 139652204838996)) (node (lf 56628540137479) (lf 990909030104334484) (lf 141303956185305) (lf 56628540137479))) (node (node (lf 1122313) (lf 132503030833321) (lf 69825364451415) (lf 3326247)) (node (lf 14295441557) (lf 4161142816) (lf 61029808365607) (lf 1179664)) (node (lf 10805764239) (lf 16040714439) (lf 69826438291535) (lf 139653412798566)) (node (lf 1384489) (lf 118211661586583) (lf 17249034461) (lf 1384489))) (node (node (lf 684626317392527492) (lf 34088551858214) (lf 17114587355) (lf 3342661)) (node (lf 10268893319) (lf 1468220762757849094) (lf 1071983720075411622) (lf 139648178307096)) (node (lf 6509830169) (lf 123709085573265) (lf 1144046262788145326) (lf 6509830169)) (node (lf 8560118009301034123428) (lf 136904298930329) (lf 141304358887615) (lf 8560118009301034123428)))) (node (node (node (lf 2483200005) (lf 7449485359) (lf 53332555817045) (lf 3219847)) (node (lf 7674638247921714299016) (lf 136901614182553) (lf 9445746397716005191840) (lf 3293533)) (node (lf 17593863946248) (lf 6241755205) (lf 136904835899561) (lf 1835104)) (node (lf 125905424130181) (lf 981902380739747986) (lf 811091) (lf 125905424130181))) (node (node (lf 4764803079) (lf 1450033) (lf 15101305037) (lf 3293463)) (node (lf 1677893651) (lf 12819325111) (lf 468429893160960036) (lf 3244399)) (node (lf 14698111123) (lf 1695823) (lf 16175177901) (lf 131955757547606)) (node (lf 100617059377319) (lf 52232641470487) (lf 140754200232120) (lf 100617059377319))) (node (node (lf 22541666164741) (lf 1466419) (lf 12913288357382577635406) (lf 3260715)) (node (lf 30238247673875) (lf 55531042021381) (lf 495453140528414758) (lf 125353990062096)) (node (lf 12819062935) (lf 1712209) (lf 13503584176538181550126) (lf 12819062935)) (node (lf 216195324652584968) (lf 972895731106496662) (lf 17181917404) (lf 216195324652584968))) (node (node (lf 11611021453) (lf 105015777091763) (lf 17114587343) (lf 3293511)) (node (lf 118207768879239) (lf 127007486173319) (lf 57731273498665) (lf 117659019165736)) (node (lf 1319057) (lf 132505178579089) (lf 508967238281003056) (lf 1319057)) (node (lf 8560118009301034107016) (lf 1117015867454570648) (lf 1153061709118423230) (lf 8560118009301034107016))))) (node (node (node (node (lf 155655) (lf 12483674284) (lf 8255152219) (lf 17249067233)) (node (lf 9731956871) (lf 101717107859607) (lf 53332689952801) (lf 3260747)) (node (lf 12282159239) (lf 745549) (lf 62129454227497) (lf 1490998)) (node (lf 10805780625) (lf 6107603027) (lf 141303419347177) (lf 10805780625))) (node (node (lf 11074084997) (lf 7449600047) (lf 1567305453124878412) (lf 3318163)) (node (lf 1543675923) (lf 12819325107) (lf 6913040483) (lf 3318163)) (node (lf 6789122479188201341064) (lf 3984911095072614285324) (lf 1117024664621465768) (lf 2080894)) (node (lf 1368103) (lf 46734747664404) (lf 2056403) (lf 1368103))) (node (node (lf 11208302727) (lf 3288670225) (lf 1810637) (lf 3178789)) (node (lf 5704458261) (lf 17114325175) (lf 1044961022799544484) (lf 3219847)) (node (lf 990879889287708812) (lf 7449731143) (lf 1080994217999302828) (lf 136354475212896)) (node (lf 127004935774343) (lf 51682885550102) (lf 207816154374234) (lf 127004935774343))) (node (node (lf 84122371432583) (lf 12282388627) (lf 140202833862871) (lf 3326271)) (node (lf 47832446984211) (lf 125908377182341) (lf 128108608413863) (lf 1245208)) (node (lf 999903581619568790) (lf 53331750395921) (lf 140203907735727) (lf 999903581619568790)) (node (lf 101716168335525) (lf 119311441764505) (lf 69827243532351) (lf 101716168335525)))) (node (node (node (lf 1204359) (lf 11611185293) (lf 4501428942933745877018) (lf 17249018081)) (node (lf 13892706439) (lf 855785096552530070) (lf 53332622835744) (lf 3211601)) (node (lf 1253401) (lf 1794253) (lf 136904835916005) (lf 125356540198966)) (node (lf 2751766533) (lf 12470404365078758055954) (lf 9445818464107210014896) (lf 2751766533))) (node (node (lf 13221601413) (lf 16040468655) (lf 14832853205) (lf 3211529)) (node (lf 3025491222364862709779) (lf 1126004372998078618) (lf 59930162520133) (lf 3342691)) (node (lf 7969822190145161576584) (lf 14027432077) (lf 200118633341028) (lf 126458065109076)) (node (lf 56628540153895) (lf 990910679573217476) (lf 1728691) (lf 56628540153895))) (node (node (lf 13355901063) (lf 132503030849705) (lf 53332690001999) (lf 3211559)) (node (lf 117108257235091) (lf 516129) (lf 61029942616135) (lf 83572547584016)) (node (lf 120957017686156) (lf 16040730831) (lf 62129856897071) (lf 136354743648356)) (node (lf 819750800968704134) (lf 122610110881991) (lf 17114816731) (lf 819750800968704134))) (node (node (lf 92918464454789) (lf 303125) (lf 17114603743) (lf 3227973)) (node (lf 10256777044238822162438) (lf 1630279) (lf 1071984270166999206) (lf 125354526933016)) (node (lf 1318945) (lf 12396716465226540220432) (lf 131407143362735) (lf 1318945)) (node (lf 128105521225897) (lf 136904298930389) (lf 69827176415294) (lf 128105521225897)))) (node (node (node (lf 2483101701) (lf 1433647) (lf 14698569883) (lf 3162371)) (node (lf 114910844559503) (lf 101717107875993) (lf 141302345441489) (lf 3178845)) (node (lf 18143619751945) (lf 5436448837) (lf 136904835915945) (lf 139650191573046)) (node (lf 1315106069458231300) (lf 14698602707) (lf 1007715) (lf 1315106069458231300))) (node (node (lf 1105927) (lf 16040583343) (lf 15101305045) (lf 3211543)) (node (lf 14161240211) (lf 8523341871) (lf 59930162274341) (lf 3309933)) (node (lf 1269907) (lf 15906611405) (lf 132507057823949) (lf 123159664394326)) (node (lf 10846928735012546469894) (lf 990910679573102740) (lf 141303956054201) (lf 10846928735012546469894))) (node (node (lf 13745036271623) (lf 132503030833297) (lf 69825364418639) (lf 3162411)) (node (lf 117108257235077) (lf 1613893) (lf 56631493189671) (lf 116557896908816)) (node (lf 12819112087) (lf 13893165199) (lf 69826438291503) (lf 139654083887216)) (node (lf 26940786663461) (lf 122609976533143) (lf 17248919773) (lf 26940786663461))) (node (node (lf 756688309946753158) (lf 34088551858198) (lf 140202699579599) (lf 3162439)) (node (lf 12282175639) (lf 1468229558850871302) (lf 1908841) (lf 100066832859176)) (node (lf 6509830161) (lf 132505178595473) (lf 1974385) (lf 6509830161)) (node (lf 8560081976655523119240) (lf 1117015867454570708) (lf 141304358756543) (lf 8560081976655523119240)))) (node (node (node (lf 4630683653) (lf 4228243495) (lf 53332555767885) (lf 3227907)) (node (lf 7674638256168252850316) (lf 101717040758936) (lf 9445746397716005126304) (lf 3342685)) (node (lf 17593863929864) (lf 7315497029) (lf 136905372803241) (lf 1867876)) (node (lf 125905692565637) (lf 1744981) (lf 811059) (lf 125905692565637))) (node (node (lf 2617434119) (lf 3288719401) (lf 1843421) (lf 3326231)) (node (lf 46730922074131) (lf 140200551866551) (lf 486445941139210276) (lf 3285391)) (node (lf 10805797013) (lf 5436465223) (lf 132507057627309) (lf 139652339056726)) (node (lf 96218610196615) (lf 52232641372183) (lf 136904768684216) (lf 96218610196615))) (node (node (lf 22541666230281) (lf 450611) (lf 123710025195735) (lf 3309867)) (node (lf 47830433718291) (lf 1459212463857246212) (lf 468430992672604198) (lf 131951059927056)) (node (lf 12819062927) (lf 62128917192783) (lf 140203907735783) (lf 12819062927)) (node (lf 468400752277372964) (lf 999917878962077846) (lf 16779149532) (lf 468400752277372964))) (node (node (lf 13758505101) (lf 101717107957927) (lf 9371954918371161194702) (lf 3342663)) (node (lf 118209782161559) (lf 127008023044231) (lf 66528037642343) (lf 123156577386536)) (node (lf 1843361) (lf 1080987069898670284) (lf 508967238280806448) (lf 1843361)) (node (lf 2441262) (lf 1117015867454554264) (lf 1153061708313116862) (lf 2441262))))) (node (node (node (node (lf 141838207991812) (lf 11879686309) (lf 6376087635) (lf 141304358969585)) (node (lf 11745239183) (lf 105015642841255) (lf 53332555735073) (lf 3293515)) (node (lf 14429642887) (lf 745551) (lf 66527500738601) (lf 116560447045686)) (node (lf 15100813465) (lf 5704933395) (lf 132507057856721) (lf 15100813465))) (node (node (lf 13221568645) (lf 4058562945784431820814) (lf 123709890978005) (lf 3326211)) (node (lf 1812127763) (lf 12819325083) (lf 194620404039779) (lf 3342687)) (node (lf 7969714099905612644488) (lf 14027432133) (lf 1117024664621449384) (lf 117661971955796)) (node (lf 30239724216359) (lf 50583239688212) (lf 2056371) (lf 30239724216359))) (node (node (lf 13355786375) (lf 7583703081) (lf 1826911) (lf 3227941)) (node (lf 5704425477) (lf 17114325167) (lf 1062975421309026468) (lf 3277179)) (node (lf 120957017735316) (lf 7449862223) (lf 1957999) (lf 139653010145376)) (node (lf 100617059360903) (lf 122610110882003) (lf 2089211) (lf 100617059360903))) (node (node (lf 92918464454791) (lf 12550824083) (lf 15101321431) (lf 3350935)) (node (lf 47832446984199) (lf 116561924366468) (lf 127008828350631) (lf 116558433779736)) (node (lf 999903581619568782) (lf 62127843418129) (lf 132507191861423) (lf 999903581619568782)) (node (lf 101716705222823) (lf 136904298930391) (lf 69826438225983) (lf 101716705222823)))) (node (node (node (lf 9798992004) (lf 15906218149) (lf 14967087323) (lf 17248952545)) (node (lf 13892968591) (lf 828762948696850582) (lf 53332488618016) (lf 3244369)) (node (lf 18143619768341) (lf 1794255) (lf 128108608659625) (lf 126456051843126)) (node (lf 6778331173) (lf 14430150867) (lf 8892402629997261095088) (lf 6778331173))) (node (node (lf 11074183301) (lf 12819226791) (lf 14832853205) (lf 3293449)) (node (lf 10134659219) (lf 1564735) (lf 59930162520101) (lf 3178861)) (node (lf 7969822190145161560200) (lf 14832738501) (lf 200118633341004) (lf 131955623329876)) (node (lf 56627600613383) (lf 990910679573217428) (lf 137454121795762) (lf 56627600613383))) (node (node (lf 13356032135) (lf 132503030849681) (lf 69825498701911) (lf 3227943)) (node (lf 14295408787) (lf 4228259873) (lf 57731273252903) (lf 92368640737296)) (node (lf 10805797015) (lf 14027448463) (lf 69826572574799) (lf 139653278580836)) (node (lf 1035923583082487942) (lf 119311441649815) (lf 17114816699) (lf 1035923583082487942))) (node (node (lf 92919001325701) (lf 3355738132) (lf 140202699612375) (lf 3260741)) (node (lf 100615582834835) (lf 56630687948871) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 2214797329) (lf 12396716473473078771728) (lf 140203773255855) (lf 2214797329)) (node (lf 128105521160329) (lf 123709622493337) (lf 69826371108926) (lf 128105521160329)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 9224371956933029675162) (lf 3187075)) (node (lf 6493974569610265067656) (lf 136901614297257) (lf 9445746397716005191888) (lf 3244381)) (node (lf 17593863946260) (lf 6241787981) (lf 136905372803301) (lf 1736788)) (node (lf 95119098552453) (lf 14430134419) (lf 1007699) (lf 95119098552453))) (node (node (lf 1543577607) (lf 16040452239) (lf 15101305045) (lf 3227927)) (node (lf 7748434236364146507923) (lf 69823216672815) (lf 486445941139456068) (lf 3342701)) (node (lf 1532059) (lf 15906480269) (lf 132507057823917) (lf 125358687682646)) (node (lf 10847144907794660253702) (lf 1761367) (lf 140754200363224) (lf 10847144907794660253702))) (node (node (lf 22541666164743) (lf 132503030800529) (lf 12913153249393756520526) (lf 3195179)) (node (lf 14295408773) (lf 55531042086981) (lf 61029808136231) (lf 117657408552976)) (node (lf 14966841505) (lf 16040845519) (lf 13503521126143398363182) (lf 139654620758136)) (node (lf 22542605918217) (lf 999917878962176198) (lf 140754267504860) (lf 22542605918217))) (node (node (lf 756688309946753156) (lf 30239925518358) (lf 14967038159) (lf 3211591)) (node (lf 14429659287) (lf 127008023109831) (lf 62129454243941) (lf 1376296)) (node (lf 1297089471455625232) (lf 132506252353741) (lf 62129856946257) (lf 1297089471455625232)) (node (lf 8560118005452542083208) (lf 1008925627905638552) (lf 1153061709118554334) (lf 8560118005452542083208)))) (node (node (node (lf 4630814725) (lf 3154436111) (lf 1567305453124927572) (lf 3252619)) (node (lf 7674638256168252850312) (lf 136351858475176) (lf 9445746397715736690848) (lf 3211615)) (node (lf 101715094462613) (lf 5167947789) (lf 1117024664621465828) (lf 1884262)) (node (lf 94569275629700) (lf 51132995510293) (lf 679987) (lf 94569275629700))) (node (node (lf 4764917767) (lf 26941189333009) (lf 14832804045) (lf 3162395)) (node (lf 5704425491) (lf 17114325179) (lf 130307766132933) (lf 3342703)) (node (lf 14832378011) (lf 6376005711) (lf 15906676941) (lf 125359358771296)) (node (lf 127005338443943) (lf 51682885648454) (lf 1153058409375531192) (lf 127005338443943))) (node (node (lf 9739988966106397196292) (lf 417811) (lf 140202833862875) (lf 3326251)) (node (lf 30238247673863) (lf 1459221259950268420) (lf 495453140528185382) (lf 139647641436176)) (node (lf 14966841499) (lf 53331750412305) (lf 132507192058063) (lf 14966841499)) (node (lf 468396903785332744) (lf 999917328870719638) (lf 17181802716) (lf 468396903785332744))) (node (node (lf 112711552868493) (lf 101717107957911) (lf 1843297) (lf 3162443)) (node (lf 12282159251) (lf 117661570228358) (lf 62129454243881) (lf 125355600674856)) (node (lf 10805780625) (lf 1080978823360118928) (lf 508967238012370992) (lf 10805780625)) (node (lf 1433773) (lf 1794139) (lf 1148555359906676926) (lf 1433773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d66177844d077d 0x1d6e38784fd0e21 0x3a3aec4430bb9 0xf023afc06500d6) (w 0x165c2f647618706 0x1d9623a83d68ec7 0x1a3b3c0c5022d 0x2423b4c05700b6)) (q (w 0x16ac276476b846e 0x1dbe07181168edb 0xba23b8c5490bd5 0xeb41d785330062) (w 0x1dce1c885c90bae 0x17b43bac59904e9 0x11ac23083108eef 0x1dee2cf83c08ef3))) (q (q (w 0xc43bec0cf001d 0x9d23bfc3ad075e 0x171c2eb478184ba 0x99c13282c88f07) (w 0x1e161c183a284cf 0x3a3c3c0f707b1 0x18043c1478981e6 0x1cbc299872a8f17)) (q (w 0x1e3e0c0812c8f1b 0x1c5a3c8c4a509b1 0x1e4e372872307e2 0x1b9439183f30e35) (w 0x1e5e36286808f2b 0x176a359c6bd0d65 0x60409347998b8e 0x1e7630287988f37)))) (q (q (q (w 0x1c5a3cfc2c70409 0x16da3d0c71b07de 0xfa438c47a38c02 0xb1414847a58e36) (w 0x1ea6162828c8f4f 0x17623d5c5970bd1 0xacc2f647ad8b8e 0x1ec631a80e88f5f)) (q (w 0x87e111821f04e5 0x9ba111c17902c5 0x14a42ee47b384ba 0x1c923dbc4190f6b) (w 0x14cc2ef47b98c02 0x1896312863a8f77 0x1a1a31dc5a70bb1 0x7f4184865d0d4a))) (q (q (w 0x1efe20c85da8f7b 0x197e0fe86290cbd 0x1423e0c1c10521 0x172c10247c38382) (w 0x1f1e15782d28f8b 0x49a3c3c4790f0d 0x1b0431b47c982f2 0x1f2e22183ae8c6f)) (q (w 0x10bc3e6c4410621 0x18f6314863c8f9f 0x177a3e8c2070409 0x1c8a3e9c4450a72) (w 0x1c623eac6f70536 0x70c27847d787d6 0xaf615e82048fb3 0x177a3edc6010b71))))) (q (q (q (q (w 0xe0c1d247dd8a52 0x1f8623383dc8fbf 0xa3a3f1c5c30bd9 0x172420b47e58b5a) (w 0x1fa612d828e8fcf 0xe923f5c4310621 0x19740fe47ed8b3e 0x1fbe21e85da8cbb)) (q (w 0x103e207832f0621 0x4ee1cc813b082d 0x3a1ccc7630781 0x3a3f8c0fb01e2) (w 0x1c62077c0f901de 0x35c00747f385ee 0x1dfe3e7877e8feb 0x1dfa3fbc4790e49))) (q (q (w 0x13c17f8717071e 0x1fe6066800e8eff 0x91c16947fb81aa 0x103c1d747fd8566) (w 0x103e1ec87fb0762 0x174c2d747ff871e 0x47c07883af04d2 0xb4a08fc38f0ffe)) (q (w 0xacc13947ff8566 0x200e065800e9003 0x104c23e480581a2 0x5a40b083510827) (w 0x16bc2e983ae88fb 0x2026057800e900f 0x1eba405c27d0539 0x113c406c8010b32)))) (q (q (q (w 0x20462e385f6901f 0x1964409c6c10c39 0x204c3414815800e 0x1ec2409c309000e) (w 0x186e00386190c36 0xefa3d8c6c10d05 0xa940b54817889e 0x10c420b42a58556)) (q (w 0x14fc26148198272 0x20762ce82729037 0x5a240fc25d04e5 0x11143f5482182f6) (w 0x150c01883388fd7 0x2c41888205001e 0x5340a48139026e 0x172409d48238fd6))) (q (q (w 0x1f403c8311001e 0x84a412c7eb1046 0x2c4102800f005e 0x17740a681490b96) (w 0xdf4195832d012a 0x1fac1188091104a 0xcb60c784ba812b 0x5a40b182a70591)) (q (w 0xb263148626854f 0x1302313c2630b5d 0x772314c3a105aa 0x209e2828825831e) (w 0xefa414c2630409 0xacc40f482b8706 0x20be2e485ae905b 0x122a418c3f70b6d)))))) (q (q (q (q (q (w 0x14f4188483382e6 0x14f62c8858d0692 0x162e2c8820b0b15 0x16da41ac3cd0bed) (w 0x16da41bc5fd079a 0xd4417f483987c6 0x81241ec5fd1077 0x38c1e245cf8b9e)) (q (w 0x21064078704907f 0x21043924843834a 0x211641c87169083 0x1232423c47107b1) (w 0x1874003484986d2 0x167c1d1484b8c3e 0x472427c26f109b 0x4dc0b2485182e6))) (q (q (w 0x20ae227882a90a7 0x21561ce847f07ed 0x1c8442bc1730ff9 0x46a42cc6f70e0a) (w 0xcc0cf485b80ba 0x217e32f86be90bb 0xa32430c1c30ded 0x21960e488639052)) (q (w 0xbaa433c8610e09 0xaa42d742eb8066 0x724102886504c6 0x21a60df82048553) (w 0x1eca435c2af0bd5 0x4dc102486d818a 0x21c616d871c90df 0x213a40ac81503f9)))) (q (q (q (w 0xb542624873818a 0x31443983a70316 0x21d632c81fc90e7 0x1d3a43bc6830611) (w 0x20d42db48798c02 0x21ee39288358b8e 0x8140e685cb0c4d 0x16442c5822903ce)) (q (w 0x162e09c841683cf 0x21ea43ec5cd08e6 0x21ee3dc84e909ca 0x177a43fc03305cd) (w 0x130401982e7065e 0x202e0f2880a9103 0x772440c53f1101 0x1c743908505048e))) (q (q (w 0x172418888810a72 0x62c0d2880b0b5e 0x22062dc81e50dee 0xf2444087eb0bbd) (w 0xe7427384e50b6e 0x91c413488185ee 0x1bdc390871d1107 0x221e0b9848c910b)) (q (w 0xe74175833906b6 0x3143f6826e85d7 0x111c17584c105aa 0xa1410283d9041a) (w 0x62c27384e50392 0xbae17b83110dca 0x1bdc39087fd0e09 0x17242e582eb0ffb))))) (q (q (q (q (w 0x21ec27385af0ba6 0x7940b9880b0b6a 0xbae37288810c16 0x91c38e850503b9) (w 0x130439088898dee 0xbac1cb800f0066 0x79427384e5009e 0x6940c588810c16)) (q (w 0xc4429f81a085d7 0x174410785af072a 0x139c0f2880b05d6 0x9ba0d0c88105ee) (w 0x62c12d81e5818a 0x91c3e3828c85d7 0x5cc17588590dee 0x6842de83cf0c16))) (q (q (w 0x1394372887b1102 0x686440860b0e42 0x70c0c5886d0e09 0x1c820d0c6e50342) (w 0x20b443342eb8c16 0x1f1e43d81d3034a 0xa962e582a50b5d 0x182059c0b304d1)) (q (w 0x1c30a86170c56 0x22061b486d29017 0x532445c4710621 0x4dc156488d80f2) (w 0x21662ba8858911f 0x2214448c5410985 0xa9442c81c9040a 0x2222152c575034a)))) (q (q (q (w 0x1c7437b81a5031e 0xa941ca83111036 0x1f1c0d082f709ce 0x68627286e510f6) (w 0x8c4048817b0129 0xbdc027847f0342 0x4243fe40918aea 0x1fc0bd8822812b)) (q (w 0xd6c1b482050da6 0x7242d788870b96 0x16f43fe831104fa 0x111c1e683d108e2) (w 0x139c02780950122 0x21ec0b9857505ee 0x1fe3e384e50dca 0x17242d7825b1001))) (q (q (w 0x8a42c685390622 0x182c0d281cd0e0a 0x14e419485de8123 0x9f42d785c90622) (w 0x16e41e481e70122 0x13c390860b0b6e 0xbdc27384e909ca 0x2562cc85ec8123)) (q (w 0x1fc04841a19002 0x1a03fc87b0f8e 0x46a048c6170c2a 0x1da408e41e782e6) (w 0xc24341861f0c3a 0xf2607183c2854b 0x17fa1e8c0d90789 0xe0c1e44615858a))))))) (q (q (q (q (q (q (w 0x213c0c787368c2f 0x70c37d80c510e6 0x1c22341c4e709ca 0x6943c28683105a) (w 0x1a0e3008725018a 0x62c0c784c510f1 0xefc22682a48f8f 0xb543e381e504be)) (q (w 0x1c540e18703074a 0x107430084e709ca 0x1dbc1c186830836 0x205c17680c502e6) (w 0x1fc38c82ed0706 0x171c2fc42a58dca 0x139415288308d07 0x1fe23f839d00fe))) (q (q (w 0x13c3f9884505fd 0x1c92152c4e500fe 0x72434182a51086 0x155a152c4e9045e) (w 0x17b411287c790be 0x30408e47fd8bd2 0x187400387691047 0x5cc0fe86590c3e)) (q (w 0x38415a86f70c3b 0xefc1e2838b0ec6 0x1c9437282ed089e 0xa940e682810d06) (w 0x13a427285b9009e 0xd444088840854b 0xa940e183b705fe 0xa96274804f034a)))) (q (q (q (w 0x1c5c30fc3e30e31 0x16dc03f82a50cb3 0x97413b42a589ca 0x20c603f87168ed3) (w 0xc42420c44f0e31 0xec41d7832f085a 0xc43e783ac8763 0xf641d880af001e)) (q (w 0x13c17b83e3071e 0xf621d8c4471082 0xa1438c8841871e 0x1872421c4e50b7a) (w 0x37440b8763056a 0x1bdc17683c501c2 0xec41f187190386 0x201a30ec6e51062))) (q (q (w 0xe040b4816b027a 0xd441aa82ed102e 0x1dfa09ec3b705fe 0x13c09e884306a2) (w 0xa94418807f09ce 0x16f413e8281050a 0x1c1203fc4e50c3a 0x20c40d283b1101a)) (q (w 0x203c38c407f80fe 0x1fc3dc413d8e0a 0x9c007407f854a 0xa9617284c484fb) (w 0x51a1d8c033001d 0x1ec04e461d826a 0x18fe361863e8eff 0x2720fdc1fb0ded))))) (q (q (q (q (w 0x113c381480784aa 0x113c392480d8df6 0xe4c13285ae9063 0x2de09a80b69087) (w 0xe4c1328845819e 0x27c03e837c909f 0x16f242cc185012e 0x1fc14c84e507d6)) (q (w 0x21e6035809890e7 0x81243dc17900fd 0xa242d785cb0102 0xa640108029024a) (w 0xa1c144847c8053 0x20140a685d30b5e 0xe6c43d8029009e 0x18041aa847f0016))) (q (q (w 0x21cc02782ff061e 0xa627381c900fe 0x3bc00781350445 0xbfc1aa83510052) (w 0x16e403f8873009e 0xa603f829909ca 0xa4143c3f10b79 0xa603f84e50532)) (q (w 0x206c42ec85d0981 0xb9c262481b8a7e 0x16bc134800b033e 0x21ce40d83110b92) (w 0x206c43983950621 0x220c41687109037 0x21cc416870c90e7 0x180430581a50e4a)))) (q (q (q (w 0x80c2db811f1036 0xa6c02781cd03fe 0x16f43ea83eb0b7a 0x13942d883eb05ee) (w 0x1fe014807f09ce 0x1fc01481a50279 0x47e40887248053 0xbfc1a880290f72)) (q (w 0xa6274804f00fe 0x20ea03fc29b050d 0x1e5c34f413d87aa 0x116e22d83d58612) (w 0x3a273c07910f1 0x1b4a3cbc13500de 0xda424747d582ea 0x20ee07a828c9037))) (q (q (w 0x20f2439c3f10b6d 0xfcc2db4837906e 0xa6c0e6483d8e8e 0x20dc11785b90532) (w 0x17da117c04f107a 0x20f627485c708da 0x1bac385883f0e69 0x171c2fb8447107a)) (q (w 0x20d4274802905da 0x20da41ac4e909ca 0x139402788350502 0x1c9427285b909d2) (w 0x13942748029045e 0xa062cb83a4845f 0x8bc39286090e35 0xa6441d422f8052)))))) (q (q (q (q (q (w 0x9bc2ce84b8906b 0x20ee1f185bc906f 0x136241ec2f707ed 0x27a41fc3c30b36) (w 0x15242f44879810e 0x22161f685ba90f7 0x1434443c4a909dd 0x224e23183d69113)) (q (w 0x2256081839707b5 0x1b4a44bc103001d 0x129426d489980ba 0x19ae362866a9137) (w 0x2276026804f051d 0x1ef244fc3530ae5 0x13b2450c5530aaa 0x165426c48a38952))) (q (q (w 0x229e29485d8914b 0xa3a454c467093d 0x4a2455c3db09ca 0x16f2456c12d0046) (w 0x21c11c48af8a1a 0x22ce0e4828a9163 0x51a45ac3e11081 0x140438f48b7826e)) (q (w 0x22ee29985d89173 0x13ba115c22b0fa1 0xcac25047d1808e 0xb261648006917b) (w 0x22fe28485070e95 0xaf2460c08702d1 0xabc14842bd8586 0x15242bd48c3834a)))) (q (q (q (w 0x231e2a385fe918b 0x232612382450db9 0xb04148823102d1 0x233625284dc9197) (w 0xeba467c20704b1 0x12a427548d1886a 0x235607a812891a7 0x17f42fd85650b9d)) (q (w 0xc243d8866c91af 0x142439047b185be 0x81415f85fa91b3 0xd643b548db8b9e) (w 0x2ce15580b28ed7 0x1a155c18509cd 0x186400344e78c46 0x1e31080068c33))) (q (q (w 0x7f2310c65503f9 0x196c0fe46238cae 0x195633f830883fb 0xc2232bc6810611) (w 0x1a1c184465b8d0a 0xc2634483088cff 0x129a1c6c6930719 0x1aac25346818d5a)) (q (w 0x129e35484a68d0b 0x1712343c6c70b89 0x1b242e246898d96 0x192e361864a8b8b) (w 0x188233ac6c30ce9 0x1b0c32a46218d86 0x129e36184a68cab 0x188a30cc6c50c31))))) (q (q (q (q (w 0x1b1432b46238d8a 0x191e36086468caf 0x19b2327c6c10c9d 0x1b0433c466d8d82) (w 0x19be35e866e8cf3 0x7f2003c6bd000d 0x1af432d41fd8d7a 0x18be352862e8cb7)) (q (w 0x19ea338c6a50ce1 0x1a94348467b8d4a 0x1a4e352869a8d23 0x139a34dc6a50d45) (w 0x1a9433f44e78d4a 0x199633386648cff 0x194a320c6670c81 0x199c31846538cce))) (q (q (w 0x199e43282908c63 0x9ba351c30d0ee5 0x63c41b46a58b3a 0x1aae0c784bc8d53) (w 0x13ba356c5070e39 0x16942ed46bd8386 0x1b0e21a86c1875e 0x1ef2362c2bd0519)) (q (w 0x1b1e25c84bb063a 0x1b26289855d0b19 0x1c72365c24905a5 0x140c39747738a06) (w 0x140c3a848378e56 0x110c2ef486589f2 0x237e16a83b291bb 0x170427985470bd5)))) (q (q (q (w 0x11e440848e18b46 0xe1c1c2881291c7 0x239e1b1848e91cb 0x177c2ed820b0f89) (w 0x6a40d788148f8b 0x23ae2e385fa91d3 0x13ca476c0db1095 0x112c3f148ef8ae6)) (q (w 0xd741b183088fc7 0x23ce295830891e3 0x17a247ac2c911e1 0x177247bc8f10b86) (w 0x14ac2bc48f98b4e 0x1c31c80ec91f7 0x123c3db858091fb 0x188c33082b88f6f))) (q (q (w 0x11c41ca88188cc3 0x1ad429848198b92 0x114418448ff8cfe 0x23c4247848d083a) (w 0x240e13082749203 0x106c1d0490581b6 0x106c225848a920f 0x242e23c88ea9213)) (q (w 0xc42486c4190fb9 0x167c13a490f88de 0x244e20d848a9223 0x1372473c41d11cd) (w 0xcd42ed4915835a 0x222e23b888a922f 0x2466252854909b1 0xe8a48dc59904e5)))))))) (q (q (q (q (q (q (q (w 0x14a42bc491d8832 0x248603d8096923f 0x37c4764923810a 0x249611282d291db) (w 0x3a493c47707b9 0x225a080c101020e 0x86c2f548978216 0x86c2f749298432)) (q (w 0x195c346492b8432 0xb14475492d86da 0x14ba498c603125f 0x24a2499c6550d5e) (w 0x246e10c82171236 0x19ca49ac01d0979 0x24de00e82dd0592 0x2042458c2c11161))) (q (q (w 0x180c47549398c06 0x86410b82789277 0x24fe01f84dc927b 0x250610d82171135) (w 0x250e02d80c30239 0x23924a2c4a50971 0x251e1d183a705ae 0x25261a1834709b1)) (q (w 0x17ea49fc03d127d 0x252e2e382c508f2 0x9ca16ec31505b9 0x129425b494d855e) (w 0x24d60c88934929f 0x2546183830506d9 0x254e18d83210979 0x212c34c80bd0845)))) (q (q (q (w 0x1ada4aac8770cb6 0x24fa4abc52f0cbe 0xe3c1d94959894a 0x2576301872092b7) (w 0x17a24afc7990e49 0x2586228848d0682 0xe8a4b1c4af0b41 0x78a4b2c0bd0156)) (q (w 0x17b24b3c19100b6 0x4241494969855e 0x25b622383dc92d7 0x25b24b7c5ad07b1) (w 0x14ec3d6496d85da 0x21ae2a3886a92e3 0x19724b9c6030f31 0xad41694975847a))) (q (q (w 0x15840e484ec92ef 0x25ee301897092f3 0x77a4bec38f07bd 0xe141d0497f834a) (w 0x260e2e585dc9303 0xc424c2c4a50975 0x151c2f449878b92 0x262e17683dc9313)) (q (w 0x122a4c6c5cb0bb1 0x8d446d498f867e 0x25c64b888eb1022 0x17624c8c8190621) (w 0xb1c46b49938a76 0x1144225867e91af 0x11442258876932b 0x157c3f984f0932f))))) (q (q (q (q (w 0x241e1c289069333 0xeba4cdc5a907bd 0x1c5c4cec38f07c6 0x17ba4cfc0b90832) (w 0x4243d449a18a8e 0x269630087ac9347 0xf7a4d3c60111d5 0x13ba4d4c0d905da)) (q (w 0x1dda4d5c3df0b52 0x8cc0e647778566 0x5320e6c4ef09d6 0x8d42b849ad888a) (w 0x245e48b89a4935f 0x5324d8c397001d 0x10fc3c149b380fa 0xb1c2fc47838a72))) (q (q (w 0xb0445945658aca 0x26d604280969167 0x15ca4dbc6070b6d 0x101c2d049b9869a) (w 0x94c12682049377 0x26f619882e8849b 0xbca4a4c9490919 0x263c24749bf8082)) (q (w 0xac40d88272931f 0x23b40d982769383 0x270e32e887509ce 0x25241a0833d09b1) (w 0x271623783d69293 0x271e16d80c3074d 0x1784275822f09d9 0x27261a98300845f)))) (q (q (q (w 0x109c18844e389c6 0x4f6026813c884f 0x16ea2fcc5710bf1 0xed24e5c3f30c1a) (w 0x14cc2eb49cd886a 0x274602281ce939f 0xf6c23180470601 0x1143e849d387b2)) (q (w 0x275607e83d88fa3 0x275e37f85030e01 0x73a4ecc1c70521 0x276e027823309d2) (w 0x16ea4eec065001d 0x1f941ed49df8c16 0xd4418049e181fa 0xe5c1ed89e387b2))) (q (q (w 0x5fc079812c93cb 0x15242f749e780ca 0x4a4021812e93d3 0x27b607b812893d7) (w 0x27be048866905bd 0x17724f8c76b0bfd 0x169c4f849f38a82 0x27d628885b893e3)) (q (w 0x27de275802909d9 0x16e24fcc4a90985 0x1ac09249fb8a2e 0x12a426049fd81a2) (w 0x41400749ff8a1a 0xe3c1ed4a0181fe 0x28160e588889407 0x27da4fdc60b13f5)))))) (q (q (q (q (q (w 0x16e2503c50d0952 0x153c2f44a098a1a 0x283621a85de9417 0x15fa507c10b1405) (w 0x101c1d14a118492 0x12a42d744078802 0xeb401883ae9427 0xebe0b981168063)) (q (w 0x17f450ac23702d1 0x7f60fe8686942f 0x1e1a50cc55d0bed 0x12623c3c38f07ca) (w 0x11a42fe4a1b86b6 0x158c23d85fc943b 0x28862e387ee943f 0x49a511c53f0bb9))) (q (q (w 0x2896068814d0042 0x1fba513c5c70ac9 0xd441ed47ef8c1a 0xf8c1ec4a2987b2) (w 0x5fc03881249457 0x28be17b8764945b 0x16da518c24505a5 0xacc2f54a338a22)) (q (w 0x28de28685b6946b 0x28e61eb804d07b1 0x28e251dc2f907b9 0xf7a51ec38f07c6) (w 0x18442db4a3f820e 0x14cc2614a4187ce 0x29160be849a9487 0x291e12e82b304e9)))) (q (q (q (w 0x26be2fb89af0bf5 0xf7a407c1ad101d 0x34c3e542f985f2 0x292e1c783e51493) (w 0x28e2526c5290eb9 0x22f42ef4a4f8b4a 0x294612e85a0917b 0x28ea4c6c5331319)) (q (w 0x131251dc46301f6 0x11743f34a538952 0xeb42d285d694ab 0x291a52bc3270656) (w 0xe5451c4a5981c6 0x297628a85bc94b7 0x267252fc2470afd 0x1f40504a6181a6))) (q (q (w 0x171c45d4a6386f6 0x164c1a6858c94cb 0x289e3018a2694cf 0x16324b8c60312e1) (w 0xc041eb45678ace 0x211e1ca884694d3 0xf62535c2990b79 0x70c0fb4a6d872a)) (q (w 0x29c6294858094df 0xb141494a738bba 0x29de30787ba94eb 0x171c29986030bad) (w 0x29ee30085ba94f3 0xc0253ec60b0b71 0x10d41d64a7f809e 0x2a0e0e1828e9503))))) (q (q (q (q (w 0x2782542c1810251 0xa1a4f0c045008e 0x144453e42878532 0x2a1e32781b894fb) (w 0x26c2544c20d033d 0x26c61ee83d905fa 0x270413b80a51029 0x2a361f58a6a9517)) (q (w 0xf0a116c22d0ae5 0x10041844a8f8706 0xfb42db4a918642 0x2a5630587ba9527) (w 0x136426e82210369 0x2a6625486bc952f 0x81254dc1130919 0x31c16449839306))) (q (q (w 0xe5452a4a9d817e 0x1dec13a4a558852 0xe544e2477b81c6 0x1f2607987c8938b) (w 0x7d254fc3f50251 0x2a86036819704a2 0x15c254cc50f1531 0xf0a551c23706b2)) (q (w 0x2a9607382770082 0xe62553c33d05e9 0x1712554c2b3089e 0xabc41a4aab8cfe) (w 0x6ec1608290955b 0x17fc22383c0955f 0x228e0e488a29563 0x1aea559c5290971)))) (q (q (q (w 0x1eac1e046bb8cf2 0x2ade02e811c956b 0x1eda55cc55d0d05 0x2aee124836902ea) (w 0x2af628e86070b71 0x2afe2ff85a507bd 0x13b4560c35305fd 0x3e403481249587)) (q (w 0x2b1e56186bc958b 0x16f2564c3f30b7d 0x8442a24acb852e 0xfdc5654337866e) (w 0x272e14c89ca959b 0xeca567c3ab13fd 0x110c2ed4ad18b4a 0x1c4125887895a7))) (q (q (w 0x2b561a584a090f3 0x20ca56bc3170845 0x165c40b4ad9889e 0x223a56dc961067a) (w 0xd6c246488f84c6 0x2b7e222887e95bb 0x2b8629c83770b25 0x234245ec4391179)) (q (w 0x28aa571c38f07c2 0x180c55c4a2b871e 0x233627c88cc9573 0x2562572c4f91135) (w 0xca452b4ae789f2 0x2ba63018a6494af 0x1a8a562c2951589 0x13dc48c46a3885a))))))) (q (q (q (q (q (q (w 0x2bae27c89449233 0x245a4f2c00d13c9 0x5bc51849178b8e 0x1d4004807695db) (w 0x1de300891680eb 0xc2248bc18f0f65 0xcb2577c41b083a 0x10f43dd432d894a)) (q (w 0x2bce45c86f695e3 0xcb257ac8990dc9 0xcdc0a64af789f2 0x205257cc5df066f) (w 0x9bc10c80a5127e 0x97440f827703ba 0x4c1374afb835a 0x9ba57dc25d15f6))) (q (q (w 0x15c0ef4afd8326 0x18144084aff835e 0x2c0e14b85b89603 0x164e29d82550b25) (w 0x177a582c91d0bad 0x2b7c2614b078662 0x2c2e28e8b029613 0x136a586c3f90935)) (q (w 0x86610d8219103a 0x16ba40ec0e30231 0x10e41884b0f8b8e 0x24da589c4291623) (w 0x2c5608e811b014a 0x7da58bc0dd0781 0x1c0a58cc0690382 0xbbc4094b1b8a0e)))) (q (q (q (w 0x204e3b083bf01ba 0x2c7632b869f08b1 0x5a258fc52b096d 0x98413b4b2182f2) (w 0x8842ad4b2381ca 0x2c9e3b98720964b 0x1c82594c56b0bfd 0x2b5424d4b2b86d2)) (q (w 0x2cb6300881095ab 0x1272597c43d0bb9 0x15fa21dc3770876 0x282a598c2170442) (w 0xf845404a0b8b2e 0x2cd647f85789667 0x9d4139803d01d5 0x12c02783dc966f))) (q (q (w 0x170c22985e89673 0x1dd63ba85ea9677 0x1ef259ec67d05e9 0xc4259fc45308aa) (w 0x24ba1bcc37906e6 0x16a41d94b418c0a 0x123418b848a9687 0x2d1e30585b6968b)) (q (w 0x7e25a4c51b1595 0x1d425a5c0690382 0x2c2a5a6c54f0aa6 0x19440db4b0b8c16) (w 0x13e43874b4f89ce 0x196c34c4b518e1a 0x6d25aacad716a7 0xa3a5abc4e70ca2))))) (q (q (q (q (w 0x143c2764b598eda 0x7c25adc4a90386 0x2c420b4b5d80e2 0x12e418e852e96bf) (w 0x2d860c784a5065a 0x4b25b1c0910c55 0x6d25b2c18500e2 0x17ba5b3c8750c9e)) (q (w 0x10145554b6988aa 0x244a555c5a1128e 0x113c2f749138892 0xf62343c5a10d0e) (w 0x2c1a5b5c3970206 0x63c1374b07865e 0x7e401281f296db 0x2dc62d385d696df))) (q (q (w 0x21025b9c2110299 0x112443b4b7581fa 0x6ec4144b77889a 0xa5c148828d1053) (w 0xa4441486c496f3 0x2dee15e85fe9053 0xcd619a832b0931 0x2df612e80e304e9)) (q (w 0xbfa5bfc1a509e5 0x19e417a4b81808e 0xbf451f4b8390ee 0x2e1607e828e947f) (w 0x4625c3c1ad103d 0x262c26f4b89818a 0x2e2e0d681e09317 0x2cf25c6c18f03c5)))) (q (q (q (w 0xbb41e84b3d8592 0x2e3e27983d18526 0x2e4613b859f0791 0x49242ec85d0985) (w 0x2c40074b9381a2 0x2e5630d83c28163 0xf2221bc4370939 0x2cca488c0e31222)) (q (w 0xe3c0184b33871e 0x1f941ec4b97886a 0x2e6e07a878e9733 0x2e7614a80f50521) (w 0x23a25cfc2250f79 0x2d8c02f4ba184be 0x2e8e0b982d296c7 0x2e9608487e507bd))) (q (q (w 0x186a5d3c16d05a5 0xe0c1d04ba9817e 0x3dc45689b09757 0x1241804bad8302) (w 0x2ec605d89c2975f 0x3fc4224bb38182 0x12ea422c39304ca 0x23320c8c19105b6)) (q (w 0xefa0d7c1af05e2 0x1602505c33d1416 0x3841644bb5848e 0xc642984bb781ba) (w 0x2eee0ae80969773 0x1d825dec8f10919 0xe45c84bbf81c6 0x1f2a5c8c0e30076)))))) (q (q (q (q (q (w 0x188c3264bc187f6 0x2f1618b85809787 0x22d25e1cbc3036d 0xad432e4bc78212) (w 0x152445287709793 0x2f2e5738a8e914b 0x136a5e6c3450611 0x152443d8bcf8b2a)) (q (w 0x2e4e0378b9297a3 0x4b25e9c4490f79 0x89426d4bd587ea 0x1c31c4bd7843a) (w 0x99405b4bd9966e 0x129457d81de97b7 0x5d45184afb831e 0x2f761fa87c89463))) (q (q (w 0x4625efc0c71095 0x15fa5f0c05701c2 0x1b2a5f1c347067e 0x2143674be582de) (w 0x2d062368b4097cf 0xe825f4c60511d5 0xbc41e14beb93de 0x2da25f6cbb70592)) (q (w 0xb7c3d886711792 0x2fc620285a097df 0x1825e5c2f11795 0x1a642104bf382de) (w 0x1a74210465b8cb6 0xefc5db840717eb 0xe8c1d2831b0786 0x15744084bf78706)))) (q (q (q (w 0x2fee183842097f3 0x2ae25fecaa7077d 0x106c43b4bff858a 0xefc5a2848b067a) (w 0xe82600c383091a 0x85c0dc4c0385ae 0x19520dcc1df03c6 0x10845fb86950686)) (q (w 0xe8c1d2831b080e 0x2edc5774bf78706 0x120c2268117180b 0x462603c3830746) (w 0x30265db82c900ae 0x2b2605c04103bd 0x190416482610266 0xc6c16d8b910612))) (q (q (w 0xe8c1d2881d080e 0x1d841c183c90686 0x3744f743c981c6 0x17a2606c31b01c2) (w 0x30462ee8c0f8b82 0x78a578c60f15e1 0x304e00f894305a2 0x13542d04c15802e)) (q (w 0x306618d89ee982f 0x1ec260dc01713dd 0xf0c08c8343002e 0x307e00b811c983b) (w 0xe941d18c070906 0x101c60e4c078706 0xe8c1d2831b0ec2 0x135c13c4c1d8706))))) (q (q (q (q (w 0x135c4124c218eea 0x2d8447488829847 0x3842108307167a 0x1a741d183a50636) (w 0xe0c1df8c090d6e 0x1d84606876101ba 0x30541c183a3074a 0x2fdc0628383074a)) (q (w 0x304c1d24c09818a 0x302402d83830186 0xcf454d81b89813 0x1864577864d1026) (w 0x38c16d818f176e 0xefc3b080e101ba 0xe8c20e841b074a 0x21420dcc383018a))) (q (q (w 0x10740dc88139836 0x38406283a3074a 0x6e61c1876101ba 0x301a54dc173091d) (w 0x6e660481b9018a 0x17b42f784051799 0x2edc5e6c4e71792 0x38406e831b05b6)) (q (w 0x79416680949813 0x306c08e8c0d003e 0xc6c5a087031812 0xefc06283a3074a) (w 0x1bd407080dd0706 0x1bf40dc876101c6 0xec5f94c0d8372 0x2edc1e18119022e)))) (q (q (q (w 0x2d043814bf38c62 0x1bd45f9830908aa 0xe9418d82db0792 0x101c37e83830746) (w 0x2fce0dc80c5181a 0x2d0438184550cb5 0x2fcc60e80e30dea 0xe0c1d183a50636)) (q (w 0x31460684070dfa 0x5cc60041b98372 0xe0c1d282db1096 0x301c3b080e101ba) (w 0x38440980c50372 0x6e4603876101ba 0x3141d183a50636 0x181451041b98706))) (q (q (w 0x28863ce87249027 0x2fce2b582c70d05 0x30363828b410e49 0x2cec17a84d10b41) (w 0x13c2609c307080a 0x171c4e749a19342 0x309631280e8982b 0xbd42d0867b0d09)) (q (w 0x2f32342c307080a 0x6a43de4bcd8592 0x2a1c43a4c2785de 0x18f400180e8950f) (w 0x106c18d8aef0f62 0x2f4446189e89853 0x30ae1a28c109187 0xa32616c1cb09dd))))))))) (q (q (q (q (q (q (q (q (w 0x78a617c5c112d2 0x25d200dc0130036 0x1940284c25984a 0xb1c4604c31810a) (w 0x30d601f861a9867 0x8fc43a4c37877e 0x78c1658094847f 0x30e600b801f04de)) (q (w 0x2ea261dc081001d 0x30e45e64ba9818e 0xc225e6c3a50636 0x17bc2f683450b86) (w 0x170c1a2865a9873 0xb7a61ec5ed0bde 0x30f45e48c3f8ce2 0x1ecc0c789ee9883))) (q (q (w 0x1d841df803f01ca 0xe0c1d183a50636 0x20b40d388149887 0x1d841c183bf007e) (w 0x1aa2622c0bf018e 0x6346214c478a5e 0xe0c61b4c438f66 0x24343554c378ec2)) (q (w 0x15442f74c498742 0x9bc12f8c369897 0xe0c1d2818f05b6 0xc6c62083be986f) (w 0x63c1c183a3074a 0x97c5e64c41831a 0xfc6208bcd84de 0xe0c1d18761077e)))) (q (q (q (w 0x313601f8ba89883 0x1d841c183bf1882 0x31046228c429883 0x2140284c418372) (w 0x313e3ac87b0988b 0x314620e841b1705 0x313c628834517dd 0x1d841df803f031a)) (q (w 0x30dc20e841b074a 0xe8c5e683830746 0x1d841c183bf007e 0xe0c1df803f1752) (w 0xd1459e4bcd8ec2 0xacc5c385ef17df 0x2f340728c43018e 0xe0c1df803f0372))) (q (q (w 0x1d0a5e6cc410ec2 0x2d043a74c378f3a 0x186a620c70d0e7e 0x78a621c03f031a) (w 0x310c61a8017184a 0xefc1d28c25807e 0x1d52621c7610706 0x1a14268857b186e)) (q (w 0x310426385290a66 0x168425182d50832 0x63c0c58383080a 0x19bc16f44c7847a) (w 0x1a1618d84210d32 0x131c43a866d05bd 0x9bc0c7831b0d0a 0xe94621800304be))))) (q (q (q (q (w 0xe0c1df803f0746 0x131e5e681b90ec2 0x77a5e6c43d0e35 0x21d411f821716c6) (w 0xc0c5fd423f9096 0x23a411f81dc97f7 0x131c0dc8c4c986f 0x131e3b08383077e)) (q (w 0x21d2621c0a50c35 0xe92627c1dd034e 0x2a2a60cc3a31832 0x2fec5f54a8b835a) (w 0x10143444beb8606 0x31c0c687b298a7 0xe0c48b8c1898ab 0x25d46274c5798aa))) (q (q (w 0xb2434e8bea989f 0x2cf412e8a8a97d7 0x313a545c38317d6 0x212c2738a8b031e) (w 0x39c0728c5518ae 0xe0c2638761077e 0xb342538686898f 0xb7c24686690cde)) (q (w 0x97c3ac833d068a 0xfc6128c290006 0x106c3b08383077e 0x39462b44a7883a) (w 0xefc3b084a7007e 0x313a253c39f0706 0x212c30d866f84da 0xfc05280c709ce)))) (q (q (q (w 0x1a1e3b08383077e 0xe92545c4e712e9 0x129e1c184a70d0e 0x31c4f783150911) (w 0x129c1d183a1014a 0x1d841c183bf007e 0x311a253c1b9098e 0x1adc4128aa71662)) (q (w 0x30dc32e823f0cfa 0xb6c12f82c909ce 0xe8c1d2826f083a 0x313c30d423f831e) (w 0xefc01f84e71096 0x31c05f87610706 0xefc3b0803f047e 0xe0c0dc84c7031e))) (q (q (w 0xaf4475423f894e 0x273c2eb87110a82 0x180c3a144a78b8e 0x1a1e25384c78c0a) (w 0x24c638689310e95 0x4e41ac8a230621 0x5e40b281690bfe 0x180c3788711058a)) (q (w 0x288e2e38931094e 0x180c37880f50e21 0x129e4988a23094e 0x180c498c92f0e09) (w 0xd642ff4a23888e 0xb140bc831102d2 0x10c45f5c44501ea 0x129c51186f10e22)))))) (q (q (q (q (q (w 0xc42511c4470b8e 0x288c11f4c258112 0xdc44c34a238372 0x288e511872498af) (w 0x1ad4226869317f5 0x101c4a9852f1266 0x63c1c183a30d52 0x1ad6497870a8a5f)) (q (w 0x24c2605c03b1815 0x1c3a498c4c7088e 0x212c0d7892f17f2 0x180c62482d716ee) (w 0x5325fcc4470706 0x81418884450106 0x4dc551856b06b2 0x5940b485ff0272))) (q (q (w 0x1c4407a82c502f2 0x171c4988bf90de2 0x2fc06380b9088e 0x77e01b81de9263) (w 0x6e411f89310a5d 0xf0c01e81de9263 0x24c439241df9816 0xc6c32d49319446)) (q (w 0x2fe61d183a51447 0x1272605c0c70f61 0x1c745e689cf18ae 0x1b9438d81810c1e) (w 0x302e60583131893 0x8fc22381b91891 0x302c1d0865b0626 0x114c22a8bf9088e)))) (q (q (q (w 0x6e4498823f089e 0x300a605c7210706 0x2fc164830912a6 0x63c29781df018e) (w 0x24c422984551816 0x1ac2297c23f0706 0x120432d46b19096 0x101c18d88ff0b02)) (q (w 0x91c5f183a3074a 0x300e18e85809263 0xc845e24c0b862a 0x1ad43a34bc58cb6) (w 0x2a22624cc0d0d6b 0x1ed42bd402b8056 0x171c16285ff0a8e 0x1ed660687470e16))) (q (q (w 0x1bac3a38beb0e15 0x31243da85d3087a 0x1ed6123844707fe 0x116434f8c0b0cad) (w 0x1a7e1238be30f6a 0x1ed65f184011789 0xe0c3da869f0741 0x300c184469f848e)) (q (w 0x9b40ef4a8991e2 0x2f8c5448bc5953a 0x11241c18931048e 0xe845e28aee97d7) (w 0x24c41238be317d6 0xc7447f4beb8706 0x300e1238be30b02 0x300c18a8bc50611))))) (q (q (q (q (w 0x1ed434f83a108a6 0x91c5f1893117d6 0x14bc11f81b90706 0x1a7e2a088f88a5f) (w 0xb6c548825f0591 0xe8c1d286a904de 0xd0c5ca4931831e 0x9bc49882db04be)) (q (w 0x24c60c78383074a 0xf0c1a18c371679 0x24c405f80c70c36 0x14bc1c1818f03be) (w 0x2b20dcc23f0372 0x11343d841df81ca 0xe94203831b0d0a 0x14be1c18c550746))) (q (q (w 0x2fc42584e70cdd 0xe0c12e8aa50a5e 0x8fe0dc823f18aa 0x2fc273884b189d) (w 0x2a9411f818f0f66 0xe0c0dc825d18aa 0xd0c07483c28373 0x2a7400383090c72)) (q (w 0x8fe05f80c70706 0x1baa297c1ad09bd 0x19c4324461b961a 0xb14463463985be) (w 0x19be2d184c08c93 0x19c6385860f0e21 0x1302342c56b1601 0x39448148c78a16)))) (q (q (q (w 0x24c619d83109207 0x231a5cac541033d 0x74c0dc48c78952 0x93c2b088b08373) (w 0x3141d14bc58392 0x2a92601c6f317d7 0x30de54e8c0b84ba 0x14640cc85370991)) (q (w 0x20a616288288a6f 0xb143d485a70bf5 0x27c40b44c4981ea 0x3d416287a9145a) (w 0xc1422c49f1958a 0x159446d4c4f8606 0x315e06286e28acb 0x30da62ccbcb0ddd))) (q (q (w 0x24fc54b4c378706 0x317616b871c98b7 0xf0a62fc17913e1 0x2edc08d82c90076) (w 0x2f61c18173017a 0x30dc544c2d11511 0x2f418a830898c3 0xe0c1d0801d1536)) (q (w 0x6e437b4a9b8f0a 0x49403886d298c7 0x294e2878a5298cb 0x1baa633c4d5036d) (w 0x112454d4c69818a 0x14cc2644a9b889a 0x14fc1884c6b8a32 0x31be551816898db))))))) (q (q (q (q (q (q (w 0x176250bc2c7142d 0x3143784c718a82 0x1ec03e854498e7 0x2ca263ac14d0bba) (w 0x30ec1024b29858e 0x5340a38137026a 0x4d45ee800e9877 0x5e40a6814700f2)) (q (w 0x113461b830897bb 0xe8462e8c778892 0x317638283830746 0x171c39086031175) (w 0x31dc18a848f18c2 0x11341c183a30742 0x317662e87050892 0x31865f1824310e9))) (q (q (w 0x90c40f82210af5 0x168425688750562 0x9746308b1d0812 0x131c5e687988813) (w 0x1a9c627884b0812 0xe8400e8c0b186e 0x1c141c183a3017e 0x1a9c62782df18ba)) (q (w 0xe8400e8c370ce6 0x1c1462e83830746 0x20c18844098e4a 0x4dc09c8205098f) (w 0x15a43f5814d028e 0x27c2627c5c71652 0x24bc3018701052a 0xc4403c89ac93e3)))) (q (q (q (w 0x1dae1ac876b001e 0xd41888313047d 0x9c409a81390ed6 0x5a42ff83590172) (w 0x111c07a82c502ca 0x5960bc84490b8e 0x8fe54d87850dca 0x26b63c2881318d1)) (q (w 0x1bf454dc29518bd 0x2d0405c84470372 0x102411f89ad0f0a 0x3d40bc8a9e847f) (w 0x51a4d6c29508fe 0x1e5e07a81250f2e 0x1d1c0c3843d158a 0xa541d180b9135a))) (q (q (w 0x102411f87031806 0x16c41c183b7073a 0x30c05e423f8372 0x102606c8a8e817b) (w 0x46a4d6c1c31545 0x3e43e0405580aa 0x315c60386e281f3 0x212c09981de8f83)) (q (w 0x30dc13783a5003e 0x19041c18c0b04ba 0x1bc42a38a1083bf 0x171c30186cd0bfe) (w 0x190649782c502f6 0x301c3204a11818a 0x1f0424084471422 0x2ddc2268aef03be))))) (q (q (q (q (w 0x190611f8401083a 0x151c6278c591669 0x171c30185ff0de2 0x31454e892f058a) (w 0x1f0424084470172 0x2ddc2268aef03be 0x190411f8401083a 0x12b412186c68c83)) (q (w 0x2cd42bc857f096a 0x17fc30185470de2 0x301c2e3892f058a 0x11342238383074a) (w 0x2bbc0ef87c10c82 0x1134240841d16ee 0x3072256c23f0802 0x1ed21e4c3c901c6))) (q (q (w 0x1cfc08e868705a2 0x111c5fb82db002e 0xf241c183a50832 0x8fc25686eb18d2) (w 0x180c50c870e8793 0x171c25387111796 0x2aec61986d0895b 0x1c3c17883c301b2)) (q (w 0x171c2568c3b1652 0xd4086838302f2 0x15fc11282b8895b 0x12b2320c2490d96) (w 0x77c05c8a9d02ca 0x1134577841d10ee 0x10641e48401021a 0x2aaa0b2c447047e)))) (q (q (q (w 0x286412f870f094a 0x1c4416d86031096 0x129e2e383a5094e 0x1294425825f1555) (w 0x2f72343c3a505b6 0x10642d883b7073a 0x6e437a8071047e 0x51c03d886e8f6b)) (q (w 0x1ed436847c1829a 0x10640b284a70c82 0x120c3328383088e 0x107443b81df0902) (w 0xf24086844d15de 0x25a3dac23f0802 0x504163820504a2 0x2140b18169026e))) (q (q (w 0x32c068800f01e6 0x190436880710f6a 0x10642238383094e 0x59433284830902) (w 0x77c0dc86f502f2 0x1134577841d10ee 0x8fc20083c9021a 0xd440284ac8283)) (q (w 0x77c20c84470282 0x1134577841d10ee 0x50611f84010792 0x4d409c8be70ed5) (w 0x51c0b485ff0c82 0x5e407a82c513e2 0x120420c8a9b0b8e 0x77c0a086650906)))))) (q (q (q (q (q (w 0x1134577841d10ee 0x111c1e4823f0802 0x190436741638372 0x180c0b48701010a) (w 0x3c077892f058a 0x26b42ff40ef82f2 0xb1430187a702d2 0x24bc0b2c0f502f2)) (q (w 0x3bc253c2950b8e 0x12040b180cb01a2 0x6e40a086650906 0x2bbc20e887703be) (w 0xf2411f8401089a 0x59435a40ef888e 0x111c38582950b8e 0x3bc0dc86fd0792))) (q (q (w 0x1a9c54e83a48283 0x100458e84590636 0x1a740ef869682c7 0x302c200816317f6) (w 0x3bc0a081638706 0x2d0438240ef847e 0x319c2d0414181de 0x11fc0b1823e82cb)) (q (w 0x812077c14101de 0x1c920a0c2c10576 0x307c1d240ef81de 0x2f61c180bd176e) (w 0x2f4246833d15dd 0xfc5d48784817b 0x58e3b08383077e 0x1b940b980bd17d5)))) (q (q (q (w 0x3bc1c18761077e 0x12c462985a0817b 0x1ecc00f8c190592 0x21d20efc25d074a) (w 0x212c59e825d1382 0x29400e833d02c6 0xfc3c284890742 0x58e3b08383077e)) (q (w 0x177211fc47b0621 0x11cc11f43c996e6 0x70c23d85f8847f 0x1ea43d38c490b4e) (w 0x6dc40f4401858a 0xb3e2bf8243059e 0xefa22cc1751091 0x17e61c184ad989a))) (q (q (w 0x300419e86871705 0x1b4c38e8175091a 0x1c845b28603182a 0x17e4382829507ea) (w 0x11fc2d883b7073a 0xefc01f80d9021a 0x1c409345f98706 0x5b40ba83f50da6)) (q (w 0x2e4063884b1802 0xe742fc80e503be 0x36423f85b1076e 0xfc20e841b0832) (w 0x58c1c183bf0ec2 0x318c05e810d01de 0x1b4c14a8b648bf3 0xedc1ce870507ea))))) (q (q (q (q (w 0x1d8406c847f0b62 0x17e422c8c63017a 0xd14167464181de 0x23c4600864d0eb2) (w 0x2a74425861915de 0x190407281df018e 0xfc20d81b90bf2 0x58c1c183bf0ec2)) (q (w 0x2f605e810d01de 0x1c6a077c265001d 0x201454f40bd817a 0x77e0628ba882c7) (w 0x5da05ec8130179 0xac440f40938126 0x16320bbc55b164a 0xb3e289855d04a6))) (q (q (w 0xb4a05ec0bd0e49 0x8122fcc2b10486 0x199610a8641916e 0x240c343c21d036d) (w 0xadc0b246b59646 0x59613a82770bca 0x1dae03480f30249 0xbd23dac221036d)) (q (w 0x8840db86510cf6 0x17bc0d0834509ae 0xefc01f81b90566 0x6de05e87610706) (w 0x2e7245bc5510bd5 0x27c60dd89ad8282 0x284654c889f16b5 0x5e456282950f2d)))) (q (q (q (w 0xe0c1d287978172 0x2a6e1c183a10832 0xe9454fc0c50dc9 0x2a6e3828a9b0706) (w 0x2aae30783710939 0x2a6e0dc8a9b0ded 0x2c760a088530409 0x115418d844f0cb5)) (q (w 0x2c8e05e84531536 0x113c3c28bcd0f2d 0x288a3cbcb23017a 0x2f4227845508a6) (w 0x1e5e3cb8704964b 0x50259ac5510af5 0x168c2d582930792 0x227c1608a148793))) (q (q (w 0x1b9250ac6bd09da 0x1e5c591838317d6 0x304a3cbc1b90dee 0x19ec33f80e904be) (w 0x1c7c5e482ef0c4a 0x30f415782910386 0xa54086847f0636 0xe0c1df803f01b2)) (q (w 0x2a6c3cb80bd0ec2 0x1464299866e9647 0xb3408e4b9d939e 0xe7c60480dd1836) (w 0x1de21cfc03f0636 0x5f430d8bcb8fa6 0x30f41cf86f10c1e 0x10642d883b7073a)))))))) (q (q (q (q (q (q (q (w 0xbd230dc47f0636 0x19ec3498bd117f6 0x186c15a8bc916ce 0xc6c05e81b9187a) (w 0xe0c1df803f08fe 0x2c8c54d87970ec2 0x2dbc0d181f28c37 0x2f2445085ee9647)) (q (w 0x58a450c31b0cfe 0x30f4157817901f2 0x16c41db839d0836 0xbbc4504163852a) (w 0x70c24687409143 0x17bc1578291059a 0x22845c1833d068a 0x36414a831b02c6))) (q (q (w 0x1a40074163807e 0x1d840b183be97a3 0x2a6c3cb80bd0706 0xe7c61e41638c36) (w 0x17ba1cfc31b0dd6 0xd142468bdd859a 0x22845c18be7867a 0xfc18d839f0836)) (q (w 0x58c3b08383077e 0x2f43cb8a9b0c36 0x6d4327887682c7 0x58e0b18704873f) (w 0x2fac3cb84ad0ec1 0x318c0b183830746 0x12b60ca826e82c7 0x19ec2d084d505e9)))) (q (q (q (w 0x9dc13a86510bca 0x59622a83bd02ca 0x246c10f809305a5 0x18c049c65d0566) (w 0xc5c19186430c56 0x196c425809109ce 0x2c9412e83a5018e 0xf0c072845508a6)) (q (w 0x2f412e8c0b02ca 0xc5e0b183830372 0xc8e40f87b50bdd 0x113c0b28617062d) (w 0xe0c605825d0372 0x58c0db8163017a 0xc5412e809282cb 0x11541848063063e))) (q (q (w 0x2f40dc844f08a6 0x139c61b83a117d6 0x244315884b0c86 0xe8c05f8c0b018e) (w 0x6dc0b1838302ca 0x3d4542406382c6 0x145456184ee8127 0x58e44f84ec817b)) (q (w 0x1d820b2c0630e45 0x38427341b781b2 0xa4411a889e8373 0xc7e3008798862f) (w 0x7e226ac1791589 0xd4c10282531702 0x1db435e8235113e 0x98c2d582910a2a))))) (q (q (q (q (w 0x14542dc45e5851e 0x186e0cc88908c2f 0x13b2321c44f0ec1 0xb5c32d47978ac2) (w 0x1ed62358aaa8cb7 0x273a450c0671245 0x150410249238c1e 0x1b4c0ba848a9537)) (q (w 0x2b164258b769587 0x2692592c2b313d1 0x13b203bc0770a8a 0x1b4a2a2c5eb0a8e) (w 0x182c2df4b5d96ba 0x8541024b778a3a 0x2fde12888a097d7 0x236a522c43d1489))) (q (q (w 0x11541df48d791ae 0x15a45804c0185de 0x2cd61218b349807 0x1792603c54709e1) (w 0x15a417f4c098386 0x5a455185fe9827 0x30560e180bc9547 0x1c7a5bcc14116f1)) (q (w 0x17cc3b64c1b8a2a 0x30ce0e18a830522 0x3a61dc1751035 0x1454619489d913a) (w 0x31260bc8b92987b 0x1ef2626c1a504ed 0x146c2de4c4f8a9e 0x12c625883a498b3)))) (q (q (q (w 0x214a40dc1711035 0x7fc2004853857e 0x1222200c2951052 0xb04149482997fa) (w 0x31760e18a1117fb 0x305262fc3770941 0x146c5814c15820a 0x318e09c814498c3)) (q (w 0x16e2633c2970c2d 0xbb46034c778a36 0x31e61b4857e980f 0x9bc60c801f0749) (w 0x1b2e0ba86ca98f7 0x106c099863f0c89 0xc07280ad032a 0x97463d826f0746))) (q (q (w 0x196c1d14c7d8706 0xb6c1d2465b874a 0x3206125820498ff 0x2bbc641cc010645) (w 0xacc0e983831756 0x39c30c864d153a 0x2eae05f80c70c86 0x74c1c18c830611)) (q (w 0x17bc26b83229907 0x2ef2191c82d1056 0x2ef6166865f1226 0x321606283830cb5) (w 0x2b12643c4e71791 0xb6c6024ac591ce 0x30161c183a50746 0xe8c16d8bb717e9)))))) (q (q (q (q (q (w 0xc0c0628383074a 0xe0c06287610cb6 0x139c5e485ec97eb 0x3141c183a505b6) (w 0x2fd42e180e101ba 0x3146024bf58ec2 0x32261ae848c980b 0x13ca602c173180a)) (q (w 0x1f8c6414c8b85fe 0x2a741598bab05ae 0x2fc06384e70ca2 0x2bbc2a78b689757) (w 0x1eb2641c2c90566 0x285c42982050a82 0x32362e087ae942f 0x9345334c8f939e))) (q (q (w 0x263628c8533131a 0x208a1fcc3f91489 0x301408b4a6780b2 0x30160628173089e) (w 0x16ac13187970409 0xc423cbc1410526 0x24bc3ab4c9186ee 0x1c6a649c447089e)) (q (w 0x325e0b28c958c1a 0x59464b844f0f71 0xbae17581649933 0x1c7c604c2971811) (w 0x327664c87609937 0x16cc5a582071631 0x326a58cc069025a 0x2d2e0b28601076e)))) (q (q (q (w 0x3c1328aad0bdd 0x135614b8c4909aa 0x13540658b19001d 0x15245bc81791892) (w 0x59414b8c991696 0x182c39087050dca 0x1c9464e80d902ca 0x281a26ac1650c02)) (q (w 0x94412581a3113e 0x7140fc81f700a2 0x3124007871f010a 0x1c45b285b3164a) (w 0x5e463286d30196 0x180414d82eb0d96 0x36464c81650c16 0x13541598c97193a))) (q (q (w 0x59430087250dca 0xe9460f8c18838b 0x3841758383180a 0x3140b9811701ba) (w 0x18043928c97038a 0x291463441c582ca 0x13565bb872085d7 0x126a24fc3f3093d)) (q (w 0xbac0bc871b179a 0x18c223844f0f2a 0x16ea175c0c5038a 0x18c37287950536) (w 0x3140e28165148b 0x28b45778ac2955b 0x300406c80e7153a 0x1c7c58587050c86))))) (q (q (q (q (w 0xe0c14d86170e42 0xbac05c81c502ca 0x1fac6474ac3955a 0x39c5d5871d131a) (w 0x1bc458586e30c86 0x3140e281651586 0x31924c6caad05d6 0x11643698185036e)) (q (w 0xbac05c81650536 0x314372898d155a 0xa6c3ca84d485d7 0x1b940b28063021a) (w 0x2636581870489ab 0x2ab63828b0b0e41 0x13560b284d514b2 0x59230bc29b0c2d))) (q (q (w 0x113c61c4ac3955a 0x1f7c16b88170592 0x9741c18c7b18fe 0x190c07280e70566) (w 0x135617584d51586 0x1c14561c2970b75 0x321438e4b198f2a 0x11540e2816518c2)) (q (w 0x18c58c870508a6 0x1c725a5c165038a 0x7140b28c6117ea 0x18c58c8b4b0e0a) (w 0x1f0a5a5c1c502ca 0x2e4c065800f010a 0x1c40c282ed18ca 0x36422c86d31056)))) (q (q (q (w 0xa5c2dd83f70ec2 0x5941db839d0e0a 0x113c23f84d5038a 0x196c63d47c39696) (w 0x114c52380e701ca 0x974175838308aa 0x306c2db465b8f86 0x196c5df879513d2)) (q (w 0x13540e2816500c6 0x1e1232dc7c30566 0x39463d8c7f1906 0x97432d864301ce) (w 0xe0c17584d50f86 0x1c9407a840085d7 0x2c2c561847f07ee 0xedc1ce87051632))) (q (q (w 0xbac0e2816500c6 0x2b0c60683f68803 0x1c1408683b7073a 0x10040b281c505d6) (w 0x135614d86e48803 0x185e37986170ea5 0x196e23d85691659 0x1c7c3e1c5db0fd6)) (q (w 0x71417586170b8e 0xbac392461782ca 0x83c61d8b5c9057 0x176403b84190416) (w 0x31dc2e381d10bb6 0x74614d8abd0e42 0x176c561c4450621 0xb1c4d3847308f6))))))) (q (q (q (q (q (q (w 0xa6c2e3876b03a2 0x30ec36941d182f2 0x1dc20c820b1142 0x1c842e385db0bb2) (w 0x74406880cb001e 0xa6c55e8c7702f2 0x185c265882b0dca 0x9c40e28165148a)) (q (w 0x3141d740778802 0xabc5be416581c6 0x111c39281d191d6 0xbac2008077177e) (w 0x26244fb4077838a 0xbae1598b86838b 0x15b41ab8359054d 0x8dc23e8888854f))) (q (q (w 0x10062b98233046a 0x185e1e080d91185 0x12e23b5c59910f5 0x1002415c4a5031e) (w 0x2b040e64401854e 0x22441d884c09143 0x88c58e81350a82 0x14342b6835906ae)) (q (w 0x2222111c0f50952 0x88c2b982ff0466 0x72c18b8a048447 0x216a111c0f50446) (w 0x5c455b431782e2 0x21b40eb811882e3 0x314071825d04ee 0x23ae119829090b7)))) (q (q (q (w 0x4ca502c0e30ed1 0x1f7435441338c7e 0x4ce09986688c7f 0xf02334c0c715f9) (w 0xc0c61c4a4581ce 0x2ade0638a9d167a 0x2af62608b950989 0x19f2025c04b09dd)) (q (w 0xe0c1d18829153a 0x20a645f89d68cfb 0x68a45fc8d90ded 0x2c6c3a749d78a66) (w 0x1c0c2848754953b 0x2c662b584ec9583 0x2c6e37085090de1 0x18a25a5c5c10bd9))) (q (q (w 0x1eec45d84190b46 0x243435446298a66 0x58c277490d8746 0x2d76044809882c7) (w 0x27ba502c1ad1409 0x21b24f7c7df183e 0x12cc3ef4b65832a 0x2e4e0318b778f66)) (q (w 0x1d263a584fd0e91 0xb3a5cac0c51725 0x21a458c42cf8a76 0x15841024b19840a) (w 0x14ec2d185cb13ee 0x2fd62af83109757 0x177c600c53b0409 0x176c2d185cb12f2))))) (q (q (q (q (w 0xa7448ec91d181b 0x30661c1810d018a 0x2fcc29d82bf0409 0x205a5f9c9a51572) (w 0x291415983a3156e 0x190c0728383089e 0x177c5d585da956f 0x2fcc3928ab70832)) (q (w 0x1b943ca82990e0a 0x1c8c2dc85b71832 0x14443914ab78996 0x1c8a55bcab71757) (w 0x2ade55b8bf38c16 0x2432114c2290b19 0x223c102458d89f6 0x20ae27d882a911f))) (q (q (w 0x2694294871d0e3e 0x215260ccab70e4a 0x16e414c85b7076e 0x163438f48558c16) (w 0x21543ca80c50e3a 0x163630583830b6e 0x274242ac3831219 0x20d414781250582)) (q (w 0x215405c80f502f2 0x14a414c85d90b4e 0x63c41984b90dca 0x2156227871f094a) (w 0x215420c8ab30bbd 0x215638f84a5031e 0x272c37280c51219 0x13d438e88550e36)))) (q (q (q (w 0x182c55b83830b1a 0xbac382458d9832 0x16344e8c71f10ab 0xfda2c6cc19156e) (w 0x2ace2dc85b70532 0x8a24a2c4fb1289 0xa6437242298466 0x306649f8c42956f)) (q (w 0x27fa2c6c58d0e45 0x2c2628b84a91612 0x163454a84190f09 0x16344fd8299153e) (w 0x299441687249837 0x306c38f8705035a 0xe742998a951612 0x130a2c6c58d0c16))) (q (q (w 0x1772103c85d040e 0x301a532c5c90862 0x16343914b09834a 0xafc3cf458d8dee) (w 0x130c583887e8f3f 0x182c45d85a30982 0x5a243fc5170a66 0x142c4fc48bb8282)) (q (w 0x196e32d872493f3 0x205c59e8041104d 0x1c8438d8827848e 0xc4419d865b0e3a) (w 0x132c1c180c7017e 0x16ea32dc3830746 0x14a44a24c1b8532 0x1c7c39289a51877)))))) (q (q (q (q (q (w 0x30643b04c61831e 0x1c7c27d84a505d6 0x306606280c7089e 0x1e541758c1b0e15) (w 0x306660c874118d2 0x1e1438e80c518c2 0x106421884450cb6 0x31460c44318b1a)) (q (w 0x1414486465b8e3a 0x712486c3830e42 0x1c720e2c5a30b82 0x176a486c58d121a) (w 0x153c2bf4c0f981e 0x1414123882706ba 0x1c844af871b104f 0x31c1c184cb0e3a))) (q (q (w 0x30ec2eb4c19817e 0x63c38f87250b8e 0x1634218890d1832 0x15246074c3b8e3a) (w 0x306432d8c3a98c3 0x10c62c68431121a 0x1c142e084470f5d 0x61c4e585db0936)) (q (w 0x10f44af465b8dca 0x31432d4c198862 0x3143ca8c19087a 0x10c6218847f121a) (w 0x1bda32dc447125d 0x1ec5ae44318862 0x5ec4dc82050ae6 0x2d760a08666921b)))) (q (q (q (w 0x30163908c050e39 0xa3c48685b30ed9 0x3c0e5806513ce 0x1ec0a680d10196) (w 0x3d45ae81ff0402 0x1c14369829902f2 0x106430084590dca 0x1c842278785122e)) (q (w 0x1dac1374201980a 0x80438f818f089e 0x3d409642018e42 0x80438e45b38532) (w 0x1740b7811c8403 0x1ee4100871a8ed7 0x806218858d0c1a 0x2052486c1a71105))) (q (q (w 0x30164868383148a 0xf0246ac29911a9 0x3145d4c3831752 0x15446274c19889e) (w 0x205c1788ba89877 0xe0c2278c05104e 0x325406280bf018e 0x8043dc871d0e42)) (q (w 0x80637b84310b1a 0x1e12218c5cb1535 0x1e1639285c70f7e 0x17742a08141111d) (w 0x2b409982de904f 0x31ec1d2800301ca 0x122c20e891304ba 0x1ee43c241338706))))) (q (q (q (q (w 0x14fc22285d68f0b 0x8fc0db8a16911f 0x3143728179111e 0x31c446d4a178b8e) (w 0x111c59689a7046a 0x80439285c7142e 0x2f223c2c7b90f0a 0x17b45a687b98cfe)) (q (w 0x176c2e081c50bd2 0x20cc4898419083a 0x1c7a46dc44f02e6 0x236c20c850d18c2) (w 0x20ce390844f1066 0x39607380e518f5 0x236e1c1825d0c86 0x13d428686170e3d))) (q (q (w 0x236c38282991566 0x113c39088330dca 0xe0c1db839d08fe 0x250c64348338956) (w 0x1d8246dc24705a6 0x6dc0b4476181c2 0x8140a0846b011e 0x172c29f85410622)) (q (w 0x5f43f785df0b92 0x216c382871b179a 0x11542298bf8836f 0x6de4198383036e) (w 0x291a3f7c2f1077d 0x272c382825d01ca 0xe0c0db871b0dca 0x8043c288330956)))) (q (q (q (w 0x205a072c6f70b1a 0x1fbc60c41b7807e 0x9c4559850d0e3e 0x11fc1c183b7073a) (w 0x312c32e47ef889e 0x1c141598a4509ce 0x2fc06383830fde 0x17ba3f7c721089e)) (q (w 0x126c1598833888e 0x272c0c385490e0a 0x1c6c3728bcd0e3e 0x1fbc3ca8a370e42) (w 0x8042c680e5018a 0x37446d40e58f0a 0x113c0b98761022e 0x113c15a8bbc8ec3))) (q (q (w 0x10062008a068fdf 0x1c7c0c28223140d 0xedc36589e90da6 0xa64390844f0bc2) (w 0x1c843b086e50fde 0x5b4200871e8447 0x291409982eb01b2 0x1bdc11187050c86)) (q (w 0x12ac1c183b7089e 0x23fa099c60d0bc2 0x4cc38d42238632 0x6dc1e041338c1a) (w 0x9c422783831832 0x1c7c0bc84008ec3 0x1c1432182eb01b2 0x17841db87610dca)))))))))) (q (q (q (q (w 0x4cc37b80c50c1a 0x1e14072860d0e36 0x1dba072c58d0402 0x15c08d413382e6) (w 0x100606e84e68403 0x177a2c6c2af170d 0x177a218c5db0862 0x2ff23b0c2050a86)) (q (w 0xb9c55e476f8392 0x177a3f7c00b0f0b 0x179c2bf485b8a82 0x244e121865c91b7) (w 0x228a4d3c43d0861 0x31bc30a4a178ad6 0xe6a522c2c501ea 0x1dba05ac0b5082a))) (q (q (w 0x2d4156439b8b4e 0x192205ac2630c4e 0x8dc64542ad888e 0x2dd2045c08f0116) (w 0xf845cb408f87ca 0x3e614a80f8882b 0x2b82196c4fb0659 0x11e44b84a9b8c1e)) (q (w 0x2b8627e88c492e3 0x30f25a6c5011715 0x119c5d64b75852e 0xa9e2b482a69717) (w 0x22a5cbc29b18c9 0x6c410c408b8462 0x8c627d8b608433 0x30ba5b0c4fb1049)))) (q (q (q (w 0x1435a4ba98b4e 0x282e19f8a0a8d6b 0x2fda442c60d1109 0xfa45c54bad82f6) (w 0x2ef6065861c9717 0x1c92446c17b1119 0x8fc2b24bf78fb6 0x88e111857e8acb)) (q (w 0x2fdc602c2970e09 0x13dc03b4c198a2a 0x2ab6556871d0e3e 0x3014556851b17ed) (w 0x13d403b4aad9832 0x2ab655680e49833 0x59630081650e8d 0x1d1c5df844703a1))) (w 0xa6c37281650266 0x99caad01ca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,468400752277233669),(20,1121523314164293729),(21,11275640973),(24,990910679573217413),(37,8560329705973257265287),(42,144128933447737351),(49,66527433515093),(58,92369178460297),(59,92915712581717),(63,1121523864859648153),(69,1040455773099253903),(71,999917329071923353),(72,213856219611140),(73,8302007711856162185364),(74,69825297104947),(88,85222151471236),(89,12215279771),(90,75566202618122521378513079),(91,945853788350218387),(94,75264155684703894810968198),(114,1121488674245763157),(119,100617327526020),(124,855784545856987271),(128,14429642884),(143,140753462083710),(153,616561846235880622935667023892),(157,1126021967399051411),(158,14966907031),(160,12819292332),(177,76775645027646455489609894),(184,436871705521192977),(187,13503584176538181550135),(200,3837377684775725506565),(208,572008833883758630),(215,4464575992130506661895),(219,4685909891720339972103),(220,14942254526617757040644),(226,75869282704328803736100958),(230,70126220951332925597876358),(239,382835656684118022),(242,46732599918617),(243,53327991848968),(253,8560118009300698333224),(254,69277487677486),(256,184665178586136583),(259,8707908163813707751592),(268,468430989786751023),(271,30239925592079),(273,279807698360393981841057103920),(276,9445818463007429484711),(277,105015844151461),(278,1144046262788145329),(279,9408961004756541432034),(280,1639371843927056425),(287,17114587340),(294,132503634845865),(307,1144019320726470803),(318,108311694352518),(320,67625669918740),(323,1121523864859762841),(338,8560320698775009263749),(339,8818584112558756855958),(340,571996610207115187458072174742),(341,936832844864536709),(342,1148555356214779999),(350,140200551833772),(356,224851335888900),(359,9445881516150924615849),(366,1459212464192790532),(373,69825901027369),(380,8191322758109539254407),(388,224306412503116),(395,436871705521209361),(399,17114800348),(401,48851704951304102679599776764591931398),(406,56631627382825),(410,8744770122914773704864),(411,8855504633851362410644),(444,123709689569425),(454,14757800630218742456338),(460,572008835561537558),(461,1130530512345358486),(463,222852783928999253625931096070),(471,53327991848980),(472,108312969494662),(484,68614657654772639879839892),(488,60151070112832410555760727),(490,192970331111500),(508,77380403053828803430875288),(512,14942254526617756942340),(515,52232909922324),(516,83018967064646),(519,534855084593347409656545460358),(521,9371954918370892693659),(522,123709488275589),(531,1013431426489106636),(536,140752858087598),(539,9445746397715535364256),(541,9445818456959444689056),(556,62128917299217),(557,4649007398023202455628),(574,628941247698974383220416757902),(591,77380439947316950446899353),(595,1148539963052466329),(598,10773348926499590406148),(600,3726688205987186515988),(611,119860593270925),(618,136901614182424),(625,131407277514886),(627,222652312633348),(663,4058752127206894788649),(667,1085493417432424617),(670,633898146676441616215547707565),(674,70126220951315329720467518),(690,9445881521099398283436),(691,77380144848956864486310063),(709,1126021967399051474),(710,105010273116201),(713,9445818460806795600017),(729,9187451426842921345160),(738,222109805535322),(743,140204578291884),(754,5152348603290450525030832210755734),(764,62126098341920),(778,1148555359906676919),(779,3732416491513850012543034375987282),(780,216055242866692),(781,1044961022799356073),(782,120957017686163),(783,136903762026582),(784,3186734),(785,3219502),(786,3318039),(787,1126024165750956215),(788,9445818460808204165202),(791,3318025),(792,3350793),(795,3252503),(796,1319609671501783044),(797,17181802675),(798,3350807),(799,9445723814838694912020),(800,990887587077161108),(801,572010484829167638),(803,3252517),(804,1148555358832615535),(805,3186983),(807,3252519),(809,3350823),(810,213861052039244),(811,216060075294796),(812,136903760986196),(813,140754602614879),(814,3309614),(815,3350574),(816,69273460850734),(818,990886486760128559),(819,8523251547150365327510),(820,55531041865733),(821,3219781),(822,3252549),(823,1130533264413204676),(824,1157525167309324342),(826,3187015),(828,3252551),(829,3318087),(830,30831187491912291954892806),(831,222657145061452),(832,224307217989731),(833,140754603065534),(834,1148544913673797807),(835,10847144917140509089798),(836,224308828790874),(840,3318097),(841,3318109),(845,3318111),(847,125908846796973),(849,1153054010456604885),(850,6644072468),(852,486445941138989076),(853,486445941139210281),(854,125352446599209),(856,200662080077828),(857,3285357),(858,10847144930335655264275),(861,3006791),(862,8560329705973257527465),(864,1153042465383162004),(865,1153045214162231444),(866,9408668240540568223894),(867,31435797993685494612213796),(868,77380661380311127124476073),(869,62128917037073),(932,8855473108647326589028),(940,463924093772251215),(941,8855473083358559150134),(942,16779149525),(943,84122438606985),(944,1153042464644743342),(945,69825297276990),(946,9408812373322977894598),(947,46731391868950),(948,3691298838),(949,22541666254865),(950,1071984270166614182),(951,1040432131183337622),(952,572024230469492798),(953,125352446664809),(954,572017629976780822),(955,69825297047574),(956,15101321420),(957,423386197889835033),(958,117107988676740),(959,7674638263316085088398),(960,4161200150),(961,1153061708514369741),(962,70126147164364328817459332),(963,140202162692249),(964,84122774159492),(965,140204444582108),(966,1067469667436363860),(967,8302007711854148894856),(968,495453140528439366),(969,119305065365528),(970,119305065463832),(971,72846340961463739788607638),(972,17181958364),(973,8302007694811517321352),(974,17114603740),(975,17114325164),(976,119307280056404),(977,140204444549336),(978,119307280056406),(979,1148519072331514006),(980,1148519072331612310),(981,69826371108947),(982,17181958380),(983,69827176415287),(984,3689754181594427990020),(985,3691282452),(986,1085491220020060320),(987,75562033158502674707382304),(988,572006635934416959),(989,140753663467740),(990,49483258363950),(991,17181917277),(992,990887586271756433),(993,1153061709118644455),(994,140752253755566),(995,504464188006580270),(996,972861642084778119),(997,118761551708308),(998,121510666346702),(999,14832804046),(1000,1044962122310688903),(1001,17181843661),(1002,9664471073),(1003,136903761535062),(1004,8781695141206178586793),(1005,140204444549304),(1006,17181671533),(1007,47834460618772),(1008,1013428677844189334),(1009,69825498669118),(1010,950360688727212182),(1011,999920078253867162),(1012,828762947891413043),(1013,1810638),(1014,46733808001044),(1015,70126147164364328817459347),(1016,118207768879236),(1017,127007486173270),(1018,117107988775046),(1019,14967038078),(1020,959350843269759108),(1021,117108257235078),(1022,4686022495456262340686),(1023,69822679744544),(1024,69822679760934),(1025,84122639843460),(1026,10268876934),(1027,72845455256526777146785932),(1028,83023128215684),(1029,1475820599486753849348),(1030,9371909852130196578344),(1031,4685936918815998140457),(1032,140754603065566),(1033,2089185),(1034,25289975447556),(1035,572010484829143110),(1036,1794263),(1037,508960090381033489),(1038,391843405828882440),(1039,4161200166),(1040,999903580948406414),(1041,17593863831557),(1042,468429889805295654),(1043,1126025815689453742),(1044,1080989266169765993),(1045,59380540940329),(1046,8523276326),(1047,124259512500402),(1048,139644487065687),(1049,122604070223934),(1050,1121500773102272665),(1051,8855464092651978825812),(1052,1153058409375523029),(1053,1121523864994226360),(1054,69823731201487537983512728),(1055,4058752127208035762198),(1056,999917878962200726),(1057,1126024165952250003),(1058,14295687315),(1059,120411020517526),(1060,508960090515308561),(1061,218254266122244),(1062,50583239548948),(1063,117110270509203),(1064,53327991832584),(1065,1148539963320828054),(1066,100064081797161),(1067,4685981954810124247065),(1068,594278926303732227210487120008),(1069,140752858087597),(1070,8707908163813707710632),(1071,3006510),(1072,127005875298344),(1073,7010591510958058078358),(1074,1080990362527146085),(1075,127004800630824),(1076,1040433780048076967),(1077,131404458352762),(1078,46732935462937),(1079,11678351515),(1080,125350030385157),(1081,1153058409375506585),(1082,3244078),(1083,217709342736460),(1084,7674633757517434527889),(1085,572024230469492830),(1086,140202498285778),(1087,136905372770516),(1088,79172421296209),(1089,62129185300518),(1090,136904298897592),(1091,1044962122512515238),(1092,1121523316177813670),(1093,14967038156),(1094,120956212355205),(1095,140754267447501),(1096,1044961022799356068),(1097,8302007728900404797638),(1098,972895730301067411),(1099,118209782145156),(1100,79167588868105),(1101,495453140528439334),(1102,7342632904285098229892),(1103,1144046262788087982),(1104,591805464999363113123472277638),(1105,8781695141208258961583),(1106,4685981958661636407358),(1107,17181917293),(1108,9445746394417134698656),(1109,4726373431238916359465472586301590),(1110,7969822190145161576581),(1111,1121523316177961144),(1112,8781474434586324025489),(1113,1040432681274720431),(1114,1013431976379195542),(1115,572024230469156911),(1116,126451958226985),(1117,8191178622027588354190),(1118,1153045214162165920),(1119,131952670613609),(1120,8191210148874247389329),(1121,455617248347862551842549194846),(1122,4685981960860727042096),(1123,1085497268072390852),(1124,131951059410985),(1125,8191183131675536392342),(1126,544992186539229222),(1127,1080961229026295973),(1128,1013428677710069908),(1129,1071984270167023814),(1130,9187451426842921345172),(1131,1153061708514443436),(1132,131949516365865),(1133,38387564205351728073662512),(1134,17181802709),(1135,990909030103941189),(1136,9261305965378909757502),(1137,140754603065559),(1138,3136320334185749331972),(1139,508960089911697440),(1140,463893304224923652),(1141,8818399452329718177942),(1142,1787959290313760772),(1143,628946084029563746231822696614),(1144,1837530776884428881),(1145,15053052130835049431118),(1146,34155733477832071730741252),(1147,123315119582654135588864081),(1148,15839494323),(1149,4169459613798752714829),(1150,3173083187703512612868),(1151,490947341005209676),(1152,123315119582646988293447712),(1153,47832917008403),(1154,34088551653395),(1155,53332421550148),(1156,572010485097603104),(1157,140754602877118),(1158,508962286921441321),(1159,1148540514956067020),(1160,391851654649405465),(1161,27112906801),(1162,3837386691973973729321),(1163,55529028526100),(1164,572019281996062790),(1165,69822679752751),(1166,633898146455076164482301050900),(1167,1067415241476603984),(1168,6494033124651959435400),(1169,1126032413363544284),(1170,61026116952096),(1171,972895730905170070),(1172,69827176046639),(1173,69825296998447),(1174,4132476041012858945552),(1175,140754602934455),(1176,14631403599),(1177,504463087689646156),(1178,3984965149810598518789),(1179,3099395315889445421062),(1180,140203907727582),(1181,140203907596478),(1182,30239858483222),(1183,468430992672219143),(1184,468430992873758767),(1185,382828510462550021),(1186,486445391383175204),(1187,30528771529027799841030148),(1188,3837386691975785865248),(1189,140754602877111),(1190,105007051849766),(1191,486445941273698372),(1192,1513271053555212304),(1193,468429892825489444),(1194,230284051016056423103342886916),(1195,61579966644270),(1196,468430992873545735),(1197,990910129817288852),(1198,17249067120),(1199,17181671550),(1200,572024229395554336),(1201,4501496501875354517541),(1202,414377896640176147),(1203,3837377657284981891077),(1204,105011884277854),(1205,968378385771675814),(1206,972895727079120967),(1207,999917878961922198),(1208,17114734807),(1209,17114734812),(1210,27112382505),(1211,69822209974304),(1212,8892375605650314944687),(1213,17114734765),(1214,999917329072046230),(1215,752158315127275528),(1216,50583642480708),(1217,129757137453228),(1218,468430992873914404),(1219,16846012620),(1220,131400163344478),(1221,549710667369743584149977751590),(1222,1153058409375146038),(1223,53332488609824),(1224,14430093516),(1225,140754267545773),(1226,1824027674583752780),(1227,1783495277937418316),(1228,8892375605649039736918),(1229,1022439175633813654),(1230,1121517267924459668),(1231,1121514510957051925),(1232,70126220825214540153864254),(1233,1148536114828992690),(1234,17114800364),(1235,140752858128558),(1236,999917328869679127),(1237,70126220933327874010955926),(1238,824253301151547545),(1239,77380661420845722727334094),(1240,8523395679932774531204),(1241,990904628701986961),(1242,6493974569610130817159),(1243,1148554810352271576),(1244,1144046262788169902),(1245,549493036985049138),(1246,130307430326404),(1247,1468220762757849127),(1248,56628540227631),(1249,31131869222130081113194500),(1250,1148538315999994054),(1251,454914145603756037),(1252,131407076188294),(1253,136904298651801),(1254,1013428677709955220),(1255,1153058959735431388),(1256,126456052047913),(1257,69521536635570077949935753),(1258,8191327264458147291289),(1259,1085497813868257412),(1260,7010591510958125006983),(1261,131404995559591),(1262,689131017068421252),(1263,136905372663992),(1264,65289927187904617560219783),(1265,69521204589670402033369222),(1266,1035946675980648595),(1267,972878684850626695),(1268,572019281996005438),(1269,7969822190145161560199),(1270,7969961814928219381908),(1271,2028456387624480414601564704096262),(1272,824254950620340377),(1273,137454323204269),(1274,1153058409979633848),(1275,9187550532977523703905),(1276,1085497268072390820),(1277,136905372770488),(1278,6789122479188201316485),(1279,1121526065091354820),(1280,12282159236),(1281,972895731307823254),(1282,463918594066292761),(1283,1121527164602982497),(1284,1153058409308528824),(1285,572019280922157135),(1286,140753327890645),(1287,7969961830873688367239),(1288,76775645023141753464930473),(1289,1126026915805282482),(1290,345766766337638051012813086252177701470358),(1291,9408884439714383716527),(1292,9445881521099398504670),(1293,8302034753247350358097),(1294,9445881514501254799550),(1295,1153061708514320574),(1296,15101296766),(1297,432396697558696005),(1298,8117540257922913845381),(1299,17114734767),(1300,972895731106570390),(1301,1121518367436087446),(1302,6789163011584847675537),(1303,9408879927867479834831),(1304,53330475032593),(1305,1153058409979633880),(1306,69827176546359),(1307,1153058409308528856),(1308,999917878962176135),(1309,8302007728900203028615),(1310,1121518367436087431),(1311,1040453574143393927),(1312,1121528813937500375),(1313,1085495068914892964),(1314,631424986754742959874925396121),(1315,8523276310),(1316,118761551708313),(1317,14430150809),(1318,16778961005),(1319,1130525566757953671),(1320,67076786634807),(1321,1040457421158686884),(1322,123709756727450),(1323,1153040266158547149),(1324,69824827285529),(1325,999919528296767623),(1326,1121523315305283753),(1327,508967238012370985),(1328,1121517267924459673),(1329,8892253978219376681096),(1330,1933531),(1331,17593863905285),(1332,69521425955105635693084806),(1333,1121523865061089433),(1334,999919528296767638),(1335,70126220762173494038659208),(1336,1067415241073754160),(1337,9224362890902184263728),(1338,1148518522240155798),(1339,132506520920284),(1340,140203907653852),(1341,140204444418232),(1342,136905372786872),(1343,126457663250599),(1344,1013428677710069956),(1345,8523224525002509721750),(1346,8302007711854148894868),(1347,459396851893067782),(1348,1010193228048634083570570797089),(1349,220698922937532420),(1350,1121523864993980569),(1351,47834460635158),(1352,1837528577726980174),(1353,1153058409375604949),(1354,136905372770524),(1355,727940178971584252433408524294),(1356,1040457421293019305),(1357,1085495068646285488),(1358,9371972902526926135401),(1359,10201243669),(1360,8560068465856640852101),(1361,631424986754742959875395158166),(1362,391858251249369095),(1363,1468229559052197894),(1364,572010484828921878),(1365,8892344075504718569632),(1367,828762948495548566),(1368,77078245444430635421286422),(1369,77380439978843247753199799),(1370,572017632124526614),(1371,136901614297112),(1372,140203907670206),(1373,1125962036229709841),(1374,8560320698773868445828),(1375,77077802650529023699435670),(1376,9372026945722454581353),(1377,14832845006),(1378,2292152474295458453819199907217412),(1379,574474002033391384641664237702),(1380,9445854489604955504793),(1381,1121523865061089449),(1382,616564265526762257294548082840),(1383,75264340174670879870623957),(1384,1130524467044843668),(1385,17181917397),(1386,9445746396616225054880),(1387,1567303803656110161),(1388,572010485164728345),(1389,4685909891720273322016),(1390,114905475432480),(1391,121510263562405),(1392,4686017992406793510960),(1393,123709488275604),(1394,544996034964398118),(1395,544992186538844167),(1396,17114734821),(1397,544994935452770340),(1398,34087612129297),(1399,1837521980522930254),(1400,16175112417),(1401,126455112474729),(1402,83572547723273),(1403,544992186539212841),(1404,9445813955008950173844),(1405,3837386693622234423334),(1406,55528692809733),(1407,3837386660635610390535),(1408,140203706294494),(1409,1153058409375260841),(1410,9445858995394210054164),(1411,17181548741),(1412,1044962114592628775),(1413,136905372393641),(1414,5192910944804581875748044407046296),(1415,140202900865202),(1416,123709890969806),(1417,15101305038),(1418,25390246427772384673071110),(1419,423386199231766547),(1420,77077581330138582339649705),(1421,8855193843688987762712),(1422,8191178623127905370262),(1423,4169432590551519699012),(1424,999903581149773966),(1425,70126110081705203692019878),(1426,572019281996005431),(1427,131956697145449),(1428,1148555359436914863),(1429,131947905556497),(1430,140204444598494),(1431,16779149537),(1432,508963937866604583),(1433,123709488275652),(1434,572019282331631663),(1435,84023517582450822507331602),(1436,999917878961823879),(1437,69826371084375),(1438,3763487110841554223108),(1439,572009385317466158),(1440,17114603703),(1441,1022438075987951764),(1442,53332622811168),(1443,136905372795096),(1444,1121522215793647785),(1445,137997232881726),(1446,4464575966839121977352),(1447,30829305680793252013326340),(1448,8486529194685113376822),(1449,191870819483724),(1450,3431499767861364768844),(1451,16322195845417701916852228),(1452,71939646596753318401589398),(1453,1071983720276615337),(1454,1040432681274671254),(1455,75566055071195379098886291),(1456,463926290177925158),(1457,885524789128048197636),(1458,88255274563518879244689412),(1459,243219671330119686),(1460,572017631654699070),(1461,999917878961954963),(1462,55528692981780),(1463,8560118009301034123397),(1464,140753327849651),(1465,1067474069577007252),(1466,77682892871240829436764310),(1467,3874271166875830771732),(1468,1121496924073304214),(1469,9408965508355497320620),(1470,47832917008409),(1471,1071983720075411495),(1472,117661570228361),(1473,3763541157889266212870),(1474,7932928714643804045465),(1475,56629010030633),(1476,46730922082312),(1477,1040455223410622617),(1478,468429889805295624),(1479,4827785482278566801817606686490711),(1480,391843405828792327),(1481,4464566977234536423444),(1482,4464566977234536423449),(1483,75261867991167643040251920),(1484,67103352950426848959185046),(1485,8302007711856162185352),(1486,9445818459158333653161),(1487,499949041896489023),(1488,463898801917452292),(1489,53330475089945),(1490,8191322751510926254246),(1491,10805035056),(1492,9261094287949012394078),(1493,132506789404792),(1494,95119098388615),(1495,126457663250575),(1496,31131869222130081113219076),(1497,3800277004654550917141),(1498,508966138500743209),(1499,1842020078028251140),(1500,200118431940689),(1501,57732701861173651116753032),(1502,120957017727123),(1504,74961665921339463050657940),(1505,459392453443903494),(1506,1085494516071653521),(1507,1013431976379195575),(1508,27113021503),(1509,140753663434975),(1510,1810528),(1511,554003234286264358),(1512,761192459464155268),(1513,3579096240098244132910),(1514,5030592243528567713122289458528392),(1515,468430992672546863),(1516,212944427136656475319624056836),(1517,945856537129287827),(1518,69826371108897),(1519,1787975782719700998),(1520,391835709247488007),(1521,508963938873499696),(1522,62126567923729),(1523,572010485298880583),(1524,140202833854654),(1525,12483657775),(1526,123616465476733266517180420),(1527,4095636590559383044100),(1528,441403896880578610),(1529,17248952440),(1530,1085498917339742412),(1531,136904768422014),(1532,3542180232853445001236),(1533,191321466445903),(1534,824256600089084054),(1535,140203907670199),(1536,132507057471662),(1537,1148544913673797839),(1538,136901614182454),(1539,1044962118283944007),(1540,76775977064526833899610262),(1541,47834259185671),(1542,9445818460808339488951),(1543,1153042459409629278),(1544,1062970466862219358),(1545,9408915964910768808070),(1546,75264155684703895750516887),(1547,4501469469831491633191),(1548,128104446746709),(1549,1153058408301519001),(1550,3689740674640413638676),(1551,310765968152494085),(1552,4685936904520669257750),(1553,33551528880999582906318889),(1554,119860458823823),(1555,31133160660864922756128807),(1556,16617317571325542482079106699482030086),(1557,8707854064534227116103),(1558,8560329705973257527431),(1560,7305658334849832984711),(1561,636378257774015576790543966358),(1562,2619680866042317520900),(1563,1842020082055045141),(1564,15053115172981817532478),(1565,572019282532843596),(1567,1824012829767278596),(1568,1026889990984695862),(1569,1992356458997481521156),(1570,7305658333200229924999),(1571,110016382124033657522167828),(1572,828755250437603461),(1573,572019281391763503),(1574,91812912316438),(1576,30831187487404843432730630),(1577,224308828790877),(1578,46732935503877),(1579,819738700769837077),(1580,1121522215793655977),(1581,727940178971584252433408524311),(1582,628946084029577244384978870422),(1583,77380144799410672119685280),(1585,990912325283381388),(1587,1153058409308151977),(1588,1008889885857849365),(1589,1085493417432391844),(1590,130307497607374),(1592,140754267447469),(1593,1080947480969519125),(1594,75566719190011376062070929),(1596,4169459613798484017169),(1597,30226281806180918568828934),(1598,247617327518318014770354225158),(1600,837766849014079633),(1603,571991788500336644),(1604,508960090515693600),(1606,137997232881719),(1608,1085491219885859022),(1609,77380402864621536135602263),(1610,17249017952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505799,get4 s2505799 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505799 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fdc09988130e49 0x3002099c0e51832 0x5962ed85df0b96 0xedc1ce8acd0e09) (w 0x8120e8c10d1832 0x209c2d185cb0c36 0x744306898c955b 0xb9c26441d19832)) (q (w 0x2ab40cc8541088a 0x1c7c0ff84f70e3a 0x3d46248c0916f2 0x1b9403b8b0b0e42) (w 0x178460c83b7073a 0x39438281d1180a 0x31f2264c13303a3 0x39c0e9807716ee))) (q (q (w 0x32542df40778c86 0x306403b879509aa 0x39409984c914b2 0x4ce14d8ac880ef) (w 0x2852264c32f0bad 0x169c14944d58386 0x1de03b87228f2b 0x17724c6c5a30bb9)) (q (w 0x19be20c82d50cde 0x23060a088c11639 0x7722abc6bb0aad 0x217c2ad46bb89fe) (w 0x217e0c6826e8ab7 0xa4c279813d16f5 0x2d410281c90ad6 0x49a05ac2bd0952)))) (q (q (q (w 0x394391406b80d6 0x4f654f807681cb 0x2fda50ac60b1465 0x39409e829b1832) (w 0xa6c60c85b89593 0x2b22585c0e5027a 0x3645cb41d183a2 0x1c8432186cb02f2)) (q (w 0x74415980b90e36 0x1dc5648b0b0c16 0x4ca03bc13d01ca 0x4f403b860d1832) (w 0x2d203bc72301ca 0x2d3c41640b584c6 0x4ce2b682fe81cb 0xe8a09ec6ad0ded))) (q (q (w 0x13d41c187df0cde 0x1d0a0e8c07700c6 0x27ba2b6c6fd0a12 0x4f4031464381ba) (w 0x2f9c40b413d80ee 0x19f2337c383089e 0xe0c1e0803f18a2 0xe0c22788170cde)) (q (w 0x68458485ee8cfb 0xe820d0c44f102e 0x27be29985dd0832 0xc4205ac0b50409) (w 0x2d42a08a6594ca 0x1c4205aca170b8e 0x682564c6f50a12 0x180c39241a18566))))) (q (q (q (q (w 0x13d41c186291613 0x2c2e09e807700c6 0xf0401f8c2b1705 0x113c40b8907083a) (w 0xe0c1d084190996 0x14cc25484c105aa 0x1dc03184f5027a 0xa32483cb0b0e36)) (q (w 0x241c5794b0b8b56 0x18a2483c07700c6 0xe0c09e89070c1e 0x4f603b806309ea) (w 0x8d417684090ccd 0x13d40e488a309de 0x22fa204c4a900c6 0x4f603b8063027a))) (q (q (w 0xaf2451cbff0e49 0xb3e3018ab9059e 0x11cc126853d1631 0x157450c82bf09d6) (w 0x14f62e386031572 0x934102853b0d91 0x180c55c8a27057e 0x2a3a364c13d0e4a)) (q (w 0x1e5c35e80d905da 0x241e03184f50386 0x2dde3a784f90ea5 0x18c5bcc4f90e3d) (w 0x1b2438e8b8380ee 0x132c33e871a8d93 0xa4c15785ee8cfb 0x13bc27885ab0a8e)))) (q (q (q (w 0x205c1e082ed01b2 0x19f43644b97889e 0x13d41c1891c8cfb 0x26b248ec07700c6) (w 0x2f3437285df0a76 0x183c23f891d018a 0x247633e813d0386 0x1902332c17d0cc9)) (q (w 0x2f342ef82150a76 0x2e40638b4f0302 0x2e4c60589030dca 0x1c141598b95105a) (w 0x132c09e81d30706 0x247433e860f08fe 0x2e0c38e80770d92 0x314c528467d8e3a))) (q (q (w 0x1c5461b83a10d02 0x132c1c187df120e 0x205c61a83c08d93 0x39248ec44f0342) (w 0x260c60589ad842a 0xe8420c891d0e16 0x241c05f80c7018a 0x74c1c186c90fbe)) (q (w 0xb5430d84cb0956 0x12a429e85330982 0x1dc03184f5027a 0x10e4173453d8cfa) (w 0x66c29e860f0f76 0xe7425489f90982 0x4f403b806309ea 0x2ab229ec67d0a66)))))) (q (q (q (q (q (w 0x106453c86f313e2 0xb543ef83a1018a 0x13d41c1861b0982 0x1dc09e853300c6) (w 0x241e06281d08d93 0x247607a82951615 0x27ba4c1cae90de5 0x24740a0853705aa)) (q (w 0x1b242d189071306 0x19f409e85330706 0x1d6461b8aee8a6f 0x106453c87530e2a) (w 0x19f41c187df0742 0x31c40a43a18a7a 0x1ecc60589c1017e 0xe0c3a9871504ba))) (q (q (w 0x1b2430187ac8d93 0xe8416a8c6b0316 0x14f433e8533027a 0xe8457487468743) (w 0xe921d0c67d0a6e 0xfc0ef83a31852 0x241c40b866f0782 0x77e2558383089e)) (q (w 0xefa0e8c53303a1 0x77c38d44cd899a 0x8845a7453784e2 0xacc41685ef099e) (w 0x205c0ef8777007e 0x74c0318383089e 0x20520efc077027a 0x1c2c4168c0b0362)))) (q (q (q (w 0x31c29b81df0e82 0x14cc1c181d1017e 0x7461d0853d0cfa 0x18c27a83830c51) (w 0x744307867d00ee 0x1bb427c86ee83a3 0xe865bc871c83bf 0x176a267c8650e91)) (q (w 0x302c63e45378b46 0x2c6229ec3831726 0xaf414585ab04c6 0x2c9c03146298386) (w 0x2842337c1d100ee 0xa4c05a867d846a 0x2a645ad83530386 0x2d412d826e816b))) (q (q (w 0x294c260818b0a7e 0x1f7c54782d501b2 0x12a40e8839d076e 0xbb403b806309ea) (w 0x2d6337813d1532 0x30740b980e10c85 0xe0c1d1831b0dde 0x5cc60f46438fbe)) (q (w 0x13f43ac86f10f62 0x18c05a841b0c86 0xc6c33784ab03a2 0x1dc3ef83830746) (w 0x96c0a08292816b 0x150406c8c7b0386 0x307407080dd0e82 0x1d0c37584fd120e))))) (q (q (q (q (w 0x4f40318383016a 0x1dc33784ab03a2 0x190e50b8aac816b 0x2d6c1a987eb0de6) (w 0x30c56246c99532 0x294364817301c2 0x2e5c1768a8f077e 0x13d41c18a990386)) (q (w 0x1dc337813d00c6 0x1bba364c1d118e6 0x31a427e86c9018a 0x1dc03180b518e6) (w 0x18a450840b583a2 0x186c03184f50812 0x1dc03184f50952 0x4f414a866f03a2))) (q (q (w 0x18a60e887208813 0x18a4364c4fd0e3d 0x18c05a84090c53 0x13f43a140b580ee) (w 0x1ecc38247498e82 0xb5409e8a530316 0x2d433787778fbe 0x106c16f89808f63)) (q (w 0x2944432c689060a 0x68461b86730d02 0x13d41c180c70e0a 0x2d433784ab00c6) (w 0x1c6c3d884cb00ee 0x9744e0865c8343 0x14f405f80c709ce 0xacc22783228f63)))) (q (q (q (w 0x1ec43408a5110ca 0x30dc30c86730c9a 0x12ac29e80bf018e 0x1d6c3a483831816) (w 0x1dc03180b50342 0x19bc0e8813d03a6 0x1e7433e8292816b 0x294c0c5826f04b6)) (q (w 0x1f7c1d182d50832 0x70c5ad81d10706 0x2a641768a8f01b2 0x2d454f866f027a) (w 0x1dc03186290812 0xc8e36487208343 0x102633781a10eed 0x302c21e866501c9))) (q (q (w 0x74c1c18c570de6 0x186c26581a1016a 0x13d4337813d0952 0x31405c807700c6) (w 0x39620480c7017e 0x1c940bc89ad0c81 0x3943828c0b179a 0x2d423f81d30706)) (q (w 0x13d409e861b0996 0x2e433784a90342 0x18c20480c7017e 0x2d605a881300ee) (w 0x1c82072c0d9148d 0x2d4191413d89fa 0x1de03b81d100c6 0x1c5c05ac4431819))))))) (q (q (q (q (q (q (w 0x2acc39841a180ee 0x6865f981a083a3 0x1c8c38b8a930e35 0x110c5e281648707) (w 0x2eac0d044098db2 0x1c4c14e8a7c8343 0x97c13741a18342 0x25d45e48ba28a7b)) (q (w 0x4745f0805b09ce 0x18a60b9818f0a7a 0x45a332cbc905a5 0x139c332466f81ba) (w 0x1b26123805700b6 0xefa337c1730cde 0x19ec33f8aa70806 0x1d6e48986648e93))) (q (q (w 0x1d2420180e10781 0x14a435447778cfe 0x1dda3d8c5c70eba 0x18a438e477786ba) (w 0xedc56981d08fbf 0x7462e3847f00ee 0x1c940e886010e45 0x2a4a0e8c6f70fbe)) (q (w 0x18341c148658c1a 0x1c8c03b83838e36 0x2b4c38b41d183a2 0x1c94483c5c70c02) (w 0x1d5a3efc0770fbe 0x1cc43a686290f62 0x1bdc27a80770fbe 0x1d36273875a8c53)))) (q (q (q (w 0x14f408e86c90e49 0x176a364c18f0e42 0x2b5452b87b1930e 0xfb430684350942) (w 0x241c364816d0e36 0x149c38e80770e2e 0x6840e886f70c52 0x7462e485da8343)) (q (w 0x68638281a10dc9 0xfda314c66f0239 0x28542998a95159e 0x1b260b986288cdf) (w 0x1f7e2e3860115a5 0x1c5c36489078e4a 0xedc23f866f0e42 0x143403b838300ee))) (q (q (w 0x1b9437b87230342 0x33c1c987ca8343 0xa9401783b48cdf 0x2ffc399491d85ca) (w 0x196c3aa49818e5e 0x260c5fa811e9307 0x111c4c0842d087e 0x1dc20c8ad90916)) (q (w 0x139c4ba8664823f 0x199603b8981087f 0x1c944c1c44f1751 0x36408f85db0b8e) (w 0x8945e9411f822e 0x14a420c857b0916 0x17642ed836306ba 0x36414685a70f6e))))) (q (q (q (q (w 0x91c5d18117055e 0x1c5208fc11f0a12 0xb4c15a84430f32 0x37427389750cba) (w 0x2f8408e811700b6 0x47e03b811f0e0e 0x2b64245865b0e05 0x1c0c4c185da8cb7)) (q (w 0x36432d84190f32 0xa8c08f86f5022e 0x23d208fc1a10b62 0xd7459e83bf0712) (w 0x5cc08f465b891a 0x260422488f4823f 0x122c247805b01ba 0x2f8408e811715b2))) (q (q (w 0x106422188f580ee 0x1134548857a935b 0x1424169865b044a 0x139c32e86650486) (w 0x16c5f088f50592 0x132c08b80dd023a 0x3c1fd80308cb7 0xa442d682650396)) (q (w 0x23d62d882a3051a 0x27be1578a8b1745 0x2d744f8c53b0bb9 0xedc4f788f49423) (w 0x47402d8be108fe 0x3644d6865b01ba 0x1d2a32dc1a1022e 0x110c37c49ad8d52)))) (q (q (q (w 0x24942bd49ef80ee 0x14a4273865d0486 0x177400a87011052 0x169c1378a11104e) (w 0x24965ae81ff04b6 0x1c0c30989831421 0x11fc2d889250f52 0xdc06c80dd13de)) (q (w 0xa8c32d811d022e 0x1c140d085b1023e 0xd043de411f82e6 0xb4c3f185ef047a) (w 0x184c4f88667055e 0x12345a284190bb6 0x1bcc22789830916 0x1b9a32dc47f0b62))) (q (q (w 0x24962e3807715a6 0x14a42a086a90dd9 0xb4c157875d0cce 0x180c58d86f1048e) (w 0x1b8432d85c7124a 0x26f232dc0770dce 0x169c1d6875d104e 0x72c14787e507f6)) (q (w 0x213c0a680d7001e 0x1b340ff807b0886 0x196c0b6817516ba 0x1b9c23f85b1076e) (w 0xd145cf465b80ee 0xf1455a83890ec6 0x260e2278b450782 0x89455883890f79)))))) (q (q (q (q (q (w 0xd74294857b0a8e 0xabc3db875d06c6 0x2c6c378824705a6 0x1bcc2e389250c06) (w 0x1dc37386e11306 0x1e406b814c924b 0x1b34007844313df 0x5b40ba810501fe)) (q (w 0xa8c32d80d9124a 0x196e03b85b10dce 0x15de29485771821 0x68408f865b0dc5) (w 0x196e11e8976823f 0x139c5a0865d0e66 0xdcc21b46cd8e52 0xabc5f286cf0306))) (q (q (w 0x1c04188828d088e 0x150c2d385c91752 0x10d450685db0a76 0x1d1a1b9cb410e06) (w 0x23d221bc60f0c06 0x110c392879d058a 0x1dc36683b7087e 0x38406e80d900b6)) (q (w 0x244c16946cd823a 0x47c36686f69227 0x1b3608b87050342 0x1cac29485070d51) (w 0x7fc21e84310bbe 0x1e62492c72916ba 0x27c63a389778886 0x27c4510c4351441)))) (q (q (q (w 0x18fc218873e93e3 0x15b45ae844303fe 0x2ed44d644098812 0x14ec2a0835b1052) (w 0xa3c22382a9093a 0x14a42d285a71752 0x10d450685370bb6 0x5b40b789f10812)) (q (w 0xaa62d882a3124a 0x102614785a7104d 0x7840c781a50e56 0x1424123843d03c6) (w 0x183c5ae872f03fe 0x16243e8456d8e52 0x3c04b809d0b46 0x35c0ae8a1104aa))) (q (q (w 0xb140a681490c26 0x110c47a884f00f6 0x16c415186d916ba 0x6942048c4084ab) (w 0x7fc0f181e1031e 0x1d545608b5d048e 0x209c0c7874a8813 0xa3c12d85a704de)) (q (w 0x53406b800f0396 0x2d740ff86dd00f6 0x2cd440a4589909e 0xa3c2d385dd0a52) (w 0x78c0f0818d034a 0x7862c48509048e 0x102234fc69f051d 0x10d4302860f03c2))))) (q (q (q (q (w 0xa8c0b6816f04aa 0xedc154856d0b62 0x37403b8be1023e 0xa8c06c86cd0226) (w 0x25a089c1a10b62 0x209c10585270fa2 0x7862d385ab0bba 0x2dca204c0770e2d)) (q (w 0x22cc102800f01ae 0x28342ed85a70b96 0x1c6c08280ff086a 0xa8c08f84090552) (w 0x16c403b86cd02da 0x6943f442a98342 0x15b60c7888304de 0x35c14781cb001d))) (q (q (w 0x1ec413814d0b4e 0x16242b688990e3a 0x7fc21a805d109e 0xa8c12a860f16ba) (w 0x17602e816d0b62 0x226412ac9ef001d 0x1c6c08280ff086a 0xedc154840900ba)) (q (w 0x464366816d023e 0x78202ec1a10226 0x2141b9828f0c1e 0x53406b800f0396) (w 0x2d7442781ff00f6 0x262089c4350b62 0x51409c815906f2 0x46403c80d700a6)))) (q (q (q (w 0x1b3c08980d91402 0x1be437e816f086a 0xa8c03b811f00ba 0x1b340b681a10b62) (w 0x213c12a405d8e0a 0x5a41a5809e8227 0x174372411f8112 0x1cc428a8acc80bb)) (q (w 0x122a0a2c077076e 0x17920accc671926 0x6860e1829716ea 0x5642e985d50eb9) (w 0x324a0acc1730832 0x17b43ab41e198ce 0x1e5454182af052e 0x17042d381c301b2))) (q (q (w 0x176c0f083af0b8e 0x2dbc10781a283c3 0x82c0a041f383e6 0x12a42ee828b03e6) (w 0x68460a85a30b56 0x70c1db8515052e 0x5140ac81e10e46 0x8b40fa414580ba)) (q (w 0x1d1428a838282b3 0x1c1402e8077028a 0x7863068c66828b 0x70c56342558e46) (w 0xdce4dc84ec8553 0x197409b808117d5 0x35c2738147029a 0x5043ca43798022)))))))) (q (q (q (q (q (q (q (w 0xcdc0a685dd0102 0xb4568438381ae 0x35c19b814d0bba 0x22322b6c43502fa) (w 0x1454432458981ae 0x51412a87130e0e 0x1ee20a2c05d00ee 0x165c1c4876312c2)) (q (w 0x9562278b97168a 0x24bc22387bf0915 0x5cc12a87330b8e 0x2d42e9c0770e52) (w 0x17ac3a340b58386 0x36408b8173059a 0x151c44f82350f2a 0x14dc2e084ed0d7a))) (q (q (w 0x25dc0e184430bb6 0x2d605a81c30ba6 0x1ca44c0817304a9 0x95439245d380ee) (w 0x13b212ac1c302e6 0x168c2e0879510d6 0x17963cb853b0bba 0x35c0b7888d0db1)) (q (w 0x179406c8a01022e 0x70c2ba85d30886 0x180c12a843704aa 0x94455d86d484ab) (w 0x62c30d81f5106e 0x16ac131826f1632 0x70c4c08a7504b6 0x177221bc5c70bc2)))) (q (q (q (w 0x62c0fa820b0f9e 0x1db41378b190ad2 0x70c12d85ab04c6 0x174e0e18a750b8e) (w 0x47406c8053086e 0x174a21bc173022e 0x45c08e80d900a6 0x44c2d587d08d9b)) (q (w 0x110c0e18a750ba6 0x44c2c48a008227 0x1b340b6816f0db2 0x1dc21b87290886) (w 0x12a40cd82a48227 0x95408986128337 0x1740a280b50b62 0x13c43b683d0816b))) (q (q (w 0x1d8c2f482af0a8e 0x44e2278b970b2e 0x9562ed87b5130d 0x227c21e817d0fa6) (w 0x1e5427686bd046a 0x10f40e185db0a6e 0x57c2d184d4854b 0x83c0afc1490bba)) (q (w 0x8ec0fa81a3041a 0x3174157856d05a6 0x68e0be81c30526 0x1af40c5835302b1) (w 0x96c2d5876d04de 0x68c38b41598386 0x183c0298159087a 0x45c08e80d9054a))))) (q (q (q (q (w 0x13415441a380ee 0xedc15285370d7a 0x118458642a5887a 0xc7459f43d18622) (w 0x25445b84bb0972 0x10de2cc859d04d6 0x2cd45b48b3b11e5 0x2edc42588750aa2)) (q (w 0x38406e843715fa 0x53405881488b33 0x50403d8aa1175a 0x3a058c1c30526) (w 0x9940ac87d100da 0x2c636a80b10b56 0x5044278bad001d 0x1b6a1c1c6df0706))) (q (q (w 0x2eb42948b270972 0x13542d1800f165e 0x16741358095088e 0x1b7428185988973) (w 0x168c1b945998db6 0x83c10685dd0142 0xdce12881c303ea 0xdcc033884f001d)) (q (w 0x16640a081c31542 0x31741c182af0ede 0x70c03b80b10526 0x82c104815e86e7) (w 0x62c25c826e82bf 0x213c2b6815f03ea 0x5040e18383055e 0x31741b9811900a6)))) (q (q (q (w 0x70c21e80b10526 0x1f4415440b180ee 0xedc05885ab02b2 0x7d409b8c808163) (w 0x223403c802f0292 0x56636a800f1542 0x414007819b0ad9 0x65c537415f81fe)) (q (w 0x3fc00782830282 0x57c0ac419b820a 0x3fc082843d0386 0x57e01d8b3c82b3) (w 0x36408c805302b1 0x2d6a058c0770162 0x183c05841598cfa 0x68c0b6816f054a))) (q (q (w 0x10dc13740b19682 0x17405881448347 0x14e41e840b1816a 0x2c4c30780b58bbe) (w 0x2c1c174420982fa 0x176c2d283ad0062 0xa0e2d884430c26 0xeb401889bd0bb9)) (q (w 0x171c53a85ad0886 0x110c2c442838506 0x5cc0b7800f0db2 0x36408280ff022e) (w 0xfec38b81c30506 0xa0e2d88077076e 0x7bc03d8bbb0291 0xa4c147814103da)))))) (q (q (q (q (q (w 0x166436f42a58386 0xe0e5f2872086e7 0x172447082fb0621 0x1421e8c5db0ec2) (w 0x5242d7815d09c2 0x2cbc19b82110752 0xbec26343a982fa 0x17242e888e10426)) (q (w 0x139c1c080ac886f 0x1974540813104d6 0x84459a82e90292 0x2cbc1d485290a86) (w 0x46400a83d1086e 0x1b7c1b980350346 0x15b436e86db001e 0x143c0be884f054a))) (q (q (w 0xaec3b78b41087a 0xa3c0f781ed03d6 0xa4c15783830282 0x4c627a85130386) (w 0x46424a809d06e5 0x5240298a8102ba 0x150c10881f105d2 0xabc13d81410416)) (q (w 0x2760be85ad1682 0x234024808b11dd 0xedc04e8169001e 0x16ac5a085130386) (w 0x2a04248817d04ca 0x2762d6850f137a 0x1d6c01a8afd0801 0x1c8438e8725022e)))) (q (q (q (w 0x15b404e816f001e 0x9bc0c585dd0bb6 0x4c412d85a704ca 0x2d0421e850f0a26) (w 0x35c44686d2806b 0x5bc07f8105001e 0x1c5c01a80d9022e 0x1dc0a2805d087a)) (q (w 0x45c06e81b8806b 0xa0a04ecafd059a 0x1742878513006a 0x12ea01ac1450162) (w 0xd743a4405d802e 0x1c12058c44f0eb6 0x311201ac6e5006a 0xb44539413180ce))) (q (q (w 0x9d41668116828b 0xd601a80e304ba 0x207410e8b911785 0x38c12e8b7d04ee) (w 0x33e067861c82bb 0xd2c11c886f02cd 0xd43724167869a 0x68e28a829c806b)) (q (w 0x15120dcc1bf02c9 0x2a6a0f6c5a30b82 0x13b42af8311049a 0x144c2d185cb0b92) (w 0x5f421a8af883e3 0x7c60f885da8423 0x2a64154804d09a9 0xc4213dc50f0952))))) (q (q (q (q (w 0xb8427784ed06a6 0x172c2e483b310d2 0xa0e28784a90b4a 0x844382817d04f5) (w 0xaa622186c0854b 0x2e3a15dc3b707f6 0x168c2d385c11312 0x176a1b9c5db0697)) (q (w 0xdcc15785ed0b82 0x17044b4834a86e7 0xa942498af88697 0x1b0c21a85e1076e) (w 0x10d414142a58172 0x10d4152885b0bb6 0x7c2152c0350172 0x10d415281b9086a))) (q (q (w 0x6e601a80b90576 0x169c38288b3134d 0x5f421d825483e3 0x2e41084255886a) (w 0x10d40f885da8423 0xa96170831083e3 0x9520f8c1f10421 0x7240b242119796)) (q (w 0xa8c10881f084ab 0x15c3a641f1806a 0x2ec06081150423 0x6e40f8871a822b) (w 0xc444478af88373 0x111c23584610696 0x70c0be83b707f2 0x7c43da820883e3)))) (q (q (q (w 0x78a0f8c17d076e 0x142408a820984da 0x2d208ac731048e 0x1be408a872f0f6a) (w 0x1ca421e817d03e2 0x1dc1db81b90e0e 0x1d6a05ac0350172 0x2b642468b450eee)) (q (w 0x6e60e18112822b 0x7c623f80b90575 0x45215dc1c90861 0xdca08ac173089e) (w 0xd21b9c44f04aa 0x6e20f8c0b503e2 0x10641b943838a26 0x5cc08a872f0916))) (q (q (w 0x2d422781f10e0e 0x1d3205ac4cb00ee 0x2ec06080e1021e 0x7c61748ad0822b) (w 0xcdc0a68083165e 0xdce0be86410ada 0x41407f888d001d 0x1b4c1b981ff1182)) (q (w 0x2e40b783a982fa 0x5f4223827b087a 0x139a1e8c3b70bc2 0xea43ad811500aa) (w 0x10f405d80c10172 0x9ec1e88721088e 0xedc2f0817d088e 0x2a6424883a880ab))))))) (q (q (q (q (q (q (w 0xf141c082ed11a2 0x10f4087816f0782 0xec1e2427b8172 0x30408a84e70236) (w 0x9ec390875b0176 0x1784309870500aa 0x13ba02ac035016a 0x16ac3b681050266)) (q (w 0x4ce0e488b31196 0x2340e5810500a1 0xa94007807505f6 0x33c1d9808100f6) (w 0x19042d285c9029a 0xb940074051904e 0x16b413281050766 0x14602888b31196))) (q (q (w 0x144293813306e5 0x22cc1b9405182fa 0x1f2c1da85ad054a 0x144248846b08c2) (w 0x184c21e80b9076e 0x1c1415180350bc2 0x1462048055016a 0x2d4028860f0e35)) (q (w 0x2ad41a2815e80a3 0x2ec0608111078a 0xe0c3824055889e 0x1d62f0847f0c26) (w 0xa345a282af1871 0xf0406c810f176e 0x1f2c2d68381102e 0x30405c83b707f6)))) (q (q (q (w 0x236382844f08fe 0x15408d80e10cc9 0x23438386f902e6 0x184c2ba80750546) (w 0x1dc05a805108fe 0x2ec06085e10996 0x15c5f74051806a 0x15608d83c5156a)) (q (w 0x80203ac5ad0edd 0xe442c5408d81c2 0x2aa205ac4430b92 0x2964028410f81c6) (w 0xa2c013819a80a3 0x41405e85ab1686 0x68414b81c31402 0x21941db870b1606))) (q (q (w 0x219c27840bd8a2a 0xf1455a82ed0a8e 0x14540e980bd089e 0x14540d08b02817b) (w 0x2f406c87050267 0x14401a80b9076e 0x44c39440bd8886 0x2f438381e10386)) (q (w 0x2f6028851500ee 0x44e30683ed0d85 0x14401a80b90e36 0x3040b980548343) (w 0x1c7202ac44f0176 0x1bda0f0c7210a0a 0x1c8202ac4cb00aa 0x2f401a8055022a))))) (q (q (q (q (w 0x71456940558342 0x1543058511089e 0x296420480510342 0x31d403e81f080a3) (w 0x156221814d13de 0x1c9205ec4350f39 0x1c6c409811580a2 0x7165c88b4e8343)) (q (w 0x2df413b82b1169d 0x7c612e80e3154a 0x92c04382c70471 0x5ec3e0856b037e) (w 0x13d43218b268403 0x8042e386d31576 0x9ee39080b90886 0x16b40bd88b30f81))) (q (q (w 0xfec37b87cb1132 0x11340af43738886 0x46a0afc3c10786 0x11fc05c83b706e6) (w 0x2f021b9c17304f6 0xe0e162828d0b5a 0xa8c1c180d906e5 0x11fc05c83b704f6)) (q (w 0x9ee08a80350342 0x7c21b9c2470411 0xfec38287cb0702 0x74c23f84cb076e) (w 0x7c605d80c10172 0x46c0af83811781 0x57e0b9847f076e 0x1c4437a8ac906e5)))) (q (q (q (w 0x2e40af80e30222 0x132c0f880bb0182 0x1c8c13d80350342 0x79e5c881e682bf) (w 0x228c0afc15f0811 0x38c0f341f180a2 0x2df413b821d102a 0x14438a80e304ba)) (q (w 0x68401a80bb0182 0x180c4bb403583e2 0xd60af80350343 0x111c3bd89810e0d) (w 0x180c55c8a19055e 0x15d401a87330b8e 0xd6028807702be 0x4520afc47b1659))) (q (q (w 0x1f0a08ac0350fbe 0x1ccc0f3c6010b8e 0xd40288077022a 0x13cc0f484ea806b) (w 0x45601a86e480a3 0x32604886330191 0xf020f4c17b0f81 0x3260648c430716)) (q (w 0x17bc0d28c07102d 0xacc22788010ec6 0xadc0d3881e83e3 0x8062218200834f) (w 0xf041e1844d05e9 0x18ac1c580a50cea 0x78c01c805f16c6 0x2aec123801b03ba)))))) (q (q (q (q (q (w 0x9ee0698114814b 0x1b3a1b9c2950125 0x1e521c1c2470492 0x1e542ed43a98582) (w 0x1dc3d0837287a3 0x149c25f8b2e86e7 0x61c093800f0fa2 0xe4c2d485a5139a)) (q (w 0x9c3cd43f991a2 0xdcc07a89cd07f2 0x9ec08a80770f42 0x21404c43738e36) (w 0xfbc037879a8133 0x3c034879a87f3 0xfbc468839307f2 0xdcc14f827b022a))) (q (q (w 0x9ec0698a8484f7 0x1e2213dc11507de 0xa7a1fcc0cd01aa 0xc44097834d00a2) (w 0x1264193800f004e 0xf041e1844705da 0x273406c84350302 0xe441c985a90702)) (q (w 0x4541f783f911a2 0x9ec08a837301e6 0x7b425f83b280a3 0x176c2ef8af90b4a) (w 0x69406981790886 0x1d1c41682b30c26 0xdcc08a80510e16 0x2b543518c9080a3)))) (q (q (q (w 0xfbc13dc4350942 0x1441b9c1810c1e 0xe6c0b24393822a 0x1d4102439b8bb6) (w 0x1d601680810766 0x169418883330765 0x160c279875d05f6 0x72c2f283c90b0a)) (q (w 0x4e41cd8075001e 0x213c0a68147026e 0x2e446f407581a6 0x3d422180748103) (w 0x1d608a8179022a 0x7d43ae820d13ad 0x144c126806903da 0xa7c3d08128841b))) (q (q (w 0xde409b800f041a 0x110c0a380cf029a 0x240c08a80d300ee 0x291c07380d90566) (w 0x1d4385882d034a 0xe4c3a3811502f2 0xba4540405180a2 0x176c52b85a500eb)) (q (w 0x354090850d0942 0x221443284350c1a 0x297206ac3f10226 0x35438d41138536) (w 0x146204811500a2 0x22f421e8ad50621 0x34c2218af881ab 0x176c15d834a8243))))) (q (q (q (q (w 0x1e9a09bc44f0886 0x6b413b414781ea 0x204355420d84ba 0x58420981688103) (w 0x57a08fc087023e 0x1e643e7815f8ac6 0xaee453882a82c3 0x273c5ce85c90549)) (q (w 0xa942e489ce85f7 0x281c4ff855f0756 0x1592199ca150a66 0x1e0c1a5c97b0b8e) (w 0xecc16a86aa86f3 0x177c1c9c5a50a52 0xe4c2ed43ab8bb6 0x10d431f80b9141a))) (q (q (w 0xece2d283ac8727 0x186c12685670409 0x146429985a30b96 0x3045c884e6849b) (w 0x46c158865d0176 0xf0e0718b7d022e 0x1d621a803100e9 0xbea0e8c43503a1)) (q (w 0xfc460d424d849a 0x1d62d2807485f7 0x26f41e4c5a51501 0x1bda1fcca0d0bb6) (w 0x12fc1e444018726 0x219421a8a0d0bb6 0x13fc38f43c987da 0x11a460144138e42)))) (q (q (q (w 0x2af418582e6886f 0x11ae0d68afa88d3 0x10b6188842d12e5 0x124627c846b0ded) (w 0x245c05c84430755 0x1f1a1d5c703153a 0x17bc40b83450442 0x113c159882d0ec6)) (q (w 0x3221d5c4910756 0x18fc49b801d0176 0x6bc575831d0886 0x113c37b818f15ee) (w 0xc7603b84f90e4a 0x45407a84430735 0xeac18e871f0e0a 0x1c7438d83790aea))) (q (q (w 0x25140ea8ae4863b 0xd142ab82f483ab 0x9cc40b84d70442 0x39c3b185ef012a) (w 0x39e2278aa90566 0x1eea00dc01b0191 0x752064c31d0886 0x18fa0eacae10a92)) (q (w 0xe240db40818102 0x260c5e487bd0e92 0x2cd42e085ed10f6 0x10642bb8adb0bb6) (w 0x6de245848d168a 0x5b40b981210dc1 0x25dc381880d036e 0x48641483b70e02))))))))) (q (q (q (q (q (q (q (q (w 0x16942e380810e9d 0x6de2ef85db0a52 0x23fc3de82250af5 0x20a422181b685eb) (w 0x2043a541b78242 0xfc05840819052 0x2d541c488170782 0x16942e0808110f6)) (q (w 0x2b6c2ef85db0a52 0x122c2468b450832 0x6dc227812100ee 0x2c616685ec8103) (w 0x110c22785db0b82 0x20606481b70102 0x48643d85970c2d 0x1c820dbc3b30bb5))) (q (q (w 0x2ee42bf40c98192 0x257a18ec54915c2 0x4dc38f43458886 0x17042a487af0e0a) (w 0x110c22785db181e 0x1c6c04080c9068a 0x3263af811e8103 0x1a442738a6712a1)) (q (w 0x1f8c15a81730cba 0x4de1c483c101ba 0x254c1a2cb530845 0xe6e5268aea86f3) (w 0xcde22183370eb9 0x45c08d805712a9 0x16c41143ab976e 0x124617787908767)))) (q (q (q (w 0x2b6c24644938a96 0x78c01c801a892b 0x12660c78c47104a 0x122c24481751259) (w 0x12862ba8077068a 0x1d2225cc3750621 0x141c32e82cb1846 0x12fe246848b056a)) (q (w 0x2c243f18b3b059a 0xe241df83c1007e 0x1bdc23f80810942 0x165425287fc898f) (w 0xc8418d84d5896e 0xc6418a84d489c3 0x131c58484e10912 0x2042ba86f70a0e))) (q (q (w 0x39c24c44c788fe 0x1a6434986b312ea 0x141c03b84890846 0xc0c2ba810d0dee) (w 0x2043018725060e 0x205a211c4c708fe 0x108c19e83410f56 0x20430184c70e4a)) (q (w 0x135c052442388fe 0x15ec441818f0d52 0x17742948507048e 0x10645aa8389077e) (w 0x2e435440a580ee 0x171c2ee83370a52 0x184c28381790886 0x108c23f80810b62))))) (q (q (q (q (w 0x113c58444238dee 0x220c598865c8933 0x113433f8721098f 0x141c21184990892) (w 0x135637b847f0102 0x1c8428cc52b1769 0x141c211849909aa 0x135623f80810dee)) (q (w 0x876441821d0cb9 0x19fc390824705a6 0x1bdc24c8449089a 0x1354242847f0102) (w 0xd8c39045278846 0x108c24c84d50a4e 0xc22211c47f0102 0xc5c1b643ab8756))) (q (q (w 0xeac3458bb7091e 0x1b9218bc6550612 0x5c358436d8846 0x1d4c1968231162a) (w 0x2cea118c077022a 0x37411887e3097e 0xefc1e0803f06da 0x20430184a10712)) (q (w 0x1bdc211857508fe 0x1bcc16687e286db 0x108c250836d02e6 0xdb623f80810c06) (w 0xf1407080dd0461 0x123456d833d0de6 0x180c2ba84230dee 0x8c61b6847f0102)))) (q (q (q (w 0x45437785530921 0xdb411881730de6 0x180c21186f70a0e 0x1aaa118c47f0102) (w 0x13842448319062a 0xc0c5a281730de6 0x108c37b85070462 0x11fc04086030aea)) (q (w 0x47449989348463 0x16e283831700b6 0x123c18c83150979 0x16c0c78379062f) (w 0x113422486f302e6 0x15d43018231089e 0x141c23f808100ee 0x1d42118c4230dee))) (q (q (w 0x108c0c781150736 0x8c430985c70dee 0xdb623f80810b62 0x19cc59e82dd129d) (w 0x2edc294803f01ba 0x259c2ee83bf0782 0x10641a280a50712 0x141c03b848b091a)) (q (w 0x96c14540a5848e 0x1b8c00d82c516da 0x220c23581af034a 0x5cc08a82a30dde) (w 0x1dc1b68247014a 0x171c37b84230a0e 0x2042d882310c26 0x4543a8401b88fe)))))) (q (q (q (q (q (w 0x123419e83410f22 0x1bba052c6f102e6 0x12340b981af822a 0x296052835d0926) (w 0x1bc416ec3630a31 0x29400d8b4502e6 0x8c421186f70a0e 0x1bc40b9805a8037)) (q (w 0xb4c33f821c80b7 0x1134211805b048e 0x6c22486f70462 0x29424284c6814b) (w 0x108c283805b0cfe 0x112422682310dee 0x254c18b401b8036 0xb743788173031e))) (q (q (w 0x141c21182310036 0x125200dc71d0dee 0x151c2c7405b889e 0x142c25482071822) (w 0x257404040a58a66 0x9ac2d0420788fe 0xb2c26b84d103ba 0x2cec1df80a50e3e)) (q (w 0x2d541c484050fc6 0xd6c37b872500b6 0x122c2468b450832 0x81c309801b00ee) (w 0x29623f80810b62 0x2c820eec2071062 0x364188823f0112 0xabc3ae83c10a7e)))) (q (q (q (w 0x2d5416983ff0712 0xd7437b86d3048e 0x1dc245848d168a 0x184c2e38abb0036) (w 0x11fc04085b10aea 0x1e240b4420783ba 0xb1c04389ef043b 0x110c0698bbd03d2)) (q (w 0x81c22381790da6 0x15d430985c71576 0x11fc04085b103ba 0x81e24c872083bb) (w 0x89437280e30cc1 0x17741e085290af6 0x91c1698b550712 0x184c2f085c70dee))) (q (q (w 0x1064052857506ba 0x1dc245848d168a 0x77423f80810b62 0x1edc1b182f4814b) (w 0x91c30982d30b8e 0x112437b82070aea 0x2042d880a5089a 0x29600d84ab08fe)) (q (w 0x3d442781410191 0x7a438281ff049e 0x1b4c073844301a6 0x5d40b683b70e4a) (w 0x11fc0408603014a 0x8fc10e40c98e42 0xaac2ee853f019e 0x21c163814506b6))))) (q (q (q (q (w 0x5d40b686d303d2 0x11fc2ba86130b8e 0x11fc04080d30b62 0x110c00d80a50192) (w 0x7760b986e48193 0x2940b980c90dc9 0x1d742e087fc814b 0x132c299857500b6)) (q (w 0x180c052872515e6 0x32600d847f0102 0x15842c7837514c9 0x5d436981e9049e) (w 0x12a426082e10192 0x14cc22180d315e6 0x22fc05284f50036 0x454579401b814a))) (q (q (w 0x22fa00dc01b014a 0x29400d844f1612 0x1c9200dc47f0102 0x21e43e040818342) (w 0x39c04040a581a6 0x189432e40c98aea 0x168426887fc840f 0xfc10380e90152)) (q (w 0x2cec1e083bf056a 0xd141c485c30fc6 0x122c24a8575021a 0x2040648077168a) (w 0x1b4c0698a2c81d3 0x5d4382829501ea 0x6c06480e9040f 0x29605286d28193)))) (q (q (q (w 0x3a6390836902f2 0x12341ad80c90036 0x1b4a10ec48b0832 0x3240ba80d300aa) (w 0x1c9202ac21d02da 0x3262ba8a7901ce 0x122c1ad841901d2 0x29e2074c01b091a)) (q (w 0x15d407387250886 0x4c216ec0550463 0x2ef400780f3037a 0x216404b834900f2) (w 0x1c40f480870496 0x5d406980a50da6 0x3a40b682dd0886 0x15602a801b08fe))) (q (q (w 0x3ce07a8aaf1559 0x6c02a82070439 0x6f606c8c4c80ab 0x168c279421d8472) (w 0x186432986b485bb 0x302c0bb86b90d7e 0x12dc0c9859b094a 0xd1418d832106f2)) (q (w 0xd1419085790e3a 0x74c03b89730e42 0x1124226844f0036 0x5de247841900aa) (w 0x224163821d02d1 0x8ec36983110f82 0x160406980b50a8e 0xc4c19081790af2))))))) (q (q (q (q (q (q (w 0x2ba439083451576 0x1dc247841902ee 0x154224844d088e 0x1ef205ac25d0b8e) (w 0x68439083630bf2 0x154224844d016a 0x5a40de8166816b 0xb1c043824b10b2)) (q (w 0x2943e0807103fe 0x68422180d30da6 0x97405a816d02ea 0x154223801b08fe) (w 0x29602a844f0e4a 0x111c05284a70e09 0x113c392801b00aa 0xc841a2405580aa))) (q (q (w 0x15437240a58af2 0xf041c48ad6816b 0x305a0b3c48d0916 0x2aec2ac883f0772) (w 0x113422485c51016 0x139c35c869502ce 0x2e445a786190122 0x9dc06080bb0562)) (q (w 0x38c1d78b7d0236 0x6c0e98077016a 0x77412e85c70bc2 0x294247416780aa) (w 0x2d40878724814b 0xee426c416782ce 0x30440541778b36 0xf0408b811b0716)))) (q (q (q (w 0x25520dec3c505e2 0xf0408b83890182 0x1c1210ecb450916 0xec10e42f582ce) (w 0x6f408d83c506be 0x25245aa421d891a 0x1c8218bc59b0712 0xc6e245841912e6)) (q (w 0xcf61df838916a9 0x27bc00781c10261 0xfec369866f02f6 0xedc176847f0b62) (w 0x2aec20c80550036 0x2d1419e80d90b8e 0x2aec0de82f506ba 0x74c05a848d0916))) (q (q (w 0xc6c2e380770036 0x38409b87248263 0x2d140e9821d16aa 0x122c03b82ef091a) (w 0x208c0c9805c826f 0x2d409b801a80bb 0x101443d8724826f 0x1d641df813716aa)) (q (w 0x12345a28077062e 0x45438f81310916 0x1a9462d413180aa 0x4741de8bb7002a) (w 0x11340524137822e 0x194c09b40a58892 0x30405d8bec826f 0x23c40524137826e))))) (q (q (q (q (w 0x2960bb81370892 0x4c209bc1a10e41 0x1c1209bc1371062 0x151c2e384470c2a) (w 0x2d40988137014a 0x1dc00d81d302ce 0x45438f81311062 0x15605a817300aa)) (q (w 0x15457484cb0741 0x29602a84cb0646 0x2d602a8ae90741 0xb4c11d8add0b21) (w 0x2ae450c82af088e 0x13d430180b50aba 0x15205ac5c700aa 0x3a438241318646))) (q (q (w 0x152074c055164e 0xc9c2604137964e 0x19020b3c37d0656 0x2ca406981790886) (w 0x4dc254861b0b8e 0x13d400d80e9088e 0x6bc05a813100aa 0x39c5a840a5814a)) (q (w 0x2d627e84cb16ee 0x122c20c80c90e09 0x4f402a80b51062 0x32605280b580aa) (w 0x13d412e81f10e49 0xe84074c70500aa 0x1d4a09ec0a500aa 0x1d72073c70f01ce)))) (q (q (q (w 0x1ecc05c84430506 0x15427a84a90c36 0x27e40c587050036 0x29409e853301ce) (w 0x3a2064c5750192 0x2960648131014a 0x46a05ac1a10169 0x2ec1588277038a)) (q (w 0x9740ae87810182 0x1c82064c70f01c6 0xd406484fd016a 0x6c0e980a5021a) (w 0x8c41d040a580aa 0x81c37140b580aa 0x29400d80b502e6 0x9740f88080816b))) (q (q (w 0x2d4382805509ea 0x2d610086d28103 0xa0c05a86130bb5 0x12a430d844301a6) (w 0x13d423f85b1164e 0x204052832302ea 0xc8c08a801b00aa 0x2cea040c0550102)) (q (w 0x152052c389099a 0x110c07940b58742 0x20405a829509ea 0x1c7a064c0550036) (w 0x12345a28b55014a 0x774227805b0916 0x1dc0648ae90e4a 0x1c9202dc0b500aa)))))) (q (q (q (q (q (w 0xb3c02a84f50372 0x16e00d808100b6 0x16c09b40a58262 0x3e415e8158816b) (w 0xd4c30d82ff022a 0x2d45ad8a990952 0x13d4040805b014a 0x6e1db801b00aa)) (q (w 0x183c37b83930e39 0x16e00d871a80ab 0x29dc02d8af300a9 0x1c9202ac05b086a) (w 0x28343ce852915c2 0x15437b8721048e 0x309a040c05b086a 0x14ac48c84db1676))) (q (q (w 0x1c94252854903aa 0x22fc37b87210e3a 0x16c040860500aa 0xc6450588fe814b) (w 0x91c59d8ae114be 0x1bdc39087250a92 0x20430280a50956 0x1c7c02d8055117e)) (q (w 0x1a345f2836a80ab 0x14ac33f86571792 0x21f2040c57b0afe 0x14ac1cf40a58722) (w 0x1dd205ac5791662 0xacc39240c9877a 0x246406489e881cf 0x39c39287210a92)))) (q (q (q (w 0x32602d8373017a 0x3a62ca83bd09b1 0xacc3ba85eb0bde 0x2f43a5874f0a92) (w 0x1b9402d80c906e6 0x3ce30781d08193 0x4c602d83730dc9 0x4b409bc0cd17a1)) (q (w 0x60407a8093115a 0x4f614a83ef0127 0x16c02a80bd0e2a 0x4a20acc6e50192) (w 0xa5407c88ad0ff2 0xfbc382818101ea 0x286c05a40f9855e 0x226c59d82f1088e))) (q (q (w 0x24644f484930302 0x3e409e87110a92 0x2d621a83ef03a6 0x2d438682950125) (w 0x4c40ac86e507de 0x24e02d80550192 0x24c267837303bd 0x3084488409380b6)) (q (w 0x2d9a05ac0e30566 0x32644d879105e2 0x2b9c5b340e3856a 0x32207cc4d7078a) (w 0x2052064c2b50bce 0x1554573813181ba 0x2bf209ec5ef0732 0x25604a813d0182))))) (q (q (q (q (w 0x321a09eca2100b5 0xbc409883c10716 0x2d407180f909ba 0x172071c2b5094a) (w 0x32407180f9859a 0x45a064c4a5016a 0x9ac13685a10776 0x25042ed86c70b82)) (q (w 0xc42071c4a505a6 0x2aac24e837701e6 0x115422980e302da 0x183c21a8095088e) (w 0x16c09e81d30192 0xe8438e80550126 0x3ce16683c281c7 0x4c61c580dd1561))) (q (q (w 0x226c3c882f116ad 0x1c33182b882b3 0x38417883c482bb 0x17c4098815c82ef) (w 0x2c5a098c747055e 0x19240ac415d8716 0x2f5c3a381310343 0x57407c870b094a)) (q (w 0x4c607984a502ee 0x27612f80bb0139 0x194404e80f902b1 0x226c3c882f1036a) (w 0x4c204ec4a517ae 0x151c34185ff088e 0x1d1c2e380f3013a 0x27600d81d3055e)))) (q (q (q (w 0x1c2a079c15d1029 0x102c0fe40f98342 0x97c05d80ad0b42 0x111c07c838b01ba) (w 0x171c25281d301e6 0xdac0a240ad8e8e 0x12ec32e82d90d22 0x1294056819300ba)) (q (w 0x2f943a385c70926 0xab40ac405d8e86 0x174002800102ee 0x1c2c3a385c703a6) (w 0x1534526857a800b 0x2df422180050486 0x6c3a187470b8e 0x38c2678a21013a))) (q (q (w 0x1d3a002c09300aa 0x6c002873f017a 0x2044a08b66800b 0x152448c889b05e2) (w 0x25422a84530e42 0x2d40e9801b0192 0x38c26780050e3a 0x20fa002c0550126)) (q (w 0x248a02ec0e105e2 0x2063078435049a 0x15243b880e913d1 0x24e1598a470e42) (w 0x4a445681370f1d 0x60438280f5052a 0x20409e83ef0126 0x1b9402a800500b6)))))))) (q (q (q (q (q (q (w 0xc8c040871a8127 0x154002801b0126 0x1abc165831c8127 0x136c2ca87710c42) (w 0x2cd204ac54916ce 0xbbc04a82430446 0x2d9a04ac5491676 0x13642ca8771056a)) (q (w 0x152402e809509be 0x74c09e8a590e42 0x1402d80810956 0x204191809300aa) (w 0x1c7c02a800500b6 0x14405e805a800b 0x1c8c002c0050036 0x1c7415d86f68037))) (q (q (w 0x21cc00d40558e3e 0x1bdc175872480b7 0x17639186010e3e 0x1c1202dc00500b6) (w 0x16e02d801b050e 0x148430585c700a9 0x2d2a040c05b0a46 0x1c9402a82b3089e)) (q (w 0x182c04080558e36 0x1c1402d85230a42 0x148430583f11836 0x148202dc05b0a46) (w 0x9c414e87db02c2 0x17402a805b0036 0x25fc1e84055800a 0x63c160811b01b2)))) (q (q (q (w 0x594221817309f6 0x1e4007405d8886 0x47c04b80ff020a 0x93c160817b010e) (w 0x14c57a844302ca 0x1c6c37283b700ba 0x176002872302c2 0x2d8405d80c111d1)) (q (w 0x25dc39280818d92 0x1c1402e8721048e 0x1c7437b871f00aa 0x15638d805b0dca) (w 0x1c9439082470101 0x1b9402a86010c16 0x1c7c38d871d0dee 0x15602d80050e46))) (q (q (w 0x1bdc30684fb0801 0x14391871f0e3a 0x21cc08a405580aa 0x6c30580550a22) (w 0xfc406982a880b7 0x17602a801b022a 0xcda02ac11500a9 0x1c1415982d302da)) (q (w 0x91c30087250532 0x34c52485a50e42 0x27ac13e408187e2 0xed40408179025e) (w 0xfc422180d30cde 0x16c02e80550dee 0xd4c2b8401b8036 0xf7c11984e900ab))))) (q (q (q (q (w 0x17ec2fe85a50f2a 0xa5c5ba85b880b7 0xe342d0405d8a2a 0x24e28084d88103) (w 0x2561c783e107ad 0xa445cc82af1065 0x2b61cb89d2813b 0xcca05ac55f11a5)) (q (w 0x161c5a340c98c16 0x175c186830f06fe 0x125c39185c90852 0x376214849b0306) (w 0x1dc070c0050e2d 0x53c536871881c7 0x10a424d80dd01c6 0x3a452a871881d3))) (q (q (w 0xa4a06ec0dd01c6 0x1cc0fc40e3809e 0x2f3c2f5407396de 0x3ce1a4831081d3) (w 0x17ba07cc45d01b9 0x47e22881058a9e 0x13aa052c42f0149 0x45a098c56905ee)) (q (w 0x2fa2009c11b0026 0xdc4a3413788ca 0x4f64e38117023a 0x177c2ee85c70c25) (w 0xdc00b88e4828b 0x45c08e83a70746 0xe401d84dc829f 0xb4a0accae70236)))) (q (q (q (w 0xe440a4161927a 0x58413c80130236 0x1dc3834013920a 0x1adc29841618e12) (w 0xd8c47d41778cbe 0x64e28684c48307 0x724333823516b1 0x184460d41a183fe)) (q (w 0x1439441af87e6 0x11d448741b580ee 0x6f629989f88373 0x2c020e2c3d508ad) (w 0x31c5ec41d188ca 0x2afa0eac25d017e 0x7760b4835506b2 0xe8a0efc0bf17bd))) (q (q (w 0x26fc26c41f1870e 0x119445a41fd89b6 0x81e194849a8403 0x46210ec43507f1) (w 0xf8410e42238072 0x8c608488c0843b 0x9361f480f70fc1 0x20e2127c47907bd)) (q (w 0x8cc2b9426b8c02 0x372119c4ef09d6 0xbdc05a40dd8c0a 0x2841a78096816b) (w 0x9e612386ba812f 0xf5a13ec1ff0ae5 0xf72141c4eb06ae 0x732154c35306ae)))))) (q (q (q (q (w 0xbdc449404b8096 0xae62198c5e855b 0x29b2165c1791779 0x12a40c942cd88ba) (w 0xa641f881288327 0xb6607883da859f 0x127c24d8371084d 0x6041f982b90ef2)) (q (w 0x34409342b98c22 0xbc617f81cc85df 0x2d6217ac3eb0225 0xc5e1e781a1113e) (w 0x872080c1011361 0x126a10ec60d082a 0xbf4507431b88ce 0xc9e0ff8b22863b))) (q (q (w 0x123a199c535118d 0x296c18043378832 0x4241ef433d938a 0xfac07b8a6c8683) (w 0x16b414483de868b 0x158c23a89388513 0x2d628580b48693 0x8c2032c0650131)) (q (w 0xbf41ed409982f6 0x994081828e8463 0xd3e06b877c8207 0xdb651e88091455) (w 0x8c21b8c2e11115 0x10bc6314373820e 0x5cc159801286ef 0xb96172895a8027)))) (w 0x26721bcc6030f05 0xe3c1f1803106da 0x6db 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14295179351),(3,220453289377796),(9,572010482681192470),(13,125358621130839),(20,1121523314164293729),(21,11275640973),(24,990910679573217413),(26,127003794268185),(37,70126220951332925597876375),(40,139653479661655),(42,1080995317645107374),(45,633902377990552206066352316566),(46,9408961000904961892502),(49,66527433515093),(50,7674566194725924208775),(53,65287897906426778783719557),(57,574459795310133834047684739206),(58,9261292469426790768844),(59,712789),(63,1121523864859648153),(64,990388907281769675807300927506),(69,1040455773099253903),(70,391835709717291015),(71,999917329071923353),(72,213856219611140),(73,4464607518428148318249),(74,1013431976379195590),(75,7637744768020833730696),(76,999917327058567313),(78,534855083523314634201018392686),(82,17114554581),(86,69521536635570073923379337),(88,69827176415265),(89,12215279771),(90,1085494519158989007),(91,945853788350218387),(94,17114603733),(100,9187564043226515677281),(103,120960574554259),(106,1153045214296473760),(110,1148541614937563352),(112,8120885332),(113,7342659925882862485639),(114,10134478903),(115,17046167607),(116,4685968447862754230310),(119,100617327526020),(121,119860794851527),(124,1153045214363582679),(128,1040453574210543748),(129,968375087236694163),(130,572019281391902782),(135,572010484828921881),(137,1121523315305160857),(138,15503392855),(143,572019281593229374),(144,455617247499249269109257125975),(152,9408884439714182652111),(153,9187518997881305768086),(155,140202833797310),(157,1126021967399051411),(158,30528771529027800646492180),(160,12819292332),(162,1117024664822743260),(163,1148519072331514009),(167,27808430148951556166459412),(172,299612925378856203508879925255),(174,51682885181459),(175,140204444623055),(176,117661972742198),(177,76775645027646455489609894),(178,140753663393966),(179,72544109497576526230200526),(184,436871705521192977),(187,59930095222830),(193,4169459613798752854093),(200,3837377684775725506565),(201,1121523316177797284),(205,70126220793698691430146184),(208,8560329682882506645654),(209,9187528014426543669400),(211,69822679736361),(215,1121528813467394201),(218,123153423269975),(219,1153042465383162052),(220,140202699579596),(222,132506655170724),(226,3542202753600629358668),(230,70126220951332925597876358),(232,140203706294487),(234,25995041347460472957476870),(238,77077212323189069018562710),(239,218258762539014),(240,131956697014313),(242,46732599918617),(243,17114800359),(244,120957957210257),(246,9261310487120478986302),(248,50583239294995),(249,71637415128338861756063910),(253,8560118009300698333224),(254,98531513050719486512644174),(256,1148541614467752086),(259,77379554490087315038904480),(260,468400752277233672),(262,56628540153878),(264,314470923645667846075925471236),(268,468430989786751023),(270,1121521666642075861),(271,30239925592079),(273,175654130839355399),(276,9445818463007429484711),(277,105015844151461),(278,1144046262788145329),(279,9408961004756541432034),(280,8523368657784918950023),(281,76775645027646455489872070),(287,17114587340),(294,123709488152729),(295,1148536116573946006),(298,9445818460257845174439),(307,1144019320726470803),(309,1148554809748152533),(316,508963385493471268),(317,9445818456959042101408),(318,1144046262788145325),(320,67625669918740),(321,574474002033400409435856822470),(323,1121523864859762841),(324,8191322751510859112615),(338,1031444175731146949),(339,8818584112558756855958),(340,1076479072627450006),(341,936832844864536709),(342,8523409190731657134287),(348,1121528813467639961),(349,1153058950473359401),(350,140200551833772),(356,224851335888900),(357,14765203603),(358,1013430327178879126),(359,75263491408232769402355860),(364,7969961829224420679827),(366,1130534363857469606),(370,8449599695888791535749),(373,69825901027369),(375,7969714099905612546181),(376,574474002033391397286920388742),(378,1121523315238051993),(380,8191322758109539254407),(381,1153058408100192409),(388,224306412503116),(395,42207857218949957066952125215829057702),(397,9445746396616225120416),(398,8523368657785120546951),(399,17114800348),(401,131956831363177),(403,70126110081705203893346470),(406,56631627382825),(409,1085494519158907076),(410,8744770122914773704864),(411,121502545084448),(414,77077507502626044578029774),(416,999917328870719671),(418,1121518367704539289),(420,140203907539151),(421,140754603090124),(423,14295408774),(438,1121518367771648213),(440,1031446924644491461),(441,1040450275608510599),(443,986405427121127564),(444,140203907522765),(449,92368641335345),(464,126459139006569),(468,1130504123529347222),(471,53327991848980),(472,108312969494662),(473,22542136057861),(484,1153058409174278357),(488,9445723862123198857366),(515,52232909922324),(516,1736791),(519,534855084593347409656545460358),(521,131956831232041),(522,123709488275589),(534,1148550410426499276),(536,140752858087598),(539,140203236532431),(541,9445818456959444689056),(543,4685657659900342353924),(556,62128917299217),(557,4649007398023202455628),(564,70126147164364329018785924),(574,628941247698974383220416757902),(591,77380439947316950446899353),(598,10773348926499590406148),(600,3726688205987186515988),(604,1085487370991141009),(612,1153058959399690437),(625,131407277514886),(627,222652312633348),(663,4058752127206894788649),(667,17181728988),(670,2416082963),(685,567514582789767214),(710,105010273116201),(713,9445818460806795600017),(729,9187451426842921345160),(743,140204578291884),(764,62126098341920),(778,1148555359906676919),(780,216055242866692),(783,136903762026582),(784,3186734),(785,3219502),(786,3318039),(787,1126024165750956215),(788,314470925711950889107933306900),(791,3318025),(792,3350793),(795,3252503),(796,1319609671501783044),(797,17181802675),(798,3350807),(799,9445723814838694912020),(803,3252517),(805,3186983),(807,3252519),(812,136903760986196),(813,69822142816288),(814,3309614),(815,3350574),(816,69273460850734),(820,55531041865733),(821,3219781),(822,3252549),(823,14497259667),(824,1157525167309324342),(828,3252551),(829,3318087),(831,222657145061452),(832,224307217989731),(834,1148544913673797807),(835,10847144917140509089798),(836,224308828790874),(840,3318097),(841,3318109),(845,3318111),(847,69219120569092900815945878),(852,486445941138989076),(854,125352446599209),(862,8560329705973257527465),(864,1153042465383162004),(866,9408668240540568223894),(869,62128917037073),(941,222109872562208),(942,16779149525),(943,84122438606985),(944,1153042464644743342),(945,69825297276990),(946,9408812373322977894598),(947,46731391868950),(948,3691298838),(949,22541666254865),(950,1071984270166614182),(951,1040432131183337622),(953,125352446664809),(959,7674638263316085088398),(960,4161200150),(962,70126147164364328817459332),(963,140202162692249),(965,140204444582108),(966,1067469667436363860),(968,495453140528439366),(969,119305065365528),(970,1130507972356915350),(971,72846340961463739788607638),(972,17181958364),(975,17114325164),(977,140204444549336),(978,119307280056406),(979,1148519072331514006),(980,1148519072331612310),(982,17181958380),(983,69827176415287),(984,140752253993164),(985,3691282452),(989,140753663467740),(990,49483258363950),(994,140752253755566),(996,972861642084778119),(998,121510666346702),(999,14832804046),(1000,1044962122310688903),(1001,17181843661),(1002,9664471073),(1003,136903761535062),(1004,8781695141206178586793),(1005,140204444549304),(1006,17181671533),(1009,69825498669118),(1010,950360688727212182),(1011,999920078253867162),(1013,1810638),(1014,46733808001044),(1015,70126147164364328817459347),(1016,118207768879236),(1017,127007486173270),(1018,117107988775046),(1019,14967038078),(1021,117108257235078),(1023,69822679744544),(1024,69822679760934),(1025,84122639843460),(1026,10268876934),(1027,72845455256526777146785932),(1029,1475820599486753849348),(1031,4685936918815998140457),(1032,140754603065566),(1033,2089185),(1034,25289975447556),(1036,1794263),(1037,508960090381033489),(1039,4161200166),(1040,999903580948406414),(1041,17593863831557),(1043,1126025815689453742),(1046,8523276326),(1047,124259512500402),(1049,122604070223934),(1050,1121500773102272665),(1052,1153058409375523029),(1053,1121523864994226360),(1054,69823731201487537983512728),(1056,999917878962200726),(1057,1126024165952250003),(1058,14295687315),(1059,120411020517526),(1060,508960090515308561),(1062,50583239548948),(1064,53327991832584),(1065,1148539963320828054),(1066,100064081797161),(1067,4685981954810124247065),(1069,140752858087597),(1070,8707908163813707710632),(1071,27490542321669),(1072,127005875298344),(1073,7010591510958058078358),(1074,136904768757973),(1075,127004800630824),(1078,46732935462937),(1080,125350030385157),(1082,3244078),(1083,217709342736460),(1087,136905372770516),(1088,79172421296209),(1089,62129185300518),(1091,1044962122512515238),(1092,1121523316177813670),(1093,14967038156),(1095,140754267447501),(1096,1044961022799356068),(1098,972895730301067411),(1099,118209782145156),(1100,79167588868105),(1101,495453140528439334),(1102,7342632904285098229892),(1103,1144046262788087982),(1104,591805464999363113123472277638),(1106,4685981958661636407358),(1108,9445746394417134698656),(1109,4726373431238916359465472586301590),(1110,7969822190145161576581),(1111,1121523316177961144),(1112,8781474434586324025489),(1115,572024230469156911),(1116,126451958226985),(1117,8191178622027588354190),(1118,1153045214162165920),(1121,455617248347862551842549194846),(1122,4685981960860727042096),(1123,1085497268072390852),(1124,131951059410985),(1125,8191183131675536392342),(1126,544992186539229222),(1127,1080961229026295973),(1128,1013428677710069908),(1130,9187451426842921345172),(1131,1153061708514443436),(1132,131949516365865),(1133,38387564205351728073662512),(1134,17181802709),(1137,140754603065559),(1138,3136320334185749331972),(1139,508960089911697440),(1140,463893304224923652),(1141,8818399452329718177942),(1142,1787959290313760772),(1144,1837530776884428881),(1147,123315119582654135588864081),(1148,15839494323),(1150,3173083187703512612868),(1152,123315119582646988293447712),(1154,34088551653395),(1155,16711852158),(1156,572010485097603104),(1157,140754602877118),(1158,508962286921441321),(1161,222108932620320),(1162,3837386691973973729321),(1163,55529028526100),(1164,572019281996062790),(1165,69822679752751),(1166,70126147164368727669645445),(1167,1067415241476603984),(1168,6494033124651959435400),(1171,972895730905170070),(1172,69827176046639),(1173,69825296998447),(1176,14631403599),(1181,140203907596478),(1183,468430992672219143),(1185,382828510462550021),(1188,3837386691975785865248),(1189,140754602877111),(1190,105007051849766),(1195,61579966644270),(1196,468430992873545735),(1197,990910129817288852),(1200,572024229395554336),(1201,4501496501875354517541),(1202,414377896640176147),(1205,968378385771675814),(1206,972895727079120967),(1207,999917878961922198),(1208,17114734807),(1209,17114734812),(1212,8892375605650314944687),(1213,17114734765),(1214,999917329072046230),(1218,468430992873914404),(1221,549710667369743584149977751590),(1222,15839551708),(1223,53332488609824),(1224,14430093516),(1225,140754267545773),(1226,1824027674583752780),(1227,1783495277937418316),(1228,8892375605649039736918),(1229,1022439175633813654),(1230,1121517267924459668),(1231,1121514510957051925),(1232,70126220825214540153864254),(1233,1148536114828992690),(1234,17114800364),(1236,999917328869679127),(1237,70126220933327874010955926),(1239,77380661420845722727334094),(1240,8523395679932774531204),(1241,990904628701986961),(1242,6493974569610130817159),(1243,1148554810352271576),(1245,549493036985049138),(1246,130307430326404),(1248,56628540227631),(1249,31131869222130081113194500),(1252,131407076188294),(1253,136904298651801),(1255,1153058959735431388),(1256,126456052047913),(1258,8191327264458147291289),(1260,7010591510958125006983),(1261,131404995559591),(1262,689131017068421252),(1263,136905372663992),(1264,65289927187904617560219783),(1265,69521204589670402033369222),(1266,1035946675980648595),(1267,972878684850626695),(1268,572019281996005438),(1270,7969961814928219381908),(1271,990909026748473477),(1273,137454323204269),(1274,1153058409979633848),(1275,9187550532977523703905),(1277,136905372770488),(1278,6789122479188201316485),(1279,1121526065091354820),(1281,972895731307823254),(1282,463918594066292761),(1283,1121527164602982497),(1284,1153058409308528824),(1287,7969961830873688367239),(1289,1126026915805282482),(1290,136905372786904),(1291,9408884439714383716527),(1294,9445881514501254799550),(1295,1153061708514320574),(1297,432396697558696005),(1298,8117540257922913845381),(1299,17114734767),(1300,972895731106570390),(1301,1121518367436087446),(1303,9408879927867479834831),(1304,53330475032593),(1305,1153058409979633880),(1306,69827176546359),(1307,1153058409308528856),(1308,999917878962176135),(1309,8302007728900203028615),(1311,1040453574143393927),(1312,1121528813937500375),(1313,1085495068914892964),(1314,631424986754742959874925396121),(1315,8523276310),(1316,118761551708313),(1317,14430150809),(1319,1130525566757953671),(1320,67076786634807),(1324,69824827285529),(1327,508967238012370985),(1328,1121517267924459673),(1329,8892253978219376681096),(1332,69521425955105635693084806),(1333,1121523865061089433),(1336,1067415241073754160),(1341,140204444418232),(1343,126457663250599),(1345,8523224525002509721750),(1347,459396851893067782),(1348,1010193228048634083570570797089),(1350,1121523864993980569),(1353,1153058409375604949),(1354,136905372770524),(1355,727940178971584252433408524294),(1356,1040457421293019305),(1359,10201243669),(1361,631424986754742959875395158166),(1365,8892344075504718569632),(1370,572017632124526614),(1371,136901614297112),(1373,1125962036229709841),(1374,8560320698773868445828),(1377,14832845006),(1381,1121523865061089449),(1386,9445746396616225054880),(1391,121510263562405),(1393,123709488275604),(1395,544992186538844167),(1398,34087612129297),(1399,1837521980522930254),(1400,16175112417),(1406,55528692809733),(1407,3837386660635610390535),(1408,140203706294494),(1409,1153058409375260841),(1410,9445858995394210054164),(1411,17181548741),(1413,1022421581367271574),(1415,140202900865202),(1416,123709890969806),(1417,15101305038),(1422,8191178623127905370262),(1423,4169432590551519699012),(1426,572019281996005431),(1427,131956697145449),(1428,1148555359436914863),(1429,131947905556497),(1431,16779149537),(1433,123709488275652),(1434,572019282331631663),(1435,84023517582450822507331602),(1436,999917878961823879),(1442,53332622811168),(1443,136905372795096),(1444,1121522215793647785),(1446,4464575966839121977352),(1447,30829305680793252013326340),(1452,71939646596753318401589398),(1454,1040432681274671254),(1455,75566055071195379098886291),(1456,463926290177925158),(1457,885524789128048197636),(1458,88255274563518879244689412),(1459,243219671330119686),(1461,999917878961954963),(1462,55528692981780),(1464,140753327849651),(1469,9408965508355497320620),(1470,47832917008409),(1471,1071983720075411495),(1472,117661570228361),(1474,7932928714643804045465),(1475,56629010030633),(1476,46730922082312),(1477,1040455223410622617),(1478,468429889805295624),(1484,67103352950426848959185046),(1485,8302007711856162185352),(1488,463898801917452292),(1489,53330475089945),(1490,8191322751510926254246),(1491,10805035056),(1492,9261094287949012394078),(1495,126457663250575),(1496,31131869222130081113219076),(1497,3800277004654550917141),(1505,459392453443903494),(1507,1013431976379195575),(1508,27113021503),(1510,1810528),(1511,554003234286264358),(1514,5030592243528567713122289458528392),(1517,945856537129287827),(1518,69826371108897),(1521,508963938873499696),(1522,62126567923729),(1528,441403896880578610),(1532,3542180232853445001236),(1533,191321466445903),(1534,824256600089084054),(1545,9408915964910768808070),(1546,75264155684703895750516887),(1549,1153058408301519001),(1554,119860458823823),(1558,8560329705973257527431),(1560,7305658334849832984711),(1561,636378257774015576790543966358),(1565,572019282532843596),(1567,1824012829767278596),(1570,7305658333200229924999),(1573,572019281391763503),(1577,224308828790877),(1578,46732935503877),(1580,1121522215793655977),(1587,1153058409308151977),(1590,130307497607374),(1592,140754267447469),(1593,1080947480969519125),(1596,4169459613798484017169),(1604,508960090515693600),(1606,137997232881719),(1610,17249017952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505799 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c217cc10705f1 0x61404f437f8566 0xe2e11a85728713 0x208c06080150f65) (w 0x1884357852c871b 0x1094182841e8727 0xe6617e8c2c860b 0x25aa1cdc395105d)) (q (w 0x40c007439f8282 0xed603187188757 0x1ba21dcc0050e31 0x1c621ddc6e700ee) (w 0xefe38b83bd80ee 0xf0637c80770df5 0x8aa1e1c2a50981 0x2b7c0de422b84c6))) (q (q (w 0x9da1e2c533118e 0x2f1a13bc2750d0e 0x117c06e43d588ce 0xd16238834481bb) (w 0xb621e4c60d0791 0x11143b042d9872e 0x77623d81dc87df 0x14f2141c2f70505)) (q (w 0x13e40ac43f98176 0x1cdc03b872a82b3 0xffe07d800e87f7 0x22a2200c4651471) (w 0x1cb2202c467040e 0x15e2205c077000a 0x101c0e2441f82ee 0x10f40be831a8847)))) (q (q (q (w 0x10961f3860d0637 0x22a2213c0f70259 0x2312079c40501e6 0x10ac20b440589fe) (w 0x13423e41398272 0xd4c045823505fe 0x243432e408b913e 0x173423985fa85ff)) (q (w 0xf7c1a0804a882f 0x2052215c39508e2 0x246c00980df071a 0x5cc15989050ffe) (w 0x10be28b89b68027 0x732097c179025d 0x2a62219cb810fa2 0x201a02ec05d079e))) (q (q (w 0x173c313444980f6 0x13a42ff444d840a 0x344035445387be 0xa7c03782ee80d7) (w 0xbbe5c580f70202 0x13621aac355175d 0x36c4e144558686 0x11c62e685fa88d7)) (q (w 0xce61bd85390671 0x8c223dc231001d 0xb54196423181f6 0x76e13681da865b) (w 0x89a09cc4610271 0x87c2aa81b10432 0xe3447641b1856e 0x87e16e85fe8433))))) (q (q (q (q (w 0x1b72113c98f0279 0x102c39c42b782e2 0x6d60da873485bb 0x21721e1cc6d0785) (w 0x1eea205c57303fe 0x4ca064c0c9078a 0x16d42384133982a 0xf1616287a708e6)) (q (w 0xf1c14685b50bf5 0x173c15e85ad0796 0x14342548a17089a 0xf141ca8452878f) (w 0x17340bf815307ee 0x15cc16284730142 0x11fc1ac81670622 0x54e28684a913ee))) (q (q (w 0x26a1e2c34d06f9 0x12a44fb83c502a6 0xc5a04dc47f0a1a 0x2d2454c813300ba) (w 0x143425482970386 0x54e4ed831680bb 0x174450983cb16b9 0xec42618891062f)) (q (w 0x22bc1fb83991412 0x1743c2800b08fe 0xc5a005c4a90a1a 0xa2400589ff0a82) (w 0x13bc119830b06ae 0x22bc50483f702a6 0x143425489f708fe 0x22042be400b80ba)))) (q (q (q (w 0x233c04dc09b0706 0x64c294802b004a 0x1e144fb854713fe 0x96254850d00ba) (w 0x224429482590135 0xec4013802d0986 0xf7c3c28397004a 0xa1418582a906ae)) (q (w 0x151c27782330392 0xe64005805d13ee 0xf42012c50d0952 0x16d41e6816b0822) (w 0xc441cd827f108e 0x7fc11b885d0a7e 0xbdc4ed889f0716 0x143425489f7004a))) (q (q (w 0x2692005c00b00ba 0x2c3d183c70a82 0x1c8408a850d0e32 0x674234400b8e0a) (w 0x2d740d088910ae6 0xa643ed805d01ea 0x143425489f70016 0x2474007400b8e0a)) (q (w 0x21742e885d51086 0xe3c141857303fe 0x1741f188390732 0x1c62012c4a90a1a) (w 0x9ac0124027822a 0x27dc0058287004e 0x2e382850d0952 0x2e005860b0191)))))) (q (q (q (q (q (w 0xa4a012c3e70e35 0x28da015c5ad07a6 0xb60058025192a 0x28dc08a860d0e69) (w 0x11c202ec50d14d6 0x1dc39a409b88be 0x9c1f982870e2e 0x2c286802d00ba)) (q (w 0xf3c099400b8e0a 0xa2c016c5ab0d7a 0x70c14b8c330be6 0x17628a8b031596) (w 0xa5c145802d0521 0xb628a8acb0386 0xe2c1ab81c31749 0x1740168235113e))) (q (q (w 0x2a0c07a8027052e 0x8d444f86bd0b56 0xb428a829700ba 0x8c010814280bb) (w 0x56c0aa819b113a 0x145414b802d01fe 0x1743ec8b590eda 0x8628a82970386)) (q (w 0x8e4f780cf001d 0x1d6a010c0210e09 0x8437b402d932a 0x11fc5e6863e80bb) (w 0x31438b40c98c1a 0x3260f080c9019f 0x32439b83e70635 0x1bdc4e581150c1a)))) (q (q (q (w 0x272c010800b0dca 0x87438c40c98e0a 0x8400580c90036 0x45644b847a8193) (w 0x4ce221866f0062 0x225c08a82651155 0x1c1414c80268287 0x556221899c82a7)) (q (w 0xf7a0adcab70e09 0x844428419388ee 0x5cc38b87251286 0x14a44d2819b84be) (w 0x1c8428286a916da 0x1bdc005871d02b6 0x33e0ad80cf0042 0x141435485291349))) (q (q (w 0xe3c1f1813282b7 0x33e3828153019e 0xa442d6802907b5 0x4ce07e83eb106a) (w 0x40e16c80290205 0x45400781cb0fc9 0x2e6401483dc82a7 0x4ca0cec0fd07d6)) (q (w 0x54c456819d02ae 0x33c1f580fd0206 0xe5c0a141038e0a 0x40c372413382a6) (w 0xc451487cc8207 0x16f40998717071e 0x66c0f24133908e 0x63c0628a7b0287))))) (q (q (q (q (w 0x1c14099839d0e3a 0x2c06781030e42 0x56c0a140cf80ba 0x40c390818f018a) (w 0x1c7406783e300ba 0x33c1f187170016 0x1c5a02ec7050212 0x17438c80770036)) (q (w 0x1c6a005c00b0042 0x9a005c00b0192 0x2904005871b035e 0x1c1400585110e36) (w 0x17663387048043 0x16ac27883cf0edd 0x9540b289790ac2 0xa142d481928193))) (q (q (w 0x157c17b899913ee 0x144438289f5076e 0x1e5a067c0210016 0x16a41a080291326) (w 0x8400585110b46 0x1b4a081c7050212 0xabc1948aed0b26 0x17642e487950622)) (q (w 0x4ce08487970a76 0xe0418885391609 0xa41a0842b0b4a 0x122c22381030266) (w 0x1b940b980c50832 0x28cc1f187170dee 0x1c144fa829900ba 0x33c010800b0a22)))) (q (q (q (w 0x2c51985110192 0x27d414c80270e0a 0x13c2010c7050016 0x8202ec55f05ee) (w 0x2772005c00b0c16 0xeb2010c12700d6 0x11ea035c38f07c6 0x5440a540c98fe2)) (q (w 0x20e2208083029a 0x1fd2052c0a50621 0x402067c1550cde 0x1fc38b410188f2) (w 0x75203fc5150dca 0x20b41378103807a 0x4ce12e82b3148e 0x1fc03b87d70225))) (q (q (w 0x1fe03f839d0776 0x44e159883307ad 0x97413a810304e5 0x3640d289aa8207) (w 0xc9a0a1ca47105a 0x52e44f822d09d2 0x1fe03f82f50dc9 0x53615982b10ab5)) (q (w 0x127a073c0e70015 0x28720a8c3f3040e 0x54418841538ad2 0x26c0a9846d0302) (w 0x39c38d82af0c12 0x10e42ed409b8dca 0xf6417b85a50622 0x22f2073c0e507ba))))))) (q (q (q (q (q (q (w 0x2b543d84151830e 0x1cec23180e682a7 0x10d4188872f00ee 0x61c0a881530852) (w 0x5461c182d281cf 0x176a0a9c16d0312 0x10f424d8447191a 0x285439280e702a6)) (q (w 0x39e00583f30c1a 0x10dc3068b110f31 0x37607383f301ba 0x1c6a073c3ff1361) (w 0x1fc372809b01ba 0xc406680c88137 0x26c2064c38f133a 0x249a066c0e701e2))) (q (q (w 0x5fc03240dd81ee 0x9c4450822e80cb 0x14343d140e78016 0x5561f5871d02a7) (w 0x1e1455e853f0991 0x39c00485c70c02 0x12a4286815307e2 0x6c39540e780fe)) (q (w 0x55e39b815380ee 0x39e03f815501ce 0x1bb4286829d0fb5 0x1fc005827101ce) (w 0x5565d382a681cf 0x1c74254850d0096 0xacc03f8271048e 0xd4c07387250016)))) (q (q (q (w 0x5b40bf815082b7 0x39c39282b3054e 0x9c4254804b0dca 0x1bfc28683530016) (w 0x23220a8c15b00fe 0x5540adc23b0712 0x222402581cd008a 0x1c043a584a90a1a)) (q (w 0xd641a9834d02a2 0xacc03f82710abe 0x1b9407387250016 0xfac1f883fa808b) (w 0x1cdc17b80dc8097 0x114503804b02a6 0x116372809b00fe 0x1b52025ca150815))) (q (q (w 0x12a402540dd86fe 0x2a5413e404b8a1a 0x14fc4ff832f10ba 0x114073807f0622) (w 0x1c74503850d0952 0x1b941a280458136 0x284a0a8c07f02ae 0x15cc1c8820304d2)) (q (w 0x9c450a85c90f0a 0x12a4186830f0016 0x26c50380e70a1a 0x14341788009001a) (w 0x11418781510952 0x36005827100fe 0x56c169816d0115 0x14cc11983c50092))))) (q (q (q (q (w 0xfc41e082e713fe 0xbc42198009001a 0xacc03f847f04e2 0x1b9400580e70e4a) (w 0x12a4022830d061e 0x26c0a88a070a1a 0x3243f78268801b 0xe6c2b985d50406)) (q (w 0xc3c0738a150096 0x281c2548045061a 0x1fc00582710136 0x341f58a370a1a) (w 0x1c82006c1510dca 0x91c5c64045942a 0x14c02286f703c2 0x1fc07b8179024e))) (q (q (w 0x11650a800d0956 0x2a024c7ff0e49 0x3402280b9122e 0xefc022c07f0dee) (w 0x12c00d87188097 0x34255807f008a 0xfc420487d7001b 0x21da006c6e5001a)) (q (w 0x1c6a00dc997020a 0x3437b872110ae 0x170c0e240458016 0x1fe59586dc8097) (w 0x1c92045c31f0e49 0x266c4fb409b83ce 0xc4441e855f08ee 0x1d9c06c88190fa6)))) (q (q (q (w 0x187c288860b02e6 0x3408680350cb2 0x176a064c3e70e36 0x20f4188844503da) (w 0x206430f81430052 0xd41f3871b0566 0x2c04d800d021a 0xbfc4a184e681cf)) (q (w 0x145428686f70e3a 0x41632c800d0016 0x17740f9823b0ffd 0x17840a589f70b46) (w 0xa4006800b02e6 0x8dc41080728297 0x281c0b1822d0716 0x1114022814b0952))) (q (q (w 0x20f417e85b50622 0x4140a180e70052 0x36406d80df1032 0x196430f81730ece) (w 0x1784006810d006a 0x26c06487210016 0x1d6a014c3e70e36 0x1ce1ae80458cfe)) (q (w 0x242447380e7891a 0x43401a865902e6 0x26c0648721001a 0xa422383e70e36) (w 0xa6006810d004e 0xe3c0188373001d 0x43401a87190052 0x110c014866f001a)))))) (q (q (q (q (q (w 0x16dc0d185ba806b 0x34086800b04e2 0xd438b409b8052 0x2f0c10a8162806b) (w 0x207c064c4cb034a 0x5cc159876701be 0x1e8c392829d03a6 0x9c4254850d115e)) (q (w 0xa450a810d0016 0x6a082c00d006a 0x1f8c43882d711da 0x54612e8afc8297) (w 0x23b400d841d074d 0x31438e814b02a2 0x5cc15987670fc6 0x26c30087250e42))) (q (q (w 0xd40148a150016 0x26a005c105001a 0x45a005c00b192a 0x6b413c400d8176) (w 0xa615283ac8037 0xd63e782a500d5 0x11d43b283531021 0x166c25881e48137)) (q (w 0xc42082c0c50b3a 0x1e44ad82e306ee 0x235a03cc17b0f9e 0x11bc19e414b88f2) (w 0x181c50f4151861e 0x556162841682a7 0x2bf20abc8db05a5 0x7920adc2db0fda)))) (q (q (q (w 0x540c4c3a50b3e 0x2c3964017802e 0x30442f41938e62 0x67612187fe8337) (w 0x197459288e71329 0x68e2e385fe8343 0x64e0c980770e71 0x23440578a39001d)) (q (w 0x804232838f082a 0x5f421d40af87c2 0x28a416682a4835f 0x70e1c783e11666) (w 0xfa4005846705dd 0x4b4065875e838b 0x3dc1ef41c98252 0x15e02b81e2839b))) (q (q (w 0x7561108225103d 0x2ad2071c04d01c5 0x9ba0f0c44f0a92 0xd20ebc1d71742) (w 0x1045b340358136 0x17341ca81388083 0x4e615a8c4a8137 0x6220f3c00b0289)) (q (w 0x130426182d50316 0x3140814189818a 0x165433b81fc8207 0x2f3a0f6c5eb0c46) (w 0x5a20f9c929042e 0xf43c0420186aa 0xc540a74203903e 0x9045d1414f874e))))) (q (q (q (q (w 0xdc0308bc90cbe 0x3143b3811d02b6 0x31c0ad420782e6 0x52e4bd814a818f) (w 0x2f0a0adcb130f31 0x80c5a742118406 0x176c5838074843b 0x10fa03ac435036e)) (q (w 0x19c00741b78766 0x1e2036c6f700da 0x71c5fe407981ae 0x37c04841c78216) (w 0xe413b409181b6 0x192c04887691712 0x1cf2048cb650c8a 0x13ba116c73300ee))) (q (q (w 0x712117c4ed1826 0x97404841c5830e 0x8ce57f81b68123 0x107420d807314bd) (w 0x1ce2a4817309fe 0x15fc1b1802d0915 0x5cc0ce81a0846b 0x3b40018060833b)) (q (w 0x1fe440807e80c3 0x18a0d0cc590ded 0x13f403142378a12 0x1a603486f68483) (w 0xfac00580f113c9 0x7de0fb86f681e3 0x47406d80df1015 0x196c32f4255822e)))) (q (q (q (w 0x12e18c804a84b3 0x1c6438f82410e45 0x1c2400281608483 0x9a6190848e82c3) (w 0x93a135c4430759 0xb740c9424f81ee 0x9de0c289fc8327 0x8a07fc0ff17b5)) (q (w 0x86c0f9402382f6 0x7260c281c883e7 0x2da010c1850041 0x30c00b40b784ce) (w 0x30e2528158802f 0x16fc0acc29b0ded 0x99e28e86f68437 0x1bda128c2510ded))) (q (q (w 0x65c37b425384a6 0x9e628d86f6832f 0x1bda13ec50f0ded 0xa5c37b427f8a26) (w 0x95e12b86f68507 0x1bda125c24b0ded 0x1bc37b407180e2 0x19e03386f680df)) (q (w 0x1bda142c2950ded 0x7ac37b41ef83de 0x6ee0dd86f683d7 0x1bda0dfc1bf0ded) (w 0x70437b41998332 0x7e60fc86f68383 0x73a0fac1f50ded 0x74c0cf41cf83a6)))))))) (q (q (q (q (q (q (q (w 0xa1e0e98524833f 0xa8a145c1d30a41 0x74c14e429583a6 0x74e0e9829e852f) (w 0x16f2006c0db0019 0x6da14dc3eb02b2 0x54137408d811a 0x7d200ac0c10232)) (q (w 0xeaa14ec2530332 0x2e2214fc28500de 0x2e12151cae70072 0x70400742a7850a) (w 0xb1c2b581a28553 0x12342288aee85b3 0xc0ca42db891e 0x189431080eb0c8a))) (q (q (w 0x9d40d9826f0cba 0x3ae12e82730206 0x5a42d283550399 0x5e407b84791546) (w 0x7040858290832b 0x4a44f088028217 0x6ce45680fd025a 0xee01d803f0231)) (q (w 0x29fc14885f50b75 0x3f44ea829907b6 0x73a01fca290016 0x9e416185f51672) (w 0x306c546828f051a 0x73600580fd0532 0xd2139c2790535 0x25342ff4035871e)))) (q (q (q (w 0x14bc48a85470b3a 0x181c10d41ad835a 0x278c501427584ce 0x111c0d2898a8537) (w 0x2762a488c3013a 0x2292100c20107b9 0x86a173c9e912da 0x29fa10dc60b04ce)) (q (w 0xbb448c42ef86a2 0xa5c13342f19406 0x71a17acb4713be 0xcbc198816516e2) (w 0xe3c004826b05d2 0x263058b470a2e 0x280a0e3c38f0535 0xa7a021c043008e))) (q (q (w 0x8ac0fc426b90c2 0x812115c291051e 0xaf413182910376 0x9fc0fc429b8d8a) (w 0x743d941f990c2 0x9f4443401d803e 0x19c4da42ff90c2 0x7de11581f680cf)) (q (w 0xc044be83fd07b9 0x22541778b6a8603 0x1bc091829f001e 0xcc0cf412380d2) (w 0x11942008a688067 0xbbe23c8a44853f 0x6941ef82ed09b9 0x128c58582a70bea))))) (q (q (q (q (w 0x3f414285ab0b52 0x15040cc84c2854f 0x9941cb8b0e8333 0x1a4037800e8617) (w 0x82c10781fa80df 0x1c142e382ee8417 0x42c2718288841f 0xb143d389a30c2a)) (q (w 0xa1407e85c708f2 0x8ac0cb82a8861b 0x177403f8336832f 0xc2c0cb81fb04a2) (w 0xa9c14d820b0b8e 0x1c6c14280fd0646 0x1c7c091816d061a 0x1ba091c705041e))) (q (q (w 0x3d43d4812d04ca 0xfd40b08179050a 0x244a07ac5b10246 0x38c180412389ce) (w 0x18541ee85ad06a6 0x171c23c82c507b2 0x4242d883fd01c7 0x3d61df80f50e0a)) (q (w 0x4b619183b50e2d 0x11e4162810900b5 0x16e096870501ea 0x6541578211103d) (w 0x7d207ac7510bf2 0x62c03881618a3e 0x1ecc11d86d30956 0xb4c36580eb034a)))) (q (q (q (w 0x654157881f0206 0x16c407a89c10e42 0x3d61db825d021a 0x1c412884ab02c1) (w 0x1c7c36989c101d6 0x40c0d287b30316 0x2a8c157879f103e 0x11e407a816d02ea)) (q (w 0x97408685b101ee 0x16c38b85c7076e 0x1d9a07ac12d0e36 0x27040b9838d08d6) (w 0x4b612e871f0dca 0x1c5a091c9050245 0x1c6c02d80f5025a 0x293c4e483d680b7))) (q (q (w 0x3d62fd85fd0b4a 0x1c620b0c94b0e09 0x16e02d807712e2 0x2fc2071c10901c5) (w 0x16c38b41958806 0x92463c405b9026 0x7c31c84ac832f 0x7d61d183a5083a)) (q (w 0x209c0a2856f18d9 0x11e430a8819027e 0x86408b413f8b8e 0x30c1798a968417) (w 0x247c0a240c3894a 0x106420d845b068e 0x86616b8b1e841f 0x1ec09280671005)))))) (q (q (q (q (q (w 0x8ae0bc807104ee 0x239c246820f091d 0x1fc1db87d50b62 0x8141158721041f) (w 0x11e4594817910a6 0x1c6c2e385e101ee 0x84c195837c8457 0x25e03d80a1012e)) (q (w 0x65c2468be30299 0x1b4c0ba82490d96 0x81404b807f0e42 0x11e407b817910a6) (w 0x171c26584791652 0x5362d4824e8143 0x7ac0f780a10e35 0x812050c4f50456))) (q (q (w 0x5e4429820f04a2 0x11e416c80f70bc2 0x1b9405087210dca 0x286382871b09ea) (w 0x1fac18885430289 0x214c10288190b62 0xb6437280f702f2 0x1fcc0a641eb88f2)) (q (w 0x1b940f583b70262 0x28602d80a100b6 0x314c1ec838114a1 0x89c06c80df0592) (w 0x17840b983af001a 0x44080400d818a 0x41423c800c8203 0x4341fe81010122)))) (q (q (q (w 0x1c6c02d84cb0b62 0x361de80a10e0a 0x1b9407e82850f4d 0x246006805b10c2) (w 0x66415e802b0899 0x9f44438a170952 0x25bc4b5402b90c2 0x21842f087f7058a)) (q (w 0x16c408683fd00b6 0x3140b9811701b2 0x24600680910e36 0x1340fb82850dc9) (w 0x9f4443822f0fa2 0x51a026c8610952 0x2c9c03186e9050a 0x9a026c861009a))) (q (q (w 0x34048804d021a 0xfbc188400d80b6 0x10dc342809b057e 0x16c2328605026e) (w 0x3603b8719001a 0x238a026c20b10e9 0x3402d855d0c06 0x18140ad400d877a)) (q (w 0x18e006871680b7 0xb1c043824b0471 0x2dea048c56b037e 0x26e0ff82c311d6) (w 0xa342ff80550511 0x5e417740558522 0x1c12050c5c70e0a 0x16c405083fd01c6))))) (q (q (q (q (w 0x15604d80548143 0x16c403b82410e75 0x5e4096409b8142 0x83415780d91546) (w 0x11e438f85c7170e 0x23b42fc88748143 0x38e0b987671286 0x28603180a10135)) (q (w 0x5e406c805317a9 0x64c1dd820d169a 0x74c12380e30142 0x18c04d85b104e2) (w 0x1bc463982b68143 0x364551817902f6 0x2e1c1068479055e 0x18c05087510e76))) (q (q (w 0x28603b85c70136 0x23b455181790dd5 0x3640c6887508f2 0x2e1c106801b055e) (w 0x1d043a181b51382 0x26c12e85c70142 0x169c02a401b80c6 0x169417681ac80ab)) (q (w 0x7c204dc3d907ba 0x204c00d40a1817e 0x15ec29481448037 0x16c40d185470203) (w 0x5e40ee87eb025b 0x18c2848247058a 0x1faa09bc70501fa 0xb140d1812d0ad2)))) (q (q (q (w 0x51e0c289b2825b 0x177209bc479026d 0x5363f583110a86 0xabc2d48b7f103d) (w 0x15a417b81dd049e 0x5e44298205029a 0x4dc00d82d91032 0x4de23c80f70b8e)) (q (w 0x11e4096c12d0e09 0x18c28482470036 0x18c07186e4829b 0x1c8438d814d026e) (w 0x91c3ee857a81c7 0x10dc0e88b130a8e 0x1424071801b0c0a 0x1c6200dc72100c6))) (q (q (w 0x18e00d8063046e 0x6c03180770e75 0x9841c385a08037 0x6e00d871680c7) (w 0xe945b6841d05bd 0x2fc1c380a104be 0x1f4c1a540e38006 0x1e1c09bc01b0c06)) (q (w 0x56e05c81e8829b 0x9744e0846b075d 0x5cc1c68bb1031b 0x1c6c38f86e51382) (w 0x5360a6870504ba 0xd343cf82510efd 0x26bc2fd85f70112 0x6d612889208327))))))) (q (q (q (q (q (q (w 0x74609b808f0dc9 0x424551817b0da5 0x171c1918abb058a 0x1e4409f874a83bb) (w 0xbb41aa854702d6 0x4241a086151546 0x171c0ee8751058a 0x53409b838f0b62)) (q (w 0x4fe38d84790646 0x5361bc83490859 0xc44007807d00cd 0xe340c6407980f2) (w 0xd4c580416b82e6 0x4fc1f0829f012a 0xa3204ac137071e 0x1f3c018405580aa))) (q (q (w 0xe3c1f280cd145e 0x4dc1c78a3e819b 0x2aec01186d0827f 0x56a0c6c1370b8e) (w 0xe3412a86d31652 0x171c38281731576 0x4dc3e780950e42 0x1c4409f818c82b7)) (q (w 0xf7c15780d90f02 0x56c2b482f70346 0x334372838f0886 0x33638d8095026e) (w 0x284c05987e70785 0x4c425485c70f9e 0x33427a8b270952 0x2ce09b8095071e)))) (q (q (q (w 0x1da415781a5043d 0xbdc1ef80d90f02 0x33609b838f0ad2 0xe3c1f082ad00b5) (w 0x16e09b80b3012a 0xf7c14982fd01dd 0xc42059c861112e 0x26f42a1895b16be)) (q (w 0xaf417e800f028a 0x16c444b80b307be 0x25401585c7071e 0x292015c1370f9e) (w 0xac06b895b05c6 0xae09b87cf00b6 0xe3c01582f70681 0xf5402d8137012a))) (q (q (w 0x4dc0a6813700b6 0x16e06b82e48057 0x1c7c10689a90359 0x4dc1c785c70e0a) (w 0x8a04ac02b1172 0x1f3c55d86d3147e 0x1c14066838f0b8e 0x254015813711b2)) (q (w 0x152011c71b0e42 0x91c5d182af0212 0x23c2d8829503a2 0x15601581370046) (w 0x236413882470259 0x8c39080550056 0x2bc09b814d0e36 0x298a011c479026e))))) (q (q (q (q (w 0x7cc32f402b830a 0x11202acbc905a6 0x1c8447389910676 0x1c5c01187251212) (w 0x1c84189802c811f 0x242407380230e4a 0x8c38b87250e42 0x492047c08f0626)) (q (w 0xb4a04ac28501fa 0x19fc3de8bc91256 0x298c612809e814b 0x7e438f409f82f6) (w 0x232c58e805504a6 0x3dc0bc8447050a 0x197202ac0230e4a 0x1c1415982d31236))) (q (q (w 0xb2c4ca806f00aa 0x123c16d8419083a 0x3fa057c0230e4a 0x1bc059c3970196) (w 0xacc59b405580aa 0x18dc02a870504ba 0xedc4cb89950612 0x8c39284510dca)) (q (w 0x33612b809e80ab 0x1541b286d300e2 0x2841ad89091032 0x1c9437280af0902) (w 0x2d1405240558046 0x1c412b802a814b 0xcec1af83110da6 0x1542468819014a)))) (q (q (q (w 0x8c39289090dca 0xe9410382de8057 0x265c4ca88e50cda 0x123c16d841d0c62) (w 0x1563928451018a 0x114402a8481029d 0x1b4a02ac0c50e4a 0x2941af8819019a)) (q (w 0x8c392848d06b6 0x14c00b803700aa 0xac0628767023a 0x8c38b87251212) (w 0x12e404f402b811e 0x177a02ac25714c6 0x252047c2d114e2 0xa1403882771006))) (q (q (w 0x3c0688094813f 0x42c146826500de 0x121c04740af850a 0x15430987210832) (w 0x5d436980711032 0x11fc2d8802302da 0x50404281b4811f 0x1c407b80af013e)) (q (w 0xe9c31e8a88810b 0x1f8c081811f166e 0x214382825d0566 0x154390808f0142) (w 0x5d436980711032 0x1c94372816d076e 0x7430c40558046 0x2cdc0818635074e)))))) (q (q (q (q (q (w 0x216050825d0406 0xac0b980550055 0x8c392402b8e2e 0x2540e0880480ab) (w 0x2da047c28503ee 0x1a40378805072e 0x1c14057808f0582 0x13d4011817901ee)) (q (w 0x7d2034c6e50056 0x2a41fc83a50966 0xdc00b88fd070e 0xac0b98117023a) (w 0x5e03480c5076e 0x184c19185370191 0x1a627a80230b62 0xe84299898d1485))) (q (q (w 0x120c5ee408f89ea 0x2f0c48d822105a6 0x62c034808f0996 0x80c04281330832) (w 0xedc02a82b3105a 0x1a600b802b08fe 0x14c0fd823b0091 0x794150811d0316)) (q (w 0x1a408680c502e6 0xac27a80230b62 0x1c5c00b825d04e2 0xae23b8098802f) (w 0x21c23b81670555 0x216c2188099033e 0x1fc26184c115be 0x15242028a5f0a52)))) (q (q (q (w 0x1c14390871f048e 0x184c00b82870dca 0x12623f85b10046 0xd540b48c710281) (w 0x206418884770682 0x1bc438880fd02f2 0x1a62d1888f0b52 0x24c23b82ed0681)) (q (w 0x1c7c40c85490622 0x128c44780690e0a 0x5c02485a30b52 0x11fc2d880230c26) (w 0x96448087208093 0x5c02481731212 0xac188404980aa 0xae29f85411032))) (q (q (w 0x2e845b680bf11d1 0x1c742a480c71136 0x12439287210e3e 0x1762024c023002e) (w 0x179c0cb40698b4a 0xf7a03fc4591462 0x1fac23b82f700d2 0x1fc369802b03ce)) (q (w 0x11fc01185b10c26 0x1c1400b81090e42 0x38a024c0550092 0x17c5b1862d0cd6) (w 0xfe40b981b680bf 0x1fc0f1803900be 0x31c0c782471106 0x15402487210e3a))))) (q (q (q (q (w 0x11dc45d4049802e 0x4241ba80890892 0x13c1a0405f82f6 0xa3c22382c1039e) (w 0x16942d38ba9051a 0x120c12c8aee809f 0x194402406988a2 0xc4403e837b028e)) (q (w 0x292032c81900be 0x1fe0ba848d06be 0x2944b082d50501 0x1f406281730672) (w 0x17c03283110dca 0x1a440c807f0da6 0x8c39284190836 0x123c1b2830880ff))) (q (q (w 0x112c228817504b2 0x17c5618064810f 0x21c24540659032 0x1c9403286d302ea) (w 0x124382807f0046 0x1f419c4065802e 0x211c02f8311088a 0xe9c36982d50212)) (q (w 0x1b941fe80c502e2 0x16c4382807f00ca 0x126024801708fe 0x197448b8c3f0749) (w 0xacc03481030ec6 0xedc20e81a718aa 0x205202fc0230e4a 0x69c032c2b30406)))) (q (q (q (w 0x1c9402f80a100d3 0x5c0248c550046 0x1ef42a189308093 0x98c0dd82050bba) (w 0xad414682910b4e 0x1bc2d9405f855e 0x1f61f580f102f2 0x1fe20c808b0e45)) (q (w 0x1c7c2a4802d0bdd 0x5cc20e87230016 0x22661d85ee810f 0x17a043c08700fd) (w 0x1c8c14181091032 0x107420d8419010e 0x1f4372405f80fe 0x17e390805f0e46))) (q (q (w 0x1c41f58159084d 0xb4044407182f2 0x322203ec41d0836 0x107420d804508a2) (w 0xacc03e404582e6 0x1b9403886d280fb 0x1c8c382807d02ea 0x1c8402f807f008a)) (q (w 0x1f4c49887bc808b 0x59410a85db0b92 0x107402287230c16 0x16da022c4190836) (w 0xedc30582670cb2 0x1c5a02fc723008a 0x1e2c3924045808a 0x6e439240718662))))))))) (q (q (q (q (q (q (q (q (w 0x1c61b6806b00e2 0x41c38f82f10e39 0x1f61f1800b05c2 0x152408983511321) (w 0x20ec141871f0e0a 0x2c03e82e904f2 0x1c8403883e3071e 0x1ac1f18031019e)) (q (w 0x17c022838f06da 0x2d1a018c4190e46 0x9f4261404584ce 0x1c60a0886280bf) (w 0x62203ec0d30ddd 0x1fe254850b0a66 0x21e1f582990365 0x1c8c044c00b0e3d))) (q (q (w 0xbb448c871c811f 0xa2c41d8297141e 0x1c841b883e30016 0x1ac4ce8a4b069e) (w 0x1c5c20c808b06da 0x24e04787230062 0x22a04ac0fd010d 0x5e404a409f8832)) (q (w 0x16b401f40958e0a 0xfe1f580fd039a 0x25404f80730dc9 0x2d82039c09f05d6) (w 0x2564a1811d03ae 0x25411e89570d51 0x1c8204ac4fb02e6 0x1c8c018809300e6)))) (q (q (q (w 0xcc2604073811e 0xce4e785a31486 0x267c30584fb0c7d 0xc4391808f00e6) (w 0x2406740938832 0x27ec395409f87c6 0x28617a829707c6 0x273c11481090751)) (q (w 0x27c395878d0a2e 0x15d430581650142 0x1064018872300e6 0x145c5a3409f8126) (w 0x27c1f58a610e56 0x1cc39184190126 0x145c29980328127 0x5940ff871d0c16))) (q (q (w 0x1b92019c4190c16 0x15d420e8a9f012a 0x215439240338066 0x1064305831f1836) (w 0x1cc049803307d6 0xc60188723011e 0xce15980e505cd 0xbc04b407389ee)) (q (w 0x19c09a806d001e 0x7fc0bd81e90292 0x1c6a017c07b04a2 0x1c2018c4250062) (w 0x2c2c14881990376 0xc6018872280cf 0x5f40d78aab0621 0x3a036c60f08ce))))) (q (q (q (q (w 0x12a41cc834f05ca 0x37c091407184fa 0x1f1203dc2b3148e 0x11dc03c80938496) (w 0x110c40c802f0132 0x2594076402f82f6 0x1d9c3ad80370c4a 0x1e60628173023a)) (q (w 0x31b204ac84d16d9 0x119c04c409785ee 0x211c3e780288133 0x15fa014c38f1452) (w 0xa145c5409f8a92 0x2961f48a3a8143 0x2a639183e30e2d 0x1c7c03cc19d00f1))) (q (q (w 0x1c8400583b70dca 0x2a639180310152 0x2be12e89051385 0x1c8c1f380a90e35) (w 0x91c11a40a98e4a 0x64a05bc54902e6 0x206c3fb86d302f6 0x171c30087210bc2)) (q (w 0x2a40058031017f 0xf9c38d86e50e46 0x15043cf40c78e46 0x245c38e890b0f5a) (w 0x1c5c3008161018a 0x31c1f186e5019b 0xa2054c7230152 0x16da014c0cf020e)))) (q (q (q (w 0x4240e340c784f2 0xd63008034819f 0x1c7a035c44100d5 0x1c84391800b0066) (w 0x1c7408482f081bf 0x2c38f82830342 0x13dc014871c81c7 0x1c7c071870501be)) (q (w 0xa639187210016 0xedc01480790e2d 0x1c7c37280a90062 0x1c9439087230016) (w 0x1b9400580be8053 0xa639180310052 0x1c7c3728031016d 0x2c01484130e42))) (q (q (w 0xd406640798e46 0x1c940a887a30516 0x2a4391800b00f2 0x1c6a014c0290dca) (w 0xa63918029084a 0x1cc38280fd0139 0x13dc0ac83eb0e4a 0x1c7c39082730e3a)) (q (w 0xfac0ac8a7b0016 0x93201ac0290e46 0x21a039c18101e6 0x29aa03cc0fd0302) (w 0xfac005803f0516 0x279c456800e807f 0x1c6a043c88102fe 0xa6404f808700f2)))))) (q (q (q (q (q (w 0x1c94175870501fa 0x1c7c20980f107d6 0x1e639082470016 0xfac3fb80f70135) (w 0x1784005871f0826 0xd403c803f0e0a 0x112014c7230052 0xfe43f803587c6)) (q (w 0x28ac445837100d5 0x145c41d82970212 0x4f201fc87f007e 0x1c5c062848b08a2) (w 0xfc01a81730e3a 0x9402240358e4a 0x33a012c6e5006a 0xa400582f50012))) (q (q (w 0x252004c72307c6 0xfc38e8717018a 0xc43918029004a 0x52a004c6e50012) (w 0x1c8c01480090c0e 0x961f5821a8013 0x94392800b13a1 0x9414c89de804b)) (q (w 0x163407a402587d6 0x9d4303800b08f2 0x1c1404483eb004a 0xc41f58c1a8063) (w 0xa400480250c0e 0x12a402f40098e46 0x218413e84ec804b 0x21843cb40298952)))) (q (q (q (w 0x63c27d82328063 0x311201ac1730176 0x110c0f4403f8396 0x17e17d8716808b) (w 0x4ba035c0090e31 0x3640f0407980de 0x15242f782af00ce 0x19e0878705089e)) (q (w 0x21e22784f70241 0x21c38e827900cd 0x1c6c08787050506 0x1c8c38c89070112) (w 0x170c33f40678012 0x5640698078810f 0x1dc3c986e50cde 0x2403387230e32))) (q (q (w 0x110c0f0808a80cf 0x44410440798112 0x91c27f81730c52 0x110c04480790116) (w 0x19c39180090e32 0x5e446a40798e36 0x2c523870f0117 0x1c3c15986ca812b)) (q (w 0x5e401082cf0da6 0x18043a9809501b2 0x1f41f886c10cde 0x1c6c391800b0dde) (w 0x34c04540218886 0x1e4c17586e50e0a 0x1dc03380210e46 0x8603c80090e32))))) (q (q (q (q (w 0x1c9406986010d81 0x1e4c01084430dca 0x1c8c38c807900ee 0x241df40218012) (w 0x1d2010c7210042 0x19e1f6860d018e 0x19c43283c90515 0x1dc01087170016)) (q (w 0x2e39180090e32 0x24ea010ca5900d5 0xde45be82af047e 0x19e035800b0e4a) (w 0x57c51387eb02c9 0x8400580670e66 0x16e2010c7050e46 0x2c13380210506))) (q (q (w 0x1dc03540218e46 0x2c305802100cf 0xfb413d40218e46 0x1ac502870480eb) (w 0x237203cc08f0042 0x2c29987230c16 0x110c31f407d8e3a 0x182c03e84fb006a)) (q (w 0x8404787230016 0x1c6c3088a92806b 0x8ca03ec71d0a2e 0x184403a408b87f2) (w 0x63c045816d0e36 0x2c03e802109f6 0x1c5c3918035011e 0x86392806b00ee)))) (q (q (q (w 0xb140a983790621 0x1e4010860702aa 0x19c38b800b0e46 0x8410d86e48043) (w 0x1b9201ac7230016 0x1e4c01a406b8042 0x203c39240358042 0x23c01a80090e32)) (q (w 0x182c02f87048013 0x1c8c005800900d6 0x1c742e382ba8013 0x24303842f0112) (w 0x843c987230016 0xae40354009806a 0x2438d800b0e46 0x842004c0670e2e))) (q (q (w 0xacc41687ff1236 0x2114017400b82e6 0x2402487328043 0xbfc04b8188805f) (w 0x1ea01ac4a904fa 0x36c034405f871a 0x1a7c5ae4067948e 0x136402084da80d7)) (q (w 0x105433781148083 0xf7a03ac3e1071e 0x1ac0c485a509ca 0x119c21e802b13e6) (w 0x70a035c0990952 0x1b203cc415112e 0x8c39c406d9032 0x12439e407b8ea6))))))) (q (q (q (q (q (q (w 0x2409b87330e8e 0x1c24011871480fb 0xc4404187948113 0x20e08488190eba) (w 0x23e00480490e59 0x1d1a033c19b00cd 0x2eca04ac7350046 0xad45d1409784ba)) (q (w 0x6c4032409983e6 0x19605d80c104ba 0x26e12e89c108d5 0x35c2d18399001d) (w 0x20e42280830eba 0x209c00782c113b1 0x276422844300b6 0x47204fc21d103d))) (q (q (w 0x258c1374037806e 0xde01b81168153 0x924424836902ad 0x47401b8060816f) (w 0xa438e4061822e 0x151c382871f0053 0x1c1401086d2817f 0x170c47840218e2e)) (q (w 0xb447b8578818f 0x15e2066c65f02ee 0x2fc066836304d2 0x1b440228706817f) (w 0x22c2066c861037e 0x1b5c22180450126 0x33401087270e12 0x1232049c5470e3e)))) (q (q (q (w 0x197c01685e9018e 0x31405f80930306 0x189405b80610172 0x4c309875b0c5e) (w 0x15d42d8847f02e6 0x20b2016c0090bc2 0x1c12049c2b30422 0x103433f40298052)) (q (w 0x4142c0830506ce 0x179c2f185a10152 0x2f9412f80ab014e 0x18bc03080ed0492) (w 0xdc08b854f0c4a 0x29e2a3871f0052 0x1d638280750e35 0x31e38c80bf8e2e))) (q (q (w 0x19fc21185c30161 0xa406381050432 0x1c7c2a3854f014e 0x2a41b080868053) (w 0x15ec2bf84ad0a56 0x92402c825f0156 0x1894317806101da 0x191c01b811d022e)) (q (w 0xc0c19f841e810f 0x29e063840708ae 0x101c33f82d117c5 0x29c06381050432) (w 0x24c014808717ba 0x197443a869d0d4e 0xa6016871f0cbe 0x1c7a043c2b3013d))))) (q (q (q (q (w 0x21c062802d018e 0xa601480c10176 0x110c36b809103d1 0x8c2e3802d9576) (w 0x13405c87250036 0x136004857502e6 0x6c01180bd0e69 0x1ec2ba804d0e4a)) (q (w 0x1b2c030404d8012 0x1974312862f0cc2 0x8c39b408782e6 0x3439240918e9e) (w 0x21c006c0c7073a 0x24014804d00f6 0x204c0168734809b 0x1c9400d80230b8e))) (q (q (w 0x1ec026802d8172 0xa600485750052 0x2f8c45b8ba30095 0x154409c82b50afe) (w 0x6a025c243166a 0x18ec2ee86130886 0x21843ca82930a52 0x89404480d90af6)) (q (w 0x2e8c2fc8117055e 0x15d42d8847f02e6 0x20200dc2430012 0x1a3c1b583070d12) (w 0x12bc47682c9000e 0x1e18c825d15fa 0xe9c34b83850841 0x12d400388ed074a)))) (q (q (q (w 0xc64012809115fa 0x15ec2bf818b0a52 0x80c48287b317ca 0x97415881d50f02) (w 0x1e004801b0486 0x24003801b0019 0xa4025807b005a 0x20a003c5750012)) (q (w 0x17408480310a76 0x2400b870510ce 0x1c7c38c800d84fe 0x1b2009c0130e42) (w 0x1c64390871b179a 0x22003c0070026 0x1c38c801380aa 0x1c144228070800f))) (q (q (w 0x1c84004805f0ee6 0x2400b800d0886 0x1c7c003800b02e6 0x20b410180c88017) (w 0x44256400d8566 0x4ec12d8647001e 0x11742e4839b10ea 0x58c0628035042a)) (q (w 0x1c1443380bf0732 0x140c3b984a9001a 0x2f3401184f50aea 0x1c82006c0090e36) (w 0x1c6c5e6800d00da 0x69422389a0801b 0x46159882d0286 0x1c38f800b0019)))))) (q (q (q (q (q (w 0x1c6400480230e4a 0x2e01382dc800f 0x1e0048007076e 0x8c392825d00cd) (w 0x1c5a006c0070012 0xbf401f401b8092 0x21140bd89ef001e 0x45c08e80d900a6)) (q (w 0x1dac369844302e6 0x91401e81da804b 0x6dc44c86d30236 0x9405c80bb008a) (w 0x5cc0848b5d03fe 0x2362012c70500ea 0x9e00486ad00fe 0x63c4418057150d))) (q (q (w 0x1c8438e82470096 0x1c14084806d00d6 0x3143b586d3076e 0x12438d8bcd004e) (w 0xa540128717004e 0x2400680070b62 0x2401187250e3e 0x5cc0ae808c800f)) (q (w 0x1c005400d889e 0x6c00440078012 0x1c9404d8a468017 0x240118173071a) (w 0x184c05b80208037 0x11fc2d8857509fa 0x1c00d802302e6 0x30a010c39d0012)))) (q (q (q (w 0x97c25684a51292 0x193c03080ed00b2 0x18bc312867b0c8e 0x47401b865d10ea) (w 0x960b98009022e 0xb941b882f9001d 0x2612013c38f054a 0xb54013871d04da)) (q (w 0x110c07f881912b6 0x9405c838f0e0a 0x9600d83b70132 0x70414e88f9073d) (w 0x2114299805b001e 0x1c1439083a10886 0x47402984f50012 0x2e4013895a8053))) (q (q (w 0x110c40c88450052 0x132c01287050742 0x8400d81730012 0x1c940048017000e) (w 0x2200dc0090046 0x6c010c3bf0772 0x9744e080968037 0x4dc116402582d6)) (q (w 0x24280808a804f 0x424027809c8053 0x2c26587050e3a 0xa542808029031e) (w 0x1c17581730b62 0x1c62014c0090036 0x3600d8029001a 0xb4c33082250201))))) (q (q (q (q (w 0x1cf44b9873b048e 0x9c01280050886 0x5cc23f85b10026 0x6c00680090a02) (w 0xa8c466400d800e 0x4e00480c50076 0x15540d482b501d1 0x26ec3d7401b8a02)) (q (w 0xdbc19283090b86 0x20b412e855309a6 0x17bc2ca8454804b 0x9e1598a3503da) (w 0xe4c012816f0719 0x6418280270a92 0x1a44349801d15fa 0x80c32e865f09ce))) (q (q (w 0x1943d981b1120a 0x661db825d0566 0x10454b855305e5 0x3b400a859d003b) (w 0x19ec31280030002 0x6311864d0cba 0xec49f822309b9 0x12b42ce825f09ce)) (q (w 0x197431086450002 0x197433d801c8003 0x2001c6230c9a 0x1c5a00ac3b70032) (w 0x7605c871b15c6 0xe44664015802a 0xc4ac803b0232 0x742528009076e)))) (q (q (q (w 0x1c0068019002a 0x115c33c86a0802b 0x170c26c834303fa 0xad42f585ef0b2a) (w 0x115c3b140198aaa 0x154c34d83a5070a 0x2bc013865d003e 0x31400c82b310da)) (q (w 0x12940098002803b 0x31400e80018002 0x341db8019002a 0x38438c4003800e) (w 0x200fc009002b 0x1dc062801d0032 0x1c0068003003e 0x1c7457887208003))) (q (q (w 0x13f427c800d0e36 0x600380090002 0x1c5c38280790e39 0xc1968b328007) (w 0xe175871b0e2e 0x424015804f0bb9 0x1c145e686d30e3a 0xbac00180c50ed6)) (q (w 0xfe427340198996 0x63c25281910026 0x6c001865d0032 0x54001c0090a02) (w 0xa5400183bd0012 0x1c00685b10002 0x15400a40018012 0x4dc39240038012)))))))) (q (q (q (q (q (w 0x240008003073a 0xe02a87188003 0x1b92003c1370e65 0x3e403940018002) (w 0x2009c60f001b 0x438f81c50142 0x14400ac71b0e32 0x1400340198bc2)) (q (w 0x2400a80770032 0x660028008800f 0x4aa003c0070e3d 0x1c1414280fd04d6) (w 0xf941c782310ff6 0x6e00c80010e32 0x6600480190005 0x436b80d30089))) (q (q (w 0x741f28840803b 0xb4c2f78175088e 0x24c10a82170442 0x43c080d91002) (w 0xacc12e84cb000e 0x2400280190036 0x1400b83bf000b 0x1600484cb000e)) (q (w 0x84003ca4b0001 0x6400b80208033 0x3e406a40178012 0x61c019872f0c1e) (w 0x6e000872907d2 0x170c0428bfb17f1 0x139c349838700c6 0x3ac25286690cba)))) (q (q (q (w 0x6c4101801b0206 0x4086825d0566 0xedc00b80150032 0x19c400640198042) (w 0x119c10082af05ce 0x1c2c1f480f70302 0x5400280010032 0xc01083b7002e)) (q (w 0x3601083b70012 0x1e9419180130e35 0x140008009002e 0x360068021076e) (w 0x3f400280ad00dd 0x160108001001a 0x2e6a009c0170e35 0x341428013000a))) (q (q (w 0xfa400940058002 0x1600280210002 0x1c1a006c0dd0e0d 0x14047804905d6) (w 0x1e00380138012 0x5609481790001 0x41c782310ff6 0x16c40e9800101ee)) (q (w 0x1e0038009000a 0x12400680f70391 0x16c40e98001000e 0x2922003c009000a) (w 0x4003807d071e 0x6545114007876e 0x7c434083a517f6 0x77c0348917070e))))) (q (q (q (q (w 0x21d4394869d18aa 0xbac0d58a4b0cbe 0x25412e882d034e 0x141db80010e16) (w 0xbf461840178012 0x189459b80a3001e 0x3dc13b81a50cba 0x97441681a70566)) (q (w 0xbc0098707001a 0x5c00383e50092 0x408685b103a6 0x2401183b7000a) (w 0x10c06987c8800f 0x3600080fd038e 0x28a4006831d081d 0x1c00080fd071e))) (q (q (w 0x2a003c71b0016 0x1e94003800107ca 0x1e1db8001000e 0x142d881d313d9) (w 0x1c0c383e90012 0x10f4512400b8002 0x2dac0078001030e 0x49c1268467008e)) (q (w 0x61c1f4800b01fa 0x2cba005c001000e 0xb345278311066a 0x3c05280fb08ce) (w 0x61c00580cb01a2 0x1e000800707d2 0xc38282fd0021 0x1427a83b71172)))) (q (q (w 0x3dc00a400b8012 0x242d881d30002 0x2c402400d800a 0x2e003800d0002) (w 0x1c5c09981d91059 0x2c1f280030e0a 0x1c1db8001021a 0xec2001c009000a)) (q (w 0x40de83330166 0x1ab4254839911b2 0x2400288b909ea 0x22e435680b51322) (w 0x14003800311b2 0x210012 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h30 h32 h36 h44 h58 h59 h64 h79 h100 h122 h123 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u26 Z1501 26) 30) 32)
  have u22 := (R u32 (R u30 (R u26 Z1511 26) 30) 32)
  have u14 := (R u32 (R u30 (R u26 Z1512 26) 30) 32)
  have u62 := (R u32 (R u30 (R u26 Z1513 26) 30) 32)
  have u96 := (R u32 Z1606 32)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3949 u14 14) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u126 := (R (R (R Z4112 u36 36) u62 62) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2505799 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),(R u37 Z2278 37),(R u126 Z3291 126)⟩,⟨(R u78 Z290 78),Z1372,Z2437,Z3663⟩,⟨(R u79 Z551 79),(R (R Z1814 u97 97) u100 100),Z2656,Z4030⟩,⟨(R u79 Z810 79),Z2064,(R (R Z2885 u64 64) u184 184),(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1142 21),(R (R Z2353 u14 14) u62 62),Z3323⟩,⟨Z405,(R (R Z1443 u90 90) u96 96),Z2487,Z3753⟩,⟨Z603,(R u37 Z1913 37),(R Z2696 u100 100),(R (R Z4110 u36 36) u100 100)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z931 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1190 32),(R u78 Z2373 78),Z3449⟩,⟨(R u26 Z473 26),(R u79 Z1596 79),(R Z2588 u122 122),Z3854⟩,⟨(R u78 Z702 78),(R u37 Z1961 37),(R u126 Z2797 126),Z4134⟩,⟨Z970,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105,Z970⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1251 57),(R u79 Z2412 79),Z3608⟩,⟨Z521,Z1755,Z2623,Z3922⟩,⟨(R u79 Z771 79),Z2021,Z2839,(R u79 Z771 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2250,Z3211,(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1105 85),(R u37 Z2290 37),Z3296⟩,⟨(R u79 Z335 79),Z1381,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u79 Z557 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2665,Z4055⟩,⟨Z821,(R u57 Z2076 57),Z2902,Z821⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1156 85),(R u126 Z2358 126),Z3328⟩,⟨(R u1 Z420 1),(R u85 Z1488 85),(R u121 Z2516 121),Z3765⟩,⟨Z614,(R u101 Z1933 101),Z2753,Z4115⟩,⟨Z943,Z2147,(R u121 Z2942 121),Z943⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1202 32),Z2383,Z3495⟩,⟨(R Z481 u14 14),(R Z1601 u96 96),(R Z2593 u122 122),Z3871⟩,⟨(R (R u78 Z721 78) u94 94),(R u101 Z1985 101),Z2811,Z4141⟩,⟨Z980,Z2198,(R u126 (R u121 Z3137 121) 126),Z980⟩⟩,⟨⟨Z175,(R (R Z1282 u81 81) u90 90),Z2416,Z3632⟩,⟨(R Z533 u15 15),(R (R Z1761 u97 97) u100 100),Z2639,Z3930⟩,⟨(R u79 Z775 79),Z2031,Z2849,(R u79 Z775 79)⟩,⟨Z1024,Z2256,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1024⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),(R u101 Z2311 101),Z3307⟩,⟨(R Z349 u69 69),(R Z1392 u123 123),Z2467,Z3694⟩,⟨Z567,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2678,Z4061⟩,⟨Z899,(R u121 Z2096 121),Z2910,Z899⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),(R u126 (R u78 Z2365 78) 126),Z3359⟩,⟨(R u65 Z437 65),(R u32 Z1558 32),Z2551,Z3813⟩,⟨Z618,(R u101 Z1937 101),(R (R (R Z2778 u22 22) u53 53) u62 62),Z4121⟩,⟨Z954,(R Z2167 u122 122),Z3052,Z954⟩⟩,⟨⟨Z139,Z1220,Z2390,Z3505⟩,⟨(R u78 Z496 78),(R u32 (R u30 Z1620 30) 32),Z2606,Z3902⟩,⟨(R u79 Z753 79),(R u101 Z1995 101),Z2815,Z4150⟩,⟨(R Z988 u81 81),Z2207,(R u126 Z3186 126),(R Z988 u81 81)⟩⟩,⟨⟨Z184,Z1341,(R u79 Z2421 79),Z3639⟩,⟨Z542,Z1785,(R Z2645 u123 123),Z3936⟩,⟨Z795,Z2045,(R Z2855 u117 117),Z795⟩,⟨Z1036,Z2265,Z3245,Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1131 21),Z2329,Z3319⟩,⟨Z401,Z1430,Z2483,Z3746⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1908 37),Z2686,(R (R Z4104 u36 36) u100 100)⟩,⟨Z922,(R u121 Z2109 121),(R u57 Z2925 57),Z922⟩⟩,⟨⟨(R u1 Z91 1),Z1180,(R u126 Z2369 126),Z3427⟩,⟨Z459,(R (R Z1579 u15 15) u29 29),(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨(R u79 (R u78 Z648 78) 79),Z1957,(R u126 Z2793 126),Z4126⟩,⟨(R Z962 u17 17),Z2181,(R (R Z3100 u122 122) u123 123),(R Z962 u17 17)⟩⟩,⟨⟨Z152,(R Z1230 u96 96),(R Z2406 u15 15),Z3521⟩,⟨Z512,Z1731,(R (R Z2615 u59 59) u179 179),Z3909⟩,⟨(R u79 Z761 79),(R u101 Z2000 101),(R Z2830 u53 53),(R u79 Z761 79)⟩,⟨Z993,(R Z2219 u123 123),(R u126 (R (R Z3206 u94 94) u122 122) 126),Z993⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2427 79),Z3645⟩,⟨Z546,Z1809,Z2649,Z4023⟩,⟨(R u79 (R u78 Z804 78) 79),Z2052,(R (R Z2880 u64 64) u184 184),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1040,(R Z2273 u100 100),(R Z3259 u123 123),Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1066 85),(R u37 Z2281 37),(R u126 Z3292 126)⟩,⟨(R u78 Z293 78),Z1373,Z2439,Z3665⟩,⟨Z554,(R u37 Z1873 37),Z2658,Z4033⟩,⟨(R u79 Z812 79),(R u57 Z2067 57),Z2890,(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1143 21),(R (R Z2354 u14 14) u62 62),Z3325⟩,⟨Z406,(R (R Z1446 u90 90) u96 96),Z2488,Z3755⟩,⟨Z609,(R u37 Z1914 37),(R Z2697 u100 100),(R (R Z4111 u36 36) u100 100)⟩,⟨(R (R Z934 u81 81) u90 90),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2939 121),(R (R Z934 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1191 32),(R u126 (R u78 Z2374 78) 126),Z3471⟩,⟨Z474,Z1597,(R Z2589 u122 122),Z3866⟩,⟨(R (R u78 Z718 78) u94 94),(R u37 Z1969 37),(R u126 Z2799 126),Z4137⟩,⟨Z971,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57),Z971⟩⟩,⟨⟨(R Z165 u36 36),(R u121 Z1274 121),Z2413,Z3610⟩,⟨Z522,Z1756,Z2626,Z3924⟩,⟨(R u79 Z772 79),Z2025,Z2840,(R u79 Z772 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2252,Z3226,(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1106 85),(R u37 Z2291 37),(R u126 Z3301 126)⟩,⟨(R u79 Z343 79),(R Z1389 u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨Z558,(R u101 Z1889 101),Z2674,Z4056⟩,⟨Z883,(R u57 Z2080 57),Z2906,Z883⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),(R u78 Z2359 78),Z3351⟩,⟨(R u1 Z421 1),(R u85 Z1490 85),Z2541,Z3773⟩,⟨Z615,(R u101 Z1934 101),Z2765,Z4116⟩,⟨Z944,Z2154,(R u121 Z2943 121),Z944⟩⟩,⟨⟨(R u65 Z128 65),Z1214,Z2385,Z3498⟩,⟨(R u78 Z486 78),(R u32 (R u30 Z1608 30) 32),Z2594,Z3872⟩,⟨(R (R u78 Z722 78) u94 94),(R u101 Z1986 101),Z2812,Z4144⟩,⟨Z982,Z2200,(R u126 (R u121 Z3138 121) 126),Z982⟩⟩,⟨⟨Z178,(R u30 (R u26 Z1293 26) 30),(R u79 Z2417 79),Z3633⟩,⟨(R Z534 u15 15),(R (R Z1762 u97 97) u100 100),(R Z2641 u123 123),Z3931⟩,⟨(R u79 Z776 79),(R Z2033 u36 36),Z2850,(R u79 Z776 79)⟩,⟨Z1030,Z2259,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1030⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1128 u94 94),(R u101 Z2317 101),(R Z3315 u96 96)⟩,⟨(R Z376 u136 136),(R Z1393 u123 123),Z2468,Z3703⟩,⟨Z570,Z1905,Z2680,Z4062⟩,⟨(R u26 Z903 26),(R u121 Z2100 121),Z2911,(R u26 Z903 26)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1168 85),Z2366,Z3412⟩,⟨(R u65 Z449 65),(R u32 Z1560 32),Z2557,Z3814⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29),(R u101 Z1938 101),(R u126 Z2790 126),Z4123⟩,⟨Z956,(R Z2168 u122 122),Z3095,Z956⟩⟩,⟨⟨Z141,Z1221,Z2394,Z3506⟩,⟨(R u78 Z498 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2607,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u79 Z755 79),(R u101 Z1996 101),Z2823,Z4153⟩,⟨Z989,Z2211,(R u126 Z3187 126),Z989⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3641⟩,⟨(R u79 Z543 79),(R (R Z1787 u33 33) u36 36),(R Z2646 u123 123),Z3939⟩,⟨(R u32 Z796 32),Z2046,(R Z2856 u117 117),(R u32 Z796 32)⟩,⟨Z1037,Z2268,Z3246,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1133 21),Z2330,Z3320⟩,⟨Z402,Z1440,Z2484,Z3747⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1910 37),Z2688,(R (R Z4105 u36 36) u100 100)⟩,⟨Z925,(R Z2112 u97 97),(R u57 Z2926 57),Z925⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R u78 Z2370 78),Z3428⟩,⟨(R u26 Z462 26),(R u79 Z1591 79),(R (R Z2565 u58 58) u178 178),Z3821⟩,⟨(R u78 Z651 78),Z1958,(R u126 Z2794 126),Z4129⟩,⟨Z967,Z2183,(R (R Z3101 u122 122) u123 123),Z967⟩⟩,⟨⟨Z155,Z1235,(R Z2408 u15 15),Z3522⟩,⟨Z515,Z1732,(R (R Z2616 u59 59) u179 179),Z3910⟩,⟨(R u79 Z762 79),Z2011,(R Z2832 u53 53),(R u79 Z762 79)⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z2220 u123 123),(R u126 (R (R Z3207 u94 94) u122 122) 126),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u78 Z287 78),Z1368,(R u79 Z2428 79),Z3649⟩,⟨Z547,Z1810,Z2651,Z4024⟩,⟨(R u79 (R u78 Z805 78) 79),Z2053,(R (R Z2881 u64 64) u184 184),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1041,(R Z2274 u100 100),(R Z3260 u123 123),Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2284 37),(R u126 Z3293 126)⟩,⟨(R u79 Z331 79),Z1375,Z2444,Z3666⟩,⟨(R u79 Z555 79),(R u37 Z1875 37),Z2660,(R (R Z4053 u36 36) u100 100)⟩,⟨(R u78 Z814 78),(R u57 Z2070 57),Z2896,(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1144 21),(R (R Z2355 u14 14) u62 62),Z3326⟩,⟨(R u1 Z408 1),(R u85 Z1484 85),(R u57 Z2490 57),Z3756⟩,⟨Z612,(R Z1931 u166 166),(R Z2698 u100 100),(R (R Z4113 u36 36) u100 100)⟩,⟨Z936,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121),Z936⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1199 32),(R u126 (R u78 Z2375 78) 126),Z3488⟩,⟨(R u26 Z475 26),(R u79 Z1598 79),(R Z2591 u122 122),Z3868⟩,⟨(R u78 Z719 78),(R u37 Z1970 37),(R Z2802 u117 117),Z4138⟩,⟨Z972,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3129 u29 29) u53 53) u62 62),Z972⟩⟩,⟨⟨Z172,(R u121 Z1277 121),Z2414,Z3612⟩,⟨Z528,Z1758,Z2630,(R (R Z3928 u36 36) u100 100)⟩,⟨(R u79 Z773 79),Z2026,Z2841,(R u79 Z773 79)⟩,⟨Z1017,Z2253,Z3227,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1108 85),(R Z2299 u173 173),(R u126 Z3302 126)⟩,⟨(R u79 Z344 79),(R Z1390 u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z565,(R u101 Z1891 101),Z2675,Z4057⟩,⟨(R u26 Z897 26),(R Z2086 u33 33),Z2907,(R u26 Z897 26)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1159 85),(R u126 Z2361 126),Z3352⟩,⟨(R Z429 u137 137),(R Z1496 u94 94),Z2547,Z3774⟩,⟨Z616,(R u101 Z1935 101),(R (R (R Z2775 u22 22) u53 53) u62 62),Z4117⟩,⟨Z945,(R Z2164 u122 122),(R u121 Z2944 121),Z945⟩⟩,⟨⟨(R u65 Z129 65),Z1215,Z2387,Z3500⟩,⟨Z489,(R u32 (R u30 Z1609 30) 32),Z2600,Z3895⟩,⟨(R (R u78 Z723 78) u94 94),(R u101 Z1987 101),Z2813,Z4145⟩,⟨(R Z983 u81 81),Z2201,(R u121 Z3143 121),(R Z983 u81 81)⟩⟩,⟨⟨Z179,(R u30 (R u26 Z1305 26) 30),(R u79 Z2418 79),Z3635⟩,⟨(R Z538 u15 15),Z1765,(R Z2642 u123 123),Z3932⟩,⟨Z777,(R Z2034 u36 36),Z2851,Z777⟩,⟨Z1033,Z2261,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1033⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1129,(R u101 Z2320 101),Z3317⟩,⟨Z389,Z1428,Z2478,Z3742⟩,⟨Z576,(R u37 Z1906 37),Z2682,Z4064⟩,⟨(R (R Z906 u17 17) u22 22),(R u121 Z2102 121),(R u57 Z2923 57),(R (R Z906 u17 17) u22 22)⟩⟩,⟨⟨Z88,(R u85 Z1170 85),(R u126 Z2367 126),Z3424⟩,⟨(R u65 Z450 65),(R u32 Z1562 32),Z2560,Z3816⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1939 101),Z2791,Z4124⟩,⟨(R Z957 u17 17),(R Z2169 u122 122),Z3097,(R Z957 u17 17)⟩⟩,⟨⟨Z146,Z1224,Z2399,Z3517⟩,⟨Z500,Z1712,Z2610,Z3907⟩,⟨(R u79 Z756 79),(R u101 Z1997 101),Z2824,Z4164⟩,⟨Z990,Z2214,(R u126 Z3198 126),Z990⟩⟩,⟨⟨(R Z192 u100 100),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2425,Z3642⟩,⟨(R u79 Z544 79),(R (R Z1788 u33 33) u36 36),Z2647,Z4018⟩,⟨(R u32 Z797 32),Z2047,Z2859,(R u32 Z797 32)⟩,⟨Z1038,(R Z2270 u100 100),Z3247,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1140 21),Z2340,Z3321⟩,⟨Z403,(R (R Z1441 u90 90) u96 96),Z2485,Z3749⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1911 37),Z2691,(R (R Z4106 u36 36) u100 100)⟩,⟨Z928,Z2117,(R u57 Z2927 57),Z928⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1187 32),(R u126 (R u78 Z2371 78) 126),Z3430⟩,⟨Z463,Z1592,(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨(R u78 Z698 78),(R u37 Z1959 37),Z2795,Z4132⟩,⟨Z968,Z2188,(R (R Z3102 u122 122) u123 123),Z968⟩⟩,⟨⟨Z158,(R u57 (R u26 Z1239 26) 57),Z2409,Z3524⟩,⟨Z516,(R (R Z1734 u33 33) u36 36),(R (R Z2618 u59 59) u179 179),Z3914⟩,⟨(R u79 Z764 79),Z2019,Z2837,(R u79 Z764 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2221 u123 123),(R u126 (R (R Z3209 u94 94) u122 122) 126),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u78 Z288 78),Z1369,Z2429,Z3651⟩,⟨Z548,Z1811,Z2652,Z4025⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z2058 u100 100),(R (R Z2883 u64 64) u184 184),(R u79 (R u78 Z807 78) 79)⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u29 29) u53 53),(R Z2275 u100 100),(R Z3262 u123 123),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u29 29) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1103 85),(R u37 Z2287 37),Z3295⟩,⟨(R u79 Z334 79),Z1378,Z2450,Z3668⟩,⟨(R u79 Z556 79),(R u37 Z1879 37),Z2662,Z4054⟩,⟨(R u78 Z816 78),(R u57 Z2074 57),Z2897,(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1154 u151 151),Z2356,Z3327⟩,⟨(R u1 Z417 1),(R u85 Z1487 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3757⟩,⟨Z613,(R u101 Z1932 101),(R Z2699 u100 100),Z4114⟩,⟨Z941,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121),Z941⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1200 32),Z2382,Z3491⟩,⟨(R u26 Z479 26),(R u79 Z1599 79),(R Z2592 u122 122),Z3870⟩,⟨(R (R u78 Z720 78) u94 94),(R u37 Z1972 37),Z2806,Z4140⟩,⟨Z979,Z2197,(R u126 (R u121 Z3132 121) 126),Z979⟩⟩,⟨⟨Z173,(R u121 Z1280 121),(R u79 Z2415 79),Z3613⟩,⟨Z532,(R (R Z1760 u97 97) u100 100),Z2636,Z3929⟩,⟨(R u79 Z774 79),Z2027,Z2842,(R u79 Z774 79)⟩,⟨Z1020,Z2255,Z3231,Z1020⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1109 85),(R u101 Z2304 101),(R u126 Z3304 126)⟩,⟨(R u79 Z346 79),(R Z1391 u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3691⟩,⟨Z566,(R u101 Z1895 101),Z2677,Z4058⟩,⟨(R u26 Z898 26),(R u121 Z2093 121),Z2908,(R u26 Z898 26)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1166 85),(R u78 Z2362 78),Z3357⟩,⟨(R u65 Z434 65),Z1553,Z2548,Z3810⟩,⟨Z617,(R u101 Z1936 101),(R (R (R Z2777 u22 22) u53 53) u62 62),Z4120⟩,⟨Z946,(R Z2166 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123),Z946⟩⟩,⟨⟨(R u65 Z130 65),Z1218,Z2388,Z3501⟩,⟨(R u78 Z492 78),(R u32 Z1614 32),Z2604,Z3900⟩,⟨(R u79 Z751 79),(R u101 Z1988 101),Z2814,Z4147⟩,⟨(R Z985 u81 81),Z2205,(R u121 Z3144 121),(R Z985 u81 81)⟩⟩,⟨⟨Z181,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2420,Z3637⟩,⟨Z541,Z1782,(R Z2644 u123 123),Z3933⟩,⟨(R u32 Z794 32),(R Z2036 u36 36),Z2852,(R u32 Z794 32)⟩,⟨Z1035,Z2262,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1035⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1130 21),Z2325,Z3318⟩,⟨Z400,Z1429,Z2482,Z3745⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1907 37),Z2684,(R (R Z4103 u36 36) u100 100)⟩,⟨Z921,(R u121 Z2106 121),(R u57 Z2924 57),Z921⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),(R u78 Z2368 78),Z3425⟩,⟨Z455,Z1571,(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1941 101),Z2792,Z4125⟩,⟨(R Z959 u17 17),Z2170,(R (R Z3099 u122 122) u123 123),(R Z959 u17 17)⟩⟩,⟨⟨Z149,Z1227,(R Z2404 u15 15),Z3519⟩,⟨(R u78 Z503 78),Z1729,Z2613,Z3908⟩,⟨(R u79 Z760 79),(R u101 Z1998 101),(R Z2829 u53 53),Z4166⟩,⟨Z992,(R Z2217 u123 123),(R u126 (R Z3205 u122 122) 126),Z992⟩⟩,⟨⟨(R Z193 u100 100),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3644⟩,⟨(R u79 Z545 79),Z1808,Z2648,(R (R Z4022 u36 36) u100 100)⟩,⟨(R (R Z799 u14 14) u15 15),Z2051,Z2862,(R (R Z799 u14 14) u15 15)⟩,⟨Z1039,(R Z2271 u100 100),(R Z3258 u123 123),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1141 21),(R (R Z2352 u14 14) u62 62),Z3322⟩,⟨Z404,(R (R Z1442 u90 90) u96 96),Z2486,Z3752⟩,⟨Z594,(R u37 Z1912 37),(R Z2694 u100 100),(R (R Z4107 u36 36) u100 100)⟩,⟨(R (R Z930 u81 81) u90 90),Z2135,(R u57 Z2928 57),(R (R Z930 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z103 1),Z1188,(R u126 Z2372 126),Z3441⟩,⟨(R u26 Z469 26),(R u79 Z1595 79),Z2579,Z3825⟩,⟨(R u78 Z701 78),(R u37 Z1960 37),(R u126 Z2796 126),Z4133⟩,⟨Z969,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3104 u122 122),Z969⟩⟩,⟨⟨(R Z163 u36 36),(R u57 (R u26 Z1245 26) 57),Z2411,Z3525⟩,⟨Z520,(R (R Z1735 u33 33) u36 36),(R (R Z2619 u59 59) u179 179),Z3917⟩,⟨(R u79 Z766 79),Z2020,Z2838,(R u79 Z766 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2222 u123 123),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z289,Z1370,Z2435,Z3661⟩,⟨(R u79 Z550 79),(R (R Z1813 u97 97) u100 100),Z2654,Z4026⟩,⟨(R u79 Z808 79),(R Z2060 u100 100),(R (R Z2884 u64 64) u184 184),(R u79 Z808 79)⟩,⟨(R u85 Z1060 85),Z2276,(R Z3263 u123 123),(R u85 Z1060 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
