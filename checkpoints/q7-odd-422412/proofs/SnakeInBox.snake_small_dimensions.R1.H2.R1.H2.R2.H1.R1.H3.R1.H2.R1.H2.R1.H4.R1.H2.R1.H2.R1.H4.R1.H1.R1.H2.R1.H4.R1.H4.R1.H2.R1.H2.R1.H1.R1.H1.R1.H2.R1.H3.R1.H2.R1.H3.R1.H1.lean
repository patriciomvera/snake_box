import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 117658213859356) (lf 548875) (lf 548875)) (lf 98967590600866) (lf 14027432077) (lf 132506990739632)) (node (node (lf 114910844559501) (lf 136351925076026) (lf 114910844559501) (lf 114910844559501)) (lf 8707709976289488486540) (lf 7852433491) (lf 3227907)) (node (lf 118208171532423) (lf 1396146124410372118) (lf 120960977617098) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 1044962122311188646) (lf 3359091))) (node (node (node (lf 11208302727) (lf 10604027934) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 13893189830) (lf 134156727894226)) (node (node (lf 10403094675) (lf 133054732320846) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 48934106587159) (lf 3293463)) (node (lf 119307817394327) (lf 1116994424628740264) (lf 14832803997) (lf 3244369)) (node (lf 2080595991) (lf 117661570228358) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 5033385995) (lf 14631067738) (lf 5033385995) (lf 5033385995)) (lf 1400875) (lf 114912791199888) (lf 16712114357)) (node (node (lf 117110136316053) (lf 15704342629) (lf 117110136316053) (lf 117110136316053)) (lf 100617462112403) (lf 5973401685) (lf 3162407)) (node (lf 32437673615379) (lf 12550824091) (lf 5973352481) (lf 3375457)) (node (lf 2214830105) (lf 58829979607051) (lf 129758144315562) (lf 113259361976336))) (node (node (node (lf 112711552966797) (lf 119858981978166) (lf 112711552966797) (lf 112711552966797)) (lf 1053944578863022218) (lf 118211795902611) (lf 1121530463204868280)) (node (lf 84022336846697872777953286) (lf 12416622771) (lf 136354006221012) (lf 3522871)) (node (lf 120409073885339) (lf 851282596235411612) (lf 893029) (lf 3359083)) (node (lf 319523) (lf 1053962173263995018) (lf 132507057627309) (lf 113259898847256)))) (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 8707854109071898132620) (lf 1990771)) (node (node (lf 936845489248239752) (lf 827459) (lf 936845489248239752) (lf 936845489248239752)) (lf 352295) (lf 14564368595) (lf 3326211)) (node (lf 7895918115861830975622) (lf 101717107859607) (lf 1810525) (lf 3162439)) (node (lf 121506572230805) (lf 56630151028807) (lf 66528037642343) (lf 3277173))) (node (node (node (lf 13356032135) (lf 133051511095326) (lf 13356032135) (lf 13356032135)) (lf 7046832169) (lf 7583965263) (lf 133605831098546)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 131953274978448) (lf 12617996333166656798742) (lf 3244315)) (node (lf 6789122479188201341064) (lf 33539064422427) (lf 778327) (lf 3342675)) (node (lf 10671579287) (lf 5973286983) (lf 1925227) (lf 3441023))) (node (node (node (lf 11476885643) (lf 15704342563) (lf 11476885643) (lf 11476885643)) (lf 3959775243) (lf 63227757764691) (lf 66528306077785)) (node (node (lf 17044108140563) (lf 128658296356966) (lf 17044108140563) (lf 17044108140563)) (lf 133602945163411) (lf 66526426882121) (lf 3359023)) (node (lf 50031738740763) (lf 4094124085) (lf 1585318751787155488) (lf 3539297)) (node (lf 2214797329) (lf 129206509478091) (lf 62129722712141) (lf 126453501706256))) (node (node (node (lf 253969) (lf 131953610063926) (lf 253969) (lf 253969)) (lf 4094042157) (lf 133605361377491) (lf 16443482301)) (node (lf 100615582834835) (lf 12685090997) (lf 51133398278219) (lf 3506491)) (node (lf 120407194820747) (lf 12483739806) (lf 57731273482279) (lf 3506539)) (node (lf 1368227) (lf 6241755211) (lf 62129722695761) (lf 126454038577176)))) (node (node (node (node (lf 89070240874630) (lf 10603487262) (lf 89070240874630) (lf 89070240874630)) (lf 56628540137479) (lf 5436465223) (lf 1666395641519816786)) (node (node (lf 1204243) (lf 16241279043) (lf 1204243) (lf 1204243)) (lf 401449) (lf 14832836821) (lf 3514795)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 6241820701) (lf 3244363)) (node (lf 8117288054694580748428) (lf 56630151012359) (lf 66527500754985) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 12482723875) (lf 92919001325703) (lf 92919001325703)) (lf 15637749927) (lf 5436416017) (lf 13724904574675183108148)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (lf 63225878454323) (lf 119311441649815) (lf 3440927)) (node (lf 7969822190145161576584) (lf 1414162721943142426) (lf 6376087631) (lf 3490135)) (node (lf 2214846493) (lf 5436416009) (lf 1630361895557480490) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 16241279011) (lf 86321394720907) (lf 86321394720907)) (lf 90068884532266470469812234) (lf 50033618214931) (lf 206716307046488)) (node (node (lf 47832447000599) (lf 131957099724906) (lf 47832447000599) (lf 47832447000599)) (lf 8929043885775664726162) (lf 8120901705) (lf 3162419)) (node (lf 85232590957988797898440714) (lf 11658617006051033448476) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 88521357631641) (lf 129206375243915) (lf 16175177963) (lf 136349106503696))) (node (node (node (lf 647179) (lf 113262180548666) (lf 647179) (lf 647179)) (lf 12684992683) (lf 1089990970954121427) (lf 16376365244)) (node (lf 118208171548823) (lf 16443220149) (lf 12765570287955625001034) (lf 3375425)) (node (lf 6862900449933387776138) (lf 175925887369248) (lf 1612345848116068390) (lf 3309933)) (node (lf 434217) (lf 5436448781) (lf 1657386792527921200) (lf 136349643374616)))) (node (node (node (node (lf 319495) (lf 10603749406) (lf 319495) (lf 319495)) (lf 127004935774343) (lf 114363102478534) (lf 134706483716307)) (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 7583703085) (lf 14832803989) (lf 3211535)) (node (lf 10330573015638421454856) (lf 136901614297241) (lf 121510733455517) (lf 3457359)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 108807751488355205353373736) (lf 3506553))) (node (node (node (lf 1138699) (lf 13825761358) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 114912858316945) (lf 136905641320629)) (node (node (lf 86321931657363) (lf 131956025983066) (lf 86321931657363) (lf 86321931657363)) (lf 63225610002451) (lf 972895731106496662) (lf 3195173)) (node (lf 50029859676187) (lf 103916399648939) (lf 6376005665) (lf 3490139)) (node (lf 2214846481) (lf 58829174317131) (lf 129207851638955) (lf 10939924496))) (node (node (node (lf 112710479093899) (lf 102266795671606) (lf 112710479093899) (lf 112710479093899)) (lf 129205167022219) (lf 102158438002440724053245970) (lf 136904835801273)) (node (node (lf 30238650327047) (lf 136355548954736) (lf 30238650327047) (lf 30238650327047)) (lf 4094074931) (lf 136903762043093) (lf 3408183)) (node (lf 102814874558611) (lf 12685107373) (lf 133056343859362) (lf 3178857)) (node (lf 88521290514584) (lf 129207314768011) (lf 15906726061) (lf 10939990040))) (node (node (node (lf 647199) (lf 126456320278586) (lf 647199) (lf 647199)) (lf 15906250925) (lf 1089990970954113170) (lf 3129438)) (node (lf 100615985488019) (lf 30239992635415) (lf 121510733439179) (lf 3506497)) (node (lf 8043618171440365453450) (lf 680003) (lf 128108608413863) (lf 3441009)) (node (lf 1482915) (lf 15906480331) (lf 132507057856689) (lf 100066027552796))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119857237147676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 15906611405) (lf 132506990543024)) (node (node (lf 114910844690577) (lf 13825065027) (lf 114910844690577) (lf 114910844690577)) (lf 3288686631) (lf 7852466261) (lf 3260675)) (node (lf 118209782210711) (lf 12416639155) (lf 120960977617050) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 1736908) (lf 127558852591782) (lf 3391859))) (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 3288670247) (lf 1712209) (lf 134156727894194)) (node (node (lf 12013707411) (lf 136353267253326) (lf 12013707411) (lf 12013707411)) (lf 97318323159184) (lf 47834326425623) (lf 3424537)) (node (lf 101715094462601) (lf 1531963) (lf 14832738461) (lf 3162451)) (node (lf 10551960966121102983190) (lf 126457663250566) (lf 131957033582760) (lf 3359103))) (node (node (node (lf 10403029131) (lf 1335397) (lf 10403029131) (lf 10403029131)) (lf 3959791659) (lf 131955422757008) (lf 16443416757)) (node (node (lf 954862087250813074) (lf 16107044965) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602945179827) (lf 5973401673) (lf 3309863)) (node (lf 50029859659795) (lf 12550758555) (lf 1585318752055656528) (lf 3440993)) (node (lf 2214830097) (lf 99739700883462732043010058) (lf 1062978719843958954) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 12214640694) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 133605361361107) (lf 136904768684216)) (node (lf 84023517438318590189256710) (lf 12685058227) (lf 119311374647448) (lf 3359035)) (node (lf 102815008776339) (lf 1532087) (lf 958565) (lf 3391851)) (node (lf 352291) (lf 1053962173398212746) (lf 15906480301) (lf 117657945423896)))) (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (lf 3691307015) (lf 1695823) (lf 64329148555347)) (node (node (lf 936845490254913676) (lf 15435874371) (lf 936845490254913676) (lf 936845490254913676)) (lf 166029477363750) (lf 14832804051) (lf 3350935)) (node (lf 7896026205551489900690) (lf 12282388631) (lf 6241869909) (lf 3211591)) (node (lf 103914386186381) (lf 56630687899719) (lf 62129454243913) (lf 3309941))) (node (node (node (lf 891803995751907463) (lf 136350046027806) (lf 891803995751907463) (lf 891803995751907463)) (lf 11879653543) (lf 5436465169) (lf 2007157)) (node (node (lf 14161207443) (lf 128657222615126) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 12617996332616565440534) (lf 3391773)) (node (lf 7969714099905612644488) (lf 1414163272303001642) (lf 778319) (lf 3359063)) (node (lf 87971601793174) (lf 7047028807) (lf 1630362445917470794) (lf 3473791))) (node (node (node (lf 13624369291) (lf 15704809578) (lf 13624369291) (lf 13624369291)) (lf 7181131819) (lf 63228026200147) (lf 1693419988130267224)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 133603213598867) (lf 66526426882073) (lf 3440943)) (node (lf 50031738707987) (lf 4094124077) (lf 1859683) (lf 3162467)) (node (lf 2214797329) (lf 113813212455051) (lf 62129722712109) (lf 128652524994576))) (node (node (node (lf 647185) (lf 133053121708086) (lf 647185) (lf 647185)) (lf 7315267629) (lf 120410953375891) (lf 15906611389)) (node (lf 118207768879251) (lf 12416622741) (lf 51133398278171) (lf 3522875)) (node (lf 120409073901723) (lf 4094042145) (lf 57731273252903) (lf 3539307)) (node (lf 1400995) (lf 7315497035) (lf 62129722695729) (lf 128653061865496)))) (node (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (lf 88859811120682653817520134) (lf 12322848423588720623686) (lf 1666395641519816754)) (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 7583703081) (lf 16443449557) (lf 3547567)) (node (lf 1253401) (lf 136901614297269) (lf 6241755165) (lf 3342667)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 66528037642313) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 12483584058) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 7583965201) (lf 13724918087123332661300)) (node (node (lf 7748434236364146507923) (lf 14630559834) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225475784723) (lf 118211661586583) (lf 3490079)) (node (lf 7969822190145161560200) (lf 12685107379) (lf 6376087583) (lf 3211609)) (node (lf 2214846493) (lf 7047159881) (lf 130307900334283) (lf 85771570872336))) (node (node (node (lf 95117487743115) (lf 16241680498) (lf 95117487743115) (lf 95117487743115)) (lf 102815948431499) (lf 63227757748243) (lf 136905641238745)) (node (node (lf 30238650327059) (lf 133056611369066) (lf 30238650327059) (lf 30238650327059)) (lf 8929061900174174208146) (lf 5973286937) (lf 3277107)) (node (lf 87421711769747) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 88521357631633) (lf 129207314800843) (lf 132507057873101) (lf 85772107743256))) (node (node (node (lf 253959) (lf 117660227125306) (lf 253959) (lf 253959)) (lf 15906218155) (lf 981902380739747986) (lf 15839494332)) (node (lf 100615582834823) (lf 16443154581) (lf 12765570287955625000986) (lf 3408193)) (node (lf 8043492070650799079562) (lf 21475229728) (lf 1612345298024710182) (lf 3342701)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 1657386792527724592) (lf 86871887822876)))) (node (node (node (node (lf 581639) (lf 113260301500446) (lf 581639) (lf 581639)) (lf 127005875298439) (lf 114363102478534) (lf 134706483716275)) (node (node (lf 3422773267) (lf 126457662455886) (lf 3422773267) (lf 3422773267)) (lf 7583703081) (lf 16443416725) (lf 3162391)) (node (lf 84122774184073) (lf 136901614280857) (lf 14832853197) (lf 3490127)) (node (lf 1302559) (lf 118211393151111) (lf 136905372803303) (lf 3539321))) (node (node (node (lf 221195) (lf 14362001443) (lf 221195) (lf 221195)) (lf 15637881001) (lf 132505178595473) (lf 16443662549)) (node (node (lf 117108257235091) (lf 133055537627226) (lf 117108257235091) (lf 117108257235091)) (lf 63225878437907) (lf 118761685827734) (lf 3260709)) (node (lf 32437539397651) (lf 103916399648923) (lf 6241853521) (lf 3244381)) (node (lf 2214846481) (lf 58829979639883) (lf 129758144512202) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 837764100167843978) (lf 102158438020455122562727954) (lf 136905574121688)) (node (node (lf 47830836371463) (lf 136355683172466) (lf 47830836371463) (lf 47830836371463)) (lf 7852171315) (lf 119311441764505) (lf 3424567)) (node (lf 120407060603027) (lf 12685107357) (lf 133056612294818) (lf 3211625)) (node (lf 88521290514576) (lf 1053962173398221003) (lf 130307900154029) (lf 100065759117336))) (node (node (node (lf 9961593097067841011718) (lf 128655343566906) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 12684992653) (lf 1744981) (lf 3162371)) (node (lf 118208171532435) (lf 170427993702438) (lf 121510733439131) (lf 3522881)) (node (lf 8043618172539877081226) (lf 811075) (lf 127008828350631) (lf 3457393)) (node (lf 1417385) (lf 13758980237) (lf 132507057660081) (lf 102265050841116))))) (node (node (node (node (node (lf 1138823) (lf 10469810204) (lf 1138823) (lf 1138823)) (lf 3691323431) (lf 14832738445) (lf 132506722107568)) (node (node (lf 792721505079361672) (lf 14362001475) (lf 792721505079361672) (lf 792721505079361672)) (lf 401451) (lf 7852499029) (lf 3285391)) (node (lf 118209782145159) (lf 12416639143) (lf 120960977551514) (lf 3293509)) (node (lf 86322065875085) (lf 1630279) (lf 127008761233574) (lf 3424627))) (node (node (node (lf 11208417415) (lf 128653464518686) (lf 11208417415) (lf 11208417415)) (lf 7046766631) (lf 5436465229) (lf 134156727763122)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (lf 131953275011240) (lf 12617996333166656897094) (lf 3490073)) (node (lf 119307280507017) (lf 33539064487979) (lf 995415378645057692) (lf 3277139)) (node (lf 10805829787) (lf 126458200121478) (lf 136355080093864) (lf 3383707))) (node (node (node (lf 11476770955) (lf 15435874339) (lf 11476770955) (lf 11476770955)) (lf 7181017131) (lf 1728595) (lf 1117027414004367540)) (node (node (lf 954862087519248530) (lf 16241279077) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816485367955) (lf 8120901719) (lf 3162411)) (node (lf 32437673615371) (lf 846779546229620890) (lf 1585318752055656480) (lf 3490145)) (node (lf 2214830097) (lf 99740291179273090748661770) (lf 129207784521898) (lf 119856431841296))) (node (node (node (lf 918828892453707914) (lf 126456051843126) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 120410819158163) (lf 1121530463204868280)) (node (lf 84023517546404981246148614) (lf 12148170901) (lf 136354006204568) (lf 3391803)) (node (lf 120407194820755) (lf 1532063) (lf 1892455) (lf 3441003)) (node (lf 417827) (lf 1679437) (lf 1080994218401956012) (lf 119856968712216)))) (node (node (node (node (lf 1335435) (lf 133051376877596) (lf 1335435) (lf 1335435)) (lf 6912663591) (lf 44535523139655) (lf 64329148424243)) (node (node (lf 936845490254913672) (lf 15704342595) (lf 936845490254913672) (lf 936845490254913672)) (lf 1450033) (lf 16443416787) (lf 3449251)) (node (lf 7896026202252887867526) (lf 12282290327) (lf 6241869901) (lf 3342663)) (node (lf 121506572230797) (lf 56630687948871) (lf 62129454243881) (lf 3342709))) (node (node (node (lf 84122371432583) (lf 12214255651) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 7583965261) (lf 66528306159701)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 119311441748167) (lf 3359007)) (node (lf 7969822190145161576596) (lf 1414163272303001626) (lf 778271) (lf 3408215)) (node (lf 1318945) (lf 5973352521) (lf 1630362445917470762) (lf 3506559))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 7181000715) (lf 63227623530515) (lf 206716307144808)) (node (node (lf 30238650343447) (lf 133056342933606) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 8120901717) (lf 3457327)) (node (lf 50031738707979) (lf 4094124061) (lf 63229100089443) (lf 3260771)) (node (lf 270361) (lf 129207314784459) (lf 13429720636300764741676) (lf 131951059927056))) (node (node (node (lf 253963) (lf 136351656640566) (lf 253963) (lf 253963)) (lf 7315365933) (lf 133605092909203) (lf 16376496348)) (node (lf 87421443301511) (lf 16443187381) (lf 51133398212635) (lf 3277117)) (node (lf 120409073868947) (lf 21475328048) (lf 1612345848116297798) (lf 3178861)) (node (lf 1466531) (lf 6241787981) (lf 62129454063665) (lf 131951596797976)))) (node (node (node (node (lf 73735) (lf 100066161770526) (lf 73735) (lf 73735)) (lf 100616656707719) (lf 114912858300615) (lf 1666395641519685682)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 401425) (lf 14564368533) (lf 3383707)) (node (lf 48930482233367) (lf 101717107875993) (lf 12839352759550854397980) (lf 3359055)) (node (lf 8117414157133615939724) (lf 98530627489893313900199942) (lf 66528037642281) (lf 3449251))) (node (node (node (lf 92368641532038) (lf 548899) (lf 92368641532038) (lf 92368641532038)) (lf 11879653513) (lf 101553901283135817486237712) (lf 16712114419)) (node (node (lf 15944596496403) (lf 126458467762266) (lf 15944596496403) (lf 15944596496403)) (lf 32439284424723) (lf 118761685926086) (lf 3522847)) (node (lf 1269787) (lf 12685107371) (lf 6376054863) (lf 3359067)) (node (lf 2214846489) (lf 1663051) (lf 130307900334251) (lf 86871082516496))) (node (node (node (lf 112709673787531) (lf 16643981347) (lf 112709673787531) (lf 112709673787531)) (lf 129205167038635) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 47830836371475) (lf 136355146301546) (lf 47830836371475) (lf 47830836371475)) (lf 8929061901273685835922) (lf 8120901657) (lf 3309875)) (node (lf 87421711769739) (lf 12685107381) (lf 133606435250403) (lf 3457383)) (node (lf 88521357598865) (lf 120410416439435) (lf 132507057873069) (lf 86871619387416))) (node (node (node (lf 5301854215) (lf 119859250413626) (lf 5301854215) (lf 5301854215)) (lf 12685025453) (lf 1089988771796639890) (lf 134156258083004)) (node (lf 118207768879239) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3440961)) (node (lf 8043618172539944263826) (lf 581699) (lf 128108608643271) (lf 3285391)) (node (lf 1384611) (lf 14027432139) (lf 1657386792259289136) (lf 10469269532)))) (node (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (lf 819747502366670982) (lf 13960339658) (lf 134706483585203)) (node (node (lf 5570256915) (lf 128656685744206) (lf 5570256915) (lf 5570256915)) (lf 7583703057) (lf 9003002018649834406036) (lf 3211543)) (node (lf 119307280507029) (lf 136901614182553) (lf 121510733389981) (lf 3178833)) (node (lf 2214846491) (lf 127007486173319) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 352267) (lf 14362632278) (lf 352267) (lf 352267)) (lf 15637749897) (lf 132505178579089) (lf 16443662517)) (node (node (lf 99516339658901) (lf 136354072559706) (lf 99516339658901) (lf 99516339658901)) (lf 92487031301390908245950482) (lf 118211594469526) (lf 3309861)) (node (lf 50029725442067) (lf 103916399583387) (lf 6241853473) (lf 3293533)) (node (lf 270367) (lf 50033081278475) (lf 129758144512170) (lf 102264245534736))) (node (node (node (lf 112710479126669) (lf 113261912113206) (lf 112710479126669) (lf 112710479126669)) (lf 1053944578930204834) (lf 120410953392339) (lf 136905574121656)) (node (lf 47832447049751) (lf 4094074901) (lf 136903762043033) (lf 3473719)) (node (lf 102814874558603) (lf 12685058205) (lf 827491) (lf 3309929)) (node (lf 88521290481808) (lf 981897982156300426) (lf 16175177933) (lf 102264782405656))) (node (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 5973385299) (lf 3187075)) (node (lf 118209782145171) (lf 170427993702422) (lf 121510733373595) (lf 3547567)) (node (lf 1286173) (lf 630857) (lf 127558852821190) (lf 3482023)) (node (lf 1482921) (lf 14832771277) (lf 132506789224625) (lf 10469531676))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 6912548903) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 936836693155217544) (lf 14630469699) (lf 936836693155217544) (lf 936836693155217544)) (lf 401447) (lf 6241820693) (lf 3293443)) (node (lf 6715326495144419672198) (lf 12416639127) (lf 120410617757850) (lf 3342661)) (node (lf 103914386186389) (lf 47834058006599) (lf 1908841) (lf 3539315))) (node (node (node (lf 13355901063) (lf 131951999451166) (lf 13355901063) (lf 13355901063)) (lf 3288670217) (lf 5436465225) (lf 1099011914909499570)) (node (node (lf 10403111059) (lf 14362124374) (lf 10403111059) (lf 10403111059)) (lf 131953275011216) (lf 12617996333166656897046) (lf 3522841)) (node (lf 119307280490633) (lf 33539064487963) (lf 778331) (lf 3293523)) (node (lf 10805829783) (lf 5436416071) (lf 136355549880488) (lf 3408255))) (node (node (node (lf 13624254603) (lf 15436374118) (lf 13624254603) (lf 13624254603)) (lf 58827831877675) (lf 50033618231379) (lf 2039929)) (node (node (lf 1237015) (lf 16643981413) (lf 1237015) (lf 1237015)) (lf 133603213615283) (lf 5973401625) (lf 3309867)) (node (lf 50029859659787) (lf 1548349) (lf 1585318752055590944) (lf 3514795)) (node (lf 270365) (lf 120410416455883) (lf 1941613) (lf 9664503824))) (node (node (node (lf 2080514059) (lf 128655075131446) (lf 2080514059) (lf 2080514059)) (lf 7315234859) (lf 133604958691475) (lf 16443613405)) (node (lf 87421443301523) (lf 16443154611) (lf 1794139) (lf 3473723)) (node (lf 102815008776331) (lf 1499295) (lf 57731273482311) (lf 3457387)) (node (lf 811043) (lf 5436448843) (lf 1974385) (lf 10201374744)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 6912532487) (lf 5436465227) (lf 63228563054643)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 401453) (lf 14295916693) (lf 3482023)) (node (lf 7896026205551489900678) (lf 828762948696850582) (lf 6241869853) (lf 3162443)) (node (lf 6936696433977169445004) (lf 47834057990151) (lf 66527500755017) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 12215148598) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 7583965257) (lf 66528306159669)) (node (node (lf 14161240211) (lf 133055269191766) (lf 14161240211) (lf 14161240211)) (lf 63225610018867) (lf 119311441748119) (lf 3408159)) (node (lf 7969822186296669536392) (lf 1414163272302936090) (lf 6376087639) (lf 3424599)) (node (lf 18144022470681) (lf 7047094345) (lf 1630362445917274154) (lf 3539327))) (node (node (node (lf 909820593553113227) (lf 16107462768) (lf 909820593553113227) (lf 909820593553113227)) (lf 58827831861259) (lf 63228026216531) (lf 206716307144792)) (node (node (lf 47830836387863) (lf 136354877866086) (lf 47830836387863) (lf 47830836387863)) (lf 8929061901273753084066) (lf 5973385241) (lf 3522863)) (node (lf 85231410240267290920763402) (lf 4094074909) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 270353) (lf 120410282221707) (lf 13429734148748914294828) (lf 133050571571216))) (node (node (node (lf 5301854219) (lf 12482797626) (lf 5301854219) (lf 5301854219)) (lf 11879686315) (lf 133605361344659) (lf 16376496316)) (node (lf 100615985504407) (lf 12685058197) (lf 50033349713947) (lf 3350935)) (node (lf 120409073868939) (lf 21475328032) (lf 1612345848116297766) (lf 3244397)) (node (lf 1859747) (lf 7315529805) (lf 1657386792527921232) (lf 133051108442136)))) (node (node (node (node (lf 188423) (lf 102265185058846) (lf 188423) (lf 188423)) (lf 127005875314855) (lf 114363102478534) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 119860592590926) (lf 3422740499) (lf 3422740499)) (lf 925745) (lf 16443482325) (lf 3162383)) (node (lf 10330573015638421454868) (lf 136901614297257) (lf 14832853205) (lf 3408207)) (node (lf 8117414155484147122316) (lf 98531217785703672605851654) (lf 108807456308923179341512744) (lf 3473785))) (node (node (node (lf 92369178402950) (lf 13825064995) (lf 92369178402950) (lf 92369178402950)) (lf 15637815465) (lf 132505178595533) (lf 136905641320661)) (node (node (lf 46731190542357) (lf 128657491050586) (lf 46731190542357) (lf 46731190542357)) (lf 63225878470707) (lf 118761685926038) (lf 3178789)) (node (lf 32437673631771) (lf 12685107355) (lf 6376054815) (lf 3391835)) (node (lf 2214846489) (lf 50033081294923) (lf 130307900137643) (lf 9663963152))) (node (node (node (lf 95118293049483) (lf 16644333688) (lf 95118293049483) (lf 95118293049483)) (lf 129204227498123) (lf 102157552558725185994768402) (lf 136905641107641)) (node (node (lf 47832446984211) (lf 133057014022256) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 120407194837147) (lf 103916399599773) (lf 128658297348258) (lf 3539303)) (node (lf 88521223381137) (lf 129206509461643) (lf 15906726093) (lf 10200834072))) (node (node (node (lf 647175) (lf 12483076154) (lf 647175) (lf 647175)) (lf 11879686285) (lf 1089990970819895442) (lf 134156258083004)) (node (lf 118209782161559) (lf 1499191) (lf 12765570287405265141786) (lf 3473729)) (node (lf 8043618172539944263818) (lf 614467) (lf 128108608643239) (lf 3375473)) (node (lf 1417379) (lf 14832738507) (lf 132507057856721) (lf 10940022812)))) (node (node (node (node (lf 4764917767) (lf 119857371365406) (lf 4764917767) (lf 4764917767)) (lf 1035920284480454790) (lf 13960339654) (lf 133605898215603)) (node (node (lf 5570453523) (lf 131955220676686) (lf 5570453523) (lf 5570453523)) (lf 132503030833297) (lf 1761367) (lf 3277079)) (node (lf 101715631349911) (lf 833265998702641304) (lf 14832853149) (lf 3211601)) (node (lf 2214846487) (lf 127008023044231) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 614411) (lf 14630469667) (lf 614411) (lf 614411)) (lf 8560118009301034123400) (lf 131955422773452) (lf 16712114389)) (node (node (lf 117108525703317) (lf 15435874405) (lf 117108525703317) (lf 117108525703317)) (lf 92487031319405306755432466) (lf 1777753) (lf 3326245)) (node (lf 50031738724379) (lf 12550824107) (lf 6241787937) (lf 3318163)) (node (lf 2214830105) (lf 58829174300683) (lf 1062978719843958954) (lf 9664225296))) (node (node (node (lf 112711552868493) (lf 117659958689846) (lf 112711552868493) (lf 112711552868493)) (lf 1053936882281627786) (lf 133605092925651) (lf 136905573990584)) (node (lf 47832446984199) (lf 7852236853) (lf 136903762026649) (lf 3506487)) (node (lf 120407060603019) (lf 12684992669) (lf 860261) (lf 3342697)) (node (lf 1335331) (lf 1053955576194228362) (lf 16175177901) (lf 10201096216))) (node (node (node (lf 5436088337) (lf 133053390143546) (lf 5436088337) (lf 5436088337)) (lf 15906218125) (lf 6241820755) (lf 3195139)) (node (lf 100615985488007) (lf 170427993604118) (lf 120410684874907) (lf 3178821)) (node (lf 51131384569877) (lf 11953940565911115726914) (lf 127558852821158) (lf 3506545)) (node (lf 1482925) (lf 15906513101) (lf 132506990739664) (lf 113260167282716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a46ec5610b99 0x238621488df8a56 0x1f22471c4230839 0x1e943a848e580d2) (w 0x1ab63d286ac91cf 0x23ae0d188e98de2 0x23b63a987950d95 0x1bc2477c4d50fd1)) (q (w 0x13543f648f18f4a 0x5240d148f391b2 0x220429381bd11eb 0x107247bc8bd1056) (w 0x1a4c37d48f98872 0x233a47dc3730df7 0x1e543c948ef91de 0x193447fc6f511fb))) (q (q (w 0x1e543bc490186e6 0x15542be49038f26 0x241e3d286c8920b 0x1e4e3c987950e85) (w 0x14b42a449098a92 0x1624325490b837a 0x243e3568740921b 0x244634a87a30cf1)) (q (w 0x1e8a489c7a50f21 0x19e43a089158f4a 0x1e4248cc549122f 0x1e94371491b91ce) (w 0x1c1439f86bc8dc7 0x1d5248ec37f03e6 0x24862b9891f8d1e 0x19e448ac9150f21)))) (q (q (q (w 0x1932486c90d1247 0x23c436449258f22 0x244c36b46c986e6 0x249e1e985009227) (w 0x169a494c4b30841 0xfd41c1492b8462 0x107a497c41f125b 0x1e943bb493187ea)) (q (w 0x24d621c83829267 0x1ad249bc3cb0705 0x9042de49398d26 0x1c0c3c7876e9277) (w 0xa2a2e6c37f0b9a 0x108c20f493d841a 0x250614b8372927f 0x250e45c850f1015))) (q (q (w 0x1eba4a2c7ad0cf1 0x1ad635a86790d26 0x202a364c6c90515 0xe1420f4947869a) (w 0x252e49a84169293 0x22924a6c0f50975 0x10824a7c5270a52 0xf54210492f925e)) (q (w 0x149c296881e92a3 0x2556378837292a7 0x255e0f682cb0021 0x256645283991169) (w 0x1adc368c79d0da1 0x1d424adc1f3057a 0x10dc1c147519266 0xb324aec3a31267))))) (q (q (q (q (w 0x9cc337495f85c2 0x1b8c378496184e2 0x25961b7832b12c7 0x24b24b3c5d10bfd) (w 0x137433149698912 0x25b631a862492d7 0x424b7c5d10b75 0xc540944971907a)) (q (w 0x25d63a3874492e7 0xdc42a389778df2 0x1c663be871892f3 0x1b6a38dc7470e35) (w 0x243c2a3468d8d1a 0x25ee297881e8db7 0x1d0439ac7a50e69 0x25fe34886e892fb))) (q (q (w 0x1abc372c7a10dc9 0x25fe4bf87389303 0x42420c8410021 0x54c0aa88339066) (w 0x26161cc84169307 0x14123d4c7a90cf1 0xe0a4c3c51b078e 0x25dc1b8498989b6)) (q (w 0x1b3634786cc9317 0x5d60bb800b02e9 0xbfa0bbc7a50dad 0x23fc327498d9226) (w 0x26460bb86f0931f 0x1a4436f499385fe 0x1cba4cac6b305fe 0x265e358872f8f2a)))) (q (q (q (w 0x1e9439549998952 0x266e34686b08e57 0x424cec0a70221 0x1a4c367482f905e) (w 0x267e28d83828d9f 0x268642f84c510d9 0x1aca4d1c72b0e81 0x1d142a346b38d22)) (q (w 0x1a1436946918d22 0x802342c6bb057e 0x1bfc1bf46d3907a 0x7cc34586be907b) (w 0x1afe31a865e8d17 0x12da4d2c52910e5 0x18d431149a788d6 0x26ae2aa85bc9353))) (q (q (w 0x1d0438ac7a50e29 0x26be3d08736935b 0x196a4d8c399083d 0x166c45449b38c6a) (w 0x177430149b5915a 0x25ee4bd881c936f 0x25ec29b85331149 0x26e61ea850092f7)) (q (w 0x19e41b888f10f45 0x21e41a688068f47 0x20341a6887e91e3 0x20e641c80109377) (w 0x26f6294852d1039 0x20a44dfc54d1049 0x204a4e1c52d1383 0xd7c0cb49c58a5a)))))) (q (q (q (q (q (w 0x118425b49c78a46 0x7a410f49c989b6 0x272e2d28600843f 0x110a3d6c7470f59) (w 0x273620f842107ea 0x156a4e7c68f0ef5 0x17024e8c04b0b82 0x110a4e9c27104fa)) (q (w 0x1e943b044438702 0x27561ce841e8ec3 0x1e124ebc29506e5 0x11404247858f2a) (w 0x1e063d2878093b3 0xc823d2c39b083d 0xa8a4edc1fb03fe 0x258c19649dd8466))) (q (q (w 0x1e7433d49df86de 0x7cc00186b713c3 0x2796122824d13c7 0x193a4f3c5870c99) (w 0x135432749e98c5a 0x1e0e3d0878293d7 0xa4f6c28d0c05 0xbf233dc67d0cf6)) (q (w 0x1e4415586950dae 0x1a56013841e8cfb 0x1b5e17f89130ca1 0xcba4f7c3a50841) (w 0x27c61b7896392c6 0x22824f9c24b1101 0x14ac42e49f58a56 0x149c295889693ef)))) (q (q (q (w 0x27ee10682fe93f3 0x15ca349c6930dd5 0x7bc2ac46eb841a 0x27f634786dc8ab3) (w 0x17124ffc3d70841 0x1082500c0490096 0x14a444a4a0387a6 0x14ac4a783d3140b)) (q (w 0x28262e885bc940f 0x1bda505c62b0c25 0x14b440d468f8d1e 0x254c1e98a0d8a56) (w 0x2846315866c941f 0x1dea4efc34d13bd 0xd1c338468f8d1e 0x19b250ac62b1427))) (q (q (w 0xadc4ef4a178ba2 0x286e29687d49433 0x185a50ec52d1029 0x19243084a1f856e) (w 0x267e28b899e9443 0x14ac5024a238a02 0x27164e28010940b 0xbf2512c4930c89)) (q (w 0x2842513c36f1322 0x19c2514c6110b8e 0x5b42814a2b8c56 0x28be2968824945b) (w 0x1b9c3b3c77d0ecd 0x19cc178866c9463 0xbec4fe87549467 0xadc19647558ae6))))) (q (q (q (q (w 0x28d612585ae93fb 0x28de2d78a31065d 0x1b643b1c7a10ec5 0x14ac41c46d98b62) (w 0xcbc51885ac9473 0x28ee24684749463 0x16c251ec5fb0bc9 0x171c3394a3f8a9a)) (q (w 0xcaa521c3471483 0x83417d4a458d26 0x29262938874948f 0x22da525c5271169) (w 0x125c3394a4d8a4e 0x2946295889a949f 0x1bfc391c79d0e45 0x2956315864e94a7))) (q (q (w 0x141a387c79d0e1d 0x18fc3384a5787a6 0xa5c14a87cc94b3 0x29762c3865a94b7) (w 0x15c23a9c7950ea5 0x1082476c28b11da 0x26343264a5f8732 0x9401484bc931b)) (q (w 0x298e248838294c3 0x299e1fe8a65896e 0x16924b4c9690975 0x29a62ff8603046e) (w 0x12f2535c4930705 0x12442814a6d8736 0x122c1c14a6f8706 0x29ce265864e94e3)))) (q (q (q (w 0xa9e15481fb054d 0x14141fe8a7114cd 0x29d651485aa8553 0xc7a53bc04b0839) (w 0x8ec2d14a7985c2 0x15c253dc65b0cbe 0x141a3a8c5f50ea2 0x1d9c2d74a7d87b2)) (q (w 0x1f663ec801094ff 0xdfc00189e10dfd 0xab415a89e28dff 0x7d60fa801093c3) (w 0x1972540c54b0c45 0xa343034a838b0e 0x2a1e1a38672950b 0x1402544c4930cd9))) (q (q (w 0x4fc4004a8b8912 0x262c2a24a8d914a 0x2a462198548951f 0x1dfa549c04b0841) (w 0x11a425b477f8e8e 0x146c1e68504952b 0x25364c4894c952f 0x140c54cc4970c41)) (q (w 0xf4c20b4a9b88c6 0x196c11d865e953b 0xbf44c88372953f 0x2a8e03487ba9543) (w 0x222342c68503e5 0x1512552c3fd080a 0x140a553c1a3121e 0x68a554c50707ee))))))) (q (q (q (q (q (q (w 0x1aba555c537019e 0x24543274aad8f42 0x245c2a249158cf2 0x2ac64d787a6955f) (w 0x1bfa559c67909e2 0x188255ac3b7077a 0x12c1ef4ab78aaa 0xdba55cc5030a02)) (q (w 0x12c424e498f931e 0x18ac32544b18966 0x8c01b4abb8b0e 0x181255fc239157b) (w 0x2ab439b4ac18b36 0x114422386fe8e6f 0x1eae3d5867888a3 0x161c302477d8efa))) (q (q (w 0x2ab61b98651051a 0x2b0e1dd813909e9 0x68a562c90f0a91 0x24243284ac7826e) (w 0x2662484c58909aa 0x2b2655580cf098e 0x2b2e1c1845d07b9 0x1072566c3990979)) (q (w 0x25f42a24acf876a 0x1bbc3894ad189e6 0xf1600183c50d12 0xf24569c5d70b75) (w 0x1d163bf874495ab 0x1dfe2a489ad0825 0x68a4d6c99b05f9 0x10a42f74ac5958a)))) (q (q (q (w 0x3744cc81a295af 0x85c2ce857e9333 0x2b6e213854895b3 0x1cc256ec22b043d) (w 0x23d23d6c6790f5a 0x1e9c33c4adf8d6a 0x1c1e383837e8f4f 0x68a570c30b096d)) (q (w 0x17dc32d46b58d6a 0x1cc63a3873095c7 0x1eba572c25912ad 0x19e41988ae78d26) (w 0x1b8637e86e095d3 0x2bae33c82fd0f5e 0x2bb625a8027096d 0x1982577c1cd155d))) (q (q (w 0x245c2a146618632 0x2bce18c865e95e3 0x12d257ac6e10601 0x198a57bcaed0746) (w 0x10a42f94af9862e 0x1dee3be877a95f7 0x12923bec0dd0345 0x1cfc3c54afd8f5a)) (q (w 0x2bfe1bf86310e0a 0x129a580c5890ad9 0x198a581c7430e5e 0x2c162cf857f045a) (w 0x15fa583c3030c45 0x2c2e2cf8b09842e 0x2c3631c82c30c45 0x2bc2381c70306fd))))) (q (q (q (q (w 0xa41d04af18852 0x1612587c57d0afe 0x24ac2c24b11873a 0x166c32d492b8afa) (w 0x2c561eb841c9627 0x170258bc6350cd9 0x107258cc241076a 0x5241984b1b8792)) (q (w 0x2c7e11885a2963b 0x2c8631c82c30c49 0x138a20dc3850835 0x52427a4b238632) (w 0x12f407b84e4964b 0x1c141bf4b27896a 0x248e49186508e0b 0x192a594c26b0b99))) (q (q (w 0x10dc20e4b2b8f26 0x8942cc4b2d8792 0xdfa597c56d0ae6 0x137c32f4a5394a6) (w 0x1ce63a387389663 0x19e2599c16f0a0d 0x161c2b64ae795ce 0x2cde06e82fc966b)) (q (w 0x127259cc063032d 0x2b9c196449d817e 0x2cee28b866c95cf 0x16f42dd804d07b9) (w 0x19e455884f2967b 0x2cfe1c688e09563 0x17fa5a0c3990969 0x7bc2ab4b438b36)))) (q (q (q (w 0xb4e0f682d28aaf 0x156a10ec1e90439 0x7b4168455b83de 0x96e0f5825a85a3) (w 0x97a12ec1eb04b9 0x7b416a425f83d6 0xb3e0f682ce85ab 0x982166c1ed0599)) (q (w 0x7b44af426183d6 0x165e2af859692bf 0xf0a318c5630c61 0x78c12843c386ee) (w 0x16662af859884a3 0xafa319c5630c65 0x79415e42bf83ca 0x173e2b085ce857b))) (q (q (w 0x115a22dc37908b5 0xde422c445786f2 0x84e0f0821288b3 0xe521cbc375072d) (w 0x79c2a8439586ea 0x153e0f3854e8aa3 0x27222a9c1e70aa5 0x1844e349c981d6)) (q (w 0x23d629988f480c3 0xf124adc1e512b5 0x7bc4e843c586ee 0x27460f189e4938f) (w 0x1dfa4f2c3771569 0x14b4564477f8a56 0x11461bc8450956b 0x2b42562c52d1589)))))) (q (q (q (q (q (w 0x1a1c0014ac98a4e 0x1a2634480028d0f 0xa33fc67f0005 0x1a0c00146818d02) (w 0x1a0e35b81f28007 0x7ca35bc6b903e5 0x1af40f946b98d76 0xdfe380837e83e7)) (q (w 0x1aaa33cc7af0cf1 0x1e5435146ab8f42 0x1a963a386a48d47 0x1d2a353c6fd0d4d) (w 0x1e7438446bb8f3a 0x1a5e3ce86968d7b 0x1b0234dc79d0d35 0x1e7436246c18f3a))) (q (q (w 0x19fe3cf867e8d8b 0xdfa35bc79f0d6d 0x1e3c340437f8f3e 0x1bf63c787028d03) (w 0xa380c7750e99 0x1dd435c40038eea 0x1a8639f86a08d73 0x1cf2381c73f0e4d)) (q (w 0x1cfc34347098e7e 0x1c1639f87048d0f 0x42344c6ef0d11 0x7e400841e983d2) (w 0x7be0f7801083f3 0x420efc1df0021 0x7b400841eb83d6 0x7de0fb801083db)))) (q (q (q (w 0x42377c8430021 0x211c00847279026 0x1cfe42980108e7b 0x423a3c84f0021) (w 0x215c008474b8fee 0x1dd642580108e9b 0x802008c7b90021 0x3410040098012)) (q (w 0x3e0078200801b 0x153a100c37b0aa1 0xdec2a9454f86f6 0x8062ae82008aa3) (w 0x15422a7c55d0a9d 0xffc51e45518aba 0x1df629b877c8aa7 0x2ad23c7c049138d))) (q (q (w 0x86c1664795836e 0x87e010821e8f3b 0x1e7e006800903d9 0xdba3d0c3f70839) (w 0x2c431147af869a 0x100c30147b988e6 0x204e2ee8a688fef 0x107a421c9110de1)) (q (w 0x4dc1964847895a 0x1b8417e484b869a 0x214e2458a98909f 0x215e311848d0c51) (w 0x17924e3c575083d 0x2c4a51ec67104fa 0xe1c37f4a998c6e 0x117c5a0438f871e))))) (q (q (q (q (w 0x2b464218372956b 0x18a25a2c0ab08e5 0x1a243a74b478a96 0x2d2e114868a9693) (w 0x23fe1b988ff0ca1 0x180c2ff828d0b0e 0x2d3e2228624969b 0x31c0d54b518556)) (q (w 0xaac2228b4696a7 0x2a061558a80968f 0xa8a5aac3f90ce5 0x180c339859d04ea) (w 0x12f2151c5dd0bfe 0x11544f24b57873e 0x2d6e37d836e96b3 0x107a5aec84306dd))) (q (q (w 0x10741f08005074a 0x2d86246867096bf 0x19c25b1c3470f45 0x3442534b6586b6) (w 0x2da6315861096cf 0x165a5b5c5d11679 0x2d722cbc6b70eb6 0x1c341cb475b869a)) (q (w 0x28f43364b6d8d12 0x14125b7c63f147b 0x18fc3364b71826a 0x2dd622284b696e7) (w 0x2dde1b9868f0be9 0x19125bcc2f10ce5 0x2840614b7b85e2 0x19ca5bec199032a)))) (q (q (q (w 0x16ea5bdc66d16f6 0x108c2ff4b7f87ee 0x16ac13385ce9703 0x2e0e0e38a8e84cf) (w 0x2aca529ca5308b1 0x80c2bf4ab38776 0x2e1e07884b6970b 0x2e2629085230705)) (q (w 0x4d40d54b8b8ce6 0x2e3e2a58616971b 0x2e4631d845f0939 0x2a225c9c68b0ee5) (w 0x2e565bd8a898922 0x11da5cbc1cd06dd 0x2e6625d84b50156 0x12ea5cdc0f70975))) (q (q (w 0x3c40d54b9d81e2 0x2e862aa85ba973f 0x160a5d1c45f0c41 0x18ec5d14ba5842e) (w 0xb0c31e86229747 0xfb41f48412974f 0xfc00b86889753 0x116c3948bab8826)) (q (w 0x1ca625284a90132 0x14525d6c3d90a09 0x188239dc6fd0e76 0x27c22b4baf888a) (w 0x16ea04fc6130c22 0x21a5d8c5d3079a 0x4145ab4bb387f6 0x17d41f98b2896af)))))))) (q (q (q (q (q (q (q (w 0x17fa5dac5890bde 0x25dc2a24bb78cce 0x2d6c3a44bb986de 0x2ef6138825a9777) (w 0x19ca5dfc033047d 0x2c0c2a24bc1866e 0x2e0e1a68b829607 0x15545d083f71679)) (q (w 0x2f161cf84ba9787 0x188a36dc6db0345 0x2ca5e3c63d058e 0x2bc23a4bc98172) (w 0xe342524bcb8a0a 0x2f3e0638b74979b 0x14125e8c5dd16f5 0x11d400580af07be))) (q (q (w 0x28541b74bd39572 0x14641c14bd5922a 0x2eec2a34bd78a3a 0x2f6e0808bc497b3) (w 0x151a5eec1010975 0x9ec0454917922e 0x2f7e014821c84f7 0x29d25f0c5dd0cd9)) (q (w 0x140c2828445076a 0x15fc5ef857c94eb 0x2c14331830517bf 0x174c2dd43058afe) (w 0x2f9626c838297c7 0xe0a5f3c1051789 0x33c5624be989be 0x2fb61fe838297d7)))) (q (q (q (w 0x2f2c2804bef8922 0x17644e986729797 0x2fce2eb838297e3 0xc125fac15b0a05) (w 0xc4c32e4bf78b36 0xf345694bf98c82 0x2fee1aa867095a7 0x1e143084bfd8c82)) (q (w 0x11145c34bff8f52 0x300e1af86729803 0x8cc3314c058bb2 0x1744603c5a10c02) (w 0x302e01981309813 0x108c3484c0d863a 0x112e2258b588d23 0x18125acc1ad010d))) (q (q (w 0x1e0c3d34c0f8846 0x2f362278bcc9823 0x2c145ef47ad8f5a 0x305623786289827) (w 0x19c260bc99f162d 0x3340d14c1984fa 0x100c1fc85009837 0x307e28d8b16983b)) (q (w 0x30862348c1d17c9 0x308e31c82c70c49 0x307e5f28c21183d 0x19ba610c05b0109) (w 0x177458b4c258bbe 0x309e231899f0706 0x1a1a3dcc7b90c41 0xed420d4c29812a))))) (q (q (q (q (w 0x30ae1cc892e8837 0x168a616c3d30839 0xe642be4c2f846e 0x30ce24489269863) (w 0x2f2a61ac4ad125d 0xf241c14c37878e 0x30ee139825a9873 0x29ea61ec2231239)) (q (w 0x12341c14c3f8c7e 0x185c16d86329883 0xa7c3014c438c22 0x125c2468926988b) (w 0x2d9e2638b66988f 0x304e33183191825 0x30da5b7cb6f0705 0x25242b64c378702))) (q (q (w 0x267c5b983829893 0x312e5eb850496e7 0x129c252801f072d 0x174454484e0989b) (w 0x30ce2488c32989f 0x2ca5f1c3c917c5 0x1e4c2a240bb8176 0xa6414d868a8f27)) (q (w 0x1644104856e98a3 0x183630682fc98a7 0x12da62ac3f714c5 0x188262bc46d01fa) (w 0xf2447c4c598c6e 0x26141fc85fe98b7 0x107262ec4370b36 0xf2420b4c5f87f2)))) (q (q (q (w 0x12da631c43718c3 0x26c33d4c6588da 0x2a241c14c678d06 0x23ec3a44c698ba2) (w 0x31b6119860498d7 0xe042704c6f8cba 0x31ce06e88f498e3 0x189263ac2e30599)) (q (w 0x10ec20f4a5594aa 0x31e61fb8a7098ef 0x19c4313833b0a05 0x185a63dc63b08c6) (w 0x1c143c54c7d8556 0x32063a2854898ff 0x140a641c39d0841 0x93c2d84c8588ca))) (q (q (w 0x2c4610d8b10990f 0x160a5fac46f17e9 0x11da644c21b073a 0xe644ff4c8b8912) (w 0x12ec0558b40991b 0x8ac2c14c8f8732 0x12342498b409923 0x2bc0538acc9927)) (q (w 0xc26184865e992b 0x1852595cb2b0a91 0xe045e84c978c56 0x167c18e866297a3) (w 0x326e1a6832e9933 0x310a64ec4231231 0xffc1c14c7f98fe 0x167c18b865c993f)))))) (q (q (q (q (q (w 0x19442f683729943 0x25d447e86f10a92 0x328e4a287a91222 0x129a652c7450be9) (w 0x26245ce4ca7889e 0x32a637082fa973b 0x1292655c1530355 0x25fc1974cad889e)) (q (w 0x32be320865e92ff 0x196a658c4030cdd 0x19b2659c66d17de 0x18f43374cb58ca6) (w 0x32e6349832e996f 0x17fa65dc6e105fd 0xe0a65ec3830806 0x32d42ff4cbf8f42))) (q (q (w 0x4fc2794cb58bba 0x330e2aa892a9983 0x331601280ab03d1 0x1fe2663c39b0975) (w 0x2eea664c50f06b6 0x54c4174ccb869a 0x135407887da999b 0x1712667c86d1342)) (q (w 0x10e41f04cd18aaa 0x13fc2104cd38842 0x24ba66aca6d0736 0x336625d8cd78912) (w 0x333266dca6d0736 0x1e442e4ccd82aa 0x337e03c881499bb 0x2ee2670c43b0839)))) (q (q (q (w 0x5143444bb989aa 0xa443414ce38282 0xfbc2e74ce5851e 0x2e0e2878b8299cf) (w 0x2962674c34906dd 0x10f44db4a598a42 0xa3c14881f2936f 0x2afc11e866299d7)) (q (w 0x344174abf957a 0x1882676c009001e 0x1554677c4930912 0x33ce244847299e3) (w 0x242a67ac3ff0b81 0xfc1e24cf79346 0x1414057850099f3 0x33f61ae867099f7))) (q (q (w 0xf825a2c4891689 0xfe41ee4cff87ea 0x5640c94d018b7a 0x8d455e4d0386b6) (w 0x23fa55ec0870116 0x15c247fc2970b12 0x162448dc6511236 0x65405081989a0b)) (q (w 0x9d413c86728143 0x20bc4ab8c149a0f 0xb1c31c86229a13 0x3436035885c9a17) (w 0xe0a687c2750c05 0x8343aa4d11930e 0x5c405384bd070a 0x28341ea89bd02fa))))) (q (q (q (q (w 0x28bc2a6895309fe 0x344e15b8323141e 0x16ac49785c71511 0x31c17e86dd0ece) (w 0x56c4e2839b14da 0xed415b8d130fe6 0x254c50684ff07aa 0x28bc2a6852d137a)) (q (w 0x1b844fd4d13941e 0x171c2d5876b1a2b 0x271453680c7172a 0x15346898817145a) (w 0x13f41ea83b50c12 0x2f945078a2f09fe 0x26f44a98a0d078e 0x31c42744fd8a5a))) (q (q (w 0x27144f58a6d0f36 0x188415580ad0c56 0x155c27e88290c52 0x13fc1ea8a0f0aca) (w 0x262450d8be51056 0x26f44a98a0d078e 0x19f431244fd8a5a 0x156c2c384930ca2)) (q (w 0x29842c28583125e 0x32541cc80c7138a 0x20ac27e8823159a 0xf1c1ea84ff17ca) (w 0x254c50689bd141e 0x26f227ec4bf0a5a 0x184233eca0d14be 0x1fca3c3c7871422)))) (q (q (q (w 0xd1c197484f838a 0x1e1e3c386730d26 0xe0c50dc45d1445 0x344e05389c494c3) (w 0x2da220cc39b0831 0xd1c3b286710f0a 0x171c1258a310b5a 0x13ec0b78409102e)) (q (w 0x140a3b2c445026a 0x4144e24b69933e 0x287468bc9bd01fa 0x26f425a84bd09fa) (w 0x3466506895307aa 0x27141c183ff1629 0x28342dd89bd0736 0x11742ac8421141e))) (q (q (w 0x283c511846b08d2 0x283e4a98a0d137a 0x1e1a68dc4211419 0x4d4222876507fe) (w 0x5bc40b824b0086 0x270c4148a2f0a0a 0x27142b28a0f08d2 0xe0c4cf846b0736)) (q (w 0x26f422e8a0d1a36 0xf1c1c1476592a6 0x26f422e87650f0f 0x12da3b2c953141a) (w 0x346427e839b1a26 0x26f44dc85010a06 0x28c227ec953141a 0x92c3f985c7069a))))))) (q (q (q (q (q (q (w 0x12dc40b815b1512 0x345c1b189c51386 0xe0c50e839b1746 0xf5427e81351a32) (w 0x288c4cf8b69078e 0x28bc4a98a0d137a 0x1d942b28a0f0aae 0x13f428b892e8ecb)) (q (w 0x2b344a88d17143a 0x28343b288230732 0x283227ec953137a 0x254c4de845d0f0e) (w 0x13f43b288230cfa 0x12d466284ba89fb 0x161c10186d68cfb 0x13f23b2c57d0b0a))) (q (q (w 0xfd422044fd8a5a 0x258e4b1837092a7 0xdca4dec34d144d 0x2a40f649c39326) (w 0x14142458bec938b 0xb9c1664a0d8a0e 0x28763148621141f 0xdba517ccff083d)) (q (w 0x12f24c9c34d1326 0x11a43144a318746 0x1884173862899ff 0x9944f14d1388d2) (w 0x344c16686289a2f 0x59451c4d1388d2 0x28e64fc84fd02d2 0x2102537caa914dd)))) (q (q (q (w 0x87268cc10101f6 0x346e2be85850462 0x34761cc8cd91599 0x1a1a68fc94f13f2) (w 0xbfc67582b50416 0x1b841b98ce905fa 0x92c2d8876b0df6 0x7341da83d7116e)) (q (w 0x1f9401c84210a96 0x4040788d191a36 0x218443a8d1f018e 0x13f41cc836706ca) (w 0x20fc459894f13f2 0x10ec3e24d1f910e 0x348614b82951172 0xbfc0638cd90979))) (q (q (w 0x7341b986f102ee 0xfd46908b9d0fca 0x21841068421083e 0x317c5344b9d86ce) (w 0x14e43a84cd992ba 0x22e42c4829711fe 0x136c26e88bd19b2 0xe6c1c2820d1312)) (q (w 0x16444f14539897e 0x92400b8097055a 0xbfc17d85710486 0x241c0bb88e70516) (w 0x1d4610683730de2 0x1f142d2823d0119 0xa5469085a58c0a 0x341445c8751051a))))) (q (q (q (q (w 0x221c41f88b3117a 0xfec55e4751841a 0xa5469087c5083a 0x152c31488ba99b3) (w 0xbec2b982ab056e 0xdcc378817711ce 0x7343a88be519b2 0x12fc25685390fca)) (q (w 0x2184106836510ea 0x14e65ce838506ce 0x25c15b8b490aa1 0x15cc1258249002e) (w 0x239c14582ff05f6 0xdcc378890702ee 0x27244204751841a 0xfe40238abf0706))) (q (q (w 0x1074301808b011a 0xa5469088b90f8a 0x20fc3a8828d052e 0x2afe1cd8385110e) (w 0x21025a4c1550355 0x2e1c0d580af02aa 0x71c3f2880301e2 0x169445c4cd9839a)) (q (w 0xa3414b82951a42 0x221c41f8abf0ea2 0xe6c29c8cd9070a 0xd944308875173a) (w 0x253c4fc84fd06ce 0x1f9229ccd1f1496 0x122425d45a5839a 0x4b255fc39b14da)))) (q (q (q (w 0x1d4266ccb87091e 0x14e2682c2950392 0x152c2d845398a4e 0x348615b8a269a3f) (w 0xcbc67582490d0d 0xab437d869306da 0x15cc3aa8757056a 0x30ec2dd4755841a)) (q (w 0x29bc25b4c3b8b8a 0x348e14a8aa094df 0x34963f180fb0fb1 0x105a693c3990b09) (w 0x2862694c3c7141a 0x344c39f8d2b838e 0x20bc419874b03de 0xe7c3aa8a509a5b))) (q (q (w 0x344c25e854b070a 0x4c50c89f508d2 0x1ffc0e3834d13ee 0x2264441883710e2) (w 0xd9c2958d2d19aa 0x5a40ab813506ca 0x1d5627e85390356 0x22a410283850ae5)) (q (w 0x15540f984210a96 0x22ac34383d30b8a 0x90412582430492 0x1bc437188e7065e) (w 0xdbc45782ad056a 0x71c1a68a1913be 0x217c4d288010026 0x20ec44288a712e2)))))) (q (q (q (q (q (w 0x55c0b48755140a 0x6ac1b38365026a 0x1d56294853909fa 0x1bc42c287611a3d) (w 0xd34106836f1152 0xd944d2824b1326 0x22ac1da81c109fa 0x281429c842107a6)) (q (w 0xd1c69049df8a52 0x123c2318193115e 0x7345eb83830a06 0x55c1b28d29134a) (w 0x9c3f189df1002 0x14e427e80ed004a 0x277e2948a05018e 0x5a4506ca0d0839))) (q (q (w 0x277c42f4a1987aa 0x281450c897101fe 0x1d54294853909fa 0xbfc2a686d881ff) (w 0x20cc689824b0e7e 0x20bc10681ef06ca 0xed41e9873d0eea 0x7a40f784210b0a)) (q (w 0x2f5c3a546d99432 0x20cc28181cd1326 0x1cf410683650352 0x31c36c83990966) (w 0x20bc29480f11a4a 0x1b660808a190206 0x6524c9c68d0601 0xd1c3e080510a3e)))) (q (q (q (w 0x26f45138d230ffe 0x286624b838293bf 0x11a431285031552 0x277c15582b713ea) (w 0x1f841b28871039a 0x1b6441c8a3913ee 0x3fc08180f10202 0x14e427e8755018e)) (q (w 0x286431240ff8a56 0x26f428f88008db3 0x73436c88af056e 0x217c3f185031552) (w 0x39c05480ab134a 0x6ac1b280c701f6 0x13f407f816506ce 0x346a07fc5290a72))) (q (q (w 0x111430b45398732 0x83c10389e28db3 0x19bc2018524841f 0xadc30a47558ce2) (w 0x3fc0d284fc937b 0x3fc0d384fc93bf 0x1d461c28750944f 0xf54154c2a90839)) (q (w 0x335614b89c29473 0x20ba68fc1a701fd 0x336c154846b07aa 0x21840d3836714de) (w 0x277c1b380ff0a4e 0x1e0c30a4d2189fa 0x34a6367828a9a47 0x336c537846b1065))))) (q (q (q (q (w 0x34be2358a6e9a5b 0x336c53784690e7d 0x5dc17d82b71a5e 0x34b40d683730de2) (w 0x34c615b82fa9a5b 0x28e61b28a391a59 0x221c43a87511739 0x241c14581e306ca)) (q (w 0x3fc0d683730de2 0x28e4293820d09fa 0x348407f820d052e 0x1d4627e89df144e) (w 0x29bc154845d0f0d 0x277c07f81a70553 0x149c4304a3989fa 0x289c4b48acc973b))) (q (q (w 0x292c1cc8a5f083e 0x30d23a8c7511472 0x149c45c49698912 0x92c14686c89473) (w 0xf241fc8a4d0c06 0x6b41c1895d083a 0x336c3a88a3901fe 0x292c10683651492)) (q (w 0x12f41b38b9d1a3a 0x22ea364c4fd12d2 0x152c3138c358a4e 0xbec2b982ab056e) (w 0x189e106817711ce 0x1bc4473ca1306dd 0x124424986271a43 0x25a425e83850d92)))) (q (q (q (w 0xd9c5ce80ff035a 0x347452583651492 0x6b41b7462789fa 0xadc61a46c981fe) (w 0x1b24378817705f6 0x117c246848b1426 0x83427e83651492 0xa342c388ec92d3)) (q (w 0x293430185ff0496 0x257420e83c907f2 0x12ec1c289690706 0x292c1068627096e) (w 0xd9466d8a491a3a 0x28e427e8367173a 0x15744f146278ea2 0xe642c1475186f6))) (q (q (w 0x3fc0d3862691db 0x11741c1462789fa 0x189c51382a892d3 0x267c4fc42a993be) (w 0x27e407f81a50a0a 0xbea313c2a909fa 0xcaa4efc6f102ee 0x1b8c17d8a278506)) (q (w 0xd341b786f102ee 0xa543e081d30ffe 0xf3c41c4a39835a 0x29442c2839f0706) (w 0xbec4fc8203041a 0x5dc3c086170a96 0x21c415b8a3912aa 0xd940d686270a56))))))))) (q (q (q (q (q (q (q (q (w 0x1174222836713ee 0x694537846913ea 0xaa44fc84fd01fe 0x1e060b28d2e8c4f) (w 0xaa44fc84fd0c4e 0x312a154c4fd1a3e 0x108c2f9462782ae 0x2c08649f58b8e)) (q (w 0xd9427e49f7800a 0x17044fa841c93f3 0x90412588ab140e 0x1bdc37189cf065e) (w 0x20041a683710de2 0x28140d6813502ae 0xa5c4fc89a5129e 0xaa427e80ff0a52))) (q (q (w 0x28145038a0c9473 0x22a2503c2a9129e 0x152c2b485870b02 0xa2c2d885f50406) (w 0x1bdc4838761139e 0x108c20a83730de2 0x281c455824b035a 0xa5c4fc89a51472)) (q (w 0x28141da80ff0a52 0x11944b84a498552 0x341445489d51a22 0x147c3f187c30a06) (w 0xd3440081d103a6 0x217c1c288851076 0x172c3a84a4b86ce 0x81401d809b055a)))) (q (q (q (w 0xcac2d785b10032 0x1b8c3b0828b065e 0x292c1b886f1120e 0x292420f836710be) (w 0x6b450683b507aa 0x92c41d894f140a 0x269451c8a071156 0x3fc294829713f2)) (q (w 0x16ba4fcc2a909fa 0x122c23a4a399482 0xaa429488ac9493 0x1bc41b749f993f2) (w 0x6b44b24a4b8dc6 0x29459c4a4d856e 0x140c3398a3b0bbe 0x20040e9851f0ce2))) (q (q (w 0x22bc5268347069a 0x177c0618b38814b 0x19cc5fa848d0c7a 0x74c28f86710a06) (w 0xd1c1a6880103a2 0x152c54d8382949b 0x1b2437887610b62 0x281c455824b014a)) (q (w 0x28341da83c707aa 0xd944d2836710be 0x253c4fc8a05034a 0x293427e80ff0552) (w 0xf54455824b014a 0x217c5068a07078e 0x26941b38a0513f2 0x13f407f81a506ca))))) (q (q (q (q (w 0x2da2052c2a9129e 0x2da207fc38308c6 0x2920d2c51716c2 0x166c2bf40a58a52) (w 0x13f659a865a8553 0x2d609e80b50301 0xb3209ec54d0c25 0xfdc17185c30672)) (q (w 0xce62eb866d0cde 0x1e7c2ec83590cdd 0x197c54f895f05c2 0x170c67783828b87) (w 0x188c31080b10672 0xfe42e243398c6a 0x1e43da45c38b7a 0x1a43e046c980d6))) (q (q (w 0x1ffa364c6c91036 0x253e438881b026e 0x21f441381371015 0x27e62ea85bc934b) (w 0x19e2502c2970be1 0x2439f4a07948a 0x244194a45801a 0x11da526c00f001a)) (q (w 0x1c9a528c4fb0916 0x2a6e0078009001a 0x161259cc7930c9d 0x15542bf4b618aaa) (w 0x30d62458472973b 0x19b2527ca4f0c89 0x17642de4c199832 0x10ac219889e9a0b)))) (q (q (q (w 0x203c26a87d29a3f 0x22f426a87e49a5b 0x72c21989089a67 0x34d628787fa9213) (w 0x104a69bc5d10c01 0x11b45184d398776 0x141c55483de9a77 0x34fe23083829a7b)) (q (w 0x19ba6a0c06b0f75 0x15344324d438c6a 0xef41db84509a8b 0x19c420185e4877b) (w 0x2bb408345e58cde 0x125c5f64d47896e 0x352658f865c97db 0x11026a5c35f0cdd))) (q (q (w 0x8cc3004d4d8702 0x35461c68b2e9a9f 0x17c26a9c4290a8d 0xa8454d4d558b12) (w 0x8ac54d4d57853e 0x35662ff86050bbe 0x285a649cc931265 0x19ca5bcc5d116f2)) (q (w 0x18025f6c66f17da 0x177c6874d5b8b36 0x20742628b2a9a1f 0x20ac4e5862b1926) (w 0x108c28b8b730cda 0x161c0528933086e 0x332c2a34c938c02 0x324c40f8ccb8a1e)))))) (q (q (q (q (q (w 0x1ed40e186c9014a 0x1fcc13a842303f6 0x2fb41ac881706be 0x71c66541c38bbe) (w 0x2da402581709927 0x1f544e481718a02 0x2cac26284d5103a 0x18ac41586010b0e)) (q (w 0x2dcc28b866d091a 0xe0c0e38c93103e 0x1fcc0e1843d014a 0xd641af8275102e) (w 0x70e2ef842317da 0x2cae32083550cdd 0x16ac13483e71879 0xdcc1b785470ade))) (q (q (w 0x1bec3a0891f0ece 0x19e448887ab09a6 0xc6c3ea81c7155e 0x2044685865f1382) (w 0x29416b88211032 0x1e1430b4c3d904a 0x196c2c38c3c9927 0x124458988230aae)) (q (w 0x1424273852508f6 0x2e2440f87f302fa 0x2ff42018641133e 0x30f659585d10b8e) (w 0x1512665c0a515dd 0x2fa43ea81cd18d6 0x1904052865b097e 0x8cc3034c6b8a12)))) (q (q (q (w 0x198c3338d4e9abb 0x31b26afc5a1153e 0x35865f78c6d8b42 0x2fbc6b08bb70cb9) (w 0x15225dbc5a11abe 0xdbc37c8975181e 0x8cc1a387d5039a 0x168432e8671063a)) (q (w 0xe0a6afc0a5097e 0x2e042a44d618bba 0x2e0605286f912ea 0x2e041b8828d0c01) (w 0xd1c1ad87f3038e 0x2e0625f8d610ce6 0x2e02608cc110c25 0x2edc6af863f0b42))) (q (q (w 0x8cc6b086009703 0x2e0454f86630c7e 0x2e0661e8a9b0b42 0x208c15b89c11821) (w 0x8b418b857f102a 0x168460486630ab6 0x205c31a88290c56 0x304654f80a51702)) (q (w 0x294a61ec63f153d 0xfc405b83ad098e 0x6042a38545056e 0xcb466080b50306) (w 0x1b8c39a86ab12ea 0xdbc37886f30df2 0x207c3f9834d027e 0x19c4284899f1712))))) (q (q (q (q (w 0x1f5440a80a5039a 0x2064174831b0626 0x19ba05ac6411042 0x2d432f40b78ba2) (w 0x205c6088a9b0c82 0x6fc5ae40b59702 0x19c41a3835d0fe6 0x19b42ee8be90faa)) (q (w 0x2e0a0c0c653014a 0x1fcc1c185dd13da 0x2e245f78491103e 0x2a6c0528181133e) (w 0x12fc5c088170b42 0xa346354181816a 0x17fc5f785dd0c0a 0x2edc54d418397de))) (q (q (w 0x60e0c080b50306 0x92c3d387630b59 0x171c41180a51382 0x156c2ff8d590afe) (w 0x259c4128c6f0c6a 0x262c2a443f1902e 0x2fb41a380a5039e 0x17ec3da8423097e)) (q (w 0x17ee1f8828d1aae 0xd1c0e68bbb0a91 0x1f54052863f0ce2 0x18042ee8be90706) (w 0xfc421184bf0bf6 0x60405a8b811536 0xba432e40b58306 0x60c05a86410ce2)))) (q (q (q (w 0xeec40f40b58302 0x60e1dd84f48303 0x140a1f8c28d11f5 0x1c1d145fb82c2) (w 0x33ca355c4771732 0x2c1c19c46f397ca 0x146c33648fb8aaa 0x196411d85a69317)) (q (w 0x84c0f882bc8cb3 0x26c34386c30daa 0xa2c195832f0032 0xdb437889070dc6) (w 0xec19741f18496 0xdb40f886f10dc6 0x92c2d641f18496 0x27b60e787b48d87))) (q (q (w 0x2e82583c71911c1 0x65a5c0c3c90bae 0x4fc19587f3068e 0x205c3d38ae90dca) (w 0x9045728049008a 0x25ec39383d70b8a 0x118c2478467103e 0x155442b82ab10a6)) (q (w 0x7ec2d38bde808b 0x2b9631d862092f7 0xe745c08383008a 0x96a022c5550732) (w 0x2f0c3394b81809a 0x2e0413883a114de 0x1c05880ad0152 0x2a6a5dbc5b7008a))))))) (q (q (q (q (q (q (w 0x1674339860304ea 0x169c0fd825a9823 0xfd43dc863d1822 0x16dc5e183dd0702) (w 0x2edc393839f161e 0x16de2aa8045009a 0xe0c572c46315c9 0x15542db83cd176f)) (q (w 0x1c23945b7867e 0x11b43934c118742 0xf346084c6b873e 0x18a442b8c6b0706) (w 0x1142aa804d0b6e 0x16dc2e18bb68b6f 0x2e8c1d04bb78aaa 0xe0c5db83dd000a))) (q (q (w 0x1142aa85b70b86 0x2ede2aa8ba28b6f 0x2fca635c1c712f1 0x2ede2db8ba1176e) (w 0x1942637c2c704b5 0x12946acc72b0f22 0x123c09787d50996 0x169c310823b088a)) (q (w 0x2fcc67885d10c76 0xe842c38023004e 0x14c45db881d161e 0x206c1c28555103e) (w 0x16dc5d0882b008a 0x2e845728bf2808b 0x11602285550b6e 0x2a6c2ec89611355)))) (q (q (q (w 0xce431182c31616 0x1142dbc5550c6a 0x346c5d38a9a808b 0x1614118800504ae) (w 0x95e02289050aaa 0x188a572cd0b04b5 0x2a6c31e8bb798de 0x15542c2823104e6)) (q (w 0x2fce12b8045120a 0xa2a637c36304b5 0x25c15f86d119ca 0x1b3c37082ff05f6) (w 0x2084408864d0f36 0x161c304825b0646 0xb5c1208203120a 0x31bc40a882b0c56))) (q (q (w 0x95c0ff8ae5176e 0xafe2aa80450b0a 0x346a368c79d0e4d 0x161436880070592) (w 0x1e7628486728da3 0x18d42d381c30c05 0x9bc12a86d10c46 0x95c5f982bf1536)) (q (w 0x24142aa85850462 0x1e343184257808a 0x16dc2e885a6857f 0x11448285850462) (w 0x1162aa82570b7a 0x2b42118c04b02f5 0x24843d54257839a 0x131c3f845b78a9a))))) (q (q (q (q (w 0x13543f146d1898a 0x248626a87d4920b 0xb9c30e80b105a5 0x2ede222862895cb) (w 0x241636889051161 0x2fce3f084c71129 0x18a637c0f71039 0xc2c5074d5f880e)) (q (w 0x117c25b86210152 0x20a2507c85719de 0x6bc60d4d63808a 0xd8c1b38816835f) (w 0x27b60de89ec9837 0x21726b2c5d70ce5 0x1926b3c8690852 0xfd467a4d69808e))) (q (q (w 0x1c1c036868899eb 0x35b632183829ad7 0x2fb433883ff14d5 0xd346354a6b97de) (w 0x39c076882e98d7 0x154e13c85529adf 0x29425a2c4af1689 0x3bc6b74a51815e)) (q (w 0x2cee31d8b3a9adf 0x1e7a592c5331649 0x14bc653479f801e 0x2b0e2988ac2994f) (w 0x2f325c8c4db1721 0x14b44a24bcd8a62 0x1d460f387509ae3 0x1eb2529c37914a5)))) (q (q (q (w 0x145c63d47ad8a62 0x83e0f0820e98f7 0x42e0858007021d 0x2d9a087c5211721) (w 0x14bc65645298a52 0x2d9e2958d528a5f 0x2bc25c1c5271705 0x14c45594af18a56)) (q (w 0x2e460e68bb89567 0x140a5dcc34d0f45 0x15342b74cad8a12 0x35ce1e98a0c9aa7) (w 0x15fa6bac3a30975 0x16c0454d778b4e 0x2e065c085ba9af3 0x9bc12d4d7b8b7a))) (q (q (w 0x35f64d58ba1009a 0x19726bfc38b08a1 0x162446a4d8185e2 0xd843384d839192) (w 0x34007874c9b0b 0xe842c24d878012 0x141eb89ee9b13 0x36361dd85b09b17)) (q (w 0x12da3c9c7930ca1 0x29c0b94d8f891a 0x196203806482e7 0x1842637cc6f0fa9) (w 0x293c6124d91889e 0x3c0f74d938bbe 0x7a26cac009001a 0x1ae43764d97801e)))))) (q (q (q (q (q (w 0x36662c4864c8ddb 0x2bb26cdc4690c41 0x5842824d9d88d2 0x2cce1ec8b329b3f) (w 0x19ba628cc510e0d 0xe7c2c14a4f949e 0x368e07b87d49b43 0x206a656c4451959)) (q (w 0xe343944da5871a 0x20a402288248e53 0x369e15b82fc808b 0x36a618983171b29) (w 0x34926d5c31f0cbd 0x1f626d6c49f0202 0x36be004800d001e 0x3c00680090ee9))) (q (q (w 0x3c00481ea9b63 0x3400488389b67 0x83442e4db5801e 0x4dc4014db79136) (w 0x36ee2cd8bde9b73 0x28da6dec6350cb9 0x153445a4a378496 0x92c03587bc9b7f)) (q (w 0x370e21e83829b83 0x19ba6dcc1491b71 0x1ac45046558caa 0x3343f14dc58f9e) (w 0x92c4334dc781ba 0x13545574dc990b2 0x426e5c0a50fba 0x3c004874b038a)))) (q (q (q (w 0x7043d84dcd801a 0x10c03141c5838a 0x1fca031c1990326 0x1fea6e7c13f0292) (w 0x33c4394dd18272 0x217a6e9c7dd102e 0x371e6e387db019e 0x375610680cd0fd1)) (q (w 0x3400780090e79 0x29160078a449baf 0x37663e580691049 0x34a433c4ddb8496) (w 0x21b410688ce9a53 0x377e21d86049bbb 0xbfa537c46914dd 0xf468b4de181ba))) (q (q (w 0x271425b4d178516 0x15bc3158a809bc7 0x1a343a9864d05f6 0x9546824a8191fa) (w 0x379614b83709a0b 0xc026f3c1b506dd 0x37ae04a8de9856a 0x37b607580f503d5)) (q (w 0x1418d8313020d 0x113c4de4def8016 0x200428f8670937b 0x8cc1524df1914a) (w 0x21c11a82a49be7 0xc746da4df58116 0x2a425b4df78636 0x37ee4bf84f49bf3))))) (q (q (q (q (w 0x37f613f82790115 0x2d8a6ffc5090329 0x1a440e4e01814a 0x2e5a702c7c31c07) (w 0x108c6164e078df6 0x382e4a485709c13 0x84a56dc4d115b5 0x2072109c28b0032)) (q (w 0x5644b84e0d80f2 0x8ac117808c9c1f 0x1b041094e1197be 0xd5436942138d06) (w 0x16cc20e46c186b2 0x38561ea8a0c9c27 0x16b22e6c3f30b99 0xf4c67d4e178ece))) (q (q (w 0x386e1158bde9c33 0x19ea70ec3d50839 0x166c32e4e1f828a 0x32e665c86789c43) (w 0x388e29681bd16b9 0x174c712c3c90b81 0x38a602d86d29c4f 0x38ae2e983cd0b81)) (q (w 0x38b6314885708e5 0x38be05289051231 0x1bec718c0a50cf1 0x19ea71ac3711c67) (w 0xd7c3694e3781b2 0x294c2794e3986ba 0x38f62ce8d369c77 0x279a71fc5df1715)))) (q (q (q (w 0x2e408849e78c56 0x31462168c509c83 0x3302721c0a516b9 0x12043194e458a1e) (w 0x392605287a69c8f 0x19c2725c32d0dca 0x357a726c2e305ce 0x64c0cb867703ae)) (q (w 0x2b405181ff05ce 0xb3e16a82cf0016 0x65c0eb827f1abd 0x2c05680a30326) (w 0x19cc30d8ae5143a 0x2ba2167c2cf0ce2 0x124c33842d5829a 0x393e31a86709abf))) (q (q (w 0x38a728c0791129 0x339434d8e53802e 0xbec17f82ad056a 0xeac2cc4e55841a) (w 0x2b9a2ccc56f0ae6 0x19e437082b51bd6 0x180c20183829bd7 0x396610282fa9caf)) (q (w 0x387a72dc06d0cf5 0x39763418e1f8282 0x150a71bc0d31c6d 0x92c5034e5f89a2) (w 0x82c10289e2940f 0x398e06382fe9cc3 0x153a732c03f0b61 0xdb2733c6830d76)))))))) (q (q (q (q (q (q (q (w 0x1bec3708b971caa 0x2a5c07f4e698cf2 0xdbc0e3880102ae 0x229c7118e68952f) (w 0x21cc42f80a51076 0x7cc3508e529cd3 0xbfc148828f055a 0x1b845cb836d05f6)) (q (w 0x19e47118deb0df6 0x217c439883b114e 0x16c44554deb814a 0x1aec4528201152e) (w 0x2784672814d0082 0xa0c195832f055a 0x1bec40e836d051e 0x19e471186e50ec6))) (q (q (w 0x229c44286090f4e 0x82c05288731076 0xdb254bc85f040a 0x1b9437d832b0506) (w 0x22bc15b87a70cf2 0x217c4398deb152e 0x24ca54bce69014a 0x391c30b4deb8c7e)) (q (w 0x1e342a78e478c26 0x394e341868b0d76 0x18c2734c5550671 0x13544f58aef090a) (w 0x1a2c036878d1caa 0xa2c00b829113c2 0xbec17f8d31064a 0x1ea436786e111fa)))) (q (q (q (w 0xd241a5820d0cf2 0x135421d8aac93d7 0x1b403880e3112a 0x278445687c30d36) (w 0xa541488ce506d6 0xc941458017052e 0x221417d82ff056a 0xd241a5883b114e)) (q (w 0x188c4f3857e9cab 0x39944554e6b8aaa 0xaac19289e11cd6 0x20ec1a588a7110a) (w 0x194416789049ccb 0x39ac2bf85871712 0xd3440083470aaa 0xb3e4588873152e))) (q (q (w 0x16c457480411851 0x2bac16788ab0496 0x1a0c35d82011cca 0x80c105820503e6) (w 0x1b3c37088fd1caa 0x19e43d487630df6 0xd241a586090f4e 0x2a5c45889eb1152)) (q (w 0x20ec439885f014a 0xb52167c885114e 0x26422b86870492 0x1e0c30986170c5a) (w 0x16ba16ac7030f4e 0x104717894119ce 0x38c3438113039a 0x92c5748e1f012a))))) (q (q (q (q (w 0x1aec3b982d50a9e 0x7cc341868b0d42 0x1b846988e590416 0x19e457587630df6) (w 0xb3c45782b70f4e 0x20ec453888513d6 0xd241a580a510be 0xb3e4588873152e)) (q (w 0xa5c5f482570fc5 0x17442c388ad0cb6 0x1ee42a585570ade 0x393c29085230a3e) (w 0x159405286351a86 0x34c445742d5841a 0x1ea4370875305aa 0xd1c052820d0cf2))) (q (q (w 0x393a16ac34d1002 0x147c52044579712 0x53402088a50b5e 0x27464b8df08083) (w 0x2ba402086870296 0x1e34723854f0496 0x7cc341868b0d76 0x1b84698820b040a)) (q (w 0x1e9c33c87630f06 0xb5422b88af056e 0x29441d88a7110a 0x20041a4834b068e) (w 0x2a5c1678647069a 0x19c2020c85f10e6 0x1b434342cf933e 0x2c416642d580e6)))) (q (q (q (w 0x27ae31d86708d43 0xe0a520c5d10c05 0x371c40e4a978c76 0x1a2c24182be9853) (w 0x325e2488e56857f 0x282a6f8c06b0f85 0x1744504866f0a96 0xcc4120824b1156)) (q (w 0x37ea198c6e50f06 0xd9c40e4a0b8776 0x17140248a0c9bf7 0x39561e98c3b1c5f) (w 0x395e18983170da5 0x135e1bf873309ad 0x1cce13782790b81 0x370c30185e10705))) (q (q (w 0x3996125832a8bc3 0x39ae150829f0da5 0x37ea736c06b0f86 0xba43374e6f837a) (w 0x32745564e7185da 0x1e4437888b1120a 0x185a64ec0a51222 0xd1c33b4e738a9a)) (q (w 0x39de07489709ceb 0x2fe2617cc2f1b79 0x9d46c94e798b46 0x8ec5844e7b8da6) (w 0x18f45b1866e9613 0x15645c08a0896c7 0x7fc4e5828d16c6 0x2d8e2e880a503fa)))))) (q (q (q (q (q (w 0x38043398509122d 0x1b4c11b89670846 0x2e0614685d1014a 0x1f0c701c3671c05) (w 0x2e0473fc29f1cfb 0xa547004b818082 0x18ec1c1843d0f86 0x2fb41b08b89142e)) (q (w 0x2e0452089cb03f6 0x364a5c0cb630ba2 0x16ec026825b04e2 0x2d8c5c085591412) (w 0x15545d34b638ba2 0xcbc58c84f49703 0xdc437886e30e6a 0x22945468801069a))) (q (q (w 0xa34284899f1712 0x108c48b4b198ba2 0x2de42848b191482 0x2fb258cc0a510e6) (w 0x290471e86d304e2 0x35f62e88d7d1356 0x39ec02082a11cf9 0x10ec7284d7d9afa)) (q (w 0x380414a87c31cf7 0x29045f68367103a 0x17445b18b191afa 0x2945684b198082) (w 0x22b46bec29716c7 0x2a5a58ccb191cfb 0x17dc0464e818bae 0xa840eb8033047e)))) (q (q (q (w 0x80c5c58e030f86 0x1e8c1458801068e 0x19e4367824b1772 0x17de020831510e6) (w 0x193432884830c61 0xee426685148907 0x225448b89190776 0x161c3028ddf0846)) (q (w 0x1e342e385af0906 0x33ac3458b8b0e12 0xd1c1a683491002 0xa5414787c306de) (w 0x1b4c11085f7051a 0x1bc4125883b114e 0x1e9c3b189110f22 0x272a2fbc60910e6))) (q (q (w 0x1040fd85df1cfe 0x1045d385f69c07 0x2e4e5c985ce8bef 0x225423d83890df9) (w 0x10f41c1876f0ada 0x1f0c2e785870876 0xa5414786010c06 0x171c1f58ad1051a)) (q (w 0x22bc2a686c30b62 0x179c64e8e030bee 0x92c45888a7110a 0x1d4c3d387631152) (w 0xe2643980a50f52 0xe24456829712a9 0x22ac05285571222 0x17de1f585ce8713))))) (q (q (q (q (w 0x1d8c4aac6c30b62 0xcbc09d895a9c07 0x1d9c4aa413b8656 0x20043b9813b0dce) (w 0x2e9c1ae868b0a96 0xbdc41d88a705ae 0x1824439824b0082 0x1b0c5ad876a8277)) (q (w 0x18042bf85c70a96 0x29c2195c59d042e 0x189433786710bba 0x1b4c161863d0276) (w 0x179c02088730656 0x19c42ee8a968277 0xd344008b890ce6 0x142450546e7868e))) (q (q (w 0x2cec33688a5151a 0xd7c44a83830c76 0x180c5f6843b087a 0x92c373813b0bbe) (w 0x4dc6fd413b90e6 0x1b9e02088731002 0x2e240eb80bd0325 0x1b4c09a86e71c72)) (q (w 0x92c020832b065e 0x190c17a476b90e6 0x17419883830556 0x2f40c98199026a) (w 0x2e2402088730622 0x1b9c197433183ae 0x255643983471c72 0x16c5c481d70329)))) (q (q (q (w 0xcbc3b581350dce 0x1912373c8730496 0x16c6a581990936 0x75c19886d30bbe) (w 0x1b9c1a688011712 0x32743498ad912aa 0x22bc2ad86790f4e 0xa4414787c30276)) (q (w 0x1045b1828d052a 0x21cc455824b014a 0xa5c568413b8712 0x2c6409d88ad0663) (w 0x9d4520413b814a 0x1afc2a38e570846 0x2a3c37c84bf12ea 0x2c5c1a3850906e2))) (q (q (w 0xe262e880411a86 0xd3412d8e3f1001 0x16ec3d1804d068e 0x21cc1c485591412) (w 0x143c5ec43898ba2 0x38e41a388a51002 0x10f42d08bed16e6 0x290469b87c30846)) (q (w 0x17441c4828d052a 0xfac1038b928713 0x1b3436185b10516 0x15343d387ab0ec6) (w 0xd244008457115e 0x1e8c1a3834b069a 0x92c2f3883b114e 0xaac4b246e790e6))))))) (q (q (q (q (q (q (w 0x173a3b5c8731352 0x16c434583eb0ee6 0x281c3b182b10d86 0x1dac457854d0f4e) (w 0x92c2f3883b114e 0x1b9c147829110e6 0x153470187a68ed7 0x1a2c22b8773115e)) (q (w 0xd1c1a683491002 0x1b9c148828f0ed6 0xe2445585570496 0x21cc41d88a71152) (w 0x39b444a43898bce 0x34dc659863f1266 0x166c5fc85d112ce 0x1b4a373c0410712))) (q (q (w 0xa346ad85df0656 0x166c5fc88730f46 0x352a195c8ab0082 0x177c5a18b0f1bd6) (w 0x115c2ad8b0b0da6 0xcac1a3834d1002 0xe242cd8bf90dce 0xcae02080a510e6)) (q (w 0x39f21c4c2971c01 0x1e8a09dc13b0656 0x19042f2432b852e 0x1e9c3b185b08dcf) (w 0x39bc09d476b8a9a 0x1d7c2cc413b8082 0xb5467545998d16 0x1e8e1648c148ebf)))) (q (q (q (w 0x160a4aac3bb1469 0x16746ef4965870a 0x1a0435481509417 0x28d63438cea82a3) (w 0x2a3667685a110d1 0x2a5e1ba83790955 0x26b606e89ad0ef9 0x17021a8c6ed06a1)) (q (w 0x1e444e45db8bb6 0x2c661c686ea8ddb 0x2d6e13e82751ab5 0x1f325d3c0690f99) (w 0x2f6668f87c10852 0x2282553c139154d 0x1e44514c1580f2 0x347e03487d0993b))) (q (q (w 0x37ee32f849109c5 0x10ec2d082a10c09 0x380e02e83829c03 0x227a66eccdd1029) (w 0x3443ea4e3980f2 0x27e271fc49f1b8e 0x346d949f984aa 0x395e03487ce9b67)) (q (w 0x39b6320831b0cbd 0x1ee2737c0dd1545 0x175c71247b98c6a 0x1ce425084f29c4b) (w 0x30e661c85ba9cfb 0xf123bdc77b0be9 0x1cc6b54e7f87d2 0x13d422a847d07ce))))) (q (q (q (q (w 0x2abc4d783ad09e6 0x4e428787a7122e 0x251473e86b49ad7 0x143c5534e7d955e) (w 0x1cc427584a6954f 0x3a0e4a28aaf0d6a 0x3a16106838d0b6d 0x303a743c079104d)) (q (w 0xa5c57d4c0f8b0e 0x3a2637d837095f7 0x3a2e39380791071 0x1d1657d874516cd) (w 0x32962148ca516cd 0x2d9c746c9771281 0x3a4633d876c9d1f 0x3a4e28985110e0d))) (q (q (w 0xde44438ab31119 0x3a5e1a7868a9d2b 0x19ea74cc36f0e0e 0x103c27a84f1013a) (w 0x39f274dc07700e2 0x66c3644e9d8292 0x21c403c88169d3f 0x3a8e03c88709d43)) (q (w 0x3a9644b813f0ffd 0x192a753c2851971 0x198a754c5630abe 0x3744304eab8b36) (w 0x26446f04ead914a 0x35e614f8d789323 0xdca757c05d010d 0x13d24c8c1bd1322)))) (q (q (q (w 0x245c4d78eb187ce 0x383a759c50d0f4e 0x16c0ca4e0f82ba 0x3ade21d8d789d6b) (w 0x216275cc04f03ed 0x1740c84ebb8292 0x3ad61af8eb49d7b 0x3afe20480a10461)) (q (w 0x1464760c0bf0321 0x3b0e05e81288a33 0x3b1605e835d0325 0x3b1e0af815b1071) (w 0x28d24f9c9f311a9 0x28d614b88c3111e 0x302a764c59d0c09 0x1a740724c0b862a))) (q (q (w 0x1a761a687b281cb 0x3b2e2ec835f1a85 0x212766c0bd0259 0xa845054ecf851a) (w 0x3b4602880869417 0x2b9a75fcebf0329 0x19fc34c4ed3856e 0x1aa40a74ed580f6)) (q (w 0x73c3d9414f8d02 0x3a439346a9838e 0x155c10d81ee9daf 0x397e2138e5e9db3) (w 0x112e27a844b09e5 0x3b6e18d86390cbd 0x1b4a76ec4c50ca1 0x167c32e4edf86a6)))))) (q (q (q (q (q (w 0xd745264ee1863a 0x2fc0964ee386be 0x3c3a34ee589be 0x1ffa773c00d0012) (w 0x113c30b4ee9838e 0x71c5dc4eeb856e 0x230c447891c9773 0xa7c3e84eed909a)) (q (w 0x87e117821e9ddf 0x188431180b112bd 0x3bce13c80849de3 0x3bd60a5814d0d0d) (w 0x1a2277bc22f0261 0x114277cc74f00e2 0x154277dc425084e 0x175c61c4ef99df2))) (q (q (w 0xd643cf4c398706 0x3bfe22486fe9dfb 0x6843448eb30e0d 0x3c060368073033e) (w 0x35fe2538d7f0951 0x1c1c781c58f0ca1 0x35455786890a16 0x1cc0368d7f033e)) (q (w 0x1cbc4888791098a 0x6747584d7f8f52 0x35fc2868aaf0a86 0x24443d38741135e) (w 0x92c58e4d7f898a 0x3ac62ee8b42963b 0x3c160a383c109ed 0x8dc783c26f1b65)))) (q (q (q (w 0x3c2e0d987fa9e13 0x208a786c20d1aa5 0x1e440f4f0f80f2 0x3c4e26289149e23) (w 0x2202788cf11112d 0x3c5643c887d1b32 0x3c5e0d981bb0f65 0x38b2743ce87113d)) (q (w 0x92c4684f198f3e 0x213c3da4f1b90fa 0x6cc563484f9e2e 0x3c762a686c29e2f) (w 0x1fb25d3cba7104d 0x7343ea4f1f839a 0x33c7414f21837a 0x365478c4e83898e))) (q (q (w 0x6cc3e94f19801e 0x7043f94f23836e 0x232a791cf230faa 0x13544514f25871a) (w 0x10a448c4f278fc2 0x3cae26a88809e53 0x1eca796c313195d 0x7160e287d30396)) (q (w 0x72e66882731741 0x225a3d9cf2b0fb9 0x10a44794f2b80f2 0x3cbe2a285471e4e) (w 0x63c0ca84990185 0x3cce1e98c3a9e63 0x226a79ac79f1351 0x33bc2714f3780f2))))) (q (q (q (q (w 0x17446bd4f398d7e 0x3cf621189d49e77 0x3cfe75088f51e21 0x34b27a0c3f7009d) (w 0x26c27a1c7b31e2e 0x5243de4f458876 0x3d1e0d180690f8a 0x7ba7a4c38109c9)) (q (w 0x24aa7a5c0fd020a 0xe6425d4f4d8732 0x96612c85c49e9f 0x365e00680091b2d) (w 0x12da7a8c5871245 0x18d46a44f5389ca 0x3d562c489229a93 0x191269acd3510e9))) (q (q (w 0x1f826c7ca251b1e 0x16243bd4f578852 0x3d661078d288ef7 0x2b1e56388f51005) (w 0x15fa53ac54d14e9 0x17127adc217046e 0x123c0974f5d83d6 0x1fb426388ac9ebf)) (q (w 0x3d8e02589ee9ec3 0x200c40489550ffd 0x3d9e6e588809ecb 0x2127b4c16914dd) (w 0x8f401b4f6b806e 0x19613f80649edb 0x38fa13fc0f11b59 0xd6c7714dad85ee)))) (q (q (q (w 0x34e62988d389c7f 0x3c5a722c5271c89 0x14cc7824ee38a5a 0x2b6e2958ada8a67) (w 0x17326c9c1ff1b25 0x14dc4cc45cd8ac2 0x26662b08b928a6f 0x2782296c52d0db5)) (q (w 0x149c55346db83ca 0x2a9e29a8e8493c3 0x35aa5c9c5311d35 0x14ac72f45278a4e) (w 0x60e29881828a57 0x27822f0c29f0bc1 0x14c422549e18366 0x14c629a87288897))) (q (q (w 0x2212293c1b30a4d 0x14d61ba88910a5e 0x36ca394cd551171 0x2f446b6427384e6) (w 0x3c726b5c99f0ce2 0x4fc4044e5f8b8e 0x2b9e5038ae71d0b 0x208a2b3c5670c95)) (q (w 0x2a5c4424da59b4a 0x3c0f48d88952f 0x22da74dc009001a 0x21ca573ca0715ce) (w 0x1e4c4404873898a 0xe5638683948f27 0x1cd41968b511981 0x3c3c44d4b518dc6)))))))))) (q (q (q (q (q (w 0x3c3e23485009e0b 0x22f25bac4bf16e9 0x2ba2394c8b50e52 0x13146c34f178496) (w 0x13144564f1d8da6 0x21cc4404f6f91b2 0x2d9c4be81829ee3 0x2a427b9c13f0a1e)) (q (w 0x124c7a941bb8376 0x315c16480fd0c4a 0x3f44d34f7588da 0x3dde14b828a934f) (w 0x3c827bcc1cd0fb9 0x13420e4f7b86ce 0x3dfe1b388269efb 0x12a409d4f81837a))) (q (q (w 0x19d27c1c0c701ee 0x3dc73b4f858b8e 0x3be0778ed69cef 0x2c0a76bc3d51c71) (w 0x141c28284450a12 0x320664085f49607 0x37d47c3cb891d69 0x2e2476083829f13)) (q (w 0x3b060288f890872 0x3e2605c81d70251 0x3ad40c9835d001d 0x3e2e05c80331712) (w 0x208c3bd85411ea9 0xa5c19881bd06ce 0x131425b813a9f1b 0x28d47ac4f8f897e)))) (q (q (q (w 0xcbc16c80970696 0x21344688f1b163a 0x19e434988c3111e 0x3b0251ac87d0292) (w 0x245c479894303ae 0x28d458a84231216 0x1a444f80730f9a 0x21f445c807915be)) (q (w 0x3b0648887410072 0x202c1a68ea71771 0x141428f89a51d4f 0xd9c4138ec11dae) (w 0x3e34465836310fa 0xe0c22f8f8e9d83 0x171421185591216 0x28d458a8d8b18b6))) (q (q (w 0x31c039889f0f9a 0x209c35a807900d2 0x4d401c88b906ce 0x24443a080490096) (w 0x57c7534ed79196 0x3b0409a887d1dae 0x3c0a753c3631f1a 0x142c2228f011f1e)) (q (w 0x16a41e28b2509ee 0x1cc0368eb3146a 0x1e456f8149018e 0x213445c8367104e) (w 0x24443e88c3111e 0x251439c89110f22 0x234478d876a878b 0x1e41c2889f153a))))) (q (q (q (q (w 0x11bc09d88d7094a 0x140c1da844508d6 0x2abc21185090a0a 0x28d64a287311232) (w 0x3dbc73b846b1f1d 0x209c51a84c511e6 0xf163a383c506ce 0x28d60b281531285)) (q (w 0x1c7421a858f1245 0x1e4039806d0cf6 0xfb451a882700d2 0x223c4268919155e) (w 0x29c0578f8f0122 0xd8c7538747078a 0x3e347c08f8d1196 0x3dc7a187d4878b))) (q (q (w 0x23d4699471d818e 0x31c07b87d50f66 0x31c35a8c6e946b 0x31be22f8624953b) (w 0x1fca753c1d7031d 0x206a760c1c7037a 0x147c2814ed7837a 0x3d0e0de88229e03)) (q (w 0x5647c0c1bd0e4d 0xd1c1b74f8d9d82 0x3e4e1a68e229f23 0x3e561e2833111b1) (w 0x13ca7cbc51f101d 0x251439c8aaf16ea 0x3e6635a80c716eb 0xaf273ece7d1161)))) (q (q (q (w 0xd9c4154f9b8692 0xf161e28f95037a 0x35d2421c84313ad 0x1c1a6bac4770912) (w 0x79c30b4f958a1a 0x1c1c3448f9d83ca 0x14bc06d80d50716 0x16ba7cfc44f194e)) (q (w 0x13144574fa18b8e 0x39ce2278e729f47 0x206a7d2cd7f1051 0x107c7828bcd1f3e) (w 0x3e92782c52f070a 0xd9c78288cd10a2 0x3aa4285850d0846 0x131455789190a6a))) (w 0x251439880390276 0xd8c3d4878511fa 0xa6b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(32,117660227911766),(34,1040418382992457758),(48,923333041904107668),(49,544755279439118145865691332752),(50,130302598029450),(79,916177787583101432530488442964),(80,8117414157133615882380),(82,95),(90,1121528809910419486),(91,134156593750204),(93,64383048328715367900954771),(114,118477903405421912725274630),(119,6752197464743073595422),(127,133605361287322),(133,963870386419859607),(135,1094492921246490777),(157,14362820694),(158,13651113095330943262770),(167,1338782645162543749576811622776838),(168,1825580289944514897476308764278790),(184,66499000698567076326113426),(185,8043492070650799120522),(186,981886983952629915),(187,3383607),(192,8043492043707663343646),(193,12765628834750780792858),(210,120410818969754),(215,86441664338046867269173273),(221,12987016786332369543185),(225,1085482420772519966),(226,85772108693537),(229,1094503917571096749),(239,80273610948643),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(248,2312459644814741140348005534531618),(249,14905419600110310195234),(250,92918531571846),(251,95117554827398),(252,99515601338502),(256,194621209362531),(263,255045873673483131460744527882),(265,50180425894264476946820392258879422498),(270,100066833784966),(271,15436406921),(280,8043694749126906568850),(296,10994736881380184383498),(299,6308626457),(300,1058470170803527819),(301,102266125508746),(302,128655344107691),(303,128654404575370),(304,128655344099466),(307,901329760518984575619112189995),(313,130304208887976),(317,7674696811761380884625),(319,968361341193633816),(337,8892371096002165842064),(339,16107577488),(340,1121528813870399654),(350,11289920813158069854226),(351,289712427268387664956875931682),(358,837769598330101906),(359,16376357052),(360,1089971177462849682),(361,1089973376486105234),(362,1823994135250722834),(386,1121523866068074712),(388,9187577545775973195927),(405,62128715694112),(408,7584071712),(412,1121529913650462902),(424,247606446115881701997610811420),(447,14499591248083033849922),(452,12684501024),(455,16617114724944771795730637837180223498),(458,15052930516600733884422),(459,12027736546106405347334),(478,2028466291749516073564784185065478),(481,12175256455500821782538),(482,9150666050926625734750),(504,29059588128),(524,968388282987135111),(525,114363101438023),(545,131955691233424),(549,57491443542417847953778846112267059206),(552,2028466291749516060052333485178886),(555,136905506652317),(556,12470512451469814947858),(557,12470512453668838203410),(577,13873626949019069382708),(590,73752592536779443454320793),(600,73752592532275843088703636),(619,2434136767347830231678982132613144),(638,108208048433055081740124230),(652,66196547657538609962229900),(659,34760307072599182939512861),(660,1540278906819895321),(661,1585333595462557769),(662,3394561215127013769238),(663,12618090910408166268998),(664,3813882065134531181969828853543102339344777250),(665,12765628834200420605963),(666,4908912641186059001302201917988896),(667,26599578080272879938953242),(668,8523413693780991590534),(679,194620672491619),(680,194621209395299),(681,130307833077937),(683,15705358563),(684,16242229475),(685,16242262243),(691,113643491678315168402178119),(715,2271889873848535090615370251567138),(716,487304290122605574901487157182466651111458),(722,119856968712225),(731,4243233078744483151910),(737,129207784546474),(742,32947139713123221101887532),(743,1639371844329504812),(749,1058458625931321514),(752,132505379643537),(754,1099010266178748588),(763,1639371844329496620),(765,990912328639144093),(774,11437508310083813433366),(787,120410080534685),(792,1675403390463148084),(793,1675405039931916340),(810,1121526065225236665),(812,131957033476281),(816,9187577554574280941721),(828,3539038),(829,14351864145614343323654),(830,972895730300936330),(831,14499438098204019736582),(832,14647012050793696149510),(833,14315123789751604543522),(834,2312442300355490579888528234397714),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,3449143),(839,3023169),(840,1932159145416032288),(841,3547451),(842,114363102060679),(843,3186959),(845,3186967),(846,702640710801121296),(848,950361788171845811),(849,3449113),(850,3514649),(851,3547417),(852,10470162465),(853,599232500292505206097327055054),(854,3383583),(857,3514655),(858,423355959239458838),(859,14499591230488700059682),(860,14794739135668052885538),(861,3187043),(862,3187015),(863,136905506881720),(864,963874236656844886),(865,1630362445917470779),(866,3186987),(868,13825720464),(870,3481903),(871,3547439),(872,136349643120727),(873,963869287847886934),(875,4464580488581160943638),(876,1666447868322136114),(877,2028404386284037923462673126735878),(880,3547447),(881,3383611),(882,3416379),(883,9187559541273404022956),(885,1612345298024710199),(886,128656685744159),(887,80273610948709),(889,9187460452737296728210),(893,3547457),(894,14647165200672710262850),(895,2028448957264014187361744988487686),(896,3285347),(897,3318099),(898,14942313105852063088706),(899,15052993570294320398402),(900,3318109),(903,3187019),(906,3383631),(908,3481935),(909,3514703),(910,389324238186601568388069992672871293067288),(913,3187027),(915,711649014735487006),(916,911198831170329092483483123760),(917,3383639),(919,3449175),(920,3514711),(921,129206173704365),(922,3383643),(923,2842911),(924,3514715),(925,247616118703174372530829410332),(926,1035908187906162790),(927,1089951383434608754),(930,508966137695428640),(931,1080944184179867760),(933,702641815480746012),(934,1116972981198831736),(936,29922832695026112912244742),(937,3449191),(938,1098998170074448028),(941,51681006190621),(943,30225580694797579968569362),(944,3383659),(945,3416427),(946,69823804902845404135481366),(947,3481963),(949,4243233078744483184682),(954,1053922586415644778),(957,4464621029226762076208),(958,10551929453568162258970),(959,3246987288378746650656),(960,986406526565662867),(961,3416435),(962,3449203),(963,120410752016587),(967,1090000867430719627),(969,614074478373506852886589947936),(970,391851652568793113),(974,15839232093),(975,98968060395688),(976,121509995208909),(977,1094498968963309715),(978,118211460325511),(979,3407966),(980,3440734),(981,3473502),(982,4243215057748501389391),(983,175925820129309),(985,1116994972370542650),(988,9187573047676253159636),(1004,684627416971264024),(1019,1085489020191482032),(1033,1117025214175772877),(1047,819735405792378934),(1049,837749804301860922),(1052,927821796849270862),(1054,14315123807345938333762),(1056,981864992377716826),(1057,6308495377),(1059,977399330801057999),(1061,1414162721943052317),(1063,86871888756769),(1065,133605831188693),(1067,133605831123122),(1081,963872582959571002),(1134,1639370194860736556),(1135,1504246261309063238),(1136,1504264403250921542),(1137,13893189713),(1138,126453501706271),(1139,175938236809248),(1140,2629919),(1141,11843233051280771596310),(1142,1044962121573064870),(1143,1117019161626460249),(1144,1035930179346415677),(1145,1117024659184681049),(1146,10551947470165694996502),(1147,86447346669393529881427990),(1148,113813212446865),(1149,9187577560622870356153),(1150,3449209),(1151,544997684231733280),(1152,544999333565956128),(1153,3088753),(1154,136353804386393),(1155,3383599),(1156,4464621029226761625617),(1157,193519952723999),(1158,4464634545523806421080),(1159,2892063),(1160,3383390),(1161,3088695),(1162,66528238878808),(1163,51683221176352),(1164,51682952740896),(1165,4464580496829713006630),(1166,2028448957264014187371642338213922),(1167,3481959),(1168,711652312129151006),(1169,66527433572440),(1170,226507516444776),(1171,1058466873409683663),(1172,968389932254576791),(1173,1117024664487215302),(1174,14228791499),(1175,14228775110),(1176,113813212455110),(1177,132505379938511),(1178,116562259992721),(1179,116562125742219),(1180,3547423),(1181,129758144512043),(1182,1360143716006101034),(1183,13893156945),(1184,21475762208),(1185,1080983767806247005),(1186,3506270),(1187,1080949679992578107),(1188,13960339527),(1189,954876934013632657),(1190,968386083359498375),(1191,7600896314770914394139),(1192,120410416398475),(1193,114912791191696),(1194,13355929156955451023419),(1195,1094477525801844870),(1196,8043712770668483002454),(1197,282280554095039643588122443794),(1198,8892366588004559020166),(1199,837771247731761298),(1200,16375980203),(1201,2213875027614258954266),(1202,127558852329543),(1203,132506923630800),(1204,120410953375948),(1205,1121523864993988761),(1206,136905506832562),(1207,132506923581642),(1208,963850593868234838),(1209,55314591967526261657600136),(1210,3514721),(1211,2892097),(1212,3468402261007605825568),(1213,9150666051479267623085),(1214,2892123),(1215,1562782060006162458),(1216,2580767),(1217,6862904954082770862138),(1218,1040449725382910154),(1219,120410416455834),(1220,119311441690777),(1221,134156258074829),(1222,4464634540572782411798),(1223,544999332492312608),(1224,391843407372533791),(1225,1896045683048497174),(1226,157783609884694),(1227,2810143),(1228,33853944681719847509622818),(1229,2547999),(1230,7896026205551691227270),(1231,1810651),(1232,1117010367546597430),(1233,2892119),(1234,8855274911783164182555),(1235,986407080079843475),(1236,136905506963634),(1237,1094504467595583658),(1238,3209981194294905790490),(1239,3416411),(1240,127008023118031),(1241,136905507012824),(1242,9187528005075795230806),(1243,132504909906065),(1244,990912328639307915),(1245,1089973374874959933),(1246,111829918476942290041921591),(1247,8633787858466026315806),(1248,8929278060856559296542),(1249,247724370334842902),(1250,98416425255046),(1251,1049465722005749967),(1252,118211795427475),(1253,9150670557827942449320),(1254,131955288490128),(1255,3481969),(1256,264949393987766173110248816646),(1257,129206173802669),(1258,127007553347719),(1259,21475098641),(1260,6494024117452704669832),(1261,136351858475181),(1262,101716705247376),(1263,176475307655206),(1264,409875946682949654),(1265,2028404384168011861222355525255174),(1266,2028466290842674116885172300431366),(1267,206724629602425),(1268,1693419988063027285),(1269,133605428469948),(1270,10604380193),(1271,1035945575932575878),(1272,270248416054083610),(1273,1117021362931564587),(1274,1657454969026912304),(1275,963870386017198219),(1276,1085496717980688557),(1277,170431214968854),(1278,11585073225236054728730),(1279,129206509420683),(1280,129207784136843),(1281,129207314800838),(1282,202317723697256),(1283,481936841202163762),(1284,132506923581610),(1285,1085494517682217105),(1286,120410416431258),(1287,1094498968695120058),(1288,15839494261),(1289,16376365117),(1290,14764908605),(1291,134156593750236),(1292,16443482316),(1293,120410953392330),(1294,8966135548799832473746),(1295,13651108582383788974135),(1296,111830102944390724457275474),(1297,14698561738),(1298,1117027414004408500),(1299,11584825526706189508647),(1300,13651581469692323971154),(1301,14765490293),(1302,990912328639144083),(1303,8634058125027915120778),(1304,8486470663288824971398),(1305,15839494325),(1306,389324238247520598628920266922513473470488),(1307,3984978645767349035034),(1308,13356433604645011144746),(1309,1103514963975757970),(1310,1099010266179010764),(1311,13355960682153647882282),(1312,132506923434160),(1313,14764843069),(1314,1089970077414260850),(1315,170431214968882),(1316,1089992620221554834),(1317,21139783712),(1318,837768498281513018),(1319,1117025764334076084),(1320,133055739748507),(1321,282280555275775397087943393298),(1322,13873046033599701131352),(1323,1058466323049865370),(1324,136903493386397),(1325,16107307057),(1326,136905573990505),(1327,127008023109834),(1328,120410953318602),(1329,14832836812),(1330,995413729243398294),(1331,995413729243439254),(1332,1117025214578606288),(1333,14564335804),(1334,968389382498336903),(1335,1094495120403939478),(1336,14832787660),(1337,1693419988130127897),(1338,916185044975410292786373419111),(1339,114363102093451),(1340,833265998635532440),(1341,1121530463741853912),(1342,1058466323049431179),(1343,1914089222441615402),(1344,127248408177052279909048358),(1345,136905573728361),(1346,1085497268139327537),(1347,15839494205),(1348,15839469781),(1349,990912329109119178),(1350,75264229273503114548084790),(1351,3468402265405652336672),(1352,12987016786332369551377),(1353,113812742299787),(1354,1094495120471548054),(1355,1540348726613663766),(1356,9187573055923462799573),(1357,810742502202261534),(1358,453133812519664054371885465624),(1359,136905573990569),(1360,247725470517559318),(1361,100065222246431),(1362,995408229403074696),(1363,4243233078744013463607),(1364,120410617782426),(1365,10551929440923711389721),(1366,113650834045464184061886496),(1367,51683221241888),(1368,423388948615282714),(1369,481935743771099215),(1370,8966158070098450620623),(1371,1099011915513651410),(1372,8634067138824709456076),(1373,1693488165703065688),(1374,7674741838960152158348),(1375,968391031765778567),(1376,1121528813870252208),(1377,104576031414278396255133725),(1378,3246987262537337356310),(1379,708167594684214036332414230550),(1380,3394610785512663023642),(1381,7933050324479871901834),(1382,1040449725517127830),(1383,13960339531),(1384,6308626464),(1385,129207784661197),(1386,129207784562893),(1387,1657386792527921231),(1388,1085494518957400233),(1389,1585333594590093344),(1390,126455716831366),(1391,3468397745861227175958),(1392,972895731106373811),(1393,9187577559523492823249),(1394,134704335896755),(1395,70730203930485167028133938),(1396,423370803921633306),(1397,51680737902614),(1398,118761685926023),(1399,51683221241881),(1400,62128581705807),(1401,1121530462130856089),(1402,1950088878576943126),(1403,1035946675981140174),(1404,1121523865061089449),(1405,202317723697231),(1406,423386749323591750),(1407,289712427268365160154757873716),(1408,13208413754460270772294),(1409,542278793642907660631004151830),(1410,1121523315976634537),(1411,1914091969341636678),(1412,1040455771153162409),(1413,1121523315976364201),(1414,1121529913046130869),(1415,1044962122311319758),(1416,1040455772629557383),(1417,1121530463808970968),(1418,129206576603275),(1419,136905507045596),(1420,13208332681419566997559),(1421,129206576603341),(1422,11585037213481465954335),(1423,131957033582759),(1424,1121529911972389045),(1425,9187455947488468869303),(1426,12765561280205473407007),(1427,9150553451042149286071),(1428,269902968788159846498022473777),(1429,136905036882101),(1430,132506923425997),(1431,7302553858654636807934968194465862),(1432,1121530461929537689),(1433,1058466323049701515),(1434,1612416766616289350),(1435,1396163716932059167),(1436,4464634535077707710496),(1437,133606502260949),(1438,8707921672962785788108),(1439,12322934004626561294410),(1440,1040450275608510671),(1441,1121528814205984976),(1442,119861331779735),(1443,133597307232307),(1444,720663362091008139),(1445,123616539322239865447612450),(1446,8892393607397393498144),(1447,134156727500883),(1448,68626344792006845190309010120823250970),(1449,87971601793047),(1450,120960038035644),(1451,1040449725516931207),(1452,936828446482432033),(1453,1121528813870096557),(1454,6308724768),(1455,70730646931632093585334476),(1456,1094503917571063974),(1457,393248),(1458,134155184070813),(1459,1585329197416046624),(1460,14698561690),(1461,8892389113699881304268),(1462,2068998919981883390543564107759622),(1463,1121528264315863244),(1464,120960977551387),(1465,136905037144268),(1466,64985297250897379620814874),(1467,508963937866612768),(1468,132506923532469),(1469,1117025764334338260),(1470,544757697290793403921059741836),(1471,1062978719844114637),(1472,1094503917570941109),(1473,409875948562153501),(1474,127558852821031),(1475,972895731106177177),(1476,1810589),(1477,15839232157),(1478,87971601760283),(1479,1666456664415027250),(1480,544987238132842521),(1481,963221926042033300959302008866),(1482,1117025764334338265),(1483,21475328025),(1484,8929206035155875692742),(1485,972895730301067417),(1486,1094503917638443174),(1487,968361891486449817),(1488,1094504467595583690),(1489,133605831139541),(1490,1044962120432017577),(1491,131951999713392),(1492,12322848430735546228806),(1493,67963555842068352477073370509482319890),(1494,1058466873409224843),(1495,134156727894099),(1496,1085496717980950733),(1497,7674768884197953249416),(1498,500915750973232424705161973518060919259202),(1499,133605830836307),(1500,51681006321693),(1501,23689920544),(1502,103916332474506),(1503,70124486732194071539032209),(1504,129757137559707),(1505,73450951463264434129682638),(1506,1040450275608019079),(1507,133605830910133),(1508,63475173277808086433841299),(1509,8929215044004330766538),(1510,103367400792108542938767439),(1511,118761684885527),(1512,1117025764669882573),(1513,599233709292125307270466224332),(1514,11806907065618896977952),(1515,14832853149),(1516,131955220938833),(1517,1040450275608092807),(1518,972895730300870791),(1519,1044962122311057576),(1520,134156593627341),(1521,1085496717980852429),(1522,136903762043084),(1523,1040450275608289415),(1524,136903761952921),(1525,26599578125296231761788953),(1526,15839404220),(1527,14832836817),(1528,129207381868717),(1529,963883580156223566),(1530,1094495670428213395),(1531,1121528813870399704),(1532,136904768413877),(1533,134155184070837),(1534,136903963140277),(1535,522480785271013458),(1536,972895727683575891),(1537,129757137445021),(1538,129207381631133),(1539,1121528814205862057),(1540,1121528814138753193),(1541,65288746528717261354746001),(1542,75263602025646816876478609),(1543,132502963167313),(1544,8043744303020015993031),(1545,9187523510829668040857),(1546,133054732320799),(1547,136905507045595),(1548,16376365229),(1549,12281397278),(1550,130306826453197),(1551,1121529912576647383),(1552,6494033124652764766344),(1553,1121529911972421813),(1554,134156593365165),(1555,1121529914053058771),(1556,7896026205551489368087),(1557,127008023150799),(1558,129207314809039),(1559,9187573055373639614641),(1560,1044962122311327951),(1561,1058466323519676623),(1562,995415378779332754),(1563,8929215044004330725581),(1564,129207784603855),(1565,1058470170803519626),(1566,136903694917801),(1567,1121528264047395029),(1568,16443400396),(1569,112443752355270242096283730),(1570,1085497266528428177),(1571,1103511116020621519),(1572,13208805619304965660770),(1573,120410080518298),(1574,6937391252185562137352696987500616),(1575,1117025214511390934),(1576,2292159898610926742703633380810786),(1577,13208413748962376736809),(1578,14832836811),(1579,1094493471136735379),(1580,1121529913046376658),(1581,129206509478033),(1582,9187564043225576104141),(1583,130306088231117),(1584,1058460275534569670),(1585,1085496716705767622),(1586,1094493471136465043),(1587,16616688715106468934918845048620662790),(1588,132506923507916),(1589,3468402261007538716701),(1590,1121528812326559913),(1591,1099011914171326642),(1592,136354006221005),(1593,86441553801713007995387935),(1594,851282596369686674),(1595,132505044304017),(1596,14832787659),(1597,1094498968963555515),(1598,1666430276136091730),(1599,61479228978961233119319965065135325250),(1600,34155991750267354625736736),(1601,127007486197895),(1602,990912328840200339),(1603,13355924648406880313355),(1604,1044962121035997319),(1605,1089990971155439762),(1606,1058472920455176331),(1607,1040450275608486035),(1608,1044962120431968425),(1609,1896078671618916402),(1610,1040449725315375251),(1611,1085489020795486384),(1612,1121523315305160857),(1613,1414162721406165018),(1614,136353267253279),(1615,15906537681),(1616,1121530463137489065),(1617,544997683627753504),(1618,4169432585602442068000),(1619,12618090910408166268950),(1620,238047958810662),(1621,720663362091008147),(1622,120406858768467),(1623,136903694680245),(1624,134155251327164),(1625,1121530463473434833),(1626,9187564037178396377293),(1627,133606502006965),(1628,423371354281426970),(1629,238047958712342),(1630,1085495068377907408),(1631,121510263652559),(1632,104575551798932480008347677),(1633,9150679567226556440774),(1634,116009685147786),(1635,972895730904776839),(1636,6973711533054328791094),(1637,6174736409),(1638,6715331001493094449206),(1639,9150404803113427607606),(1640,1094503917571096746),(1641,70730204169238078947467402),(1642,508936997013028886),(1643,119311173279942),(1644,534855084593230290777869066390),(1645,118211392749703),(1646,113261912768566),(1647,100066161975350),(1648,132505044336785),(1649,123615100291544634567647238),(1650,1747451634491203618),(1651,1639371844329545772),(1652,175925820301344),(1653,1819509228529131554),(1654,819754099772031030),(1655,133605831155925),(1656,1094503917571219669),(1657,981904030141407378),(1658,129206643695786),(1659,188572150399007),(1660,32039412254177977467813894),(1661,120960977551507),(1662,134155184021661),(1663,1094498968963571890),(1664,71032730812578762820239498),(1665,8117409653533988520083),(1666,129207784399021),(1667,14765400237),(1668,601707171482019217629267410998),(1669,1121529913046163637),(1670,113261911916561),(1671,132505111339181),(1672,120410752016538),(1673,73450582456316567458594962),(1674,238051180077078),(1675,411077715929231053555777610326019267510278),(1676,8043748777478558138458),(1677,1040455772025569414),(1678,127008023109782),(1679,136349106503711),(1680,226515771686944),(1681,1878064824006098994),(1682,48060409819999336426815512),(1683,1040455773166624934),(1684,51680268075046),(1685,517946396431851546),(1686,1116978479696125980),(1687,986406526230118547),(1688,1396179110363324454),(1689,1117012564556595289),(1690,981886983817895994),(1691,132506923630768),(1692,12322906976431257542726),(1693,73450730012249808406995078),(1694,8634062630277010899082),(1695,118211661627539),(1696,100065222451254),(1697,136905507045564),(1698,8486321992267675230262),(1699,65289927304997658451706002),(1700,9187573055373639614631),(1701,134156257697949),(1702,117112015798416),(1703,1085497268139139241),(1704,59822521210098784730603259450071048264),(1705,13208386729564038815782),(1706,13577348635934797389872),(1707,8892141388778314014750),(1708,188574365188184),(1709,1121528814205984944),(1710,8892393620597372297385),(1711,120960843423932),(1712,16175177940),(1713,1058472916629209118),(1714,129207381893308),(1715,1080977172481056822),(1716,918845935957803149),(1717,9150675064175610790069),(1718,16443343029),(1719,716156463526002742),(1720,3506207),(1721,129207314800794),(1722,4908912642396165736843454677401734),(1723,9150666051479267508390),(1724,8892267487368991449233),(1725,1062978719843827884),(1726,925728),(1727,2454426607916558797761232664543263),(1728,1121523863249158325),(1729,9150639029324163661929),(1730,9003002002154945085596),(1731,1116991675178483832),(1732,8523413693231168536710),(1733,1058472370632253579),(1734,13355924648408021327914),(1735,9150688575523980214422),(1736,13651113095330339184727),(1737,1117025764669620397),(1738,124806650757288),(1739,98967590600871),(1740,1693419988130340967),(1741,1099011914909573335),(1742,1094495120471548039),(1743,990912328102273181),(1744,1044962121572728967),(1745,7932924197298468274200),(1746,8486430102296889712670),(1747,1396179110363324438),(1748,1121521114201645228),(1749,75264635254996223537774744),(1750,711652309847171095),(1751,810742502202212376),(1752,1053941280395296874),(1753,98967590625448),(1754,927840490828922958),(1755,1035941176207327271),(1756,981870484633411611),(1757,9187564043226314096808),(1758,136905507012792),(1759,8486484121854260568154),(1760,837748702709407787),(1761,132505379938449),(1762,133054732566642),(1763,963870386016215063),(1764,1053944579600334891),(1765,6862873409089941487648),(1766,6641602578040793202721),(1767,711654509138894875),(1768,6862891406993494630427),(1769,7896044219949998620695),(1770,8486186851288941322263),(1771,1035926881885814886),(1772,128653464830058),(1773,1053929183887450155),(1774,1117019163639873575),(1775,1085495067438088337),(1776,1396163716931960863),(1777,7969961829223145488518),(1778,175929444237344),(1779,175925887229977),(1780,11437247068317056942099),(1781,1121531013564604623),(1782,968367938397724810),(1783,9187311814154826997899),(1784,117657408553039),(1785,131953811923116),(1786,8855373998671816433804),(1787,9187406391946964574286),(1788,972895731106341011),(1789,9187577548526832779416),(1790,1067467472507240593),(1791,6936696433977169379421),(1792,1121528812259319953),(1793,116558769823885),(1794,117658348552278),(1795,29058629657),(1796,129207314800721),(1797,13208805619304965660710),(1798,117658348077135),(1799,7896048723000072126550),(1800,574474002033364362494009933969),(1801,1067482319538487503),(1802,120410416038027),(1803,1914089222441812010),(1804,1058466873409659027),(1805,8560329705972183736487),(1806,120410483581067),(1807,117570471193471488694116358),(1808,1121530463808970936),(1809,491551),(1810,129206509478058),(1811,1085496716705767594),(1812,64684172933940255078326358),(1813,1085496717511073962),(1814,8966135553199758000274),(1815,8670987648569691422859),(1816,432),(1817,321),(1818,4026925088),(1819,117570471175457090184601610),(1820,131955220676639),(1821,3858184104722370473047683692431122950143557650),(1822,1085496718316142761),(1823,103915124400186),(1824,529893348768813499840763961478),(1825,491552),(1826,1558295504352665629),(1827,112443752355270242096021554),(1828,416),(1829,32989308665882),(1830,14765433011),(1831,136905506914492),(1832,117661569302559),(1833,503637843795665278203456558679590902759458),(1834,1058470171944542394),(1835,133050571571231),(1836,170427993702441),(1837,14351864145615215804422),(1838,16616688732437931716369072554770653190),(1839,13356510125706502266939),(1840,2028404385075001391855655121469450),(1841,170434436194342),(1842,1414189110893436978),(1843,262474119626695491017844785186),(1844,1121529913650503862),(1845,8892294512816187121750),(1846,136903694655641),(1847,819734302857355287),(1848,15839207605),(1849,111829881547431942942285874),(1850,134156258082877),(1851,6752197464743073595478),(1852,9187559539074045223080),(1853,8892294528756957757471),(1854,5030567456313671398602503425875994),(1855,262471398731836522570574807046),(1856,134706483798251),(1857,3468397761254389964825),(1858,8633778846318163615771),(1859,131955221053552),(1860,238048294338592),(1861,927828394455941254),(1862,23690354720),(1863,62128581632032),(1864,13466420430076284846086),(1865,15052993575241854238749),(1866,1053962165746786371),(1867,123616354679154344234074141),(1868,435578046712659140037342409975701514223645),(1869,69823804974949733592563880),(1870,28413151371728746969301023),(1871,13825605663),(1872,113262181204026),(1873,113262180384799),(1874,8043708243427744768027),(1875,56825306493165181198278796),(1876,206716307021912),(1877,1121528813870317752),(1878,8043744286519219970071),(1879,7674768860558251925640),(1880,1121528813870252237),(1881,423388397919535130),(1882,8117346603139205382289),(1883,8892262983769364078737),(1884,61057137229684885674885254),(1885,6863008500583537827867),(1886,66498483964537087903039633),(1887,321263112565330333312722423503567937839244),(1888,10604478497),(1889,55617266144289887205113992),(1890,8117382631936224346265),(1891,8080601732130087682126),(1892,1085494517749383337),(1893,1121529913650028701),(1894,65288783476248604570755222),(1895,720655664368648241),(1896,7674566196924947456136),(1897,4243174508307478405146),(1898,193138594659056679163395129350),(1899,113260301500449),(1900,8634098644228005576842),(1901,1121529912375025817),(1902,206716307046487),(1903,64684505060910222651138134),(1904,1121530463137374361),(1905,1288061931101593622),(1906,75263491412736369298186390),(1907,1080962878159519856),(1908,113260167282721),(1909,111829881506892948957519927),(1910,594245071879327059109264850984),(1911,9150670525388523765776),(1912,9003105606937009922230),(1913,8744535901644524716168),(1914,122407096840672632358789126),(1915,65288783422209257534333078),(1916,282282369144097637601349091334),(1917,2028466291749516082574179912728582),(1918,851283145991282856),(1919,156546505898354161178027518096747805097990),(1920,120410617389210),(1921,1693419987257720905),(1923,98967926169768),(1924,128105185681579),(1925,837755296490463263),(1926,13208386729564038815799),(1927,1094495670428688586),(1928,119860593147994),(1929,66528238878807),(1930,113648177709826069249294394),(1931,481936841134981146),(1932,8966099522201434030248),(1933,1080992565912535083),(1934,9150548929847785488473),(1935,131951596797985),(1936,10604445729),(1937,86871888822305),(1938,8855473044873370263623),(1939,1117005967486820430),(1940,508958440845598752),(1941,119860592590879),(1942,136903694672053),(1943,871584749913088801010831032352),(1944,465519862336850895076083253388),(1945,8670987648569691291786),(1946,9187573047673702678696),(1947,126457662455839),(1948,9187573047675984478360),(1949,1085496717980680364),(1950,127007485648977),(1951,708167596529302829294913052694),(1952,8154384211972057038987),(1953,126454441230369),(1954,1085494518219399313),(1955,708167595791243879977809338390),(1956,136354006147224),(1957,1022435325195247754),(1958,9150666051479267893455),(1959,1040450275608486038),(1960,128101225578584),(1961,9150553451042148909206),(1962,544997684231782488),(1963,927825093705998360),(1964,17115838919443833611031624328637726730),(1965,1040455771018895529),(1966,8670987639219748421766),(1967,65289853522526062416937096),(1968,1080981568514555993),(1969,8486466158036507517062),(1970,896339318646771018263444283420),(1971,9150422813659686715424),(1972,8966104026349407748235),(1973,53198934889711963091337350),(1974,128103306305670),(1975,1117024663345430617),(1976,1117010367815032890),(1977,34156102417216048789192733),(1978,9150679553479170785427),(1979,166033839439910),(1980,102264782405665),(1981,12282167329),(1982,114363102224523),(1983,131953677172766),(1984,711649014735487009),(1985,846807208674009653027745235014),(1986,134155184078957),(1987,779210707002671249),(1988,55616380669045303061651592),(1989,48362825755862776908226697),(1990,6899793937529910116385),(1991,945858186396508249),(1992,21476384800),(1993,3959676957),(1994,123314123368391716492607554),(1995,1117014218320576540),(1996,64983231206553371181047834),(1997,92487031332919954129707026),(1998,203417369329699),(2000,1630433364417265706),(2001,1089988765688938585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc43d488fd1559 0x3c1648c84231222 0x3e7e338834716b9 0x28d27d2cf050789) (w 0x122c7cf4fa78206 0x3e9c7c78477091a 0x1acc29a8fa509aa 0x14d61b1800b128a)) (q (w 0x20c26bacd751461 0x3e7e0f181e515d2 0x13ac7cf801b08a1 0x4ec25484a7074e) (w 0x22346bf882488a3 0x3c0c41e4d7f9092 0x306c06d80d50cf6 0x306e754886f1062))) (q (q (w 0x2ba41a384ed1471 0x35fc284824b140e 0x3aa43d387631836 0x143428587a911fa) (w 0x28e61b384c5155e 0x21e44648b1d1045 0xd9c71682ab1472 0x2464754850d08a2)) (q (w 0x1cc447e8693155e 0x25143d48679098a 0x155c01c800b0276 0x28e6409838288a3) (w 0x35fe25d8c1b92ba 0x3e9425f84d51f4e 0x155c4a286b3141e 0xf141b1853508a2)))) (q (q (q (w 0x285c55d896688a3 0x246447e85090846 0x3df255dc7a9155e 0xe8c1eb85c112ba) (w 0x3e9c7c784bb08be 0x12fc26284d50276 0x17444a28abb0d66 0xd8c29a8451078a)) (q (w 0x14d64e48d7e88a3 0x13547b887b3146a 0x20cc1b38f05097e 0x28d64a286b3078a) (w 0x1c9c3ea89c91471 0x245c5ba84230292 0x1cfc72f866c96eb 0xe0c230848d0eea))) (q (q (w 0x1d8c5ba850917a2 0x2f4469f4d7f8f4e 0x2dd46bf85090e7a 0x4ec7d38f8f06ce) (w 0x28d47d284c509aa 0x11441e289450d66 0x24cc51c4a3586c6 0x315c5078e8b16eb)) (q (w 0x12fc26283670276 0x155c22883c51f4a 0x364a51aca3506c6 0x34fe79d8a0904e2) (w 0xf1451a83630ab2 0x397e2628aba9aff 0x3c0e0f781eb1411 0xd8c1e28e5f0275))))) (q (q (q (q (w 0x10dc5344e5f946a 0x3dd451889890ba6 0x397c2368c5701fa 0xf1451a8d7f1e06) (w 0x10dc51c445188a2 0xed44f74a358702 0x105c1c688969aff 0x17fc2c383a50ada)) (q (w 0x16b41da85c7116a 0x108c125854d0ed6 0x246445b87530ec6 0x22d455d87a90f4e) (w 0x4ec26288bb10ea 0x2aee1b18451078a 0x246472fc42314d1 0x1d8c12585ad0b8e))) (q (q (w 0x34fc45b854d0f4e 0x22d41e2855910ea 0x102c1e14f059176 0x3e9c41e8d750e1e) (w 0x3c1426a84cd09a2 0x251435988410072 0x1d8c2d885ad07d6 0x22dc125854d0f4e)) (q (w 0x22cc45a88bb1a7e 0x21d41e28559110e 0x28cc6c7866c8e1f 0x3c1607e8aaf0a12) (w 0x3c1425f85351a65 0x16b42e3870f01fa 0x34fc45b824b0a9a 0x22d41e287a70ec6)))) (q (q (q (w 0x2aec45d855910ea 0x3c4a228c36308a2 0x2d741a386710c56 0x131455785090a6b) (w 0x1bc45ea470f8276 0x2abc28488bb9222 0x12ec22f8c1a9577 0x12fc26a8fa71f1e)) (q (w 0x1c3c4a286b31576 0x2d761b18451078a 0x2f5650482711e75 0x140c7c7851f0e39) (w 0x1c76262813b09aa 0x267c60dcbd10705 0x4ec1b3871d08ba 0x25143598abb098a))) (q (q (w 0x3c165ae8363078a 0x4ea789c933083d 0xd8c28184690a6a 0x1c7229acb5d1e0a) (w 0x4ec23484b70206 0x2abc35984bf098a 0xd8c29a8509128a 0x1b2229acb5d1e0a)) (q (w 0x24cc20b471d8116 0xfc61f887489e0b 0x12dc27d845d1835 0x135409d8367153a) (w 0x4d455d84bf098a 0x11441b183c50a6a 0x2b4057862888a3 0x1c3e1b1870e953b)))))) (q (q (q (q (q (w 0x33fc0f6804b1445 0x2d7454e870f08d2 0x1c3e29a84510aae 0x12455dc5d10b81) (w 0xf1429a8f030096 0x18ac48a470f8e1e 0x2bc0b686251f1e 0x14d438780ad014e)) (q (w 0x1ec2228cb5d08a2 0x206a29ac1cf039a 0x29a2387c8250306 0x16c41dd881b0876) (w 0x205c361824b0b8e 0x1d8c40f89c1104a 0xd8c69f81bd0f4e 0xf141b389ed1e86))) (q (q (w 0x3e324e0c55908a2 0x206a5aecec102ba 0xe141c681bd18ee 0x3c843d4872f1f06) (w 0x3d6260dc4c513da 0x52c1b5834b0692 0x92c1558ae9140e 0x207c2ab88251c5a)) (q (w 0x18f45a74f599032 0xe346ab84a50586 0x362c605881b1396 0x205c7ac85d1189e) (w 0x131460d8ea9037a 0x3c844f681ad0276 0x1ea439789110f22 0x2c52161c0391e86)))) (q (q (q (w 0x10ec51c4b4f8876 0x104c31585669837 0x142429e853f0cda 0x255455985b10b8e) (w 0x28c440d84450776 0x1e44412824b1836 0x1c643d387631222 0x28e2209c81f0f56)) (q (w 0xb0c08785679b86 0x27b479083c51f02 0x306e22883671d82 0xc1da814d09ed) (w 0x206c34f843b082e 0x207c408881701c2 0xe141c9838d037a 0x131425284a706ea))) (q (q (w 0x2cc222846d0276 0x24416480e90172 0x1e9c39789af1836 0x3d0c08983630f52) (w 0xd9c79089ed1d82 0x270422883c505ee 0x43c55d8412829b 0xb0c07b81bd102e)) (q (w 0xf147c082310092 0x3d0c76089ed1e42 0x2952118c45116ba 0x2b405380af1f1e) (w 0x2d7448887910462 0x11444e0814d06ce 0x8c60e3874a829b 0x206c21d83d5082d))))) (q (q (q (q (w 0x2092161c385071a 0x20a428f8d3f14ea 0x1ea43d387850ec6 0xf142ac8363037a) (w 0x5341b38f431d82 0xb0c57e441388a2 0x11a409d84c5037a 0x3b044f68f01088a)) (q (w 0x3a45e442c39e86 0xb0c7c0846f0592 0x3c841e2841306c6 0x11440a683671d82) (w 0x57c0ad8f808587 0x5341b38ec10586 0x12241c1414d88a2 0x104e2298efe8587))) (q (q (w 0x28fa228c38518ed 0x107446a89f3076a 0x1f444518d3f0876 0x1d8c1b1806900f2) (w 0xd9c41583c50f4e 0x53446d8559119e 0x1d2e21d8e1c88a7 0x2c7427b82ab176d)) (q (w 0x10742ab88d5076a 0x1f44451843b169e 0x22040a4806900f2 0x19e439c869306c6) (w 0xd9c41583c5128a 0x5343a688bd08a6 0x114c70a8c9c88a7 0x5343a683671056)))) (q (q (q (w 0x107451a83e088a7 0x228c69f89c18876 0xd8c03480790fa2 0x2c1b3882b078a) (w 0x28fe0a6855908a6 0x23544f98d7f0ed5 0x34ba52ac8db119e 0x2c7998a5501fa)) (q (w 0x20ac1b18c9d0ab2 0x28fc0a6845306ce 0x10ec2338a38947f 0x1a405c87d10166) (w 0x143c06387f1101e 0x22c473e8adf1d06 0x295645e8149037a 0x315c059849516e9))) (q (q (w 0xf1452a846d01fa 0x28fc1b188810592 0x5341b3882b08a6 0x5341b3882b193a) (w 0x155c1e98c9c94ab 0x295423786290a0e 0xd9c4158a3f0592 0x3612229c453029a)) (q (w 0xe742ac4a3f9832 0x141e98a031876 0x1704399825a94ab 0x11dc5364a758c06) (w 0xc3a55dc007157e 0x349c30f85830cb2 0x2bf631d8c6e8cb3 0x2d3e164846d0c51))))))) (q (q (q (q (q (q (w 0x140234ec69d0f79 0x123c0954bb7879e 0x313e0ae804e9837 0x2f2a637c1651909) (w 0xdba642c38107f2 0x29dc282469d8d3a 0x7bc6934d8587aa 0x19f61cc8c8f0cfa)) (q (w 0x156a5dbcbb71571 0x36b46144c8d991a 0x323e0638acc9853 0x2ae26d6c2af05f5) (w 0x232a70ec38108c6 0x319273ec869148e 0x141f04c6581f6 0x27540f74eff883a))) (q (q (w 0x3a941974f338aae 0x2eb60b48bac9eb3 0x188a5eec39b17b9 0x29e632f8a9f14f2) (w 0x1d1a7bac59b161d 0x10820b1c16302ce 0xd9443e416787c2 0x4c417580c49f07)) (q (w 0x92c3f540c58256 0x3e3e1fb83da9f1b 0x3e7e052814909e5 0x332a7d2c8f50e6e) (w 0x1f027d3c7e51a66 0x73c3e54fa9839e 0x3eb60de881e9f57 0x200a7d7c1bd1049)))) (q (q (q (w 0x248c4074fb18362 0x7343f54fb3814a 0x3ede0528aae9f6b 0x2946f380cd11d5) (w 0x16c45a384f091d7 0x1b8c1dd824b1cca 0x1cd605287610e6a 0x2a6a5a3c6391625)) (q (w 0x181430185a10baa 0x1fde1fe87f68bab 0x25fe0a4897f1f3d 0x29a26f3c0a51e2d) (w 0x1fda78bc3fd0806 0x2be27cfc3f70e66 0x7440d54af98b42 0x196c2ba86209f73))) (q (q (w 0x245a7dec4b51f77 0x3d442ff4fbf814a 0x3d4605288bd097e 0x22e25d7cbaf1565) (w 0x3c845574fc1852e 0x225c21488b89f87 0x3f1e0db88269f8b 0xd340df824b13e1)) (q (w 0x3a943ff87e1113a 0x2acc660880893e3 0x2943d389af014a 0x225c7d2881a9f93) (w 0x2943ad87fe9f97 0x12dc0638ac69f9b 0x3f240c18445104a 0x1acc3d389af1b9e))))) (q (q (q (q (w 0x39127e7c0a5128a 0xcbc22286e90e72 0x27c41a6824b170e 0x225c75287ff113a) (w 0x27c605289108dd3 0xdb41a68d2d1f65 0x3f245dc88029d4b 0x161c7528b87088a)) (q (w 0x100c3fb85ff051a 0x14244f886f107fa 0xd343fc4bb9814a 0xaac0638ae715d6) (w 0x14942458afd096e 0x1ba405283671772 0x2bbc3f046e99712 0xa4414786da95cf))) (q (q (w 0x2bbe17d807700e2 0x2943ff81c70eb5 0x25144ba8f2e9773 0x11147e44ea5814a) (w 0x3a965dc8ea5170e 0x22e4214829718d5 0x2945dc8ea51006 0xe14470880a98d7)) (q (w 0x11140c184b5027e 0x25147e489af0e36 0x238605283bb0f4e 0x23842228b871f69) (w 0x71c40148e19f92 0x2ee463588e11d4b 0x225c72287fe91c3 0x1ba428488e09773)))) (q (q (q (w 0xcc444f46e99712 0x3b5c7cc4331814a 0x23860528dcf1036 0x17fa635cec11f9d) (w 0x31ac4704f2f87fa 0x1ba63748f110a12 0x238650e80a90c51 0x68a374cb890dd1)) (q (w 0x4aa4cac0a5132a 0x1492635c0b901d6 0x2f0c2aa84031746 0x2d9c51c880a9e23) (w 0x26bc4ba8fcd1982 0x14941fe87a7128a 0x142457b84450916 0x2d9c45c4f99814a))) (q (q (w 0xdbc37c89751472 0x3e6444b8803069a 0x122c29283fd0a12 0x2e243748f1115ee) (w 0x206c21488269f33 0x3c5c24585249f67 0x2f0e2e88bc315ee 0x133456b8b290be9)) (q (w 0x14ac2148af10b12 0x20143fe880b100e 0x1ce46608bb9101e 0x24444a287410eee) (w 0x14941f28ea5014a 0x3c4457b84450916 0x3e642d485091786 0xa5c1b646e98dd2)))))) (q (q (q (q (q (w 0x1ba65c486e89653 0x12ec17480f1063d 0x26a457e85750eaa 0x196c35f836712be) (w 0x2ee66328635153e 0x155c1b3895f0c45 0x1afc31a8c651772 0xc7c5f38eb89773)) (q (w 0x3dcc4134bc3880a 0x31967d287f3104a 0x319440f8db90a59 0x47c7e5808f17b2) (w 0x15d425d80c70246 0x2f0c18c895f1352 0xba41b0827512c2 0x14943aa83fd080a))) (q (q (w 0x3ef4222846d0916 0x1afc7c78a9f0b36 0x5d428486350cb6 0x47e19186e91772) (w 0xd840ec82750e39 0xb841fe84050632 0x11b4292875512be 0x155c57b8ba30c46)) (q (w 0x2ee431a86bf023e 0x2ee476083230dd2 0x47e5c486e90646 0xd8238ec63511f5) (w 0x1d5463c82e913a6 0x122c35f86350646 0x2ee674788b891f7 0x1c7457b8b8911f5)))) (q (q (q (w 0x47e37486bf023e 0x29a2374c68f1409 0x3bbc3cf471d97da 0x18a4315863d0c96) (w 0x161c2ce85750c42 0x12fc64b8a390bfe 0x111425e8bef0922 0x150c7748fc90856)) (q (w 0x244455789750f22 0x149420184bf128a 0x124427280f10a12 0x2abc76080a5023e) (w 0x294284811f097e 0x13967888f168857 0x100c272842b1ea1 0x47c2488bef0a4a))) (q (q (w 0x23ee66587e08857 0x11142a588e114c9 0x23ec1dd8ab30b62 0xc8c4c48fb50496) (w 0x1d8c28484bf155e 0x3f0c1b380a50f4e 0x148c25f85091312 0x2386215811f014a)) (q (w 0x3e9a3b0c7610d85 0x148c63488e11312 0x10ae08f85090856 0x2bc4470c1c71015) (w 0x23ee0528aaf1dd2 0x202446882971705 0x12fc28488fa9787 0x2b9a632c11f0856))))) (q (q (q (q (w 0x2abc4c48f1f15e2 0x47c28480a5097e 0x10ae63285230856 0xb8c1b08275192d) (w 0xc8c5a185571352 0x100c1fe86350eaa 0x47c21584910a4a 0x1a4c39a8f5895cf)) (q (w 0x1cd612587490e82 0x150c77484291e3d 0x2f0a632c0a50a8a 0x12fc5738c650e6a) (w 0x12443aa834709ba 0x142408f842b0c6a 0x4fe09f8b508e6b 0xa3429283fd192d))) (q (q (w 0x12fc40181c1151e 0x12443aa83470a12 0x10ac26e87e50c6a 0x2a3c7e080a5023e) (w 0xd1c25f850915cf 0x70431a84910eaa 0x1cd426e87e51006 0x2e24052811f0856)) (q (w 0x6ac0d68a8e8e6b 0x25fc05a825b0092 0xb8c3128445168a 0x274c1468d950482) (w 0x29042d085bb0b82 0x18d425f832312ce 0x4fa4bfc0a5068e 0x734547413f814a)))) (q (q (q (w 0x4fc3e9880b052e 0x12fc4bf8c650e82 0x2941a384dd0c6a 0xd1c25f8ae6827f) (w 0x13743f288030382 0xff420183f7027e 0x18d424887550a4a 0x47c21585090e6a)) (q (w 0x6ba08fcb89014a 0x203c415886d0272 0x1eea09fc0a50fe2 0x351a215c7c9041a) (w 0x12fc60047359bf2 0x21ec7b38aaf1566 0x29324bfc0a510e2 0x294a573c29f0542))) (q (q (w 0x5640f74b51899a 0x300612f83449787 0x32925e1c15d1785 0x2944bc4c65852e) (w 0x1eec06687b092f3 0x332e7bc8dca98f3 0x372e245849115ed 0xbec1068dd51045)) (q (w 0x2943d4868d15d6 0x37e61b38ea09bab 0x3ae6465820d10d1 0x36aa777c1cd1d1d) (w 0x122c24b8c23153e 0x2b0c4bf88169847 0x21ec4a28739038e 0x2d424bfc0a510e2)))))))) (q (q (q (q (q (q (q (w 0x6f42a38545084a 0x148c4c48b87102e 0x60c04e897f0ff6 0x11143a087390a56) (w 0x2acc48889451996 0x21dc284849f1102 0x60e052887110f6 0x244643d8557175d)) (q (w 0x1f743a483471c0d 0x124426e85450eaa 0x1fec0e38509097e 0x3a3c43e497f814a) (w 0x1fec0e3897f1626 0x24445c486350a12 0x182428481830c6a 0x60e08f887110ea))) (q (q (w 0x133426886fb1d31 0x1e4c3a482990536 0x21f42c48b67194a 0x20c428483e509ca) (w 0x2204437887710e2 0x3c4443c87fb038e 0x14923c9c0a5023e 0x60c78887931b96)) (q (w 0x244616f83508f27 0x29023c9cb890f25 0xdbc13a86f90d22 0x350c738834706c2) (w 0x71c35f8a7b0ba2 0x18d428487fb12fe 0x1e4c7348b89014a 0x337a0c1c11f0306)))) (q (q (q (w 0x34c71d469186ca 0x3acc1d684cd135e 0x245c55787a70d6a 0x1ffc40d8139014a) (w 0x1e4e44c88971146 0x2943fb828d15a1 0x25fe14382fa8fef 0x29433c8ad10dc2)) (q (w 0x1fdc2928afd0556 0x19e60c183651d82 0x202a3fbc3650305 0x26bc2148fb31586) (w 0x1e9e05287a7122e 0xa6414d834f0d05 0x1bec71b837306de 0x2d9c296874900de))) (q (q (w 0x209446881390852 0x1e9c42488c11012 0x2ee23d3ce951d82 0x3b043c987a71d82) (w 0x142424f86790fee 0x1a4442e46798c12 0x1bfa33cc1830cf2 0x1dc0388097099a)) (q (w 0xbec17f858f0a8a 0x1be40bb8a8112ea 0x8341b986f10dea 0xd947604691814a) (w 0x250454086f48f27 0x226c2c4885d1b6e 0x3bb23d3c8a3113e 0x1514295834f099a))))) (q (q (q (q (w 0x29437a874306de 0xe8c0118aa48a57 0x12fc47d47438976 0x1a3417f80c70e86) (w 0x296c148828f0a56 0x232c1068691051a 0x230c426888f1016 0x1e9c1f2850911b2)) (q (w 0x14ae3d385091d1e 0x2194434858918c9 0x13943d3852b10da 0x3c442848dcb0a4a) (w 0x13960c187930cf2 0x2052295c1bd1055 0x2e242724679837a 0x1a460528ab089cb))) (q (q (w 0x1c720c0c1811049 0x8cc617471d8ba2 0x1e9e2488c228e87 0x296c0e28bd912f1) (w 0x16846ae8dbc91f7 0x2d0c2ab89a90f3e 0x8e404788fa922f 0x7642cf8dbd1be6)) (q (w 0x36d47778dae91f7 0x25e61ac83551dce 0x23ec2ab83331351 0x10143fb891712f2) (w 0x19ac1aa835907fa 0x1e9c3aa8525068e 0x139431a81830a12 0x26a477e87548f4f)))) (q (q (q (w 0x18d40c185571b96 0x365479a48fb89ca 0x122c3aa8359122f 0x2a7c18d88fb1f7a) (w 0x60c3d384dd0d7e 0x2a3a3d3c4e50c6a 0x29425f8a5b038a 0x23ee2d085fe838b)) (q (w 0x23ec3a1808b0389 0x2a7c26e87f703b2 0xd641fe84051b2a 0x14941a3866b06aa) (w 0x60c2848dcb0eaa 0x1e9c19c8f110c6a 0x37e40c1cb8909ca 0xd8c0c1411f823e))) (q (q (w 0x372c355411f823e 0x2ce20c1c11f15ee 0x2940d141c5814a 0x129605284a48347) (w 0x1512272c0a50a91 0x29427a4545814a 0x13ce05284f289eb 0x151a278c0a509e1)) (q (w 0x2942a14547814a 0x12a605284a88a87 0x129a255c0a50955 0x29427b44a7814a) (w 0x15260528a8e89ef 0x2baa3a1c0a51521 0x29448a47a7814a 0x1ea605287a88fef)))))) (q (q (q (q (q (w 0x1eaa48ac0a51289 0x2945d547ab814a 0x25e60528ae8928b 0x2ea235ac0a50d69) (w 0x2945c84a8f814a 0x2a960528c4c9523 0x330248cc0a51231 0x2942db4aaf814a)) (q (w 0x2ac60528bfe8b6f 0x95a484c0a51211 0x2944864257814a 0x6be05281ae921b) (w 0x1daa503c0a5140d 0x294694476b814a 0x2b460528e9c9587 0x32e2574c0a51d65))) (q (q (w 0x2947414aeb814a 0xcae052832a9673 0x3d525a8c0a51da5 0x2945634b91814a) (w 0x2ea60528f46958f 0x2a5a491c0a51245 0x2946404a97814a 0x536052814c9757)) (q (w 0xf12421c0a51085 0x29479443c5814a 0x2ee60528ca2975f 0x2b7a3bdc0a50ef5) (w 0x2945814adf814a 0x6ee05281ba9607 0x22ea3adc0a50eb5 0x29422948bb814a)))) (q (q (q (w 0x114e571866c814b 0x20525ffc7310951 0x257a611cdc71852 0x265c2554c298606) (w 0x68c47a8dd0932f 0x31360288190985f 0x133e26784d30e0d 0x762269c2ed063d)) (q (w 0x17ca632c08900b6 0x1d043bb854707e6 0x4146634c81885a 0x3106620865e9947) (w 0x197c187836315c9 0x1094286854695cb 0x32e60648688994b 0x3306002800b0211))) (q (q (w 0x48420384030331 0x1bfa090c4e30706 0x1bfa04ec47f013a 0x2b32243c4870126) (w 0x31940464cc788d6 0x167418a8bbe98cb 0x18fc5894bbf842e 0x2d0c13c8ac09997)) (q (w 0x34a66e18dc499bf 0x12dc3318b1f15c9 0x45c04981a2963f 0xc6458f40938192) (w 0x32ac4064b1f89ba 0x6f441481ad038e 0x4ac5f780869abb 0x1d026d5c18d0312))))) (q (q (q (q (w 0x371e2a18dc593e2 0x6146e5cdc3010d 0xbb43384dd1817e 0x21c150818b148a) (w 0x2126fcc08d1af2 0x2a24634818b0aa6 0x37e46e1843d14d6 0x36ac6e8812b0252)) (q (w 0x16c6f9808c8aa7 0xdb41a3819914d6 0x19ca6e8c12b0252 0x6140c3808713ea) (w 0x1bec3bb8dab1ba2 0x235c14b8e3113e2 0x55439f802d0aa6 0x73c3e78d5d0356))) (q (q (w 0x7343f781c7101a 0x154e0d681bd1052 0xd241a582b51cc1 0x1b841b682fd05fe) (w 0x22444628e310df6 0x1cfc01c80c710a2 0x7343f780e701da 0x235c14b81bd1052)) (q (w 0x46c05f8dca93eb 0x35745c481909abb 0x5541b2887f13ea 0x39c076873f00a2) (w 0x1f3c1b3886b0aa6 0x73c41487ef101a 0x6b40de81cd038e 0x1cfe2628dc68aa7)))) (q (q (q (w 0x27d60c88bef0265 0x35760958bef011d 0x6626d5c4230e7d 0xef427a40818102) (w 0x66409380869b8f 0x1440aa8190824f 0x12fc2a988ba9b97 0x7347214dd18922)) (q (w 0x374446d84df0fde 0x12442498671068e 0x12ac260845a9ba3 0x26bc278445b8952) (w 0x113c348472d8e5a 0x381e398852e9bf3 0x19c271dc44f09ed 0x3986320865f05d2))) (q (q (w 0x13da741c0b51055 0x3a442e747378e6e 0x3a561fb83dc9d23 0x1074044804700c9) (w 0x2b042ee8b5e80cb 0x1952044ca410c06 0x21f232ac0890bf2 0x31b43314b5f856e)) (q (w 0x3a767be804e9d33 0x18945ad82e31e31 0x160c2ad822d1c9e 0x3ace710859b0afa) (w 0x3a1645b8e651d09 0x107c5f28eff0749 0x93c1238e909da7 0x3a4603a844a848f))))))) (q (q (q (q (q (q (w 0x21a2776c2b70601 0xd9409d4eef86ce 0x3bfe5898af69dfb 0x11c2788cbed0bfd) (w 0x156c5fb44718d56 0x18fc57146ab8ba2 0x2fde2ef8c0295c7 0x4cc09880251c81)) (q (w 0xc74019896b047e 0x8fe2d08af90542 0x26cc5828c090ab5 0x1e742a34c038b42) (w 0x3ea44eb86f912ea 0x17845ad84230f82 0x332c6da85df19be 0x1e7658986411806))) (q (q (w 0x1e744998d611685 0xd94573479d9996 0x1d8c1b986c31f02 0x27744f88e490de2) (w 0x29146eb854d051a 0x3c00680091b62 0x171c2ef8c6d0c82 0x259c2ff86630cb6)) (q (w 0x16aa720c9b30c0a 0x1d4c3b1856d0836 0x29142a687a91c92 0x1e7c6d88dd71352) (w 0x171c2ef85d11b2a 0x106e72085a10b0e 0x161c3d487531891 0x1e7c4d48a450a9a)))) (q (q (q (w 0x375c50487751b2a 0x3c00680091b66 0x291672085a11b2a 0x19bc339863f197d) (w 0x106e20d8a451a1e 0x3002522c44f09e5 0x29941b28def02e6 0x17e43aa848b0112)) (q (w 0x267c5c485dd0ba2 0x7fc7208bfd1656 0x190432f82e905c2 0x275c34e40898836) (w 0x1944f886f10a6a 0x197c17486711712 0x3db404485f90c82 0x39c4720841b1cda))) (q (q (w 0xba416786550f4a 0x390420d86410cbe 0x22622784aa80cb 0x3efa032c79d00c9) (w 0x19421d842313da 0x106e4bb854682e7 0x17e65f68ae31265 0x197a32acc2f10e9)) (q (w 0x2b1c32a469d85d2 0x114e6f584528cab 0x1940b98ac78a12 0x16846a7866482e7) (w 0x2e246e68fbe8ccb 0x1994211843b0d3a 0x3efa332c66b0cd2 0x10ec332835f0d52))))) (q (q (q (q (w 0x2fb22fcc5f90846 0x17e422946658ba2 0x2cf2032c065158e 0x19b2229c5bb07ea) (w 0x15145f98183133e 0x14241b786f912ea 0x6fc612866d068e 0xc646a587e10ffe)) (q (w 0x3cb46da85df0cbe 0x81c56145f995f2 0x16c41f589990522 0x39243b1824b0d86) (w 0x19ca103c6130562 0x177c5048f9f04e2 0x1ea43c282068cd7 0x22842a6883710e2))) (q (q (w 0xe0c335889d06c6 0x36d4131889b0bce 0x18fc3158af91e5a 0x1e742fc86350ab2) (w 0x12e444a420780ca 0x1e9c1c280c70946 0x1d4c32d85870ada 0x185c31584450f52)) (q (w 0x1e1444d82b70c26 0x1e74103885d0f52 0x301c6da45f980ca 0x21c46b0867306b2) (w 0x228431f86410bf2 0x398c25c45f980ca 0x22546db85b7070a 0x11143d4868d1136)))) (q (q (q (w 0x21743ce862b1562 0x1a7603288a1040e 0x1a74227899f112d 0x194450862b1562) (w 0x36dc2b745f98bf2 0x226c2fc865b0b0e 0x1e7410387a90ea6 0xd6416645f980ca)) (q (w 0x39b46fb80b1184a 0x18d453c86210c46 0x1a7603282070d7e 0x1a74450854d0bf1) (w 0x19444d85a90aae 0x267c74a45f98f3a 0x17442dd804d142e 0x1942fc889d1412))) (q (q (w 0x29e61fb83828d3b 0x370c1468fa91c69 0x36d42d088fb1a6e 0x29e4339834704e2) (w 0x16ec34e86410c7e 0x17e444e85d11412 0x352c774469d80ca 0x39c41a3836f1b2a)) (q (w 0x302435f86351a86 0x22742e8869d0ab2 0x1944f886f10bf2 0x6d44e145f98f3a) (w 0x6d4475469d819a 0x23ae14b8b768f3b 0x15b24e1c9cf0f55 0x6d45554ac78716)))))) (q (q (q (q (q (w 0x2be639884aa95c7 0x16c25bbcd231c91 0x180a5f9c1e303ce 0xd947064c018876) (w 0x30261b28e04980f 0x2072617c02d0119 0x6f409d8c4986ca 0x29fe53f87aa997f)) (q (w 0x25ca5acc02d16b1 0x1ad24b9c03101e6 0x3bf440e8cbf018e 0x357c2704d23826a) (w 0x6140954d4f9712 0xcdc70280851a9e 0x4ec70780311dfa 0x353e691831d0466))) (q (q (w 0x21a6afcefd1c09 0x6243398d5f193e 0x353c09480bf030a 0xcdc70780311a46) (w 0x3bcc36940318276 0xc82691c0bd030a 0xe0a6a7c65705da 0x357e05e86d30bc6)) (q (w 0x353c6af81210251 0xfc404741218926 0x14245f7818d0a8a 0xb465f81210ce2) (w 0xc419b84bf1c1e 0x348c09541218276 0x4d465f81a3018e 0x348e0168d229abf)))) (q (q (q (w 0x4cc0cc82ed1c51 0x151c28486711a46 0x32fc1468c2f0846 0x1bc43a08373005a) (w 0x32fc0908d5f0d5a 0xc477e8337103a 0x48609d8e0f005a 0x68a0c4c1890ce5)) (q (w 0x4ac063837311d2 0xb409a8cbf0312 0x353c33748e99c1e 0x6360c68672985f) (w 0x31c5628423010e 0xcdc09a881d197e 0x4ec707802d1dfa 0x4a2691c4bf0242))) (q (q (w 0x23a46178d230312 0xc477e8337103a 0x48409d8e0f005a 0xa340c680848063) (w 0xb419b81210062 0x3b7a018c13b1c1e 0x75c018412186ae 0x63605c81908313)) (q (w 0x1745f48bb91161 0x32fc2728423010e 0x32fc746803303ae 0x30be65f894091d3) (w 0x108c691ce03010d 0x30bc37c897509ca 0x8cc4748133017e 0x23a601981d7197e))))) (q (q (q (q (w 0x242c3a486fb185d 0x75c474808d0846 0x232474c81d0066 0x23a44568e6b1cf6) (w 0x207401981fd03ae 0xec16c8c6691d3 0x1b8417e82ff0032 0x14242a3852d0e92)) (q (w 0xdbc1a382690326 0x1a247ca4c2f86e6 0x6401d809b02a2 0x68c17e82ff0a8e) (w 0x1be4356817712ea 0x13342118c2f0de2 0x31c458808d09a2 0x4cc095831d0466))) (q (q (w 0x32fc442883b114e 0x75c0be832310be 0x62402080330442 0x4ce47484bf103a) (w 0x20740a8c9351ca1 0x2fc6918133017e 0x3bf401981d70266 0x22b474788948267)) (q (w 0x13a0c4cdc3126a 0x2e44b8825314f2 0x16c0c78195017e 0xc402081330242) (w 0xfc4046431d83ae 0x142425f8bef0a8a 0x10ec603889487e3 0xa3414b808d115a)))) (q (q (q (w 0x1040eb8cbf16c6 0xbd409180b291d3 0x23a41c184970916 0x10140288971058a) (w 0x1b4c05e8193031e 0x1040998121063a 0x30ba091c1d70062 0x1d2437d83730522)) (q (w 0x107c72842f58a8e 0x20ec45382f50846 0x207442f8cbf110a 0x142401380c71dfa) (w 0x75c01881930246 0xbd602081330242 0x1b4c02d8151010d 0x207417a80bf017a))) (q (q (w 0xb40eb81331dfa 0x14240c441518246 0x1b4c02d8195010e 0x75c65f80bf017a) (w 0x64c1f8812a8313 0x48c01681510312 0x1040998121197e 0x3602018c1d70062)) (q (w 0x15d432d412185d2 0x7f40ff82a48247 0x196c26986628267 0x6263b387aa82a3) (w 0x1afa17ac28705fd 0x32fc6be431d97d2 0x101665f8b6287e3 0x24d4269c7870839))))))))) (q (q (q (q (q (q (q (q (w 0x25c631d8a3c91d3 0x1a1253ccc090081 0x10a42724c0785b2 0x1b9e0ff86e69813) (w 0x24922cbc2290b2d 0x1c6c48a492593e2 0xe0c20a8d4c985f 0x8ac4b38e6b0b06)) (q (w 0xd64369859d1c7a 0x285c33783f706aa 0x39ac7024c678ba2 0xfc445681fd1c7a) (w 0x17441ac8bec9a47 0xd545f64d5f8ab6 0x156c2e88d5f0da6 0xa342c389009abf))) (q (q (w 0x180c2ff88b11203 0x18ac6918d5f1686 0x32fc2e0836518ce 0x156c2e880410ab2) (w 0x17fa633c3f1115a 0x2fb4480c6031202 0x32fc36986411162 0x22b42e8866f0c56)) (q (w 0x16747884d2387e2 0x22b42e883351a46 0x357e020825507e2 0x10436983551a45) (w 0x156c6af8c669a47 0x108c48c4c678ab2 0x101614684049abf 0x12fc48c4d818c0a)))) (q (q (q (w 0x239e31f88e69b67 0xc44008e971d25 0x22c44828adb06de 0x229c148828f11ce) (w 0x370c65f88851076 0x2d8c28483f1115a 0x3efc4f887410de2 0x37c42118cbf1232)) (q (w 0x10ec53c4031912a 0xc61f888ad0062 0x259c12a82371a45 0x22b40208a091482) (w 0x9560188c6707e2 0x16aa473c28d16c5 0x14241dd8ab30c16 0x190c6b58671114a))) (q (q (w 0x1b4c1c1892506aa 0x22a44da8ec91162 0x171c2ee85df1e1a 0x101430286030b0e) (w 0xfc4456885f0082 0x247c4558031115e 0x225412a87ab0ece 0xfc46c088ac84ab)) (q (w 0x1b0433744058062 0x182e65f89010c56 0x2e2440085271891 0x35ac32188a50ce2) (w 0x229c2ef86d306aa 0x182c45788851076 0x22c42ce80310082 0xfc445684050b36))))) (q (q (q (q (w 0xe0c2ee860a8c87 0x16742cd88b10c86 0xc41f888ad0082 0x1d4c3d4460b880a) (w 0x1eac48f8e0a8c87 0x834202858704aa 0xc430588a910be 0x9561dd8a7e8063)) (q (w 0x370c3e1841b13ad 0x19cc48085090846 0x18ec4588405997e 0x177c6128d430c56) (w 0xc41f888ad06b2 0xd04281441b8082 0x3584202460b8c3a 0x18ac31a863b1162))) (q (q (w 0x101601883f1115a 0x122c27d80af08e5 0x11cc5068e508c3b 0xd1412f800b009a) (w 0x2074312848b0c3a 0xc4338841b06ca 0x104202866f0ba2 0x294a30ec3f1115a)) (q (w 0x1e9c34884d101a6 0x200409c8ae91f6e 0x267c5c4847b114a 0x142465f88a70706) (w 0xd9440e860910be 0x101433786710806 0xc4020861d0556 0x8cc5358c968d83)))) (q (q (q (w 0x22c42d08dbd1366 0x187416386d30d82 0xfc445684050ce2 0xc620d80410062) (w 0xc4020c3471c85 0xaac17d4031997e 0xfc6321856e858f 0x26423e803f0dfd)) (q (w 0x1ce45748aaf164a 0x4dc35a8915002e 0x10167df8fb7075a 0x106e26084c30e0d) (w 0x11f637887911559 0xe3430ecbff1229 0x9a416e89e28d83 0x24c08b8227002a))) (q (q (w 0x1072049c11906e6 0xc54773422798aa 0x24c1b742dd8622 0x14bc227872c8127) (w 0x6260c485b08da7 0x14bc2548ead103d 0x22e40a4887c8dff 0x1f0e57a8e308e5b)) (q (w 0x20060fd85df1395 0x17e241dc2b712f1 0x16ac446485f98d2 0x250244ac37706f6) (w 0x22a671886fb0aa6 0x154c458cd7d11ad 0x22bc5c387ee9203 0x12344c784c509aa)))))) (q (q (q (q (q (w 0x19cc5bd862b068e 0x17443238553142e 0x3e8c2a249259202 0x1be43f78975170e) (w 0x20344dd87af1522 0x21fc2a985210916 0xe0a406c50906ca 0x2a424c7c5751e5e)) (q (w 0x3c428f87ef1376 0x263c28484bb1732 0x34fc4928559101a 0x24042e883650c8e) (w 0x1bec4eb87ce8fdf 0x15145a687491b86 0x20343f788af098a 0x154c2e889250a12))) (q (q (w 0xee428a47ef9202 0x16bc2a3847b04aa 0x171c2118dc31142 0x161c30086051bbe) (w 0x1ae438487890906 0x1ebc1b7834919d6 0x1d8c47e87cf0e82 0xa3c14889f10df6)) (q (w 0x39243d48843051a 0x234c5b1824b1c62 0x154c42888c50fde 0x1456480836510fe) (w 0xa342c38d5f0c09 0x154c384cb631246 0x145628a84bf1202 0x108c2848cb50705)))) (q (q (q (w 0x12fc6e889191f6e 0x1f3e28a88db0aa6 0x38c456186e115dd 0x231444888d30496) (w 0xf723f7c20d10fe 0x1343358673133e 0x282479d85bb17aa 0x156446687ef0ba2)) (q (w 0x102c1b3886b06ca 0x145446d87cf0bf2 0x1aac69485fe809b 0x102c0268ccb0b36) (w 0x145446d87cf0bf2 0x14563478afa809b 0x9c633982710b79 0x1362a9804d1161))) (q (q (w 0x2d9a2a9c55316c5 0xd24341468f8a12 0x1e9c0d08e37065a 0x1aae71886930db6) (w 0x24cc4cf8c47142d 0x1fbe1e98e2e8f9f 0x203649c80c70345 0x2b7a428c3f51765)) (q (w 0x134414486b819a 0x145628a8de4809b 0x20a6520823712cd 0x39da43fc2970be9) (w 0x1994520489181e6 0x22be531812c9143 0x202458c159031d 0x18fc1c140818106))))) (q (q (q (q (w 0x325a466c65d0107 0x131c3d848db97de 0x3edc65684a69203 0x106a492c7a90e5e) (w 0xe34044498f8d12 0x26d61fd8d688113 0x26ee5f28be90211 0x3d5a09ec13d116d)) (q (w 0x123423b49cb839a 0x294e645865f13c7 0x3b044f6815d1899 0x2144f64a63835a) (w 0x32346934a79835a 0x140298f6a94ff 0x2ab61c081669523 0x18e618986391c41))) (q (q (w 0x3884755849309c5 0x2ace06884a8955f 0x1082577c0051ec5 0x3f425e49319262) (w 0x30da57ac39908da 0x24d420f4b258a36 0x277e4ef894096f7 0x1512167c63f059d)) (q (w 0x13142724bb3898a 0x309622e8b6897ff 0x192624c10519b5 0x1892032c40b17ca) (w 0x3b02633c63b08c6 0x3cc0774c8d9e02 0x325e31a862081df 0x2efa656c51b17a1)))) (q (q (q (w 0x74c6e54bbf8542 0x32162018c849a47 0x2a424dcc9b9176d 0x66c79f4a9183f6) (w 0x165e2af8596976f 0x8fa59cc1b71671 0x1774339423f83ae 0x2761bc809c9a53)) (q (w 0x104a37fc49f0dfd 0x1964566441386f2 0x91e0f182468cb3 0x5326b4c1c70eb5) (w 0xe6432c414d8c8e 0x2c7e07b8b1e8cb3 0x36726c0ca171d65 0xe142554dcb89ba))) (q (q (w 0x37462cf85569b9b 0x37be1ac83551b29 0x37c633884031a85 0x7ba6fbcdef0ce1) (w 0x29bc25e8165073e 0x24aa702c4691ed2 0x24d43d2492b873e 0xcdc33485029c17)) (q (w 0x327e64f841c866f 0x13dc27881351bfd 0x38361dd88749bff 0x31021edc3f507b5) (w 0x3eea4ddc00b1376 0x3c242ff4c418c6e 0x170c2e984530c06 0x5d4021819888a7))))))) (q (q (q (q (q (q (w 0x524438417582f6 0x18a2707c81b112e 0x1e7a714c46d0596 0x26a47278b1704fa) (w 0x6b40ca8ec09c5f 0x101628784049c7b 0x1ed2720c45316d5 0x20ac3ea88271212)) (q (w 0x9f458b49099046 0x3ac7c44e519c9e 0x39de4c48c6a9cd7 0x33f2059c0eb0165) (w 0x5d40c94e7b8c7a 0x3a361c684a482eb 0x29262828a490a0d 0x9ce2dd82730b89))) (q (q (w 0x1b4a747c36713d9 0x107420f83b5070a 0x3a5648284a68da7 0x208a74bcf25113d) (w 0x1702759c86501ba 0x2fbc65e4bbd977a 0x3443f44cbd8922 0x3b7e74684a710ca)) (q (w 0x23ea779c42910f9 0xdec77c45d38ba6 0x4aa47dcb1903ce 0x189277cc02d03aa) (w 0xb0e31e8e4d0586 0x1e7c6ca88570705 0x296c71a42c38586 0x40e0818da29dfb)))) (q (q (q (w 0x34a65c48d290705 0x12fc2628d9d0275 0x22c605c88b09b47 0x12ec25b857915c9) (w 0x4aa2bcc0f70632 0x1fea175c13105d6 0x36e443a81391b9e 0x2a7e31a8a9e95cb)) (q (w 0x11f26dcc34d0ffd 0x92c5754f098996 0x27f450a89bc9e23 0x1f224dec7830dca) (w 0x218278bc7d10b12 0x2a7c48b4ebb9d76 0x22f453987e49e3f 0x6c440548a5914a))) (q (q (w 0xa5c2f941b1904e 0x9dc04382a69e4b 0x20ac26587d484ef 0x3ca60e787d0854f) (w 0x1f4269dc0071a75 0x37a2797c80f03a6 0xfbc2d54de981ae 0x176413843e787ce)) (q (w 0x2a7c174891684e3 0x2a721f7ce4f0d7e 0x136c25b4f358aaa 0x33bc6f14f3f88be) (w 0x27aa6f1c45f10ae 0x1d8437849eb8a42 0xfdc4c2811e8ec3 0x3d1e2ee86730a36))))) (q (q (q (q (w 0xe0a7a8c9b1023d 0x114a7a3ca6b1e8e 0x3bc432f44539762 0x1f4e0e387d29de3) (w 0x153443c4f55839a 0x35144334f5790f6 0x3d6626289189a8b 0xe0a7b1c24b1279)) (q (w 0xec42434c339866 0xfbe72883ee8763 0x121e2e88b7f16d5 0xaa46ad822b1b75) (w 0x2dfe2c48f0c96d7 0x3da631a831d1bf5 0x259a7b9ccf10705 0xff42804f7d8cca))) (q (q (w 0x1106234844112a6 0x6527c7c0ed0355 0x2c02880c305de 0x3e560a484f685df) (w 0x270c2fa4f99889e 0x3e7e244812a9387 0x22cc4628d91114d 0x1292453c5630aba)) (q (w 0x296c5b148c5898a 0xa5c3bd8f429b23 0x6f4413477b8a56 0x2fa23bdc77b1f47) (w 0xb9c1718e4d1962 0x18d46f842e79cda 0x1e865f787a09963 0x1e8433683ff18bd)))) (q (q (q (w 0xb4c18e86bf0c6a 0x30ea173c00705ce 0xb9c18747a18792 0xb9e18c80f306c6) (w 0x4bc32f849b0705 0xc64079893117d2 0x8617380210052 0x33944138e1f15c5)) (q (w 0x213443e8ce906ce 0xa5c3f6888f1186 0x38c45b186b30df6 0x2aaa014c013122a) (w 0x4ea097cce91cba 0xa61b180210052 0x213443e812f104d 0x4be3f6888f1186))) (q (q (w 0x19da173c59b1911 0x5cc2ef865711b6 0xa44147812f0012 0x2d8c4a08347051a) (w 0x4c18983171c86 0x245435980210276 0xd8c2058e310df6 0x161c79e8baa825f)) (q (w 0x189232bc2971912 0x24c41c184630c6e 0x1fb2185c39d0616 0x195c46dc82717d6) (w 0x2fbc7908503026a 0xc0c32f84bf09be 0xe0c23186370c4a 0x2754498813b0846)))))) (q (q (q (q (q (w 0xd8c1ce83671a3a 0x156a185c30b05ce 0x2c441ce830b1406 0x2f1432c8aba8617) (w 0x2c4410d80051e96 0x3d8439688da89bf 0x270a32bc13b104e 0x847908657052e)) (q (w 0xd9c64485870846 0xb9c18584df06c6 0x168400442e793aa 0x4bc0b8865d06ba) (w 0x267c31f8d0f0912 0xd8c00382cf02e6 0x134c20580211ef6 0x217c769412f86ce))) (q (q (w 0x102c0b984e30702 0xb9c010812f06ce 0x12fc103412f9892 0x847bd89190816) (w 0x3124014812f0846 0xa40108f7a8053 0x24d442884188043 0x6b4016839b129a)) (q (w 0x3b0a014c0f3157e 0x1244040412f8622 0x21c49a80bf0256 0x206610805b04ea) (w 0x25cc60580bf09c1 0x3b0409780810012 0x3a3c016802906ce 0xa60798021035a)))) (q (q (q (w 0x2eaa040c48f1f3d 0x4145364207852e 0xa60148f7a85cf 0x29dc1e580551d39) (w 0x15fc11d8d7680ab 0x8f611e85a68477 0x38140b2816b1a25 0x19a4312430b94de)) (q (w 0x12cc50e431198ea 0x365415444199a36 0x386c2bf44d39b2e 0x14e40128cda89bf) (w 0x2fbc55a45a79a4e 0x195e08f8f511266 0x31d22d0c5a11d31 0x18d464b862308da))) (q (q (w 0x236e0e98b488cb3 0x13c232cc6591c9d 0x117c615494d92fa 0x48c25a497d9682) (w 0xe0c62084b48247 0x36344244aab97ca 0x19ca55ac1e303ce 0x1c1a55fc3590bbe)) (q (w 0x3edc48c850b084e 0x24544ba8ca5099e 0x2fae1488b629757 0x50c35a809909ed) (w 0x234a620c9150e72 0x290430182851f42 0x10741da87ab0ece 0x22a446b843b051a))))) (q (q (q (q (w 0x13472b8c150aa6 0x154e26a8bb8809b 0x237a265c4cb1565 0x142445d48a989d2) (w 0x133e65c84ce91a7 0x247246bc3af0b2d 0x9a41d684cd05be 0x23f41b789230c9a)) (q (w 0x24764f886f10f52 0x1e9a559c2371921 0x305635a8e43064e 0x1bf4159844d0c2d) (w 0x26643b6876f0cf6 0x9ac11485eb0b9e 0x2b0c1d5803f0036 0x1e0c3d5891f1aa6))) (q (q (w 0x15340c483eb1c92 0x11362e38a688567 0x34e22e7c5bb0fd5 0x1e2c62145eb985e) (w 0x30be2468a3c8edf 0x237a5b0cb610099 0xef62618541077a 0x1c6c1c686c10956)) (q (w 0x21fa621c9150e62 0x1fc42cd87ed1396 0x21fe2c185871dba 0x1ddc3c889cb8fd2) (w 0x13ca62fc9f11886 0x13d2648c53d0942 0x2b0a65cc8df0a7e 0x27926f8caeb06d6)))) (q (q (q (w 0x130429e84f100ee 0x143441e49e58986 0x2546484e058a16 0xe3474689e50956) (w 0x128403b8c429c37 0x245439887391c36 0x22a645485429887 0x109429f8b931079)) (q (w 0x1ce44ba88a9084e 0x111e1c68447122a 0x1f7c3eb89150e36 0x112c0264b938fce) (w 0x152c213853f143a 0x8341c285731152 0x6ac3ed8135097a 0x1c080836706ca))) (q (q (w 0x11140d687e70fae 0x27ee06389fa8897 0x11141b38a310fb6 0x38c437085650816) (w 0x2e4c3f1844b1e42 0x24544ba87390e36 0x1dc79087ab123e 0x310c57b87e28897)) (q (w 0x1f5c2b2844b097e 0x112e20584450fce 0x25e4102834b0db5 0x13c1208df115d6) (w 0x237c1da84ef00ee 0x13be01c89150e36 0x13ba46fc2ef1a45 0x1f7c1c28abd0846)))))))) (q (q (q (q (q (q (q (w 0x1f6c1b28f790fce 0x3c840aa81ad06ce 0x13be3e9853500a2 0x554691849505dd) (w 0x22c559803685df 0x12d41778bef010e 0x1114002805109de 0x14d43e9844b0fd2)) (q (w 0x1f62277cf21035a 0x12f41cf8b939956 0x3c843e984ef04fe 0x112c3f48445035a) (w 0x386e4fb88da89df 0x1c41de8efb1151 0x1d043f387d700ee 0xef648a871b13e2))) (q (q (w 0x128c43f820305fd 0x1fa420583bd070a 0x1ddc71886e10896 0x1f8c3ed89f10f22) (w 0x10342a143bd89de 0xe1c33d8e0509e2 0x279425384a5003e 0x1c43a087310e72)) (q (w 0x132206c9f1122a 0x34940d5444b9962 0x1f5c3ec8091081a 0x3c840d687e70fbe) (w 0x9462f87e289df 0x6ac063827f004e 0x1f9c3eb84ef0026 0x13be79081ad0816)))) (q (q (q (w 0x13443fc2b70f4d 0x386c0638195023e 0x1f6c27788db00a2 0x139c0d68f2106ce) (w 0x2bec3f644ef8816 0x1fac33985c70ba2 0x1ce428484f70776 0x27c448a86910eee)) (q (w 0x2dda277c4ef026a 0x1bec59449e5856e 0x123457b4c5f9c62 0x18041c1859d0926) (w 0x25543f54cb18cda 0x26dc65885c70ba2 0x102c62f87ed0542 0xd1c5c487ab0ece))) (q (q (w 0x317e1af835d1b5e 0x103415a814b1c95 0x1f7c3eb8c5f0fc6 0x3c841b387db0fce) (w 0xd947bc84ef068e 0x3c843e98367077a 0x52c34843bd8a6a 0x17455e44ef881a)) (q (w 0x1fa23f3c4391262 0x317e1c283990dd6 0x9fc177cbef05dd 0x317c25e841f096a) (w 0x1f6c22f8a0f0a96 0x2e4a658c36506ce 0x1e9455e805104fe 0x15342e74b93883e))))) (q (q (q (q (w 0x317c20a87e90ab2 0x1faa2e7c04d0732 0x1fa47b1893d1276 0x9fc68e493b9862) (w 0x24ec2ad855907ae 0x161c2e385cf0842 0x1fb414b89c31e4a 0x32c45c984230876)) (q (w 0x38c436787db0706 0x1eac48f89f10eee 0x25c22e7c7e706ce 0xf8420e843b1712) (w 0x3b5249dc5550706 0x10ec3f68f770492 0x15cc1c28393083e 0x24ec3f4820d1bd2))) (q (q (w 0x1f5c2a58eeb009a 0x1b3c3f084e70fbe 0x1eac48f8e310dc2 0x1323ebc7a90f0a) (w 0x1fc436983398672 0x3554211853f0a82 0x1fac2de85c71e4a 0xa5c7bb8f630482)) (q (w 0xf82369c7db041a 0x3adc20e825b1412 0x24ee3f384e70876 0x3c9406385410951) (w 0x35ec0a985c70356 0x2af41f087d900b6 0x107c20e89d5070a 0x25c60d68f210fce)))) (q (q (q (w 0x10547bb85bb1f19 0x171c2bf857d0406 0x108c4e18f250b0e 0xa5c36987e912e2) (w 0x386c3eb893b0fda 0x3de43f385cf0fc6 0x1f6c0e781bd06ca 0x27c43bb8e310d9e)) (q (w 0xef43f089150e62 0x14d479087d306ce 0x23a21dec4e7035a 0x179c28f8f01185e) (w 0x2f5c63744159ae6 0x10ec34a87d90706 0x6ac3f384150fda 0x386c1de87e502ae))) (q (q (w 0x14d479087d306ce 0xe344e54415835a 0x111466284ab070a 0x1cc478080c70fc2) (w 0x27c448a87770f22 0x34c22e7cf2102ae 0x6aa369c2b7144e 0x6b479081570b9e)) (q (w 0x1f8c70d83bd0fca 0x14d479087d306ce 0x9fc0d54415882a 0x147c61288de8b9f) (w 0x1f940ab84150b9e 0x14d479087d3077a 0x33fc0264415835a 0x1fb406888688b9f)))))) (q (q (q (q (q (w 0x1f5e5f686028fa7 0x18a402647e38bba 0x1f9622784f08c53 0x1c3e40f8dcf0e1d) (w 0x11142a5860f0c51 0x24ee28489bc8c1f 0x2c5a4b6c96d0099 0x2f946574971823e)) (q (w 0x272e69d804c937b 0x21f44a381b11c69 0x337c5a384d28363 0x2af62c98922944f) (w 0x425a3c0d10829 0x15c0ca4b93839e 0x317e6c188d080af 0x20ec15b82890f85))) (q (q (w 0x26ae4d5804c8f87 0x132490c9211055 0x1824169446988d2 0x18f631e804c85a7) (w 0x132311c6230099 0x189402646218c42 0x15562aa804c8c4b 0x132322c6090c89)) (q (w 0x18242ad495792ae 0x186e30d804c8ab7 0x13230fc61f0099 0x182416846198c32) (w 0x11de304847685a3 0x13231ac6350099 0x117c026463b8c76 0x118e231804c88bf)))) (q (q (q (w 0x11d2233c4670099 0x182423c44758c12 0x11be237804c88f3 0x132236c46d0099) (w 0xb2c02646378c6e 0xb26164804c8597 0x28ea3c7c6090f1d 0x18242ac4a3b8c12)) (q (w 0x28963048a248ab3 0x13258bcb170099 0x18245cc4b219642 0x2a6654c804c9733) (w 0x1325d1cba30099 0x214c026410f821e 0x215e42b804c90a7 0x13259dcb3b0099))) (q (q (w 0x18245e94ba19742 0x307e60f804c97a7 0x1325e5c6091795 0x315c0264c27984e) (w 0x2e563048b9498af 0x1325e8c60917a1 0x33bc0264c6f9986 0x330e678804c9963)) (q (w 0x13263dcc7b0099 0x344c0264bf597ea 0x33c6685804c99df 0x13207fc0ff0099) (w 0x18245284cff9a12 0x26a64d4804c94a3 0x132684cd9d0099 0x18246c94d0b9b36))))) (q (q (q (q (w 0x34966a1804c9a27 0x293a507ca0f0099 0x36f40264a4f8c12 0x287650e804c9a77) (w 0x13260bcc170099 0x2f1c0264a6f94de 0x350e727804c978f 0x13235fc6bf0099)) (q (w 0x2e04026445788ae 0x2c36586804c9703 0x1326aace2d0099 0x33440264d839cd2) (w 0x364e740804c99a3 0x363a0e5c1cb0099 0x2adc0264d8f8c12 0x35ae3048d6a956f))) (q (q (w 0x1326cdcf390099 0x2d3c0264d499a92 0x1e8e3d1804c969f 0x34fa57ecafd0099) (w 0x18246424d3f8c12 0x32b63048cac990b 0x35d255dc6091575 0x182452a4d758c12)) (q (w 0x2a7654e804c94ab 0x13208fc11f0099 0x3c3c0264d9d9c3a 0x36f6765804c9b5f) (w 0x132540ca810099 0x18242384dcf9e32 0x1ee63dc804c88e3 0x13264bcc970099)))) (q (q (q (w 0xc7402649b39366 0x2e765ce804c863b 0x30da305c60b0099 0x18e40264c378c12) (w 0x294e3048a528c73 0x322a592c6091649 0x372c0264c8b8c12 0x319e633804c9b97)) (q (w 0x278a53fc60914fd 0x2bd402649e38c12 0x316662c804c95eb 0x132524c6091491) (w 0x245c0264e1b9ca2 0x387678f804c922f 0x132716ce7b0099 0x2a7c0264e2f9c5e))) (q (q (w 0x368e6d1804c953f 0x132714ce290099 0x195c02642c38586 0x393e7a3804c8caf) (w 0x13232cc6590099 0x3da402649eb93d6 0xc2e185804c9ca3 0x13272bcf350099)) (q (w 0xc440264e5d9ee6 0x2aae555804c8623 0x132304c609114d 0x25f402644198832) (w 0xfbe1f7804c914f 0x1324becde30099 0x3cfc0264a95952a 0x1106220804c9bc7))))))) (q (q (q (q (q (w 0x132734cef10099 0x25c40264cb7996e 0x289e513804c92e3 0x21f2026cedb0099) (w 0x15e44b54947928e 0xc6458f84dd0af3 0x2c7e2a68d8c92d7 0x19cc33885dd1ad9)) (q (w 0x1eac2a68e169adb 0x39ee44d889d1c2f 0x1d9c12a8dbf0b59 0x131445e4dbf8f56) (w 0x219c12a885c9d03 0x18e42ab8b0c9d1f 0x21ec2db88789d33 0x20944df86c29d3b))) (q (q (w 0xb7c5bb4eb79046 0x38c434982b11cca 0x2840bd81949d97 0x5ee722880e8143) (w 0x39e2722c5891aa5 0x3c3442c4e7983fa 0x314276ac87b10f2 0x14247db4c51885e)) (q (w 0x3bc62f18d4a9db7 0x3eda1dec1cd0779 0x10a43bf4efb9a6a 0x3c6643f88689e1f) (w 0x1fda78fc2b71bcd 0x3b6a79ac6250c56 0xd9440a4f39897e 0x3cf63fc8f390366)))) (q (q (q (w 0x12b420b8baf10b9 0xffc1fc8c1d10d2 0x2f9425f86730bba 0x177419588689e7f) (w 0x2a144344f47868e 0x24641958e350846 0xd1c7a3866d0ca6 0x2a165f284bf1e7e)) (q (w 0x218479fc50f1f6d 0x70479e84bf150a 0x7063fc84dd0fb6 0x22ea7a3c4bf1f6d) (w 0x71c4368f51897e 0x7063fc8f3d0382 0x1fe40e3875b10b1 0x390a0e0c1c11e7b))) (q (q (w 0x2a2c5e54f69838e 0x2ae42448bd29517 0x21b42848f509ee7 0x3dee61b83829ea3) (w 0x3dec7c6c041059d 0x35146a84f7b8382 0x32143a98b4310ca 0xc44318f730f52)) (q (w 0x217432388690382 0x3dce65a8c689aa3 0x109c382875d1aa1 0x216c4318f7b10ba) (w 0x3d447b985110a26 0x12fc272842310d2 0x14243fc850f10c2 0x30dc2f38b6e8a23))))) (q (w 0x144c5dc886c8a27 0x302442e8c371866 0x14240e084bf0a22 0x7063fc850f10c2) (w 0x14461c083cd1795 0x1fe40e38dc50381 0x383 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,136903090692231),(20,113811735502881),(24,14362787926),(32,1548320),(34,1040418382992457758),(38,1121515066619011186),(42,936862535705043083),(43,66497856833787026402918539),(48,923333041904107668),(49,544755279439118145865691332752),(50,1121528812796502220),(64,7859263322892843270280),(65,16712114380),(68,103367400792108542871592982),(73,3568508561317665567577733187623580626793447434),(78,2028471242300489109506482273075206),(79,916177787583101432530488442964),(80,4462669911486872350414054800588938),(82,1117019163707261062),(89,64987511238522682488291475),(90,1121528809910419486),(91,134156593750204),(93,64383048328715367900954771),(98,534854175943384603354314457224),(114,118477903405421912725274630),(119,824242854582894622),(127,120410214711410),(129,968374535332282392),(133,963870386419859607),(135,968391028410359922),(143,995415378846400626),(144,136904768463029),(145,75264635322574959376261330),(147,4462667441651496664702395689869452),(151,55315034689386229911437448),(153,16107610289),(157,14362820694),(158,916146359274931756155043266610),(159,708176662587380121594640662619),(166,126456119214201),(167,1338782645162543749576811622776838),(168,9187523502580377649304),(177,8855279415932480438384),(179,8634058125027982229642),(184,66499000698567076326113426),(185,9187564034978701623374),(186,4462669911486872350414054800654482),(187,3383607),(189,104581233684353502224728123),(192,8634058098081557733406),(193,8486497689285307326670),(196,58830449360938),(198,66496823744058005826723980),(209,1288047087694594070),(210,120410818969754),(215,10551785325185745502233),(216,8855274911783164182576),(221,1585329197147217937),(224,8006706668891752079414),(225,1085482420772519966),(226,544999332760977440),(229,1058472919582482546),(239,80273610948643),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(248,2312459644814741140348005534531618),(249,14905419600110310195234),(250,92918531571846),(251,95117554827398),(252,99515601338502),(256,194621209362531),(259,508963938403745824),(263,255045873673483131460744527882),(265,50180425894264476946820392258879422498),(270,100066833784966),(271,15436406921),(275,121510599196879),(280,702641815480746017),(285,9150666051479267647654),(286,136355549880457),(287,616566985314505793359047762065),(291,2271899778879121177442568313651206),(296,10994736881380184383498),(298,486447589735653418),(299,393241),(300,1058470170803527819),(301,102266125508746),(302,128655344107691),(303,128654404575370),(304,128655344099466),(307,901329760518984575619112189995),(312,129207784669357),(313,1058470170803470504),(315,8855374001421468041352),(317,7674696811761380884625),(319,968361341193633816),(337,8892371096002165842064),(339,9150296712869919252510),(340,1121528813870399654),(345,19109863487005265641663498873737625634),(350,11289920813158069854226),(351,289712427268387664956875931682),(353,8117544785713072242802),(355,170436315242534),(356,100617327632498),(357,102816350888050),(358,837769598330101906),(359,136903896244412),(360,819754100241612915),(361,837768498751094899),(362,1823994135250722834),(366,8855270421928506237040),(371,968389382498607239),(373,7969808679346279465096),(375,537329149327604165930271252619),(378,170427993694230),(386,1121523866068074712),(388,9187577545775973195927),(389,69823546725023105737212018),(392,66800900017501816283611250),(398,1121508469750571122),(405,7583793184),(408,131955220398112),(411,1103502319323422907),(412,1121525514999611506),(424,247606446115881701997610811420),(447,14499591248083033849922),(452,12684501024),(455,16617114724944771795730637837180223498),(458,15052930516600733884422),(459,12027736546106405347334),(472,136128400686889749762659555718424179056646),(478,10201292833),(481,12175256455500821782538),(482,1117024664419754118),(493,1053962173599563979),(499,1630361895557537869),(503,136903963377778),(504,57181517660198),(514,247615513354708236595070492701),(518,2028466291749479180071686413492242),(521,2332724718724998253256490438705158),(522,10200817688),(524,4685796232327918672635962653196402),(525,15052993573043837698114),(533,1035927979517337616),(544,8080642293117458972786),(545,131955691233424),(547,454634358045285810030827232482371725180961),(549,136902956515442),(550,1117025214175772781),(552,132505043869767),(553,8892389113699075989684),(555,136901815410802),(556,12470512451469814947858),(557,846853145309220564801958363154),(559,118211795902578),(561,120410819158130),(563,117112149532786),(564,120410953375858),(566,118211661160562),(567,120410684416114),(568,69521278381151396816339059),(570,963886882650996851),(571,981901281160478835),(572,981902380672106611),(574,15201202598604197003296),(577,13873626949019069382708),(579,8892389113700082729166),(590,73752592536779443454320793),(594,1540279456911474758),(595,1540279456911474710),(596,1540279456911376406),(597,1540278906820018198),(600,73752592532275843088703636),(613,12618117929805699014681),(615,16617155269953007911884985071055224838),(617,9187564043223227007144),(619,2434136767347830231678982132613144),(623,1044962122311057585),(626,193519952724000),(631,16617216154326368677114268363585241121),(632,1558296054712647754),(633,1558296054712647706),(634,1558296054712582170),(635,1558295504352788506),(638,108208048433055081740124230),(648,8670960626972396986483),(650,508966136822857760),(652,66196547657538609962229900),(659,34760307072599182939512861),(660,1540278906819895321),(661,136350046027809),(662,3394561215127013769238),(663,12618090910408166268998),(664,3813882065134531181969828853543102339344777250),(665,12765628834200420605963),(666,10201727009),(667,26599578080272879938953242),(668,8523413693780991590534),(673,193520221225040),(674,193520221224992),(675,193520221159456),(676,414379548256632864),(679,194620672491619),(680,194621209395299),(681,66528037044249),(682,129208120270962),(683,15705358563),(684,15436898419),(685,15705333875),(691,1117025214175805585),(700,75264155639668449299849369),(715,277330306866150144393750085666),(716,487304290122605574901487157182466651111458),(720,1121528812863619241),(722,119856968712225),(723,1040455773166624950),(731,517972787932479526),(737,129207784546474),(742,32947139713123221101887532),(743,1017933926738837618),(745,9187564045424129581225),(746,616566986015657720641381187614),(749,1058458625931321514),(752,132505379643537),(754,1099010266178748588),(757,481935193277063238),(763,1639371844329496620),(764,136905372663886),(765,990912328639144093),(772,1666451723256750181),(773,9039895508444775866482),(774,11437508310083813433366),(775,97863179329587),(780,134705409843314),(781,134705409581170),(782,48384350666774),(783,124808731189362),(784,134155586912370),(785,134155586650226),(786,134154512908402),(787,120410080534685),(788,124258908258418),(792,1675403390463148084),(793,1675405039931916340),(794,16712114290),(795,136905641074802),(796,9187564043223428407410),(797,16443416690),(798,16443154546),(801,359),(802,1117027411990839411),(810,86446239720617418101612566),(811,8892371096552592826482),(812,75263971190242110848024690),(816,9187577554574280941721),(818,132506923442364),(821,1085496717980836013),(828,100066161770529),(829,14351864145614343323654),(830,8523368657784717525126),(831,14499438098204019736582),(832,14647012050793696149510),(833,14315123789751604543522),(834,2312442300355490579888528234397714),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,3449143),(839,1585388572453232672),(840,50583642456090),(841,3547451),(842,114363102060679),(843,3186959),(845,3186967),(846,247724370334834713),(848,950361788171845811),(849,3449113),(850,3514649),(851,3547417),(852,10470162465),(853,16616688732438838410733783526651543558),(854,3383583),(857,3514655),(858,17594266632214),(859,14499591230488700059682),(860,14794739135668052885538),(861,3187043),(862,3187015),(863,136903694680178),(864,463919145969901590),(865,1630362445917470779),(866,3186987),(868,13825720464),(870,3481903),(871,3547439),(872,136349643120727),(873,94912114339021036592750641),(875,4464580488581160943638),(876,1666447868322136114),(877,2028404386284037923462673126735878),(880,3547447),(881,3383611),(882,3416379),(883,1121528264315601077),(884,176479200444520),(885,1612345298024710199),(886,128656685744159),(887,80273610948709),(889,9187460452737296728210),(893,3547457),(894,14647165200672710262850),(895,846816880043695580120248672326),(896,3285347),(897,3318099),(898,14942313105852063088706),(899,15052993570294320398402),(900,132499272040480),(903,7018293144695921463864569297854494),(906,3383631),(908,3481935),(909,3514703),(910,1117025214511497404),(913,3187027),(915,711649014735487006),(916,911198831170329092483483123760),(917,3383639),(918,8855419042361449373723),(919,3449175),(920,3514711),(921,129206173704365),(922,65289927304997659861041304),(923,1292583126337929242),(924,3514715),(925,247616118703174372530829410332),(926,1035908187906162790),(927,66526628208720),(929,1585329197147226129),(930,508966137695428640),(931,1080944184179867760),(933,1085487920612253835),(934,1116972981198831736),(936,29922832695026112912244742),(937,3449191),(938,1098998170074448028),(941,3959685149),(943,30225580694797579968569362),(944,1445714861195280443),(945,3416427),(946,69823804902845404135481366),(947,3481963),(949,517972787932512298),(951,122115158912187275493933138),(954,1053922586415644778),(957,9150666050924947570721),(958,10551929453568162258970),(959,3246987288378746650656),(960,986406526565662867),(961,3416435),(962,3449203),(963,120410752016587),(967,1062974317032202355),(969,12550635553),(970,391851652568793113),(974,270246216292581401),(975,98968060395688),(976,8670987641972487307402),(977,1017933924591100018),(978,118211460325511),(979,3691397142),(980,420),(981,424),(982,4243215057748501389391),(983,175925820129309),(985,1116994972370542650),(988,9187496482084272898162),(993,517946396431826966),(999,1085496717511106767),(1001,8855256894083166822423),(1003,132506990379184),(1004,684627416971264024),(1009,132504910004400),(1010,12765664863547799822410),(1011,7637875372410832879761),(1015,1058470171944542347),(1019,8121122904),(1024,1117025214175510701),(1030,1950141653927059482),(1033,1117025214175772877),(1044,132506923434153),(1047,819735405792378934),(1049,837749804301860922),(1052,927821796849270862),(1053,517946396431958042),(1054,14315123807345938333762),(1056,981864992377716826),(1057,262161),(1059,977399330801057999),(1061,1414162721943052317),(1063,86871888756769),(1064,923349534779777160),(1065,124259646742642),(1067,124259109585010),(1071,1121528814138654798),(1077,3357573164031870754841),(1081,963872582959571002),(1087,63225878470678),(1096,824242854582894678),(1098,199027308986435),(1104,132506923270320),(1106,113648177610738079072419930),(1107,1040450275608486002),(1108,871610736320549318882520326214),(1111,66800678634040638034854036),(1112,56826413324833400894414988),(1117,120954399948832),(1122,1540297598853333062),(1126,136904768585912),(1129,66526695325728),(1131,277330306866190676790396420130),(1133,716158662482206859),(1134,1639370194860736556),(1135,4462655047742924050855373231497355),(1136,131951865233441),(1137,13893189713),(1138,126453501706271),(1139,1450016),(1140,120410752016529),(1141,62129386946592),(1142,1044962121573064870),(1143,1117019161626460249),(1144,1035930179346415677),(1145,1117024659184681049),(1146,10551947470165694996502),(1147,86447346669393529881427990),(1148,113813212446865),(1149,7261384920476589719399252239728646),(1150,3449209),(1151,544997684231733280),(1152,684626314170916880),(1153,3088753),(1154,136353804386393),(1155,3383599),(1156,74962256289177175332093982),(1157,193519952723999),(1158,544999334170386520),(1159,2892063),(1160,289708194589033360018655952924),(1161,3088695),(1162,428),(1163,1121495274805854322),(1164,5906235424),(1165,4464580496829713006630),(1166,20106683054458123760519787241464414240),(1167,3481959),(1168,1116979579207753758),(1169,8121024600),(1170,8080367507011749019670),(1171,1058466873409683663),(1172,968389932254576791),(1173,9150666051479267893383),(1174,14228791499),(1175,14228775110),(1176,13893214406),(1177,132505379938511),(1178,116562259992721),(1179,116562125742219),(1180,3547423),(1181,1032476752812825342963425402906),(1182,1360143716006101034),(1183,13893156945),(1184,21475762208),(1185,1080983767806247005),(1186,8296332496021207130562548075782162),(1187,1080966175620202557),(1188,13960339527),(1189,954876934013632657),(1190,1589821252104241226),(1191,7600896314770914394139),(1192,120410416398475),(1193,114912791191696),(1194,13355929156955451023419),(1195,842271545871089778),(1196,8043712770668483002454),(1197,282280554095039643588122443794),(1198,8892366588004559020166),(1199,837771247731761298),(1200,16375980203),(1201,2213875027614258954266),(1202,127558852329543),(1203,132506923630800),(1204,120410953375948),(1205,1121528263040491673),(1206,136903291977842),(1207,132506923581642),(1208,9187541518080613662834),(1209,6752269527285920596103),(1210,3514721),(1211,2892097),(1212,32438948806682),(1213,9150666051479267623085),(1214,8338896712343852466290),(1215,170427993702449),(1216,2580767),(1217,6862904954082770862138),(1218,1040449725382910154),(1219,120410416455834),(1220,119311441690777),(1221,134156258074829),(1222,4464634540572782411798),(1223,2028461339989100619057313886584838),(1224,391843407372533791),(1225,1896045683048497174),(1226,2029313002488157388822),(1227,1292580927314640918),(1228,33853944681719847509622818),(1229,2547999),(1230,7896026205551691227270),(1231,1810651),(1232,1117010367546597430),(1233,2892119),(1234,8855274911783164182555),(1235,986407080079843475),(1236,136904365719666),(1237,1062978720179241074),(1238,3209981194294905790490),(1239,3416411),(1240,127008023118031),(1241,136904768684146),(1242,111611974221965),(1243,132504909906065),(1244,1053963273782313099),(1245,616557917928204379865216016518),(1246,1121514518406955189),(1247,8633787858466026315806),(1248,614091105900292572028767182986),(1249,62129386946608),(1250,98416425255046),(1251,1049465722005749967),(1252,118211795427475),(1253,8486470661086043594866),(1254,131955288490128),(1255,3481969),(1256,264949393987766173110248816646),(1257,129206173802669),(1258,127007553347719),(1259,21475098641),(1260,6494024117452704669832),(1261,136351858475181),(1262,101716705247376),(1263,508936997818384416),(1264,409875946682949654),(1265,1103501769634365555),(1266,522480784196984887),(1267,206724629602425),(1268,1693419988063027285),(1269,117110606110834),(1270,10604380193),(1271,1035945575932575878),(1272,413),(1273,1117021362931564587),(1274,4239479217460481894408915371786376),(1275,963870386017198219),(1276,1085496717980688557),(1277,170434436587575),(1278,11585073225236054728730),(1279,129206509420683),(1280,129207784136843),(1281,129207314800838),(1282,202317723697256),(1283,58827899101234),(1284,132506923581610),(1285,1085494517682217105),(1286,120410416431258),(1287,1017931727581429874),(1288,15839494261),(1289,16376365117),(1290,14764908605),(1291,134156593750236),(1292,16443482316),(1293,120410953392330),(1294,8338874179505261527154),(1295,13651108582383788974135),(1296,111830102944390724457275474),(1297,14698561738),(1298,1117027412326383731),(1299,75264524642104469267742834),(1300,13651581469692323971154),(1301,14765490293),(1302,990912328639144083),(1303,8634058125027915120778),(1304,8486470663288824971398),(1305,15839494325),(1306,1117025214175764685),(1307,3984978645767349035034),(1308,1117025214175805648),(1309,1103499570611110003),(1310,1099010266179010764),(1311,1098999267841179804),(1312,132506923434160),(1313,14764843069),(1314,12765664863547799822362),(1315,170431214968882),(1316,8080637785666051260531),(1317,21139783712),(1318,837768498281513018),(1319,1117022462577901683),(1320,121510196109427),(1321,9187460449436949430387),(1322,8670956116773820227699),(1323,1058466323049865370),(1324,136903493386397),(1325,16107307057),(1326,136905573990505),(1327,127008023109834),(1328,120410953318602),(1329,8117409652433872838689),(1330,995413729243398294),(1331,995413729243439254),(1332,1117025214578606288),(1333,14564335804),(1334,968389382498336903),(1335,986406526230118514),(1336,14832787660),(1337,1693419988130127897),(1338,72846488553444473883279498),(1339,114363102093451),(1340,792720405232156705),(1341,1121530463741853912),(1342,1058466323049431179),(1343,8523364149784292188275),(1344,127243907139973097386860582),(1345,136905573728361),(1346,616560638564849485118009950240),(1347,15839494205),(1348,15839469781),(1349,8117553800061971415155),(1350,75264229273503114548084790),(1351,1504253408134668358),(1352,6494033124652429222027),(1353,113812742299787),(1354,986407080079573106),(1355,188030850195478),(1356,9187564043225643262066),(1357,810742502202261534),(1358,124255217016946),(1359,136903694557298),(1360,247725470517559318),(1361,100065222246431),(1362,846849518089030855946956030024),(1363,4243233078744013463607),(1364,120410617782426),(1365,9187518998432873807986),(1366,8634058128326718439562),(1367,9187564043225508806808),(1368,63779392733266),(1369,127006882013353),(1370,1630431714076123171),(1371,1099007517198532722),(1372,8634067138824709456076),(1373,8043748803866770071667),(1374,66528037503049),(1375,132505916629165),(1376,1121528813870252208),(1377,3221569574),(1378,3246987262537337356310),(1379,13208337187768711700553),(1380,3394610785512663023642),(1381,7933050324479871901834),(1382,1040449725517127830),(1383,13960339531),(1384,3394610784961363705887),(1385,129207784661197),(1386,129207784562893),(1387,1657386792527921231),(1388,1085494518957400233),(1389,1585333594590093344),(1390,126455716831366),(1391,409860003831472150),(1392,972895731106373811),(1393,1288077324264357913),(1394,8043618172539943247899),(1395,8892168412026620747834),(1396,50032946708506),(1397,32989308600346),(1398,118761685926023),(1399,1035945575932190859),(1400,62128581705807),(1401,1121530462130856089),(1402,8523364149785433104498),(1403,1035946675981140174),(1404,1932092074401251350),(1405,202317723697231),(1406,118211795632242),(1407,289712427268365160154757873716),(1408,13208413754460270772294),(1409,66196141802109452939427862),(1410,1121523315976634537),(1411,1914091969341636678),(1412,1040455771153162409),(1413,1121523315976364201),(1414,1121520564311597170),(1415,1044962122311319758),(1416,1040455772629557383),(1417,1121530463808970968),(1418,129206576603275),(1419,136905037152370),(1420,13208332681419566997559),(1421,129206576603341),(1422,11585037213481465954335),(1423,109412029908202684592807978),(1424,1121511768218574962),(1425,9187455947488468869303),(1426,986405980031524979),(1427,9150553451042149286071),(1428,21475762236),(1429,136905036882101),(1430,132506923425997),(1431,7302553858654636807934968194465862),(1432,1121530461929537689),(1433,1058466323049701515),(1434,1612416766616289350),(1435,1396163716932059167),(1436,50033617788953),(1437,129757070663794),(1438,8707921672962785788108),(1439,12322934004626561294410),(1440,1040450275608510671),(1441,1121528814205984976),(1442,119861331779735),(1443,684594975807381527),(1444,720663362091008139),(1445,123616539322239865447612450),(1446,8892393607397393498144),(1447,1017931725567844466),(1448,517946946456313882),(1449,87971601793047),(1450,120960038035644),(1451,1040449725516931207),(1452,7674534665130150518817),(1453,1121528813870096557),(1454,842260002139848737),(1455,8855274888140710928435),(1456,1058472919313989746),(1457,393248),(1458,134155184070813),(1459,1585329197416046624),(1460,14698561690),(1461,9187564045975429071030),(1462,2068998919981883390543564107759622),(1463,1121528264315863244),(1464,120960977551387),(1465,136905037144268),(1466,1117025214175805647),(1467,63779392602162),(1468,132506923532469),(1469,116562125701265),(1470,544757697290793403921059741836),(1471,108203325485551235583762487),(1472,1058472918307479666),(1473,409875948562153501),(1474,127558852821031),(1475,972895731106177177),(1476,1810589),(1477,15839232157),(1478,87971601760283),(1479,1666456664415027250),(1480,66528037625944),(1481,657604719695413281),(1482,1117022464725688435),(1483,21475328025),(1484,8043753311868605218931),(1485,972895730301067417),(1486,1058473471284396146),(1487,968361891486449817),(1488,1062978720179503218),(1489,124259244089458),(1490,1044962120432017577),(1491,131951999713392),(1492,86446239720610821031845910),(1493,123314123359377918959812633),(1494,1058466873409265803),(1495,62128313196576),(1496,1085496717980950733),(1497,1585333595462623264),(1498,500915750973232424705161973518060919259202),(1499,86446239810705903323439126),(1500,66528037503008),(1501,23689920544),(1502,8707921659766699933834),(1503,8892371075658583056529),(1504,129757137559707),(1505,1022419930287661190),(1506,1040450275608019079),(1507,124257364779122),(1508,63475173277808086433841299),(1509,8117553798412569755763),(1510,103367400792108542938767439),(1511,118761684885527),(1512,1117025213504659571),(1513,579422437386274564424498511987),(1514,1085496717980704954),(1515,14832853149),(1516,131955220938833),(1517,1040450275608092807),(1518,972895730904850567),(1519,1044962122311057576),(1520,134156593627341),(1521,1085496717980852429),(1522,136903762043084),(1523,1040450275608289415),(1524,136903761952921),(1525,335904),(1526,15839404220),(1527,14832836817),(1528,129207381868717),(1529,199018785882147),(1530,990912325082046578),(1531,132505916514461),(1532,136904768413877),(1533,134155184070837),(1534,136903963140277),(1535,1585333595127021600),(1536,1085497266461343889),(1537,1121528813870317737),(1538,129207381631133),(1539,2312442301262406305528384630046738),(1540,1585329197147611168),(1541,65288746528717261354746001),(1542,75263602025646816876478609),(1543,132502963167313),(1544,8043744303020015993031),(1545,9187523510829668040857),(1546,265742616732360726),(1547,136905037144178),(1548,16376365229),(1549,65289853522512868277403784),(1550,130306826453197),(1551,1121516718302879858),(1552,6494033124652764766344),(1553,963870386419859479),(1554,120410953392282),(1555,1121528813064970354),(1556,102266997989522),(1557,127008023150799),(1558,129207314809039),(1559,8855491118653964443852),(1560,1044962122311327951),(1561,1058466323519627468),(1562,995415378779332754),(1563,8117553798412234236019),(1564,129207784603855),(1565,1058470170803519626),(1566,136903694917801),(1567,1121528264047395029),(1568,409868250168680467),(1569,255045874595986991974619299873),(1570,1085497266528428177),(1571,1103511116020621519),(1572,118211393020039),(1573,120410080518298),(1574,66496823744058005491163275),(1575,7453326872378002735243),(1576,279804675123404140096965189666),(1577,13208413748962376736809),(1578,14832836811),(1579,972895729294139506),(1580,1121520566325100658),(1581,129206509478033),(1582,9187564043225576104141),(1583,9150666053128802877545),(1584,1058460275534569670),(1585,1085496716705767622),(1586,62870636653084270002315400),(1587,120410818887794),(1588,132506923507916),(1589,65289927079803932852248712),(1590,1121528812326559913),(1591,9150666053678626553970),(1592,136354006221005),(1593,86441553801713007995387935),(1594,851282596369686674),(1595,132505044304017),(1596,6715299469140554866704),(1597,1017933926604693618),(1598,1666430276136091730),(1599,61479228978961233119319965065135325250),(1600,1855545174051389472),(1601,127007486197895),(1602,1067473522573025395),(1603,13355924648406880313355),(1604,1044962121035997319),(1605,981904029939548275),(1606,986403777719517217),(1607,1040449725517127703),(1608,104575441104955036557066263),(1609,1896078671618916402),(1610,1040449725315375251),(1611,136904365981810),(1612,1121523315305160857),(1613,1414162721406165018),(1614,136353267253279),(1615,130306356666570),(1616,1121530463137489065),(1617,972895730905047175),(1618,1585317101915709472),(1619,12618090910408166268950),(1620,238047958810662),(1621,720663362091008147),(1622,1117025213437550707),(1623,136903694680245),(1624,124259378307186),(1625,1121530463473434833),(1626,9187564037178396377293),(1627,129754990026866),(1628,856755455849084218238610710554),(1629,238047958712342),(1630,132506722214105),(1631,14362001441),(1632,963857191877664907),(1633,1058472920589443186),(1634,116009685147786),(1635,8523382168583599734931),(1636,6973711533054328791094),(1637,1121528813870317781),(1638,6715331001493094449206),(1639,9150404803113427607606),(1640,1058472919582457970),(1641,70730204169238078947467402),(1642,508936997013028886),(1643,119311173279942),(1644,534855084593230290777869066390),(1645,118211392749703),(1646,113261912768566),(1647,1121528813870252205),(1648,132505044336785),(1649,123615100291544634567647238),(1650,1747451634491203618),(1651,1639371844329545772),(1652,175925820301344),(1653,1819509228529131554),(1654,819754099772031030),(1655,68312389450507019835555954),(1656,1121520564580032626),(1657,981904030141407378),(1658,129206643695786),(1659,188572150399007),(1660,32039412254177977467813894),(1661,120960977551507),(1662,134155184021661),(1663,559615093345517799776568885302),(1664,71032730812578762820239498),(1665,8117409653533988520083),(1666,129207784399021),(1667,14765400237),(1668,986407080079450226),(1669,1099002568590942322),(1670,113261911916561),(1671,132505111339181),(1672,120410752016538),(1673,1117025211356913779),(1674,238051180077078),(1675,411077715929231053555777610326019267510278),(1676,8043748777478558138458),(1677,1040455772025569414),(1678,127008023109782),(1679,136349106503711),(1680,226515771686944),(1681,8117283551094550700171),(1682,136905036890226),(1683,1040455773166624934),(1684,132505379766429),(1685,517946396431851546),(1686,1116978479696125980),(1687,986406526230118547),(1688,1396179110363324454),(1689,1117012564556595289),(1690,981886983817895994),(1691,132506923630768),(1692,12322906976431257542726),(1693,136904768422002),(1694,8634062630277010899082),(1695,9150670557277918281843),(1696,100065222451254),(1697,136903963148402),(1698,8634112154473641828406),(1699,65289927304997658451706002),(1700,9187559539074112217202),(1701,134156257697949),(1702,117112015798416),(1703,1103501218134016168),(1705,13208386729564038815782),(1706,8338910223695174844530),(1707,8892141388778314014750),(1708,188574365188184),(1709,1121528814205984944),(1710,4482848325663525781442146834940040),(1711,14026473504),(1712,16175177940),(1713,1058472916629209118),(1714,129207381893308),(1715,1080977172481056822),(1716,483357),(1717,9150670548479275081843),(1718,132505916637365),(1719,716156463526002742),(1720,3506207),(1721,129207314800794),(1722,569518312461471699435135221875),(1723,9150666051479267508390),(1724,8892267487368991449233),(1725,1062978719843827884),(1726,925728),(1727,1035945575932018763),(1728,5050924178894741219592257083687110),(1729,1121525515335155826),(1730,990912328505090187),(1731,1116991675178483832),(1732,8523413693231168536710),(1733,1058472370632253579),(1734,13355924648408021327914),(1735,9150688560678224183411),(1736,16107307040),(1737,134706081128562),(1738,124806650757288),(1739,98967590600871),(1740,1693419988130340967),(1741,9187496479883235885170),(1742,8634067138824910782578),(1743,990912328102273181),(1744,1044962121572728967),(1745,8080511648040630501465),(1746,8486430102296889712670),(1747,1396179110363324438),(1748,1121521114201645228),(1749,114907086028887),(1750,1396179110094872614),(1751,990912328974811250),(1752,1053941280395296874),(1753,14563278880),(1754,927840490828922958),(1755,1035941176207327271),(1756,927827290380279867),(1757,9187564043226314096808),(1758,1121525511442636914),(1759,69521277926230652866912298),(1760,837748702709407787),(1761,132505379938449),(1762,353),(1763,470967413034733159802024464445375066095622),(1764,1053944579600334891),(1765,9187464955233519591538),(1766,1540340479806816278),(1767,8043744285425212391538),(1768,1121524965713928361),(1769,7896044219949998620695),(1770,1035914785914806322),(1771,1035926881885814886),(1772,128653464830058),(1773,1053929183887450155),(1774,1117019163639873575),(1775,1085495067438088337),(1776,1396163716931960863),(1777,968391028141899890),(1778,175929444237344),(1779,58827831918618),(1780,11437373171306787553299),(1781,1121531013564604623),(1782,968367938397724810),(1783,124807254859944),(1784,265735470309449754),(1785,131953811923116),(1786,8855373998671816433804),(1787,1099003118413635752),(1788,517964540790104090),(1789,9187577548526832779416),(1790,1067467472507240593),(1791,856711332602670283501880361034),(1792,1121528812259319953),(1793,116558769823885),(1794,14315123812294747291714),(1795,15827824379233628250182),(1796,129207314800721),(1797,968390482009923719),(1798,8043618144497229717562),(1799,8043708259925788049435),(1800,574474002033364362494009933969),(1801,1067482319538487503),(1802,120410416038027),(1803,517973337956999210),(1804,1058466873409659027),(1805,136903963025522),(1806,1121515066552057970),(1807,117570471193471488694116358),(1808,1121530463808970936),(1809,491551),(1810,129206509478058),(1811,1085496716705767594),(1812,1017931725836279922),(1813,1085496717511073962),(1814,120958427046002),(1815,9187496483181502464114),(1816,432),(1817,321),(1818,4026925088),(1819,117570471175457090184601610),(1820,131955220676639),(1821,12765664862997775466522),(1822,8117414156033902870561),(1823,103915124400186),(1824,8892389113699881304244),(1825,491552),(1826,108203325485551235583762470),(1827,112443752355270242096021554),(1828,416),(1829,32989308665882),(1830,14765433011),(1831,72846304004942792456896626),(1832,9187473961886441472114),(1833,503637843795665278203456558679590902759458),(1834,1058470171944542394),(1835,1058472916428152946),(1836,170427993702441),(1837,14351864145615215804422),(1838,1058472920589369458),(1839,1117025214578606161),(1840,136903963377845),(1841,170434436194342),(1842,1414189110893436978),(1843,262474119626695491017844785186),(1844,75264635300050911911919730),(1845,64986551913254707258335368),(1846,136903694655641),(1847,819734302857355287),(1848,15839207605),(1849,111829881547431942942285874),(1850,134156258082877),(1851,64987289796530653948436616),(1852,1121528264047124661),(1853,70730646877534465519370282),(1854,11438062316066542846002),(1855,262471398731836522570574807046),(1856,1117012560395837527),(1857,1085462078800461854),(1858,6369256037377223101650926905475099),(1859,131955221053552),(1860,238048294338592),(1861,927828394455941254),(1862,12618036865563303231567),(1863,70729761325728686972256298),(1864,57491443542417847953778846112267100186),(1865,15052993575241854238749),(1866,103372308125965243355119638),(1867,8855473096552094556231),(1868,9187564044872695849074),(1869,69823804974949733592563880),(1870,70730646787462470421659686),(1871,13825605663),(1872,113262181204026),(1873,113262180384799),(1874,119857237147681),(1875,56825306493165181198278796),(1876,206716307021912),(1877,1121528813870317752),(1878,8043744286519219970071),(1879,7674768860558251925640),(1880,1121528813870252237),(1881,8486322015906839584791),(1882,8117346603139205382289),(1883,896339319089276680710371368990),(1884,1080990366620844071),(1885,8043618185727237677083),(1886,66498483964537087903039633),(1887,321263112565330333312722423503567937839244),(1888,10604478497),(1889,55617266144289887205113992),(1890,8117382631936224346265),(1891,8080601732130087682126),(1892,1085494517749383337),(1893,517972786523103285),(1894,65288783476248604570755222),(1895,720655664368648241),(1896,7674566196924947456136),(1897,616564870211051010642616639692),(1898,886435798775119776134854410298),(1899,113260301500449),(1900,8634098644228005576842),(1901,14831779872),(1902,206716307046487),(1903,846820506821127387566534443087),(1904,1121530463137374361),(1905,1288061931101593622),(1906,75263491412736369298186390),(1907,1080962878159519856),(1908,113260167282721),(1909,111829881506892948957519927),(1910,11437499272096353927190),(1911,131952066560054),(1912,134154177323165),(1913,1080966170586767418),(1914,122407096840672632358789126),(1915,65288783422209257534333078),(1916,65287861012938631364616327),(1917,8043618171435868438560),(1918,131951059501088),(1919,75264635367604908268863694),(1920,120410617389210),(1921,1085496712611577990),(1922,1085484072322023622),(1923,98967926169768),(1924,124528251687765581783891993),(1925,837755296490463263),(1926,13208386729564038815799),(1927,4169360520861243195424),(1928,58827899101210),(1929,132505379922118),(1930,113648177709826069249294394),(1931,9150620967646654177296),(1932,8855256873742201479190),(1933,1080992565912535083),(1934,9150548929847785488473),(1935,517972784979566618),(1936,10604445729),(1937,86871888822305),(1938,202317723697232),(1939,1117005967486820430),(1940,136349106503713),(1941,119860592590879),(1942,136903694672053),(1943,9150310227519171952656),(1944,465519862336850895076083253388),(1945,8634098657974585278602),(1946,945853786403782744),(1947,126457662455839),(1948,14832836640),(1949,1085496717980680364),(1950,102266796474422),(1951,50033684906013),(1952,8154384211972057038987),(1953,126454441230369),(1954,1085494518219399313),(1955,14563377184),(1956,136354006147224),(1957,1022435325195247754),(1958,9150666051479267893455),(1959,1040450275608486038),(1961,9150553451042148909206),(1962,10470228001),(1963,8634112156672665083962),(1964,66526292607008),(1965,1040455771018895529),(1966,8670987639219748421766),(1967,65289853522526062416937096),(1968,1080981568514555993),(1969,11142315362309506523184),(1970,896339318646771018263444283420),(1971,9150422813659686715424),(1972,491549),(1973,53198934889711963091337350),(1974,128103306305670),(1975,1117024663345430617),(1976,1117010367815032890),(1978,9187564043226314358990),(1979,166033839439910),(1980,102264782405665),(1982,132506923630780),(1983,131953677172766),(1984,711649014735487009),(1985,131952066560058),(1986,134155184078957),(1987,779210707002671249),(1988,55616380669045303061651592),(1989,48362825755862776908226697),(1990,136903896244256),(1991,720663361889706119),(1992,21476384800),(1993,3959676957),(1994,12765556771658043711519),(1995,1117014218320576540),(1996,104576326557677776622018591),(1997,92487031332919954129707026),(1998,203417369329699),(2001,131951999451169),(2004,113259361976353),(2005,128652524994593),(2006,119857371365409),(2007,128653464518689),(2008,981870486713802783),(2009,1080977170870444062),(2010,128653061865505),(2011,6174736416),(2012,716158662750707862),(2015,6174670880),(2018,1080983771161509969),(2019,1080950779503976473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe041e6851b1795 0x1fe40e38fb68a27 0x104a0e0c1c1097e 0x1cbc3d4475d80de) (w 0xe0a7a8cca71aa3 0x7040b0819507f6 0x367c2fd835b0912 0x1f6c0db8edb0382)) (q (w 0xd6c0ca4d9f897e 0x262428e8c4b07f6 0xfee6cf81c102c2 0x122423a80b91a05) (w 0x12fc7db85090bf6 0xfec6cf81bd0382 0x51c01f8e3a87f7 0x3edc1d38e050cf6))) (q (q (w 0x3d4406a80db1232 0x6f4681c9150e72 0xc448a87310dfe 0x12fc42d882d10c6) (w 0x49a6cfc861102a 0x21a40dd87bb00ba 0x108c2848cc917a2 0x25d40de89191f6e)) (q (w 0x367c4c484dd122a 0x218440a81c1097e 0x1745fe8b7c8377 0xe0c1ad83811e92) (w 0xd6c33884930382 0x12fc7db85090382 0x2df2664c7db036e 0x148c3398bfd080e)))) (q (q (q (w 0x101e1ad8be509b2 0x289417981ff00c5 0x101c7a48f390ce2 0x6dc0e0835b1992) (w 0x21843ed8b390062 0x20541fd81bb07f6 0x1e44328886c80c7 0x2d8a0ddc9f1097e)) (q (w 0x390c383834b1696 0x1fdc1fdc62d0c5e 0xfb40dd8407875e 0x1d040de890b1f6e) (w 0x20b4431886d13e2 0x216440a84bf10b6 0x180c434406380c6 0x12fc48c8423175e))) (q (q (w 0x18b60e687da8377 0x6ac04380511add 0x71c5c487f89697 0x21944b284a896fb) (w 0x268448a86c10e62 0x8dc11586630062 0x37cc06380f1023a 0x370c75a81ab054a)) (q (w 0x8ae05f893510ba 0x29ac6838df30261 0x8ac0aa81871ade 0x4a2115c0bf1b86) (w 0xd7c6b78ced0466 0x8ac0cc8d2306ba 0x29ac77c422b810a 0x6ac66681850316))))) (q (q (q (q (w 0x8ae11580511ade 0x4a433882331a9d 0x6140c58d6f1df2 0x21c5a58051199a) (w 0x33b20c5c22b011a 0xcc6668eb51d8a 0x19e4115c18b005a 0x1fe2152cb7d035a)) (q (w 0xa9631682a5038e 0xa9615281cf0f75 0x22ba254ce3306d9 0x37ca24cc3810932) (w 0x18b604280871b86 0x189233cc2e90641 0xccc16648af8556 0x386a4b2ce4d0ce2))) (q (q (w 0x13147db4b4b933e 0x2fdc3548f9096fb 0x267c3398d0f1b86 0x38c437d85df1676) (w 0x17843548e4297fb 0x177c339834717ee 0x33264cf8c190c7e 0xdb2687cf690ff5)) (q (w 0x1a4c37086fb0da6 0x332468983471c62 0xd641a38d0f17fa 0x2ff46648d1306be) (w 0x220443987f68da7 0x31c5fec7a7056e 0xbdc0ff8321025a 0x329c4524cc983f6)))) (q (q (q (w 0x1b7c0bb87310f22 0x3de44828b471b4e 0xbdc01881ad1992 0x10f462248a58da6) (w 0x19141c18d4b0d52 0x203a5a3c5df03fe 0x12844f24c45838e 0x31143fb8bfd10e6)) (q (w 0x22945a3849b1a96 0x229617b80310bbe 0x108c60c85090e7d 0x1aa4622829f0c06) (w 0xbdc01885df1a96 0xe0a452c8a50c56 0x289460c849118e2 0x293a452c1ff114a))) (q (q (w 0x177c45281ff06b2 0x23f4262864e914b 0x19bc31580310f52 0x279679482f70bbe) (w 0x279414f85df0fad 0x9ee13a827a93cb 0x189405484991ea9 0x18ec336848b0622)) (q (w 0xc84354827b1b86 0x22944f2835906be 0x177c0fd81ff05ee 0x262466c4311835a) (w 0x3d546e180f1035a 0x1aa4760827b087a 0x7fc190835f035a 0x29a213dc2f703f6)))))) (q (q (q (q (q (w 0x47c32b863b1266 0x177c68986730cde 0x9ee369831104f6 0xa7c0298bed0115) (w 0x71c3fd40538bbe 0x13bc62184468623 0x1fd440287fd100e 0xc4223cea5038e)) (q (w 0xbdc70d89710a12 0x1ff677487ab0e32 0x2d445ea8a071d09 0xc443fe8559056e) (w 0x1aa46008e310d26 0x2d6c1a386d30bbe 0x9ec1ac827506be 0xc44c481828ffb))) (q (q (w 0x3ba417b8509088e 0x984140805f0ce6 0x6b402983650622 0x3d543d587191d82) (w 0xa7c4508c011ab6 0x1b4c13d87fd0d52 0x2e245fb40538bbe 0x3efa029c05300bf)) (q (w 0x3d8c46742618a12 0x21cc77d427b9102 0x5ec45e42819102 0x1ffc3ad887082f7) (w 0x390c1a387d6888f 0x14e02985df11ce 0x3b022ccc2910b31 0x13145c846d39712)))) (q (q (q (w 0x22963708e308ffb 0x10524f2c3670549 0x82c1804a25839a 0x2ff60e38806968f) (w 0x29ba374c6e91bc9 0x33bc2e78a9d0152 0x332655483829887 0x310c2e7860b1a15)) (q (w 0x33262348cc88c17 0x146c3a4880d14c9 0x205468484bf0a8a 0xa940b7816b19fe) (w 0x5ae2848c4308d2 0x5aa406c8531991 0x5ae305880d026a 0x108c2148a6910d1))) (q (q (w 0xf342d98be50efe 0xe141cf885d0aae 0x11a415284bd14da 0x12fc6d783b502d6) (w 0x1ad440a460b9a12 0x182c06382a50202 0x182e2348503026a 0x15d42ff8f0f10d1)) (q (w 0x30741e3885d0746 0x12fc249892d0706 0x12f454a8625070a 0x182c41780a7015a) (w 0x36bc28183b50096 0x5ae0b58469054a 0x5aa305c62b115d 0x2cec1c1416b933e))))) (q (q (q (q (w 0x1dfe2aa8bb10ba2 0x305a406c47f1d19 0x2eec2a348af8ba2 0x24b628486030846) (w 0x2ec625f82a51abd 0x3b7c5e684490e75 0x3dd442d886310ca 0x109c4348c690ab6)) (q (w 0x5f425f840b0852 0xc45f483ed0382 0x156c26f4bcd97ca 0x2ec46348ac10b36) (w 0x33264a4852e983b 0x2dbc66ccc3310c2 0xc42848bb1183a 0x1cbc5e6885d17ca))) (q (q (w 0x12fc7db89190f52 0x2ec466c4c1d854a 0x2f3442e8be50062 0x3edc48c87a90e5e) (w 0x3b4a66cc2a5097e 0x12145584cef89ce 0x113c3b744498892 0x3514224873b0e0a)) (q (w 0x216c431842f19b2 0x3edc1f681c102fa 0x1e1425f82a51232 0x2f9401886470f52) (w 0xebc563476f983a 0x3514224873b158f 0x1dbc4348c6919de 0x2f3442e8c1d10ca)))) (q (q (q (w 0x216c4318be50062 0xfb45d881c102fa 0x12fc15289191f6e 0x1dbe3d487530e5e) (w 0xc25d8c44f1549 0x159442e8bb11856 0x2d0c5e84bcd8702 0x2f3421488690bba)) (q (w 0x216c4318e050d7a 0x108c3d4872f0a12 0xa9425f8fb71232 0x2f3665a8cac9687) (w 0x24642118fb70a12 0x12fc1528baf10d2 0x1cec23d8382983b 0x218442d8863183a))) (q (q (w 0x3edc1f681c102fa 0x336625f82a51232 0x248a677c6bd1761 0x216c4168863080e) (w 0x2164436850d1232 0x12fc7db876f06ca 0x1bfa203c861054a 0xfec4884cff9a06)) (q (w 0x1fdc1148269075e 0x1f6c1b98b971246 0x205467f80311312 0x1cbc378886d080e) (w 0x27c448c876f0a1a 0x12fc4308fb70f52 0xa9442d882d10c6 0x1cea1fdc1c102fa))))))) (q (q (q (q (q (q (w 0x218c4f48923075e 0x23f40e0817d10b6 0x3edc48c83ed0f52 0x139c43682a5097e) (w 0x367a1fdc76f07f6 0xd6c3398c8506ca 0x101e1fd81c10a46 0x185472582df0c65)) (q (w 0x3820a5c2bb0296 0x1e2c34d814b1cb6 0x7c1d38705107a 0x3d44227852f0a16) (w 0x1e1439789191f6e 0x307442e414b8f52 0x21640a58861164a 0x138c3238113080e))) (q (q (w 0x218c25f803118e2 0xe04152885b105a 0x21720a5c3fb07ca 0xe046a28cd91856) (w 0x152c56984e707f6 0x1cec242847f0c22 0xf940be885b10c6 0x52c27383fb0382)) (q (w 0x1e1415284bf1f6e 0x2f3443444078f52 0x24642118407085e 0x70429182a5097e) (w 0x8ac031440787f6 0x3d240e0852303ae 0x2f44434406387f6 0x246403187bb0866)))) (q (q (q (w 0x70429182a5097e 0x13a463f422b87f6 0x624218850b0f0a 0x351448c8fb70f52) (w 0x219c152885b10c6 0x10c46158d0c8863 0x174c43444319b92 0x25d427287430846)) (q (w 0xd1c14a83710df2 0x3014519867319da 0x10c429182a50bae 0xdc632383e50702) (w 0xd7467682a10375 0x21a45fb85dd0ce6 0x70429182a50852 0xd7467641bb87f6))) (q (q (w 0x2fdc2ee86731c02 0x35140c444318a46 0xf244338dc91686 0x385a2e9c3fb076a) (w 0x171c2eb88671b92 0x174c4c2840910ca 0x21742188869085e 0x1eec02e84230376)) (q (w 0x218411584bf06e2 0x704291814b080e 0xa9425f891907f6 0x8ae1528bae8377) (w 0x1d8c55884e90b55 0x2a144308fb71c92 0x219c2e3862b054a 0x8ac42e89851a8a))))) (q (q (q (q (w 0xe04694886916ca 0xffc1fc814b097e 0x6ec1ad86730bae 0x52e1fd81c10a46) (w 0x246421980630f75 0xd6c69488690296 0x70415284bf0376 0x1ea2031c3fb0702)) (q (w 0x304270414b8f0a 0x1392060c1290262 0x26bc72441bb9346 0x8ae20889188383) (w 0xc5c1898da91d35 0xdc657c89148627 0xfee1b789771765 0x19da203c2971279))) (q (q (w 0xd1c25444118a12 0x174e6288fbe8863 0x17ca082c1051575 0xa9a219c433053a) (w 0x18ce39380ef0042 0x1afa3a1c3811375 0x12fc055874308ea 0xc643d4872f094e)) (q (w 0x1114063814d1056 0x1d0e07780f3103a 0x18cc3b7cd51094d 0x111406387431982) (w 0x1dba3a1c81d0156 0x2074415876f898a 0x11cc2468af31223 0x2ac22280c719e6)))) (q (q (q (w 0x161c6ac84a69347 0x18cc0108c891056 0x11140638cc10212 0x18ce3a1881d0156) (w 0x1ea4210872f1b99 0x111406389a307aa 0x3be31980ef103a 0xc2653d830914fd)) (q (w 0x209c18485531055 0x123407b8f210206 0x2ac651872708be 0x151a081c0ef095e) (w 0x6443f9850f129a 0xed4023804b0846 0x11140ee8421083e 0x12bc65187270966))) (q (q (w 0x123c07b8f210156 0x3bc22e881f0916 0x40c07784b318ee 0x77649b8f048207) (w 0x209c07b8f211af9 0x328c393810303ba 0x3bc25980ab095e 0x40e0a4873681df)) (q (w 0x7763e287bd1752 0xed400883d506c6 0x229a184c44500d2 0x27b4184455394fe) (w 0x3bc2578ca30842 0x23d2184c0c70156 0x35f443e41038206 0x294c2a980a48c67)))))) (q (q (q (q (q (w 0x107c49a845f061a 0xc1c2578ca30156 0x108402583d50612 0x210422e8b7a860f) (w 0x6d41b188330206 0xed418483070fb2 0x12bc65180f70842 0x3bc0558445018e)) (q (w 0x1ea43978e948207 0x42401083630276 0x40c0558445018e 0x12342d186608213) (w 0x129c49a843b1e3a 0x1a43978011083e 0x7dc0fa84450f52 0x3cc4488cd703f2))) (q (q (w 0x3bc05580c70212 0x2d840b341098206 0x59e23984790702 0x24c42ad84630705) (w 0x59c0dac5851406 0x331408180ab0212 0x14454981908213 0x59e76081ad13da)) (q (w 0xc1e023804b0321 0x30d4239848f02cd 0x92c64d416792a2 0x13dc45b88751006) (w 0x2b9435786e5135e 0x1a40ee43098caa 0xf5c184830703ae 0x59c22280c7076a)))) (q (q (q (w 0x123c61a80ef1982 0x40c084836308e6 0x4244a884210156 0x40e0eb8c4c81df) (w 0x11141b883630275 0x3bc2598385018e 0x1f2478687ca81df 0x3c3441141098f76)) (q (w 0x4240348815104a 0x2fa43d4875314ba 0x24c45018a3b0216 0x3bc0558111004e) (w 0x42421d8a7a8213 0x42c5f486951476 0x2ac08880271262 0x27b46c8410981de))) (q (q (w 0x42423189351266 0x3bc05581110d2a 0x42e0dd84a68213 0x31c3b78d1f1055) (w 0x4240778031088a 0x10ec61789348213 0x1a544988a030212 0x444013842109f2)) (q (w 0x940da80ef0156 0x3bc0558111004e 0x31c1f789108213 0x131467b84a682cf) (w 0x2154463898e83bb 0x131428681470286 0x129c54b84f109ee 0x31c48a87310e72))))) (q (q (q (q (w 0x10841da81670026 0x3bc0888031004e 0x30d423c83ef088a 0xc26055810919e6) (w 0xfbc18481dd1179 0x1a542118167018e 0x4246798c3508f2 0x3bc05581110062)) (q (w 0x1a40084109888a 0x3d421083d70e4e 0x117c259892e8023 0x285c22141118212) (w 0x278c07781070f4a 0x4445cc848b0156 0x4408484af0966 0x4608484b30156))) (q (q (w 0x16243bb893f0bdd 0x16f43a689f10b8e 0x7bc50b8c3f0e8e 0x7dc0fc867d1bae) (w 0x278c07a8ded03ea 0x4445cc848b0156 0x59e08484af0966 0x30fc69385b30cd9)) (q (w 0x24646be88f283bb 0x108c21d842103ba 0x3bc0b381070f4a 0x2e6424580ab13c6) (w 0x42425784b30222 0x3e02008ccc50022 0x4240088f2101ea 0x1ce427b40118156)))) (q (q (q (w 0x12cc4ff80108223 0x4242598a030212 0x59e49481088023 0x2a8c0eecd151c61) (w 0x1e1c0b3430991ca 0x27ea0b3c10908ba 0x20544118e310dc2 0x32ec718444381de)) (q (w 0x110c22f8c2a8aa7 0x9429c45a38212 0x110c2d1855b1a4e 0x110e008810901de) (w 0x168e0d683071d81 0x19565d481030ca9 0x34d2330c3070841 0x2b947d884f30f86))) (q (q (w 0x19540d682a50cc2 0x245435987391526 0x11140638005020e 0x122c24780ab0886) (w 0x59c25784b31732 0x324a279c0ef0212 0x20cc2a687a9056e 0x2e6232ac7750e7a)) (q (w 0x42425784b3155a 0x59c27980110cc3 0x440b3866089e7 0x19864f88d208023) (w 0x122c279801114c6 0x2ac5cc89e3091e 0x4240b384b3095e 0x2dec45383088023)))))))) (q (q (q (q (q (q (q (w 0x117c22184af018e 0x3bc08484b30022 0x3be31a8a7a8023 0x209a084c9371295) (w 0x346c32a41679afa 0x14d4480810a8613 0x42e22284230876 0x30d2221c3670021)) (q (w 0x108c0dd44f389f2 0x4344828695094e 0x2ac22280c70062 0x65c69641bb8886) (w 0x151c1a38d330a1e 0x1bc43a0836f09ca 0xf84025804713e2 0x10dc247848b08ba))) (q (q (w 0x12cc20f84231266 0x12bc2fc40478376 0x42a023c0470816 0xc408686951086) (w 0x110c05580c7008e 0x11cc2468a16808f 0x11c1e980ab09e6 0x42c0808f028217)) (q (w 0x44055804707ae 0x1cf41068cd4808f 0x31c3a3867d105e 0x4408084430156) (w 0x250475c410b895e 0x35f443441979cc6 0x1ea43468197095f 0x65e22189f10de2)))) (q (q (q (w 0x14e42ad845f0705 0x440808443032e 0x11c08583d70796 0x940da8a2e8217) (w 0x110c08689f7004e 0x36420cbc10b0156 0x29ea0dac463126a 0x6ec66b81b51476)) (q (w 0x2ac0868027083e 0x27dc1f08047032e 0x11ca0cbc4430216 0x6ea0dac381078e) (w 0x11cc5b0848d14f6 0x65c1e98cd708f2 0x4340128027036a 0x110c05580470216))) (q (q (w 0x42e0bd8880808f 0x7dc0fa81f91b9d 0x2ac1e983d708f2 0x4402380f101da) (w 0x129c262810a821b 0xfbc48a87310e72 0x123c1b281a7060e 0x2d1423c847307c2)) (q (w 0x110c0188445018e 0x11c07881b509e6 0x42e08680ab0022 0x20bc1b283090c45) (w 0x28ec31a417b83de 0xdc478e838502f6 0x7d44e281f9124a 0x42c1ea84ff03ee))))) (q (q (q (q (w 0x3c40768031021a 0x2ac22280c7008e 0x2832023c4430022 0xc2085c0110352) (w 0x31c1c284b30956 0x31c1b8410d888a 0x12cc0188385088a 0x11c210844302f7)) (q (w 0x1ea415b8992808f 0x83406383651066 0x2ac2218047054a 0x24d45c941978022) (w 0x7bc4e2804710ae 0x4320cbc1970156 0x5ec20f41a98e62 0xdc20bdc1970886))) (q (q (w 0xc468d8197870a 0x31c0bd873d0a72 0x2ac0f78443088a 0x2454398852882f7) (w 0x4040768031082a 0xa94008844502f6 0x11a0bdc443008e 0x10ec51e41b5944a)) (q (w 0x10841eb83070d52 0x123c2468197035a 0x31c2398c350702 0xc40bd80ab088a) (w 0x11c00881b501e2 0xf5408540478886 0x11c0cb841e8217 0x6d407880310216)))) (q (q (q (w 0x4422280c702f6 0x11dc08f40118886 0x1647a08194808f 0xe0428e804680b3) (w 0x5ee5f184528217 0x39420cbc0d105fd 0x11144b641b58a36 0x1e9c39882ab094e)) (q (w 0x462068c0d1122a 0x6ee1f681170762 0x15ac2c385831045 0x132c4918203070a) (w 0x38c437087d5032e 0x207415389150e62 0x12b41d242a78c8e 0x221406e8a96860f))) (q (q (w 0xddc12581888613 0xf2e43783b186f6 0x110e5a080111e9d 0x1e4229c3651031) (w 0x1efa23cc8830796 0x20642ff843b00d2 0x13ce5f284428997 0x166c26544f998ba)) (q (w 0x39243b188950b8e 0xc2228ec5a908f2 0x161c49184bf0886 0x206428e88930996) (w 0x22542e389150e62 0x16a423c8e490ec6 0x24c44c4430986ca 0xf2a23cc4430732)))))) (q (q (q (q (q (w 0x142429643098612 0xa341a388a08997 0x287a28ec37306de 0x220a294c37906f6) (w 0xddc7ca452d80f2 0x52c294456b86f2 0xdd406e83708297 0x318c634452986f2)) (q (w 0x14a444283990886 0x14a62968309111a 0x114a32ac7cf1859 0x14c6bd467d8a52) (w 0xc24446867d0aaa 0x52c184888d0ba2 0xc241b2886e8613 0x21ba184c5291032))) (q (q (w 0x190c2b9414b8296 0xe0a33ec20d0a53 0xdec33e46af8c6e 0x19f444546e586ea) (w 0xc261bd83750612 0x1baa33ec6351505 0x114a39bc37b06ea 0xa24229c2ff033e)) (q (w 0x1ea40c4868d1afa 0xc24447837b06ee 0x221c28f87928e87 0x1ce4338850909e2) (w 0x2ac448a8d7d0c56 0x223c1bc837b06ee 0x223c14b84310612 0x114c4a0476f8612)))) (q (q (q (w 0x2c043ab86fb0dc2 0x223c1bd8375041a 0x240c326437b8612 0x1a0c2c382df0be2) (w 0x22241018205173a 0x1d5e184888f106a 0x161c3df8e111739 0x17cc2f8842300fe)) (q (w 0xbdc22986dd139e 0x1554184888f052e 0x222c4d585c7035a 0x171c362875706f6) (w 0x90413289ab04a2 0x223c14b83230002 0x22341bd888b0612 0x1f7c1168ef68003))) (q (q (w 0x12fc08a8b9d17be 0x18ac326864f0b0e 0xbec06382ab0c46 0x6b42aa82f705fe) (w 0x1942229c68d11fa 0x2e742c385f50a82 0x23f43bb84530406 0xc2444786cb120e)) (q (w 0xbf408a87de8be3 0x188c08682ab0262 0x194431584bf156e 0x23f4346872f0c9a) (w 0x4360d6855505ee 0x108c03f808d0f7d 0x8dc08687790bea 0x35dc11d8587047a))))) (q (q (q (q (w 0xa2c1018b61173a 0x223c14b80010be2 0xdec44585550612 0x60d6888d1126) (w 0x8ec2c3823d0219 0x114c1018b61173a 0xa5c000836d0dea 0x222c2aa8309111e)) (q (w 0x35f4446889306f6 0x6184888f0c8e 0xbdc0008d831125 0x8645b04001911a) (w 0x436372888a80ff 0x63a1876f0002 0xddc1ba8b070f55 0x52a08ac309111e))) (q (q (w 0x155472a414b8002 0x1cdc6c1888a846f 0x52c17b87a90ea6 0xa2e00083cb111a) (w 0xdd61bc83751189 0xdde2aa892b0a71 0xde623483d31445 0xdd444283770219)) (q (w 0x3544446828b1126 0xc2417b83cb0296 0x608a88830002 0x15542218cb11855) (w 0x4560e0856a821b 0x216c1d8836310dd 0x216a0a5c88d0002 0x216a0e0c00106c6)))) (q (q (q (w 0x2902145c00106ce 0x2b645c08a091e0e 0x2f845f243098aaa 0x20621bac63507de) (w 0x442d8367022a 0x10ec6be888e8003 0x6f40348c2d0f7e 0x4443828b1032)) (q (w 0xa2c40c852d10de 0x110c5f789848003 0x52c0e08000822b 0x52e2338c588003) (w 0xdd20e0c4ad1821 0x370c301428b823e 0x124c290867486ef 0xa740dc8b6286f7))) (q (q (w 0xe1422284b88373 0x165a14ec56d0c2e 0xec6328864f0c5e 0x2bb21e5c4250a8d) (w 0x118405d44539596 0x119e21d87a48177 0x3d4a249c4d51f6d 0x129a25cc4b70922)) (q (w 0x1b846f04521813a 0x366c6e88d3a8a5b 0x15ae65887b88a8f 0x17c63e681cf16c5) (w 0x174e000836b0ba5 0xa6414d83510a1e 0x14342858afe8c07 0x3f466346758002))))))) (q (q (q (q (q (q (w 0xa5c14889988d8b 0xb64345426b84d6 0x1e9c7218beb051e 0x40e682571756) (w 0x6fe0df87ae8d97 0x188a0e4c1c913ad 0x2b4c72e46dd93ce 0x2f52372c555152a)) (q (w 0x31bc2e88673066a 0x86c23480470672 0x30ac5b084bd0b86 0x2f141cf8cc31cba) (w 0x25ea39bc555000e 0x38a45a78d7b0cd6 0xf241e8897103d6 0xe0c2e185d71742))) (q (q (w 0x1cdc2aa8ba30dca 0x1dc038867a8cd7 0xb6467286e58002 0xbec5b180970e87) (w 0x21344348eb905fe 0x1a341988d7d1186 0x251a3abce430f52 0x3dbc469476f86ca)) (q (w 0x22e43a38cdb09ea 0x74c0d5815702a6 0xe401f803b0ede 0x26bc6c880170cf6) (w 0xbfc06380971c92 0x39f416c8ce51d72 0x230c72187a90d1a 0x213446c886916c6)))) (q (q (q (w 0xb540b3476f8002 0x25c16c8ceb0ede 0x2d8c3468e7d05fe 0x230c75c87a91c86) (w 0x1dbe0008869109a 0xbec71b82d90d05 0xa44143806d05fe 0x390c5b1868d051e)) (q (w 0x21a442688c30f52 0x31c68e47798002 0x74c65547878062 0x2eac5f5868a8f27) (w 0xa1c29647a58002 0x2db2296ce3116c6 0x130c01d81430036 0x113c7a886b506e2))) (q (q (w 0x121c5bc47bf8002 0x1f661f28382890f 0x38123efcf591145 0x3edc213806f1c6e) (w 0x17aa401c0011232 0x429d8e050752 0x121e2438e408753 0x68a1c7c001071d)) (q (w 0x15240cc2fd1336 0x149608f852507fa 0x3a1a41ac9351629 0xe7c5b0485b86ca) (w 0x297a012c737004a 0xd944134737945e 0x5b40b7874690df 0x22164a38e429107))))) (q (q (q (q (w 0x6c4443c28515d5 0x4d40d8c94710fa 0x5960ad816502da 0x30cc49383fd1859) (w 0x173c54a89cb0aae 0x29e05780ad014e 0x22b4444c0dd0d69 0x236447981c49117)) (q (w 0x18ac7e3896d0a12 0x3ac05487ed0c4a 0x5942818a6f01f6 0x152c64b41c588de) (w 0x295c4688f1b0312 0x1094372883c911b 0xeb4260888d113e 0x21340488fbf1f6e))) (q (q (w 0x142428383b51186 0x5940e288ad0a06 0x6aa260c00108de 0x1c31a8625138a) (w 0x6b40b2846f0016 0x13062608fa30982 0x23641fd8f01128d 0x11bc0b285030a12)) (q (w 0x238426081c5115a 0x71623781651e02 0x11bc0e28a5710b5 0x23a45d343fb82ca) (w 0x34f42818625092e 0x7144ab846f07f6 0xd940b280070016 0x6f443741c5838a)))) (q (q (q (w 0x130602e8ea687f7 0x2832115c22b0c39 0x5945b4488d82ca 0x224e2328382911f) (w 0x223644683c7111e 0x1d7e000875f1585 0x216a447c28716c5 0x223471c4895911a)) (q (w 0x1444449488d904e 0x212a288cbd70a06 0x6aa449cee31302 0x147c0c948a7835a) (w 0x22141a380b903a2 0x59444688951c86 0x59444680e7114e 0x22361b3888c918b))) (q (q (w 0x31c3e98d2f1159 0x594462888d1e32 0x5960e2889510fa 0x6aa0e2c1c71df9) (w 0x251c0e281d583aa 0x3ee41b280e71016 0x238444241c581ce 0x1c0e2816302a6)) (q (w 0x71607d866a82c7 0x202a44ac445171d 0x7240df87cd0f26 0x58c3f689f10de2) (w 0x1fb40df880a918b 0x23964f886f102c6 0x29cc3f386af11b1 0x724405862b0f9a)))))) (q (q (q (q (q (w 0x69c78c81bf0c4a 0x22b44f886f10f22 0x3e405580a901f6 0x58c3f688c5018e) (w 0x22b43e986ca81f3 0x59445c88c3109a 0xd9c43480f9113e 0x364207cc1630fda)) (q (w 0x3ec0d58793035a 0x1e9207cc15301f2 0x3e4472416399d2 0x8340cb40f99f06) (w 0xeec1338d8c832f 0x2bac1428e34834f 0x209c0de836310fa 0x2bd471c41c981f2))) (q (q (w 0x34ea133c0f9104e 0xc3c6a489a90aee 0x3a416483190aef 0x4b40eb8ba68d5f) (w 0x27ac1e2826709c2 0x1c05c80e901f2 0x138635781c9068e 0x2843d2c50915a1)) (q (w 0x2c5d381d700b6 0x209c0de81651172 0xd1c1b1887d01f2 0x22b427082dd0392) (w 0xb7413383c485bb 0x251a133c6af000e 0x7260e4826706c6 0x99e23682c912d9)))) (q (q (q (w 0x3f41338afd1ea5 0x3f60e482c908da 0x1e5432883ab0ce9 0x23f446188d914e6) (w 0x1ab43a085450d62 0x99e0de88ad15c6 0x26a40558da90aed 0x33a4133896d1c36)) (q (w 0x1514284836310fa 0x2b8c35686f10e82 0x1fb407e88ad1ec2 0x22e416481bd0392) (w 0x2ae07c882702ca 0x2ac43481bd1115 0x19d207ec0f9104e 0x1d04327854505b6))) (q (q (w 0x1ac435683a711fa 0x1df429b8ac5135a 0x21a446181bd01ba 0x19d20e4cf6f11b2) (w 0x19442a282db075e 0x1ab447e87410c9e 0x68c56288190d62 0x1bc033843484cf)) (q (w 0x1bf471b872100cf 0xb76000850b1c0a 0xb7421ac3af1245 0x22e4461884d09ca) (w 0x12dc4c48dc507ca 0x3343f6846d018e 0x59445c88d904ce 0x21a407c88271186))))) (q (q (q (q (w 0x6f47db80fd0156 0x12da270c0f9104e 0x12fc479853781d6 0x138607e846d09c2) (w 0x12fc25b80a912d9 0x2a627080fd08da 0x14246a183470f39 0x68c35687410a8a)) (q (w 0x14da2bbc1b7019a 0x2a42bb87ed09ba 0x21a407e846d09c2 0x2a607c88270156) (w 0x2742055c46d0165 0x434040b38002 0xe000800281fb 0x1a22270c0010d0d))) (q (q (w 0x45da46758002 0x1a1e000873a8d03 0x20f2344c0010e09 0x438346af8002) (w 0xdfe000837e8dfb 0x19fa33dc0010cf5 0x44a2467f8002 0x1c1e0008ce28e0b)) (q (w 0x7c2107c001041d 0x468b41f18002 0x14c600085308e43 0x38da16ac00105a9) (w 0x436d473b8002 0x1f9e0008e1e8db7 0x3a4a2e6c0010b99 0x4293483d8002)))) (q (q (q (w 0x22b60008ef48a4f 0x91a0a7c001029d 0x435542478002 0x24e00080928d57) (w 0x106a26bc00109ad 0x4202441b8002 0x13be00084ee880b 0x2472206c0010819)) (q (w 0x415948c58002 0x23960008e048567 0x340a267c001099d 0x40dd48f38002) (w 0x250c5dd85448003 0x350a0ddc34706b6 0x6ee27381bb1db6 0x24064348eb90aa5))) (q (q (w 0x1a9c049803b0345 0x15143a486fb1272 0x31c07a85090fda 0x21344618a6f0a06) (w 0x6f468484bf08d2 0x45c0bf85448d4f 0x1ac435686a30e82 0x6f4066879d035e)) (q (w 0x3d45368e86822f 0x58440581170fda 0x12fc0cd86a7026a 0x11a41b188691a12) (w 0xf5442d411790de 0x45c44187470a0e 0x1dba08bc16508d2 0xfec221836301de))))))))) (q (q (q (q (q (q (q (q (w 0x34743b7416590b6 0x12fc0dd885b06c6 0xfec08b88b902ca 0x45c0638900822f) (w 0x194c46c416586c6 0x80c31588ed0fee 0x1a3415582ff0c4a 0x110c25f87a90f4e)) (q (w 0x21a408b8011018e 0x1e9a08bc16506c6 0x216a0b2c7f70c16 0x66c5724117822e) (w 0x6be0cd8ec082ff 0x1012023c0471869 0x1422941b38366 0x1f3449a8a768377))) (q (q (w 0x3b046be882700d2 0xfee1b3846302be 0xf541fd89330839 0x35433a43fb88c6) (w 0xfec5114405802e 0x209a1fdc3d51c2a 0x1f32229c1690656 0x114e22980690656)) (q (w 0x141e1ea800513dd 0x24d45f6834708a5 0x3b0453b8c9f1266 0xf544cf850108ba) (w 0x114e70a815f06ce 0x76c06086d11231 0x28f43a58ec1006a 0xba4187857b1caa)))) (q (q (q (w 0x28fc0fe82e31e5a 0x57c1b380050ce2 0x1234545813b164a 0x4457784211796) (w 0xfec1b184530a02 0x29dc2118e1507aa 0x1df201ac99f1c2a 0x36ba060c0dd132e)) (q (w 0x362c2ac8c9f0a2e 0x1241ea87ef0b82 0x286c49941db9c2a 0xf54002841d13de) (w 0x155c6218aee87f7 0xd470a816f03b6 0x1c4c2e483c288a7 0x216433a86c30312))) (q (q (w 0x351443388691b92 0x1d8c06e80d5105a 0x267c339445d9c92 0x1b0c19785c7068e) (w 0x35144338dc910b2 0x1d8c7188693026a 0xd470a816f1c92 0xe542db451783b6)) (q (w 0x3b5410686750b16 0x3c7c43e88791062 0x21ec6958808872b 0x117428b80d3072a) (w 0x1ea435a8753002e 0xe4273840b08a6 0x76c1fd815f026a 0x117601a8e1502de))))) (q (q (q (q (w 0x1c8c1c9801708b5 0xa4c01886830db6 0xb6415a82690e62 0x3c4448a8ac31886) (w 0x92c1068f1f12f2 0x20944118817104e 0x139c40a88211022 0xae418042938aae)) (q (w 0x1cc106839508b7 0x1b843e1887910f6 0x67c3d487531c62 0xa942298507093e) (w 0x76c1fd829308ba 0x4d401a80390816 0x67e70a816902de 0x5bc09a87c31e15))) (q (q (w 0xc415280dd02be 0x38541ea819f14be 0x257c31241db806a 0x118c4dc84970932) (w 0x2c4278f2311d2 0x297c4ce816f02be 0x6b40028169006a 0x385402483d519a2)) (q (w 0x1b645114293833e 0x20943c287ef0a96 0xe5678f82b70f52 0xa9414981db102e) (w 0xf540b4816f026a 0xe520edc0351c2a 0xf5401a8815026a 0x38540b78169102e)))) (q (q (q (w 0x267c64f86728527 0x379c1a382ab18ce 0x205c14980451e22 0x67c0b4816f026a) (w 0x1ad2149c3d51c2a 0xc409a88e91cde 0x38541ea819f14be 0xe5614981db006a)) (q (w 0xf541ca84631445 0x21645098aea872b 0x111451d80c11b92 0x4d40058a23133e) (w 0xa4c0ed8421070a 0xf540cf8a5f0062 0x38540b78395006a 0x11142658926872b))) (q (q (w 0xe1409a80dd0182 0x76c20e84230842 0xd452f80310526 0x67c70a83d5072a) (w 0x3d6432d886c8183 0x327c6198c470182 0x1fbc2e08cf50aea 0xc421181db072a)) (q (w 0x67c52f8421083a 0xf5401a8e150092 0xd470c8f5c806b 0x30667d803503de) (w 0x354a0cfc4690a05 0xfb404e41db8c86 0x1834327409d874e 0x6c64d281b08527)))))) (q (q (q (q (q (w 0x4ea1cac3bf190d 0x51c00043bf9a3a 0x68c2a284e5002a 0x1a9435989750232) (w 0x19a000c0cd036e 0x23941bf867b0e3e 0x1a0a00ac50b0a1a 0x155450e40678cf6)) (q (w 0x6de07387928233 0x6621eac1bd102d 0x9ca1fdc05b06be 0xacc70b44539b2a) (w 0x125e29e8df888bb 0x27f224ccb5f10d1 0xf0433a44cb9496 0x13d400b84550dfa))) (q (q (w 0x4e435a869115d2 0x35b209cc9150e72 0x227a283c35d1712 0x145e14682971582) (w 0x3b22249c8d30925 0x300c0a8457b8542 0x182e03a867a8b17 0xb7635a82dd1d21)) (q (w 0x392306c67b11c9 0x133435740e58cfe 0x1a8e037873b1006 0x1094213842905b9) (w 0xbaa16ec9150e72 0x1a42353c0f5005a 0x158c34146d1888a 0x90c12486130cf6)))) (q (q (q (w 0x1b6a36cc1e3056e 0xcb457582430492 0x7ca196ce310d26 0xfec007471385aa) (w 0x1b4431443fb8172 0x31460d84b68da3 0x1c7e29e87f6818b 0x1c8e72c8e670c25)) (q (w 0x1b423a5c3cf1895 0x20423b46d183de 0xdac19687bc8edf 0x12f23e1c2950522) (w 0x10c23f7c4bb1916 0x2e245e8867114b6 0x262479487f70c56 0x1dbc57684bf09ba))) (q (q (w 0x55c00387ef0046 0x6b408081ab0d52 0x30a476182cc8863 0x18ac3fb8f288edf) (w 0x2bb431284bf09ba 0x317c69c8728909f 0x35942e38a5b17b2 0x3ca432686731a52)) (q (w 0x112c1c186a91f52 0x245438d83830c56 0x19c44f887910eee 0x213c0e0812b030e) (w 0xe141cf80230ede 0x47c3548007035a 0x2e442f841c19bc6 0x1ac3e187c917c2))))) (q (q (q (q (w 0x1e4475483830026 0xa943fb862b13e2 0x2b0a427cf291f52 0x3eac10187c31b82) (w 0x161c427866b0b06 0x47c15280131246 0x3ea44f887911d52 0x73c3e447c39e52)) (q (w 0x12fc26e87c2909f 0x10c46f181c10976 0xd941b386a902ae 0x40466d81ab026a) (w 0x25c39041c1835a 0x157478d858d05b2 0x15c417d82ff03ce 0x10c61068573127a))) (q (q (w 0x226c45a85eb1191 0x1b843a984a90862 0x1ccc71887a90d9e 0x21442f08423051a) (w 0xe0c3168087010a 0x2041c2818502ae 0x12ec77c8131018a 0x6ac0098007170e)) (q (w 0xd9466d81c1005a 0x6b40808367054a 0xffc1fe8a10818b 0x2ff402e80870c9e) (w 0x27c43c881ad119e 0xc34f80e2830b 0x127c52382ff012e 0x24f40f1803d041a)))) (q (q (q (w 0xa9471886e10d9e 0x23420080848863 0x4c21881848ae3 0x6b42b8828d097e) (w 0x66c06284dd1312 0x70401683670226 0x25c2ca8720818b 0x3c6c17f84a905b2)) (q (w 0x370c75482fb1246 0x1b3c37081e313e6 0x38c456180870f22 0x19ac0bc805d13e2) (w 0x4c00380050616 0x137426d84bf0356 0xac1018367054a 0xb42b8828d073e))) (q (q (w 0x3145ed89890382 0x61608081ad06ca 0xadc5a88a1516ed 0x1fbc52881570622) (w 0xe7c25e8445030a 0xa941b28135018a 0x1c0d683670356 0x2f92062ca250202)) (q (w 0x2d644f641858896 0x7060628f21018a 0x380a185c0c51e41 0x27b4016812b017e) (w 0x6b40e0830b01ea 0x7060628ec1018a 0x3b044f6802d1d5d 0x70406281ad1312))))))) (q (q (q (q (q (q (w 0x27b20e0c0c51e42 0xb4790430b818a 0x19ca185c0c50616 0x2413a843187fe) (w 0x15c435381310466 0x3d409580bf0706 0x7047608f210616 0x42c06281ad13da)) (q (w 0x24d40038aed0706 0x6b407a812b017e 0x27b47608f210616 0x19b2085c1c1018a) (w 0x42c4c483ff17de 0xc2e06281c11e42 0x161c4f887910c95 0x14ac25f82190b02))) (q (q (w 0x314790810b09ba 0x3d0c1cf84bd0c32 0x19141af8009121a 0x3b04185862b05e2) (w 0x137429584bf01ea 0x42c26d8dc31f46 0x3140e089ed1e42 0x7044c48bef0862)) (q (w 0x3160628f210216 0x3b04235815b1919 0x3e040af8c4a8217 0x70676080c50216) (w 0xf3c10cc0bf0705 0x42c7c0851f0b46 0x7047608f21018a 0x70607d87808217)))) (q (q (q (w 0x42c0d68b9f1449 0x5a40ab82308617 0x31408581c10616 0x71c0b2880e8217) (w 0xc34f80e3054a 0x395c55a807700e2 0x1d9c75280af0122 0xb5c39141658f56)) (q (w 0x1d54754862b0c8a 0x78c1218347188a 0x20ec15b8f1f16a2 0x1e44370878502ca) (w 0x15944f88e310f52 0x31424f8ee91462 0x4d408983110216 0x2bc51289c9054a))) (q (q (w 0xfe45ca8a9c82cb 0x107462d8557044e 0x13740b28d1d126a 0x27245c38383097e) (w 0x3c4354819b06ce 0x42c0bc80af144a 0x289407881ad0356 0x1b6422a861682cb)) (q (w 0x2804102820b0a96 0x71c1a488091a62 0x38c43d486e10f0a 0x3c7c15b8b511076) (w 0x24d420e4169826a 0x7062ee8df482f3 0x89e1c184091bfa 0xd1c7888d691011))))) (q (q (q (q (w 0xe0c1ff85c10ce6 0x5a46f18525044e 0xa94188810b1d4a 0x10c025813506ce) (w 0x1aa40b281ab0092 0x10e0d68a2501e2 0x13c12e826f1521 0x55446d805101e2)) (q (w 0x1dd478f8a0e82cb 0x4d40a9898303de 0xd9c15280c5114e 0xef468c41698086) (w 0x1ddc502422781e2 0x36ec4f885870e8e 0xc842e38d750cb6 0x7bc0f581f90b7e))) (q (q (w 0x2e1c0198461091a 0x136c05f812b025a 0xd9c06281ad1bc6 0x8c6113838107ba) (w 0x8c4185c3bd0b49 0x10c085822702d2 0x8c6078830a82d3 0x10c085816911b6)) (q (w 0x8c6085823082d3 0xc8671882b71951 0x260c0f7820d141e 0x34740d587930e7a) (w 0x6b40b4823111b6 0x10c1b382a5018a 0x92c62d877482d3 0x260c1068df10706)))) (q (q (q (w 0x6ac3c9873d026a 0x3140d688db1a3a 0xe0a1dec367054a 0xef4113893500aa) (w 0x8d401b42278216 0x237a01bc0870116 0x6b401b423582aa 0xef6021805d018a)) (q (w 0x1b420a9c1530319 0x188c3a6862b0e3e 0x4d41a38b51122e 0xa940d681910332) (w 0x7bc085884106ce 0x952218c0c51066 0x1dd4204824b0b8e 0x20cc41c85c307c6))) (q (q (w 0x54c42081ef03d6 0x89c08580c5035a 0xef4291805d11b6 0x89e02181690462) (w 0x6b441981531ef1 0x6ac0c38672877b 0x7b40fb81f50862 0x236c06281ad03f2)) (q (w 0x61c0a9830a830f 0x17411383fd07fe 0x10c0858231035a 0x61c0b48382830f) (w 0x2d246558b9282d3 0x14d407880c5035a 0x19e2021c04302d2 0x5a6096812b0066)))))) (q (q (q (q (q (w 0xff4200818d08ed 0x285c21f41878702 0x63623b89e30702 0x7de63580af1f15) (w 0x320c6c18d0cd5 0x37fc0fcc35f06ba 0x34e41dd8717135e 0x3e04028818d1f5e)) (q (w 0x12b46058b8903ee 0x3b0421181ad088a 0x3b5c0858fad13da 0x3dc06283a3070a) (w 0x17aa0c6c0431e42 0x3b5c0858fad0846 0x19aa0fbc043070a 0xffc0fb8faf172a))) (q (q (w 0x12dc533898909ba 0x10c79080f7031a 0x11da0c6c0c50746 0xfba0c3c187015e) (w 0x10c1b441f789ba 0xcc767418d831a 0x19dc1a381f90952 0x3c840d687f70c56)) (q (w 0x11b47c089ed1d82 0x3140d684bd030e 0x137429584bf1d82 0xffc20084db17de) (w 0x29e20c3cf211312 0x5d41a384a9051a 0x61c09280eb023a 0x634760810b035a)))) (q (q (q (w 0x3c844c4840117de 0x117c25a411d8086 0x12ec063887e824b 0xa946e18187824a) (w 0x89e4f68f211736 0x1bc40ba83471651 0x82c36d423193e2 0xdb42af82250696)) (q (w 0x21401c828d1386 0x6b47d182310236 0x3b0402883d51e42 0x1e9c4f886f113da) (w 0x1b8415280c705fe 0x3c845cd84231c62 0xf540628f81044e 0x47425a80470976))) (q (q (w 0x61c085818d0086 0x4745cd82a507aa 0x61e0218f21031a 0x4740c380eb0975) (w 0x4760218f21031a 0x19dc24e801102d1 0x36642e3862b1712 0x27c43bb87910bde)) (q (w 0x6b429583c50b12 0x3b0479080bf13da 0x31461f8f431f46 0x10ec49a89890886) (w 0x10c79089ed0872 0xda208ec11d0846 0x14ac02180c5029a 0x3ac4e541698086))))) (q (q (q (q (w 0x63608d8086830f 0x31c07b887f0549 0x28c2113c0c51aea 0x89c07589c908e2) (w 0x89e79084dd018a 0x12dc1c180af1d79 0x8c607580b91392 0x12ec4f1838509f9)) (q (w 0x7e40ba430b896e 0x1d4c185811b0747 0x3ebc019854d0f52 0x8c47c08b151da2) (w 0x27b476080c5044e 0x1b4c79084dd1e86 0x4740b481ad07aa 0x1b4c1f7810b0086))) (q (q (w 0x5a40218f2109ba 0x6b413e81c082d3 0x1c6c39c8cb88383 0x70420483b5122a) (w 0x3eb425e8ed7070a 0x66409a80af192a 0xe0c5c4805d0322 0x474021810b035a)) (q (w 0x2e40b489c901d6 0x10c760804313da 0x89e02186d28383 0x12da185c3190af1) (w 0x2fc23b8ed10236 0x11dc05f83a2878b 0x6b407b8c0b096e 0x3e044f68ec10216)))) (q (q (q (w 0x89c06280430382 0x4d41a38b508747 0x6b41e2819102ea 0x1441ea811d0216) (w 0x3b0406281c11f02 0xa94113804313da 0x12c409243a38746 0x10242e38a36824b)) (q (w 0xba409681250706 0x3ebc00683bb05e2 0x22c668803304ea 0x4d40248347010e) (w 0x6b40c885a302ea 0x42c7d683d5023a 0x1440b484431dae 0x3b0406281c11f02))) (q (q (w 0xe8c113804313da 0x4740d6818c8093 0x3140e08f8100a2 0x10c760804913da) (w 0x23c1198130824b 0x6b409281f90066 0x7047c08051023a 0x10c76089ed018a)) (q (w 0xe0c13c8ebe811f 0x21c0458033001a 0x12405e80bf011e 0x27b47c08051044e) (w 0x42c06281ad1d82 0x1260e0811d0086 0x27b476081ad024d 0x3e04028811d0da6)))))))) (q (q (q (q (q (w 0x27b476080c50382 0x7e2024c0430092 0x14402480870066 0x70476089ed1f02) (w 0x47402180c5035a 0x67a021c0431e42 0x10c760816117ae 0x14408f81948093)) (q (w 0x10c0d6815d106a 0x56405c80aa811f 0x10c0628f8112ae 0x23a055cec11e42) (w 0x3b044f6804906b6 0x3c8408780430156 0x313c021408f9d82 0x27b476080ab00a2))) (q (q (w 0x2f41a9818e8217 0x47c1ad8e3c817b 0x8cc4fa80bf126a 0x3401989d9010e) (w 0x14405e804904a6 0x3b04055815d13da 0x4760d680431e42 0x8cc49a80bf13e9)) (q (w 0xcc043808507b6 0x63c02c8218824b 0x42c092800d06ae 0x14404780bd023a) (w 0x6b402480ab02ba 0x27b47608f210086 0xd8c16883448093 0x3e040ae825300b3)))) (q (q (q (w 0x7fc02d83571162 0x3c8402180c5035a 0x23e02489ed1d82 0x6b402180bd00b1) (w 0x574005804906b6 0x1260218f211d82 0xe0c1fe83351c79 0x21c11989f5017e)) (q (w 0x34019804913b2 0x10c0d6815d017a 0x23c4f68ec11e42 0x39ac1198d5c8093) (w 0x2f40c8800f0066 0x3e040ac80eb0172 0x10c06281ad0092 0x23c4f68ec11e42))) (q (q (w 0x3c16280ba8093 0x56407580330706 0x14402e8f811cee 0x3b044f6808f0092) (w 0x10c06281ad1e42 0x310a021c04306ca 0x9fc3658d1910fe 0x1bc40b14049818e)) (q (w 0x92c12a405993e2 0x28243ba834904d6 0x10c14b87471c86 0x20e40ef81eb03de) (w 0x55c4208ae916c6 0x1240d58043026a 0x20cc41781d31072 0xd9c0ef86ef03de))))) (q (q (q (q (w 0x23e3f183828093 0x1d1c1a3828d12fa 0x35f47218b631a62 0x1cf41068e310dc2) (w 0x20cc0f780490a72 0xd941b38043105e 0x30c24a84ba8093 0x30840cc8023005a)) (q (w 0xdcc1b7828d068e 0x16c08081d30086 0x1d5a02dc0091c66 0x2d8c146808d1b86) (w 0x2bf402d802f0aca 0xbec08f82ab1c5a 0x55c1b380431a62 0x8340e981010356))) (q (q (w 0x1240808cdb114a 0x170463481ba805f 0x372414685d1136e 0x2bac71a88690482) (w 0x62a02dc0430656 0x1643ed802d1712 0x20b4431805b0696 0x10c017886110ba)) (q (w 0x4d466d836506ce 0x74c08081ab02ae 0x393c198402f8092 0x10c1dd8f11068e) (w 0x35e42bd800880b3 0x2ebc716842311a2 0x13dc02c889d1232 0x245439c81350086)))) (q (q (w 0x336c08f8bdb097e 0x117c0e981ab02ae 0x4041cf84bd088a 0x3f141a38e4e80b3) (w 0x16445b89191e22 0x12fc3f784bd08be 0x336c0218bdb073e 0x4040d58157026a)) (w 0x5983a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1062182780210050410014014955545),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14161666199),(10,18611220412233540745869475321911328774),(16,136903090692231),(18,1058472920454586482),(20,113811735502881),(23,532362277486978444130568167483),(24,14362787926),(26,14698537099),(27,7674566194176168394886),(32,1548320),(33,1761313),(34,1040418382992457758),(35,8154442781860782784658),(36,64985629576047173355782278),(38,1121515066619011186),(41,16174653495),(42,936862535705043083),(43,66497856833787026402918539),(44,4746655840538270300937833552076859),(47,16174653597),(48,923333041904107668),(49,119309226369078),(50,1121528812796502220),(51,247603725516224686323537100806),(63,8671010155020405497970),(64,7859263322892843270280),(65,16712114380),(68,103367400792108542871592982),(71,132505379766448),(73,435608955238972847603523157626364794945546),(78,2028471242300673572443619741220870),(79,916177787583101432530488442964),(80,4462669911486872350414054800588938),(82,1117019163707261062),(83,8486488680432690946162),(84,1080944732324888602),(89,32342455257716895141478406),(90,1121528809910419486),(91,134156593750204),(96,8670960626971927199878),(104,9186992007449227485209),(114,212942008510136900825406062598),(119,1121528264047394930),(124,131952066846832),(126,1787947744971800582),(127,120410214711410),(129,66496713050082214595928203),(130,8043748803868984664179),(132,954876933744763019),(134,1058472920455176306),(135,968391028410359922),(136,1932094273424539674),(138,1040453024387555530),(139,1080982120619196528),(140,71032915243979706371031154),(143,995415378846400626),(144,136904768463029),(145,75264635322574959376261330),(146,38884340944657124315997140106874069132),(151,55315034689386229911437448),(153,16107610289),(156,156547669236544085281509733718415139659805),(157,14362820694),(158,916146359274931756155043266610),(159,708176662587380121594640662619),(165,1121520566324584562),(166,126456119214201),(167,143611321533501596293037899782),(168,9187523502580377649304),(169,66496823753066854348906636),(178,4746616222529000392719418791174283),(179,131951998795806),(181,986406528108871734),(184,66499000698567076326113426),(185,9187564034978701623374),(186,4462669911486872350414054800654482),(187,3383607),(188,116562125734033),(189,1085496717980836020),(191,981886983817388059),(192,8634058098081557733406),(193,8486497689285307326670),(194,1121515618656813170),(195,8486470661086244921458),(196,58830449360938),(203,1396172515172605977),(207,990912328974418034),(209,1288047087694594070),(210,120410818969754),(211,901329760518984575620118863948),(212,1932160251974828183),(215,10469253151),(216,1080966175754780784),(217,3689758674745876013085),(218,9187473964635891630194),(219,716158662683549841),(220,7583555601),(223,175925820104729),(225,1085482420772519966),(226,8671010164365583343730),(228,41210936177530615606217091490934677530),(229,1058472919582482546),(234,716157013416132753),(237,517972787999858726),(238,6912663574),(239,80273610948643),(244,91819019944070),(246,98416089710726),(247,124804368777350),(248,282282671486147433461031764002),(249,14905419600110310195234),(250,92918531571846),(251,1121517267923968114),(256,194621209362531),(259,508963938403745824),(263,31133529438102815655477258),(265,50180425894264476946820392258879422498),(270,100066833784966),(271,15436406921),(277,396364601266274326),(280,544758907212647124888466907281),(282,544757696257681158551547027595),(283,8671010166567828144242),(285,9150666051479267647654),(286,136355549880457),(287,616566985314505793359047762065),(291,277331515976455218006417620998),(296,10994736881380184383498),(298,486447589735653418),(299,393241),(300,1058470170803527819),(301,102266125508746),(302,128655344107691),(303,128654404575370),(304,14831714336),(307,20106885878557183034445372113589321750),(309,490934144315301922),(312,129207784669357),(313,1058470170803470504),(315,8855374001421468041352),(317,747790745615525802462866235440),(320,74961444560395731504414752),(325,9187564036078750515314),(329,931024605758256128664122351638),(334,61484056442545548688442607980019204146),(337,8892371096002165842064),(338,12214255649),(339,7895918115859816964126),(340,1121528813870399654),(345,2332747007691072466023374716715042),(350,11289920813158069854226),(351,289712427268387664956875931682),(353,8117544785713072242802),(355,170436315242534),(356,100617327632498),(357,102816350888050),(358,837769598330101906),(359,136903896244412),(361,837768498751094899),(362,222653386579986),(366,19109680905698101652654307808546906138),(371,968389382498607239),(373,7969808679346279465096),(375,537329149327604165930271252619),(378,170427993694230),(386,1121523866068074712),(387,1035947225468428422),(388,8892389116447989096562),(389,9187518998982964994201),(392,102265050841121),(393,75264155630656302309892268),(398,1121508469750571122),(400,63225878470694),(405,7583793184),(406,30225359365397191783038982),(408,131955220398112),(411,1103502319323422907),(412,1121525514999611506),(424,247606446115881701997610811420),(440,47834259308566),(442,1121528813132111986),(443,1085497266796888209),(444,1058466323385409650),(445,1062968823366779037),(447,1769969634775760968),(452,12684501024),(455,2028456387322359838346022978994186),(458,13355924648407215857675),(459,12027736546106405347334),(468,117269752556261899925921871),(472,62476170258213150600719049683936575522),(478,4462590674558575892631135378161697),(479,1040445325859536982),(481,12175256455500821782538),(485,1585317651671523360),(490,102265185058849),(493,1053962173599563979),(499,1630361895557537869),(503,136903963377778),(504,57181517660198),(509,544748025146276650297196699793),(514,15089828484155772690442),(515,1360149216785522730),(518,247615514129575095221447041042),(520,134156257820765),(521,2332724718724998253256490438705158),(522,10200817688),(524,4685796232327918672635962653196402),(525,1837523629521952844),(533,1035927979517337616),(537,202317723697169),(538,66526359724105),(544,8080642293117458972786),(545,127008090284239),(547,927843788289327136),(548,517967839459205205),(549,136902956515442),(550,1117025214175772781),(552,132505043869767),(553,1058456975187476648),(555,136901815410802),(556,12470512451469814947858),(557,11437499269896189689875),(558,284758551601791832739608313890),(559,118211795902578),(561,120410819158130),(563,1085485721588998279),(564,120410953375858),(566,118211661160562),(567,120410684416114),(570,963886882650996851),(571,981901281160478835),(572,127008023109785),(574,15201202598604197003296),(577,13873626949019069382708),(579,1085496717980942542),(585,66526359322649),(587,4243161013453393764378),(588,8855274924974552252467),(594,1540279456911474758),(595,1540279456911474710),(596,491568),(597,1540278906820018198),(599,131953609588768),(604,9150580474289180573846),(608,61964384938171274156474513),(613,4243021385370123370522),(615,2028461336663004930983957629059078),(617,9187564043223227007144),(619,297135835857889432578000748568),(623,1044962122311057585),(624,1823976541990764550),(626,193519952724000),(631,2028468768838668051405549867384865),(632,1558296054712647754),(633,1121523315238363340),(634,1558296054712582170),(635,1558295504352788506),(636,1121528813870309583),(643,16174719133),(648,71032472540120391053631603),(649,1058466323318284403),(650,508966136822857760),(651,9187518994584313643057),(652,66196547657538609962229900),(654,175938035605536),(656,3813563557349565451057300626683036591835922438),(659,4243201546945994940445),(660,56631426072614),(661,136350046027809),(662,47832447057951),(663,12618090910408166268998),(664,465561775529117575924051373723523234783266),(665,12765628834200420605963),(666,10201727009),(667,972895731106128019),(673,193520221225040),(674,193520221224992),(675,75264266311108648865300594),(676,414379548256632864),(679,194620672491619),(680,194621209395299),(681,3691298838),(682,129208120270962),(683,15705358563),(684,15436898419),(685,15705333875),(691,1117025214175805585),(693,9187496482084474241138),(699,75259838525006477762183193),(701,1085494517749325969),(709,75264524646616315769307288),(715,277330306866150144393750085666),(716,487304290122605574901487157185215698616354),(720,1121528812863619241),(723,1040455773166624950),(731,517972787932479526),(742,4021867640762111950892),(743,1017933926738837618),(745,279804675418565553326421057570),(746,616566986015657720641381187614),(749,1058458625931321514),(752,132505379643537),(754,1099010266178748588),(757,481935193277063238),(760,131951059927088),(763,1639371844329496620),(764,136905372663886),(765,990912328639144093),(769,2292159900726657557949682746269730),(772,1666451723256750181),(773,14351922692410371620874),(774,247616118740013794389351546886),(775,97863179329587),(780,134705409843314),(781,134705409581170),(782,48384350666774),(783,124808731189362),(784,134155586912370),(785,134155586650226),(786,134154512908402),(787,120410080534685),(788,124258908258418),(792,1675403390463148084),(793,131953878056992),(794,16712114290),(795,136905641074802),(796,9187564043223428407410),(797,16443416690),(798,16443154546),(801,359),(810,132506923524303),(811,8892371096552592826482),(812,75263971190242110848024690),(816,16376365088),(818,132506923442364),(821,1058472920454709362),(826,1841990940500246534),(829,1751918947952836614),(830,136901546623081),(831,1769933346462318598),(832,61146942257474661218891842470466420808),(833,14315123789751604543522),(834,2312442300355490579888528234397714),(835,30226576990133590396829724),(836,1824012830304206920),(837,15089887040847405711394),(838,3449143),(839,1585388572453232672),(840,50583642456090),(841,3547451),(842,114363102060679),(843,3186959),(845,3186967),(846,247724370334834713),(848,950361788171845811),(849,164713282785576419195440857789105092943895),(850,3514649),(852,10470162465),(853,2028387053914156230609479690960902),(854,3383583),(855,1747451636638908488),(857,3514655),(858,17594266632214),(859,14499591230488700059682),(860,14794739135668052885538),(861,3187043),(862,3187015),(863,136903694680178),(864,463919145969901590),(865,1630362445917470779),(866,8523382168583600005267),(868,13825720464),(870,3481903),(871,3547439),(873,14832353313),(875,4464580488581160943638),(877,247605841542286926641138581510),(878,13873001006399520448626),(880,3547447),(881,3383611),(882,213860313481234),(883,1121528264315601077),(884,508966138500579360),(885,1612345298024710199),(886,128656685744159),(887,80273610948709),(889,9187460452737296728210),(893,3547457),(894,1837523629186318408),(895,846816880043695580120248672326),(896,3285347),(897,3318099),(898,1012735900393213761052850970642),(899,15089702383366206349318),(900,132499272040480),(903,7018293144695921463864569297854494),(905,30225064149929771279835154),(906,3383631),(908,3481935),(909,3514703),(910,1117025214511497404),(912,50180385232885341968700090921890496518),(915,711649014735487006),(916,911198831170329092483483123760),(917,3383639),(918,8855419042361449373723),(919,3449175),(920,3514711),(922,65289927304997659861041304),(923,70730683825120790693068938),(924,3514715),(925,14351814606019314769930),(926,1035908187906162790),(927,66526628208720),(929,30226060350676993581531154),(930,508966137695428640),(931,1080944184179867760),(933,986401028873339019),(934,1116972981198831736),(936,29922832695026112912244742),(937,3449191),(938,1098998170074448028),(939,1080990368232030240),(941,3959685149),(942,19109680895795185801375669406971191302),(943,30225064140921472513466386),(944,1445714861195280443),(945,3416427),(946,69823804902845404135481366),(947,3481963),(949,517972787932512298),(951,3772978850558844670281758849253512),(954,1053922586415644778),(956,1080963973643501599),(957,9150666050924947570721),(958,10551929453568162258970),(959,1085496718316494962),(961,3416435),(962,3449203),(963,1040445325590577175),(967,1062974317032202355),(969,716158662482223249),(970,391851652568793113),(974,270246216292581401),(975,98968060395688),(976,8670987641972487307402),(977,1017933924591100018),(978,8153870755978428022815),(979,3691397142),(980,420),(981,424),(982,4243215057748501389391),(983,175925820129309),(985,1116994972370542650),(988,9187496482084272898162),(991,2332729671694228797331117286088726),(999,1085496717511106767),(1001,8855256894083166822423),(1003,132506990379184),(1004,1736781),(1007,9150512849917301080096),(1009,132504910004400),(1010,12765664863547799822410),(1011,14351832620417824284678),(1015,8043748798918967836787),(1019,8121122904),(1022,66528037625943),(1024,1117025214175510701),(1025,2028466292051599846406918072688663),(1030,103366958025213128301256783),(1033,1117025214175772877),(1036,2029367045683685834774),(1044,132506923434153),(1047,819735405792378934),(1049,837749804301860922),(1050,1058462474557333643),(1052,927821796849270862),(1053,517946396431958042),(1054,1837523629790265373),(1056,981864992377716826),(1057,262161),(1059,977399330801057999),(1061,1414162721943052317),(1063,126453501706273),(1064,923349534779777160),(1065,124259646742642),(1067,124259109585010),(1071,1121528814138654798),(1077,3357573164031870754841),(1081,963872582959571002),(1087,63225878470678),(1090,1080966175620202528),(1091,32989308657690),(1092,391843406298734618),(1093,72543444887774695153459226),(1094,1080984319374286960),(1095,319520),(1096,824242854582894678),(1097,265739867886166038),(1098,1666456670857748530),(1104,132506923270320),(1107,87421510402081),(1108,871610736320549318882520326214),(1110,14942272559708702466054),(1111,1121528814138777714),(1117,120954399948832),(1122,2454429083796157685600979138134048),(1126,136904768585912),(1129,66526695325728),(1131,277330306866190676790396420130),(1133,716158662482206859),(1134,1639370194860736556),(1136,131951865233441),(1137,13893189713),(1138,1747451637243011144),(1139,1450016),(1141,62129386946592),(1143,1117019161626460249),(1144,1035930179346415677),(1145,2332724719934108589850902854369311),(1146,10551947470165694996502),(1147,86447346669393529881427990),(1148,113813212446865),(1149,7261384920476589719399252239728646),(1150,3449209),(1151,544997684231733280),(1152,1080990366620844054),(1154,136353804386393),(1156,74962256289177175332093982),(1157,193519952723999),(1159,2892063),(1160,9150548917747116654614),(1161,3088695),(1162,428),(1163,1121495274805854322),(1164,5906235424),(1165,4464580496829713006630),(1167,3481959),(1168,1116979579207753758),(1169,8121024600),(1170,8080367507011749019670),(1171,1058466873409683663),(1174,8892393614547909836832),(1177,132505379938511),(1178,116562259992721),(1180,3547423),(1181,1032476752812825342963425402906),(1182,1360143716006101034),(1184,21475762208),(1188,13960339527),(1191,7600896314770914394139),(1193,114912791191696),(1194,13355929156955451023419),(1195,842271545871089778),(1196,8043712770668483002454),(1197,282280554095039643588122443794),(1198,8892366588004559020166),(1200,16375980203),(1201,2213875027614258954266),(1202,1098999267572736146),(1203,132506923630800),(1204,120410953375948),(1205,1121528263040491673),(1206,136903291977842),(1207,132506923581642),(1208,9187541518080613662834),(1209,6752269527285920596103),(1210,3514721),(1211,2892097),(1212,32438948806682),(1215,170427993702449),(1217,6862904954082770862138),(1219,120410416455834),(1220,119311441690777),(1221,134156258074829),(1222,4464634540572782411798),(1224,391843407372533791),(1226,2029313002488157388822),(1231,1810651),(1232,1117010367546597430),(1235,986407080079843475),(1236,136904365719666),(1238,3209981194294905790490),(1239,3416411),(1240,127008023118031),(1241,136904768684146),(1242,111611974221965),(1243,132504909906065),(1246,1121514518406955189),(1247,8633787858466026315806),(1248,614091105900292572028767182986),(1249,62129386946608),(1251,1049465722005749967),(1254,131955288490128),(1255,3481969),(1257,129206173802669),(1258,127007553347719),(1261,136351858475181),(1262,101716705247376),(1263,508936997818384416),(1264,409875946682949654),(1265,1103501769634365555),(1266,10670751777),(1268,1693419988063027285),(1269,117110606110834),(1270,10604380193),(1272,413),(1273,1117021362931564587),(1276,1085496717980688557),(1278,11585073225236054728730),(1280,129207784136843),(1281,129207314800838),(1282,202317723697256),(1283,58827899101234),(1284,132506923581610),(1285,1085494517682217105),(1291,134156593750236),(1292,16443482316),(1294,8338874179505261527154),(1296,111830102944390724457275474),(1297,14698561738),(1298,1245217),(1299,75264524642104469267742834),(1300,13651581469692323971154),(1301,14765490293),(1302,990912328639144083),(1305,15839494325),(1306,1117025214175764685),(1308,1117025214175805648),(1310,1099010266179010764),(1312,132506923434160),(1313,14764843069),(1314,12765664863547799822362),(1315,170431214968882),(1316,8080637785666051260531),(1318,837768498281513018),(1319,1117022462577901683),(1322,8670956116773820227699),(1324,136903493386397),(1325,16107307057),(1327,127008023109834),(1328,120410953318602),(1329,8117409652433872838689),(1330,995413729243398294),(1332,1117025214578606288),(1333,14564335804),(1334,968389382498336903),(1335,986406526230118514),(1336,14832787660),(1338,72846488553444473883279498),(1339,114363102093451),(1340,792720405232156705),(1342,1058466323049431179),(1344,127243907139973097386860582),(1347,15839494205),(1348,15839469781),(1350,75264229273503114548084790),(1351,1504253408134668358),(1354,986407080079573106),(1356,9187564043225643262066),(1357,810742502202261534),(1359,136903694557298),(1360,247725470517559318),(1361,100065222246431),(1362,846849518089030855946956030024),(1363,4243233078744013463607),(1364,120410617782426),(1365,9187518998432873807986),(1367,9187564043225508806808),(1368,63779392733266),(1369,127006882013353),(1370,1630431714076123171),(1371,1099007517198532722),(1372,8634067138824709456076),(1374,66528037503049),(1375,132505916629165),(1376,1121528813870252208),(1377,3221569574),(1378,3246987262537337356310),(1379,13208332681419567013961),(1380,3394610785512663023642),(1382,1040449725517127830),(1383,13960339531),(1384,3394610784961363705887),(1386,129207784562893),(1387,1657386792527921231),(1389,1585333594590093344),(1390,126455716831366),(1391,409860003831472150),(1392,972895731106373811),(1395,8892168412026620747834),(1396,50032946708506),(1400,62128581705807),(1403,1035946675981140174),(1405,202317723697231),(1406,118211795632242),(1409,66196141802109452939427862),(1410,1121523315976634537),(1412,1040455771153162409),(1413,1121523315976364201),(1414,1121520564311597170),(1415,1044962122311319758),(1416,1040455772629557383),(1417,1121530463808970968),(1418,129206576603275),(1419,136905037152370),(1420,13208332681419566997559),(1421,129206576603341),(1422,11585037213481465954335),(1423,109412029908202684592807978),(1424,1121511768218574962),(1425,9187455947488468869303),(1426,986405980031524979),(1427,9150553451042149286071),(1428,21475762236),(1429,136905036882101),(1430,132506923425997),(1431,7302553858654636807934968194465862),(1432,1121530461929537689),(1433,1058466323049701515),(1434,1612416766616289350),(1435,1396163716932059167),(1436,50033617788953),(1437,129757070663794),(1438,8707921672962785788108),(1439,12322934004626561294410),(1443,1396146124410241031),(1445,136903895916658),(1446,8892393607397393498144),(1448,517946946456313882),(1449,87971601793047),(1450,120960038035644),(1451,1040449725516931207),(1453,1121528813870096557),(1454,842260002139848737),(1457,393248),(1458,134155184070813),(1459,1585329197416046624),(1460,14698561690),(1461,9187564045975429071030),(1463,1121528264315863244),(1464,120960977551387),(1465,136905037144268),(1466,1117025214175805647),(1467,63779392602162),(1468,132506923532469),(1470,66526628208672),(1471,108203325485551235583762487),(1472,1058472918307479666),(1473,409875948562153501),(1474,127558852821031),(1476,1810589),(1477,15839232157),(1478,87971601760283),(1480,66528037625944),(1486,1058473471284396146),(1488,1062978720179503218),(1489,124259244089458),(1490,1044962120432017577),(1494,1058466873409265803),(1495,62128313196576),(1496,6937391256114866212516770131591240),(1497,1585333595462623264),(1499,86446239810705903323439126),(1500,66528037503008),(1502,8707921659766699933834),(1503,8892371075658583056529),(1504,129757137559707),(1505,1022419930287661190),(1507,124257364779122),(1508,63475173277808086433841299),(1509,8117553798412569755763),(1511,118761684885527),(1513,579422437386274564424498511987),(1514,1085496717980704954),(1515,14832853149),(1517,1040450275608092807),(1518,972895730904850567),(1519,1044962122311057576),(1520,134156593627341),(1522,136903762043084),(1523,1040450275608289415),(1524,136903761952921),(1525,335904),(1527,14832836817),(1528,129207381868717),(1529,199018785882147),(1530,990912325082046578),(1531,132505916514461),(1532,136904768413877),(1533,134155184070837),(1534,126454307012641),(1535,1585333595127021600),(1536,1085497266461343889),(1537,1121528813870317737),(1538,129207381631133),(1539,2312442301262406305528384630046738),(1540,1585329197147611168),(1541,65288746528717261354746001),(1542,75263602025646816876478609),(1543,132502963167313),(1545,9187523510829668040857),(1546,265742616732360726),(1547,136905037144178),(1548,16376365229),(1551,1121516718302879858),(1553,963870386419859479),(1554,120410953392282),(1555,1121528813064970354),(1557,127008023150799),(1560,1044962122311327951),(1562,995415378779332754),(1563,8117553798412234236019),(1564,129207784603855),(1565,1058470170803519626),(1566,136903694917801),(1567,1121528264047395029),(1568,409868250168680467),(1569,8338914727845095194738),(1570,136349911810081),(1572,118211393020039),(1573,120410080518298),(1577,13208413748962376736809),(1578,14832836811),(1579,972895729294139506),(1581,129206509478033),(1584,1058460275534569670),(1586,62870636653084270002315400),(1587,120410818887794),(1588,132506923507916),(1590,1121528812326559913),(1592,136354006221005),(1593,86441553801713007995387935),(1594,851282596369686674),(1595,132505044304017),(1596,6715299469140554866704),(1597,1017933926604693618),(1598,1666430276136091730),(1600,1855545174051389472),(1601,127007486197895),(1602,1067473522573025395),(1604,1044962121035997319),(1607,1040449725517127703),(1608,104575441104955036557066263),(1611,136904365981810),(1612,1121523315305160857),(1614,136353267253279),(1615,130306356666570),(1616,1121530463137489065),(1617,972895730905047175),(1618,1585317101915709472),(1619,12618090910408166268950),(1622,1117025213437550707),(1623,136903694680245),(1624,124259378307186),(1625,1121530463473434833),(1626,9187564037178396377293),(1627,129754990026866),(1630,132506722214105),(1631,14362001441),(1633,1058472920589443186),(1636,103370832354893808502767703),(1637,1121528813870317781),(1638,6715331001493094449206),(1639,9150404803113427607606),(1641,70730204169238078947467402),(1645,118211392749703),(1646,113261912768566),(1647,1121528813870252205),(1648,132505044336785),(1650,1747451634491203618),(1651,1639371844329545772),(1652,175925820301344),(1653,1819509228529131554),(1655,7890704121567751854611087714009160),(1656,1121520564580032626),(1657,981904030141407378),(1658,129206643695786),(1660,32039412254177977467813894),(1661,120960977551507),(1662,134155184021661),(1664,71032730812578762820239498),(1666,129207784399021),(1667,14765400237),(1668,986407080079450226),(1669,1099002568590942322),(1672,120410752016538),(1673,1117025211356913779),(1674,238051180077078),(1677,1040455772025569414),(1678,127008023109782),(1681,8117283551094550700171),(1682,136905036890226),(1683,1040455773166624934),(1684,132505379766429),(1688,1396179110363324454),(1689,1117012564556595289),(1690,981886983817895994),(1691,132506923630768),(1693,136904768422002),(1695,9150670557277918281843),(1696,100065222451254),(1697,136903963148402),(1698,8634112154473641828406),(1699,65289927304997658451706002),(1701,134156257697949),(1702,117112015798416),(1706,8338910223695174844530),(1707,8892141388778314014750),(1712,16175177940),(1713,1058472916629209118),(1714,129207381893308),(1715,1080977172481056822),(1717,9150670548479275081843),(1720,3506207),(1721,129207314800794),(1722,569518312461471699435135221875),(1723,9150666051479267508390),(1725,1062978719843827884),(1726,925728),(1727,1035945575932018763),(1728,5050924178894741219592257083687110),(1729,1121525515335155826),(1730,990912328505090187),(1731,1116991675178483832),(1732,8523413693231168536710),(1733,1058472370632253579),(1734,13355924648408021327914),(1735,9150688560678224183411),(1736,16107307040),(1737,134706081128562),(1738,124806650757288),(1739,98967590600871),(1740,1693419988130340967),(1742,8634067138824910782578),(1744,1044962121572728967),(1745,8080511648040630501465),(1746,8486430102296889712670),(1747,1396179110363324438),(1748,1121521114201645228),(1749,114907086028887),(1750,1396179110094872614),(1751,990912328974811250),(1752,1053941280395296874),(1753,14563278880),(1754,927840490828922958),(1755,1035941176207327271),(1756,927827290380279867),(1757,9187564043226314096808),(1758,1121525511442636914),(1759,69521277926230652866912298),(1761,132505379938449),(1763,470967413034733159802024464445375066095622),(1764,1053944579600334891),(1765,9187464955233519591538),(1767,8043744285425212391538),(1769,7896044219949998620695),(1770,1035914785914806322),(1771,1035926881885814886),(1772,128653464830058),(1773,1053929183887450155),(1774,1117019163639873575),(1775,1085495067438088337),(1776,1396163716931960863),(1777,968391028141899890),(1778,175929444237344),(1779,58827831918618),(1780,11437373171306787553299),(1781,1121531013564604623),(1783,124807254859944),(1786,8855373998671816433804),(1787,1099003118413635752),(1788,517964540790104090),(1789,9187577548526832779416),(1792,1121528812259319953),(1795,15827824379233628250182),(1796,129207314800721),(1797,968390482009923719),(1798,8043618144497229717562),(1799,8043708259925788049435),(1801,1067482319538487503),(1803,517973337956999210),(1804,1058466873409659027),(1805,136903963025522),(1806,1121515066552057970),(1808,1121530463808970936),(1809,491551),(1810,129206509478058),(1811,1085496716705767594),(1813,1085496717511073962),(1814,120958427046002),(1815,9187496483181502464114),(1816,432),(1817,321),(1818,4026925088),(1820,131955220676639),(1821,12765664862997775466522),(1823,103915124400186),(1825,491552),(1826,108203325485551235583762470),(1827,112443752355270242096021554),(1828,416),(1829,32989308665882),(1830,14765433011),(1832,9187473961886441472114),(1833,503637843795665278203456558679590902759458),(1834,1058470171944542394),(1836,170427993702441),(1838,1058472920589369458),(1839,1117025214578606161),(1840,136903963377845),(1842,1414189110893436978),(1844,75264635300050911911919730),(1846,136903694655641),(1848,15839207605),(1849,111829881547431942942285874),(1850,134156258082877),(1852,1121528264047124661),(1853,70730646877534465519370282),(1854,11438062316066542846002),(1855,262471398731836522570574807046),(1856,1117012560395837527),(1857,1085462078800461854),(1859,131955221053552),(1860,238048294338592),(1861,927828394455941254),(1862,12618036865563303231567),(1863,70729761325728686972256298),(1867,8855473096552094556231),(1868,9187564044872695849074),(1870,70730646787462470421659686),(1871,13825605663),(1872,113262181204026),(1873,113262180384799),(1874,119857237147681),(1875,56825306493165181198278796),(1876,206716307021912),(1877,1121528813870317752),(1878,8043744286519219970071),(1880,1121528813870252237),(1881,8486322015906839584791),(1882,8117346603139205382289),(1883,896339319089276680710371368990),(1884,1080990366620844071),(1885,8043618185727237677083),(1888,10604478497),(1890,8117382631936224346265),(1891,8080601732130087682126),(1892,1085494517749383337),(1893,517972786523103285),(1894,65288783476248604570755222),(1897,616564870211051010642616639692),(1898,886435798775119776134854410298),(1899,113260301500449),(1900,8634098644228005576842),(1902,206716307046487),(1904,1121530463137374361),(1906,75263491412736369298186390),(1907,1080962878159519856),(1908,113260167282721),(1909,111829881506892948957519927),(1910,11437499272096353927190),(1911,131952066560054),(1912,134154177323165),(1913,1080966170586767418),(1917,8043618171435868438560),(1919,75264635367604908268863694),(1920,120410617389210),(1921,1085496712611577990),(1924,124528251687765581783891993),(1926,13208386729564038815799),(1928,58827899101210),(1929,132505379922118),(1930,113648177709826069249294394),(1931,9150620967646654177296),(1933,1080992565912535083),(1935,517972784979566618),(1936,10604445729),(1938,202317723697232),(1939,1117005967486820430),(1940,136349106503713),(1941,119860592590879),(1942,136903694672053),(1943,9150310227519171952656),(1944,465519862336850895076083253388),(1945,8634098657974585278602),(1946,945853786403782744),(1947,126457662455839),(1948,14832836640),(1949,1085496717980680364),(1950,102266796474422),(1951,50033684906013),(1953,126454441230369),(1954,1085494518219399313),(1955,14563377184),(1957,1022435325195247754),(1958,9150666051479267893455),(1960,517963990832963606),(1963,8634112156672665083962),(1964,66526292607008),(1965,1040455771018895529),(1967,65289853522526062416937096),(1969,11142315362309506523184),(1970,896339318646771018263444283420),(1971,9150422813659686715424),(1973,53198934889711963091337350),(1974,128103306305670),(1975,1117024663345430617),(1976,1117010367815032890),(1978,9187564043226314358990),(1979,166033839439910),(1980,102264782405665),(1982,132506923630780),(1983,131953677172766),(1984,711649014735487009),(1986,134155184078957),(1987,779210707002671249),(1988,55616380669045303061651592),(1989,48362825755862776908226697),(1990,136903896244256),(1991,720663361889706119),(1992,21476384800),(1993,3959676957),(1995,1117014218320576540),(1996,104576326557677776622018591),(1997,92487031332919954129707026),(1998,203417369329699),(2001,131951999451169),(2005,128652524994593),(2006,119857371365409),(2007,128653464518689),(2009,1080977170870444062),(2010,128653061865505),(2011,6174736416),(2015,6174670880),(2018,1080983771161509969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x954788811f1485 0x22d44648f1f0496 0x4d40ab80591136 0x40466d81d30356) (w 0x19cc2e8875680b7 0x24110832d068e 0x10c08f8e2d180a 0x340461d40098026)) (q (w 0x2441d85590482 0x1fbc3354009917e 0xd9c02d8009073e 0x6ac09a8157005e) (w 0x1240808cdb03a6 0x18c335400986ca 0x244328bdb00b2 0x124080802f06ce))) (q (q (w 0xbe2eb8b168013 0x21ec48a83bb0221 0x1fbc25e8025088a 0x16643a8101073e) (w 0x2ebc43e83750acd 0x12ec25e84bf0912 0x10f43ab405b8086 0x117c1c1805d010e)) (q (w 0x40466d81d30086 0x14a2055c02306ce 0xe140558a1d0a96 0x21e4106811f00b6) (w 0x55c66d887100b2 0x74c08081ab026a 0xf7202dc36710b2 0x8c74e8c3b10a2)))) (q (q (q (w 0x16c3f78559070a 0x21c402c8879041a 0x4d40ab800910b2 0x1240808cdb0356) (w 0x261b2836703a6 0x1e4a024c2e3031d 0xbba004c00901f6 0x8e40a8405983a6)) (q (w 0x54202dcf6d0cc6 0x21404382a10bfa 0x333c249405b80b6 0x3c402187db10da) (w 0x21600488db06ce 0x10c284887f1ecd 0x2446d80f1018e 0x8d2042c365010a))) (q (q (w 0x2ae0e98d23091e 0x122c0428469008d 0x3c400580110156 0x982023c00911b6) (w 0xf6c0b240858086 0x348c281849b142e 0x108c6e1843b010a 0xd940e98047006e)) (q (w 0x3c40288155000a 0xda023c00911b6 0x14400281d300b2 0x11a01bc8db01e2) (w 0x141b381d300b6 0xdc46d80f100a2 0x10479840378012 0x2c0aa80510086))))) (q (q (q (q (w 0x11e46d80f103a6 0x11c0fe81331ed5 0x236c02880f1006e 0x260e98009000a) (w 0xb043cf80ad00c1 0x83a01bc1ed0146 0x11ca023cac30076 0x16602181ad0102)) (q (w 0x16e4b68f3511a9 0x130c29e8dc709dd 0x227448a873900b6 0xd9443d88c11092) (w 0x22dc7d78043197e 0x1861ce8cd280b7 0x35542ab805b1e66 0xd943b78013000a))) (q (q (w 0x55c02c813506ce 0x20240d680431f1e 0x3b47d5802d038e 0x2752042cfb51f5e) (w 0xc82030c00500c2 0x1032051c8c9041a 0x18444e887f01ae 0x22dc042844f0146)) (q (w 0x23044248f8f02ae 0xd9443d836710ce 0x3ed47d581c71012 0x3ebc0d68043197e) (w 0xdb414786da810b 0xbfc19382050416 0x1b844f886f10f4e 0x82c02d40a39c62)))) (q (q (q (w 0x11143d382ff0556 0x21fc71886e1081a 0xd9443d88b7113a 0x32fc7d7836710ce) (w 0x16e42488c10086 0x28c02d82b505f9 0x219c4608e310dc2 0xe41b2887b06ce)) (q (w 0x71c40488db018e 0x3a9a02dcfaf1f56 0x28e63a82cd05ca 0x2fc08d8935010d) (w 0x19a443f86248157 0x4405581031d4e 0x31c43d886700b6 0x55402880a311b6))) (q (q (w 0xd9c1b280850eea 0x71c4048faf035a 0xe0a02dcfb51f56 0x14428c8505079e) (w 0x2143ba805b02aa 0x3ed47d581c71012 0x16c28f8faf035a 0x20240db81c71012)) (q (w 0x3ebc7da8fab038e 0x1ad45e7869080b7 0x28e07a8a6c810b 0x1d0456f8ca50d45) (w 0x37456f40ab93e2 0x2f609a89248177 0x30e48c8c0f1245 0x1e9a062c2430b99)))))) (q (q (q (q (q (w 0x1a243c5863105b6 0x3ee2848a2a81d7 0x27c69885690a9d 0x1d3c41e850d06a2) (w 0x7cc34587030d12 0xbf45e78614813f 0x1934114809f055e 0x1e44460884901f6)) (q (w 0x1b84724878313e2 0x133426884bf1c62 0x9a41a384c51156 0x17b430288d0813f) (w 0x108c146864d0b0e 0x17745388a6481f7 0xbfc063866f0ce2 0x13144558e310dc2))) (q (q (w 0x110c46441018c56 0x2314212889d041a 0x174c46881010446 0x3efc07d86490c5e) (w 0x22ac7218347013e 0x212426284cd06e6 0x27c43c886f11182 0x50c35a409f897e)) (q (w 0x4061be83c281f7 0x2cd2081c99f07dd 0xaac307410b8a96 0x4461068b190602) (w 0x2d3208dc8d31f6d 0x1554243411d8846 0x99c47e8ea8824f 0x50e47a81490d62)))) (q (q (q (w 0x1a343978293094d 0x23cc703415191fa 0xfb429041559ae2 0x1cc41d3801b0076) (w 0x245430e86b51f6e 0x3d4441f88b31232 0x226441b809c82bb 0x6c1158fb71232)) (q (w 0x1cc425386b50076 0x239200dc61d122a 0x14bc1d38bb10d7a 0x24547db89190e62) (w 0x206c3d6881e813b 0x2b020b1c81d1046 0x18720b2c423051a 0x19ea00dc01b1b4a))) (q (q (w 0x1d7474641698a66 0x1cbc38c8a8f084e 0x1eac7db891901b6 0x62e1c686c10f52) (w 0x63615b844f10e9 0x1ce45748cf91c75 0xc6c766418f922a 0x19444898d308323)) (q (w 0x37477641958b0e 0x70644687468377 0x1efc57484050835 0x1ce429941eb813a) (w 0x232a0fcc91503d6 0x5a210cc89b175e 0x2b4447280d501b6 0x20ac46a8855089e))))) (q (q (q (q (w 0x13147b88e8111ee 0x22e20b4c13b0986 0x2da110c84d02aa 0x22a205bc63d06ba) (w 0x233c2148e8d071a 0x89e45188bd11b2 0xb24074815b1791 0x175c60b422b88de)) (q (w 0x19d43a7423597d2 0x3aa446342398aa2 0x3efc20784f484a7 0x9862e88b8a84ab) (w 0x99e5fb8a331b29 0x2354401873b0751 0x9e603788c710da 0x1db42ae81a71181))) (q (q (w 0xeec620867a84ff 0x1bc43188670d5e 0x2ac39d827e8527 0x9e42858adb0526) (w 0x2ad44ba8ca504aa 0x245403a86b500de 0x2ae4f58d2880eb 0x31c06e866b0275)) (q (w 0x2e246c78a1684ab 0x149c09d87ff0a0e 0x1b441b889903d6 0x66c70786b5018e) (w 0x282c71f42798aca 0x1fec03482610f7a 0x98643b88310a4e 0x35471d8f9d1cfd)))) (q (q (q (w 0x347409d844f1bf2 0x1e0c063806d00e6 0x24547248adf0e72 0x9e42d482610292) (w 0x33ac5b1426180f2 0x2c7415d82b105aa 0x21c444e8e310d26 0x9e603c8899106e)) (q (w 0x3d1409d8f7102a9 0x21dc41880690f7a 0x7aa0aac26104f2 0x4ec304844f1f3a) (w 0x1e0c063806d1a3a 0x5242b28e4915be 0x98413c807902aa 0x88c12786aa82ab))) (q (q (w 0x20ec69880d90696 0x217456f84cb16c6 0x20dc4388e0f113a 0x38c4370819b1132) (w 0x19c42838d8e84c3 0x2b8457e42799712 0xb5436a427f88be 0xd1c0554293857a)) (q (w 0x111c15ace430563 0x2e9215ec07902aa 0x38b452642c18b3a 0x111464742c597ee) (w 0x34d43fd8ac913c2 0xe6416082c502fe 0xda422184bf0cae 0xb4615e81550336))))))) (q (q (q (q (q (q (w 0xa045d985090589 0x1a44ba87bd1416 0xa0609d8881122a 0xa02174cbd50cc9) (w 0xa0615e815505a2 0x29ac161827d1511 0x195c4d884371266 0x9f622183990582)) (q (w 0xb06184855505d1 0x203a168c7a50275 0x13dc250850f1176 0x2b444d7841d076a) (w 0x4ec0a48e4915be 0xaf4140827d05a2 0x376c4b142e982aa 0xa341c189eb068e))) (q (q (w 0x373c5058ec90546 0xb44174850717ee 0x66c140827d0292 0xa8e0aa82bd0582) (w 0x19c41a38f111bb1 0x10ec499863b05a2 0xa0413e81490546 0x55415e82c10336)) (q (w 0xb6404b829282ab 0x379c7888adf0503 0xa8e0cd83688527 0x3d143e2415582aa) (w 0x271c4b342bd80d2 0x1d2414a8e888583 0x19945ff87c5068e 0x22f416084230876)))) (q (q (q (w 0x5a438442c19a7e 0x38c448a89390e72 0x66c15e813b0582 0x55444b88bd1166) (w 0x3a0408d42bd80f2 0x22f415e827d0276 0x55603c8155112e 0x65213ec2d519d5)) (q (w 0x349c61884bf0406 0xebc1d841958886 0x20fc7408edd17fe 0x55415142bd917a) (w 0xb060cd8ed682ab 0x99e2e882671a7d 0xcc20aac1bd02a9 0x35f445c42d180f2))) (q (q (w 0xbbe0aa82d085d3 0x8c423b848f02e9 0x5d61a381d7096e 0x11e43ee87b30125) (w 0x102c2b287bf0276 0x1acc352883110ee 0x68471886fb122a 0x7ac09d4093828e)) (q (w 0x51e063806d1a3a 0x102c2b280930d6a 0x3dc2049c83110ee 0x21d20f5c4bf0886) (w 0x2b7a049c2ef0126 0x5242058565028e 0x8c642688c3028f 0x12fc26284430275))))) (q (q (q (q (w 0x5546be823085e3 0xba2049c09305de 0x2202049c09302aa 0xbf60f582319772) (w 0xcba049c1bd0125 0x379437886e313e6 0x31c7af87ec8613 0x2b143ca8ab7047a)) (q (w 0xe14661863b173a 0x85c584813b1ede 0x108c52f8421193e 0x2c540e58ba108a6) (w 0x2e04588874707ae 0x23420e5c0a90aaa 0x213439681cb0526 0x5546be82f710fa))) (q (q (w 0x55417482ef0126 0x1cdc00581068397 0x85e0308d1d08f2 0x554149c2fd10f9) (w 0x19ac7b742fd85de 0x287412a80110286 0x55446c80a910d2 0x24c2aa81cb05de)) (q (w 0x2b7a054c2fd0292 0xbf40e5886d04aa 0x26845dc41438126 0x2e7447e86dc8643) (w 0x26b410186b10556 0xc8412a899518e6 0x3d3409d81490aaa 0x155417e80a90286)))) (q (q (q (w 0x72c177809302aa 0xe6410b89cc8153 0x72409d41438336 0xbbc04981550286) (w 0xbf40a480a90396 0x31c06e83be8127 0x2ee2054c86d15be 0xc820a1c443097e)) (q (w 0x2a40a1813b0176 0xbf40e582ef0126 0x31c68e8eac8127 0x24c43a8861182a) (w 0x24e0de82ef0396 0x140c71a8135110d 0x285c339848d068e 0x32b42e8899f0706))) (q (q (w 0x1b1a054c0931d46 0x2a416840bb89c2 0xcc43bf80928153 0x29d2054c0a900f2) (w 0xd41e985d10f9e 0x55605480930287 0x35f401a8a550381 0x55604980a902aa)) (q (w 0x4ec06e88931f2d 0xadc64180c1022a 0x7261e9888110da 0x4ea0e5c0dd02a1) (w 0xf4c284811516fa 0x45464180c0822b 0x2a40aa81c907a6 0x24c05482370126)))))) (q (q (q (q (q (w 0x4561018f768153 0x202054c1bd0151 0x2f5c0604081805a 0x7264cf809282ab) (w 0x21b440782b71095 0x25a455c42179102 0x2a40e48093195a 0x2f4c246866084ab)) (q (w 0x24c12a8cad1572 0xc220e4c1c90152 0x9564408137069a 0x2b5a0e4c1c905a1) (w 0x722177c55f0ac2 0x2a1c78841c9837a 0x2da42d781350b8e 0xe0c67d8465076a))) (q (q (w 0x220459289f3133e 0x2c443a686c511aa 0x39243b180350ab6 0x4ea17ec0a90126) (w 0xadc34685a7166e 0x220417e886d0f52 0x7a217ec0a90ab6 0x2c4401a8d270d8a)) (q (w 0x13144698bb28613 0xbf4197c9f10e82 0x156c0e483090276 0x235a1a9c0930152) (w 0x1fdc49182690c5e 0x7ac48c8b6306de 0x18a0f5c5651062 0x4ea0cac443032a)))) (q (q (q (w 0x156c0ca8357865e 0x38c437d835303d6 0x72405485e705fa 0xbf66be81c083d7) (w 0x111426183970955 0x1c1c78089250e1a 0x6ec3be8019026a 0x2154436821701ba)) (q (w 0x1a3448a87310d66 0x6ee71886930f52 0x13140e5832110d1 0xd4c14981bb0f52) (w 0x15940f58f4d0276 0x102c054855b0126 0x119468841bb8392 0x6ea0e4c15b1e02))) (q (q (w 0xd1c78841bb837a 0xc247a58acc8397 0x33820f5c03508d2 0x1a40c487d1076a) (w 0x2a446a854b13e6 0x1e8c588874c842f 0x24141034293806a 0x2754015842301e6)) (q (w 0x8f46448587073a 0x2fd43a68ed91912 0x236412a880f0a3e 0xd40f58293042e) (w 0x14ac0dd8093193a 0xae15180a90336 0x22744a78db91e21 0x2a410bc19b00f2))))) (q (q (q (q (w 0x1512149cea304ab 0x1d0407b85091e4e 0x3b1c4f88a6f033e 0x11a45ab829300f2) (w 0x1f0207bc1bb0126 0x36d403484230af6 0x38b45fb80790fbe 0x3dc09d82550a3e)) (q (w 0xb4404981bb1d46 0x165c49140f7837a 0x3de07b82a284ab 0xd5a149c54b0c45) (w 0x2f435a41eb83d6 0x3dc0f58092817b 0x2342015c1bb0056 0x3ddc42641eb9772))) (q (q (w 0x8ac7c0430983c2 0xac7908ec10052 0x3dc01a81bb0336 0x34a2015c2a30126) (w 0xd3433887f90c76 0x131405e4093868e 0x4c33d876c81ef 0x1bc0a681a71882)) (q (w 0x21647ab8ca50776 0x20c4438888110f6 0x69e4f8874110ea 0x2be05280af1ae9) (w 0x60c33883471c45 0x12dc057800713c6 0x171c6df8e7a815f 0x2464211824b14d2)))) (q (q (q (w 0x2edc06380af097e 0x121c48a86b30dda 0x23d474040af8ab2 0x2454359819b0036) (w 0xe9c7ce860c8037 0x1cc4297844f00da 0x3edc3d48785122a 0x62c44b41839232)) (q (w 0x5a40c1883f116a 0x245439c86b30336 0x36c3d487850c12 0xac09d801b01aa) (w 0x2bc0158559090e 0x3aec03a401b8056 0x69c00d886110ba 0x245472487390ec6))) (q (q (w 0x179c0158559090e 0x1d62ac8d3e8037 0x85c75140af8056 0x28a470b418b815e) (w 0x227444d824b0a9a 0x11143d4878500f2 0x3a8c0c5851f1572 0xac00d8cad015e)) (q (w 0x62e719851c8037 0xbdc03c8261112d 0x1a2441e83ca834f 0x6ee1a781f30d16) (w 0xd4431782d90c25 0x9a426681bb042f 0xdbc56d811b18a6 0x220443c8f5716c6)))))))) (q (q (q (q (q (q (q (w 0x1bc443b883110e2 0x1e143a989f10e82 0x34c033422b8f52 0xd2c1048211072a) (w 0xbec2a68c150692 0x20243fa880506de 0x1a344f886f1100e 0x8467c982b70f52)) (q (w 0x111430a862b0cc1 0x9863d487851572 0x98428f82110ffd 0x32b411582b71f26) (w 0x2bc7248763034e 0x1ef200dc02b0036 0x53400280691382 0x4e43fd41a79102))) (q (q (w 0x21d441888771a6a 0x4e40be82168273 0x9a406184cd09a2 0x2d8c629836f051a) (w 0x21dc00d81a710b2 0x3d5c43c887b1062 0x1d4c4408e310df6 0xac05787a90f0a)) (q (w 0x16ac1da8a608273 0xd1c7b887d70b8e 0x2d8c1b7811b051a 0x1bec3b18139195a) (w 0x21ec7ab8e311c92 0x4e6057802b1102 0x6242d58c41048d 0x135a0d3cadf002e)))) (q (q (q (w 0x5a426783b3093e 0xe1448c847b0ada 0x107421084231266 0x1d8c0d383b50782) (w 0x5c35987390ea6 0x15343d48e4915d2 0x23540a48adf122a 0x231c42a88bd119e)) (q (w 0x5a62f3802b0336 0x108c1cd8f590275 0x28d41f0841d0842 0x5a4108c14d000a) (w 0x4e4057801b0056 0x15b42748a20842f 0x108c1c28fbf1232 0x69c1da841d0842))) (q (q (w 0x2ba43a987850ec6 0x219c6a287a91c92 0x85c43288611d76 0x6c2f3802b02d2) (w 0x2c720d3c139015e 0x85e7188693056e 0x4f42a686490539 0x12fc04f8217116a)) (q (w 0x31c06e80c30276 0x30543a98785051a 0x5a415b87a916c6 0x69c057801b0056) (w 0x27cc0c4413d8272 0x3e5c282416991aa 0x2cba0d3c135026e 0x1d6438883850202))))) (q (q (q (q (w 0xfc33d80fd0842 0x69c35a80db01aa 0x179c1da8a610276 0x215446384e70816) (w 0x15340b487a90ea6 0x32b401588cf11aa 0x2fc4b98db081fb 0x11140b8850703ae)) (q (w 0x3c242ef84a50fd6 0x267c5348385098a 0x119c20f8a390276 0x1c03487cb0876) (w 0x27c40cd8867029a 0x3442080c9150e62 0x5320b4c135184a 0xaec07242179892))) (q (q (w 0x363a072c84b037e 0x1fe428f866d1466 0x16ac12785c701ca 0x5c10b8d450312) (w 0x127c0b486b5018e 0x38c434989f10de2 0x396080835717e6 0x298409d88e31eb1)) (q (w 0x39665680e5076a 0x16ac2d7824f0ea1 0x4ec2e38a61076a 0x88c3eb809f01a6) (w 0x46c60a8b37003a 0xa341a383490696 0xadc5b1836f05f6 0x1bc4346876301ca)))) (q (q (q (w 0xac4f887a91c92 0x4e409e80fd195a 0x180a00dc01b015e 0xdbc78a84cd0c5e) (w 0x1bc43c8823116c6 0x220443e887513e2 0xac057c8771062 0x6c16840e58036)) (q (w 0x40617b875681fb 0x236209cc0d5031d 0x4f64f886f11282 0x18242628bb90441) (w 0x1e140a681050276 0x22cc34141058f52 0x2d8a0b4c1490fce 0x12bc0dfc2b712fe))) (q (q (w 0x1ea4346813d020a 0xfa467c41058056 0x5c6fc8f9901aa 0x6c08280fc8443) (w 0x134434040e581ca 0x3952082c777099a 0x39407e822b8ab2 0x9ac5b140fd8056)) (q (w 0xfac28084451d96 0x147c0c485ad076a 0x23440d88f1b0a9a 0x39243b1884d1196) (w 0xac0cd86331afa 0x91e6be88ca8463 0x39400d80fd0461 0x396107875e8037)))))) (q (q (q (q (q (w 0xc942d685f70311 0x1a2c3b9878d1c8e 0x1ea43c283490696 0x8a411181da81fb) (w 0x15347218b6301fa 0x8a601f84e08447 0x339c26686890ee1 0x3efc7db83e7075a)) (q (w 0x1f8c4f583828463 0x2d8c1b7828d068e 0x27c4378801b02fe 0x3c5416f860282ff) (w 0x2e442668b6306de 0x20c443b817f0e5a 0x1bc443a88791102 0x5fe01589f10f22))) (q (q (w 0xbea127c2111179 0xc9c06c81690412 0xdbc60a82690692 0x1bc40a4883f16c6) (w 0x5a63d4868d13e2 0x62c03c824f1c1d 0x22d40b48ebb0336 0x378c3ec42098292)) (q (w 0x34cc09d88910d5e 0x2e4426284cd09a2 0x4c3f382091172 0x22cc41f814d000a) (w 0x22f445a81691d76 0x6c015817f0292 0x12944a4887082d3 0x67c222813b00f2)))) (q (q (q (w 0x246428484230a06 0x1d040a68da30a8a 0x5fe48a873113e2 0x46c2ab8c431ee1) (w 0x220400d817f0a3a 0x5fe01589f10de2 0x14246888b6710e1 0x2e447b8819f184a)) (q (w 0x1d040bf887d1102 0x6c015887913e2 0x1a42b387d082ff 0xd241a580468413) (w 0x231c4f9832b052e 0x50459f88a307a6 0x236448a871b076a 0x67c231813b0412))) (q (q (w 0x69c407851f1e02 0x4de09b8135119e 0x69e621851d0aad 0x2da2127c1a11249) (w 0x1314127426188d2 0x5fc09b82610276 0xac00d8169026a 0x19cc30c8bd4826f)) (q (w 0x23920b4c5d1142e 0x116425086510b1e 0xc33d847f0e4a 0xed462084f509ee) (w 0x1b43de843b083a 0x21dc0cd80691d42 0x1ce44f887911062 0x21e435a8915002e))))) (q (q (q (q (w 0x9863fe813a849f 0xa6c14c82df057d 0x2d8c7218b911e2a 0x27c43c8824f10fa) (w 0x20c443b81370036 0x21d401588791102 0x250454086f4849f 0x3c0c4998a76853b)) (q (w 0x315c651827f014a 0x2dd2052cb2d18d2 0x29413fc5571746 0x25ca15dcc9d014b) (w 0xe941c18d87017e 0x203c7168bf703ae 0x107c56881b30a12 0x1f443f8843b1026))) (q (q (w 0x1e403480cf1146 0x231c15d813b0d6a 0x2fe09e88bd10aa 0x3e4c407810f0411) (w 0x4ec45e886b0fe2 0x2fc43686b501ba 0xa6c14c86aa8367 0x1f42104cb6300de)) (q (w 0x6e61c18c5b0372 0x228c0dc89f3080d 0x43c0d988d90412 0x36440787f10276) (w 0x3e4c43586cf01ba 0x2fc4368e310d6a 0x231c42a88cf117a 0x93c09b801b0056)))) (q (q (q (w 0x2ef4002895c817f 0x29a41c183f5164e 0x5a450b86730c76 0x392002c11f0ba2) (w 0x1b41a4834b012e 0x20dc1258f111bce 0x1e444d889d1132 0x2b1c00a40e58d6a)) (q (w 0x226441b8ad117fe 0x36c06a889b112e 0x1ad403c87410ea6 0x152c09d89f10f52) (w 0x179c0728487000a 0x174472f8bfe800b 0x4ec4f887410422 0x23a002c005014a))) (q (q (w 0x2d8c1b7828d068e 0xa8a00ac9f10de2 0x16015801b000a 0x3a1a047c5d114d1) (w 0xb42052c19b1282 0x4dc12780bf000a 0x16cc73a8e4a81cb 0x18ec31286210556)) (q (w 0xe142528383088a 0x108c58d841d083e 0x13145d98bff0a12 0x27c43a082170276) (w 0x7aa0b4c9150e62 0x355426282ab1bce 0x5a42ab82170276 0x14072814d000e))))))) (q (q (q (q (q (q (w 0xac00d824f017e 0x35f43bc40e5826e 0x93c05f800502d3 0x28e2002c13701ca) (w 0x155c27f86210c76 0x1ef421d8143083a 0x2fe0cd80691d42 0x11a405382e71065)) (q (w 0x21f47518261006a 0x220443c817f017e 0x2fe00d80050056 0x3960a68da30235) (w 0x173a0bfc0791146 0xd423482e703da 0x1b547cd41b38f46 0x6e616a8de71e22))) (q (q (w 0x354072885511aa 0x155c0d9813b0d6a 0x3960bf82f70286 0xb4417381ef0365) (w 0x29bc0538a230096 0x12e35a80c708d2 0x3dba0a1c0e505a1 0xe1422284a51afa)) (q (w 0x1cc41e98a031446 0x23420bfc13b122a 0x5fc6be884d0372 0x12c09d80d50286) (w 0x2fc17b80e50d6a 0x1409b801b0056 0x21f425f8b908097 0x37409d81a7152a)))) (q (q (q (w 0xac440887910b2 0x155a05fc0c70036 0x310c6d78383079a 0x4ec3f8851f021e) (w 0x3e4c06e80cd101e 0x268408d40cd90da 0x1acc0d3813b0efa 0x1bc405f80cd122a)) (q (w 0x12c09b86b513e2 0x396015801b000a 0xf342d9837b0705 0x267c511834702e2) (w 0x2a54053836f0aae 0x29e2348c4314de 0x1df475987fd10d1 0x33407280a70276))) (q (q (w 0x6c002819b017e 0x1acc06389f10de2 0xac02586b5122a 0x11040474005826e) (w 0xae7048bfe8037 0x285a025c8890275 0x4d458140a78c76 0x4147df40bf8346)) (q (w 0x22f2066c9f1175e 0x1a02072c8cf0112 0x12082c37d07da 0x132455e4005837a) (w 0x3e02087c043197e 0xc541fd40818102 0x3e2c0748ec50252 0xa47c0815b0172))))) (q (q (q (q (w 0x27b47608f21035a 0x239c69b4129806a 0x50e4738ac0826f 0x56e002859b026d) (w 0x259c659863f1b85 0x2fe46dd41718ba2 0x166c66f857b09a6 0x2c3c26c8cca82ff)) (q (w 0x5fe2cd817f1b86 0x140ad855b1d3e 0x8cc65e82c282b7 0x26cc66f8ac11d62) (w 0x32ca0d3c59b1a76 0x18d40d38d4d1ac2 0x168451341a78b36 0x140ad81a68367))) (q (q (w 0x50e0a18004834f 0xc4c4b280070741 0x197460c896d1b02 0x136424884890b36) (w 0x50c6e186371532 0x50e002815b034e 0x227c42688c305b9 0x5d20d3cfc50e5a)) (q (w 0x31c3ff87e10a12 0x3e4c435808516a2 0x10a44388e0f15be 0x2167e2819b034e) (w 0x341c13b8b8903b1 0x66c2148db518ca 0x140a1859f0846 0x5d674f81431c72)))) (q (q (q (w 0x5d20d3cb891a0d 0x3cb41858be71eda 0x50c74f80851ace 0x14ec04e4175800a) (w 0x3f147518ad100f2 0x1ea43c286090aca 0x50c0ba809d8276 0x3bc467e8db482eb)) (q (w 0x2f945c187ff1712 0x3f1403c88710a2e 0x194c25f859f0846 0x6e60ba8143000a) (w 0x35430481831f89 0x1ea40ae878501b6 0x5d425f81b90276 0x23942a2415d8286))) (q (q (w 0x23d406484cf0cf6 0x1b403986ad12ea 0x20dc3f086f10df2 0x10bc4a0889910e2) (w 0x3f1471c81758852 0xf940a180050616 0x57432d863f0706 0x2146b3415d800a)) (q (w 0x21674f814302ba 0x3f1471c842d02e9 0x1404284dd0286 0x227a042c143013a) (w 0x242a04ec07911d6 0x1ab44ba8bb7099e 0x1bc437c806d00e6 0x227c41b87e11282)))))) (q (q (q (q (q (w 0x18fc1c183e500f2 0x2742af85870cb6 0x1bec052409d8616 0x29625f890b0e92) (w 0x7e40c7409d813a 0x1e47ce88971c1e 0x18240cd89190942 0x35406d87a90f0a)) (q (w 0x4ec48a86b3176e 0x2141518565013a 0xdca042c0050286 0x3bcc438409d8536) (w 0xfbc26e817481b7 0x245a0aec42d023e 0x143c70d87ff1c5a 0x4ec0bacad10a12))) (q (q (w 0x36c71c842902ba 0x57631a8ca11f8a 0x29608f80a507dd 0x5d20c1c35d122d) (w 0x3cac31a8ca100f2 0x57475180a50276 0x13742bb87ec814b 0x222c08f83ef097e)) (q (w 0xd1c3ce87e082bb 0x47c1f78d4309ba 0x5240ae84290096 0x12e6b38fc501b6) (w 0x1da20aec11f03ed 0x12fc2a585ab0002 0xfbc32c85c70fba 0x21dc08f897102ba)))) (q (q (q (w 0x21c41dd88591062 0x1bc305400190ea 0x246407d8fbf0752 0x21ec000813b01ba) (w 0x20c443a887110b2 0x36cc1f7400190ee 0x3ea0bac11f01f7 0x5d409d8ad10a12)) (q (w 0x360c02582e90002 0x140a18085014a 0x39243b182228003 0x226c44c8837113a) (w 0x1e4025c0050c8e 0x15642f384871d46 0x285c2ab856a810b 0x3a8c568850907de))) (q (q (w 0x21431a828b0276 0x21679580050002 0x2960a28141041d 0x3245f5834b0e25) (w 0x25ac3f08de519d2 0x20dc4f88adf0de2 0x3a8c03c8899113e 0x3104037867a8193)) (q (w 0x3efc1dd83a90722 0x36c43d89190bd6 0x21dc418887910e2 0x214064800480df) (w 0x19d420d852e8193 0x5c06a8221071e 0x2b7c574850b007e 0x3a8c0a48ad11f32))))) (q (q (q (q (w 0x245439c87310b52 0x113c3d487851f3a 0x8641c5852e81f7 0x35433a86fd0836) (w 0x2ba4285803f002e 0x5245688f9915be 0x18247ce80fb00de 0x1ea439887390f0a)) (q (w 0x32409d844f122a 0x1be79580850002 0x3260178be507dd 0x2fa43f040d5823e) (w 0x1e401783ef1672 0x35409d8ad10a12 0x35603780051d46 0xd1c18b867d0dd1))) (q (q (w 0x25c46a18e2f0b8e 0x2c3408f8079113e 0x15ac1f740fb8aae 0x4ec56885090283) (w 0x3542ab8ea301f6 0x1bc04280050002 0x2f92000c2a31e56 0x86c6d0406f879a)) (q (w 0x2d2c65084d2810b 0x2fc206ac6390c6a 0x175c4c540fb87b2 0x36520a1cbe50ca6) (w 0x269c79681ef01f6 0x167c4cf814317ce 0x9c47968db481f7 0x167c07d8143133e)))) (q (q (q (w 0x36a42eb88cc81f7 0xf642828bf10f1e 0x269c0378cfa8287 0x50c585827280df) (w 0x2fe4037883907b2 0x1be4cf80fb010a 0x1b9c33985e31b69 0x227c4cf8b6f0712)) (q (w 0x1be037855b1616 0x30142d98b0b1b69 0x2f2c3208c8517a6 0x147c16786710ce6) (w 0x1bc46f283471b72 0x1e444f806f13e2 0x3a8c000800502b6 0x2160af874a80df))) (q (q (w 0x142428f8db90a91 0x2fe42c386e881f7 0x2c5c6da83470b8e 0xa5c07d8e1b1a86) (w 0x18d40818ca1097e 0x1bc03c80d5113e 0x1be00080051d46 0x282479d826f1141)) (q (w 0x156402580d597aa 0x1e419885e710e2 0x307c77f404b80de 0x2bda07dc4690c6a) (w 0x325a0a1c469183e 0x22bc2ab8145984e 0x1bc000804b000a 0x5fa000c0790662))))))))) (q (q (q (q (q (q (q (q (w 0x12e2cd81710ab6 0x36da037c0010545 0x243c05f415b80f2 0x110c26c8c2a817f) (w 0x5fe31b8b3082eb 0xf4c01584c5017d 0x2fe6388e5c8057 0x41621681051f7d)) (q (w 0x1ad20c7c1e70471 0x6e66f38f110502 0xabc22e83930165 0x3a740ecc58d0572) (w 0x21dc1068ed50602 0x21ec42c88791062 0x79e3d487530d1a 0x4164f887770209))) (q (q (w 0x7ae03d867f0d31 0xec04a81f7802e 0x83415986ea83f3 0x1d4c4118eb70a9a) (w 0x208472487630f52 0x3e12104c24b1022 0x13b45bb85af0c56 0x39243b1850909d6)) (q (w 0x8462358536841f 0x63c06f811106e1 0xe3458c80711bd2 0x38c437085a9041a) (w 0x288a088c7a90ea6 0x11a42a58189076a 0x30210cc24b1886 0x110c47740c1933e)))) (q (q (q (w 0x12fc5ee4221897e 0x26a43508c968467 0x93e16686228473 0x37e2130ce970dd5) (w 0x10c65f426f9276 0xa6e06f88fa8503 0x8e04680230749 0xa8e72a8895124d)) (q (w 0xa8a159c0830cbd 0xfc0fb42a397ae 0x152c77585548577 0x131c2218030857f) (w 0xb7c0f942c3897e 0xdbc08286890532 0x13441b9809d0c9a 0x1bc43c88281099a))) (q (q (w 0x20444f887fd1722 0x208c41385891042 0x2762d480051056 0x3363fe82810199) (w 0x150c140880d0a61 0x1c5439589751812 0x162432887910f32 0x1d603a809c820b)) (q (w 0x27b405b8d5706ed 0x1b4c05385d11d82 0x1d44f886f10a3a 0x291a03ac005013a) (w 0xadc71882470dc2 0x1ff443e409d815e 0x38ec39440a790f2 0x16f42e285c7076a))))) (q (q (q (q (w 0x20ec4fe824106d6 0x1a4c06388a7026a 0x38c43d387770e72 0xa042ac89f1122a) (w 0xa0405380af856e 0x27603a822b013a 0xc046f4803d03ed 0x73c14b820d127a)) (q (w 0x1b3c3708d7d0502 0x236446782b71c62 0x102c04e888110aa 0x334438409d800a) (w 0x21dc43c887d01b6 0x2ff40ab88a6816f 0x1e9c0638101041a 0xadc71886e105f6))) (q (q (w 0x3340578100819b 0x27403a85a9016e 0x106c06b8704815f 0x22f411380e5076e) (w 0x2cfc1c683b50c4e 0x1cc40808281188a 0x10a448a87410e36 0x228c46c88cf13e2)) (q (w 0x2740578855118e 0x2762ac8d3f00ea 0x21f405382811af9 0x162414e40a79102) (w 0x17d2057c20d1102 0xe144e7841f0846 0x21cc76e891b0f2e 0xa5c05780430502)))) (q (q (q (w 0x21f44408589041a 0x46a057c09d10f2 0x221400480b79ede 0x1d4066cd7d1b22) (w 0x18c42408aa481b7 0x1ae435b87890e16 0x21141a5834901cb 0x1ff42c985951652)) (q (w 0x1620fbc55f098a 0xb47c7862502ae 0x39f43a380c70556 0x3e447089010f9a) (w 0x1bc4370862b03ee 0x38c449187f70e62 0x6b4205891513e2 0x105414084c5039e))) (q (q (w 0x10c6c582f7039a 0x2bc04e807501b6 0x163436d82fa80b3 0xfc437082490486) (w 0x35542a58e311586 0x3e3c076876f02ae 0x6dc3a68013005a 0x31140e68d8b082a)) (q (w 0x4f40d680431e52 0x23644678ddd052e 0xbdc0578059118e 0x40402cc09d00ea) (w 0x2bc424285cc80eb 0x2ca40fb834b15f6 0xa6a057c4c50b26 0x3ae444f89011bd2)))))) (q (q (q (q (q (w 0x1b843a980af1196 0x1fdc39886f10eee 0x27c471887a91246 0x131417b80a7122a) (w 0x27402c80750502 0x63c58c40758b52 0x1ea437087531bd2 0xa0403b80711c62)) (q (w 0x228c4678ddd0202 0xbdc02c80751102 0x2ffa02cc09d0b52 0x23a03ac4c5023a) (w 0x174459d801b1b86 0x2760c580588037 0x36aa057c6431631 0x161c50b89670a12))) (q (q (w 0x13143fb89230c56 0x40621d808e81b7 0x27414080db00b1 0x40405788a2823b) (w 0xa0408e88cf1e52 0x16406a854b013a 0x2760048f7080b3 0x31c06f8b8d0659)) (q (w 0x38c4370820d05fe 0x3872057c4a90522 0x47a08ecdbd009a 0xba0a1c0c90286) (w 0x2a6a0c7cb1b07fa 0xba0c8c191181a 0x4745f4802f8a46 0x89e17b8368836f)))) (q (q (q (w 0x8ae5f28c3f0705 0x90e43e8eb91a61 0x38c437082f71afa 0x107c2d98cb28493) (w 0x15bc1c285870842 0x35f44658eb90dd6 0x92431a83390a96 0x1643d4875305ee)) (q (w 0x158c2ae86128533 0x98613088ca8537 0x152c0a180311afa 0xbdc14c82490672) (w 0x50e02c87a90ea6 0x99412880970175 0xbfc01e801703c6 0x83449e8d3105f6))) (q (q (w 0xd241028e528177 0x211415b834b1a62 0xa5c59480bb10f2 0x27c437885a904a3) (w 0x182471886e10d9e 0x50c02187a90f0a 0x16432385591caa 0xc040fc826e84cb)) (q (w 0x126445c819b039e 0x3e8c426887d1d72 0xbdc2ac8e5504ca 0xa0471886e11c92) (w 0x1052132c40b0286 0x26cc25f8be901a2 0x8341f840d18502 0x10545f4811c84df))))) (q (q (q (q (w 0x161c1378bfd039a 0xce40c7854b01a2 0x50c02c82f704ca 0xa5c05d8b28823b) (w 0x9420c7c5a90177 0x191c2d4818f117e 0x1bc417b824300b2 0x38c437086cf13e2)) (q (w 0x7aa121c7a90f0a 0xf40cd8de9039e 0x3b5c43888370726 0x83458c86eb127a) (w 0x1d4c71886e10d9e 0x2c5a128c2810f52 0x226c57d85c71712 0x1ddc14b825117fa))) (q (q (w 0xbdc19c854b13e2 0xce42a5826100b2 0x50c140811d0486 0x16417b87a90ea6) (w 0x50e1e98154823b 0x2ba0aac0c7114d 0x25c17f4243835a 0x90c140425185f6)) (q (w 0x102c56a885e8487 0x9961068d3084c3 0x164137cb2d10bd 0x9ba14cc40b023a) (w 0x156406a426f8816 0xa34496429d823a 0x2c5c69283471c6a 0xa7402c811d0ba2)))) (q (q (q (w 0x21e458c8870859b 0xb765c48bfc85b3 0xb7408888990485 0x34942a5834705b2) (w 0x1d4c2e880d5162e 0x16408e83690f52 0xa74166828105ee 0x2f5c70c40598532)) (q (w 0x1d64bb80748223 0x147208ec35d1535 0xec41d407580ea 0x39640f9828909c2) (w 0x35c1a583491a62 0xa0425486e101be 0xa5c15b8e310f4e 0x205c40888211afa))) (q (q (w 0x296c2f84243904e 0xa6400488848533 0x16405482430533 0x4f46be80b71afa) (w 0xa8c6fc8874816f 0x3c94438853f03f2 0x1c8413682f915f6 0x165406f80d706a2)) (q (w 0x1b3c3c2815105be 0x12a43fb89230eee 0x71c4f88e310f52 0x3dc41888297039e) (w 0x2a4418887710fa 0x2dc140804300b2 0x4d4144883a83f3 0x1b840638d31114e))))))) (q (q (q (q (q (q (w 0xa7615b8e310f4e 0x164054824303f2 0xa7444041f9816e 0x2a412180b703f2) (w 0x1ebc40740b780b2 0x90e0c580b683f3 0xa8e14080db1101 0xa02166c0df168d)) (q (w 0xa7441542dd81b6 0x16405482a305ba 0x1d9205bc243016e 0x3c408c87b30966) (w 0xbdc33581c5018e 0x2dc2aa80a91ac6 0x7d2078c88100b2 0x188c4ea8b150162))) (q (q (w 0x18ac2118bdf156e 0x193c27288710b0e 0x23f44ba8baf1dba 0x1bd437c80311ee2) (w 0xbdc43e894101e2 0x16405b855501aa 0x19ac0e284188163 0x952012c555004a)) (q (w 0x21347b7828f0692 0x3c66be8b631c86 0x3c47b784351eb1 0x3c617b80311afa) (w 0x942aa80d50aca 0x16405b80a91ac6 0x4f2012c0b105ee 0x16405b855501aa)))) (q (q (q (w 0x8bc5ef4025804a 0x2c62aa823d173a 0xbac4ed822d1b2d 0x6a436f413d8262) (w 0x3b417f81191a36 0x80c09e80c701ce 0x940d680a91ac6 0x2dc2aa80d50162)) (q (w 0x93a076c2f700b2 0x4c46bd80e71b26 0x35dc11d81fd03f6 0x6b40548d6301da) (w 0x155406a80b1004a 0x105417b8059016e 0x9402180bf039a 0x39b2012c059016e))) (q (q (w 0x2b5427940a997d2 0x398453881228163 0xe0a05bc64117ca 0x33f205fcbe5187a) (w 0x2fa415940e78a46 0x19cc5d68bbc81db 0x4662eb851b079a 0x4640128f8d0705)) (q (w 0x17645b9413d844e 0x221400487cc8353 0x161c5028298838b 0x171c2eb8be5060a) (w 0x9c20fac9f10eee 0x35ec2dd8b3d07ee 0x1e9a058c0b103ea 0x281477380a90fa6))))) (q (q (q (q (w 0x1ddc17b8bdf0b0e 0x8b446641f593e2 0x18ca117c59f0afe 0x8bc2e381f5056e) (w 0x1640128d7b0bae 0x258211dc2f70062 0x9cc2de83f70106 0x7fc0fd85d904e2)) (q (w 0x89c058823b0107 0x2c609e802500b2 0x39c42848f47195d 0x2dc2eb866d03f7) (w 0x2e241b040b78c82 0x184c315866d0cde 0x2fc2eb8633056e 0x1ea43c280b71b2a))) (q (q (w 0x2de2a58059004a 0x19b43378c5513a5 0x184c222862b0246 0x176431982b70c2e) (w 0x1643d480b70f0a 0xba205bc54b004a 0x2dc0188633057e 0xbdc09e80b100b2)) (q (w 0x28ca058c7a90f0a 0x36cc75540b783f6 0x259c0b8842313ba 0x2c42cd80531a6e) (w 0x7d2058c059004a 0x2f7c2c38a050932 0x35ec2e385d7045e 0xbdc4f887770502)))) (q (q (q (w 0x94041802500b2 0x2a451240838162 0x10545f48c98817f 0x144c02c8025039a) (w 0x365209ec0b10086 0x144c05f813d0352 0x9405880830086 0xc4415f8ea4827b)) (q (w 0x2fa0d4c28100b2 0x2ac205fc64101ce 0x1ea43c28613031a 0x36542ec8d4a81cf) (w 0x1054073862b1dc2 0x4f40d480bf039a 0x20c2a587a90f0a 0x2c41408059004a))) (q (q (w 0x3b408c80e68107 0x37ac7ba89dd0a96 0x32cc4f685350c56 0x174469b896702e2) (w 0xa04041859b00a6 0x16401280b10086 0x326418d84d28107 0xc2058cbe91d56)) (q (w 0x1e841c140bf8a5a 0x92073c00b0296 0x20c17b80591b06 0x16626e8210804b) (w 0x2ac2041cd7d11a1 0x128c059861705b6 0x163406f80d71eee 0x21f40f3820d0dd6)))))) (q (q (q (q (q (w 0x21e47ab8ed510f6 0x38c436782f710ee 0x943d487850ea6 0x234405d88c88233) (w 0x1b8436789f10de2 0x3aca09ec0251c62 0x99443f813502aa 0xa0408c813d1e3e)) (q (w 0x38c437082f70492 0x2c944cf8b6e8233 0x52e0f18308827b 0x5c64cf898716dd) (w 0x2d8c078800914b5 0xd346be880b11b2 0x320c6c5651c86 0x1d1c0e88ec500ae))) (q (q (w 0xb0c4ea8b050fda 0x3efc7db8423097e 0x5c45c488b9041e 0x3607c81350ab6) (w 0xb3c02bc4751e01 0xeec10787e48353 0x2401881a91172 0x3444f806b0f9a)) (q (w 0xd346be880b01f2 0x3c7c5038135068e 0xbdc0c680830496 0x46415b89150e72) (w 0x363198227004a 0x64c24780b908e9 0xaea041c51f1e02 0x2cc2e585af15f6)))) (q (q (q (w 0x18bc06f80d706a2 0x2ca432781510b2a 0x1ea44408f711dba 0x27c43c887770de2) (w 0x21ec43b8e490ec6 0x3c0409240f9804a 0x293412e8475009e 0x3b1475a8153077a)) (q (w 0x10c1c0852300ba 0xf547bc8f8f0622 0xeec438404f835a 0x55c43a8e3b00c2) (w 0x49643d81351306 0x2fa464c8f871499 0x3e4092804f0152 0x66c0e381cf0f7a))) (q (q (w 0x1ce41ea8f790622 0xa0402181ad122a 0x3408c887d004a 0x13e71886cf0296) (w 0xd2c06b820500cd 0xec43f8f770692 0x16c1258f1f140e 0x1ea43c2829b0d9e)) (q (w 0x38c437082b7059a 0x209a01dc281004a 0x21fc09a819d02aa 0x13c01d88d11e3e) (w 0x9471886cf0296 0xb8c373400d801a 0x9417b89a90472 0x1a3c58b403b801a))))) (q (q (q (q (w 0x145437c85c712ea 0x171c3a2404f9bca 0xd1c6a18d250a12 0xec053404f809e) (w 0x1792033c0250aae 0xb7c1a3835104c6 0x12a43fb85950c56 0x20c44408f711dba)) (q (w 0x21f414b804310ee 0x944f88791038e 0x115a053c6330502 0x2a631a8ee11c7e) (w 0x29a07cc0c703a9 0x3de418880670152 0x2362033c633001a 0x140b38d7d019a))) (q (q (w 0x208c3fe852a814f 0x1042066c8270502 0xd1c57d8af10b8e 0x1fdc594862b03ee) (w 0xa5c13d8edd098a 0x1e443bb86f1001a 0x1cc471886cf13e2 0x16c0338281122a)) (q (w 0x3d8a08cc025014e 0x230c46580af06d6 0xa0402d80cd0232 0x38c436780a7035a) (w 0x336012800500ce 0x209c42181c501e1 0x140338d7d11b2 0x23e2078c0cd0aca)))) (q (q (q (w 0x2e2451e866d07f2 0x12142f4873e8233 0x1e2410086310d86 0xd2c34186b90d76) (w 0x2ca42ca87f70692 0x20444108edd098a 0x1e4437882810a56 0x54e724876313e2)) (q (w 0x25542d783b90d0d 0x35c37241558496 0x172407586af02af 0x1fdc2c9848502aa) (w 0x3ae72487631246 0x94c3fb859301c9 0x27c43c884c51dba 0x3ddc10289150e62))) (q (q (w 0xd2471886cf0496 0x27c43788b290696 0xbbc0758af081cb 0x3944f88777098a) (w 0x15940a58b29069a 0x1b3c4f886f10502 0x22f2072c05b1c62 0xfc313807b1b1a)) (q (w 0x1a5c10085b1076a 0xd2c34586830e9e 0x2ca442a88c70692 0x3ddc0e782050416) (w 0x92c0a980e5188a 0x392437886cf0ec6 0x1403389f11c62 0x16c00680cd0aca)))))))) (q (q (q (q (q (w 0x1292072c02501e2 0x3cd42cb8445070e 0xa3c73282ab055a 0x1a4c491828106d6) (w 0x55c3d340eb9c62 0xd2c0a9c6db0d06 0x1dc03882050692 0x227c0758ac30952)) (q (w 0x1fdc398862b0232 0x73c3e689151e36 0x230c47088d91ede 0xa0402d80e5109a) (w 0x19c01280f10086 0x33600680cd0aca 0x3492072c4dd0885 0x234436185c70082))) (q (q (w 0x19c72487631afa 0x33401d854b001a 0x13c40d4041804a 0x9ac1b640f1904e) (w 0xd1c73281e5055a 0x1b0c2e383eb1a4a 0x62437886930ec6 0x92c4f88e311c92)) (q (w 0xec2a5804100b6 0x19c0068025019a 0x10ec011841e801b 0x1a6c26280e28047) (w 0xd2c14686830186 0x740028e4316c6 0x1e9c71886e105f6 0x135400ec00d056e)))) (q (q (q (w 0x3c7c6d380950186 0x1b8441088111056 0x205c72183491c62 0x20945b18291051a) (w 0x2ac0128005001a 0x1ebc72187f3068e 0x344f886f1102e 0x2e14698403b800a)) (q (w 0x38c4370855b0412 0x2dc40c04041904a 0x16bc7888ed7076a 0x355c2e383471bbe) (w 0x104716866d0ce2 0x3b743fb85870c56 0x3b044f686d3098a 0x92c415803b0502))) (q (q (w 0x1e447248763102e 0x14006882513e2 0x8346d6403b804a 0x20c443b887906a2) (w 0x19e19780308083 0x104698842b0012 0x390c421803b05ee 0xa441478e310dc2)) (q (w 0x30a020c17d16c6 0x15a04ec7bd013a 0xc415e81c9034a 0x15942f382f7032a) (w 0x32b41ef862680af 0x15c13c8031057a 0x254456867b0072 0x33940f9883b026a))))) (q (q (w 0x31c0f0820b0506 0xadc6d38d310536 0x1042b2809d0692 0x210c01d85e705ee) (w 0x27c43c8891512ea 0x1ea43c28e310dc2 0x2d8c148828f051a 0x156c0068e43068e)) (w 0x39804a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,927843790100889631),(1,1805962143481282566),(2,16644522015),(4,118208171581585),(6,16107651127),(7,98967590600851),(8,14161666199),(10,16174972960),(13,614091105937186060726479470706),(14,22655349512648233850669956125299423840413465903122),(16,136903090692231),(17,72846267097939445693022353),(18,15772106807),(20,113811735502881),(21,581898014790249660051473293334),(23,1121525513590120562),(24,14362787926),(26,14698537099),(27,61964200569817425712857222),(28,74960263712034098453602336),(29,136351925387319),(33,1761313),(34,1040418382992457758),(35,255045873156956282998569000978),(36,54710497992602620552970380),(37,9187564043224971616371),(38,1121515066619011186),(39,1121458986961985568),(41,16174653495),(42,936862535705043083),(44,1121516718168154259),(45,15704342561),(47,16174653597),(48,8634116677870652891271),(49,119309226369078),(50,1121528812796502220),(51,117659958976544),(55,113262180171807),(58,8892393622240800464928),(63,8671010155020405497970),(64,35394975372388326405099088443415281697),(65,542282421675042377043832676467),(66,120410281844875),(68,103367400792108542871592982),(71,1117025214511497424),(73,72845898018891648417095734),(79,70726625077493881668821024),(80,4462669911486872350414054800588938),(81,968389382498361479),(82,255045873415228714428810911771),(83,136355549495328),(84,9187518966543210659898),(87,396188871173131056457101828151),(88,9187564043224837619865),(89,32342455257716895141478406),(90,1121528809910419486),(91,136905036832800),(93,792375328036014906303717367863),(94,8080070268882895757334),(95,963870379506663455),(96,1058466322848497798),(97,1085464275340427296),(98,32947139713123221101830187),(100,1121525514597228658),(104,9187523495978743554081),(106,132506923581626),(109,132506922721367),(114,1121523315238363289),(115,75264303258652637337378930),(117,31240946848219931657663148329811354825288034041889),(118,136902889373849),(119,1121528264047394930),(120,75264487635994439017824286),(123,8080218887670598983702),(124,716157013416091671),(125,9187564036628506329202),(126,492748808054210104164257477494990757494818),(127,120410214711410),(128,9150670557278186889361),(129,136903896268914),(130,2454453846526764026765103103336482),(132,954876933744763019),(133,1612416774937829446),(134,1058472920455176306),(135,66528037380129),(136,1058466322848129171),(138,166037463900202),(139,1080982120619196528),(141,8120893472),(142,6973643971367699456030),(143,995415378846400626),(144,136904768463029),(145,75264635322574959376261330),(146,470989680423152722421337227894476973465658),(147,8892389116448660373618),(148,8117553794562332540961),(151,55315034689386229911437448),(153,16107610289),(155,132506923630624),(156,156547502900490542402913964823707813863430),(157,14362820694),(158,75264487762128770401165427),(159,708176662587380121594640662619),(160,9187496483184052977778),(161,1058466322848129158),(162,1121528813534797938),(163,38385657297625856647109243543734190111),(165,20268843043),(166,126456119214201),(167,143611321533501596293037899782),(168,127243907144467899847467030),(169,136127403725285998583233989503951845801990),(173,1035941176207007775),(174,9187460451637449138290),(177,569518312424578215683681878046),(178,1121528813869211697),(179,131951998795806),(180,131953609408543),(181,986406528108871734),(184,9187559541275484610714),(185,9187564034978701623374),(186,136904701567183),(187,3383607),(188,116562125734033),(189,1085496717980836020),(191,1121513417552896114),(193,9187329823606205292658),(194,1121515618656813170),(195,8486470661086244921458),(196,58830449360938),(197,16175161376),(199,792375328036555339358983217207),(200,41376602795179631681776243646213005342),(203,1396172515172605977),(207,990912328974418034),(209,1288047087694594070),(211,11879686301),(215,10469253151),(216,1080966175754780784),(217,9187564043225643221106),(218,9187473964635891630194),(219,1121525510368862322),(220,282282669899700407778874220570),(221,479134189678546691000705604567880144519197),(223,1396179110363324448),(224,8855423544313554976880),(225,1085482420772519966),(229,103911029956634),(236,1282446674325913446501296919814730836045250594),(237,517972787999858726),(238,6912663574),(239,80273610948643),(244,91819019944070),(245,23575307996200166655868934),(246,98416089710726),(247,124804368777350),(248,282282671486147433461031764002),(249,14905419600110310195234),(252,11807033185651661430816),(256,194621209362531),(259,508963938403745824),(265,50180425894264476946820392258879422498),(267,1035946125688234105),(268,66196621561622236322684987),(270,100066833784966),(271,15436406921),(272,9150553448289477115993),(273,60150000983179944356001973506534555680),(276,1823999083052941318),(277,1121528264047386828),(280,60150021258161001077581892936331001888),(281,968387730009546841),(282,9187537015030875889778),(283,8671010166567828144242),(284,9187496464489939107954),(287,616566985314505793359047762065),(291,131956831207456),(296,170427993604115),(297,206724829847640),(299,393241),(300,1058470170803527819),(301,102266125508746),(303,128654404575370),(304,1121528814138835151),(307,614091105937141006585109389427),(309,490934144315301922),(311,136905372819663),(313,1058470170803470504),(315,8855374001421468041352),(318,3689583028862850424850),(319,74962293200719307907653746),(320,704545),(325,9187564036078750515314),(329,134152364900451),(334,716135566630379553),(338,12214255649),(339,7895918115859816964126),(340,1121528813870399654),(344,132501688172605),(346,132501688172576),(352,113254932422687),(354,72845898036935740183429178),(355,170436315242534),(356,100617327632498),(357,102816350888050),(360,131955220021279),(361,837768498751094899),(362,222653386579986),(364,886434588963856399786253434935),(376,1040445325859299417),(378,170427993694230),(382,8855423544313554976800),(387,1035947225468428422),(392,102265050841121),(398,1121508469750571122),(405,7583793184),(407,8120885280),(411,1103502319323422907),(412,1121525514999611506),(424,247606446115881701997610811420),(427,117660227412000),(440,47834259308566),(443,1085497266796888209),(444,1058466323385409650),(447,1769969634775760968),(490,102265185058849),(503,136903963377778),(521,2332724718724998253256490438705158),(537,202317723697169),(545,127008090284239),(547,927843788289327136),(548,517967839459205205),(549,136902956515442),(550,1117025214175772781),(552,132505043869767),(555,136901815410802),(557,11437499269896189689875),(558,284758551601791832739608313890),(563,1085485721588998279),(564,120410953375858),(566,118211661160562),(567,120410684416114),(574,15201202598604197003296),(577,13873626949019069382708),(579,1085496717980942542),(587,4243161013453393764378),(594,1540279456911474758),(596,491568),(597,1540278906820018198),(599,131953609588768),(604,9150580474289180573846),(608,61964384938171274156474513),(617,9187564043223227007144),(623,1044962122311057585),(624,1823976541990764550),(632,1558296054712647754),(633,1121523315238363340),(634,1558296054712582170),(636,1121528813870309583),(643,16174719133),(648,71032472540120391053631603),(654,175938035605536),(661,136350046027809),(662,47832447057951),(675,75264266311108648865300594),(681,3691298838),(682,129208120270962),(683,15705358563),(684,15436898419),(685,15705333875),(709,75264524646616315769307288),(715,277330306866150144393750085666),(716,487304290122605574901487157185215698616354),(731,517972787932479526),(743,1017933926738837618),(746,616566986015657720641381187614),(749,1058458625931321514),(752,132505379643537),(764,136905372663886),(765,990912328639144093),(772,1666451723256750181),(781,134705409581170),(783,124808731189362),(785,134155586650226),(786,134154512908402),(788,124258908258418),(793,131953878056992),(794,16712114290),(797,16443416690),(810,132506923524303),(811,8892371096552592826482),(829,1751918947952836614),(833,14315123789751604543522),(834,2312442300355490579888528234397714),(837,15089887040847405711394),(838,3449143),(842,114363102060679),(846,247724370334834713),(852,10470162465),(854,3383583),(855,1747451636638908488),(858,17594266632214),(863,136903694680178),(864,463919145969901590),(865,1630362445917470779),(868,13825720464),(870,3481903),(871,3547439),(873,14832353313),(875,4464580488581160943638),(880,3547447),(882,213860313481234),(883,1121528264315601077),(885,1612345298024710199),(887,80273610948709),(889,9187460452737296728210),(893,3547457),(895,846816880043695580120248672326),(896,3285347),(903,7018293144695921463864569297854494),(908,3481935),(910,1117025214511497404),(915,711649014735487006),(918,8855419042361449373723),(920,3514711),(922,65289927304997659861041304),(924,3514715),(925,14351814606019314769930),(926,1035908187906162790),(927,66526628208720),(929,30226060350676993581531154),(937,3449191),(938,1098998170074448028),(939,1080990368232030240),(941,3959685149),(944,1445714861195280443),(945,3416427),(947,3481963),(949,517972787932512298),(954,1053922586415644778),(957,9150666050924947570721),(958,10551929453568162258970),(959,1085496718316494962),(961,3416435),(962,3449203),(963,1040445325590577175),(975,98968060395688),(977,1017933924591100018),(979,3691397142),(980,420),(981,424),(983,175925820129309),(988,9187496482084272898162),(991,2332729671694228797331117286088726),(1001,8855256894083166822423),(1003,132506990379184),(1009,132504910004400),(1019,8121122904),(1022,66528037625943),(1024,1117025214175510701),(1033,1117025214175772877),(1036,2029367045683685834774),(1044,132506923434153),(1047,819735405792378934),(1049,837749804301860922),(1050,1058462474557333643),(1054,1837523629790265373),(1056,981864992377716826),(1057,262161),(1059,977399330801057999),(1063,126453501706273),(1065,124259646742642),(1067,124259109585010),(1071,1121528814138654798),(1095,319520),(1111,1121528814138777714),(1134,1639370194860736556),(1137,13893189713),(1138,1747451637243011144),(1139,1450016),(1144,1035930179346415677),(1150,3449209),(1151,544997684231733280),(1152,1080990366620844054),(1154,136353804386393),(1156,74962256289177175332093982),(1160,9150548917747116654614),(1162,428),(1163,1121495274805854322),(1164,5906235424),(1165,4464580496829713006630),(1167,3481959),(1168,1116979579207753758),(1169,8121024600),(1177,132505379938511),(1178,116562259992721),(1180,3547423),(1182,1360143716006101034),(1184,21475762208),(1193,114912791191696),(1195,842271545871089778),(1196,8043712770668483002454),(1197,282280554095039643588122443794),(1206,136903291977842),(1207,132506923581642),(1210,3514721),(1212,32438948806682),(1219,120410416455834),(1220,119311441690777),(1222,4464634540572782411798),(1224,391843407372533791),(1226,2029313002488157388822),(1231,1810651),(1232,1117010367546597430),(1236,136904365719666),(1239,3416411),(1240,127008023118031),(1241,136904768684146),(1242,111611974221965),(1243,132504909906065),(1246,1121514518406955189),(1247,8633787858466026315806),(1249,62129386946608),(1255,3481969),(1258,127007553347719),(1263,508936997818384416),(1266,10670751777),(1268,1693419988063027285),(1269,117110606110834),(1270,10604380193),(1272,413),(1276,1085496717980688557),(1280,129207784136843),(1282,202317723697256),(1283,58827899101234),(1284,132506923581610),(1285,1085494517682217105),(1291,134156593750236),(1292,16443482316),(1297,14698561738),(1302,990912328639144083),(1308,1117025214175805648),(1312,132506923434160),(1314,12765664863547799822362),(1316,8080637785666051260531),(1318,837768498281513018),(1319,1117022462577901683),(1324,136903493386397),(1329,8117409652433872838689),(1333,14564335804),(1335,986406526230118514),(1339,114363102093451),(1340,792720405232156705),(1342,1058466323049431179),(1344,127243907139973097386860582),(1348,15839469781),(1350,75264229273503114548084790),(1356,9187564043225643262066),(1357,810742502202261534),(1359,136903694557298),(1360,247725470517559318),(1361,100065222246431),(1363,4243233078744013463607),(1364,120410617782426),(1365,9187518998432873807986),(1367,9187564043225508806808),(1369,127006882013353),(1375,132505916629165),(1377,3221569574),(1383,13960339531),(1386,129207784562893),(1390,126455716831366),(1395,8892168412026620747834),(1405,202317723697231),(1406,118211795632242),(1413,1121523315976364201),(1414,1121520564311597170),(1415,1044962122311319758),(1417,1121530463808970968),(1418,129206576603275),(1419,136905037152370),(1423,109412029908202684592807978),(1424,1121511768218574962),(1425,9187455947488468869303),(1428,21475762236),(1429,136905036882101),(1433,1058466323049701515),(1435,1396163716932059167),(1436,50033617788953),(1439,12322934004626561294410),(1446,8892393607397393498144),(1449,87971601793047),(1450,120960038035644),(1453,1121528813870096557),(1454,842260002139848737),(1457,393248),(1458,134155184070813),(1460,14698561690),(1461,9187564045975429071030),(1465,136905037144268),(1468,132506923532469),(1471,108203325485551235583762487),(1476,1810589),(1477,15839232157),(1480,66528037625944),(1489,124259244089458),(1495,62128313196576),(1496,6937391256114866212516770131591240),(1497,1585333595462623264),(1503,8892371075658583056529),(1504,129757137559707),(1505,1022419930287661190),(1507,124257364779122),(1515,14832853149),(1519,1044962122311057576),(1520,134156593627341),(1522,136903762043084),(1524,136903761952921),(1525,335904),(1527,14832836817),(1531,132505916514461),(1532,136904768413877),(1533,134155184070837),(1536,1085497266461343889),(1537,1121528813870317737),(1538,129207381631133),(1539,2312442301262406305528384630046738),(1541,65288746528717261354746001),(1545,9187523510829668040857),(1553,963870386419859479),(1562,995415378779332754),(1563,8117553798412234236019),(1564,129207784603855),(1565,1058470170803519626),(1567,1121528264047395029),(1570,136349911810081),(1573,120410080518298),(1578,14832836811),(1584,1058460275534569670),(1587,120410818887794),(1590,1121528812326559913),(1595,132505044304017),(1596,6715299469140554866704),(1597,1017933926604693618),(1598,1666430276136091730),(1600,1855545174051389472),(1608,104575441104955036557066263),(1611,136904365981810),(1612,1121523315305160857),(1614,136353267253279),(1616,1121530463137489065),(1619,12618090910408166268950),(1624,124259378307186),(1625,1121530463473434833),(1626,9187564037178396377293),(1627,129754990026866),(1630,132506722214105),(1636,103370832354893808502767703),(1638,6715331001493094449206),(1639,9150404803113427607606),(1646,113261912768566),(1647,1121528813870252205),(1650,1747451634491203618),(1652,175925820301344),(1653,1819509228529131554),(1655,7890704121567751854611087714009160),(1656,1121520564580032626),(1657,981904030141407378),(1658,129206643695786),(1666,129207784399021),(1668,986407080079450226),(1669,1099002568590942322),(1673,1117025211356913779),(1674,238051180077078),(1677,1040455772025569414),(1682,136905036890226),(1688,1396179110363324454),(1693,136904768422002),(1696,100065222451254),(1697,136903963148402),(1698,8634112154473641828406),(1699,65289927304997658451706002),(1706,8338910223695174844530),(1707,8892141388778314014750),(1713,1058472916629209118),(1714,129207381893308),(1717,9150670548479275081843),(1721,129207314800794),(1723,9150666051479267508390),(1726,925728),(1727,1035945575932018763),(1730,990912328505090187),(1731,1116991675178483832),(1732,8523413693231168536710),(1733,1058472370632253579),(1738,124806650757288),(1739,98967590600871),(1740,1693419988130340967),(1742,8634067138824910782578),(1747,1396179110363324438),(1750,1396179110094872614),(1752,1053941280395296874),(1755,1035941176207327271),(1757,9187564043226314096808),(1758,1121525511442636914),(1761,132505379938449),(1764,1053944579600334891),(1765,9187464955233519591538),(1769,7896044219949998620695),(1770,1035914785914806322),(1771,1035926881885814886),(1774,1117019163639873575),(1776,1396163716931960863),(1777,968391028141899890),(1781,1121531013564604623),(1783,124807254859944),(1786,8855373998671816433804),(1787,1099003118413635752),(1789,9187577548526832779416),(1792,1121528812259319953),(1797,968390482009923719),(1798,8043618144497229717562),(1801,1067482319538487503),(1803,517973337956999210),(1805,136903963025522),(1806,1121515066552057970),(1808,1121530463808970936),(1810,129206509478058),(1811,1085496716705767594),(1813,1085496717511073962),(1814,120958427046002),(1815,9187496483181502464114),(1816,432),(1818,4026925088),(1821,12765664862997775466522),(1823,103915124400186),(1825,491552),(1826,108203325485551235583762470),(1828,416),(1830,14765433011),(1832,9187473961886441472114),(1834,1058470171944542394),(1844,75264635300050911911919730),(1849,111829881547431942942285874),(1852,1121528264047124661),(1857,1085462078800461854),(1859,131955221053552),(1861,927828394455941254),(1862,12618036865563303231567),(1863,70729761325728686972256298),(1868,9187564044872695849074),(1870,70730646787462470421659686),(1877,1121528813870317752),(1883,896339319089276680710371368990),(1884,1080990366620844071),(1888,10604478497),(1897,616564870211051010642616639692),(1898,886435798775119776134854410298),(1899,113260301500449),(1902,206716307046487),(1904,1121530463137374361),(1906,75263491412736369298186390),(1908,113260167282721),(1911,131952066560054),(1912,134154177323165),(1917,8043618171435868438560),(1921,1085496712611577990),(1924,124528251687765581783891993),(1926,13208386729564038815799),(1928,58827899101210),(1929,132505379922118),(1931,9150620967646654177296),(1933,1080992565912535083),(1935,517972784979566618),(1936,10604445729),(1938,202317723697232),(1939,1117005967486820430),(1940,136349106503713),(1943,9150310227519171952656),(1946,945853786403782744),(1947,126457662455839),(1948,14832836640),(1950,102266796474422),(1951,50033684906013),(1953,126454441230369),(1963,8634112156672665083962),(1964,66526292607008),(1965,1040455771018895529),(1969,11142315362309506523184),(1970,896339318646771018263444283420),(1976,1117010367815032890),(1979,166033839439910),(1980,102264782405665),(1982,132506923630780),(1983,131953677172766),(1984,711649014735487009),(1988,55616380669045303061651592),(1989,48362825755862776908226697),(1992,21476384800),(1996,104576326557677776622018591),(1998,203417369329699),(2001,131951999451169),(2006,119857371365409),(2007,128653464518689),(2009,1080977170870444062),(2011,6174736416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f405982311c2d 0xabc345858f003e 0x1fec76a8e9d012e 0x20c443b887b1eae) (w 0x83469882ff05f6 0x179c01282f711e2 0x38c43708e43001a 0x39243b187a90ea6)) (q (w 0x1065b18291051e 0x20c443b81bb0ff5 0x1fd404a801c80af 0xd246d38f1f100a) (w 0xbc42238057069a 0x27c26a84cd09a2 0x9401c80410186 0x1b8448a89751c86))) (q (q (w 0xa3c146800d1c62 0xc200ecb630522 0xbdc08d84c504fe 0x3201cc025001a) (w 0x1d0a020c01d056a 0xbec2af809703ca 0x834540844705fe 0x390c3d488f10072)) (q (w 0x1045b18e310dc2 0x8647b24039803a 0x171c02b834d1012 0xe417887d7088e) (w 0xcbc26684d10062 0xd1c00e80410236 0x1d8c146828f0522 0x39245b18e4312ea)))) (q (q (q (w 0x3401282f7122a 0x369c7978b52803b 0x4d471886e11086 0x2354440803b1e3e) (w 0xad40be8025003a 0x27c437881f9001a 0x1ef200ec01d1102 0x73c37582d908a2)) (q (w 0x3414e88791eae 0x2b0a01cc0250502 0x37c34280b3051e 0xbec17f82db012e) (w 0x3b7410687f70b22 0x20c443b88791ee2 0x38c437089f10f22 0x213c3e380ae8083))) (q (q (w 0x12a414682950046 0x8e1408043035a 0x1d4c01c80410562 0xa04006803b0f52) (w 0x9400e805b0086 0x2bc075889a80af 0x1e4414081ad04a6 0x281c0f284a913e2)) (q (w 0x25602d8281098a 0x64038820502a5 0x211445f889b013b 0xd2c1a48f631586) (w 0x1b3c140809506d6 0x25602d824b1c62 0x15c1b58f6311e1 0xe402080950046))))) (q (q (q (q (w 0x1ea439886cf0ea6 0x342f389151c62 0x16c14080430076 0x3e2011c025003a) (w 0x1060128151024a 0x345058b890589 0x25670685aa80af 0xe0c2e3854b1b3a)) (q (w 0x18044db8b89161e 0x15c438800d004a 0x171c2a58094813f 0xd7465b8bdf0a3e) (w 0x27c57382a11c5a 0x161c020805710e2 0x3dc40e78edd0f7a 0xec17b8f790622))) (q (q (w 0x1ea402d82810086 0x27c43c889150e72 0x940068e490ec6 0xa4a020c01d0046) (w 0x171c50386c30556 0x15e338866d068e 0x165c22283ab0949 0x1e442628edd1e6a)) (q (w 0x79415582ad13e2 0xa042548a07051e 0x179c158809580b6 0xd24241409f8aca) (w 0x1c0425485870f12 0x171c100828d0bfe 0x26d42d781890116 0x1e4421d841d076a)))) (q (q (q (w 0x2ae724876313e2 0x2562b285e70129 0x2b0c40287f50139 0xdac1a5834d0692) (w 0x1aa40558ee9012a 0x104125829d013e 0xec02980230aca 0x1cc402d8281035a)) (q (w 0x9400e800d122a 0xe0c31d80568047 0x38b2020c9b71712 0x1041508d871712) (w 0x22047948c45053a 0x16c72487630046 0x340298025003a 0xabc1a8401d8076))) (q (q (w 0x112c4de8e508047 0x8e417082e31c9a 0xa44011403b9352 0x390c5b182fb04d2) (w 0x24f2011ce310dc2 0x166204ac245051e 0x390c5b18023069e 0x191c00685e71eae)) (q (w 0x1d4c10688771062 0x38c436780950f52 0x9443d8879003a 0x39a479c8e4c813b) (w 0x27431a89a90472 0x7401282f70aae 0x3b45f28aae813b 0x36ec2ee8c03045a)))))) (q (q (q (q (q (w 0x27e2cd857f16d6 0x2ae48c816516c5 0x2aa057c0fb0515 0x27c2ad89b3097e) (w 0xbdc04e80ab8b36 0x27600e800d004a 0x27471886e1037d 0x9417b85570076)) (q (w 0x9417b80ab003a 0x27a04ec01d001a 0x7401282f70ab6 0xe41ea40ab801a) (w 0x33604e87a90ea6 0x14c59b80390169 0x1d4c71886e1001a 0x274140801d0f52))) (q (q (w 0x1ee201cc0cd056e 0x12241708e4d036a 0x325c4d482391cd2 0xbdc2ab80390c6a) (w 0x274021801d004a 0x2f8201cc0ab004b 0x26cc06880ab997a 0x942cd80390c6a)) (q (w 0x36006801d013a 0x760f781e90551 0x12ba012c0290299 0x20aa01cc00d054a) (w 0x29c012c005004a 0xe601c83670072 0x4ec7ac8423011d 0x3440a882b042e)))) (q (q (q (w 0x16ba04ec0050072 0x29e20e83b5089a 0x85c09d8f590846 0x20ac01c8e490ec6) (w 0x2094125800d102a 0x2760028817013a 0x6ac0e988430f75 0x1fe2066c00d199a)) (q (w 0x3442c80cd0f5e 0x11f2066c9f10de2 0x333c48c80d18846 0xe406689f110da) (w 0x1c72066c00d013a 0x27c4378836f068e 0x2464119803081c7 0x29c211886d1eb2))) (q (q (w 0x1d8c0718dc910ce 0xe40068e49019a 0xe604e8367013a 0x3401c80250549) (w 0x3401c82a506ce 0x108c4d88356804b 0x9401cc2f11232 0x1aba04ec0051056)) (q (w 0xfcc2c9881f19de 0x1cfc4e1814308f6 0x102c21189351e4a 0x245439882971042) (w 0x207a053c9f10eee 0x2c5439381111992 0xa44f682f1014e 0xa0441585651d82))))) (q (q (q (q (w 0x245439880251ac6 0x140068815013a 0x3b0436982668053 0x205479089ed177e) (w 0x946b1809d001a 0xa60028029104e 0x161c04684231385 0x35dc2bf8f5b0066)) (q (w 0x270c2c9837e814f 0x1ec211847b0d32 0xfc1f5841d02f2 0x152c0c486c3076a) (w 0x3c844f6807d014e 0x6b4410882b0816 0x80c14b8e490ec6 0x92c4138f770032))) (q (q (w 0x205c0128e310d9e 0x205404e8029104a 0x355a00cc005001a 0x207c66480411c5a) (w 0x1cc414086d30252 0x20947248763122a 0xbc44f6843b1d82 0xa440b882b004a)) (q (w 0x140068815013a 0xa61b380198032 0x94006803910d9 0xa9200cc01906ce) (w 0x6600680190052 0x2812012c00d13c9 0x1a0c3b6858d11ba 0xd2c039806d0cf6)))) (q (q (q (w 0xcac0488c810692 0x22d445c8841052e 0x52c4f887771f32 0x11a014ce310d9e) (w 0x2441a4834b0652 0x1c9c14b832b1c76 0xa44138823103e 0x26bc3c183b50c12)) (q (w 0x4ec6c58e491876 0xda40108ad50456 0x156472a85a90032 0x384c0a040298c66) (w 0x108c0a180c9162e 0x12fc7db89190a12 0x35f40d88dbd1c3a 0xda473c80290042))) (q (q (w 0xf4c06040298032 0x1cc0d081388073 0x20c440b88750f7e 0xc64076403f8816) (w 0x1ce0a388b8808f 0x35f442688c3104e 0xe40ba813b007e 0x16a400c83690042)) (q (w 0x355201cc0290aca 0xf241eb84f303da 0x2c2c58680e704e6 0xa401c8555046e) (w 0xa600c83690042 0xe9449a8c610705 0x362c7c080e91dca 0x3b0402181ad0042))))))) (q (q (q (q (q (q (w 0xe6790831913da 0x10e402a8c0504b5 0x6402385231c4a 0xda44f68ec11e42) (w 0x8417e40298052 0x88c468403f806a 0x52c6be88c31196 0x392471887630d9e)) (q (w 0x18cc01480190c8e 0xd241a580a480f7 0xcac12581b91586 0x1cf40ef86ef052e) (w 0x1e8c0e087751066 0x64010800d006a 0x32c461f40918aae 0x3c6c3968978813b))) (q (q (w 0x155c4d482ab1afa 0xda400c80910c66 0x1ee0b3807b0052 0x1ca01fc03f0031) (w 0x18cc01f8d7d1186 0xfe71886cf0296 0x6e439680350381 0xfc3198d7d11a2)) (q (w 0x3471886cf0296 0xa403d80190042 0x30d41f7403f86d2 0x11bc4b6407399e6) (w 0x7b4311407b8592 0x8401a807b03de 0x2fbc20f407b8c6a 0x1afc69d8e1b0aea)))) (q (q (q (w 0x25b459083030f3e 0x24631a8ca1192e 0x1daa01fc03f02cd 0x10c0108f431afe) (w 0xf547d7824b06d2 0x29601f80190052 0x1540a481cb0141 0x2e2421c805d1f5a)) (q (w 0x6b400c8047027a 0x3c841b481af0086 0xa47d783d513da 0x2743dc4047807e) (w 0x1ee021855700f6 0xc746508ef10305 0x27618c863508ae 0x3c84023807b80f6))) (q (q (w 0xfc0d780290032 0x33247d6404786d2 0x270c09e84230a82 0x80c052857f0b0e) (w 0x156c48a8ac30e62 0xfc14080430032 0x20941258827052e 0x1ec02388170052)) (q (w 0x641b48f211d82 0x984014c029007e 0x2f201fc0190ab2 0x2f945f4813b1ba6) (w 0x12fc7db8509196a 0x29343208676808f 0x3b4c5fb8e3f0bba 0x1ef470080471df6))))) (q (q (q (q (w 0x3edc03484230a12 0x5cc25f803f1232 0x11e20580190052 0x4ec3f580cf0179) (w 0x142465a8be517d2 0x12fc48c8fb70846 0x33c3b587e880f7 0x4ec20e80bd076a)) (q (w 0x108c65a8be517d2 0x12fc7db89190a12 0x102c00c802902e6 0x5cc01f807b0496) (w 0x11c20580190052 0x108c65a8ed2808f 0x12fc7db89190a12 0x102c00c802902e6))) (q (q (w 0x11e023803f00f7 0x337c5ad8deb0ced 0xaa45858d970bbe 0x2fe465e826f0ab6) (w 0x2862cd840b02e6 0xa41b48019008e 0x641378028808f 0x32c41838f12814b)) (q (w 0x5cc0528557192e 0x641b480210816 0x29e02380a58052 0x24469d84891645) (w 0x13e42cd840b02e6 0xa405383690123 0x292023c0470032 0x11ac61b403f807e)))) (q (q (q (w 0x1c9c511899f16e6 0xed403d8021006a 0x26fc70b81890b8e 0x92c411801906d2) (w 0x11c40b803f104a 0x284048403f814a 0xa41b48019007e 0x11e567876a807f)) (q (w 0x1542f0800f1f01 0x11c18e817f1d32 0x3d0c01c8faf0496 0x10ec79083190042) (w 0x662007c9ed1c02 0x134c179805d0242 0x3aac7108cbd0162 0x3804007859b19be))) (q (q (w 0x27b41ea83190876 0xa41b48f211d82 0x3e01f81ad0032 0x860068d7d1ddd) (w 0x9bc00c4029801e 0xdbc2e387608073 0x166c65e8b170126 0x18c01d854b0aae)) (q (w 0x216400c840b0bf2 0xa401c800d10ce 0x3c4f2800f06ce 0x1bc40a400f801a) (w 0x59a00cc00f001a 0xa600c800f0002 0x600c800f0001 0x1b2200cc0210051)))))) (q (q (q (q (q (w 0x3ecc3bd4021801e 0xa6002800f0032 0x152c56184490189 0xe142c1857d0406) (w 0x1c403b8413094a 0x2bec4e183f30b0e 0x1cfc3bb8731052e 0x358c4f88915021e)) (q (w 0x208440888170b52 0x13140078fb31036 0x12a201cc0190502 0x172c2ca82130692) (w 0xa5c57d824b1386 0x3ebc3d589cf0d9a 0x20ac0068fb30072 0x208440888170032))) (q (q (w 0x159400780051036 0x6415283670052 0x147bf4029801a 0xa40068019054a) (w 0x87c56e8a788053 0x3eb42228a7c8073 0x1cc41c6808906e2 0x12201dc281122a)) (q (w 0x31c18782d305ca 0x6b450080390076 0x3d0c760800f1dae 0x341528f210632) (w 0x292201ccf810ab2 0x1dac7d683b502be 0xe47d7824b163e 0x3b5c0218f8100a2)))) (q (q (q (w 0x1d9c1ea8ec1001e 0x29e201ccf430f56 0x17410a8d97034e 0x4c41698be9061e) (w 0xe4079802d025e 0x3c8418c8ec1035a 0xa40068019054a 0xe0c01b830e8073)) (q (w 0x3b947c4821f0066 0xe4003800b01d2 0x3c8418c8ec1035a 0xa40068019054a) (w 0x16fc2e38afa8017 0x904125854b1f5e 0xe341ea8f770ae6 0xde140800f1dae))) (q (q (w 0x18a2017c02f0639 0x12fc22286630216 0xc3c06386c106e2 0xe63d5891f071a) (w 0xbe760802f1e41 0x3ebc503834708ad 0x80c01c82ab005e 0x2c59f83b5006e)) (q (w 0x273c3668719123e 0xf547a183190f56 0xa0476b8f211d82 0xa40068019054a) (w 0x27b400c400b801e 0xc3c2a58c7c805f 0x176c6fa40379b12 0x80c7bb824119ea))))) (q (q (q (q (w 0x2147d6844f006e 0x6b4772838307a2 0x1eac36683190086 0x3c14087a90f0a) (w 0x3e8c005800d054a 0x3b040288f210052 0x270a01cc02f0032 0x160c14b85870852)) (q (w 0x3b5c7c08039061a 0x2c00682a50742 0x10c007802f1f46 0x14447d640398032) (w 0xc3c01b80ad089e 0xc647608043001e 0x3415280e90502 0x31546b240379e42))) (q (q (w 0x37d404585db04ea 0x80c7bb824119ea 0x4b41c1805d006e 0xe407480b91dca) (w 0x1b3418c8ec1035a 0xa943d487850f56 0xa47d1800b001a 0xde00c8f21005e)) (q (w 0xb4187812f05a5 0x6b4003821b01e6 0x1612003c00d054a 0x3ebc2ad824b022a) (w 0x1b3400383a1006e 0xbc00580430f56 0x3e8c00783d51d82 0x641528f210632)))) (q (q (q (w 0x3b0404e8029001a 0x2c00682a51e42 0xbc00c80291f46 0xdda003c019004a) (w 0x2a6c2e38c0b1512 0x156406a88011d6e 0x3cc0978d57102e 0x3440a814d005a)) (q (w 0x20ac0038e490ec6 0x378c09d400b800a 0x1c2118dc31eb2 0x4bc6ab800b011a) (w 0x1c0a6802d01e6 0x3400288151056 0x344c2838a9a8017 0x1c0068815177e))) (q (q (w 0xd7c08e4019800a 0x20540058bbf0032 0x66003800d000a 0x39243b188e70081) (w 0x6440b8045000e 0x30a005c0050016 0x20ac5b1828d1242 0x14003800b0033)) (q (w 0x2c0eb80188017 0x2e0108005000e 0x1fcc002875b102d 0xa005c0050016) (w 0x264070869f00e2 0x245436087311d1a 0x13140098281001a 0x3440a882b029a)))))))) (q (q (q (q (q (q (q (w 0xa04007881b1022 0x44c00288230016 0x2c3a001c00b1e42 0x248c06d85870ab6) (w 0x20ac2628007001e 0x660218281000a 0x26c147829112b5 0x281c78881f105b6)) (q (w 0x84c1128ac28043 0x841a5834906d6 0x38c436787f71246 0x131400c80450496) (w 0x204440b882b001a 0x142b282811042 0x2092001c0030016 0x1c2f380d50446))) (q (q (w 0x208440888170c8e 0x156472487631046 0x1c3a002c0010006 0xa7c28485d5133e) (w 0x7fc70d81c300be 0xc003800f016a 0x1ac3da8005102e 0x472489af1036)) (q (w 0x12c3644005801e 0xc002800f000e 0x337c5ad8a6a8017 0x662cd80b51366) (w 0x1c00280010016 0x1e416040018006 0x2d2002c00f0002 0x1c005cec100be)))) (q (q (q (w 0x60018001000a 0x4ec4d080d11eb1 0x3443689f1000e 0xc0048d408007) (w 0x216442e875b0ff2 0xd9c000800f001a 0x400689e50002 0xfac1358e348007)) (q (w 0x372436180fd0b62 0x33a406a8d4510ce 0x1eac378876717d6 0x191c2f3855913e2) (w 0x218c4168859004a 0x3400380030002 0x156c5ad8f7c800b 0x166c64c8c1309a6))) (q (q (w 0x18c7558b1305da 0x166c2c58007001a 0x18c0038003000a 0x160008367001a) (w 0x1c00288af0005 0x18d428f80568013 0x2443387ab0ece 0x3442c80050006)) (q (w 0x36f454681368013 0xa942f385d1016e 0xc0028007001a 0x34941718238800f) (w 0x6242e3854b1352 0xeec00280031d1e 0x34007885d10ce 0x2443080071b92))))) (q (q (q (q (w 0xe0068f3d001a 0xa002c073192d 0xc8c000c00106ce 0x1e1aa80008007) (w 0x2004c9570001 0x5b4000400d82de 0x860b08000801f 0x2012c33b0001)) (q (w 0xd14000402982b2 0xde1ad8000805f 0x201cc3630001 0xcfc000403b86ca) (w 0x1061a08000807f 0x2022c3430001 0xcd400040478666 0x12e16580008093))) (q (q (w 0x2028c3590001 0x2f040004055867a 0x17e63d800080af 0x2035ca2d0001) (w 0x2cac000406f99e2 0x1ce2fd800080e3 0x203bcb330001 0xc1a8407b978e)) (q (w 0x226001814e810b 0x2045cb5d0001 0x96400040919786 0x26e19b80008127) (w 0x204eca630001 0x341400040a19bde 0x29e4fc8000814b 0x2056cdf70001)))) (q (q (q (w 0x2afc00040b196ca 0x30608b8000816f 0x301a000cbfb0001 0xc05440c38006) (w 0xe00180228153 0x25c04c8d450c2d 0x2d54511402381a6 0x41204bc383133e)) (q (w 0x208c4158fb3098a 0x26641388111036 0x31601284fb1a85 0x1fe443089a11e7d) (w 0x26a40628c96819b 0x3c006873c818b 0x33e09f88bc801f 0x3782068c16902cd))) (q (q (w 0x208a06ac8271d72 0x1b3434681bd0176 0x27c43d587a90de2 0x2dfc41540bb854a) (w 0x35405d81bd1046 0x1eac3d4891f0d1a 0x3860688281054a 0xc2071c2ab005d)) (q (w 0x3a1c56a822b1bc2 0x3842ac87a90d1a 0x35f475c8869104e 0x3641a780b281c3) (w 0x240472182910046 0x1e0c22e800316c6 0x3844688e490b6e 0x209c43488cb1d72)))))) (q (q (q (q (q (w 0xe6be884d1186 0x27c4378818f1f45 0x1ea434687ab0d9a 0x39ca011c2a51e86) (w 0x16c2db81db03b2 0x3eb42278f9d0046 0xdc041820d0c12 0x6b47608f211e86)) (q (w 0x3e8c15282810086 0xe0018e490f06 0x3b0479080370105 0x293a02dc043035a) (w 0x156450485d10092 0xae416a40838006 0x21244608ceb05f6 0x1174210883681b3))) (q (q (w 0x6241c2855f076a 0x3642a685b703b6 0x1eac366893d00f2 0x3663d4868d1b5a) (w 0x364070c28516c5 0x2d8c15c827c81b3 0x36442288bf05f6 0x1ea4346888f1b5a)) (q (w 0x171c7c88a4e81cf 0x3a64f886f11c2e 0xe1403c8c7710b9 0x1eec07482890ae6) (w 0x21946a2886700d2 0x39e3d5891f01ce 0xbec1a3824101c5 0x2094721820d01d2)))) (q (q (q (w 0x1a340738823102a 0x20e00180830f52 0x5ec05a807910bd 0x380444e40e3814e) (w 0x1eda074c7cb1b62 0x11742e388371802 0x3c342db8e170abe 0x1e4034828d01d2)) (q (w 0x1b34070820d127a 0x3cda074c7ab123e 0x375c03487c91c02 0x17e2074c05301d2) (w 0x3a6074806300f2 0x3a440a80531d05 0x1564041864701c6 0x1cec17f40838006))) (q (q (w 0x20dc6d68b6319ca 0x1e43d4868d1132 0x3740ee40e380da 0x3d0c0418281054a) (w 0x36c41540e98106 0x2fa411f40db8502 0x5ec4f68ec11e42 0x15640538a9b01b6)) (q (w 0x107c21d89ec814f 0x2a9c2db881b070a 0x208c10680a7104a 0x20c14082a501d2) (w 0x250446540038006 0x29e1068ac28107 0x1b416a873b08b5 0x33943d4868d050e))))) (q (q (q (q (w 0xc16b8b6319d6 0x1b641188bf108a 0x1c72069c0d308b5 0xc00385d100e2) (w 0xb1c017407181a2 0x1ea434680a70482 0x2ca06dc007041a 0xbfc22e82b9003e)) (q (w 0x208441285b705f6 0x36c14880d91022 0xc16b806d041a 0x7e03887a90d1a) (w 0xe142d882890b6d 0x10ec20e841f076a 0x1eac3b38cdd1546 0x219c6a2881510ca))) (q (q (w 0x7e0688071003e 0xbc179809d04bd 0x1b4c5bc8e4d0002 0x7c00181ff000e) (w 0x4011801e8003 0x20ac06984e08047 0x157c2c681f30726 0x16dc1268e450296)) (q (w 0x2ec7bb8f0d012a 0x3d0c373820d01aa 0x1b3448f868d000e 0x401187ab0f52) (w 0xb5c00f8281054a 0xfdc50c40018006 0x25bc02a86730cde 0x5a42ac8a090ba2)))) (q (q (q (w 0x147441340038002 0xc4f886f11282 0x143c01488068007 0xed44ac873d09ea) (w 0x107420f8a77001e 0x1f24041843b08ce 0x16da007c1351136 0x83406c401f88ba)) (q (w 0x1a403c8031001e 0x27c437881350efa 0x245439c8e311272 0x834070801e801f) (w 0x208c4088821104a 0x3e0018001001e 0x10740038d6b07c1 0x10ec0738a771026))) (q (q (w 0x18c6be886902e6 0x1e442e80690f76 0x3c40a80030002 0x1b8444782fe8007) (w 0x1df43c3400f9c62 0x7e71889390d6a 0xdca011c88f01c5 0x8c00f81a105ea)) (q (w 0x27c471886f10dc2 0x8a42d7401f8006 0x171c00b8ceb0572 0x1f5c17f8dad05f6) (w 0xd1c1468287050a 0x20844088e4316c6 0x39243b18e310dc2 0x7c0b3801f104a))))))) (q (q (q (q (q (q (w 0x1114035882e802f 0x1bfc25285091b0a 0x107c4d083851766 0x27c21d886d13aa) (w 0x1d0440a8aa30ab6 0xc448a873113e2 0x18c0018cdd0886 0xe00b84af002e)) (q (w 0x62c0b481670316 0x1b9a001c0390006 0xf5c0494007800e 0x16c0108ec0802f) (w 0x84625401f8006 0x119400880808047 0x6b45eb838300e6 0x3c8476089ed006a))) (q (q (w 0x15601c80008023 0xa42ad85b9005d 0x275420b8f811a36 0x29641558109126a) (w 0x3b044f680370f4e 0x113c1b88385054a 0xa014c0030502 0x2acc6ca405b837a)) (q (w 0x18e04684df04ee 0x1ae10e83a10b05 0x10c0d683a100c5 0x18443158cb280db) (w 0x113c0218b0f0a96 0x1ea43c2805b103e 0x1b2038c0030502 0x10c03581fd0066)))) (q (q (q (w 0x171c0388f2113da 0x161c4f8877715f6 0x3ecc00f82971386 0x16c00188271036) (w 0x2fa401381908067 0x4cc13b805d00c6 0xcc016808d010e 0x3b044f681ad00e2)) (q (w 0x1ddc57d85c71e42 0x7c4e1858713e2 0x209c14b8fb30006 0x2392013c05b1036) (w 0x43c39f80d70dca 0x113c013882b1222 0x10c152801f103e 0x208440880030502))) (q (q (w 0x16c7d9881b104e 0x125c0b140278072 0x10c09a8021103e 0xf1c008402d8502) (w 0x460018ec10046 0x3e2c2608be90255 0x275404587270172 0x31c52c8935106a)) (q (w 0x27b40d680370052 0x207c0018f211d82 0x13c2011c05b0022 0x14f464880890782) (w 0x12ac37f80d701be 0x20940308d1b070a 0x204415280230ab6 0x1ce439881c713da))))) (q (q (q (q (w 0x4440f844f122a 0xe4001828100b6 0x17cc216837e8023 0x2145d8826d0e16) (w 0x164c16f801f1f5a 0x2ca432789e90b2a 0x71c41088111dba 0x1bec48a8731052e)) (q (w 0x27c43c887771c62 0xa0441584c50816 0x9c008805b0006 0x4602d88270aca) (w 0xc760802d00a9 0x329a00fc01100b6 0x29140f5853d01ae 0x22c01e881f0026))) (q (q (w 0x405381350042 0x73c7608811054a 0x245439c8731052e 0x208c0018281104e) (w 0x7c205805b0022 0x1b4c05840018072 0x131432780118c56 0x16c00540139056)) (q (w 0x1e4400980030002 0xc1408ec113e2 0x254a000c03b00b6 0x12441485c11b86) (w 0x285c3398d950c76 0x121c08f8b79016e 0xe00085d10036 0x358a005c921175d)))) (q (q (q (w 0x38aa009c00105a2 0x6e5378383008a 0x2bc793811b1145 0x403c8d7d113e) (w 0x860568e2e803f 0x8e31a85471bf6 0xc403c852d10b9 0x46a00fcf21003e)) (q (w 0x400c882b1242 0x3c400580c08033 0x206c79080010032 0xa3c061400b803e) (w 0x2fac72182571baa 0x208c10685530196 0x204479080010016 0x7c3ea88151042))) (q (q (w 0x14c1978e828017 0x2c0188d7d104e 0xe4790801f102a 0x1f4c480400b8076) (w 0x318437940199afa 0x11b40778bef095a 0x40648379021a 0x11c0c28734803f)) (q (w 0x401c801f12da 0x193c6cc8220803f 0x1247128382804f 0x33c013862b0eaa) (w 0x457e803906f2 0xbc2da8b8a804f 0x30e2014c027006e 0x68a016c00115fa)))))) (q (q (q (q (q (w 0x382c484806918f2 0x9c01481350122 0x4340608afd005a 0x9e00f80010072) (w 0x351c0838bef0d29 0x186c30f86710972 0xa6000804b0072 0x382c2198f171409)) (q (w 0x5c2de80090b8e 0x11c01f80291746 0x23f437886ad004e 0x1bdc4e7810d0dea) (w 0x30414b801f06e6 0x30e200fc00b0002 0x9e000855510ae 0x1fa00cc0190061))) (q (q (w 0x294004879f073a 0x1554013807b002e 0xe400c40178002 0x6600f800b002e) (w 0x19469280491c4d 0x2bf200fc0010ba2 0x24cc38e8027808e 0x5c000801f011e)) (q (w 0x21b46ee869c803f 0x17445208b4d051a 0x174403a882a8053 0x10ec59c87c4805b) (w 0x10ec5a640298052 0x1a401487f10f62 0xc42e88905005a 0x6432a801f04de)))) (q (q (q (w 0x660058039002e 0x4014cd7d0181 0x24cc0138a6a805f 0x110c1cc841f0002) (w 0xce017800b004f 0x102c0b98847192d 0xfe0008ba31266 0xbc019855704fe)) (q (w 0xce00c800b0002 0xc4257852d02cd 0x25b2022c0390066 0x32f42448d43008e) (w 0xcc0b9859b09c6 0x2c02280010816 0x3fc0208c66808f 0x261a024c0010706))) (q (q (w 0x267c02485dd00ae 0x1f6c59c88608093 0x20aa02ac0390a5a 0x15602a8815054e) (w 0x11c02280310092 0x11e00580390066 0x8c18f893318d9 0xe40b9806f1962)) (q (w 0xcc000800b0816 0x640238557008a 0x3c240bb81968047 0x1f5440a88231056) (w 0xc402f8933017a 0x642ab80451846 0x40058039008e 0x1540118033120a))))) (q (q (q (q (w 0xe401180330062 0x226a005c03b1e42 0x6671880791a2a 0x2aaa011c02b1bb9) (w 0xae00084691552 0x1dfa009c0170025 0x3492009c0130002 0x2a7c70e80a10bb2)) (q (w 0xce0058001009a 0x2c0008339046a 0xa5c0ad8990808b 0x11601c8044808f) (w 0x11a403b8d091d15 0xf3451140498002 0x11a40c380491312 0x126009800b0002))) (q (q (w 0x3a1c04c80470061 0x139c00080490062 0x11e66e80450026 0x2652024c00106f1) (w 0x8c06e8d73026a 0x8e024803101ba 0x209c41584c511fd 0x238c103404d9046)) (q (w 0x268443488650b12 0xc4026802310da 0x4c02383d30092 0x136c00d4023808a) (w 0x1dc7818d0901ea 0x2c0008469030e 0xc406e80188037 0xb400980230036)))) (q (q (q (w 0x114011801b0062 0x8c32a8cdd0026 0xe406840138072 0x2845f788288037) (w 0xce46928b170066 0x49a011c5d10002 0x327200bc001002e 0x174403a40338046)) (q (w 0xc0188033008b 0x1f42019c023002e 0xc402280690202 0x4c00b8033003e) (w 0xa019c01b0046 0xcc0168031003e 0x6c0098023002e 0x157c0f280c28007))) (q (q (w 0x4e1068a8105f6 0x6da001c0390005 0x19ca00bc00b0002 0xa00dc5d10da6) (w 0xf40f5401f837a 0x35c1c686cf127a 0x1b5c48d879b01be 0x131410685891dba)) (q (w 0x20446b18823052e 0x14ac00d8fa3003e 0x47608037002e 0xa0415289ed00fa) (w 0x82001c0390006 0x18d45f48ee10a36 0x2c00080070206 0x6e0558be8802f))))))))) (q (q (q (q (q (w 0x2c00081030c6a 0x3400e401f8b36 0x2c6e580590056 0x40a2400d8002) (w 0x3745378030803b 0x3405f4021818e 0x5c400c400d802e 0x155c00080c50042)) (q (w 0x7741234019801a 0x155c00e80188047 0x5a006c003001a 0x5c442e4017803e) (w 0xc2ab80c5009e 0x350a00cc8690002 0x6200fc0370a3e 0x3400b8557003a))) (q (q (w 0x3743d3400d8006 0x48c4b680310556 0x2fa41c188530916 0x386c0288d250806) (w 0x1c31a8ee1122e 0x1e00180010016 0x2a640d98dc30d91 0x400584dd01ca)) (q (w 0x3ba003c007017e 0x26a4025800509ba 0x8a00bc00b0002 0x1c017803101ba) (w 0x12c26e8cf28033 0x14c4d48c971c3a 0x155c000806f0016 0x3400380030032)))) (q (q (q (w 0x18d400d89b2800f 0x12bc2cd800b0002 0x1401f815c8033 0x2c00089a90096) (w 0x1c00c8557002e 0x2d2002c003001a 0x1440a816700a6 0x11a40208b68800b)) (q (w 0x146c33940078002 0x189404d83830bba 0x4234800718ce 0x31c6f18014800f) (w 0x5a400780010016 0x9c66e400d817e 0x14006886d00ce 0x9404b400d82d2))) (q (q (w 0x36dc4ef400f8042 0x199c303401780f2 0xa342c38dc3033e 0x2a844c686c9026a) (w 0x1e46db88a31032 0xaac685862b1746 0xc2ab80010b9e 0x173c5d18469001e)) (q (w 0x3e00185570002 0xaac00780170181 0x142ab80010b9e 0x22007c00d0006) (w 0x173c00780350146 0x155c005800108d2 0x233a004c003001a 0xc406e80f703ba))))) (q (q (q (q (w 0x26002800d0012 0x108c434805f1471 0xc44d08f591722 0x24436816b10ca) (w 0x3400185570002 0x2e8c00a4009800a 0x3e2ab87570002 0x4007827f0051)) (q (w 0x140068003017e 0x337413f84ae801f 0x27ac51c40158002 0x3d6401b88690846) (w 0x5401880cd0ffa 0x4007886d10ca 0x24002800d0006 0x1a3400080128013))) (q (q (w 0xcbc0038030801b 0xe0a003c82b02ce 0x195c3f186710c76 0x944006400f8002) (w 0xc40078823041a 0xa441a3868d065e 0x390c3d4828d051e 0x20ac003816716c6)) (q (w 0xe40028009102a 0x2a42ab87b8800b 0x2c00f803713d6 0x140008ec10086) (w 0x443fb40018006 0x429584c51d82 0x1d80050502 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h100 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3950,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z395,Z4063,Z395,Z395⟩,Z1126,(R u34 Z2125 34),Z3321⟩,⟨Z556,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨Z694,(R u98 Z1739 98),(R Z2644 u123 123),Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3973,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4111,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,Z2174,Z3428⟩,⟨Z598,(R Z1442 u96 96),(R u126 Z2374 126),Z3691⟩,⟨(R u7 Z735 7),(R (R Z1794 u97 97) u100 100),Z2691,Z3875⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3998,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1023,(R (R Z2059 u100 100) u112 112),(R u126 Z3004 126)⟩,⟨⟨Z501,Z4143,Z501,Z501⟩,Z1264,(R u48 Z2224 48),Z3498⟩,⟨Z630,(R u95 Z1485 95),(R u48 Z2453 48),Z3758⟩,⟨(R u48 Z790 48),Z1872,(R (R Z2750 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨Z293,Z4040,Z293,Z293⟩,(R Z1075 u87 87),Z2094,(R Z3121 u123 123)⟩,⟨Z533,(R u82 Z1316 82),(R (R Z2270 u100 100) u112 112),Z3579⟩,⟨Z654,(R Z1547 u96 96),(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1903 u97 97),Z2795,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,Z1955,Z2912⟩,⟨⟨(R Z402 u71 71),Z4087,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u23 (R u7 Z1141 7) 23),(R u98 Z2145 98),Z3327⟩,⟨Z560,Z1375,Z2329,Z3642⟩,⟨Z704,Z1752,Z2652,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z983 18),(R u48 Z2019 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1233 u87 87) u96 96),(R Z2195 u59 59),Z3445⟩,⟨Z612,Z1455,(R u63 (R u48 Z2388 48) 63),Z3706⟩,⟨(R u95 Z762 95),(R u34 Z1801 34),Z2700,Z3883⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4007,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1037 23),Z2067,Z3085⟩,⟨⟨Z513,Z4153,Z513,Z513⟩,Z1277,Z2231,Z3536⟩,⟨Z634,(R u32 Z1501 32),(R (R u48 Z2460 48) u64 64),Z3764⟩,⟨(R u32 Z794 32),Z1881,Z2756,Z3912⟩⟩,⟨⟨⟨(R u23 (R u7 Z308 7) 23),Z4046,(R u23 (R u7 Z308 7) 23),(R u23 (R u7 Z308 7) 23)⟩,(R u18 Z1087 18),Z2102,(R u126 Z3222 126)⟩,⟨Z541,(R u82 Z1325 82),Z2281,Z3595⟩,⟨Z659,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2598,Z3808⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z2871,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3961,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z937,(R u7 Z1965 7),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z406,Z4097,Z406,Z406⟩,(R u32 (R u23 Z1187 23) 32),(R u98 Z2154 98),Z3337⟩,⟨Z564,Z1423,(R u48 Z2342 48),Z3665⟩,⟨Z719,Z1765,Z2656,Z3858⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,(R u82 Z1000 82),(R u48 Z2029 48),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z452 65),Z4122,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1242,Z2205,Z3463⟩,⟨Z616,(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3722⟩,⟨(R u32 Z780 32),(R u34 Z1812 34),(R (R Z2726 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨Z275,Z4011,Z275,Z275⟩,Z1048,Z2077,(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,Z1285,(R u48 Z2240 48),Z3553⟩,⟨Z643,(R Z1525 u62 62),Z2512,Z3784⟩,⟨Z804,Z1888,(R u126 Z2781 126),Z3916⟩⟩,⟨⟨⟨(R u23 (R u7 Z316 7) 23),Z4053,(R u23 (R u7 Z316 7) 23),(R u23 (R u7 Z316 7) 23)⟩,(R u82 Z1107 82),(R Z2111 u97 97),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z545,(R u82 Z1332 82),(R Z2297 u61 61),Z3614⟩,⟨Z665,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨(R u18 Z891 18),(R u34 Z1918 34),(R (R Z2881 u55 55) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z953,(R (R Z2006 u71 71) u111 111),Z2946⟩,⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1197 32),(R u98 Z2161 98),Z3384⟩,⟨(R Z590 u28 28),Z1430,Z2362,Z3684⟩,⟨Z723,Z1789,Z2673,Z3863⟩⟩,⟨⟨⟨Z194,Z3994,Z194,Z194⟩,(R u82 Z1010 82),Z2041,Z2995⟩,⟨⟨Z486,Z4129,Z486,Z486⟩,Z1251,(R Z2220 u123 123),Z3489⟩,⟨Z622,Z1478,(R u48 Z2444 48),Z3739⟩,⟨(R u32 Z785 32),Z1855,Z2745,Z3899⟩⟩,⟨⟨⟨Z282,Z4034,Z282,Z282⟩,Z1069,Z2088,Z3117⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,(R u18 Z1293 18),Z2252,Z3574⟩,⟨Z650,(R u126 Z1535 126),(R (R Z2538 u97 97) u114 114),Z3793⟩,⟨(R (R Z826 u96 96) u112 112),Z1898,(R u126 Z2788 126),Z3921⟩⟩,⟨⟨⟨(R u23 (R u7 Z320 7) 23),Z4059,(R u23 (R u7 Z320 7) 23),(R u23 (R u7 Z320 7) 23)⟩,(R u82 Z1115 82),(R Z2116 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z550,Z1355,Z2307,Z3618⟩,⟨Z669,(R u34 (R u1 Z1668 1) 34),Z2630,Z3828⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z2898,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3951,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z399,Z4079,Z399,Z399⟩,(R u23 Z1130 23),(R u34 Z2131 34),Z3323⟩,⟨Z557,(R u95 Z1368 95),(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨Z695,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R (R Z2645 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3975,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z971 18),Z2011,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4112,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1229 u87 87) u96 96),Z2185,Z3434⟩,⟨Z599,Z1447,(R u126 Z2375 126),Z3697⟩,⟨(R Z747 u31 31),(R (R Z1795 u97 97) u100 100),(R (R Z2696 u100 100) u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4003,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u23 Z1025 23),(R (R Z2063 u100 100) u112 112),(R u126 Z3010 126)⟩,⟨⟨(R Z509 u66 66),Z4145,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1265,(R u48 Z2228 48),Z3505⟩,⟨Z631,(R u95 Z1487 95),(R (R u48 Z2456 48) u64 64),Z3760⟩,⟨(R u32 Z791 32),Z1874,(R Z2751 u125 125),Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4042,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,Z2096,(R (R Z3122 u123 123) u128 128)⟩,⟨Z534,(R u82 Z1319 82),(R (R Z2271 u100 100) u112 112),Z3589⟩,⟨Z656,(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1904 u97 97),(R u126 Z2799 126),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3957,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z934 23),Z1958,Z2920⟩,⟨⟨(R Z403 u71 71),Z4091,(R Z403 u71 71),(R Z403 u71 71)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2148 98),Z3328⟩,⟨Z561,(R u95 Z1379 95),(R u48 Z2330 48),Z3644⟩,⟨Z705,Z1754,Z2653,Z3848⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3979,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z997 82),(R u48 Z2020 48),Z2965⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,(R Z2196 u59 59),Z3452⟩,⟨Z613,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3716⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u23 Z1038 23),Z2070,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z515,Z4154,Z515,Z515⟩,Z1280,Z2233,Z3539⟩,⟨Z637,(R u32 Z1502 32),Z2488,Z3765⟩,⟨(R u48 Z795 48),Z1882,Z2757,Z3913⟩⟩,⟨⟨⟨(R u23 (R u7 Z310 7) 23),Z4047,(R u23 (R u7 Z310 7) 23),(R u23 (R u7 Z310 7) 23)⟩,(R u18 Z1089 18),Z2103,(R u126 Z3223 126)⟩,⟨Z542,(R u82 Z1328 82),Z2283,Z3596⟩,⟨Z660,(R u32 Z1620 32),Z2604,Z3809⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z2872,Z3935⟩⟩⟩,⟨⟨⟨⟨Z88,Z3962,Z88,Z88⟩,Z941,(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4099,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u23 Z1189 23),(R u98 Z2157 98),Z3339⟩,⟨Z565,Z1424,(R u48 Z2344 48),Z3670⟩,⟨Z720,Z1766,Z2664,Z3860⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,(R u82 Z1007 82),(R u48 Z2031 48),(R Z2991 u62 62)⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,Z1245,Z2211,Z3465⟩,⟨Z617,(R u95 Z1474 95),(R u63 Z2398 63),Z3726⟩,⟨(R u48 Z781 48),(R u34 Z1813 34),Z2732,Z3896⟩⟩,⟨⟨⟨Z276,Z4012,Z276,Z276⟩,Z1057,Z2080,Z3111⟩,⟨⟨Z524,Z4159,Z524,Z524⟩,Z1286,(R u48 Z2241 48),Z3559⟩,⟨Z645,Z1532,Z2513,Z3787⟩,⟨Z805,Z1892,Z2782,Z3918⟩⟩,⟨⟨⟨(R u23 (R u7 Z317 7) 23),Z4054,(R u23 (R u7 Z317 7) 23),(R u23 (R u7 Z317 7) 23)⟩,(R u82 Z1109 82),(R Z2112 u97 97),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z546,(R u82 Z1334 82),(R Z2299 u61 61),Z3615⟩,⟨Z666,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R (R Z2883 u55 55) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z963,(R (R Z2007 u71 71) u119 119),Z2947⟩,⟨⟨(R u1 Z423 1),Z4108,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1200 32),(R u98 Z2163 98),Z3422⟩,⟨Z593,Z1436,(R u126 Z2363 126),Z3686⟩,⟨Z724,Z1790,Z2678,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3995,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1011 82),Z2047,(R u126 Z2997 126)⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,Z1254,(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨Z624,Z1479,(R u48 Z2446 48),Z3745⟩,⟨(R u48 Z786 48),Z1866,(R (R Z2747 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,(R Z1070 u87 87),Z2089,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,(R u18 Z1297 18),Z2253,Z3575⟩,⟨Z651,(R u126 Z1536 126),(R (R Z2539 u97 97) u114 114),Z3794⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1899 u97 97),Z2789,Z3923⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4060,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u82 Z1119 82),Z2117,Z3317⟩,⟨Z551,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2309,Z3619⟩,⟨Z670,(R u34 (R u1 Z1669 1) 34),Z2636,Z3829⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z2901,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3953,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z922 23),(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z400 u71 71),Z4081,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u23 (R u7 Z1132 7) 23),(R u34 Z2134 34),Z3324⟩,⟨Z558,(R u95 Z1372 95),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z702,Z1746,(R (R Z2646 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z974 18),(R u48 Z2013 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1230 u87 87) u96 96),(R Z2191 u59 59),Z3437⟩,⟨Z600,Z1452,(R Z2377 u112 112),Z3703⟩,⟨(R u95 Z753 95),(R (R Z1796 u97 97) u100 100),(R (R Z2697 u100 100) u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4005,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1027 23),Z2064,(R Z3015 u114 114)⟩,⟨⟨(R Z510 u66 66),Z4147,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1267,(R u48 Z2229 48),Z3517⟩,⟨Z632,(R Z1498 u125 125),(R (R u48 Z2458 48) u64 64),Z3762⟩,⟨(R u48 Z792 48),Z1875,(R (R Z2752 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4044,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),Z2097,(R Z3123 u128 128)⟩,⟨Z536,(R u82 Z1322 82),(R (R Z2275 u100 100) u112 112),Z3591⟩,⟨Z657,(R u127 (R u95 Z1595 95) 127),Z2594,Z3805⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R Z2802 u114 114),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3958,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z935 23),Z1959,Z2922⟩,⟨⟨(R Z404 u71 71),Z4093,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1182,(R u98 Z2151 98),Z3333⟩,⟨Z562,(R u95 Z1384 95),(R u48 Z2331 48),Z3651⟩,⟨Z706,Z1763,Z2654,Z3849⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u82 Z998 82),(R u48 Z2025 48),Z2968⟩,⟨⟨(R u65 Z449 65),Z4120,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,Z2198,Z3460⟩,⟨Z614,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3718⟩,⟨Z777,(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u23 Z1039 23),Z2074,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨Z518,Z4155,Z518,Z518⟩,Z1282,(R u48 Z2235 48),Z3540⟩,⟨Z638,(R u32 Z1503 32),Z2499,Z3771⟩,⟨(R u48 (R u32 Z796 32) 48),Z1886,(R Z2778 u62 62),Z3914⟩⟩,⟨⟨⟨(R u23 (R u7 Z314 7) 23),Z4048,(R u23 (R u7 Z314 7) 23),(R u23 (R u7 Z314 7) 23)⟩,(R u18 Z1094 18),Z2106,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z543,(R u82 Z1329 82),Z2285,Z3602⟩,⟨Z663,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),Z2878,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3964,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z951,Z1985,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 (R u23 Z1190 23) 32),(R u98 Z2158 98),Z3341⟩,⟨Z572,Z1428,(R Z2354 u62 62),Z3680⟩,⟨Z721,Z1768,Z2665,Z3861⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3989,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u82 Z1008 82),Z2034,(R u126 Z2992 126)⟩,⟨⟨Z460,Z4127,Z460,Z460⟩,Z1247,(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨Z618,(R u95 Z1475 95),(R u63 Z2399 63),Z3733⟩,⟨(R u32 Z783 32),Z1852,Z2733,Z3897⟩⟩,⟨⟨⟨Z277,Z4013,Z277,Z277⟩,Z1058,Z2083,Z3112⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,Z1287,(R u48 Z2242 48),Z3560⟩,⟨Z646,(R u126 Z1533 126),Z2525,Z3789⟩,⟨Z808,Z1893,Z2783,Z3919⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4055,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1113 82),(R Z2114 u97 97),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z547,Z1337,(R Z2300 u61 61),Z3616⟩,⟨Z667,(R u34 (R u1 Z1663 1) 34),Z2623,Z3823⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R (R Z2884 u55 55) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3970,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z964 u87 87),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2948⟩,⟨⟨(R u1 Z424 1),Z4109,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1202 32),Z2166,Z3424⟩,⟨Z595,Z1440,Z2364,Z3689⟩,⟨(R u7 Z726 7),Z1791,Z2680,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3996,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1012 82),Z2053,(R u126 Z2998 126)⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,Z1259,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z625,Z1481,(R u48 Z2448 48),Z3747⟩,⟨(R u48 (R u32 Z787 32) 48),Z1867,(R (R Z2748 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨Z288,Z4038,Z288,Z288⟩,(R Z1071 u87 87),Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨Z531,(R u18 Z1305 18),Z2259,Z3577⟩,⟨Z652,(R u126 Z1545 126),(R u34 (R u18 Z2551 18) 34),Z3799⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1900 u97 97),(R u126 Z2793 126),Z3924⟩⟩,⟨⟨⟨Z353,Z4061,Z353,Z353⟩,(R u82 Z1120 82),(R u34 Z2119 34),Z3318⟩,⟨Z554,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2311,Z3620⟩,⟨Z671,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z2904,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z924 23),(R u98 Z1950 98),(R Z2911 u128 128)⟩,⟨⟨(R Z401 u71 71),Z4083,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u23 (R u7 Z1135 7) 23),(R u34 Z2135 34),Z3325⟩,⟨Z559,(R u95 Z1373 95),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z703,Z1751,Z2647,Z3841⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3977,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z982 18),(R u48 Z2016 48),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1232 u87 87) u96 96),(R Z2193 u59 59),Z3439⟩,⟨Z606,Z1453,(R u63 (R u48 Z2385 48) 63),Z3704⟩,⟨(R u95 Z756 95),(R u34 Z1800 34),(R (R Z2699 u100 100) u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4006,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1032,Z2065,Z3071⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,Z1268,(R u48 Z2230 48),Z3524⟩,⟨Z633,Z1500,(R (R u48 Z2459 48) u64 64),Z3763⟩,⟨(R u48 (R u32 Z793 32) 48),Z1880,Z2753,Z3910⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4045,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u18 Z1083 18),Z2100,(R u126 Z3220 126)⟩,⟨Z539,(R u82 Z1323 82),Z2276,Z3594⟩,⟨Z658,(R u127 (R u95 Z1598 95) 127),Z2597,Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z2859,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z936 23),(R u7 Z1962 7),Z2932⟩,⟨⟨Z405,Z4095,Z405,Z405⟩,(R u32 (R u23 Z1184 23) 32),(R u98 Z2152 98),Z3335⟩,⟨Z563,(R Z1391 u123 123),(R u48 Z2333 48),Z3661⟩,⟨Z718,Z1764,Z2655,Z3854⟩⟩,⟨⟨⟨Z173,Z3984,Z173,Z173⟩,(R u82 Z999 82),(R u48 Z2028 48),Z2969⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1239,Z2200,Z3462⟩,⟨Z615,(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3719⟩,⟨Z778,(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4010,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1043,Z2076,(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨Z519,Z4156,Z519,Z519⟩,Z1283,(R u48 Z2236 48),Z3543⟩,⟨Z639,(R u32 Z1512 32),Z2511,Z3774⟩,⟨(R u48 (R u32 Z797 32) 48),Z1887,(R Z2779 u62 62),Z3915⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4051,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1103 82),Z2109,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z544,(R u82 Z1331 82),Z2294,Z3613⟩,⟨Z664,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3965,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z952,(R (R Z2005 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4104,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 (R u23 Z1191 23) 32),(R u98 Z2160 98),Z3382⟩,⟨(R Z588 u28 28),Z1429,(R u126 Z2361 126),Z3682⟩,⟨Z722,Z1769,Z2670,Z3862⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3993,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u82 Z1009 82),Z2040,Z2994⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,Z1248,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z621,(R u95 Z1476 95),(R u63 Z2401 63),Z3735⟩,⟨(R u48 Z784 48),Z1854,Z2736,Z3898⟩⟩,⟨⟨⟨Z281,Z4014,Z281,Z281⟩,Z1059,Z2086,Z3113⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,Z1288,Z2247,Z3572⟩,⟨Z648,Z1534,(R (R Z2537 u97 97) u114 114),Z3792⟩,⟨Z814,Z1894,(R u126 Z2787 126),Z3920⟩⟩,⟨⟨⟨(R u23 (R u7 Z319 7) 23),Z4057,(R u23 (R u7 Z319 7) 23),(R u23 (R u7 Z319 7) 23)⟩,(R u82 Z1114 82),(R Z2115 u97 97),(R (R u126 Z3229 126) u128 128)⟩,⟨Z548,Z1341,(R Z2302 u61 61),Z3617⟩,⟨Z668,(R u34 (R u1 Z1666 1) 34),Z2624,Z3826⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),Z2897,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z966 u87 87),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2958⟩,⟨⟨(R u1 Z426 1),Z4110,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1224,Z2170,Z3427⟩,⟨Z597,(R Z1441 u96 96),(R u126 Z2365 126),Z3690⟩,⟨(R u7 Z729 7),Z1792,Z2682,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3997,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1021,(R (R Z2058 u100 100) u112 112),(R u126 Z3003 126)⟩,⟨⟨Z498,Z4141,Z498,Z498⟩,Z1260,Z2223,Z3496⟩,⟨Z628,(R u95 Z1484 95),(R u48 Z2450 48),Z3756⟩,⟨(R u32 Z789 32),Z1868,(R Z2749 u119 119),Z3904⟩⟩,⟨⟨⟨Z289,Z4039,Z289,Z289⟩,(R Z1072 u87 87),Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨Z532,(R u18 Z1306 18),Z2265,Z3578⟩,⟨Z653,(R u126 Z1546 126),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨Z830,(R Z1901 u97 97),(R u126 Z2794 126),Z3926⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4062,(R u7 Z362 7),(R u7 Z362 7)⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3319⟩,⟨Z555,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2320,Z3632⟩,⟨Z690,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
