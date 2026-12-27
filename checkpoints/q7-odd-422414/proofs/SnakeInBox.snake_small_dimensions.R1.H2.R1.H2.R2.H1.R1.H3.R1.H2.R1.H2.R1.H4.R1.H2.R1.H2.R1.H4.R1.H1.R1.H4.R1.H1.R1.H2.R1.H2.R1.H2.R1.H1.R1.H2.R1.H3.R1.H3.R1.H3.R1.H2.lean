import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 6912663591) (lf 63228026200147) (lf 3473723)) (node (lf 5301723147) (lf 166029074677774) (lf 6376087631) (lf 3342701)) (node (lf 47832446984199) (lf 991273) (lf 129207851638955) (lf 10469531676)) (node (lf 8043618172539877081226) (lf 127007486173319) (lf 16443613373) (lf 131953878499386))) (node (node (lf 4765048839) (lf 7046766601) (lf 5973385299) (lf 3162439)) (node (lf 1187857) (lf 1466419) (lf 133606435250403) (lf 3187075)) (node (lf 118209782210711) (lf 846779546229620890) (lf 1974385) (lf 117658348077086)) (node (lf 10551960966121102983182) (lf 58829174317131) (lf 3547567) (lf 131955220676686))) (node (node (lf 11342585993) (lf 102815948431499) (lf 118761685926086) (lf 3408215)) (node (lf 5570224147) (lf 133603213598867) (lf 128108608413863) (lf 102264245534736)) (node (lf 17044376608787) (lf 12684992669) (lf 1666395641519816754) (lf 14362632278)) (node (lf 2214830097) (lf 7315529805) (lf 3440927) (lf 15435874405))) (node (node (lf 13624500363) (lf 11879686315) (lf 1794139) (lf 3342691)) (node (lf 99516071190675) (lf 1499191) (lf 16712016103) (lf 102264782405656)) (node (lf 87421711769747) (lf 1459221260487196738) (lf 16712114419) (lf 113261912113206)) (node (lf 1400995) (lf 114363102445710) (lf 3359023) (lf 1400995)))) (node (node (node (lf 1335431) (lf 127005875314855) (lf 63227757748243) (lf 3309885)) (node (lf 5301854223) (lf 401425) (lf 6375989279) (lf 3482023)) (node (lf 100615582834835) (lf 33539064487979) (lf 1062978719843958954) (lf 10469810204)) (node (lf 10478020867438799912972) (lf 1777863) (lf 3129438) (lf 14362001475))) (node (node (lf 10134610055) (lf 11879653513) (lf 1761367) (lf 3162443)) (node (lf 97316511015053) (lf 63225475784723) (lf 827491) (lf 3383707)) (node (lf 7896026202252887867526) (lf 4094124061) (lf 1657386792527724592) (lf 128653464518686)) (node (lf 10805829775) (lf 99739700883462732043010058) (lf 3162383) (lf 14362124374))) (node (node (lf 2885804043) (lf 1053936882281627786) (lf 118211594469526) (lf 3391835)) (node (lf 10403094675) (lf 1482805) (lf 127558852591782) (lf 119856431841296)) (node (lf 32437539397651) (lf 12483739806) (lf 134706483716275) (lf 15435874339)) (node (lf 270353) (lf 44535523139599) (lf 3178789) (lf 16643981413))) (node (node (lf 86321394720907) (lf 12685025453) (lf 1558297154224209946) (lf 3506535)) (node (lf 1237015) (lf 1396146124410372118) (lf 16175145129) (lf 119856968712216)) (node (lf 120407060603027) (lf 56630151012359) (lf 136355885498548) (lf 126456051843126)) (node (lf 10773348927599370633250) (lf 7583965263) (lf 3506479) (lf 10773348927599370633250)))) (node (node (node (lf 89070240874630) (lf 1035920284480454790) (lf 102158438020455122562727954) (lf 3506497)) (node (lf 87420906365063) (lf 7583703081) (lf 193520355377184) (lf 3391859)) (node (lf 118208171548823) (lf 11584825526706189451290) (lf 62129722712109) (lf 133051376877596)) (node (lf 12684861595) (lf 1908945) (lf 3227907) (lf 16107044931))) (node (node (lf 13355901063) (lf 3959791659) (lf 12617996333166656897094) (lf 3359055)) (node (lf 7674566190327676371080) (lf 63225878437907) (lf 1892455) (lf 3506559)) (node (lf 84122774184073) (lf 4094009373) (lf 132506990739664) (lf 12214255651)) (node (lf 2214846493) (lf 120410416439435) (lf 3211543) (lf 133055269191766))) (node (node (lf 10403029131) (lf 4094009387) (lf 5973401625) (lf 3375457)) (node (lf 12013723795) (lf 499765) (lf 62129454243881) (lf 131951059927056)) (node (lf 50029859659795) (lf 401441) (lf 134156727894194) (lf 16107044899)) (node (lf 88521223381137) (lf 12322848423588720590862) (lf 3309861) (lf 136354877866086))) (node (node (lf 1140973579) (lf 8707709976289488486540) (lf 120410617757850) (lf 3342697)) (node (lf 47830836387863) (lf 450601) (lf 59930564976683) (lf 131951596797976)) (node (lf 102815008776339) (lf 14430101703) (lf 1693419988130267224) (lf 136351656640566)) (node (lf 1417385) (lf 7583965201) (lf 3309875) (lf 1417385)))) (node (node (node (lf 2617368583) (lf 7046766631) (lf 133605361344659) (lf 3195205)) (node (lf 113810124955783) (lf 97318323159184) (lf 63229100089443) (lf 3342709)) (node (lf 118208171532435) (lf 1414162721943142426) (lf 132507057873069) (lf 100066161770526)) (node (lf 1302559) (lf 1908873) (lf 3350935) (lf 119860592590926))) (node (node (lf 84122371432583) (lf 7181131819) (lf 119311441748167) (lf 3162451)) (node (lf 7674638256168252833928) (lf 133602945179827) (lf 1612345848116297766) (lf 86871082516496)) (node (lf 972861642219094152) (lf 103916399599773) (lf 132506722107568) (lf 1335363)) (node (lf 2214846481) (lf 128656686538890) (lf 3391773) (lf 128657491050586))) (node (node (lf 11476787339) (lf 3288702989) (lf 16711885015) (lf 3514795)) (node (lf 14161436819) (lf 12685058227) (lf 13282196226605860028456) (lf 86871619387416)) (node (lf 50031738707987) (lf 680003) (lf 66528306159701) (lf 16643981347)) (node (lf 352291) (lf 113813078204559) (lf 3162411) (lf 133057014022256))) (node (node (lf 43432789811215) (lf 2886000655) (lf 778327) (lf 3506539)) (node (lf 47832446984211) (lf 8120623129) (lf 1630362445917274154) (lf 10469269532)) (node (lf 120409073901723) (lf 14430036103) (lf 136905574121688) (lf 119859250413626)) (node (lf 1368103) (lf 16174948497) (lf 3211577) (lf 1368103))))) (node (node (node (node (lf 9518817198302440800262) (lf 6912532487) (lf 63227623530515) (lf 3506491)) (node (lf 2080497671) (lf 1450033) (lf 6376087583) (lf 3285391)) (node (lf 84022336846697872777953286) (lf 991257) (lf 129758144512202) (lf 113260167282716)) (node (lf 1286173) (lf 127008023044231) (lf 2007229) (lf 133053390143546))) (node (node (lf 10134560903) (lf 11879653543) (lf 7852433491) (lf 3211591)) (node (lf 82209907429036952849072140) (lf 32439284441139) (lf 128658297348258) (lf 3219847)) (node (lf 118209782145159) (lf 1548349) (lf 62129722695729) (lf 119857371365406)) (node (lf 10551960966121102950414) (lf 58829979639883) (lf 3383707) (lf 133054732320846))) (node (node (lf 11342651529) (lf 129205167038635) (lf 972895731106496662) (lf 3424599)) (node (lf 3422773267) (lf 6863008549520194945170) (lf 127008828350631) (lf 9664225296)) (node (lf 17044376608779) (lf 1532087) (lf 1666395641519685682) (lf 14630469667)) (node (lf 270365) (lf 5436448781) (lf 3473695) (lf 15704342629))) (node (node (lf 7453250302387237781643) (lf 12684992683) (lf 50033349713947) (lf 3359079)) (node (lf 99516339658901) (lf 3691405351) (lf 136904835915945) (lf 10201096216)) (node (lf 87421711769739) (lf 1630279) (lf 136905641320629) (lf 117659958689846)) (node (lf 1466531) (lf 113813011087502) (lf 3408175) (lf 1466531)))) (node (node (node (lf 1204363) (lf 127004935774343) (lf 63228026183699) (lf 3350935)) (node (lf 81605370651179753903570950) (lf 925745) (lf 5973352481) (lf 3506545)) (node (lf 118207768879251) (lf 33539064487963) (lf 129207784521898) (lf 126454307012636)) (node (lf 10805813403) (lf 1908935) (lf 3162371) (lf 14630469699))) (node (node (lf 11208351879) (lf 15637815465) (lf 48934106587159) (lf 3244363)) (node (lf 88520417992841) (lf 32439284424723) (lf 860261) (lf 3408255)) (node (lf 7896026205551422750854) (lf 33539064504349) (lf 1657386792259289136) (lf 131951999451166)) (node (lf 10671546511) (lf 99740291179273090748661770) (lf 3211535) (lf 126458199326806))) (node (node (lf 5033287691) (lf 1053944578863022218) (lf 1777753) (lf 3473755)) (node (lf 12013707411) (lf 434227) (lf 127008761233574) (lf 9664503824)) (node (lf 32437539397643) (lf 499761) (lf 134706483585203) (lf 15436374118)) (node (lf 88521357631641) (lf 44535523106831) (lf 3195173) (lf 128658296356966))) (node (node (lf 95117487743115) (lf 11879686285) (lf 12765570287405265141786) (lf 3178857)) (node (lf 17044108140563) (lf 12282290327) (lf 16712016041) (lf 10201374744)) (node (lf 102814874558603) (lf 56630687883271) (lf 2039929) (lf 128655075131446)) (node (lf 1384611) (lf 5436465169) (lf 3522863) (lf 1384611)))) (node (node (node (lf 1105927) (lf 1384489) (lf 133605361377491) (lf 3522881)) (node (lf 113809185431687) (lf 7583703057) (lf 1585318751787155488) (lf 3424627)) (node (lf 100615582834823) (lf 1414163272303001642) (lf 13429720636300764741676) (lf 136349911810076)) (node (lf 10537312397) (lf 1712265) (lf 3260675) (lf 16241279043))) (node (node (lf 13356032135) (lf 7181017131) (lf 12617996333166656897046) (lf 3457359)) (node (lf 7674638247921714299016) (lf 92484965266054652776169490) (lf 57731273482279) (lf 3539327)) (node (lf 720660063086346376) (lf 11658617006051033448476) (lf 132506990739632) (lf 12215148598)) (node (lf 2214846493) (lf 129206509461643) (lf 3277079) (lf 136353804124246))) (node (node (lf 11476770955) (lf 3020251149) (lf 8120901717) (lf 3440993)) (node (lf 14161207443) (lf 434197) (lf 66527500754985) (lf 133050571571216)) (node (lf 32437673615371) (lf 175925887369248) (lf 134156727763122) (lf 16107462768)) (node (lf 88521290514576) (lf 12322848423038629232654) (lf 3326245) (lf 131957099724906))) (node (node (lf 17043571204103) (lf 3288686631) (lf 1794205) (lf 3359083)) (node (lf 47832447000599) (lf 450585) (lf 58830516477995) (lf 133051108442136)) (node (lf 120407194820755) (lf 15503843527) (lf 136905574121688) (lf 12482797626)) (node (lf 1482921) (lf 16174948559) (lf 3424567) (lf 1482921)))) (node (node (node (lf 4764852231) (lf 401449) (lf 119861130453138) (lf 3227973)) (node (lf 711647915559436422) (lf 131953275011240) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 118209782145171) (lf 12685107371) (lf 15906726061) (lf 102265185058846)) (node (lf 18144022454287) (lf 1044953874766020744) (lf 3449251) (lf 13825253454))) (node (node (lf 10268778631) (lf 7181000715) (lf 119311441748119) (lf 3277139)) (node (lf 1204243) (lf 133603213615283) (lf 1612345848116068390) (lf 9663963152)) (node (lf 972865490711134344) (lf 12685107373) (lf 1085497268139327664) (lf 13825064995)) (node (lf 2214846481) (lf 128657491845258) (lf 3490077) (lf 131956025983066))) (node (node (lf 13624270987) (lf 7315267629) (lf 14564384921) (lf 3539297)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 136905372803303) (lf 10200834072)) (node (lf 50031738707979) (lf 811075) (lf 66528306159669) (lf 16644333688)) (node (lf 417827) (lf 114363102478534) (lf 3244331) (lf 136355548954736))) (node (node (lf 5301739535) (lf 166029477363750) (lf 778319) (lf 3178861)) (node (lf 30238650327047) (lf 434201) (lf 1630361895557480490) (lf 10940022812)) (node (lf 120409073868947) (lf 15503777927) (lf 16712007896) (lf 12483076154)) (node (lf 3691323431) (lf 1728595) (lf 3309881) (lf 3691323431))))) (node (node (node (node (lf 1138823) (lf 88859811120682653817520134) (lf 63228026216531) (lf 3522875)) (node (lf 43432789794823) (lf 401453) (lf 6376054863) (lf 3375473)) (node (lf 84023517546404981246148614) (lf 11511308763640348606488) (lf 129758144512170) (lf 117658213859356)) (node (lf 10478020867438799962132) (lf 1035945575865442438) (lf 1941693) (lf 136351925076026))) (node (node (lf 11208302727) (lf 11342766217) (lf 7852466261) (lf 3293511)) (node (lf 82209907429036952849072136) (lf 63225610018867) (lf 133056343859362) (lf 3416479)) (node (lf 6715326495144419672198) (lf 4094124085) (lf 1657386792527921232) (lf 10604027934)) (node (lf 10551960965571011592206) (lf 50033081278475) (lf 3293449) (lf 136353267253326))) (node (node (lf 1138699) (lf 129204227498123) (lf 118761685926038) (lf 3490135)) (node (lf 5570256915) (lf 8929043885775664726162) (lf 127558852821190) (lf 113259361976336)) (node (lf 32437673631771) (lf 1532063) (lf 1666395090623021106) (lf 14631067738)) (node (lf 2214797329) (lf 1695823) (lf 3490079) (lf 16107044965))) (node (node (lf 1155085) (lf 11611234445) (lf 1558297154224275530) (lf 3424615)) (node (lf 98966248267922) (lf 3691405335) (lf 16712081641) (lf 113259898847256)) (node (lf 120407194837147) (lf 56630687948871) (lf 16443662517) (lf 119858981978166)) (node (lf 1859747) (lf 1712209) (lf 3440943) (lf 1859747)))) (node (node (node (lf 1335435) (lf 127005875298439) (lf 102157552558725185994768402) (lf 3375425)) (node (lf 87420906365067) (lf 7583703057) (lf 193520355442768) (lf 3539313)) (node (lf 87421443301511) (lf 33539064422427) (lf 1941613) (lf 128653330300956)) (node (lf 10537361557) (lf 1630345) (lf 3187075) (lf 15435874371))) (node (node (lf 13355835527) (lf 1044931881915957384) (lf 48934106488855) (lf 3293515)) (node (lf 114908697059465) (lf 63225878470707) (lf 893029) (lf 3441023)) (node (lf 1253401) (lf 33539064438813) (lf 132507057856721) (lf 133051511095326)) (node (lf 720663361889681550) (lf 99740291233316286277107722) (lf 3375377) (lf 128657222615126))) (node (node (lf 2885902347) (lf 1417261) (lf 5973401685) (lf 3490139)) (node (lf 14161191059) (lf 4094074931) (lf 1908841) (lf 126453501706256)) (node (lf 50031738724379) (lf 499745) (lf 133605898215603) (lf 15704342563)) (node (lf 88521357631633) (lf 12322848423588720623686) (lf 3227941) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 15906250925) (lf 14698569931) (lf 3211625)) (node (lf 17044108140551) (lf 100617260679318) (lf 1117024664621465768) (lf 126454038577176)) (node (lf 120407060603019) (lf 12027664488512300269574) (lf 8121131097) (lf 131953610063926)) (node (lf 1417379) (lf 7583965261) (lf 3162419) (lf 1417379)))) (node (node (node (lf 2617319431) (lf 3288670247) (lf 120410953375891) (lf 3547567)) (node (lf 113810124972175) (lf 132503030833297) (lf 193519952724000) (lf 3277173)) (node (lf 118207768879239) (lf 1414163272303001626) (lf 13429734148748914294828) (lf 10603487262)) (node (lf 12684861589) (lf 1908953) (lf 3293443) (lf 16643981379))) (node (node (lf 7305658333200028598407) (lf 58827831877675) (lf 12617996333166656798742) (lf 3490127)) (node (lf 7674638256168252850316) (lf 92487031301390908245950482) (lf 57731273252903) (lf 83572547584016)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 1085497268139327664) (lf 12482723875)) (node (lf 2214846489) (lf 129207314768011) (lf 3244315) (lf 14630559834))) (node (node (lf 13624254603) (lf 7315234859) (lf 5973385241) (lf 3473761)) (node (lf 12013756563) (lf 958517) (lf 13282160193960349040680) (lf 136349106503696)) (node (lf 50029859659787) (lf 581699) (lf 133605831098546) (lf 16241279011)) (node (lf 1335331) (lf 114912858300615) (lf 3162407) (lf 133056611369066))) (node (node (lf 1140973575) (lf 3288686607) (lf 1786012) (lf 3391851)) (node (lf 30238650327059) (lf 991287) (lf 1630362445917470794) (lf 136349643374616)) (node (lf 102815008776331) (lf 13893165191) (lf 16712106216) (lf 113262180548666)) (node (lf 1482925) (lf 14027448465) (lf 3506487) (lf 1482925)))) (node (node (node (lf 2617434119) (lf 7046832169) (lf 133055269986450) (lf 3293509)) (node (lf 927820697673220230) (lf 131953275011216) (lf 106994141352965631956762658) (lf 3375481)) (node (lf 100615985488007) (lf 12550824107) (lf 16175177901) (lf 10603749406)) (node (lf 17044242358287) (lf 1663051) (lf 3482023) (lf 126457662455886))) (node (node (lf 92919001391241) (lf 58827831861259) (lf 119311441649815) (lf 3342675)) (node (lf 1812127763) (lf 133602810945683) (lf 1612345298024710182) (lf 10939924496)) (node (lf 972865490711117960) (lf 12685107357) (lf 1990771) (lf 13825761358)) (node (lf 270367) (lf 5436448843) (lf 3359007) (lf 133055537627226))) (node (node (lf 11476885643) (lf 7315365933) (lf 136903762043033) (lf 3162467)) (node (lf 46732801187861) (lf 16443154611) (lf 16175145191) (lf 10939990040)) (node (lf 85231410240267290920763402) (lf 827469) (lf 13724904574675183108148) (lf 102266795671606)) (node (lf 811043) (lf 936862535504150670) (lf 3309867) (lf 136355683172466))) (node (node (lf 2080497675) (lf 166029477363726) (lf 778271) (lf 3244397)) (node (lf 47830836371463) (lf 991285) (lf 130307900334283) (lf 100066027552796)) (node (lf 120409073868939) (lf 127008023109831) (lf 136905574121688) (lf 126456320278586)) (node (lf 6912548903) (lf 50033618231379) (lf 3359035) (lf 6912548903))))) (node (node (node (node (lf 1204359) (lf 100616656707719) (lf 50033618214931) (lf 3277117)) (node (lf 5301723143) (lf 401449) (lf 6376054815) (lf 3457393)) (node (lf 87421443301523) (lf 1531963) (lf 129758144315562) (lf 119857237147676)) (node (lf 10478020867438799962124) (lf 1712327) (lf 16376496316) (lf 13825065027))) (node (node (lf 13355786375) (lf 15637749927) (lf 5973385237) (lf 3342663)) (node (lf 79724190736521) (lf 63225878454323) (lf 133056612294818) (lf 3359103)) (node (lf 7895918115861830975622) (lf 4094124077) (lf 1657386792527921200) (lf 126454441230366)) (node (lf 10805829783) (lf 58829979607051) (lf 3178765) (lf 119861129461846))) (node (node (lf 1812062219) (lf 837764100167843978) (lf 118761685827734) (lf 3359067)) (node (lf 5570453523) (lf 8929061900174174208146) (lf 127558852821158) (lf 117657408552976)) (node (lf 50029859676187) (lf 1499295) (lf 134706483716307) (lf 1335397)) (node (lf 270361) (lf 44535523139655) (lf 3522847) (lf 16241279077))) (node (node (lf 9887797121270329483274) (lf 15906218155) (lf 1558297154224275482) (lf 3457383)) (node (lf 98966516703378) (lf 3691307031) (lf 136905372803241) (lf 117657945423896)) (node (lf 102814874558611) (lf 47834057990151) (lf 16712114357) (lf 12214640694)) (node (lf 368681) (lf 5436465229) (lf 3457327) (lf 368681)))) (node (node (node (lf 1335443) (lf 819747502366670982) (lf 102158438002440724053245970) (lf 3473729)) (node (lf 113809185431691) (lf 7583703085) (lf 193520355442720) (lf 3359091)) (node (lf 100615985504407) (lf 32439015923739) (lf 62129722712141) (lf 131951865233436)) (node (lf 10537361549) (lf 1777873) (lf 3195139) (lf 15704342595))) (node (node (lf 11208417415) (lf 1400875) (lf 47834326425623) (lf 3342667)) (node (lf 6493974569610265067656) (lf 63225610002451) (lf 958565) (lf 3473791)) (node (lf 5972893719) (lf 4094074909) (lf 132506789224625) (lf 136350046027806)) (node (lf 1318945) (lf 129207314800843) (lf 3490065) (lf 131955757547606))) (node (node (lf 5033385995) (lf 3288703019) (lf 8120901719) (lf 3318163)) (node (lf 10403111059) (lf 7852171315) (lf 66528037642343) (lf 128652524994576)) (node (lf 32437673615379) (lf 4094042145) (lf 134156727894226) (lf 15704809578)) (node (lf 88521357598865) (lf 12322848423588720623630) (lf 3260709) (lf 133056342933606))) (node (node (lf 1171471) (lf 15906349229) (lf 120410684874907) (lf 3309929)) (node (lf 30238650343447) (lf 450613) (lf 1925227) (lf 128653061865496)) (node (lf 120409073885339) (lf 12027736546106338197510) (lf 8121032793) (lf 133053121708086)) (node (lf 1482915) (lf 5436448785) (lf 3277107) (lf 1482915)))) (node (node (node (lf 1543626759) (lf 335911) (lf 133605092909203) (lf 3178821)) (node (lf 113810124955787) (lf 132503030800529) (lf 1859683) (lf 3309941)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 16175177963) (lf 10940039198)) (node (lf 6936696433977169445004) (lf 1777801) (lf 3326211) (lf 117661569302606))) (node (node (lf 1188972293469052934) (lf 3959775243) (lf 12617996332616565440534) (lf 3539279)) (node (lf 7674638256168252850312) (lf 92487031319405306755432466) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 972865490711134356) (lf 12685107381) (lf 132506990543024) (lf 12483584058)) (node (lf 2214846489) (lf 119860593516682) (lf 3375389) (lf 126458467762266))) (node (node (lf 10403045515) (lf 4094042157) (lf 8120901657) (lf 3490145)) (node (lf 14161240211) (lf 7852236853) (lf 13282196222757368004648) (lf 85772107743256)) (node (lf 50031738740763) (lf 614467) (lf 2007157) (lf 16241680498)) (node (lf 319523) (lf 114912858300559) (lf 3211559) (lf 136355146301546))) (node (node (lf 2080514063) (lf 3288653839) (lf 778331) (lf 3457387)) (node (lf 47830836371475) (lf 8120623145) (lf 1630362445917470762) (lf 86871887822876)) (node (lf 120407194820747) (lf 15503909063) (lf 16712106200) (lf 117660227125306)) (node (lf 98967590600866) (lf 132505178595473) (lf 3522871) (lf 98967590600866)))) (node (node (node (lf 4764917767) (lf 860201) (lf 133055538421906) (lf 3342661)) (node (lf 927828394254614662) (lf 131953274978448) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 118208171532423) (lf 12550758555) (lf 131957302050988) (lf 113260301500446)) (node (lf 10551960966121102983190) (lf 50033081294923) (lf 3514795) (lf 128656685744206))) (node (node (lf 10268844169) (lf 90068884532266470469812234) (lf 118211661586583) (lf 3359063)) (node (lf 3422740499) (lf 133602945163411) (lf 128108608643271) (lf 100065222246416)) (node (lf 1269787) (lf 12685058205) (lf 1666395641519816786) (lf 14362001443)) (node (lf 2214830097) (lf 7315497035) (lf 3408159) (lf 136354072559706))) (node (node (lf 13624369291) (lf 90673421238059478307651596) (lf 16711884953) (lf 3309923)) (node (lf 86321931657363) (lf 16443154581) (lf 132506789404841) (lf 100065759117336)) (node (lf 85232590831888008332066826) (lf 827477) (lf 13724918087123332661300) (lf 12214362166)) (node (lf 1368227) (lf 114363102478478) (lf 3457325) (lf 1368227))) (node (node (lf 43432789794827) (lf 166029477330958) (lf 6376087639) (lf 3309933)) (node (lf 47832447049751) (lf 335897) (lf 130307900137643) (lf 102265050841116)) (node (lf 8043618171440365453450) (lf 118211393151111) (lf 2007277) (lf 128655343566906)) (node (lf 3691307015) (lf 63227757764691) (lf 3391803) (lf 3691307015))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x144a3efc4130881 0x11ec1e647e1895a 0x12da3f2c3e90fc7 0x12e23f3c35506b6) (w 0xf7a3f4c1d703ba 0xe1c1ef47eb87ca 0xa2c29547ed87c6 0x16f635485bc8fdf)) (q (w 0x18323f8c4570dd9 0x115c37847f38d52 0x55c0cf47f58fb6 0x1e1423b81bd0fef) (w 0x184a3fcc7bf0e5e 0x1fc43e846138b42 0x1fee25084c48fe3 0x124a3fec6a90bc1))) (q (q (w 0x15c23ffc1bd08fa 0x16f43284801899e 0x1622402c1a31007 0x19422d1c5a30d4e) (w 0x1aa435348078d52 0x202e2c486511013 0x1aa42fe480d8926 0x1f341f886cc8bfb)) (q (w 0x1cac1f886b8901f 0x187432785d09023 0x20561b0881383d2 0x12f4333c59d0ccd) (w 0x1624404869c902f 0x1fcc2f048019002 0x202601483e08bc3 0x1a1240cc38f07c1)))) (q (q (q (w 0x2076353881b8d52 0x19f240fc5a10b8d 0x7a428985cd0d36 0x16be32c85ae8a27) (w 0x1a12410c20104f5 0x1ac42c448238ffa 0x16242d086b2904b 0x1a242e145c78b8e)) (q (w 0xca438748278bce 0x20ae1b183e09053 0x20b61f881c50925 0x1e9a417c115088d) (w 0x682418c47708f2 0x20d60de883382ae 0x1c8a41bc4cf0fdd 0x9f241cc47708fa))) (q (q (w 0x20f638d883b8472 0x124c41fc56f0a55 0x42420c6510d0a 0x1eda421c1e30582) (w 0x17b2422c7a706fa 0x7a415a85c90d42 0xe1c1c784468bdb 0x198e40d8662908f)) (q (w 0x206e0db80ef0345 0x14c2424c5fd0c19 0x145c283484b8a2e 0x213e22e857a909b) (w 0x15ca428c5610aa5 0x1d04008485389ca 0x44422d813490ab 0x216632c865690af))))) (q (q (q (q (w 0xd4c248885b8c22 0x18ce344863290bb 0x17a431ac6590c69 0x166e2cd85f290bf) (w 0x1c8a2f9c8030921 0x1aa4323486188fe 0x180a431c6510c8f 0x1a942ff48658b3e)) (q (w 0x2196432864c90cf 0x423a2c7450021 0x166430f47378e6e 0xf6a434c5d306c2) (w 0x1ab42c4486b86fa 0x216e42d83528d5b 0x21b63a280970f31 0x9fc437c59d0bcd))) (q (q (w 0x25c00848718c1e 0x11ec23c87410f2e 0x1c7c243879690e7 0x1224242872090eb) (w 0x167c2fa487590ea 0x190e34f86428beb 0x1aa431f48778b82 0x14ac2d0868c8c7f)) (q (w 0x17142fa82e890f3 0x1cce39980108beb 0x16242f386890d5d 0x17aa43dc27f0bcf) (w 0xbd43d9487d8b42 0x1dc2440c76310ff 0x1942441c763089e 0x167c2e248858c7e)))) (q (q (q (w 0x17e435185ca8b8b 0x195c24845f983d2 0x1d040fb459f8b3e 0x221e30b83608e83) (w 0x16660f485990ba5 0xb4e1b082d31025 0x19422e9c5610aed 0x1dda409c27f0ffa)) (q (w 0x1054222488988f2 0x22362b085509117 0xd4a447c4a10a09 0x1aa4318487190e2) (w 0x1922448c6510c63 0x225632088938d4a 0x170a44bc5610ae5 0x136c3d548998c66))) (q (q (w 0x16c04d489b8f5e 0x1c8244ec3e107b6 0x120c3d3486190c2 0x1a9a430c861090e) (w 0x1fce2c483530fe6 0x227e3be83290e15 0x228638883290f05 0xc12331c6630a55)) (q (w 0x228e3e485f98bf2 0x1c8239ec73d0021 0x1ca2452c47908fa 0x22a639688a78932) (w 0x11f438b48ab88fa 0x9fc41381a2915b 0x22be1c38538904f 0x14e2108c1df0421)))))) (q (q (q (q (q (w 0x14ca458c223044e 0x1c2a459c5370722 0x22d63be8727028a 0x68a358c6590d61) (w 0xe5429c48b78b8e 0x167434348b9871e 0x19ce35486728b3b 0x1a4a343c38107c1)) (q (w 0x16405746938d3e 0x1aa434748bb80a6 0xee61dc84708d1f 0x1aa63b282010f6d) (w 0x162a45ec3e507c1 0xc2e488bf8d42 0x8cc11d88c183d2 0x1a4635286909187))) (q (q (w 0x1f5a462c2390501 0x17841a948c785ea 0x162c00145e184fa 0xc41f0458b8b1a) (w 0x17fc35285e28b1b 0xbcc17a86f48bff 0x212642483169193 0x1e8a465c2390f09)) (q (w 0x11ec3b048cd88f6 0x234623d87a4919f 0x234e23b847b0f31 0x1b9a2d0c5a10c09) (w 0x80425e460585e6 0x12960f284a491ab 0x235e02e805f0a15 0x142a46cc3af07c5)))) (q (q (q (w 0x1e5a46dc05900b6 0x20c41d788dd88f2 0xa3429548df88f6 0x145c28248e187e2) (w 0x11ec23e871e91c7 0x239e41c83af11cb 0x1c62474c47d0db1 0xab42a248eb88fa)) (q (w 0x237623d88dc91db 0x110a456c8ad0021 0x1ca2477c45b0216 0x1a2433b48f188fa) (w 0x23ce15683148cef 0xf8233ac6a50ce9 0x126427d48f587e6 0x23e60e786c691ef))) (q (q (w 0x14c247dc5a10625 0x167447048fd89ba 0x208e411827c91ff 0xf1404c847710d9) (w 0xbd4468486d91a6 0x185c35086389203 0x18a635086288c73 0x1b42481c3af08e1)) (q (w 0xf82482c28b0512 0xdc4223490786e6 0x242e20984709213 0xf8a332c69f0cc9) (w 0xcc224469f86fa 0xdc41ed490d805e 0x24461bf8448921f 0xa7614f81f10539))))) (q (q (q (q (w 0x15ea14fc4cd0af5 0xed423849138456 0x245e33b84f8922b 0x9f2411c8230a51) (w 0x21e42f5491990de 0x1b7636e80108bd7 0xd8400188bf0c2d 0xa8c15588c08c2f)) (q (w 0x80433184b890f3 0x7ac0084663899e 0x22fe23d879e83d7 0x124a42dc85b091d) (w 0x1964345491b87e2 0x247620984448d17 0xf6a417c45b105d 0xe24222491f875e))) (q (q (w 0x1dc35f49218892 0x121c078819e9247 0x130e26184a4924b 0x123a493c6a50b7d) (w 0x224c355480b9016 0x24ae2c484651253 0x24b61cf83a50c2d 0x24be1c883870991)) (q (w 0x24c627d830f0a89 0x124a499c4db0a71 0x1922442c435110a 0xff430b4649924e) (w 0x200c2494617880e 0x249e0a2819e9007 0x227249ac37d0891 0xf7a49bc3e10056)))) (q (q (q (w 0x123a49cc05f00ae 0x18ba431c46710c6 0xc1d585970c16 0x195e34586568c5f) (w 0x1a2e0f4842510d1 0x1492401c803033d 0x115c247452587d2 0x24ee111821090d3)) (q (w 0x1ac62c486b10c89 0x171c3fb493d886a 0x1aae35585888b8f 0x123230fc61f06c1) (w 0x1912353c6a7100e 0x3fc49e46458cb2 0x24f62d086b2900f 0x17da49fc5890632))) (q (q (w 0xc422245f78c2a 0x71c40546158882 0xf7c01683da9283 0x25161f485289287) (w 0x16224a3c0ff033d 0x133c25b481d903a 0x194c32184329293 0x252e271857a8ca7)) (q (w 0x25362718209098d 0x132a30dc61b06c1 0x136c2b9494f8702 0x254e01583e092a3) (w 0xc624aac5610a9d 0x55c234495782ae 0x187630e836092b3 0x1362357c6af0b11))))))) (q (q (q (q (q (q (w 0x86625b84bd0432 0x1242353c6a70b11 0x1e603c83cf1122 0x193231cc63906c1) (w 0x5f4238464d8cb2 0x24f649e858892b7 0xc5225bc4cd096d 0x1841db493d927a)) (q (w 0x119a4aec5050a06 0x1f92494c5891252 0xdf4220495f86ca 0x258e26d853092c3) (w 0xb1a251c1e50945 0x77c10742c783c6 0x129e0f284a6841f 0x91a162c1e30589))) (q (q (w 0x784124424783c2 0xb0e0f182c28493 0x20e2125c1e10495 0x12ac26a486d90da) (w 0x1576257855c89ab 0xeaa1d6c3570759 0xd5c1d443ab86ae 0x8fe0ec823e8753)) (q (w 0x136226bc4ab09ad 0x12bc2af44d98956 0xade0ed82b68abf 0xaca15ac1db0569) (w 0x12b428a42b383b6 0x10461ac84108a2b 0x103a206c3590819 0x75c102440f86b2)))) (q (q (q (w 0xdbe1aa836e840b 0x12721b6c35506d9 0x77424d449d83ba 0x127e0ee849e8937) (w 0x229240dc47d1035 0x120c3fb487390e6 0x20d623e88348fef 0x228a2f6c1db0bd9)) (q (w 0xd5c31748a38eb2 0x230e0ec88c28c5f 0x24b2442c4791109 0xd6430b492d86ae) (w 0x200e23e88028c2f 0xa431c47710c5 0x165c00145958b2a 0x163e2c780028b2f))) (q (q (w 0xa2c8c5910005 0x17240f440038b26 0x17262e581e88b27 0x7a22e5c5cd03d1) (w 0x17440f445cd8b9e 0x97e2ef825e83d3 0x16221b0c61906c1 0x1a942dc45898d66)) (q (w 0x97e344825e8b73 0x19722ddc6590b75 0x1a8431045cf8d42 0x16a635085a88ba3) (w 0x17622eac6a10ba9 0x1a8c2c745d98d42 0x172635185c88b1f 0x16421b0c6a306c1))))) (q (q (q (q (w 0x1a6c2e545918d36 0x177e34d861a8b97 0x1732001c6830005 0x193c2d245cd8d06) (w 0x186632786248b4b 0x165230dc64f0c59 0x193c30e45958c9e 0x165e30585968c3b)) (q (w 0x420efc1df0021 0x79400841ef83de 0x7560ea801083cb 0x420f0c1e10021) (w 0x7b400841e383c6 0x182e39c801083db 0x42310c7470021 0x1d2c00846258e2e))) (q (q (w 0x193e3ab80108c5b 0x4232cc7530021 0x1d6c008465d8df6 0x1a263a780108d07) (w 0x7da008c6bd0021 0x340fb40098012 0x3e00781f6801b 0x126a0fbc35b0939)) (q (w 0xd6c24f449b86b6 0x7de25481f6893b 0x127224dc4a90935 0x121c4a3449d8952) (w 0x1a6e2438806893f 0x842350c20d0585 0x240f146a3804a 0x16542f846a5801a)))) (q (q (q (w 0x1af60a3849e8d67 0x1bee1e988990341 0xf6c38bc05b0775 0x3dc2cb473987c2) (w 0x1d2e0d180fd0e8f 0x14a23a7c8930d55 0x24dc26447538b3a 0x1d6e069841a8eaf)) (q (w 0x18f2403c0d90835 0xfec2a9463d8b2e 0x259618085ec928f 0x259e41285c5033d) (w 0xf4a4b4c40b1259 0xa842a1496b8c66 0x25be079843292db 0x19ba4b8c02b03bd))) (q (q (w 0x145c4ae49738c3a 0x25de037882a92eb 0x189e2cb862706dd 0x11024bcc3fb0889) (w 0x1f94232836307f6 0x14524bdc6310c8e 0x103a4bec4f504aa 0xe8c232440f8c72)) (q (w 0x25fe1d1892a8c73 0x1352353c3e90d4d 0x44422244d5843e 0x260e2cc86809303) (w 0x111c22080d3083d 0x13124c3c377130b 0x262e1bb898989ba 0x111a4c6c117088d)))))) (q (q (q (q (q (w 0x12844c5498f86ee 0xe2c1c385309323 0x265608884469327 0x1fca4cbc4a10a05) (w 0xddc26449998506 0x26762b285509337 0x5c2cb499f8572 0xf361e883cd0096)) (q (w 0x15c24d0c30103d1 0xb9415944d589aa 0x14fc063840c9347 0x1664338440d8a82) (w 0x269e2bf8530934b 0x13224d4c3770881 0xddc26e892105d6 0x26b60b6890a9357))) (q (q (w 0xf3a4d7c03d0459 0xe2c26349b1873a 0x194c24749b38996 0x26d6250895c8ca7) (w 0x111a4dbc383088d 0x264c22049b986f2 0x26f62f9819e9377 0x26fe1c783951095)) (q (w 0x15424ddc5171376 0x161a4e0c5650576 0x37c06d49c38a8e 0x270e4e1895c938b) (w 0x271e1db800b0835 0x25e24e4c3650861 0xfec2a149cb81d2 0x273e08f89b6939b)))) (q (q (q (w 0x20924e8c2b10a85 0x274e1f4859f8b3e 0x131c2628033041d 0x275e225857693ab) (w 0x276620480f7086d 0x13124edc4e10989 0x136c2bd49dd8712 0x27862b3857493bf)) (q (w 0x278e35686930a7d 0x4ea4f2c4e70af5 0xe7428449e7807a 0x100620089688a13) (w 0x1ac635884051391 0x15524b4c5630aed 0xa5429d49c98832 0x27ae03680ae93d3))) (q (q (w 0x15424f6c51d0b0d 0x15d2403c54f100e 0xdf426249ef8aae 0x27ce1c483da93e3) (w 0x7c02780bd0c4d 0x10cc218846508ce 0x27de133824693eb 0x20261bf8809088d)) (q (w 0x27e644386290755 0x27d24b7c45112dd 0xdc44c249f5880a 0xa3c148859893f7) (w 0x27fe07f81a293fb 0xf7a500c2cb0bd9 0xecc1ef4a03873a 0x105c08d8444940b))))) (q (q (q (q (w 0x28261f9890e940f 0xf82505c4170889 0x1c5e1be886b0e2e 0xb0a506c3710e71) (w 0x145c4594a0f85b2 0x18fc32389f49423 0xaca4fac48f0ca2 0x195c2494a138bde)) (q (w 0x285e26d89f0942b 0x25824a7c20d129d 0x28661be844701a6 0x131250dc2230991) (w 0xdcc4ed4a1d872a 0x287e111820e93b7 0x246c510c6570a55 0x1014219491b87e2))) (q (q (w 0x265622d89949447 0x10c2512c1610359 0xdc42204a27880a 0x26fc39c4a298826) (w 0x159c2bb4a2b8712 0x28be1c78572945b 0xc5a518c5650b0d 0x5342334a338b42)) (q (w 0xbc06981de946b 0x28e61bf8446946f 0x28ee2c985d9047d 0x9641e1842705a5) (w 0x6160c381850436 0x11c20c3c1610e65 0x96620a844907b2 0x1b7a169c3030ee1)))) (q (q (q (w 0x1dc444184570222 0x109e250850a8787 0xf8a51ec3bb07c5 0x11be488837f08de) (w 0xdfc51fc819088d 0x61e0b181869483 0x290e0a781530b2d 0x291614282870b25)) (q (w 0x291e0a881550b29 0x2926142828703d1 0x292e007800d0e65 0x287a526c3010b31) (w 0x245254a1f8056 0x293e025862e9497 0x10c2261c53d0985 0x2c244ac46b112a))) (q (q (w 0x23c3994a51871a 0x210c4e44a538126 0x2543b04a558e66 0x295e1f883e90d7e) (w 0x296606789390e65 0x296e0a384830341 0x23aa52ec847123d 0x70437b4a5f8686)) (q (w 0x111c1c7894294c3 0x298e47288a506fe 0x2392532c38f0881 0x243c4524a6787ea) (w 0xf82487ca6711ca 0x1cba534c37f0126 0x2294220845905f2 0x46c09188ac94d7)))))))) (q (q (q (q (q (q (q (w 0x29ac4754a6d914a 0x112422d88e914da 0x20e448783b10882 0x23a645288e506e2) (w 0x133c1cd84590e5d 0x29a445648eb899a 0x299c45288e9082a 0x243c47288390762)) (q (w 0x15e62ab857891d3 0x2292487c02914c5 0x247a531c8e506e2 0x22b2532c37114ca) (w 0x29741f1802900b2 0x104c252850b14c6 0x22944738a65082a 0x20f252ec83911ca))) (q (q (w 0x1cbc43e866314be 0x15fc29485730d1a 0x12c452e88f10a1a 0x198e47486b9051a) (w 0x184c1a983230b0d 0x28bc397468d8d1a 0x1a361f2868d106e 0xc841a182dd0589)) (q (w 0x1a2a346c68d0b06 0x143c28882cf0442 0x1514052849511c2 0x216434284f70a7e) (w 0x1ff433a86910b5e 0x20f411c85e30bd2 0xa34331868d0e36 0xe4437b872b0382)))) (q (q (q (w 0x15c239838f07e6 0x1bc48788ad00b2 0x23941ed83e307ca 0x1ae4392871d0e2a) (w 0x10541fd88f111d2 0x20e420988ab0e5a 0x8862588a5d114a 0x14a22d7c5cb0c55)) (q (w 0xdc411045e38a1a 0x1cba110c8a511ca 0x11b411046638606 0xa444e42219072) (w 0xdc41f9892107c2 0x88447488e5114a 0x23ac47f86548d17 0x112c1c78397092a))) (q (q (w 0xdc437b84410382 0x1a2c39583f108e6 0x1ae441c88e5114a 0x1d5a110c22111d2) (w 0x23a44b0838f072a 0x2394110872706fa 0x129c50e4495914a 0x884393837d11ce)) (q (w 0x20e4452841311ca 0x1a2c1c7886a8d17 0x88439388e5114a 0x1a142f1468b892a) (w 0x9fc25387fd0a0e 0x7e439589f1051a 0x1644978a090722 0x243c1f2806f115a))))) (q (q (q (q (w 0x23a435c886b07c6 0x2394110872706fa 0x229424a8413082a 0x28dc4d945e39072) (w 0x178c47383b1094e 0x1254209868b088e 0x884393837d1072 0x111a110c8a511ca)) (q (w 0x88224ac441146e 0x21f413e422188fa 0x17ae2f5827e8bc7 0x78a345c84906a5) (w 0xb74161468d81a2 0x24823abc5550a9e 0x104c2aa4837882a 0x153c16e85549073))) (q (q (w 0x94446048498826 0x21241618554914b 0x89c10748ab8826 0x1ba2456c4c50996) (w 0x1ba2472c99505e6 0xbd417987bf08ba 0xd1c472876491cf 0xd1c473876491cb)) (q (w 0x39c0b181ac91cf 0x33416f886d0e8a 0x1ba40888981026e 0xd1c3b282f30aee) (w 0x20c447388e506fe 0xbd43df822111a6 0x21b611083470eca 0x9ea472c1c70dd1)))) (q (q (q (w 0x17fc18b48e78472 0xca40df83528bff 0x23a606f8136837f 0x22b2436c47710d9) (w 0x27dc28148eb86ee 0xe5426448f18a16 0x232247fc50b094a 0x243e110899508b2)) (q (w 0xca44fbc4730e05 0x111a52fc5e114bb 0x11e43cb802d121e 0x11ec1108347119e) (w 0x297e1448a5e921f 0x12941bb88ff088d 0x297c11c88bf0a16 0x16c02c86c50392))) (q (q (w 0x21b420a873d011a 0x1dd423c879700de 0x243c23d8221068a 0x234442786e4917f) (w 0x83c11382f505e6 0x233c23d84790f2e 0x23fc20988be91ff 0x8841a3890f1242)) (q (w 0x11e423d879710da 0x1b7245fc2210356 0x132a47fc6e70232 0x6ac110490f86fa) (w 0x1a0c22e890894bf 0x25c04c887305ea 0x26404b87330442 0xd1c52f8221117e)))))) (q (q (q (q (q (w 0x22fc04c80970dba 0xe3409a48738442 0x334440845f14c7 0x4d2532c3d908e2) (w 0x11b41ed8393071e 0x11cc3824a67819a 0x1784536c32914d7 0x29be1d787ad0472)) (q (w 0x299a538c28908e2 0x72453886e714ca 0xd1412c86c71112 0x21b44398173068e) (w 0x22fc04a806f08f2 0x1d8a439ca5f0442 0xd1c12c8a658c0a 0x22fc23c886d02e6))) (q (q (w 0x21cc0968a5f0442 0x297e179873284b3 0x88404c8097068e 0x96645f887304b2) (w 0x1a0c22e80e7026d 0x7bc17982f50dba 0x9c09d48738e66 0x1b94468845d088e)) (q (w 0x11bc46782f305ea 0x5941a3847b10e6 0x96443681ad02ee 0xb7c07340278442) (w 0x181422f81370aee 0x21b40d681651102 0x8841a384790ec6 0x1812013c259004e)))) (q (q (q (w 0x39e110810d08f2 0x1d8a16fc3b10fd9 0xb7c42a811d01ce 0x11e4436822111ba) (w 0x297a073c02704b2 0x11e408888ff05be 0x47608f82df0242 0x11ec237c2f30dc9)) (q (w 0x96408e88cf0222 0x884073812110da 0x41c5324027804e 0x5cc1a381ad0232) (w 0x21b41108259004e 0xdf4456402788f2 0x4761d7850a81cf 0x96610181fd1181))) (q (q (w 0x21b616382dd0ae9 0x141a439c28d0d81 0x17642c948bf8a1a 0x234634885428bb3) (w 0x9a532c87d04f5 0xdf451f41a7834e 0x248421c8818947f 0x12a446044399212)) (q (w 0x69c21c4a6786b6 0xe2c2234a718442 0x73c2374a73872a 0x1b92237c2890d8a) (w 0x2404179857708ba 0x240634785430aae 0xca437281cb0e05 0x2404306835305e6))))) (q (q (q (q (w 0x11ec3ba82ad08de 0xd1c4678345035e 0x248420988cd07f6 0x29c44698221004e) (w 0x8840d48221034e 0xb426541a7804e 0xf64478446f8056 0x233e4238a0c919b)) (q (w 0x29ba469c6910a89 0x22fc2944901835e 0x8bc11c859d0f5a 0xca40df85e10c1e) (w 0x222448084730e0a 0x20c446e8027035e 0xfc41468479034e 0x22fe1a28220837f))) (q (q (w 0xf9429441bf837e 0x141c1ef850d1203 0x8e42ce87ad11be 0xd4c2f0860f045e) (w 0x237401381af0652 0x1dda2f0c28b034e 0x73438285e1068a 0x8840df86c7012a)) (q (w 0x11e40d388dd004e 0x140058128837f 0x237446f87ec8bc3 0x72c302460f834e) (w 0xd1c3b183290e0a 0xa8c2888a6691bf 0x640fd80470186 0xc5c18984f909f6)))) (q (q (q (w 0x1ff42fe867304f6 0x1d8c46f83530c1a 0x6bc3f6839d068e 0x1eb411c873f11ba) (w 0x22240df806f0c1e 0x9c23c828b117e 0x1eba0dfc1a70442 0xa8e0df81a708f2)) (q (w 0xa0c43f889b0a65 0x13e41a984990a1a 0x17f433b860d09f6 0xab40d783130c02) (w 0x1812300c7b114da 0x6bc1a9828911f2 0x8841a38763004e 0xdd447a487f834e))) (q (q (w 0x155420c88551137 0xc4c27d82a1092e 0x21fc30685fd0ce6 0x183c3d682390c02) (w 0x6a43f6839d0762 0xd1444483470ec6 0x20c40df82a311ba 0x29b41108027034e)) (q (w 0x20c411083451112 0x131a013c479034e 0x7e413d41a789b6 0x6fe27285308353) (w 0x8862bb83950ae9 0x22435c42a38ac2 0x1dc362460180f6 0x22da307c6010e3e))))))) (q (q (q (q (q (q (w 0x3fc21946738112 0x1c7c0a287029063 0x514387487f8eea 0xf3a444c7810e56) (w 0xd941e948bf87d2 0x149a46ec7a10f9a 0x23ec2c448df8516 0x34004864e91f3)) (q (w 0x34004873691f7 0x343124a0d801e 0x161a536c00f0012 0x12842654a6f8ad2) (w 0x29d625084c694e3 0x1e8253bc51b0a09 0x1b5a53cc3eb07e2 0x1ba253dc71308ae))) (q (q (w 0xf3a53ec7bf08ae 0x145c2994a7f8c62 0x2a0e20b89209503 0x11941b1896b0c95) (w 0x25ae2b085868c97 0x1da2542c3650ec1 0xe7c30b4a878932 0x147c2c343a5874a)) (q (w 0xe8c28387288a3f 0x1ec13e83cf045e 0x5600a80369513 0x94c00a85a503d1) (w 0x189200ac0a3014a 0x124201bc08f0126 0x133c29340a387d2 0x22c2129c28b014b)))) (q (q (q (w 0x13a426384c5070e 0xa5414b8a6c8b4b 0x2a3601f81349517 0x268e16580bf1345) (w 0x14ca2e8c5d10b25 0x26c4544453389b6 0x196c328887d0c62 0xa0c30781c90922)) (q (w 0xfcc38f802707ca 0x147445983f90d72 0x1bdc0e0859e9363 0xf944d8872308e6) (w 0x7061fc86b9004e 0x26c62b383370b0d 0x2502544c4e50a71 0x269c2ba4a8f804e))) (q (q (w 0x29b427389e5071e 0x2a4628b8586934f 0x269e27289e1134d 0x13da549c3a308d1) (w 0xe243fd4a958472 0x18cc3f24a97872a 0x2a6e03082469533 0x2a6c0f8838b13a9)) (q (w 0x189254ec4a1057e 0xc740308a9d06f6 0x257420c8624863b 0x18418e855506f6) (w 0xc761b984a109fe 0x271c20c83b50c49 0x217e42f827e89ff 0x13fc4e3c57f0a9d))))) (q (q (q (q (w 0x14141b9837706f6 0x2ca18ec4a1063a 0xa0413d860f0506 0x18041f583d089ff) (w 0x2752300c0b30d72 0x18041118a6d133e 0x14c27f85e90c6a 0x99c38f836311b6)) (q (w 0xc74285822f132e 0x21d41c6838b070e 0x26cc0fc837706e6 0x10644e340538942) (w 0x180617c86d889ff 0x28dc06688758272 0x1c6447882c10aaa 0x99c2b28a6d0412))) (q (q (w 0x201c250850b132e 0x26cc029862509fe 0xe241bb837b071a 0x1284397831d132e) (w 0x267c53640538546 0x89c0028245115a 0x14c3fd84a10996 0x154415d8246848b)) (q (w 0x99c53682bb8aca 0x1fec25084cb044e 0xaea18ec24500a6 0xaee12284a103ea) (w 0x22b21bdc6a10c49 0x132c1bd8007057e 0x265c1ce892a86f7 0x105c43083fb063a)))) (q (q (q (w 0xdec2aa84190e46 0xaec5368243048a 0x1fec25084cb044e 0x70429b437b80a6) (w 0x1a141f8852a89ff 0x1ae4146827b0ffa 0xe64312846f0166 0x13fc395837b0722)) (q (w 0xaec536826104ca 0x13341178245063a 0x1284265822703f2 0x21d2122c0530ff6) (w 0x1c6426588ad005e 0x15942a882b905b6 0x1cbc50e8a6d0732 0x132c11382a30a36))) (q (q (w 0x91428280530ff6 0x17c0c040538942 0x606175844680bf 0x1aba122c3af07bd) (w 0x1bd215dc499102e 0x1b9a175c44f08a2 0x364163431d88ae 0x15521bdc2dd0a96)) (q (w 0xc743d944ff87f6 0xe64059431d85d6 0x1a861c584408a97 0x15ea3fec0530e59) (w 0x218622088178716 0x21d61a183470e35 0x24ae0de81c90d71 0x271e3b683e90ec1)))))) (q (q (q (q (q (w 0x1d8254ec0e30279 0x11cc37e4a9f8112 0x187c03e85969543 0xca40e1885c9547) (w 0x2a9622f8a9c90bb 0x2a9e083810d0e65 0x2aa61ca83990279 0x2a9a01bc095006d)) (q (w 0x120c4ac4aa7821e 0x1a9600786a492b3 0x20c2555c3f3037d 0x11fc5114831890e) (w 0x20ce24188329447 0x28aa4ecc48713b1 0x121c4ff4a2b871e 0x2ab623e882493ff))) (q (q (w 0x2182533c1dd14cd 0xd64207486188b2 0x27e61ab89f8881f 0x2252358c4810d61) (w 0x75c12c489588fe 0x121e243874a84b3 0x25ba3a5c47713e9 0x11fc513496f88f2)) (q (w 0x27d622c89fa88ff 0x28a45fc47b117d 0x11ec35340a388f6 0x25fe240897e8d4f) (w 0xf42513c3290fe5 0x11e41b283eb00f6 0x205612e881488f3 0x1fb2557c4990971)))) (q (q (q (w 0x21642474ab1875e 0x2ad61b284ba9567 0x22522bac5610ae9 0x22561ef8363073a) (w 0x141454dca9b0a05 0x1841308246956f 0x135a4cbc88f132e 0x26444d4ab9934a)) (q (w 0x3400786829577 0xecc3f64abd8012 0x129c2a68470957f 0x2b0e1d184fa9583) (w 0x27b2562c4050a7d 0x3c0f24ac78ad2 0x77a564c009001a 0x17343034acb801e))) (q (q (w 0x2b361ce84688c0f 0x165a567c4130c29 0x256a568c1430282 0x19c0c4495b876a) (w 0x6264fe861e80cf 0x15ea4fec5690a3d 0x1b62569c391071e 0xa3435c4ad5822e)) (q (w 0x2b661ce847095af 0x1ca256dc3650e3d 0xf4a029c72d00a6 0x23fa56ec8250c6a) (w 0x1a2256fc429023e 0x2b86007800d0012 0x2b8e007800903c1 0x2b963ce82010ec1))))) (q (q (q (q (w 0x1362573c1450e0d 0x55c573497392e6 0x3fc07786e695cf 0x1d7411c876a95d3) (w 0x5340ab86f695d7 0x1b7c078876295db 0x243164ae995d2 0x23ea577c00d001e)) (q (w 0x80441348fb801e 0x1df438d80ef00ee 0x1622578c6e10d82 0x8043e84a6594ca) (w 0xfdc29c4af38ee2 0x2bde209892095eb 0xe561c583950fbd 0x2be61c3838f0fbd))) (q (q (w 0x201605180891009 0xf4a37dc4890df5 0x229257dc3650112 0x2bf613f827b0092) (w 0x29da57fc7e10a4d 0xa2c1a94a778486 0x14d61fb85349603 0x2f4581c2ab05d1)) (q (w 0x85c16a81e8960b 0x29ac3d34b07895e 0x1dac10087ca94d7 0xa6a584c27f1076) (w 0x2c2e05a80b10452 0x1eca586c36507a1 0x682587c6e70606 0x1c82588c15700ee)))) (q (q (q (w 0x9c2d14b1380ee 0x9fc024823e962b 0x641024b1784f6 0x293258cc27b04fa) (w 0xa2c1a98327064a 0x2c6e0b38854949b 0x2c6258ec06f0489 0xf822eac5930baa)) (q (w 0x24c3434b1980de 0x280e0378a028d0f 0x28da58fc67709ed 0xebc4a14a378762) (w 0x23c1d883de9287 0x2c8e0a9858a9643 0x1552519ca330b11 0x3ec2c54b258836))) (q (q (w 0x2ca626f8a80964f 0x187a595c51d1165 0x9c3f94b2d88a6 0x157a598c329165f) (w 0x9c3554b338846 0x2cde18a8867166b 0x273259cc1450629 0x9c2c449cd8aae)) (q (w 0xcb619685929677 0x12e259ec2370b15 0x2c1449e4b3f89b2 0x2c162c485f70556) (w 0xba25a0c4e10af5 0x2c8a5a1c281033a 0x2d162c98b23829e 0x21e2593c0f5164d))))))))) (q (q (q (q (q (q (q (q (w 0x8c411b81ff03f6 0x23e611c88f8968f 0xa2c2668a810f5d 0x7c13f84bb0506) (w 0x8c40f48595002e 0xc4c17487ad046e 0xa8c3d882ad11f2 0x17dc33282f105de)) (q (w 0x1ab4582886710fa 0x1ea43c486ab0b12 0x1d8c10080270e7e 0x1c82582c7771102) (w 0x117c3734b49837a 0x150459985449697 0x173c34c849b1667 0xbbc5a6c5930b32))) (q (q (w 0xc4c1188b4f85e2 0x1aac433869116a3 0xa8c3d882ad11f2 0x1d8c3bb873f0f52) (w 0x2c14440856b004e 0x15cc22f8604960b 0x201c24b84b9099a 0x1816100856108e6)) (q (w 0x157c535842510c5 0x5c2ca80c10a86 0x9fc34c8237061a 0xd2c0f4859904f6) (w 0xab417482f1069a 0x17dc33286050f62 0x1624356869110fa 0x1ea43c482010d56)))) (q (q (q (w 0xc9419380270e7e 0x157e2b583290e0a 0x2a540e38ab30cf1 0x112c22f87ad0dce) (w 0x201c2b984970942 0x25ac286847309c2 0x18163d580270ac2 0xc9c1a588e7169d)) (q (w 0x11cc3d34679855a 0x564535486382b6 0x8e449f88630b2a 0x173c34c8b330936) (w 0x7ec0f485930b32 0x1a4443e867903fe 0x1ec415686ab0b12 0x1ea43c4855f0c0a))) (q (q (w 0xc9c19180270e7e 0x15ac1948705064a 0x1d8c3bb8b051102 0x19e649788fc8abf) (w 0x7a424d855b0a81 0x1f42ca48638cbe 0x8c413d48e78106 0x2ace06c82c294d7)) (q (w 0x95c12e84d70a4d 0x2c1628b853689af 0x26ca5a7cae90e41 0x236c3f64b538942) (w 0x984136850696ab 0x2d661fc8a8896af 0x1d025adc2390625 0x28025aec297052a))))) (q (q (q (q (w 0x280618b83130186 0x15125afc06d0169 0x22e42e94b618932 0x2d96084885496c7) (w 0x2b1a5b3c3010a25 0x1fca5b4c74104d2 0x15942c38b6b8646 0x129454d88e296db)) (q (w 0x7d4459828316da 0x2daa54dc517004e 0xf942cf4b6d804e 0x1d04115884b16df) (w 0x7e41764b71804e 0x21f4074827f16e7 0x1c8403b8589116e 0x27b43638549068e))) (q (q (w 0x984134829511c6 0x157c013828316e2 0x27b654d85171166 0x1841238263158d) (w 0x27b425288e30a06 0x267a4f6c5171536 0xfe447e4a9b8942 0x2dd628b829916e3)) (q (w 0x7d45ba8b6f1609 0x22ca5bac02703e6 0x212a4cbc517132e 0x2da426f8223125e) (w 0x27b45ba88b3132e 0xfb459649978a2e 0x1944420848f149a 0xa2c2d1860d13db)))) (q (q (q (w 0x1e244cb8a4d8f5e 0x9c3bb873f0f52 0x112c1cd49978f66 0x264c274804307ca) (w 0x15943a0859f091e 0x10e2d186510b0e 0x1dc596c3470e41 0x8b429680b696d3)) (q (w 0x1b1c14b81d1007a 0x1bc0fc804316d2 0x20ec13d87050646 0x21f411c8a270fe6) (w 0x10e2af87770b12 0x14b6142834b1401 0x1ea43a082130086 0x168411c855f05c2))) (q (q (w 0x10e29e87770b12 0xa5441d8b690d8d 0x157c28e88b30506 0x2da63bb858910fa) (w 0x10e2af899f0085 0xc044c1c9830a29 0x267e3f98327064a 0x267c5bac2831165)) (q (w 0x2a5427d850d077e 0x2da402187b10932 0x1cfc3d48521161e 0x19d43d582390f66) (w 0x10e3bb80270d56 0x10c3d7828b13d9 0x1e2425185a30c1a 0x1ecc013873f0f52)))))) (q (q (q (q (q (w 0x1452021c7ad0eee 0x2a5427d899f877e 0xc042ea49ed8cea 0x21f4587c327064a) (w 0x1cfc3d485890fe6 0x1ecc013855f05c2 0x2da625887770472 0x137c104892f0a71)) (q (w 0x13741fc853896ef 0xa0c14486c716f3 0x10e02187ad16d2 0x29325b4c39d07b9) (w 0x1e243d989970086 0x9c3bb873f0f52 0x216c22585d28087 0x265e28b896b0646))) (q (q (w 0x18412382611655 0x265c25288e30a06 0x265e28b8b750a2e 0x9ec1df81fd1305) (w 0x19d44378a9509f6 0x1ec424c86ab0d5e 0x1fcc19383250546 0x8e4290873f0f52)) (q (w 0x1a0428a4a4d8eee 0x2a5427d8599077e 0x1aac47c8675054e 0x1ea45b187b10932) (w 0x1ddc11c85210e7e 0x293414282870506 0x12644f686aa96c7 0x166415186810f62)))) (q (q (q (w 0xa1c1428b63064a 0x265c3d68239149a 0x1ddc39f87a90f56 0x2b4c42549978a42) (w 0x265c526c4db13db 0x14745bb874096c7 0x27843f982830a66 0x264a5bac55f09b6)) (q (w 0x253426287410a3a 0xca43828605094e 0x27845b18b750646 0x1ddc4cb84b109b6) (w 0x2db24a6c55f004e 0x10c4a687af0516 0x15ec225880a932f 0x2adc2868527099a))) (q (q (w 0xa8c25285a30d0a 0x152c2bd4b63804e 0x112c13e86c700de 0x99443783e507e2) (w 0x167c405822f04c2 0x25ac25285050d5e 0xa2c0138b630a36 0x13222a5c94d0f5e)) (q (w 0x15ec3a082090712 0x2d8e2af84e113c2 0xa2c42d844b0af5 0x2b342834b6d89c2) (w 0x191c13d822f061a 0x196c32881f910fa 0x112c1c4848f0992 0x1c1423987a70af6))))) (q (q (q (q (w 0x146c2708b6d0652 0x1ddc4cb854b16c6 0x25343d7828b004e 0xa2c5b5454b8086) (w 0xac434c8b328c8f 0x12c12c8599132f 0x13ec41d827b042e 0x1abc33a869110de)) (q (w 0x1e243d884990d56 0x2b3611c873f0f52 0x2b342b08473100d 0xc9c19483250e0a) (w 0x15ac3d584a30fe6 0x201e3d687af0516 0x147a566c28b0fe5 0xe242bd451f8ace))) (q (q (w 0x129c27084c516c7 0x2b3419487050c0a 0x152c32388070962 0x1ddc021894d0f5e) (w 0x117c2bd4043804e 0x13ea302c4e10a97 0x191e24c86ab0cea 0x157c02181bd1659)) (q (w 0x22dc00e8b228087 0x171404482810342 0x201e357886f104a 0x29224a6c0891065) (w 0xafc4e44b2d91ce 0x280e50184f89393 0x17fe11c85ff1075 0x1bf25b5c3930269)))) (q (q (q (w 0x1acc15b4b6d85ea 0x1ace1b184c8856f 0x29225bac4df15e9 0x139c3b64b778b2a) (w 0xd6421b4b7b9496 0x30c15b4b7d86aa 0x178c2c442b783b6 0x181e30383328bc7)) (q (w 0x164a5bfc36511a9 0x9a42994b8185de 0xfa4368426f84de 0xf4253cca790d8a) (w 0x203445b8635085a 0x20c5234b83904a 0x139c14b8538970b 0x2a7c38c4b8787ee))) (q (q (w 0x232416986de953f 0x2ba407986d885a7 0x2240d140f38852 0x2b8e0068ae29713) (w 0x2e2e326842b08cd 0x21ea40ec81d0a55 0x88c4ea487b8402 0xef40418aa28447)) (q (w 0x11a452d840b0842 0x202c449881f08ce 0x51c355859f0b12 0xa5414b86a49547) (w 0x20945c58966971b 0xd9415d4b8b9016 0xbd435f4b8f8402 0xd4c1448b918daa))))))) (q (q (q (q (q (q (w 0x2e563a985c29727 0x25125cbc4e90a71 0x195c29249458516 0x288405145258146) (w 0x162c33d465787d2 0x1194062858a9733 0x21c04083c908d2 0x2e760ab8b8a9737)) (q (w 0x217e100885f1619 0x178a5cfc5c51559 0x178e5cf81a1061a 0x15c625784ab0ae1) (w 0xc5a5d0c30d04f9 0x1844301835304ea 0x2e8e17a87188c07 0x3fc3b24ba58e5e))) (q (q (w 0xa545af4ba78f4e 0x224c1de846896bf 0x2c6a5d4c6ab0b3e 0xc8c4cc4b1b82d6) (w 0x2d7e1fb8b5e9333 0x4ca5d5c1570eb9 0x232c3eb4bad81c6 0x178e0de85e2975f)) (q (w 0xa2c3e2879116ed 0x2ec626f853896ef 0x25aa5d9c5b10209 0x4da5dac51b0682) (w 0xc344034bb781c6 0x178c2e28a450342 0xc9404481bd155a 0x201e14b8b748bc7)))) (q (q (q (w 0x24f25bac0690161 0x163c2d54bb9855a 0x16d40ae4bbb8116 0x28c3b6415d8b22) (w 0x70c0e486b6977b 0x2f0624b84bc977f 0x119a5e1c1090c49 0x2ad2200c4690802)) (q (w 0xd9425e4ab58402 0x2f1e0248594978b 0x1c4a5e4c3350e81 0xbd43d24b6d96da) (w 0x2af25e6c7611797 0x28325e7ca4b05ea 0x19625e8c341067e 0x2f4e0068009001e))) (q (q (w 0x15125eac1c30e05 0x289a5ebc2ad080a 0x8943514a278386 0x5640ad85948d47) (w 0x2f6e1f3861697b3 0x11aa4abc23912ad 0x2b8a5eec155074e 0x8045574ae384c2)) (q (w 0x1ca458886ce97bf 0x17cc52d4be18efe 0x6cc0dd86b68be7 0x2b5e56b872a97c7) (w 0x2f963ba883b0f3d 0x2f9e3c082390fa5 0x29865f18a610d71 0x2f8e3ba80890e35))))) (q (q (q (q (w 0x249a439c8730f01 0x14344114be98366 0x2f843dc4823845e 0x2fae0e386f097c3) (w 0x2fb60de81c70db1 0x1ba4370894d0db1 0x11444054bef8dca 0x1b9422b87a497e3)) (q (w 0x1e044a687ba97e7 0x1b8422b878497eb 0x2fcc1f487f497ef 0x1b625fcc48f0922) (w 0x1ad25fdc1bb038a 0x2fee5fd86b9036e 0x23c2072c0e5032d 0x1a944464bfd875e))) (q (q (w 0x13ae275857497ff 0x2afa600c517156d 0xfa44064c0391b6 0x2fdc5f48a7a980b) (w 0x2fa650e844694f7 0x1dc36481570d81 0x792603c1a3033e 0x2fa2604c11b0246)) (q (w 0x28dc4354be986fa 0x28741c88961130e 0x28de4d9837d13e2 0x29fe32883eb14fd) (w 0x111a605c37d1309 0x245654c0d86fa 0x55c3cc4acb801a 0x68c0cf808917c6)))) (q (q (q (w 0x30461be8818981f 0x2382609c3e90dc9 0xcc10848e1899e 0x2076267881c8067) (w 0x30563c288f90fad 0x299260bc8e70be1 0xa3448d4c1984b2 0x1bc422887ae9237)) (q (w 0xf941f08a789837 0x1b842288776983b 0x2bc1c980b4983f 0x2b7e0888ade816b) (w 0x3ca583c1d7160d 0xcf45e840f385c2 0x2c362428b0c97a3 0x2f72610c4771469))) (q (q (w 0x121457d4bdd8906 0x2ae62558ab895f7 0x2d1a563c1f5158d 0x12b44c14b4783b6) (w 0x11f623e89bc9307 0x135a23dc47b1009 0x76c43c41e783ce 0x1226244867289af)) (q (w 0x17ca242c485171d 0x120456e45f388ee 0x20162408b9a8ce7 0x2a8a00ac1d90029) (w 0x1204549447788ee 0x120e2418b1090f3 0x17ca4dec29516b1 0x120420045f38366)))))) (q (q (q (q (q (w 0x6ce0d984768803 0x1c3223bc2610491 0x2b6c3934481829a 0x2f9c14686ce9527) (w 0x2df43c44aa38472 0x1dde227877695b7 0x1ad2509c0031425 0x2fa256ec45707e2)) (q (w 0x112c4bc4a37946e 0x175c000820492f3 0x60ed85c90bda 0x425484ad1529) (w 0xa0412b82cd042a 0x8e441d8957062e 0x170c433867510de 0x1c9a10ac1570b7e))) (q (q (w 0x95e395872f1002 0x1eba2e4c83d0e51 0x1e12400c7db089e 0x8544a6483d8eee) (w 0x46c4904b118112 0x8425c7c41716fb 0xa2c13d4b9b844a 0x308e0e386e097d3)) (q (w 0x2afa612c3470e4d 0x20746124c27811e 0x3096145848b037a 0x10fc1eec3f507b9) (w 0x30a604783b108e2 0x133c48d83030d69 0x246c18186ec9237 0x30ae2de81a29237)))) (q (q (q (w 0xa2c1f480891082 0x210403b8c2a985b 0x115c1458add0d6a 0x2d9608b8b6495bb) (w 0x1b62087c10f1785 0x115c5fb8a7d0b8e 0x30b43724bc39016 0x246c18186d91852)) (q (w 0x30a45f9491b81d2 0x115c36c8add185a 0x49c5e1891b01d2 0x3a40058343068e) (w 0x2b76227880a9237 0x194e23883fb0ca5 0x45c56ecadd0085 0x119a48dc3431236))) (q (q (w 0x55c41283fb0c9a 0xc7453e86d9088a 0x202c225845717ee 0x285650a852a9787) (w 0x2052502c08f1409 0x1fa418082fd095a 0x199412983ed0fce 0x1ab456686851082)) (q (w 0x114c267828b0b46 0xfc05847e79016 0x23c0e88069102b 0x17fa614c3e5101e) (w 0x227c3e5864d0c06 0x203c6148a0508ce 0x21022ffc77d07ca 0x1e72301c28b0b46))))) (q (q (q (q (w 0xfec30183e90bfe 0x112c2278043088a 0x1c9c3db81571016 0xa2c5e187e70efa) (w 0x17fe1a1891b068e 0xa2c239889f10b5 0x2f0e1f48602901f 0x10c22383710f3a)) (q (w 0x1f9c407844b089e 0x17fe1a1891b0bfe 0x1a404783f51029 0xfa440e87269237) (w 0x24ac37b891b0e3e 0x70c0de834717da 0x17fe2ff81af0516 0xc2d98b9d0209))) (q (q (w 0x20cc041807d10d2 0x168c41286510b8a 0x45c4454c298b8e 0x37c0e881329117) (w 0xd1c61487269857 0x1df43c6874905c2 0x10a614c7b70176 0x112c22787f11116)) (q (w 0x1f9c3168c29101e 0x18923f8c5ff0686 0xfc615480f868e 0x24ac37b888b8212) (w 0x6f4407834717da 0x17fe2ff87f10386 0x112c22784450085 0x20741f288148fe3)))) (q (q (q (w 0xfa449c879c9853 0x17fc3f3860307ca 0x35c3f8880a8c07 0x17fc3f3862d019e) (w 0x1c9a301c6030686 0xd1c5f6892b1852 0x180c0de81af0516 0x1462ff805700a2)) (q (w 0x11a4233842313f1 0x1bdc0b487228847 0x8dc11c84230c4a 0xfa41f6864d1466) (w 0x95c40e8825069a 0xd1c393871b0e4a 0xa2c09f8c2500a2 0x17fc30181bd0386))) (q (q (w 0x2ddc60c40518686 0xc5c16680bf064e 0x1d443e98be712ae 0x16242d087c50f22) (w 0x246a12bc78102ae 0x2dbc502442383a2 0x1e8404186d104ae 0x2fd42e388350906)) (q (w 0x171402287810f76 0x9d451945ff904a 0x1c3c0d08329144e 0x1cac2ff84731112) (w 0x1e0441285c5068e 0x17fe02887cd0686 0x95c277862f12b1 0x55c041807d1752)))))))) (q (q (q (q (q (q (q (w 0x1cac5fa85c7106a 0x1e043a887bb068e 0x209432685c50176 0x2d9420a87f084af) (w 0x202c22787f51002 0xd0c2ff865904ae 0x1caa12bc0510f9a 0x95c2ffc1bd068e)) (q (w 0x29ec36c405180a2 0x29f212bc0e9022e 0x45c36c8bf70fee 0x7440cb460381d2) (w 0x70c0de86f68c5f 0x1fde0de871e8feb 0x203a48dc1bd0e4d 0x6f4312480f837a))) (q (q (w 0x29ee3fa816713f3 0x2f1a5b2c0bf0b15 0x167a5b7c1e9002e 0x96457e4b7787e2) (w 0x108c37a80eb05fe 0x20cc04480830f4a 0x1e543ac872f0ff2 0x1143ed828b0f92)) (q (w 0x1efc3c28325064e 0x17145bb86d5068e 0x2b342c4887d104a 0xa2c3c28a270e26) (w 0x289c38984730fb6 0x1f443c287db0516 0x2bfa5bbc0510686 0x7a413d84d11196)))) (q (q (q (w 0x1f447382590cfe 0x1cbc0ab88331752 0x1f243ca8759068e 0x17142d186850176) (w 0xc9c2c4887d104a 0xa2c3c28acd064a 0x2bfe23987be8cff 0xa2c51387130cfe)) (q (w 0xd0c5bb86830f0a 0x19fe02887d10fb6 0x24f421082cb0311 0x534610880b1752) (w 0x20943268329144e 0x24f623987128313 0x25e42334b77828a 0x25e6412864d1016))) (q (q (w 0x1eca5e3c96701d2 0xc9415a4b8b9716 0x6f41a3872e97eb 0x151233fc0510cfe) (w 0x2d82612c1db03ba 0xd0c56e4b61880a 0x180e09086029853 0x1b82616c41f1241)) (q (w 0x2f8c1e94c2f8606 0x1dfc46787750746 0x30c61b188250c6a 0x55c619c8cf0e3d) (w 0x2c24bcc97912fe 0xfc0e8883300de 0x2f84394838700d2 0x30844bc870d0dde))))) (q (q (q (q (w 0x1fc422383fb1862 0x202c22584570c06 0x20942e2864d068e 0x111a4bcc34315ba) (w 0x115c02186031326 0x202c2e2844b089e 0x25e433f8517104a 0x33409c49798686)) (q (w 0x27ec1c6841f17de 0x180c3f88347088e 0x112c22784570086 0xd0c41285c51016) (w 0x18944a6873c93f7 0x180c5038737119e 0x113c22b83470086 0x20942e2880b0896))) (q (q (w 0x27ee4fd834312f2 0x30044718263158d 0xd0c5f7c4a517c3 0x238a618c67f13f6) (w 0x30a261ac1e503c2 0x27ec6188c35171e 0x20ea4bcc9790cfe 0x1e643dc82830112)) (q (w 0x29cc1b8884b0a72 0x111c1c383470e46 0x202c22584570c06 0x20942c485c510fa) (w 0x25e433f8add0ef2 0x98c60049798686 0x1614459426391c6 0x2b76458821093f7)))) (q (q (q (w 0x115c3f8847304ad 0xbb2614c44f0086 0x14e22b6c56d12da 0x15b4450496d94e6) (w 0x2b744b6828306a6 0x11cc2cf825707ca 0x10c1a38c2907f6 0x1a4c405844f08ae)) (q (w 0x2094356860d0b8a 0x25e41a1867f0b46 0x11140908c2884af 0x112c22780430826) (w 0xd0c412880b0b8a 0xe6a12bc97904ae 0xf6a020c4e90082 0x180c02144e987e6))) (q (q (w 0x15b622784570fe2 0x180e0e481c70d69 0xfdc0478a510e71 0x1cb4358871e8d6b) (w 0x1ac60de87230e4e 0x24ac3fa80690d6a 0x95c33f8347035e 0x203c1a18043089e)) (q (w 0xe2453146b584ae 0x113c35883f70e72 0x1fd45a4810901be 0x1ad41a38bed1256) (w 0x1ac612b81af0cfe 0x19fc358834317c1 0xe8c61946b1894a 0x1ca438d823909f6)))))) (q (q (q (q (q (w 0x1aac33a87231152 0x45c1a18be1037a 0xd1c5f6891b0d62 0x1ac625282570cfe) (w 0x1ad63fa816b14f5 0xd3c19383251831 0xa8449f88f902b2 0x128c3948b250472)) (q (w 0x251a3f8c71d0e46 0x2a2c21882b90aca 0x309c38f88b306ca 0x6f438d87f10a2e) (w 0x24ac021844f0ae2 0x1ab432185a30d3a 0x281215cc0451236 0xfec4bf47f187ee))) (q (q (w 0x1ca446789210e3e 0x29cc425480f8e46 0x45c0de880f108e 0x2fb433f89f90572) (w 0x11aa454c257068e 0xf6c001839d02b6 0x40c38f85b307ee 0x6f439187150e36)) (q (w 0xd541b1836b06ca 0x10c22784310866 0x37c06d83fb082e 0x22a405d82bf0212) (w 0x1ab435586431126 0x1fd448d812d0686 0xb841a38bed1256 0x22a635882570cfe)))) (q (q (q (w 0x45c0de884d101d 0x27e402f805d0572 0x95c35a8bed0cfe 0xbb45cd813280bb) (w 0x17406a80cf0192 0x1ac4454834717da 0x197202ec257035e 0x11cc3fa405f8386)) (q (w 0x95c02e83470193 0x95e1fb83e080bb 0xa2413e8be1175d 0x2ebc1ce88f68573) (w 0x2f841fb83df0fae 0x253403786d50f4a 0xd0c3c288350906 0x209435585c50cea))) (q (q (w 0x1cbc0de867f0f7e 0x1f7425287d1068e 0xfdc590465d80ba 0xae603b82b88d63) (w 0xb5415383ff0a85 0x121c45183bd0c3e 0x1d640788afb1706 0x1a4c31a87c90f2a)) (q (w 0x17145c480890d5a 0xa9c12c42d5904a 0x1e545d78c150502 0x1e142c4887d0f92) (w 0x1fcc0a7828517c2 0x1e9404485e30342 0x1e1415c86d50d62 0x16242e2887d0686))))) (q (q (q (q (w 0x1e543ac867f104a 0xd1c39781bd0f92 0x12943e88683008a 0xef632e805d0fba) (w 0x255c23582a109fd 0xf7c25187d7073a 0x1b543d283f70fe2 0x20d4241894d00de)) (q (w 0x16841a1878502ae 0x20942c485c50c9a 0xd1c39781bd0cfe 0x17434187bf077a) (w 0x6845d087f287ff 0x1fb436a806f0512 0x20942e283b10d62 0x142a241c58910fa))) (q (q (w 0x9cc1b283b51782 0x28043d9822f175e 0x3a410d828515ee 0x1e942f18b890fe6) (w 0x171433285a10906 0x1d6441286ad0b12 0x14f40de87c90f2a 0xef41ff83430f0a)) (q (w 0x1cbc3e8867f05c2 0xef602e8683068e 0x9f41ffc2830a69 0x1fb41ed806f0716) (w 0x191c54a839d0a1a 0x1f443eb8baf0932 0x2ff41fb87850fba 0x162443e84a50016)))) (q (q (q (w 0x10a241c6ab0cea 0x86c14282d5106e 0x6843f980e902a6 0x1e9404485e30912) (w 0x1e1415c86d50906 0x16242e2887d0686 0x1d6433f82e1104a 0x1cbc0de87c90f2a)) (q (w 0x12943e883bd068e 0xae632e805d0fba 0x1efc0ab81bd1715 0xae41a18785171e) (w 0x1741a3872f077a 0x120e5cf894c85ab 0x1bea27fc11b15ed 0x13fc3d9836516ee))) (q (q (w 0xe741d787a50112 0x15543c284710946 0xafc16a83430832 0x1cbc0de87d10572) (w 0xae61de805d068e 0x236447883810949 0x244216ac005075e 0xf821dec007083e)) (q (w 0x794487453580b6 0x150e1be8a19092a 0x13741bb81810991 0x3ce0798b4e8bc7) (w 0xe6c4588025041d 0x6b2012c4dd0992 0xbd43b6465d812e 0x1bee08c8a0a8d6b))))))) (q (q (q (q (q (q (w 0x27723f8c3770fbd 0x5d432c47f389b6 0xe1c220417182e2 0x203e1c088d882eb) (w 0x1ca241ac2390ddd 0x2136391871f12fe 0x228e013815708cd 0x1b945f981c51015)) (q (w 0x2f1a0e2c0270d8a 0x72436248a982ae 0x23de0e486c8919f 0x1c8a4a3c1c90d9d) (w 0x6f43944979837a 0x28660e386ee9417 0xfac03d8a7f0921 0x158c4a84a63804e))) (q (q (w 0x254632488788ac7 0x9c10085e70501 0x29ee451884c8bcf 0x103a53fc08d0d11) (w 0x25ea56ec42107ce 0xbd43b2497b804e 0x2d2612385069643 0x1eea31cc6390e51)) (q (w 0x1c325a7c79907d2 0x28d6013897f146a 0x1bec22281210ead 0x1aac4498a349707) (w 0x6040124a35804e 0x2e2e26e83770992 0x712417c379105d 0xddc5c5899507f2)))) (q (q (q (w 0x1f5c43486ee838b 0x9c412897f10b2 0x9c53e880a90d3 0x26541fc860310d2) (w 0xfec0e283771716 0xa0c5f241c59352 0x29cc0d688af00de 0xc1c0e58111132a)) (q (w 0x2e3e4a086e4915f 0x4fc4578b9b97e6 0x1624449887d08ce 0x162601387990d56) (w 0x9c3748a7d1281 0x21a44bf8a18915f 0x29fc3674869915e 0x4fc1f58379035a))) (q (q (w 0x224c42c84670922 0x9c355882512fe 0x2e7e59087be9283 0xde453f4bc19282) (w 0x119c09f8947035a 0x2e7c53fc02712fe 0xd1c35588931782 0x21a40e58111088e)) (q (w 0x128c5c183fb0b12 0x1bec1838475038a 0x70c0c441c5804e 0x1cec3cc87030f42) (w 0x626013879b0f0e 0x9c412885917f1 0x26041fd8a348b13 0x21722c4c1890b12))))) (q (q (q (q (w 0x1c1c3dd83e90516 0x162601381890b12 0x5341b187e50e1d 0x18d41fd88790882) (w 0x1aac4128a351126 0x28623f2c0270746 0x28d43f283fb1302 0x1c1e0e187068fcb)) (q (w 0x7140c485890fca 0xddc4ca8b9a8313 0x265450c4589804e 0x21643e980a306ee) (w 0xfec013882512fe 0x22ba2c4c5891352 0x7142c48377132a 0x1e843f387a48b13))) (q (q (w 0x23439e47e5804e 0x4444ca81ad06f2 0x6bc46781c70dca 0x224c233813f0fca) (w 0x1cf6013879d0d56 0x1aac4a0889314fd 0x72c0888447004e 0x71437d873d10d2)) (q (w 0x128c5c183fb0312 0x2c22c4c3070b12 0x1d1447b8193011a 0xe341bc859f10ae) (w 0xfa40e58111108e 0x1e643dd88af132a 0x1bec0e281890b12 0x3442aa4189804e)))) (q (q (q (w 0xde622281c58eae 0xde4074856d0ff1 0x128c53d83fb088a 0x167c40583e51716) (w 0x1aac41288930b8a 0x15b60138189060e 0xfec222811706f1 0x2e2c2518a7b0b13)) (q (w 0x24ac1838bed07f2 0x9c2b6874f0312 0x4ec08b87648adb 0x1b240e8803f05ea) (w 0x202c2cf8a7d07d6 0x24ba3f2c0270f7e 0x25e43f241818302 0x11d40c4856d0f32))) (q (q (w 0x45c25183788adb 0x29ec1fd84451352 0x2094449885917f2 0xde601383070d56) (w 0x1d3c01388a30c71 0x18e601389a907f6 0x224c53d858917d9 0x128c01383070d56)) (q (w 0x6241bc87f70c72 0x25e44e943798ada 0x15b41bc87990f76 0x4d20c4c0270312) (w 0x23aa1bcc0df0216 0x15b625089cf068e 0x26ec50889991385 0x4ea2c4c0270a2e)))))) (q (q (q (q (q (w 0x72c31cc111007e 0x21642c48bf914f2 0x624013859f104a 0x9c454474f88ea) (w 0x1c7c1f4872a8fcf 0x167c2c487e710af 0xbf42c94589804e 0x16243f2879890bb)) (q (w 0x16260c484750e9e 0x180a3a7c1231371 0x2b241148297027a 0x270c19f81950682) (w 0x145c4ae89bb1422 0xfc54e4195835e 0x2fb43fd82270d4a 0x146c2bf85511256))) (q (q (w 0x12842b683770996 0x2942114c1af136a 0xe1c301856d80d2 0x18544c088ff0356) (w 0x6bc21484450882 0x1f9608882d28c2b 0x141c1238059035a 0x11940c88341073a)) (q (w 0x6bc30a83fb1386 0x64601381c7060e 0x251435ac6b50fb5 0x6441fd850d0e7a) (w 0x1a1437d81c70c2a 0xd1c412864d0b46 0x162423a81950452 0x1fba0c8c0270312)))) (q (q (q (w 0x215c2d184cf0d0a 0x246c0de872f0e56 0x6541148191004e 0x6260c4858908ea) (w 0x239447b863912f1 0x174c2c481af0312 0x111c01788ac8313 0x64625083771366)) (q (w 0x65628b89c31375 0x24822c4ca8f0dc9 0x13ec1fd8497038a 0x8e42c483a312fe) (w 0x202c183845b1432 0x9c35586750896 0x2fb440541c5868e 0x9c225845b038a))) (q (q (w 0x116c45741c58312 0x7160c489bf038a 0x2e3a2c4c1c30e1d 0x112c4058beb0d4e) (w 0x7140c4845b004e 0x168e1f48bea838b 0x6260c484590389 0x71636682010d7d)) (q (w 0x1e601383eb00f1 0x185601389510341 0x18e614a82971419 0x11941e78add091d) (w 0x16f444986330ca2 0x1a9e01385bf0b86 0x111422383fb0c95 0xfa43e9464b804e))))) (q (q (q (q (w 0x9c1e983d10746 0x195e14586568df7 0x1db203cc1bb00f1 0x1b8239ec7cd0402) (w 0x1d742e9845d05e6 0x1e1417a875c90d3 0x1492457c1891153 0x8a43fd8781099a)) (q (w 0x2a5c1bb89910a1a 0x8a60c48775136a 0x642292c2f50f09 0x11642e94191952e) (w 0x62443488ae91cb 0x22be17a87da90d3 0x1da43b684cf0cad 0x206c41786f48caf))) (q (q (w 0x2de414b86a7041e 0x298c30a86d502a2 0x1f5c39783a30112 0x132417a87c90f7e) (w 0x14f4214834509ba 0x1f6a30acbcb06ee 0x1854353c2f513a6 0x185601388691796)) (q (w 0x2e2c40dc45b05a5 0x250653186bf07f2 0xe8c4a08bc30ed9 0x1d943b087710ed6) (w 0x14ea30ac0270c2a 0x1554350857f171a 0xf9422586d50a9e 0x167c4058a6307f6)))) (q (q (q (w 0x1efc3eb83a312fe 0x128c4e08bcd05ea 0x14ee01388690c2a 0x9c29d86a71799) (w 0x103c0a887188a77 0xf9c22983c310f2 0x167c40589211126 0x1dac4bf83fb0d56)) (q (w 0x1d943b087710ece 0x9c29e84290a76 0x28c0448812881f 0x1f6c579872f0516) (w 0x14ec17a86568a77 0x6540c88bcd068a 0x11d4434833d081e 0x6560de872e8323))) (q (q (w 0xbd4207c1bd0e31 0x21a41a2853b832a 0x9c49441918322 0x18565648bfe8a9f) (w 0x1720c8c2a30321 0x178e013874f0bc6 0x178c32bc45b185d 0x263461145e38f0a)) (q (w 0x194402e849106ee 0xfa43c2897b0e9e 0x178c3c08657004e 0x1dd43bf83a30f0a) (w 0x178e0c881890ef2 0x178e2f183430321 0x8a402e882f185d 0x1e142f1819108ea)))))))))) (w 0x6441a180270312 0x18991ca 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,3033037473240267884638032850695813261940629518),(18,8892371093803142529206),(19,95),(25,126457193234599),(27,932325396946477086),(32,8892303535410014134417),(33,14362820694),(40,74962256289190918019293278),(41,1040418382992457758),(46,9150620989088540336222),(47,702641815480746017),(51,47193029724323313617888399344361668618),(60,43435675607057),(81,193521630437408),(82,13577348635934797389872),(90,792721505079378060),(100,14698135585),(114,465519862336850895076083253388),(115,8523413693780991590534),(121,7896026205551489114135),(135,6752197464743073595422),(142,1058470171944542378),(174,1338782645162543749576811622776838),(184,8855279415932480438384),(186,118761685926097),(192,8523368657784852234423),(194,386577385977468426903657604591883330494490),(195,6715331001493094449206),(196,133605294268622),(202,136350046027809),(211,1121528813870399654),(212,166037463367722),(217,34760307072599182939512861),(223,136905372827856),(224,1085482420772519966),(226,1035927979517337616),(234,80273610948643),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,124804368777350),(243,111234457600773039487164461),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(251,194621209362531),(258,10847144912192706764806),(263,100066833784966),(264,126455112851590),(266,5821333838919515698717910599196686),(268,891425031574052344718624047174),(272,2040052),(273,8560329705972183736487),(287,10994736881380184383498),(290,1058466322915647630),(291,102266125508746),(292,128654404575370),(293,128655344099466),(297,1657391190910009447),(299,1085481322938507406),(300,255045873673483131460744527882),(303,128452353101016640017219596),(305,1085496717980704954),(311,1121528813870096557),(334,16107577488),(335,16711876713),(337,2040051),(345,11289668611578937106450),(346,11289920813158069854226),(347,282270278373146871828672757766),(348,9150620989089882619998),(349,4243233078744483151910),(353,837769598330101906),(354,1089971177462849682),(355,1089973376486105234),(361,16644489368),(362,73148683042801838890008711),(367,120410415939723),(373,136349643120727),(398,136353804386393),(406,960671695881713977011655163933),(432,1769969634775760962),(438,1468220762757849094),(439,1468229558850871302),(444,65289927079803932852248712),(445,134704335896755),(458,133606300934359),(466,247615514129579598823825883142),(468,12175256455500821782538),(469,12175328513094859710474),(470,12175328519691929477130),(476,8634062630277010899082),(478,8929206034605582499975),(481,9150404803113427607606),(486,67963555842068352477073370509482319890),(494,932356186828841102),(511,8892393620597304860721),(512,856689267492555756559959015430),(518,916177787583101432530488442964),(519,100066161770529),(520,12470512453668838203410),(529,932331444797317259),(531,1094503917571096746),(540,118211392749710),(567,127008760782983),(571,128654740119690),(572,1504258906229694481),(573,508950190749900822),(574,360305564456271894),(575,12618090910408166268998),(576,8633778846318163615771),(577,409871000759697439),(578,4243233078744013463607),(579,8296213655892576140887563882840074),(580,43432857034774),(586,972895730300936330),(589,194620672491619),(590,194621209395299),(591,10551929453568162258970),(593,15705358563),(594,16242229475),(595,16242262243),(603,1612416766616289350),(609,124807925784691),(618,113652309244507547402813528),(619,2028404386284037923462673126735878),(620,1621361844068098088),(628,132505044336838),(629,16712097961),(639,1094495120404177043),(644,1062978719843696715),(649,269902968788123804504984715298),(650,1639371844329504812),(655,9187559541273404022956),(658,136351924568119),(662,777460802746692386378156949544),(665,1121528814205984944),(666,936862535571259531),(669,136351656951841),(673,8523368657784717525126),(677,16712007833),(679,6107578394),(686,1675403390463148084),(687,117660227911766),(689,9187573055923462799541),(694,62871485144764315260272779),(696,206716307021912),(698,16712098024),(700,136904768684149),(708,131951865233441),(709,14351864145614343323654),(710,936862532081139847),(711,14499438098204019736582),(712,14647012050793696149510),(713,14315123789751604543522),(714,14942159955973048975366),(715,15089733908562725388294),(716,15089887040847405711394),(717,3449143),(718,3481969),(719,6308888608),(720,3547451),(721,1080947478889095201),(722,132506655146153),(724,3186959),(727,12212194965348715659298),(732,3416349),(733,3514653),(734,3383583),(738,3514655),(739,3468397745861227175958),(740,91282533294887394091450382),(741,14647165183078376472610),(742,14794739135668052885538),(743,3187043),(744,12064621012759039246370),(745,16712098008),(746,50180425894264476946820392258879422498),(748,11031603344631304355874),(751,1787984033285242946),(752,963870386017198219),(755,56628540162062),(757,4169432579003291844622),(758,282280554095039643588122443794),(761,409871548636438542),(762,1292563332980850710),(763,3547447),(764,297135834566464203038352752664),(766,3383611),(767,131953677172769),(768,711652312128872478),(769,10201727009),(770,16711999641),(771,247606446115881701997610811420),(773,80273610948675),(775,113260302041103),(777,3547457),(778,1121529909959033000),(779,247615514129579597171806781446),(780,3318087),(781,3318091),(782,1824012830304206914),(783,1837523629186318402),(784,80273610948709),(786,711649014735487006),(787,252563344687434976083396608006),(788,3187019),(790,1035908187906162790),(791,56825306493165181198278796),(792,3383631),(793,3481935),(794,3514703),(796,8892168412026620747834),(798,12507189738243388162054),(799,3383639),(801,3449175),(802,3514711),(803,4243233078744483184682),(804,2842911),(805,65289927034731647728173070),(806,3514715),(807,1089951383434608754),(809,542278793642907660631004151830),(812,1080944184179867760),(814,7637672709877644050571),(817,136350045290521),(818,3449191),(819,3481959),(825,409871001766641678),(826,3416427),(827,3481963),(828,132506990731430),(831,9150666050926625734750),(833,1116972981198831736),(835,1040445877024596103),(836,1053922586415644778),(837,2213875027614258954266),(838,98416425255046),(839,3383667),(840,3416435),(841,3449203),(845,396364600662482975),(847,1040449725315760270),(848,128107601912018),(849,15436406921),(850,98968060395688),(852,1035947773277192231),(854,3440734),(855,3473502),(856,1085487920612253835),(857,127558852329543),(858,136355549462640),(862,86441553801710807428620317),(878,684627416971264024),(893,100954161428869262558674958),(899,119857237147681),(907,8634116677871190278351),(921,819735405792378934),(923,837749804301860922),(924,1053962173532463302),(926,1080990366620844071),(928,963869287847886934),(930,981864992377716826),(931,1012661248707141040212998701062),(933,2332729671694265731375852889063456),(937,1914091971287842864),(939,8966135548799832473746),(941,119861130453143),(955,963872582959571002),(1007,1094495120471548102),(1008,1639370194860736556),(1009,1504246261309063238),(1010,1117010917302984855),(1011,968323951623405599),(1012,196819561537571),(1013,113813010628689),(1014,13893189774),(1015,202317723664464),(1016,1094501717742649559),(1017,1121528813870399705),(1018,10604478497),(1019,113260301500449),(1020,86447346669393529881427990),(1021,1094503917638443206),(1022,1058472916629209118),(1023,193519952723999),(1024,1117024663345430617),(1025,3246987262537337356310),(1026,963221926005094775715224895503),(1027,1085494517682217105),(1028,972895730972352647),(1029,6308954144),(1030,51682952740896),(1031,8671010166567827783815),(1032,1080950781651853342),(1034,7674566194725924225164),(1035,16711876807),(1036,119310904770702),(1037,136354006229174),(1038,4464621029226762076208),(1039,3547423),(1040,1360143716006101034),(1041,8744526868602383892494),(1042,3506270),(1043,28411527819529241829228558),(1044,1080949679992578107),(1045,114363101986887),(1046,12987016786332369494033),(1047,14429659271),(1048,12617969311018801094687),(1049,10551947470165694996494),(1050,1053925879648182296),(1051,120410952876179),(1052,1094498968963571890),(1053,1360145915297792014),(1054,1117010367815032890),(1055,13577348635933522133040),(1056,124523824041331083014701088),(1057,1094477525801844870),(1058,8043712770668483002454),(1059,14430118038),(1060,1094498968963571893),(1061,132506923630800),(1062,8634058124475138457630),(1063,136904768675993),(1064,136905506832562),(1065,136905574195416),(1066,963850593868234838),(1067,1080977170870444062),(1068,3514721),(1069,423386747511373856),(1070,14315218391732058390562),(1071,255044061059643080644877484046),(1072,16711868626),(1073,549957784193497929607120731413282958934050),(1074,2842939),(1075,3416379),(1077,1040449725382910154),(1078,9187568547373012902034),(1079,3481903),(1080,270242368471695374),(1081,1080966174814453809),(1082,12281397278),(1083,2810143),(1085,463922442357047310),(1086,3547439),(1087,7600896314770914394139),(1088,136353804632150),(1089,1117010367546597430),(1090,3247018814125625311254),(1091,1747451636638908482),(1092,8855274911783164182555),(1093,824245053740441745),(1094,136905506963634),(1095,1094504467595583658),(1096,2892111),(1097,3416411),(1098,4219253764885110406635521900691482),(1099,136905507012824),(1100,2744607),(1101,132505043845255),(1102,7674777888648294695046),(1103,1035930179346415677),(1104,1089973374874959933),(1105,1558295504352665631),(1106,16616688737389691836617105506075492358),(1107,8633787858466026315806),(1108,136351925583930),(1109,73450582456316567458594962),(1110,1040455772025569414),(1111,136355548889143),(1112,132505111175335),(1113,16175169712),(1114,8486340030308973068315),(1115,423355959239426062),(1116,16175014064),(1117,6494024117452704669832),(1118,113812742193233),(1119,1504264403250921486),(1120,2028404384168011861222355525255174),(1121,264949393987766173110248816646),(1122,1360145915297710094),(1123,136355146186807),(1124,16644243511),(1125,1116994970223206443),(1126,71032730763035317487394954),(1127,113259361976353),(1128,1878064824006098994),(1129,1878064273109434418),(1130,1612345298024710199),(1131,129207784136843),(1132,1058466322848465038),(1133,129207784038539),(1134,6774919088359350094984720541106190),(1135,202317723697256),(1136,1657391190909968401),(1137,132506923581610),(1138,16712098007),(1139,14942159955973921456143),(1140,7969714102104837243027),(1141,1040455773166420102),(1142,13651108582383788974135),(1143,968389381894381715),(1144,1058470170803519626),(1145,11585073225236054728730),(1146,132505044304014),(1147,119856431841313),(1148,481936841202163762),(1149,1089970077414260850),(1150,132506990731472),(1151,48060409819999336426815512),(1152,1657439569421631536),(1153,1058466323049865370),(1154,16107307057),(1155,127007553347726),(1156,118761685901462),(1157,1094495120404332698),(1158,118211594215559),(1159,1040455773166624934),(1160,968389382498336903),(1161,136903694622889),(1162,1058466323049431179),(1163,1914089222441615402),(1164,233649442471950),(1165,126454441230369),(1166,1094495120471548054),(1167,1058466322915647686),(1168,14430126230),(1169,819734300642762767),(1170,10551929440923711389721),(1171,86441664356061815668711446),(1173,10604380193),(1174,247615514018881117781284241414),(1175,15503859878),(1176,7505387856700126030729720984199195),(1177,1121528813870252208),(1178,1040449725517127830),(1179,7674777888648898789520),(1180,114363102093451),(1181,126455716831366),(1182,136354139668508),(1183,423370803921633306),(1185,1058466322915647623),(1186,202317723697231),(1187,128652524994593),(1188,13208413754460270772294),(1189,136904701575337),(1190,10551947481162623221791),(1191,1040455772629557383),(1193,936862535235461255),(1194,136905506963666),(1195,11585037213481465954335),(1196,1558295503815794719),(1197,1058466323049701515),(1199,12322934004626561294410),(1200,1040450275608510671),(1201,1121528814205984976),(1202,299615947582513081169580752914),(1203,423355959239458838),(1204,136905506881717),(1205,136905507045564),(1206,1085485721656361110),(1207,1540278906819895321),(1208,91819019985034),(1209,297139463225707137219013656616),(1210,1085496717980942542),(1211,114363101405199),(1212,119857371365409),(1214,901329760518984575619112189995),(1215,58829979664463),(1216,972895731106177177),(1217,33853944681719847509622818),(1218,1089990971088363718),(1219,1089998118048170199),(1220,132506655146182),(1221,132506655146199),(1222,972895730301067417),(1223,127008090284182),(1225,16175169735),(1227,1010270902122921203043815292947),(1229,127558852731046),(1230,133605830860978),(1231,1639371844329496620),(1232,14905514202091300945954),(1233,168229171781655),(1234,13318999609771288756258),(1235,1121528809910419486),(1237,1085494518219423927),(1238,8966104026352293486731),(1239,8560081976655523029137),(1240,136905036882101),(1241,15503999142),(1243,1040450275608019079),(1245,132506923491538),(1246,136905372311697),(1247,16175161561),(1248,133605830910133),(1250,63475173277808086433841299),(1251,1080977172481056822),(1252,1094498968963309715),(1253,118761684885527),(1254,1666466566462398514),(1255,1040450275608092807),(1256,13651113095329265180691),(1258,1044962122311057576),(1259,16712106073),(1260,12618090908207934595091),(1261,136904701657295),(1262,127558852821209),(1263,136905372786904),(1264,16712007861),(1265,522480785271013458),(1266,136905372663977),(1267,7969754636150751019153),(1268,8892393620597372199057),(1269,53199119357155448965939336),(1270,136905372819688),(1271,16712007797),(1272,1044962122311327951),(1273,119310971953354),(1274,1121529362753708239),(1275,120410348306460),(1276,711649014735487009),(1277,16174784688),(1278,74962330121231250302075052),(1279,10551929453568162258958),(1280,6368958896100940945218756199923752),(1281,109415461452963107158966287),(1282,1058460275534078091),(1283,1094493471136735379),(1284,132505581248714),(1285,128653464518689),(1286,837768498281513018),(1287,851282596369686674),(1288,16175161520),(1289,1338782651207984607975840436797446),(1290,34155991750267354625736736),(1291,9187564043226314367183),(1292,128653061865505),(1293,1044962120431968425),(1294,127008761389254),(1295,100067437764751),(1296,1589832797848731696),(1297,12618090910408166268950),(1298,5903674262249538740366),(1299,51681006321693),(1300,1094495120471548111),(1301,132505782657231),(1302,16711876789),(1303,136905574121681),(1304,133606502006965),(1305,423371354281426970),(1307,1089998118585032911),(1308,972895730904776839),(1309,2150183023526277184971203076702218),(1310,8634058125027579117706),(1311,1040449725315334286),(1312,968387729405624455),(1313,123615100291544634567647238),(1314,1747451634491203618),(1315,122407096840658888262115334),(1316,1819509228529131554),(1317,819754099772031030),(1318,136905372819687),(1319,262466865186225991416331493382),(1320,7674741838959682371724),(1321,7637771781922016583734),(1322,601707171482019217629267410998),(1323,6715330993793694048310),(1324,62871780391747587306209334),(1325,10551947455322220896270),(1326,986401573326790715),(1327,819735405792378905),(1328,86871888756769),(1329,43435675615249),(1330,51680268075046),(1331,29922832695026112912244742),(1332,968388282986668167),(1333,1360119526280503334),(1334,810742502202261534),(1335,1117025764334076084),(1336,1094503917571063974),(1337,15638126742),(1338,1094503917638443174),(1339,129207784399021),(1340,131955220938833),(1342,1117012564556595289),(1344,132506923630768),(1345,133605092409491),(1346,7600878270131204579382),(1347,8486321992267675230262),(1348,136905372598448),(1349,8892141388778314014750),(1350,7969714099905612644497),(1352,134156593750204),(1353,8486430102296889712670),(1354,1630362445917470779),(1355,133606435250393),(1356,1914091969341636678),(1357,1094503917570941109),(1358,7969808679346547925128),(1359,927841589400092687),(1360,120408737497116),(1361,72544183090852946040463403),(1362,9187293788211378331784),(1363,716156463526002742),(1364,128103843307668),(1365,136905372827855),(1366,3506207),(1367,13208386729564038815782),(1368,129207314800782),(1369,950361788171845811),(1370,13208337187767973437495),(1371,1062978719843827884),(1372,36271648864090106494255138),(1373,132505043984519),(1374,1116991675178483832),(1375,129206508961931),(1376,8634098664021563957402),(1377,13355924648408021327914),(1378,13651113095330339184727),(1379,1117025764669620397),(1380,124806650757288),(1381,98967590600871),(1382,62128715694112),(1383,1094495120471548039),(1384,123615100178952994481725446),(1385,2040017),(1386,7932924197298468274200),(1387,1080950781651591198),(1388,120410617364555),(1389,1540348726613663766),(1391,968361341193633816),(1392,1053941280395296874),(1393,98967926169768),(1394,1035941176207327271),(1395,981870484633411611),(1396,963870386016215063),(1397,1053944579600334891),(1398,711654509138894875),(1399,1035926881885814886),(1400,38219077798237607465094493431413473312),(1401,1117019163639873575),(1402,1085495067438088337),(1403,133605361377430),(1404,133605361377489),(1405,12322888959833657655327),(1406,411077715929231053555777610326019267510278),(1407,136349978919002),(1408,175929444237344),(1409,11437247068317056942099),(1410,132506923434160),(1411,222109200908327),(1412,91282533493058972573630478),(1413,72543223797119520225738892),(1414,12322888959833724805134),(1415,50180811265012609464716475012393287714),(1416,2312459644815663563120083932020767),(1417,963857187447382031),(1418,413),(1419,91284894117785883143143462),(1420,114363102445583),(1421,7896048723000072126550),(1422,1058466322915647503),(1423,1914089222441812010),(1424,119858982232154),(1425,117570471193471488694116358),(1426,8966135553199758000274),(1427,117570471175457090184601610),(1428,1085496718316142761),(1429,16174678189),(1430,247607957051781775102520213519),(1431,4026925088),(1432,32438814507037),(1433,112443752355270242096021554),(1434,416),(1435,32989308665882),(1436,11584825526706189361181),(1437,432),(1438,117570471193476436697694214),(1439,891425031574052344718489354278),(1440,16711999704),(1441,767614100285683726121861111835),(1442,16616688732437931716369072554770653190),(1443,30225580726326077035995175),(1444,8707921659766498492554),(1445,1121515618588868632),(1446,503637843795665278203456558679590902759458),(1447,1080983771161509969),(1448,4126065276321770656246495541122595498989338658),(1449,133606435250342),(1450,1058470171139195019),(1451,129206173704365),(1452,136905372336273),(1453,1414189110893436978),(1454,8892294512816187121750),(1455,72845418363038630533013646),(1456,111829881547431942942285874),(1457,16712007879),(1458,117570471157442691138142214),(1459,299614436646806670544692674594),(1460,936862535235256395),(1461,7969934780135845838996),(1462,136351656935452),(1463,16616688715104353277841031299877453839),(1464,132506990731409),(1465,100617260548135),(1466,62870046285209169762017416),(1467,9150571414852989083675),(1468,132506654736529),(1469,75264229273503114548084790),(1470,118211594346643),(1471,13208332681419566997559),(1472,14315123791400871985186),(1474,122407096840658888262115343),(1475,1121528812259319953),(1476,10551960991959693385750),(1478,1085466478256726161),(1480,136351656837136),(1481,11807033199946923212832),(1482,1292595222710714416),(1483,132505111232681),(1484,13466420430076284846086),(1486,3468397761256201912351),(1487,136354073067610),(1488,11142108172536653242382),(1489,100066162319390),(1490,136351656951838),(1491,8043744286519219970071),(1492,423388397919535130),(1493,6863008500583537827867),(1494,6678442016945168629896),(1495,1117021362931564587),(1496,1085494517749383337),(1497,118477903405421912725274630),(1498,1121529913650028701),(1499,7969808679346547925142),(1500,4243174508307478405146),(1501,1582191367446992315706533235212294),(1502,12987588791862953426976),(1503,10470162465),(1506,13208332681419566997542),(1508,64684505060910222651138134),(1510,136353267761230),(1511,1116992775227015336),(1512,103915124400186),(1513,1080962878159519856),(1514,113260167282721),(1515,111829881506892948957519927),(1516,122407096840672632358789126),(1517,2028466291749516082574179912728582),(1518,12765628834200420605963),(1519,13208386729564038815799),(1520,9150675064176684843194),(1521,927843788423381007),(1523,1080992565912535083),(1524,166033839439910),(1525,131951596797985),(1526,10604445729),(1527,9150675064176684875962),(1528,51682885238809),(1530,92487031332919954129707026),(1531,1116994972370542650),(1533,86871620321313),(1534,8670987648569691291786),(1536,1085496717980680364),(1537,129207784562827),(1538,508958440845598752),(1539,708167595791243879977809338390),(1540,1022435325195247754),(1541,8929264583050610270415),(1542,1040450275608486038),(1543,5801308950768048777618012655312918),(1544,1040450825364299918),(1545,927825093705998360),(1547,11326598117526849339407),(1549,1080981568514555993),(1550,1080972771884908625),(1551,963872585039945786),(1552,1558295504352665629),(1553,102264782405665),(1554,203417369329699),(1555,129206508986507),(1557,5792966772361025167496),(1558,1089990971020722322),(1562,1085496712611577990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68a0c8c027033d 0x9c218419f804e 0x8a601384928347 0x682218c027091d) (w 0x9c0d241a1804e 0x123e013882c834b 0x119a234c02708d1 0x9c2324467804e)) (q (w 0x1246013849088cb 0x10d2246c0270919 0x9c21b4435804e 0x10ce0138432886f) (w 0x2102235c02708d5 0x9c1e74493804e 0xf4601383d0879f 0x22da1e9c02707a5))) (q (q (w 0x9c41345e3804e 0x1a9e013880a8caf 0x249a355c02710b5 0x9c356474f804e) (w 0x202e01388248d5b 0xf32357c0270d5d 0x9c49f43cd804e 0x209601389669027)) (q (w 0x2032413c02711b9 0x9c15d480d804e 0x20b601389e28577 0x2bc22cfc0270b3d) (w 0x9c47c4841804e 0x191e013864690b7 0x2e72434c02714c9 0x9c43d4879804e)))) (q (q (q (w 0x217e013885e90f7 0x28ca45bc0271751 0x9c51348dd804e 0x249e0138bf091f3) (w 0x2ee2494c0271599 0x9c603493f804e 0x25460138c0e9283 0x28524aec02715b5)) (q (w 0x9c02e4967804e 0x19fe013867e80bb 0x3012028c02700a1 0x9c40e497b804e) (w 0x171e01385c6903b 0x194a4c8c0271711 0x9c15c4653804e 0xae61008656804f))) (q (q (w 0x1c624cac6450869 0x1d72079cae901e6 0x2d5c29b48419082 0x21dc21b45198a32) (w 0x26661b2843690ef 0x1c843b182b90f55 0x26a658986c68573 0x14ac294825d1571)) (q (w 0x115622a861e936b 0x1dba4dcc08f07c1 0x194424849c38686 0x28e24f1c3ed13a7) (w 0x2241e84a158246 0xbb41a1837a944f 0xf9c248437b8aee 0x28d60a281a09467))))) (q (q (q (q (w 0x16f451cc6510451 0x29ee10b827a94cb 0x13400e82171149 0x68413f827d017a) (w 0xb4440f887d033e 0x29fe20a8934914b 0x137e10484df135d 0x24ca4d7c8910921)) (q (w 0x1f82499c96304da 0x87c55c4a8f8472 0x2b3653d85d49573 0xd4a56dca730af5) (w 0x2b6a452c613114a 0xbbc0f44adb88ba 0x7fc11882370b2a 0x21f413f827d03f6))) (q (q (w 0x2ba60538c2a95bb 0xfc578c8b90269 0xa0c14587d901be 0x6b40378b3b15ba) (w 0x1e4c3e380bb02c2 0x1e0c1a3876f0eaa 0x1c440e486d3068a 0x6bc0e386f30386)) (q (w 0x193a589c1bd0e5a 0x2c25c1c091011a 0x63c0c68135071e 0x2e2e1fc80b09713) (w 0x58c32780391711 0x1b4c5898b83035a 0x1bcc0e187110392 0x6bc0de872d038e)))) (q (q (q (w 0xbd42a587dc9627 0x1e8c1f4852b099a 0x1b4c58a86850846 0x41c086864f0392) (w 0x6f439681c70de6 0x1f6414581c30e22 0x2e260988b8a8a97 0x152c5c5c3f91029)) (q (w 0x4345c1864f00d2 0xd1c3b78b13020e 0x1cb437987110da6 0x6f40e381c30392) (w 0x2164246454b835e 0x2e2589c44f1016 0x2c25c1c135071e 0x207c59d418f831e))) (q (q (w 0x2e6e0478b74971f 0x204a5cec81f033d 0x22441e84ba98472 0x1a9a448c3e90452) (w 0x2f062258bb98a96 0x2f0e1c78389123d 0x11aa347c68f0a89 0x1a3c3284bc79126)) (q (w 0x190444984648d1f 0x2f2e202854e8c83 0x1cba5f2c40508d5 0x12643eb4bf1934e) (w 0x1926324846a97e7 0x1e025cccb990a29 0x2d6c2404bf9855a 0x91c47144818f72)))))) (q (q (q (q (q (w 0xbb41a44bff8776 0x8f411a8b98980b 0x301e04e81ac9733 0x1c4a2b9c6a10ae5) (w 0x1dc0d04c0f828e 0x1df443d875c982b 0x13942bd4b099612 0x30a603785e29833)) (q (w 0x1942617c405086d 0x90c4714c31962a 0x30de1f2859e9867 0x6c403e8b270321) (w 0x30ee1c384c49873 0x20fa61ec59d0d5d 0x10da41fc6af0b3a 0x10bc1e94c3f8c8a))) (q (q (w 0x2cd20d2c635034a 0x77427d48d191a2 0xfdc29b4c4183b2 0x31161ce84689887) (w 0x6f402183450e41 0x245e48b86ae988f 0x2202624c3450085 0x112c2184c4b88be)) (q (w 0x1ebc5ae80b8989b 0x31460c68132989f 0x1eba629c0290269 0x4f262ac3f90516) (w 0x315e58d8039031a 0xa440183e5031d 0x4fc3908c4701d2 0x10c58d80391892)))) (q (q (q (w 0xbc42c948038896 0x200c6284c59964e 0x10c58d803918ae 0x314662a80b89007) (w 0x2f2262ac8a51675 0x7444014bc98672 0x37c095813a98af 0x316e0e8803d027a)) (q (w 0x74462d80290275 0x220262dcc4b007a 0x8ac6258c5d8af6 0x14ac2668c5c98bf) (w 0x1ffc32a859d0516 0x317c05b8c4b07ca 0x316c390803d03a2 0x2d741fc80b68fff))) (q (q (w 0x7cc0e887ff0f5e 0x4f23ffcc5b007a 0x1ffc225803d03a2 0x312e1c8822c96bb) (w 0xbc625822b18b9 0xf40e8813b0256 0x2d7406f87ff0896 0x7ac018839a9897)) (q (w 0x2c411580690276 0x2d7406f8c4b016e 0x74462d87ff0896 0x4ea3ffcc49007a) (w 0xfc5aec0b1071e 0x1b40cb80df0256 0x157c3ff8bc91892 0x2202625c1d11006))))) (q (q (q (q (w 0x744440c741154a 0x2a9601f8c4b0ffe 0x2f240cb806d1101 0x744401855f0ffe) (w 0x1e5a401caa50072 0x2e241fa87af08f6 0x38c3a0806d0162 0x1c8462380e91006)) (q (w 0xe40e887ff1892 0x1b45ae447b954a 0x4cc0e880e30e82 0x1ffc552803908f6) (w 0x29c440447b83a2 0x4ac06f819700da 0x31240e880291636 0x11ec2af87ff1792))) (q (q (w 0x65c05381329007 0x157c3ff8bc903a2 0x313a401c80308f6 0x167a440c3e507d2) (w 0xa0c6284aa5988e 0x2204248865b114a 0x1ea401c80930f2e 0x1bc62387890e7e)) (q (w 0x2a9401f88809637 0x2c6c42a808f0f2e 0x37c071874100da 0x1c8423d8c571006) (w 0x11ee0e887ff1892 0x1d060f981f50535 0x157a3ffc6770d5d 0xcbc62c4803868a)))) (q (q (q (w 0x215649488250662 0x2152440c45f0ba5 0x1b9c23d8705028e 0x1e2439f87a905e6) (w 0x1f44d48763188e 0x230a552c8030e42 0x1eb443488550282 0x1e2439f87a91562)) (q (w 0xbbc100828b188e 0x1b9c23d870505e2 0x26a4037876305e6 0x2243cb808300fa) (w 0x2a943d388030e42 0x6840a18b268f4f 0x1e2439f87210572 0x164c1a28763188e))) (q (q (w 0x171423d87050662 0xbc417785e90dce 0xa2c13f887105e6 0x311c39f87a90abe) (w 0x1e9c3b182010962 0x11ee1f884908573 0xa3413f85e910b2 0x1e9c15c86c70abf)) (q (w 0xae63b18c470402 0x1e5c382c3f5120d 0xae43d5806f0112 0x1ea462a88030e42) (w 0x1c8462387890e7e 0xb1215cc28b1006 0x11ec363479781b2 0xae44d488a50cb6))))))) (q (q (q (q (q (q (w 0x1e2440187210f52 0xae6623828b0e7e 0x147a23dc3e90451 0xb8c59f451f83ea) (w 0x1cfe31a880a8d8f 0x1ecc1798b4b1831 0xae43d7876305ea 0x1d8e33286ac8573)) (q (w 0x245a3d3c09507c1 0x10644b847ab8746 0x26a3d6c471125e 0x22b40f2817307ea) (w 0x1eb61ed83e30f5a 0xf8c3d6802b125d 0x241443847ad87b6 0x1ece19083231256))) (q (q (w 0x21ca401c86f0d5d 0x200c13f82811546 0xfcc49781f90f66 0x15c45684271582) (w 0x1402c8097011e 0xf8c03783db0f5a 0x5c11a88c0884f 0x20940d083170092)) (q (w 0x2cd4433880b0b8a 0x1ece226861e8f5b 0x21561b289951015 0x221a438c6170345) (w 0xe241f043ef87de 0x127410184bc9183 0x24be24c87cc922f 0x25c619b833b17a5)))) (q (q (q (w 0x190623f84050c81 0x1c8a4cac7ff09f5 0x26a623f8435174e 0xa6e0f681eb0535) (w 0x2a8e3dd81570f01 0x204a552c53d158d 0x26fc60c4ac1855a 0xd6c27a878e9637)) (q (w 0xdc41f04b4b86ae 0x113c60c87dc96bb 0xd1c17a876e9713 0x2f2622586a6974f) (w 0x238c60082611421 0x1f745e08c1884c3 0x21640514c01974e 0x184658086111893))) (q (q (w 0x2e9c3ee8bc11681 0x1f5411c88688fbb 0x31143de4ba78f06 0x8bc18684730a16) (w 0x202c43488a10c9a 0x1f3c1008ba71252 0x1f6414587dd094a 0xd143b787831802)) (q (w 0x1ec23eec54b068e 0x1cb42a587e710f2 0x228423987bd0fba 0xa2c2a58b2f0f06) (w 0xad460b88328fcf 0x204c40f80f7064a 0x8e459d85c711ba 0x145c4c948a182ae))))) (q (q (q (q (w 0xf843d888a10faa 0xfdc3aa879316ba 0x1f9c3ec834905c2 0x152c3ee872d0f06) (w 0x2d765c788329143 0x1cb42a588a100de 0x212a450c7830fba 0x2ff448f84a5097e)) (q (w 0x2802358c6b107ee 0x745918a45064a 0xa040d08285050e 0x21f411c883b0bc6) (w 0x2f0659d85a1103e 0xe7427c850d1325 0x2f0403783df07c2 0x1f5411c8b350cea))) (q (q (w 0xb8445087bd0d62 0x1f1c3c983f70692 0x1f74396854b0eaa 0x13e63f387d90f06) (w 0x1dc358c2e11781 0x2d140d048a18692 0x3ec17782f1064e 0x2cec2f18b2f103e)) (q (w 0xc5419285929783 0x2e02600c19d164e 0x135c60088251646 0x1f525c0cb3b0b42) (w 0x1d543e387931142 0x1e0c3ee872d0a96 0x68227cc4f90da6 0x23f45f748a1971e)))) (q (q (q (w 0x13e428b83f31556 0x284227cc7e70fb2 0x22459d88a50506 0x152c3aa87c70f26) (w 0x1e8c3ec87dd0e5a 0x22435883489557 0x1fc0428b808d63 0xd4c5e0832705e2)) (q (w 0x1f525e0cb150c1a 0x13e43d18aab0d62 0x1d543e387930fce 0x1e0c3ee872d0a96) (w 0xfc45ca81a089f3 0xebc5aa46b180ee 0x207c07481908fcf 0x1cb63ee872c9557))) (q (q (w 0x212a3eec1d11519 0x2ac2546cb050456 0xe5c09b4b5580de 0x2ac09b41338266) (w 0xa0c59440ab8272 0x2ca60b381968273 0xf4a0c5c18b031d 0x1dc32b418f8112)) (q (w 0x3fc43b89fe972b 0x9b40df829c90ef 0x2fbe1b28c2e84db 0x92605982650491) (w 0x1e82132c1c71825 0x22640c74c018516 0x22439348999322 0x6bc057892a9827)))))) (q (q (q (q (q (w 0x2e760378b9c982f 0x254a617c8b913bd 0x1122019c2110066 0x8461be84170236) (w 0x8a24a9c44f0861 0x116460c4229889e 0x313e049889a9897 0x2f9a628c9b91139)) (q (w 0x3156140827f0516 0x137a087c113021d 0x6644a844df852e 0x31460028c5092a3) (w 0x26a20dbc1b7124d 0x7445c549278852 0x2e2e0ec8b989353 0x1ac212ac255151d))) (q (q (w 0x15ac02e46b1851a 0x1061fc804080bb 0x2b6a028c56b00a1 0x30e40d04a8f822e) (w 0xcec19b8ac89733 0x266607f89989873 0x273e4e783831439 0x125250ec3f514d1)) (q (w 0x11bc1be80051822 0x1dd224ac0e7121e 0x315e38f879902ae 0x31660dd83eb0b3d) (w 0x316e17482cb056d 0x180638c86010e5d 0x68262ec97b0fb5 0x42c6154a6594ca)))) (q (q (q (w 0x31860e8837898bf 0x1e821bcc45b06f1 0x36a631c72b0112 0xb042a940db8216) (w 0xd940d14c658832 0x31a614486c898cf 0x12f2635c41d08e1 0x24aa636c6ad0cca)) (q (w 0xd8c3204c6f868e 0x19061ef83e1073a 0x1c9a638c31d0865 0x1232639c76901fe) (w 0x26b22d1c4310b46 0x117422249ad876a 0x31de1f4878098eb 0x35606b80d510a1))) (q (q (w 0x68c4188a8518e5 0x20c60d18a930866 0x2b52331c6630db1 0x14d45044a858242) (w 0x10a29ac37107e6 0x2a4e225844f159e 0xdea56ac0df1651 0x45c22384450982)) (q (w 0x130643288f286f7 0x1bfa432c8c70ed5 0x2b9c3bc814715da 0x2b9e194870291e7) (w 0x23720d2c5c50349 0x2eac3b24aed8472 0x1b440dc88a49653 0x1d443e28791120a))))) (q (q (q (q (w 0x1cac0d8870e8373 0x202c0d28bc68363 0x69604483a3166a 0xa725d5c28b0a51) (w 0x150a135c26b0162 0x202443583e100b6 0x2f1e62e87a48a87 0xd4c24881850861)) (q (w 0x16f42dc860d0ca2 0x1b522dcc3290b7e 0x29ac2c945bf8392 0x29ae17782f1148a) (w 0x317611b80810bcd 0x12e2581c0f91605 0x2a2263cc21f042e 0x1c5c0c44a8987e6))) (q (q (w 0x24344d5820e98f7 0x13244588c7b0826 0xe3c4df837709ba 0x1b5e0e186d69163) (w 0x24363bf84990ef9 0x2032543ca870ed5 0x8e44104c7b889e 0x31fe31a83d298fb)) (q (w 0x202a640c5dd047d 0x2e3c51a4c838c8a 0x1bc5f685e2990b 0x2cdc5a388dc990f) (w 0x140c411850a968f 0x24408681ac9047 0x322e0ab846a9913 0x30f42954c8d880a)))) (q (q (q (w 0x9742d783a8987b 0x22922d7c4ad077e 0x1f43a34c8f80ee 0x323e1448c8e8e8f) (w 0x1ea2124c4770491 0x12a43da87c7158a 0x113c0d14477895e 0x1b4403b872a8f53)) (q (w 0x32460de872a958b 0xb1a649c45f1459 0x324e0038c931102 0xbb264acc8f1675) (w 0x324e08983431926 0x81c1068ad30065 0x3c443a40339926 0x24c1f08363086a))) (q (q (w 0x203424783e50d82 0x10c3c086e1183e 0x202c42c86450066 0x1d1c452420d8686) (w 0x1b8c36c861f104a 0x11444f186eb0db6 0x2c5459d844d1836 0x1b6452187b2891f)) (q (w 0x278c37586db0dc6 0x2c5460d8451091e 0x10c009834b0d4e 0x11461a380330686) (w 0xa1417d8b451249 0x1f143a8872b050e 0x24a459786f10f22 0x4c106834708a2)))))))) (q (q (q (q (q (q (q (w 0x202c2e280330086 0xd1c5f6420d8686 0xbb4275886c88a3 0x9b449b80290532) (w 0xdd4272889b189e 0x9b61a180071512 0x9b2247c0290b19 0x116450a426d868e)) (q (w 0x20342258c1889d7 0x9b41f2803308a2 0x9b4275820c84db 0x8340198450841b) (w 0x8361fa80b08067 0xdd401a426d80da 0x9b40048207006b 0xe41a387f5175a))) (q (q (w 0x44c0d78c6f0126 0x9b61f98738840f 0xee1ba803b0735 0x2442275c28b12cd) (w 0x81c228458d8246 0x34c0678902840f 0x21ac1c7818088a3 0x20320c0c3af06fa)) (q (w 0x6b23a3c28b107e 0x69a41fc163011a 0x1c5a0d3cacb1592 0x6241be8543152e) (w 0x1f8a436c18907e6 0x20fa318c6510c62 0x28842484925839a 0x6440398b22926f)))) (q (q (q (w 0xbec5a24073833e 0x2886077848892cf 0x280a3f3c7e717f9 0x280e35785e30cee) (w 0x2a261a182f30edd 0x1e0a5a2c30709f1 0x1bce3798b451512 0x13e63b7834309f1)) (q (w 0x216451984550d4d 0x64c09e4a899016 0xfd401f844b0162 0x162a5a2c1d10d4e) (w 0xbc42c98b990282 0x2d1438883311386 0xb4440585c50de6 0x20c03e806f1252))) (q (q (w 0x2cec45280890f46 0x1d542a5828b0f26 0x2d945d449c38f8e 0x85c2c98b23104a) (w 0xfd412287d5174e 0xb444e18783064e 0x20c03e806f1252 0x2cec45280890f46)) (q (w 0x1d542a5828b0f26 0xe744ac42458f8e 0x202c326878307be 0x229404487a300de) (w 0x152c14587931676 0x2c5a4acc7c70eaa 0x270e2ee81e9042e 0x2d1641280c108d5))))) (q (q (q (q (w 0xe744e18a470b2a 0x202c32684ef07be 0x19fa4e1c6af10de 0x1ec41de8a3f151e) (w 0x3a407a80f70ede 0x1bcc2a58151104a 0x13c4234476f8f7a 0x87c0a3827b0a4e)) (q (w 0x1f540f48333042e 0x1674405864d1386 0x24a416886af10de 0x1e8c041807d00de) (w 0x1e4c59d88a50112 0x1f1c3aa854b0516 0x51e4ac83070c12 0xec14dc0df0535))) (q (q (w 0xfc225813d016e 0x133458580690d4e 0x974388852703a2 0x1484379824d0662) (w 0xa2c357859d1252 0x239c3de81470a96 0x2243d182450ede 0x2cec452852100de)) (q (w 0x1f1c2a5828b0f26 0x2243d183f50eaa 0x1d541458b3b114a 0xee2a587c70f26) (w 0x202c32681511689 0xdc45c487b0828f 0x2ee422583f707c2 0x2aa122c03b0fb2)))) (q (q (q (w 0x1bcc52d871101be 0x24c327880b0b8a 0x1bc2f180e9011e 0x1f72198c54b048a) (w 0x2b1c5e7433381be 0x1041a189fb1832 0x334070847107b2 0x1c4451a87830156)) (q (w 0x1bcc19887bd0666 0x24c327803b0fb2 0x1e4c4528283011e 0x3a43e387551676) (w 0x1bc0d0813f0bc6 0x202c2e2854b048a 0x202c42c854b189a 0x1b402088fa8157))) (q (q (w 0xe405b80b9005a 0xfc05c402d83a2 0xfe4016864f00d2 0x4dc0e880df01c6) (w 0x1bcc0e88bb90896 0x1224074803b0fb2 0x2cec3c988a50506 0x1e8c04487c70eaa)) (q (w 0x19a016c54b0156 0x29242d380dd065e 0x2b442ca858b0c3e 0x63c1e7801f07ce) (w 0x50c05e82850112 0xa0427984bc8083 0x19c10084f880cf 0x28445bc87d50f9e)))))) (q (q (q (q (q (w 0x1c44020859f078e 0x22940d08283005a 0x2ac3d180890912 0x171431a866510de) (w 0x1ab43578b3b0b76 0x1f1c3c987551016 0xec3ec80a10a96 0xe744d783ce805b)) (q (w 0x16f44e9403b88e2 0xee01d813f0342 0x1f1c3c987551929 0xb601686d30a96) (w 0x10610f856f12e5 0x144a016c02d0e59 0x10b41e840678782 0x167a050c97b07d2))) (q (q (w 0x8ac50d40ab8386 0xaa4201854481bb 0x19ec33e858b0bbe 0x87429185151306) (w 0x21a4025801b04b6 0x2cec43e8aaf0502 0x2cd434886af0cce 0x38624c8995077e)) (q (w 0xb2115c37d0a85 0xe943f1424594e2 0x215421b82a98916 0x202c322863506ca) (w 0x1bc413287ee865f 0x133417a86f509b6 0x1a1437682658992 0x119a198cb15065e)))) (q (q (q (w 0xd3c43443338856 0xd9c1e843cf91ba 0x1134232892d010e 0x2f419944038916) (w 0xd946338403086e 0x2c34043832e88cf 0x1934233848b0856 0xcbe40586350c8a)) (q (w 0xf4c1d189170749 0xf9c44385cf100a 0x193442c8667091a 0xff4202880b0d5e) (w 0x202c31a83a586ca 0x119e37586e30db6 0xba453580c70b15 0x1b7c074820118ba))) (q (q (w 0xd141a389211846 0xfec37586e30db6 0x2fb459d85f710fa 0x168a063c4670dce) (w 0xf9414186ef160a 0xf4c1e8827f0746 0x31c043820306d2 0x2cec31a885910fa)) (q (w 0x6ac2b640c79016 0x1114220817515be 0x31c225832f0dce 0x2fb436b86eb0db6) (w 0x31e1fd81af0c06 0x204c0fd832709ad 0x18c11783cf11ba 0xf441ce8463010e))))) (q (q (q (q (w 0x11440586350fc6 0x1b8c1b18a5107ca 0x1b7c1a28c230dd6 0x2340b181af068e) (w 0x1b5c301806917da 0xe3c1cb80b080c7 0x23403480630882 0x6bc30186d707f6)) (q (w 0x118c59b406397da 0x18d456e83d3069e 0xd3e156880b1676 0xe8c37784a111e1) (w 0x202c31a83d3073a 0x1bc1a7802d079f 0x1b7405d8161035a 0x2b7c22483630706))) (q (q (w 0xd1c61186df00c6 0x1bac37186db068a 0xfec0d78bed0dae 0x2492031c0c70dda) (w 0x2f6c246434f8bc2 0xf3c04380810552 0x101401686eb0db6 0x202c31a8b150ca2)) (q (w 0x29ac59e88688553 0xd9c13281f906a2 0xd1461182a906c6 0xf1437586e30db6) (w 0x21f406386ed080e 0x1b7c58a86851676 0x1b5c031834f0dce 0x1232031c60317da)))) (q (q (q (w 0x100c0d18465078e 0x194431a86450c9a 0x1bba063cb151016 0xa2c3788a1112fe) (w 0x1b6c59d8add0506 0x6b403786eb0dc6 0x1b7405d80c711fe 0x2fb40d786eb0db6)) (q (w 0xbc19886e684cb 0x6b40748adf0062 0x1b6c13280130122 0xf141a386df0dd6) (w 0x2322132cbed035e 0xd3c0c4841f10c2 0xd1c36f82650016 0x9961e2846117da))) (q (q (w 0x308c132813f0a9d 0x1b5c1a38063068a 0x153a031c60317da 0x1e9a063c0c702b2) (w 0x2eea132c3f506e2 0xa2c5f4887b046e 0xdac3d383f70de2 0x80458184bd06c6)) (q (w 0x1b6c24b87050dda 0x21f437280950dc6 0x1abc3338b3b0bee 0xa8e151802c8553) (w 0xf9424586f50c82 0x14142868bab014a 0x2fa463e822f0dde 0x8045f680950516))))))) (q (q (q (q (q (q (w 0x2ffc1ef43318dbe 0xd9e23083f716be 0x2eac074848b0869 0x2adc0b0850d035a) (w 0x29441dd86dd00da 0x1e9c1ef868706c6 0xf1e0d78bed012a 0xf545f485031069)) (q (w 0x143426384c503f2 0xf9461e8bab099a 0xa2c19886ed078e 0xd3c15483670de2) (w 0xd1461182650dce 0x25436f81c9037a 0x2c543428b3b10fa 0x18c372880b0c8a))) (q (q (w 0x180c5f686d7068e 0x1ba2031c461035e 0x18e36b806308e6 0xb2154c35115b9) (w 0x1ce40c443319072 0x1554016434f8fbe 0xf1e2b2802c86cf 0x11921e7c38b04d9)) (q (w 0x135c18943d5880a 0x88e11184c68807 0x2102203c6931699 0x2144016446790e6) (w 0x1316541802c8917 0x1e0441481b1165d 0x24cc2b181a6898f 0x13ce04488a089e3)))) (q (q (q (w 0xb227cc1c90021 0x104c0164503911e 0xb1e29e82c68827 0xb215ec2bd0059) (w 0x154c01645158aa2 0x1286250802c8a47 0x129a2a5c8430059 0x152401644a78a7a)) (q (w 0x15362a6802c8a93 0xb122a3c5470059 0x14f420f42c58a7a 0x15462b0802c883f) (w 0xb220ec53d0839 0x105c01644198832 0xb06160802c882f 0xb215fc2bf0059))) (q (q (w 0x14f425245539216 0x155629e8984894b 0x261a2b0c7fb0059 0x1f7c01645638a7a) (w 0x15b6503802c8acb 0xb22b7c9690059 0x14f44fa45a39452 0x177e455802c8b4f)) (q (w 0xb22f0c8490059 0x14f42b4460994aa 0x190654b802c8ad3 0xb2327c88d0059) (w 0x25ac01646d3959e 0x1b6e4ce802c8daf 0x27f2373c53d14dd 0x15d401646eb8a7a))))) (q (q (q (q (w 0x1bce3ab802c8aeb 0xb237acaf90059 0x2704016471195ee 0xe561ca802c8e5b) (w 0xb22e9c5d30059 0x2c9401647559536 0x1dbe29e8a368eaf 0xb23c1c53d1815)) (q (w 0x14f45f047939392 0xef629e83bc8f47 0xb523d8c53d1859 0x13fc01642d58a7a) (w 0x6260c4802c89ff 0xb23decbb50059 0x255401647c78fe2 0x1f5644b802c8f9f))) (q (q (w 0xb23ecc8e50059 0x29d401647df9102 0x109e213802c8fdf 0x31aa108c2110059) (w 0x35401647f18a7a 0x185630a802c81ab 0xb23fdca930059 0x31940164805935a)) (q (w 0x20e6436802c906b 0x11da420c8b10059 0x247401644778a7a 0x14f629e87969087) (w 0xb23cbcb530059 0x28c4016434f869e 0xb6278802c9093 0xc9c188824f06a5)))) (q (q (q (w 0xbc417782e50b26 0x1e02188c5a10c26 0xdec42744f19052 0x20a624c8ac286f7) (w 0x2c7a428c3e50921 0x1efa430c6af0932 0x1eac3bc486d889e 0x1eac3b048738eea)) (q (w 0xaec3be47ab8ed6 0x204429448818efe 0x229c54a488d8e56 0x2342447c7270e52) (w 0x16841538b5b05ae 0x133c55742d79676 0x228655c8526912f 0x1d72455c06f1179))) (q (q (w 0x22c63bf877d17be 0x1db245ec6951665 0x2ea2472c6f105e6 0x116440d48fb855a) (w 0x23fe6418a229037 0x1cca485c1c70dbd 0x116c630883f105e 0x1cca48bc03f0222)) (q (w 0x20fe41f87dd01be 0xf945898ad30ee1 0x2a9c04680690162 0x245c15c803f107e) (w 0x4340c687dc907f 0x62a0c6c83f1912 0x2a9a0c5cc890122 0x20fe0d680b100d2)))))) (q (q (q (q (q (w 0x1dac45c82831075 0x1bc52b876d137e 0x21f40c58187107e 0x117c3b88b131676) (w 0xd143ae818d071e 0x62e48b82b9007e 0x1bf40e486bf081e 0x6360d7890b0386)) (q (w 0x1b5c207c26913f5 0xe5437a8530907f 0x242e22786a6872b 0x2e540fc867915e5) (w 0x1e141a2872f01fe 0x242c38986d51662 0xb841418295177e 0xae445984730a3a))) (q (q (w 0x14741ca851d05c2 0x245e1f28b12872b 0xe5628e883f0729 0x14742cf83e5037d) (w 0x20fe1fc89e8837f 0x139441f8bbf037d 0x2eba272c4730a3a 0x24762d0831305ea)) (q (w 0xe54272840f1549 0x103e0e18712872b 0x2caa272c3411549 0x6ac1f04955852a) (w 0x24ac2988a731326 0x22cc0c4829507e6 0x128a459c51d154a 0x19e455287570a0e)))) (q (q (q (w 0xb0c0d6805900b6 0x14740fa834502c6 0x19e44aa8bbe8cf3 0x22cc0f881ed041e) (w 0x19e617081af072a 0x1b44aac2f5081d 0xa54508824b04e2 0x92e1a2800b0a3a)) (q (w 0x92c5df80df0265 0x2c4a099c1af1192 0x16fc55d88cf07d6 0xe5445982b91722) (w 0xd140bf424b85c2 0x3224048803913d6 0x19e4002824b052a 0x6bc46483950266))) (q (q (w 0x1ac01f80ae8267 0x2e42035c295011a 0x41c0f6806b0392 0x6bc4648133021a) (w 0xb8429d406b85c2 0xd044aa406b80d6 0x70c37f406b80d6 0x31c19783a48267)) (q (w 0x1be438487010e16 0x62415c87070386 0x2f54357863305c2 0x98c42d8480818f) (w 0x31c25282ad127e 0x310c59d85a10266 0xc8c1ca851d177e 0xcec134834104de))))) (q (q (q (q (w 0xe5423a40c780d6 0x10144c082b88267 0x161c2ab88d107f6 0x18c36082ad08be) (w 0x1b5c17081c9038e 0x23dc49583450a3a 0x1ac1ca80c7137a 0x2622063c1bf00d7)) (q (w 0x31f43e8417f9326 0x31c27241bf8f0a 0x98e03b887a8497 0xae40c48371069d) (w 0x1a9c4a983e50896 0x92c58a86510b3e 0x9a6170839500d6 0x6242668ab50571))) (q (q (w 0xa54621883f0f4a 0x31f4303426f85c2 0x1b5414482f105de 0x21f4332826f1726) (w 0x1f4459d86ad0c26 0x9a43e487590fae 0x1ac1ca824d05c2 0x147412580c70306)) (q (w 0x147461b88fc84d3 0x12e2134c06b04d2 0xfcc29884cd0ec6 0x1b545798a630f4a) (w 0x140c24b82f50fa2 0xa54571839d11c6 0xb841348a1116ae 0x31c03581f103ea)))) (q (q (q (w 0x1a9a035c51d0496 0x2cca063c7850eee 0x166434a86710d8e 0x92e17782f10b9a) (w 0x1c62035c06b0265 0x4ce3ae876516ba 0x311c22580e911fd 0x212462f8a9d1856)) (q (w 0x9a619f803f035e 0x148a137c1bd1099 0x9bc1fd8405057a 0x25e413485170afe) (w 0xfc1bc8c4708e6 0x9a65f681af1256 0x1fb41e780a90a71 0x28ac09d80cf032e))) (q (q (w 0x2c28b85850776 0xfc06f83f908e6 0x2a455485308153 0x37c49583f9035e) (w 0x2e2054c26917da 0x2e5a134c29500da 0x2a4134800f052e 0x24ac5f683f9007e)) (q (w 0x42054c7f5035e 0x157426a426f8376 0xd8430e866d0d2e 0xf9c20283fd074a) (w 0x18d43fb884d0d3a 0x202c5158b151626 0x1c942908a8b0592 0x24ac39187150e3a))))))))) (q (q (q (q (q (q (q (q (w 0x116c62389bf0896 0x2fc423988b917da 0xfe45f6803f04d2 0x6f40d787f51256) (w 0xdc629809e84e3 0x2e405b819300d2 0x27c54e8a8a813f 0x2fb41fc803f04e2)) (q (w 0x6f405481af1256 0x14475409f8fea 0x2e61a3818c8153 0x2c452883970881) (w 0x9c60e380628327 0x1c4214ac1ff05d1 0xaf62ef833101a2 0x1db435f8b8d0165))) (q (q (w 0x1242059c3e907d6 0x1540c680b30c62 0xd8c1c6876100b6 0x1b4c2b285a30e66) (w 0x154c1ce86f51036 0xaf419882c10bc2 0x196c55589208167 0x1c64369844b0862)) (q (w 0x6340be81790c12 0x2cc09f82bd0826 0x5e607489208167 0x5dc1f2847d0e31) (w 0x114409f873314b2 0x6344b084a31206 0x3a436980b30826 0x2ef215ec81b1086)))) (q (q (q (w 0x1d3c2de86511096 0x20143ae87190dfa 0x33c399895b02ee 0x210c07486d3031a) (w 0xaf40ba86a10ec2 0x1152067c4131036 0xf9c042807f0b2e 0x19443f183d30862)) (q (w 0x26442e185bd0c66 0x6343af87310ece 0x15943b080e906c6 0x1b7c05d839d057a) (w 0x79408c87190216 0x33c2a983b50166 0x33e40d86d31086 0x2cc06783770945))) (q (q (w 0x5fa059c81b0aca 0x214a067c4a10a2e 0x22b20bac551137e 0x634353417f800e) (w 0xb4430342bd8896 0x2c04275825d043e 0x196c30983e9128a 0xb0623d86550b3a)) (q (w 0x1ab2197c13f14c9 0xc9c5a6433b8d26 0x13c42608c20869f 0xd863c0870f0eda) (w 0xef21cac8931669 0xa4c29443978246 0xa3413143a587e2 0x1abc144891884c7))))) (q (q (q (q (w 0xed603780370d72 0xef6495808f13f1 0x16c27488110b3d 0x189421f86b90392) (w 0x17e21e7c02901a6 0x21bc168827f03fa 0x4b43578b2f04a2 0x1741e78127076a)) (q (w 0x1c94170806f0e4e 0x34c14480290e2a 0x17421dac6b90392 0x841b78251042e) (w 0xb4421b827d04fe 0x1abc597864310de 0xfec0e482890d5a 0x12c435c87150e4a))) (q (q (w 0x8603780e90e42 0x8421d81810f05 0x17aa0c0c3b5078a 0x27c40fc872b099a) (w 0x129a10bc90f142e 0xc0c39782170302 0x16c43583e5150a 0xed401480210c4a)) (q (w 0xf1406986b90512 0xc0c39785d300de 0xed4010843b150a 0xcc3314021878a) (w 0x820c0c0d3024e 0x10dc1b183e3006e 0x1d6c1d886ad0c86 0x1c8406983fb01d2)))) (q (q (q (w 0x8201bc181021e 0x8662883e307ea 0x8ac087c5d30cfd 0x60629a8a1507ea) (w 0xe443ea87470e5d 0x604408810f0456 0x45c5f683b1083e 0x285431285350e56)) (q (w 0x43e01b80d30876 0x820c0c08f07b9 0x285421f8625021e 0x8606980370876) (w 0x8408b80e9190d 0x55c324403787c6 0xd0c36486c11282 0x43e1ce80110762))) (q (q (w 0x43c10bc0770bc5 0x285401b892b07f6 0x3a406980210876 0x43e1fa83e0806f) (w 0x178a1dac037011e 0x6d41fa83cf9632 0x45c01b83b50dba 0x34c074843b142a)) (q (w 0x190c63840378042 0xcc1a180430d5a 0x34c1fd80e9024e 0x43c0084127806e) (w 0x18842f18c9500de 0x49c089860b03aa 0x6f401080d301d2 0xef41f1410f8042)))))) (q (q (q (q (q (w 0x49e20d80050762 0x6d606980370835 0x31420eacb8f1281 0x2e741f143b590a2) (w 0x3a41d883b50cb6 0xdc0698021024e 0x202a010c10f036a 0xd0c0214037987e)) (q (w 0x43e1b183fb006e 0x43a093c90506a5 0x86010843f01d2 0x1afc3668bdf0d9d) (w 0xc423683e2821f 0x84069812b0052 0xa361468b94836b 0xe74405864d08c9))) (q (q (w 0x34c0da841a876b 0x238c30a84ec836b 0x7b40f7803f0736 0x4940f081eb03ca) (w 0xfd450e822b1372 0x10fc21d802101a6 0xf5c1cd422b836a 0x79461a850b09da)) (q (w 0xa321cdc1e103d6 0x1b243dd86a90376 0x1d4c39e428d8e46 0xf5e0cf86570b86) (w 0x6340dd887b0d99 0x17aa1ebc06f07ae 0x1cac3978201099e 0x1bc1eb87190e4e)))) (q (q (q (w 0x141c1f2850d120a 0xecc29a805907b6 0x1284456439b8736 0xe6c1c9889c87af) (w 0xf5c11580d301d2 0x6d421d843f022a 0xe443ea43938042 0x10fc21d8393113a)) (q (w 0xe4e0da81150456 0x1cdc190813f0d61 0x14542c0850d0b8e 0x4413786590a0a) (w 0x7840f2868d0e8a 0xf841d983f30c4a 0x3a408a839307c6 0x8ac0da843f01a6))) (q (q (w 0x119c2e3828c8727 0x22146c60117f6 0x1cb414e822d14ee 0x161a004c2a3051a) (w 0x13f414e822d1872 0x1f54004828d0a8e 0x914011822b01d2 0xe441f983e3005e)) (q (w 0x494404843f0052 0x10ec06980210726 0x10ec21f8555036a 0x19342354009836a) (w 0x67c56b888c8047 0x196c32a881f0b3a 0x14342398a610922 0x1bc1d780590a0e))))) (q (q (q (q (w 0x8ae48f83e511b2 0x8ac0f081e50a15 0x247c01484e907ea 0x3a400488d9075e) (w 0x260da843f01a6 0xa431289f9033d 0xf8c06980e900de 0x6d421f880b0b8a)) (q (w 0x8b614f872e8457 0x2b5c39388e1187a 0xa3635c872b1022 0x133441685790da9) (w 0x1b3c0878499112e 0x804356866504c6 0x2b140dd819e821f 0x6ec10b42638da2))) (q (q (w 0x248c2f141bb8d9a 0x98c0dd810f031a 0x202c34285c5051a 0x140c080e7162a) (w 0xfec07484e90456 0x129c21f843b0042 0x11b400481b50826 0x128c3278ba4821f)) (q (w 0xa8410082e88377 0x2cec2fb80e90376 0x8400487190e4e 0x6ee08780d3083e) (w 0x1c8c1fd83b50d3d 0x7e4401827e842f 0x13242668c3c8457 0x85c0378ad70456)))) (q (q (q (w 0x43c1f983f50e56 0x10fc21d854307ca 0x15520ddc1b50376 0x6d4087843f0876) (w 0x1b0c0e28c5a842f 0x11449180770106 0x20942f185f7060e 0x153419040459676)) (q (w 0x11434f80a900c2 0x108c614816b067a 0x6ec08780e908ea 0x1409281b5042e) (w 0xf3a010c0d30042 0xfd40ea404581d2 0x43c0748021008a 0x860da843f0376))) (q (q (w 0x8601083f51255 0x23c0c080551029 0x10fc0108c5080ab 0xfd402a4021836a) (w 0x9bc08a8bfa80ab 0x178c0378a3c80c3 0x10fc06980e900c2 0x840dd8009021e)) (q (w 0x10fc0224009836a 0x6d400483f50376 0xfd421f83e08043 0xef2004c1b50012) (w 0x8406980090052 0x8631f8a388013 0x106a022c3470011 0xf94010406188da))))))) (q (q (q (q (q (q (w 0x4a418e848f0866 0x34c1fd80e90572 0x297c56f4021808a 0x2408f804501a6) (w 0x34c20f87d88153 0x2a41d8804505a6 0x206420e85d28153 0xc400480990042)) (q (w 0x11405480d30252 0x8408880608043 0x1fb2010c0d30012 0xda030c0090356) (w 0xae41b183fb01d2 0x2a60228099887e 0xf8a087c2390bcd 0x2401080a90356))) (q (q (w 0x841fa84f88043 0x2641f040a981a6 0x2a400480450356 0x202c322896e8133) (w 0x47c08682b900c6 0x63400483fb0132 0x8204cc0450042 0x4443ad402184e2)) (q (w 0x182004c0090042 0x2604c80090762 0x1102010c43d1031 0x107c0c440618012) (w 0x2a6273884e8133 0x216c2c5832b0659 0x23ec156814b0292 0x1042092c1fb03fe)))) (q (q (q (w 0xdc21080c50c7a 0x11c042836510aa 0x1d7a094c5e3104a 0x178c17381498686) (w 0x200c41d877304fe 0x1cfc0c7414b8516 0x1b0c62187870303 0xd5c1aa82830512)) (q (w 0x69a0d5c7910a1a 0x1b8c22e89b11296 0x21ec17987950f1a 0x1e2403581ab05ea) (w 0x14341ac835510ee 0x1ffc5a5814b0f22 0x3fc4ae414b89de 0x8e44ca41ab8f12))) (q (q (w 0x6d63b9835b06ae 0x6ee4b080091819 0x63c0e2c3450e39 0xd5440581b50c6a) (w 0x52a0eac78706ae 0xfdc361892b00ee 0x6ea0a5c71d0a62 0x136c0a5421788b2)) (q (w 0x2cd433a8b4b0a1a 0x1e520a5c4ef03aa 0xd140a581d585ea 0xd6c476414b836a) (w 0xd5c645422b86b2 0xcec115426386b2 0xd5c1aa81808457 0x9be07f80368303))))) (q (q (q (q (w 0x6ea146c35906aa 0xa343c4829d937e 0x1e1a146c14b0f1e 0x714146831d8302) (w 0x12840358ab6838b 0x145c0a5878f038a 0x52e115814b0f1e 0x52e0a581c50ee5)) (q (w 0x31b20e2c22b0ee5 0xd540a5878d0402 0xd5446a414b86b6 0xbcc371422b86b6) (w 0x8ac3c681bb08ba 0x190c33287870356 0xd1438e86ad0302 0x94451d41d583aa))) (q (q (w 0xcae1058244851b 0xd5c1aa8a990d5d 0x7120a5c14b0f22 0x12843f341c583aa) (w 0xcee0e282a2865b 0xe461ac83550f51 0xe4e25089cf01cd 0xe4c3c687630455)) (q (w 0xcec3ca83910f12 0x6d40e28c830f1e 0x52c3c381d505c2 0xe4625084948677) (w 0x98c3c58bc30b45 0x1e3411586690c9a 0x320c3c781ab0722 0xcec38e81b5038a)))) (q (q (q (w 0x7543b9814b0f0e 0xe54131414b85c2 0xd5464181a28357 0x52c0a441c586b2) (w 0x23e423987008293 0x1e440a487730516 0x2262115c53503ab 0x1c740de871101d2)) (q (w 0x8ac3c3835706aa 0x8ac09087108457 0x1c42090c14b0ebe 0x52c3af860b0246) (w 0x52c3af8b7d0242 0xd1c3af41218826 0x113c0e2422b8296 0x2b22090c1210f12))) (q (q (w 0x1f9c28c89e50ade 0x1e1c1f983af13e6 0x1c740da81810f1e 0x1d7c1a181d50456) (w 0x48609087950296 0x1d7c0d583470e39 0x5243b981ab8296 0x6d2090c1210f16)) (q (w 0x234c59a41498292 0x716090835906b6 0x1e2a0eac3291671 0x98c3c787870fce) (w 0xd0c3b981b50302 0x4842528b351126 0x52c3af822b0e3a 0x236426182ec8303)))))) (q (q (q (q (q (w 0x52c3af812100de 0xdcc27487908243 0x4840d0830b1602 0x2cec2e282a10c26) (w 0x1c740de8aad038a 0x1e2c1d781810456 0x4fc41241218356 0x48407480451206)) (q (w 0x1d7c115871d037a 0x1f9c0d5878b0296 0xc743b981ab0f16 0x1d7c1a1822b0e3a) (w 0x5243c740458296 0xe244a54045808a 0x682090c8ad041e 0x275a0a4c07f02aa))) (q (q (w 0x52e46888ff0aae 0x2b920c0c3f90a6d 0xfdc53441ab9826 0x71622b86a6836b) (w 0xd8c1be869b0571 0x46e08d8a7e8457 0x260a131c00701ce 0xc7612d828b050e)) (q (w 0x26219dc641131d 0x11bc60884490826 0x128400389b70706 0x183458086b48133) (w 0x1d9c4524355962a 0x22413f81d705ce 0x1abc4378b3b0912 0x31244054357808a)))) (q (q (q (w 0x162a1adcbcd06b3 0xdf602280870102 0x1ad21c8c3450e55 0xd143c0435b86b6) (w 0xe561a284f08727 0xe6e15c80e9147d 0x16621d9c1cd1449 0xed60228a8905fe)) (q (w 0x1140cf8b850321 0x54400d8626879f 0x178c4128037008e 0x1d221eec045080a) (w 0xff60eb81dd178a 0x912208ca731335 0xbe04c802f0706 0x28d204cc2f30de1))) (q (q (w 0x131c46e85c504ea 0x1c3c3c0872b1016 0x4fc122c1b109e2 0x5ce0b4817302f6) (w 0x93c10d8b6f1469 0x237426385c5054e 0x1d444058825166e 0x1c3c3c0872b0f8a)) (q (w 0x6c602281b109e2 0x16841a9821b1401 0xd1c3b6441d8c26 0x1bc417c87da8843) (w 0x1c4408580d10916 0x306c35342f98832 0x2da211c76d05f2 0xfc0e7806f0446))))) (q (q (q (q (w 0x29e41e984e10942 0x1c3d083850772 0x1064238839d0016 0xe161b183e502e6) (w 0x73c0e584f1024d 0x11c41c283d9035a 0x108c083876d05f2 0x18cc20c81730b3e)) (q (w 0xe1658a860d0d5e 0x2f9c4ca84970f9d 0x209a1e9c9030fa6 0xf9c443837d07ae) (w 0xe141e987a10772 0x167c3538633089a 0x2ec00580070d5e 0x11c41ce87c50ea2))) (q (q (w 0x5cc3b682f90f5e 0xfba1c2c0450832 0x4f2039c04500e6 0x1cc36881d1007e) (w 0x1714226888901be 0x202c2cf86a7104a 0x117c3c087c50ea2 0xe1439580ff0e56)) (q (w 0x1db417c87af0846 0xf4c3ee809c80e7 0x1a340d68beb0b12 0x1c2a885230196) (w 0x1064238839d0016 0x2faa065c1af02e6 0x324403980cb08be 0x11cc278407380e6)))) (q (q (q (w 0x1ce03986b48197 0x122c17cc8010d4d 0x106403982bf09fe 0xc82039c0730bfe) (w 0xd9c41a85010b06 0x11c403980070a96 0xe1600581730832 0x125c190822f1329)) (q (w 0xe143e985230b06 0xe74039854b06ce 0x5cc005800708e2 0x11cc38740738832) (w 0x32e065885a86cf 0x318c1c2c0ff0bc5 0x32444ff43b98e56 0x171439587ed00de))) (q (q (w 0xf5e4ed880087a7 0x324424888ab13fd 0xfbe39588590b8a 0x3fc32283d70869) (w 0x129c3d7876d0e56 0xfba1ebc073075e 0x1db43d783d706c6 0xd143b687af07a6)) (q (w 0x21440e486d087a7 0xf5e1b9891f07ea 0x21bc462812506cd 0x1bc1eb87d30d5e) (w 0x1f143a8846d0fda 0x49602280730f02 0x1cc48184a702fd 0x5fe0b9847107b2)))))))) (q (q (q (q (q (q (q (w 0x7e446283430f01 0x1bc1ec817f0996 0x21bc25387d308e2 0x1cc0b989030d5e) (w 0x26cc48281a882ff 0x2f9c357886f0e0a 0xd0c03984a702fe 0x6c20d4c1731206)) (q (w 0x26520d8c4731112 0x1f4c3e6849917ce 0x6a403981731206 0x5cc238839d0686) (w 0xf8448b87da8353 0x1ebc0bf837313b6 0x2c54328812504c6 0x1a3a092c073094e))) (q (q (w 0x2ff41fd83d7092e 0x5cc00581251206 0x4960398781055a 0x1cac56281b91675) (w 0x25dc01b417f868a 0x32441fd80ff0bc6 0x1ebc1fa83450e56 0x5fc1a1876d082a)) (q (w 0x2ff45f3886882ff 0x241409284a50e7a 0x5fc00583470eda 0x98e56281b980e6) (w 0xd9e3e988031075 0xd9c55881b90135 0x1e040058007120a 0x21a20dcc26302fe)))) (q (q (q (w 0x1abc43788c5165a 0x1cac5b98263808a 0x1f143a880bb068e 0xb5c5f380d901a6) (w 0x5fc3c083fb0fa6 0x24bc2a240d380e6 0x34c3b682ad024a 0xfec3e98b350d22)) (q (w 0x34e039817f0f02 0x2ff448f83730949 0x5fc0dc83f501a6 0x6a4069c0730016) (w 0x1db415680ca81b3 0x240c3e9807301b2 0x32e3c0817301a6 0xfba06cc10b1241))) (q (q (w 0x1cf415d8363068a 0x1f4c3d783d30f9a 0x202c06583430eda 0x1cc0b980d31206) (w 0xd8c47788e4824b 0x39c3e6873d0576 0x1cc25380070686 0x5cc06589030fa6)) (q (w 0xee2065c12501a6 0xd0c3b680cb1922 0x1222069c7af068a 0x10544908c9101d2) (w 0x1e841a2872b01a6 0x12643e940d38196 0x1cc05d81b0824b 0x1bc154417f81a6))))) (q (q (q (q (w 0x6a602281af035a 0x9cc2ca810105d1 0x29241a58313046e 0x2cec0d6806f15ba) (w 0x1ab42cd8b3510ce 0x12420d8c04505de 0x1d440d881cf14f2 0x105463a41b98f8a)) (q (w 0x6a435a81b90f5e 0x1d4405d82e1055a 0x194459d80cb0f8a 0x1cc0698781162a) (w 0x10840b9817f020e 0xd1c0bf407382fe 0xd82039c07311ca 0x72c065c70f029a))) (q (q (w 0xc1c06540d3860e 0x37c22f81368197 0x41c35a80d30196 0x1cc3dd87af080a) (w 0x16dc0c240cb8726 0x12442188b1511f2 0x13c43e287510386 0x1eec3c0870f029a)) (q (w 0x34e1a28073008a 0x1f3425088cd1159 0x254482836710f6 0x1e043b6800b000e) (w 0x48435a417380de 0x102090c4a10f2e 0x2ad442a839f089a 0x1e843e287cd104e)))) (q (q (q (w 0x1abc333880b0c6a 0x22b20bfc0450eda 0x1bec5618363092e 0x5fc09087d317ce) (w 0x202c35786350cee 0x6b403781730f42 0x1c1a280d30396 0x1ebc08380730f76)) (q (w 0x6b2065cc310196 0x49a069c1cf012a 0x6bc0e781cb072a 0x1e0417281b08243) (w 0x2c543068121068a 0x41c3e287510176 0x32e065876d0f5e 0x53435381850155))) (q (q (w 0x1f143a8870f09e2 0x49e02287810f76 0x2f240b9c03f18c1 0x2b740d48073024e) (w 0x1e04037809d1676 0x16dc0908345035a 0x2c0038b150c1a 0x41c3e287510176)) (q (w 0x27602280cb0eda 0xd142c58a6b0f01 0x21ec437807100ea 0x30343e6873d0d5e) (w 0x41c3e287510176 0x1ad2038c0450eda 0x2414038807588ba 0x32c04e80d30da2)))))) (q (q (q (q (q (w 0x1112038c347020e 0xd1c06b87af00ea 0xd8203ac10700e2 0xbd43ed80d5080a) (w 0x5c409f80730f76 0x1d43b68161000e 0x1db404c834700e2 0xbec1da4071868e)) (q (w 0xe8c4be8ac280eb 0x237413a8b2e8133 0xd0c3c087bb16ba 0x1c439581bd00e6) (w 0x1e8458887d2813b 0x1cc3dd82110676 0x1c439581bd05c2 0x190439c40cb8962))) (q (q (w 0x307206ac38f0712 0x2b1404d8a6506e6 0x1e8406a813703a2 0x19fc065880109e6) (w 0x1c439581bd0016 0xd0c3c080df0212 0x32e03982a3000e 0x274065834309e1)) (q (w 0xa8c18187da813b 0x174a04ec09d0de2 0x16f432884310896 0x1db40de87af093e) (w 0x1ad4038872b013a 0x27435a40cb813a 0x1174085844481ab 0x105c06a82f30de2)))) (q (q (q (w 0x27604e876d0196 0x230a065c41701b5 0x1142c840d5808a 0xe022800281b7) (w 0x165a090c0450b29 0x1142434127808a 0x5c6022861c826f 0x162a0bfc0450c3d)) (q (w 0x1142c741b1808a 0x73e02283cc8373 0x1d2a108c045148d 0x11452142a9808a) (w 0x966022825886c3 0x239a1b3c04515f9 0x1145934393808a 0xed602284d6872b))) (q (q (w 0x6ca1dcc0451645 0x11415b41b3808a 0xf360228bd8856f 0x22920aec04502b9) (w 0x1145c543d3808a 0xf660228adc87af 0x2e021f7c0450f59 0x1145e04415808a)) (q (w 0x108e02287b28843 0x16e20c2c0450309 0x11464a443d808a 0x11060228b46887f) (w 0x10222ac0451511 0x1146474041808a 0x119e022896688af 0x382235c0451425))))) (q (q (q (q (w 0x11420140e1808a 0x11602281288807 0x1ad2094c1bd0721 0x4a45e483430ba6) (w 0xe460cc88f28253 0x142020c4ab0081 0xac45d440518a42 0x1c2437c843e88db)) (q (w 0x1cd421f447b8d6e 0x11ec64286c10ef6 0x1bdc1448b3088f7 0x1fd423d86b90e36) (w 0x11f65d0835288f7 0x1714309887d0342 0x11ea240c80b1676 0xb7c047834300de))) (q (q (w 0x172223dc34708e6 0xef2243c6b90512 0xb7c04b800b000a 0x2442383da877b) (w 0xec423883710762 0x1db41f8859e88e3 0xbac329448f8d7e 0xe343ea813b01e6)) (q (w 0xae41de838b0712 0x25c23d80050256 0x11c400587f105be 0x8042af40f38762) (w 0x1c6439586b90e4e 0x123c03783848257 0x3cc27484270256 0x23c037847303a6)))) (q (q (q (w 0xae41de82df012e 0x11c400587f108f6 0x15c16f408f8762 0xabc1744057811e) (w 0x3ce1e58434811f 0x4ae144807b04f9 0x26d20e9c763155d 0x2cbc342821f064a)) (q (w 0x149a16fcb15187a 0x2c5443486850966 0x48e0918a4085d7 0x962122c8890489) (w 0x216c57680c305fa 0xc4c0268314871b 0x2cdc17288248763 0xf2e1b98024877b))) (q (q (w 0xeca213c4a10de5 0x6f438d4471820e 0x41c06f8af088f7 0x16841a68312891f) (w 0x218224ac2ad1676 0x66c5e540e181c2 0x41622a81048337 0x12ce1b28c7f1015)) (q (w 0x6ea260c463006d 0x2fe43b644c39786 0x124c225822c898f 0x8b658a897b187a) (w 0x18341a982d11571 0x2cbc2dd818489ab 0x135e55686a70b3e 0x2ec2272c3e70b3d))))))) (q (q (q (q (w 0x21420044e7852e 0x4bc0cf44018342 0x196c248412f903e 0x4be1f4812f0923) (w 0x1242159c2fb0565 0x22414584e987a6 0x6e45d944eb87d2 0x19342e2840089db)) (q (w 0x8dc1da44019016 0x168418a88dd0462 0xe4c0f443159676 0x13c625089d4876b) (w 0x28b227ec1b90c45 0x840dd44ff88ba 0x107c2244021947e 0x142e5d682c2883f))) (q (q (w 0x1f4228ac1c90d99 0x1f2418a452985ea 0x14c617a834d05e2 0x20da29ac82f04e1) (w 0x23402f45438232 0x9c45df8111035a 0x6bc2a1853508e6 0x59402f45478192)) (q (w 0x3242a1854702ee 0xd3449f405f8a6a 0x151e1fa83de82ef 0x6ea2a6c05f08e9) (w 0x444138455d8896 0x159602f87b08abf 0x9c42b2803f06f1 0x6bc132855f0312)))) (q (q (q (w 0x1972132c54d00be 0x116c0dd437982c6 0x1456301887b0a2a 0xfcc29c8399091d) (w 0x1bc28a8283120a 0x63427c8161035a 0x14d40d78379068e 0x301a1bcc6030222)) (q (w 0x13e429a81af02c2 0x13e630181110a6a 0x62427c800b0f61 0x994301811106f2) (w 0x32132c05f0a9a 0xd221bcc341067e 0x9941c78bed131a 0x1741a44387870e))) (q (w 0x111227cc2650a6a 0x13e40ca4515882e 0x16640bf44f984ca 0x157e08584c48a9b) (w 0x2fb40d7803f1735 0x2b2c92b0fea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(4,14161666199),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,3033037473240267884638032850695813261940629518),(16,127008023109774),(17,1932094273424539674),(18,8892371093803142529206),(19,1117019163707261062),(22,75264524642104469267742834),(23,1058472920454586482),(25,136903090692231),(26,7637699726526800527495),(27,47834259308566),(29,66196436616743308373516302),(32,504460888599330892),(33,14362820694),(34,2312449737668424247267662166745110),(40,1035928528602734705),(41,1040418382992457758),(42,7637843847213172793483),(43,14698537099),(46,126456119214201),(47,14698602529),(48,972895730905170071),(49,10200817688),(51,269902968788146322503121567778),(53,16174653495),(56,131952066846832),(57,131956093378672),(58,3689704623304010367001),(60,43435675607057),(71,11437499269896189689875),(76,901329760518984575620118863948),(78,1080944732324888602),(79,16174530593),(80,100949475293838794884833294),(81,193521630437408),(82,13577348635934797389872),(84,1121528812796190873),(85,655389),(89,986406528108871734),(90,792721505079378060),(92,10670751777),(99,1117010367814778912),(100,14698135585),(101,64986330538815023928729714),(103,132506923622514),(105,7637668203529170501777),(106,32342455257716895141478406),(108,118211594100883),(109,1787947744971800582),(110,127006882013353),(112,284758551601791832739608313890),(114,465519862336850895076083253388),(115,8523413693780991590534),(121,103366404595865470422401039),(130,67796266542514527359498562536952971270),(135,481941788937347086),(141,8523382168583600005267),(142,1058470171944542378),(144,1823976541990764550),(145,968387731620216967),(146,8855491060922825105507),(147,1841990940500246534),(148,131953945624688),(149,166031557738513),(151,34155438280360359314530318),(153,65893320177534707198853134),(155,1012721393541430119660534218762),(156,1085496718316085297),(163,409868250168680467),(164,10551947481160811274251),(165,75259875432023019672190998),(174,143611321533501596293037899782),(184,222657816199244),(185,7969961800084342595729),(186,136905372819570),(187,517946396431884314),(188,14430126103),(191,224307083640908),(192,132506990280849),(194,47189622311702688609602414458645487642),(195,6715331001493094449206),(196,119861197521010),(197,55012028466727877189181494),(198,12214255649),(199,1504245711217672223),(200,1288047087694594070),(201,64987511373633969307369612),(202,136350046027809),(205,4243161012350258241551),(207,1288047087694561294),(208,1288047087694594062),(209,1540279456911474758),(210,3948013107173992423450),(211,9187564043223227007144),(212,71947690556316422744263195372386787346),(213,69520835506141546326319119),(216,1751918947952836614),(217,4243201546945994940445),(218,1085485721588998279),(219,5838725145),(220,1769933346462318598),(221,127008090284239),(223,747790745615525802462866235440),(224,1085482420772519966),(226,8120434713),(231,1012735900393213761052850970642),(233,517972787999858726),(234,1414162721943052317),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,124804368777350),(243,111234457600773039487164461),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(251,194621209362531),(258,10847144912192706764806),(259,113811735502881),(262,7637672702180257267848),(263,100066833784966),(264,14942272545964605792262),(266,5821333838919515698717910599196686),(267,136904701567183),(268,891425031574052344718624047174),(272,2040052),(273,1044962122311057585),(276,1585333595127021600),(277,69823103931107737904537631),(278,47756739199269914879983646),(287,10994736881380184383498),(290,1080966175754780784),(291,102266125508746),(292,70729835063185730297741448),(293,503677388429974213412066381604505008832546),(297,1657391190910009447),(298,1639370192847331371),(299,1085481322938507406),(300,31133529438102815655477258),(303,128452353101016640017219596),(304,132506923581626),(305,2170465433432160301288859185176594),(306,14429708321),(308,72845455256526777952116872),(309,72543223819644666194804872),(310,1085496167688167622),(311,391858252256043039),(312,1245217),(326,2150183024433192946639856491315210),(330,1396146124410241031),(333,72542080031429107800686726),(334,1085496718316462287),(335,16711876713),(337,2039922),(340,284757040001741422287091154976),(345,11289668611578869784594),(346,11289920813158069854226),(347,34456525915544701768908806),(348,14362787926),(349,517972787932479526),(350,14564114486),(351,100617327632498),(352,279804675270969081088132251676),(353,837769598330101906),(354,819754100241612915),(355,837768498751094899),(361,16644489368),(362,71032472508611135775236211),(363,517972786523103285),(367,297139765346391490695727956000),(373,4169450606049607680042),(380,1117024663345430560),(392,8783244030076981202545581972733975),(394,30225359365397191783038982),(398,490934144315301922),(405,8671010155020405497970),(406,8671010166567828144242),(407,5718887023599782453262),(408,1017933926738837618),(409,12765556775507206553623),(413,1058472920454709362),(423,4125801216374089959042716460785138797541392418),(426,1117024661197520928),(427,819698566112215071),(428,7583948832),(429,1117024662809133088),(432,15089702383366206349318),(435,50180385232885341968700090921890496518),(438,1468220762757849094),(439,1468229558850871302),(444,103915124400267),(445,9187518998982964994201),(446,1751943688038268943),(450,391843406298734606),(451,118211527262241),(454,2454436512343788666816305165557770),(456,981886983817388059),(457,1823976542863245327),(458,14351814606019314769930),(459,8043748803868984664179),(461,8523328107241766830103),(466,202317723697169),(468,12175256455500821782538),(469,12175328513094859710474),(470,12175328519691929477130),(472,1414163272303001611),(473,5866771763054372855950),(474,247603725516224686324409581583),(476,14351832620417824284678),(478,2213875031461878554650),(481,9150404803113427607606),(483,16443154546),(485,8892371093803142602934),(486,14942272559708702466054),(487,122414291183437625738649622),(488,1504246261309030414),(489,130869909538289826031460366),(490,1558308699096408138),(491,277331515976455218006417620998),(492,1072086299343593208859802615822),(494,2332729671694228797331117286088726),(503,145657469609199642671983077534381105168402),(510,1612415116274950179),(511,8892393620597304860721),(512,284756435538791053435712299034),(513,52174227224088951577941800193437548550),(515,573055446647536724749984978595671617896482),(518,916177787583101432530488442964),(519,136349911810081),(520,127008022773910),(521,120410953375858),(522,136122750940485778154724214206602305159174),(523,118211661160562),(524,120410684416114),(526,8782565638935489725668479102959648),(527,8043748798918967836787),(528,247611886318976968973818789919),(529,1837523629521952844),(531,71032915243979706371031154),(536,23623041056),(537,1540279456911474710),(538,1540279456911376406),(539,1540278906820018198),(540,118211392749710),(542,86744117171895457055744026),(543,450378656582459409),(544,3689619063158836879386),(552,1058466322848080019),(554,1837523628850413593),(555,15975330746489054158865),(562,190221619183690),(563,2028387050589462625693412484128774),(564,190221619118106),(565,143617366974359995321851920390),(566,517972784979329043),(567,127008760782983),(568,5866771764703640297614),(571,1666451723256750181),(572,1504258906229694481),(573,102265185058849),(574,96725207668329622987300878),(575,12618090910408166268998),(576,265738768441663502),(577,409871000759697439),(578,4243233078744013463607),(579,91282533294887400533901326),(580,43432857034774),(581,136903291977842),(582,23623041104),(583,596740297575290598434805014664),(584,28991684640),(585,15200662114419358433312),(586,517946396431958049),(589,194620672491619),(590,194621209395299),(591,10551929453568162258970),(592,129208120270962),(593,15705358563),(594,15436898419),(595,15705333875),(601,463918595677175822),(603,1612416766616289350),(608,3357699275819103510550),(609,1058472920723677391),(610,118207567519858),(611,8855274924974552252467),(618,1020098864020017434424349311008),(619,30225359252794556111101978),(620,1621361844068098088),(623,8892371075658583056529),(626,5302231072),(627,1085494517749325969),(628,30226097185608998855106574),(629,4169414564054086975519),(630,212942008510136900825406062598),(632,8671014676762847412338),(633,43432857034778),(636,1117019165855006753),(638,1472695771055865862),(639,136903627546777),(641,1062978720179241074),(644,1062978719843696715),(645,3772978850558844670281758849253512),(649,269902968788123804504984715298),(650,972895727079546994),(652,1085496716772851885),(655,1121528264315601077),(657,134154512908402),(658,136351924568119),(660,136354877718583),(662,777460802746692386378156949544),(664,9149850803176737030150),(665,1121528814205984944),(666,14429511713),(669,136351656951841),(670,950359589014364275),(673,120410952949907),(675,113813010653326),(676,134705409581170),(677,842271545871089778),(678,30226244885672274507923490),(679,6107578394),(680,16712114290),(681,986406529451376754),(682,981903480452595827),(686,127008023109721),(687,118207768846450),(688,1058473471284658290),(689,1040451375187288179),(690,936862532550877217),(692,136355884990579),(694,972895729294139506),(696,206716307021912),(697,1121530462131118290),(698,16712007794),(700,136904768684149),(710,968389382498607239),(713,14315123789751604543522),(716,15089887040847405711394),(717,3449143),(719,655392),(720,3547451),(722,132506655146153),(723,1121516168412782707),(724,3186959),(727,2211005499581924213504224828604426),(733,3514653),(735,136349106503713),(738,3514655),(739,409860003831472150),(740,91282533294887394091450382),(741,14647165183078376472610),(742,14794739135668052885538),(743,3187043),(746,50180425894264476946820392258879422498),(748,11031603344631304355874),(753,17594266599438),(755,56628540162062),(758,282280554095039643588122443794),(761,409871548636438542),(762,1292563332980850710),(763,3547447),(766,3383611),(770,16711999641),(771,247606446115881701997610811420),(775,113260302041103),(776,62127709061152),(777,3547457),(779,247615514129579597171806781446),(780,3318087),(781,3318091),(786,711649014735487006),(788,3187019),(790,1035908187906162790),(791,56825306493165181198278796),(793,3481935),(794,3514703),(796,8892168412026620747834),(800,129208120189042),(801,3449175),(802,3514711),(803,517972787932512298),(805,65289927034731647728173070),(806,3514715),(807,136904365719666),(811,1771058585456223633422),(812,1080944184179867760),(817,136350046289950),(818,3449191),(819,3481959),(825,409871001766641678),(826,3416427),(827,3481963),(831,1117024664419754118),(833,1116972981198831736),(835,1040445877024596103),(836,1053922586415644778),(837,2213875027614258954266),(840,3416435),(841,3449203),(848,128107601912018),(849,15436406921),(850,98968060395688),(851,720928),(852,1035947773277192231),(853,48382538547232),(854,420),(855,424),(857,127558852329543),(858,136355549462640),(862,86441553801710807428620317),(875,136905036890226),(877,124256962101362),(878,684627416971264024),(883,1117022462577901683),(885,74962256307208068395270259),(890,120410953359474),(898,127007485730958),(904,120410952876146),(907,8634116677871190278351),(918,124257364779122),(921,819735405792378934),(923,837749804301860922),(926,1080990366620844071),(928,16107610289),(930,981864992377716826),(931,66528037437472),(938,1058472918307479666),(939,8338910223695174844530),(951,1040455773166624883),(969,1017933924591100018),(971,129208119771250),(977,9150670557277918281843),(979,936862535235395729),(981,70729761325728686972256298),(984,981902926334279795),(990,1121525511442636914),(995,1040451924943102066),(999,136904365981810),(1004,16711868530),(1007,16711360626),(1008,1639370194860736556),(1009,1504246261309063238),(1010,1117010917302984855),(1011,1058470171944542394),(1012,196819561537571),(1013,113813010628689),(1014,13893189774),(1015,1058473471284396146),(1016,8080637785666051260531),(1017,1121528813870399705),(1018,10604478497),(1019,113260301500449),(1020,86447346669393529881427990),(1021,8080511648040630501465),(1022,1058472916629209118),(1024,1117024663345430617),(1027,1085494517682217105),(1029,428),(1030,5906235424),(1031,8671010166567827783815),(1032,1080950781651853342),(1033,32438948806682),(1035,16711876807),(1036,119310904770702),(1038,544997684231667760),(1039,3547423),(1040,1360143716006101034),(1041,71032730740470033236230158),(1042,17594266632214),(1044,109412029908202684592807978),(1045,114363101986887),(1046,63779392733266),(1047,14429659271),(1048,846820507706706249576388157522),(1049,10551947470165694996494),(1052,1085494518420791410),(1053,1360145915297792014),(1054,1117010367815032890),(1056,1085494518353682546),(1058,8043712770668483002454),(1060,129754990026866),(1061,132506923630800),(1063,136904768675993),(1067,1080977170870444062),(1068,3514721),(1069,58827899101234),(1070,14315218391732058390562),(1071,31133049948876931300982798),(1072,517973337956999210),(1073,549957784193497929607120731413282958934050),(1074,136355146809450),(1075,3416379),(1076,3221569574),(1077,1040449725382910154),(1078,1117012560395837527),(1079,3481903),(1080,56826525286097205461726659307928371206),(1081,65894058065284569856688170),(1082,12281397278),(1084,409875398806208543),(1085,56628540211214),(1086,3547439),(1087,7600896314770914394139),(1088,70730646787462470421659686),(1089,1117010367546597430),(1090,3247018814125625311254),(1092,8855274911783164182555),(1093,824245053740441745),(1095,896339319089276680710371368990),(1096,4169360520860974448654),(1097,3416411),(1098,4219253764885110406635521900691482),(1099,108203325485551235583762470),(1101,132505043845255),(1103,1035930179346415677),(1104,7464223873909382567507512227364898),(1105,1558295504352665631),(1107,8633787858466026315806),(1108,136351925583930),(1109,113812741693455),(1110,1040455772025569414),(1111,136355548889143),(1112,886435798775119776134854410298),(1114,8486340030308973068315),(1115,50032946708506),(1116,16175014064),(1117,6494024117452704669832),(1118,120906233092572646318964786),(1119,1504264403250921486),(1120,119310971953294),(1122,1360145915297710094),(1123,136355146186807),(1125,1116994970223206443),(1128,63779392602162),(1130,1612345298024710199),(1131,129207784136843),(1133,129207784038539),(1134,32989308600346),(1135,202317723697256),(1137,132506923581610),(1140,7969714102104837243027),(1141,1040455773166420102),(1144,1058470170803519626),(1146,132505044304014),(1148,3959816221),(1149,517972784979566618),(1151,517963990832963606),(1152,1657439569421631536),(1153,1058466323049865370),(1155,127007553347726),(1156,118761685901462),(1157,8120885280),(1158,8634112156672665083962),(1159,1040455773166624934),(1160,968389382498336903),(1161,136903694622889),(1162,1058466323049431179),(1163,14026743895),(1164,233649442471950),(1165,126454441230369),(1166,1072131036055869354087543136306),(1167,1058466322915647686),(1168,14430126230),(1169,819734300642762767),(1170,716158662482206859),(1171,846816880043695580120248672326),(1172,7583793184),(1173,10604380193),(1174,247615514018881117781284241414),(1176,7505387856700126030729720984199195),(1177,1121528813870252205),(1178,1040449725517127830),(1179,508963937866612768),(1180,114363102093451),(1181,126455716831366),(1182,136354139668508),(1185,1058466322915647623),(1186,202317723697231),(1187,128652524994593),(1188,13208413754460270772294),(1189,136904701575337),(1190,10551947481162623221791),(1191,1040455772629557383),(1192,86446239810705903323439126),(1193,193522167373856),(1195,11585037213481465954335),(1197,1058466323049701515),(1199,12322934004626561294410),(1201,1121528814205984976),(1202,299615947582513081169580752914),(1206,1085485721656361110),(1208,1080967826968477808),(1210,1085496717980942542),(1212,119857371365409),(1213,62128313196576),(1217,33853944681719847509622818),(1221,132506655146199),(1223,127008090284182),(1224,1288072926284996630),(1225,16175169735),(1226,58830449360938),(1227,1010270902122921203043815292947),(1228,103366957998188231465033759),(1231,1639371844329496620),(1232,14905514202091300945954),(1233,168229171781655),(1234,13318999609771288756258),(1235,1121528809910419486),(1236,8892037792791872520332),(1237,1085494518219423927),(1240,136905036882101),(1241,15503999142),(1245,132506923491538),(1246,136905372311697),(1247,16175161561),(1250,63475173277808086433841299),(1251,1080977172481056822),(1253,118761684885527),(1254,1666466566462398514),(1256,13651113095329265180691),(1258,1044962122311057576),(1260,12618090908207934595091),(1261,136904701657295),(1262,127558852821209),(1263,136905372786904),(1264,16712007861),(1265,226506979254304),(1266,136905372663977),(1267,7969754636150751019153),(1270,136905372819688),(1271,16712007797),(1275,120410348306460),(1276,711649014735487009),(1279,10551929453568162258958),(1281,515045622238861879591110434838),(1282,1058460275534078091),(1284,132505581248714),(1285,128653464518689),(1286,837768498281513018),(1287,851282596369686674),(1288,16175161520),(1290,972895730905047175),(1292,128653061865505),(1294,118211392708743),(1295,100067437764751),(1296,355814609279770649),(1299,1504246261309030431),(1301,132505782657231),(1302,16711876789),(1303,136905574121681),(1305,193519348719648),(1306,10551803340134145040398),(1310,8634058125027579117706),(1311,1040449725315334286),(1312,968387729405624455),(1314,1747451634491203618),(1316,1819509228529131554),(1317,819754099772031030),(1318,136905372819687),(1319,262466865186225991416331493382),(1321,7637771781922016583734),(1326,986401573326790715),(1330,3246987262537337356302),(1331,29922832695026112912244742),(1333,117276946786431952537042978),(1334,810742502202261534),(1337,15638126742),(1339,129207784399021),(1341,166029477363753),(1342,1117012564556595289),(1344,132506923630768),(1347,8634112154473641828406),(1349,8892141388778314014750),(1350,132506923434153),(1351,136903627563161),(1352,134156593750204),(1354,1630362445917470779),(1359,927841589400092687),(1360,120408737497116),(1361,8855419042361449373723),(1362,1117025211356913779),(1368,129207314800782),(1369,950361788171845811),(1370,13208337187767973437495),(1373,132505043984519),(1374,1116991675178483832),(1375,129206508961931),(1376,517946396431958042),(1377,13355924648408021327914),(1380,124806650757288),(1381,98967590600871),(1382,6125540270295956658547411164413986),(1385,2040017),(1386,56826413324833400894414988),(1388,120410617364555),(1389,136903627317398),(1391,968361341193633816),(1392,1053941280395296874),(1393,98967926169768),(1394,1035941176207327271),(1395,927827290380279867),(1396,47455983799181518172184717),(1397,1053944579600334891),(1398,58827899101210),(1399,1035926881885814886),(1401,1117019163639873575),(1402,1085495067438088337),(1405,12322888959833657655327),(1407,136349978919002),(1408,175929444237344),(1409,11437373171306787553299),(1410,132506923434160),(1411,222109200908327),(1412,91282533493061179851276302),(1413,72543223797119520225738892),(1415,50180811265012609464716475012393287714),(1417,8120885328),(1418,413),(1419,91284894117785883143143462),(1421,16712081643),(1422,1058466322915647503),(1424,119858982232154),(1428,8043618185727237677083),(1431,4026925088),(1432,32438814507037),(1433,112443752355270242096021554),(1434,416),(1435,32989308665882),(1437,432),(1439,891425031574052344718489354278),(1440,16711999704),(1441,767614100285683726121861111835),(1444,8707921659766498492554),(1446,503637843795665278203456558679590902759458),(1447,1080983771161509969),(1448,4126065276321770656246495541122595498989338658),(1450,129207314800655),(1452,136905372336273),(1453,1414189110893436978),(1454,409860003831472142),(1456,111829881547431942942285874),(1457,16712007879),(1459,299614436646806670544692674594),(1460,936862535235256395),(1461,7969934780135845838996),(1462,136351656935452),(1464,132506990731409),(1466,62870046285209169762017416),(1467,9150571414852989083675),(1468,132506654736529),(1469,75264229273503114548084790),(1471,13208332681419566997559),(1473,435803256506617749804300730504),(1475,1121528812259319953),(1479,287),(1481,11807033199946923212832),(1482,1771058585456223633425),(1487,136354073067610),(1489,100066162319390),(1490,136351656951838),(1492,58827831918618),(1493,202317723697232),(1494,6678442016945168629896),(1495,1117021362931564587),(1496,1085494517749383337),(1499,7969808679346547925142),(1505,129207314882767),(1507,9150666037728257966112),(1508,1777696),(1509,63228026216474),(1510,136353267761230),(1511,1116992775227015336),(1512,103915124400186),(1513,1080962878159519856),(1515,111829881506892948957519927),(1518,12765628834200420605963),(1519,13208386729564038815799),(1521,927843788423381007),(1522,12765664862997775466522),(1523,1080992565912535083),(1524,166033839439910),(1526,10604445729),(1527,103367400792108542871592982),(1528,1085462078800461854),(1529,9150638968851158327395),(1530,92487031332919954129707026),(1531,1116994972370542650),(1533,86871620321313),(1536,131955220398129),(1537,129207784562827),(1538,837767398367150230),(1540,1022435325195247754),(1543,9150287688078612226075),(1546,1288047087694594065),(1547,6493965560761608634401),(1548,16712081624),(1554,203417369329699),(1555,129206508986507),(1557,5792966772361025167496),(1559,136905372786864),(1561,1085496717980688557),(1562,1085496712611577990),(1563,1712160),(1565,127558852821201),(1566,62129386946608),(1568,199018785882147),(1569,1085497266461343889),(1570,190229135450138),(1571,14362001441),(1573,16712081623),(1575,132505043869831),(1578,11142914413086481104910),(1579,8043708259925788049435),(1580,5301854225),(1582,463914196288331787),(1583,7932807100959110078600),(1585,1080977170870697999),(1588,119856431841329),(1593,8486322015906839584791),(1595,1080966170586767418),(1596,196819494387753),(1597,66526292607008),(1598,11142315362309506523184),(1600,14905446625006609326090),(1604,5903674260600472608903),(1606,104576326557677776622018591),(1608,131951999451169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15944fc810b0a29 0x2fb422e85350312 0x145440b85548a2b 0xe1c27c8bed08ba) (w 0x6221c3c05f04ca 0xe1c0dd805f0ac6 0x17e1328bed08b6 0xfc37a805b16e9)) (q (w 0x104c2a980d913f2 0x2fb429a81af02de 0x36602f892b0fea 0x152c0b380df0195) (w 0x2fb402f853513f2 0xcd40cb40cb8fea 0xdc402a426581c6 0x6bc06c80cb0312))) (q (q (w 0xc82065c92b17da 0xb161a180d9858a 0x2b544fc816b0482 0x6bc0fa806d0672) (w 0x1fd45f6805f0a6a 0xb12036c0cb1256 0x9060d7805f04ca 0x90208bc11713cd)) (q (w 0x5ac00580cb067a 0x90602f8bed0fea 0x80448d84730ac5 0xe3c08b818d10d2) (w 0x24ac3fa8bed035e 0x22ec05882830196 0xf4120822f00b2 0x6bc0b58265001a)))) (q (q (q (w 0x24ac3fa8bed00be 0xf462f400d80da 0x27e40b38265001e 0x17c29a81af001a) (w 0x1b449587f517da 0x27e422d8172801b 0x1fd4495800d00d2 0x17c1a2853517da)) (q (w 0x3e1f482de801b 0x2f3a02cc2f315bd 0x1ccc17986dd15b6 0x1640f681eb03de) (w 0x141a02cc3470e66 0x1ac28b8247076e 0x1b944bd86f080bf 0x342bd884f0896))) (q (q (w 0x341ad8a7300db 0xd8c20f81888197 0x1ab433282010976 0x219442786ee822f) (w 0x12ac18a834b18fa 0x32c02f8a73022e 0xbc4179813f0026 0xd1c5208b3b10fa)) (q (w 0x47c0d68165068a 0x17e02c8091039a 0x8c403a882f0dbd 0x1d843b3873111ba) (w 0x62c36f40cb801a 0x1d9c065832700ea 0x3402f87610e62 0x6b409f8a41068e))))) (q (q (q (q (w 0x16404881cd023e 0x594520818880bf 0x47c04881cd035a 0x5941c1841f00eb) (w 0x2440e6811f035a 0x1f2c47d81888197 0x6b409f81650196 0x47c0488a41039a)) (q (w 0x5ae1db88f0822f 0xcea0c5c189094a 0x45c0c58383083e 0x7340d6816500be) (w 0x16408f80911482 0x32c3b44117868a 0x16402f8347022e 0x202c1d1802280bf))) (q (q (w 0x112401783fb0efe 0x1de408f8383083e 0xd8c0b588808047 0x80403a841f094a) (w 0x1d743ba80230efa 0x6b409f816500be 0x164048811f1482 0x8e1a28347039a)) (q (w 0x1c202cc3f912d9 0x2c2414180590516 0x2cec43e83b711e2 0x150c1a384c5094a) (w 0x4641d9809500de 0x9fc0fc841080bf 0x1c459d887d0516 0x1d608c83b300de)))) (q (q (q (w 0x1d402c8a1f0821 0x17c08c83b3068e 0x65a011c3450046 0xe642bd405985b2) (w 0x2c4297857a80bf 0x1f9203ac05f015e 0x2460118925068e 0x73421d838f0325)) (q (w 0x2c64928069011a 0x2340e680750121 0x1d601180b100d2 0x34072832306a9) (w 0x734005816300d2 0x2461a389250222 0xde205ac7410169 0x24402f80af1226))) (q (q (w 0x2c403a80b501ca 0x24940b180690222 0x734011800b011a 0x11f402382588017) (w 0x21f458a860d10d2 0xf4c59d40239676 0x3420d405f8516 0x1dac24588c680eb)) (q (w 0x28f2048ca0b068e 0x142c04840af8702 0x59403a8347068a 0x70c38681af1912) (w 0x282c08689470072 0x1405740759432 0x4fc0bb8074800b 0x1dfc1a3876b1912)))))) (q (q (q (q (q (w 0x6bc50c8947068a 0xb8c18940759416 0xdf42c98a6b0462 0xbc4177834d07b2) (w 0x564048c87d06a2 0x2be59d8b3510ce 0x2cec59a88670121 0x1dac1a2877f0f3e)) (q (w 0x1d343e18a0b068e 0x2c0c1a684408163 0x2cec2fb80af0162 0x1dac3e1874d0f3e) (w 0x282c1a2877f068e 0x2be3dc800d188e 0x283c16182db0c5d 0x2d6098820c8163))) (q (q (w 0x1014156814b118d 0x2d431785830a46 0x1dac3dc80af0012 0x2494074808d0efe) (w 0x1a240b180690162 0x311c1a3834500ea 0x1c3450581af001a 0x11cc50c89470386)) (q (w 0x123a03ac1c30e1a 0x58406f862f014e 0x16140568536811b 0x1f4c0468ae91706) (w 0x2cec1ec82830516 0x41c06f847100de 0x1dac3bf80750176 0x70c3868347068a)))) (q (q (q (w 0x1d345058a19128e 0x153a03ac1af0f86 0x2442046c8251396 0x54441240a7822a) (w 0x6400d82ba815b 0x13402789948037 0x2be10d8a7a809f 0x1eda058c497096d)) (q (w 0x2b32022c743008a 0xc9c1a940b5864e 0x39625089748197 0x202c2f1864501e5) (w 0x293c0d040f3901a 0x19342e288b717ca 0x28c40041179016 0x47e03986588233))) (q (q (w 0x49a08cc1190d4d 0x22dc21180f701fa 0x2f72098c6a707ba 0x58640581310c9a) (w 0x1d243db8c7307b9 0x5c458341638e4e 0x21b443c872e82cb 0x5ae021844f107a)) (q (w 0xa020bbc4251259 0x2a420c5c1d903ae 0x12320c9c3c7067e 0x65e3d287db07d2) (w 0x21920e6c6bd0e25 0x5a44e241eb932a 0x7b620c82bf0212 0x1982106c2850839))))) (q (q (q (q (w 0x1f2210dc49d024e 0xf2423442418ae2 0x7cc14c42478b3e 0x28445488b710ad2) (w 0x2af2132c517154a 0xcfc1a083530272 0x22a209cc2650646 0x7c339429982ae)) (q (w 0x21cc1d182c901aa 0x143428e877f141a 0xf1429b8b051762 0x114c0bf42bf8ef6) (w 0xa1c1f282be8587 0x1dec1e9859f0506 0x13cc4a8883302a2 0x62c40585c5078a))) (q (q (w 0xafe59d887d0112 0x311c23d84051145 0x2cd444982bf001a 0xbd410242c58332) (w 0xa1c00e81b90bae 0xeb400f818e803b 0xc3c431861b0242 0x7446282058502)) (q (w 0x54c0a78287050a 0x1394279895108fa 0x1ed44bc87790f7e 0x21f4044818b058a) (w 0x1a442e286350c26 0x66459a880b1676 0x682162c3c50962 0x91e40585c5048e)))) (q (q (q (w 0xf1407281a51415 0x55c0cc800d188e 0xb140cc82bf08f6 0xf4c143852c834b) (w 0x2c8417080890472 0x1ee459a8b3b10ce 0x1ed43a183c501ca 0x6644bc87bf0ef2)) (q (w 0x183a0d2c2c5034a 0x6643ba8b5d16e2 0x201c5e842bf8a2e 0x1bfc21f82650d82) (w 0x6ce3bd87350366 0x1bc51f8bcb0085 0x55c2e38b5d01d2 0x69415f81b3058b))) (q (q (w 0xc9c1c989a08367 0x255c57682b1054e 0x1e7c59d8b5d0b42 0x1cec3ba8c570f4a) (w 0xafe0d281990f36 0x31c16fc3f70e2d 0x1dec39a843f0d82 0x4c2187c1b3057e)) (q (w 0x10c23b8405184a 0x3a4037807d147e 0x2cd42e38b5d0d22 0x69418781570962) (w 0x1d820d9c1b3057e 0x157402142bf85ea 0xc5644a83e0861f 0xad615a83930be1))))))) (q (q (q (q (q (q (w 0xf2a19ac1b31071 0x31a19cc3f31456 0x77c4874335866a 0xe0e43c804286f3) (w 0x6ce0d983351072 0x171c16680bf0569 0xb360cc8348856b 0x1b2210ac2151065)) (q (w 0x1d0c14e843f05be 0x1bc46242df8f6a 0xcd626583e103f2 0xb7c0b5c16b0d4d) (w 0x6940d987990332 0x6ce0cc87f6834b 0x1d1a0d2c1bd0349 0xe1e3c082df87d2))) (q (q (w 0x51a1c7c7750f0a 0x18a41d5c2390756 0x4c42c98acd09da 0xbf4180832710fa) (w 0x22dc03e80830606 0x17c49485c71676 0x1e6c39d87a50516 0xb8425884830f42)) (q (w 0xb7c3dd43ad82ae 0xe3c1d687990f7e 0xe542c943ad834a 0xd640d286b48767) (w 0xeb61d683b7979a 0xa4e14983f10925 0xf7403780210085 0x1cd41e284b10bc6)))) (q (q (q (w 0xf1c0ce805e878f 0x10a1e3c7350ef6 0x1bc03e8a3f0262 0x20940d0813181d2) (w 0x12c440585c5078e 0xf1e39a877b078a 0xf2622581bb1079 0x6943bc83c70f01)) (q (w 0x1bc53243c7875a 0x112c36a881907e2 0x2d7409885c68797 0x4c60ab83c50962) (w 0x112c22781bb0085 0xf1c16283ac8823 0x1bc1f28906858b 0xeb402f83c78e8e))) (q (q (w 0x1eec3df87b50e86 0xb160de82c5034a 0x2d741d6c06f0041 0x2a8c27987a08833) (w 0x1354295441d834a 0x120c3c2441f87d2 0xeac1c9443b8f4a 0xc9c0f485d50c36)) (q (w 0xa2c03e82fd0602 0x2cec45b887d1252 0x1cec3ba8c5716ba 0x66421d83590f36) (w 0x1efa1d5c2e10962 0xedc1d58b4f0e8e 0x19621d5c1a5083a 0x274250894f1806))))) (q (q (q (q (w 0x2bb415a8214813b 0x2a8c04e87d31752 0xb8425887810ea2 0x8561e486a6813b) (w 0x6c445b867b04a9 0x1f243ac88a1159a 0x24a419382d10516 0x2c543428b3b10fa)) (q (w 0x185c0ec8318856b 0xf9412083150bda 0x168445b8229089e 0x2c5434e86511676) (w 0x3dc15a8301062b 0x1f4074833b0086 0xb44193806f0106 0x55c4948b5d0b8e))) (q (q (w 0xad617084b1042a 0x2bc19383250001 0x2c044ab828b10d2 0x184c43e85a1175e) (w 0x12c43e487d71676 0x3dc18a400185c2 0x1bc0748a3f0086 0x171c17e8301064e)) (q (w 0xa2c240808300fa 0x8540ab80011252 0xb140d2809d056a 0xed2000c3ab05c2) (w 0x2762f68ba90e9a 0x85625584ad0a4d 0x1efc14583c70901 0x8e456642b58f76)))) (q (q (q (w 0x1de415a83aa858b 0x22a4000c1a50002 0xeac20c8382834b 0x6f40008b9f034a) (w 0x8bc28d85028003 0x7e41048be91596 0x1b020d2c7970eaa 0x812104c77518b2)) (q (w 0x18d40a9814f003a 0x21f40c585e31016 0x13cc14282871676 0x1b1436a86cb09ca) (w 0x82430784810512 0x12c40cc8b350d22 0x7600084ef08c2 0x7600e851716e1))) (q (q (w 0xe3a102c4f30f49 0x1a1420f4209803a 0x12c41938b15056b 0x1f6c30887db0eb2) (w 0x222218ac7db0516 0x4279819908e6 0x7418a82df003a 0x15644e843158412)) (q (w 0x6c40bf88250182 0x1a442c985990772 0xfb4041807d064e 0x24a459a82fd0602) (w 0x1e9419dc74700be 0xc543d0879b0e76 0x33c00ec209003a 0xe7431b88be8413)))))) (q (q (q (q (q (w 0xc56145882307a6 0x1cd43bd819917c6 0x1284104878107d2 0xee442e43ab803a) (w 0x1a7443e82410316 0x2cec07e8287050a 0x3cc2798481162a 0xc52079c44f0112)) (q (w 0x1f243ac87db07d2 0x3cc02143158112 0xc5400086410f8e 0x8241d5801d0942) (w 0x183406582b48413 0x2cec43e81a48197 0x7410480cf0f42 0x7610487a5057e))) (q (q (w 0x145c1f985191691 0x4067c057075e 0xf9419741a5803a 0x1bc3f6420980de) (w 0x1d643e483af00be 0x69400e80010fb6 0x1d1c03787ea856b 0x1dec39a878100be)) (q (w 0x250c10482d4857f 0xebc039811f0fe2 0xf9458e407380ae 0x1cc14587470902) (w 0x130c021844f057e 0x740d282b5075e 0x400e832d0002 0xfd41ed401d837a)))) (q (q (q (w 0x262c41e407386e6 0x2b9a0d2c4a70d4e 0xa0c2408b2f0112 0x129c26e8c3b0a72) (w 0x1e020d2c01d034a 0x2222104c77506b2 0xad60cc84f30146 0x1c0c43f8ae709ad)) (q (w 0x194415a879b0e76 0x6941048199162a 0x664064800108e6 0xab40ea41a58002) (w 0xad63c287710e26 0x18342fe8baf062d 0x1e140a283291602 0xb561c38774857f))) (q (q (w 0x1e6c39d833b0f41 0xfdc1b98334862b 0x1d643e484570daa 0x2cec43e87d70f0a) (w 0x77a196c01d094e 0x253c02b890f0236 0x10c485832c8237 0x7425381a50236)) (q (w 0xbd415e41df8002 0x242c021432f8376 0xcb40ef832f066b 0x2ebc05a41df834a) (w 0xb443e487590f0a 0x47c14589291216 0x15c25882e1129e 0x2cec43e80430002))))) (q (q (q (q (w 0x129c0d281df0ede 0x11cc15a41df803a 0x242c15acb3b0b42 0x43b7804303be) (w 0x6f40d2801d094e 0x77e20989aa834b 0x1e943c28b7709e5 0xcb60008199032a)) (q (w 0x104c08d8c091269 0xffc240411b80ae 0xf6c037850d097e 0x19d41fb83df152a) (w 0x265459a86d5073a 0x1f2424b8baf087e 0x743eb87850eb2 0x1e4c4a78682865f))) (q (q (w 0xafc49e438780ae 0xcb41c3832f0fb6 0x6640ca81a50002 0xca41de42bf803a) (w 0x449e832d828a 0x1dc43c28199032a 0xcb43b84195857e 0x77c06342bf927a)) (q (w 0xea197c1a50002 0x1dd40cc841317c6 0x22414583d2870f 0xe1c02182290cb6) (w 0x1dd4197878107d2 0x40d2877b0e6a 0x77c0004229832a 0x2b9c57641df834a)))) (q (q (q (w 0x3cc3cf887f065f 0x10c239801d0332 0x40ca822903be 0x222421e8a3483bf) (w 0x1d443e283878e1e 0x664044803b07d2 0x8e4145868a8757 0x1e7c43f8ae70f42)) (q (w 0x104c23981990756 0xa2c58789288757 0x1e7c3d0887d0472 0x3cc59d879b0e76) (w 0x425883ab0086 0x6540d282e1003a 0x3ce0de81df0452 0xddc37a88410049))) (q (q (w 0x3ce07982cc804b 0x3cc000811b0669 0x1d4208dc1a5032a 0x27e20cac1d717d2) (w 0x2fb43fa820703da 0x15c0d281990236 0x6166800101e6 0x1f6a079cbc90375)) (q (w 0x1f243ac87a509d6 0x1e045f1805e8237 0x6960cc877b0e6a 0x11f40c583b91489) (w 0x13cc19741df8342 0x9c06b87b083db 0x1c3d840d79242 0x17144a880e901ae)))))))) (q (q (q (q (q (q (q (w 0x6640b540d79016 0x91a06bc00101ae 0x35c3b287611652 0x1e8a06bc80b0c9a) (w 0x13b2114c001094a 0x13cc02780bd038a 0x31c00984290912 0x1dfc3ae890d00ba)) (q (w 0x71639a87750f0a 0xa14462834b0719 0x120438687130e12 0x22445a814502a6) (w 0x21f4000819909e6 0x21fc0f642479676 0x71412381990f3e 0x35c23980010452))) (q (q (w 0x1ee4044810e81af 0x14945e684830f6e 0x2db2087c00105c2 0x1494239832d05c2) (w 0x35e06b8229021e 0x43e3bc839108d1 0x17421f8c4f0d81 0x22a43c287350ef6)) (q (w 0x7b606b8001038b 0x265427a814707ad 0x91e2e38b5d002e 0x91c1ce83f307bd) (w 0x2cd445b806f0cea 0x1f5c0ab8b5d0932 0x148400087bf0fa2 0x20cc6348480865b)))) (q (q (q (w 0x171444d806f0126 0x4196805d1016 0xcbe0f6822901ae 0x91c1ce8c3707bd) (w 0x1bc59a88b70cea 0x2ca43b58a870266 0x40cc832f0eca 0x7b411480d70a42)) (q (w 0x16841568956848f 0xbd4196432f9676 0x7b4123822901ae 0x1f5c5d78994848f) (w 0x19ac1b18218865b 0x1bc02581b107c6 0x20940d080fd01ee 0xe74504804316ee))) (q (q (w 0x17143ac87c90a42 0xcb435686651016 0x43e887d70932 0x10fc62786ce8433) (w 0x1dac3e1874d00ba 0x4c18184ec865b 0x24c21bbc42900ba 0xaf4543844307f6)) (q (w 0x1bc0cf80e906ee 0x53c1f9837107c2 0x1a4c40585c502a6 0x1721bbcc410d5a) (w 0xac4276438d8246 0x2a840ea83ab8606 0xe345438995047a 0x20940d0801700de))))) (q (q (q (q (w 0x202c2e2842906ee 0x7566208b3b0b42 0x75411ec9530085 0x7561968b150ca2) (w 0x7541ce8a090479 0x19d417a8b150ca2 0x91c10c8001166a 0x35e06b822903da)) (q (w 0x22a402880930719 0xa4c3608209018e 0x43c28781162a 0xb7c551405181ae) (w 0xc52063c19918ae 0x46c063c0c709e6 0xb841ad41d581ae 0x86607b811683db))) (q (q (w 0xc42091c1230cfd 0x2b0407a80490362 0x86402181230ee2 0x55c5ae801700de) (w 0x1f243ac87bf0ff2 0x202c2e28b3b0332 0xe5c11e4123878a 0x8a658a865100ba)) (q (w 0x94c192832716cd 0x2ca43b688b706aa 0x1da43b387310eca 0xbd40008b150d0a) (w 0x75400081230452 0x14602884ef01ae 0x48e25287e70235 0x12943f380d70411)))) (q (q (q (w 0x13b20eac00100a2 0x77c0a9814f05f6 0x4c2448c6309e6 0x18340cc82e100ba) (w 0x21f440585c5162a 0x1f143a887a11676 0x4641ad81df8852 0x458a86510f42)) (q (w 0x1e6c39d833a8233 0x464104c74707d2 0x75406b80510246 0x14425287e70002) (w 0x31c16a40518002 0x5aa063c0d70236 0x35c0cc867f072e 0x1dc2063c0c70002))) (q (q (w 0x4663df87d7065e 0x255c03e88790755 0x1d9409985c70036 0x6643b587690e62) (w 0x22a408c8b3b0b42 0xbd40008051018e 0x14406388a90232 0xe3c0ef82f8818f)) (q (w 0xe3c08d82090236 0x35c1ad80d70002 0x9e42d789948233 0x24a417e830100fa) (w 0x243402f8253112e 0x1e143bf87810efa 0x2c54342877b0e6a 0x48e00086ad0cca)))))) (q (q (q (q (q (w 0x1f41928c790b5d 0x1264494899509ee 0x1f5c3ed8baf00be 0x19943e487590fa2) (w 0x11cc12241338d5a 0x1f043a482c482d7 0xac440941d58f96 0x1a041dc81b104aa)) (q (w 0x1fa425685990b26 0x1f40ea84cf04a6 0xc9c24089e30602 0x5ac494828b064a) (w 0x19fc00981230266 0x199458a868505c2 0x19d459d887d0d5a 0x11840008199166a))) (q (q (w 0xbd43b44123878a 0xc9403e85ae8267 0x17c12981fd132a 0x2a1c44b8aeb06aa) (w 0xf14342876b0ece 0x4cc26787e9162a 0xbd400086ad0cca 0x48c45482b50d6a)) (q (w 0x118406b80510232 0x9641314051818e 0x13dc4cf8994818f 0x1a0434c8b330612) (w 0x1a4c19283270b32 0x96c27b40d78d5a 0x12c0904119846a 0x20940d08995002e)))) (q (q (q (w 0x2ccc158830b0612 0xc9c2cc81e90d32 0x1a4c40585c5064a 0x97403341238d5a) (w 0xc041a580a50a56 0xfba033c4cf05fa 0x209459b80bf054e 0x1b0431c8a10814b)) (q (w 0x1cd43bd8193087e 0x28740b987368267 0x2fdc3608775184e 0xa4c051844b107a) (w 0xe440998aa30d4e 0x4ce58a86510f0a 0x254457d85b10209 0x17400981b9024e))) (q (q (w 0x202c31a85c505c2 0x1dec3ba83a30532 0x5543be87850e6a 0x714000877902a2) (w 0x172082c77f0002 0x1dd4454816b942a 0x1a9c225883d0146 0x19443c281051546)) (q (w 0x40288133162a 0x29f441780428147 0x2ca402e86a7089e 0x28c0ab87bf05ea) (w 0x1fec21840a38002 0x41658a865100ba 0x43c280511152 0x8f417a80b28267))))) (q (q (q (q (w 0x2c54328810502e7 0x4cc5bb80510002 0x67444240a38146 0x41622783e91122) (w 0x1b041fb8c4507bd 0x19340cc8c1517c6 0x202c2e281a100de 0x5aa0e2c779034a)) (q (w 0x1e140e286a70896 0x28c4548785066a 0xfcc49c416b8002 0x15b450a8027186a) (w 0xdc41364027937e 0xe0c1028027038b 0x28741e540278f7e 0x19fc50a837f0fb6))) (q (q (w 0x31e20efc0270236 0x197c12c8367093a 0x1f41c98325064e 0x1f24277828b1252) (w 0x21f435686650eb2 0xa8440942099676 0x128c3eb87571196 0x5c3e880070412)) (q (w 0x209407b87bf16ba 0x1f6c0ef867f0086 0xdc447a4007804e 0x1efc5ae806f040a) (w 0x1dc441280ff0086 0xa3c20a4027800e 0x77e210807f0522 0x77c3d280e90871)))) (q (q (q (w 0x1bc02180270fb6 0x20945ae80ff01f6 0x1d643df80070ee2 0x28c02880010f92) (w 0x2fc063400782d6 0x2ea403e8325064e 0x1cec0d0823915da 0x17143ce879f0f36)) (q (w 0x9e405882509e6 0x10c27988790f31 0x226c02e41df8312 0x17140d0806f040b) (w 0x14416681df1016 0xe2c42541df8002 0x1e6c39d80668413 0x318c2798b010f3a))) (q (q (w 0x2c54342860d0332 0x13bc5c781a10453 0x8d40008026846b 0x5ac00381df0002) (w 0xc9c4b240278146 0x12b4129416b864a 0xc9c18081d5013a 0x276494828b064a)) (q (w 0x17140d0806f0871 0x9c41280e91016 0x1e00383350146 0x9e4ba80b11095) (w 0x8f2058c133000d 0x194407487a50e22 0x4ce58a882509e6 0x104c2c681e30661))))))) (q (q (q (q (q (q (w 0x2fd20efc79300ae 0xe4c5d48aed0be2 0x8d63ac87d703c7 0x9045d4816b15d9) (w 0x1a7402e87fb065a 0x17140d08235162a 0x10c41280f71016 0xb8406784a303be)) (q (w 0x8a408d40cf8266 0x202c2e281a109de 0x209407487108237 0x108c1d0895e8267) (w 0x1f6c03f8127178e 0x1d643e887a50fae 0x1fec353416b8f92 0x18d408d816b0cfe))) (q (q (w 0x202c2e281a1002e 0x33c099804301ee 0xb8411a411b904a 0x1d440f187d282d7) (w 0x46c5aa816b013a 0x684099804301ee 0x209434285c510fa 0x33c58a880b1676)) (q (w 0x14400080b105c2 0x5ca000c0070146 0x2c5445482bf0ca2 0x602880070002) (w 0x2422003c4131375 0x2fbc3df405188b6 0x6f4000409d8fa2 0x277a051ca4d0003)))) (q (q (q (w 0x28c058c4a70fe6 0x27840d340a38002 0xfe426d893309ce 0x46e26d8574819f) (w 0x3012016c9e50059 0x28c08d41338a92 0x62c1e9416b8002 0x1f14200417390fa)) (q (w 0x2d3c55187a10ea2 0xfa462b808c834f 0x5ac5a78199034e 0x77e43c81a4834f) (w 0x5ac0d38043169e 0x4bc16041a79792 0x1dec39a87810dc2 0xd8c2aa412f8112))) (q (q (w 0x25342e1863307a2 0x2241bd85f3025e 0x78e27587ba825f 0x4be09787430f6a) (w 0x4bc3d0828b126d 0x45a097c459053e 0x30943cc8c5702c2 0x2034216842b144e)) (q (w 0x1a4c23b86350332 0x254407b80fd0d5a 0x4bc021880b0b8a 0x5ac0d382cd0962) (w 0x31dc3ba412f8002 0x69e0c4838282c3 0x12420b0cb4f02c2 0x1e045f1828b02e6))))) (q (q (q (q (w 0x1eea114c1990ef6 0x3c3cc41a7834e 0x1f6402188790e86 0x58411481a70516) (w 0x5ac09784b10ad6 0xda40c7400f8002 0x26433d81b1025f 0x18d433a8a330292)) (q (w 0x2cd40a386510b8a 0x1dfc58a880b0746 0x1cd43be8775121a 0x31e406b80a4828f) (w 0x2cd424c86650cea 0x1e6c39d879f0d5a 0x13cc000856b0f3a 0x14844ba814702ae))) (q (q (w 0x9c3bf40a5894a 0x1ab41f283a30cca 0x2f8c1b2859f0966 0x21e40cc877d0eea) (w 0x3c05281890086 0xa9c2728982804f 0x2cec2d08b5b152a 0x31e406b8b2f0232)) (q (w 0x15ac4ba87b90932 0x1ed43a187790a42 0x1ab433284a50f32 0x459a86750f6e) (w 0x1ba2052c027001e 0x10c02280f10fbe 0x9c05287990312 0x692007c001001e)))) (q (q (q (w 0xc9c1da40278906 0x2c0417d80eb05fe 0x2d743068a8f0dca 0x1e8439d8b150b8e) (w 0x40d280270f36 0x77c0214027801e 0x1e62013c00f004e 0x9c3a187b503c6)) (q (w 0x13a2007c2cd001e 0x2a04425828307ca 0x426d87350ef6 0x2013c19917c6) (w 0x408d80270162 0x11642bd4027834a 0x11600084e10002 0x1d440cc8473070d))) (q (q (w 0x22424480a10f8a 0x3c021880b0c6a 0x11602280a3004e 0x2c543068a5d1601) (w 0x28c02280a58f42 0x15d2013c027001e 0x9e013800109c2 0xf4c360828316b1)) (q (w 0x1dec0cc8be3087e 0x1160008b3b0e6a 0x108a051cc4b0001 0x4dc23986a70e12) (w 0x19940a2815307fa 0x1ab427984e50b8a 0x22405180431016 0x108c3534045808a)))))) (q (q (q (q (q (w 0x9c022800e8147 0x1bc40768466808b 0xa2c14382850f8a 0x13cc244818b0902) (w 0x2cec43e8a8f0112 0x2c602281a50002 0x202c31a80a10bc5 0xd843e280a28143)) (q (w 0x178c0d080a101fa 0x28640585c509ca 0xd643e284e50145 0x284042807f024e) (w 0x202c322836513b2 0x1f0427587cc80ff 0x1ab433283fd00fe 0x1140d280b10086))) (q (q (w 0x2f2460c4027804e 0x1dd40528001008b 0x15ca007c00f004e 0x9e209855108b2) (w 0x3e00782a30001 0x1334036407f859a 0x7743a484b905e6 0x216356866503ae)) (q (w 0xde2050c20b1595 0x22ac40640a383ca 0x13c2052c22b0bc6 0x28a058c4dd0b4a) (w 0x2daa051c10b022a 0x240c48f8bfb019a 0x5a41b98bc300e6 0x33622883af035e)))) (q (q (q (w 0x2c2076c55711a1 0x77410d40b18942 0x3d427e836c81fb 0x352085c0ff01f6) (w 0xba404182af054a 0x466356859b0bc6 0x35208dc2cb056d 0xabc15280e106d6)) (q (w 0xba4440813789a2 0x1cd43bd82011162 0x166c3bf875d0efa 0xba20a2c6ad0cca) (w 0x11c10080830236 0x93c0908c808237 0x6742f3887b009a 0x142026c0f501f6))) (q (q (w 0x1461b8845b00c2 0x17dc0c8811b033d 0x6e42d54061903e 0x11c05e80170116) (w 0x1a9c4a9830e828f 0x247a0a4c80b10b2 0x54e1f985171326 0xa9c16b84630631)) (q (w 0x11b20abcb3b0b42 0x55c0f48259079a 0x218427d8511074e 0x19d43988767150e) (w 0x1da410181fd166a 0x220c1f2802c82af 0xb6353859f0896 0x5863278ab30f9d))))) (q (q (q (q (w 0x15141fd8ad91329 0x14220b4c6ad0d26 0x34623416b8a1a 0x64604b8abe831f) (w 0x12820a5c4050295 0x2e920cfc49717ae 0x69e00081a585c2 0x1414045850d0749)) (q (w 0x5c024822f0b52 0x21ec41082e914d6 0xab41e2828b0402 0x17dc43e8b150d0a) (w 0x1f243ed87d11676 0x417a87850eb2 0x3e40e741dd894a 0x65c04e839f0846))) (q (q (w 0x257c1b284730f7e 0x19140f6818f081e 0xfa440586510c6a 0x1e943ed87d1162a) (w 0x77417a87590f92 0x22a04ec4a50f46 0x19f400b8255074a 0x29ac2e582e90b52)) (q (w 0x17dc1938309046e 0xbbc34289e310fa 0xd5443d886905e2 0xa2c1708b151676) (w 0x1f243ac83c50002 0x4fc29841978fb6 0x11c434180131912 0x71c0c8809500c6)))) (q (q (q (w 0x65c0d785bf081e 0x149417a87d115e6 0x2dfa0cbc1a705c2 0x17dc3328b0301fa) (w 0x21c0408b3b0d5a 0xa2c0f6818f10be 0x1f6c3e88af307d2 0x65c17a87850f4a)) (q (w 0x3f604e84ef05c2 0x12e426683f31095 0x65e3e886ad0cca 0xae4003c0070311) (w 0xb84356866516fe 0x2bcc0cb81a78f4a 0x27417082f50fa2 0x27607e8261092e))) (q (q (w 0x24207ec20907c1 0x273435040919606 0x6220cbc57b0aee 0x279c5364027804e) (w 0x20c1b34189976e 0x7640808366839f 0x80441082e91606 0xd220efc30903bb)) (q (w 0x12414641e385c2 0x1cd43be887b1042 0x7743a48b4c83cb 0xb440f282ad064e) (w 0x21f4145892905e2 0x1ab43498b3b0bee 0x4c0ad81b083bb 0x19645818a6b1796))))))))) (q (q (q (q (q (q (q (q (w 0x1c43c0873d0f76 0x64423b81dd0ea2 0x12943f385a70572 0x21f42b584ef05c2) (w 0x1ab43498b3b0bee 0x2740f182a3013a 0x12bc25485408027 0x19f404285ca80e3)) (q (w 0x12b412e83c10fc2 0x1b42668c3d0a4e 0xb441458b150d0a 0x1f0455a879a80db) (w 0x1b415c81dd0956 0xb84179892905e2 0x1b635686650ad6 0x6c2042c45d032d))) (q (q (w 0xae4581815b8202 0x317417986f1010a 0x1e8426382e914d6 0x1f143e687810e7a) (w 0x21f4170806d0ea2 0x1ab43498b3b0bee 0x27427780130546 0x1b614d813c8027)) (q (w 0xf942668b6307c1 0x14142868bab0a4e 0x21ec410806f045e 0x8c45a640858516) (w 0x1df43a482ad0626 0xd3417882ef010a 0x21f458a868509de 0x1a4c23b8b3b0b42)))) (q (q (q (w 0x1f9c009800d0d5a 0x21604e856b094a 0x2f2c1a8814707b1 0x6640e48b0305d2) (w 0x1e0439e84c70f76 0x11dc0428c910ea2 0x17dc17084a50fce 0x3435686931676)) (q (w 0x2161e28013031e 0x2140e387df00c5 0x257a042c013013a 0x51e3ba894502d6) (w 0x1c4174815b0b25 0x51c1568b030462 0x76411782f105de 0x80443d88210092))) (q (q (w 0x2d420a3c28b094a 0x1d243e082ad069a 0x15ac27781470efa 0x1e820a3c18f013a) (w 0x1f143c0873d0122 0x1a1417081470ea2 0x16842fb887d162a 0x1a4c40586351676)) (q (w 0x214009818f0d5a 0x6c2009c09d0546 0x21ec58182e9002e 0x8c45a685930402) (w 0xbbc1d8831303b2 0x63c145834d05e2 0x15e2042c2ad00e2 0xfec25d88d1099a))))) (q (q (q (q (w 0x3a4223844506c6 0x199459d85f705d2 0xae4048c45d0d5a 0x34e09f80d2828f) (w 0x63c07480f90351 0x4c58d809c82b7 0xb4417881de8027 0x17dc43e8b2f1042)) (q (w 0x117c60c409d9676 0x106226804082d7 0x101a0cbc33f14d9 0x1ab417882ef064e) (w 0x1d643e487db1252 0x4c25884ef05ea 0x1fc20d4c525055a 0x10242a241df875e))) (q (q (w 0x173c0ff849b0242 0x56c0f4859305d2 0xc4c1d8813f0462 0x17dc2d08693166e) (w 0x1ab41a682f105de 0x1d643e482ad1676 0x6a40c782f50f0a 0x7425884ef034a)) (q (w 0xa145a6415b8026 0x1c4c47c82f105de 0x183425884ef0272 0x1ab43498071162a) (w 0x149417a8759055a 0xa520d2c15b0026 0xbdc43141a98202 0x16d40af8183081e)))) (q (q (q (w 0x8c40d480db0242 0x2cdc18983b103b2 0x10242ab8a910646 0x1c42a2819f0a82) (w 0x1ab42fb85a10d26 0x63c25884ef1676 0x22a41308497055a 0x4c00e815b034a)) (q (w 0xd8c456415b85c2 0x436074810d086a 0x278c19385131141 0x1d6458a83550d0a) (w 0xbbc3ed828b0f92 0x13bc17a878505e2 0x56c25082610962 0x27520afc2e10026))) (q (q (w 0x12841cc87ef044a 0x109c239841a833f 0x71c031813b020e 0x1ff432082f5081e) (w 0x57c00681af003a 0xb84009815b033e 0x138c4ee894a803b 0x41c27089d4820f)) (q (w 0x41e009801d05c2 0x1b820adcbc91459 0x4c00e82f30c0a 0x150427089ee82bf) (w 0x1ab4349815f055a 0x740098107092e 0x41e22f85768027 0x24a417882ef069d)))))) (q (q (q (q (q (w 0x67e0fc86b282bf 0x4e00982a30039 0x2cea00ec1250f99 0x4961568013123a) (w 0x3542e682af1179 0x2fa4128801b034b 0x134458082ef18aa 0x1dfc3c08201099e)) (q (w 0x1dec3be890d1162 0x2c5430682e10e6a 0x1a4c3328b3b10fa 0x51a0f2c0130d5a) (w 0x1f2c37781dd0402 0xab403882e10fa6 0x4c35681e50d26 0xbd417987d70ad6))) (q (q (w 0xd2c63e41478026 0x1aa20eec2ad10b6 0x7a40ff83cd08e6 0x1f3444f82f117d2) (w 0x654192832703ba 0x51c11c88fb10b6 0xb840f282ad00e2 0x1ab43498b3b10fa)) (q (w 0x1514167882c828f 0x3e45f4842f01aa 0x80446a84d10202 0x22c43bf8781028a) (w 0xb843bd877d121a 0x1a4c3328b3b10fa 0x2120a2c0130d5a 0x16842fb87d305ea)))) (q (q (q (w 0x4c35686931676 0x2160a3818f028a 0x2140f2c2390929 0x2160a3818f028a) (w 0x22a20a2c1d90329 0xb8417986e10c0a 0x108c0864147810a 0x2f3448781ad0572)) (q (w 0x7e403781cb13c6 0xb4c2cc8b6d083e 0xbc417a8be91076 0x2c5434284b10516) (w 0x21f40a2880b0c8a 0xc9c19283291676 0x22bc11c82e106aa 0xb8443288fb027e))) (q (q (w 0x1a4c1568071094e 0x57c3e9410d8d5a 0x1ab434982ad00e2 0x57e59d887d028a) (w 0x6c406280ed0b0d 0x22840ff80470a1a 0xbc45f4883b0b26 0x1c458a86850516)) (q (w 0x21f40a286ad0d26 0xc8c47d82391676 0xab442d8327064a 0x3b625389da808f) (w 0x11cc3dd83a307a9 0x4ac368800b0572 0x11c38780ed0f42 0x57c11c885b0652))))) (q (q (q (q (w 0x12c4170810d0ad6 0x202c3268b3b10fa 0x78c0098085055a 0x79403a4047828e) (w 0x11e02381470026 0x149417987df0dc1 0xa2c0df4085808e 0x2cec43e82f5118e)) (q (w 0x16ba086c8af0026 0x2ea40f5804f079a 0x19840ff82e303ee 0x32c5f488a103d2) (w 0x2ebc17783270b32 0x24a443282f10f92 0x21f40a2828b05ea 0xb8458a8b3b0d0a))) (q (q (w 0x12c404280470026 0x32e17086b5021a 0x11cc0458ac30f7d 0x16a40fb84fb0096) (w 0xc9c2cc85930cc2 0x12e3ac87c9064a 0x7fc02582e316b5 0x2fa40e4883b03f6)) (q (w 0x8e417a840f0516 0x2cd443e85a10cea 0x12c400080851676 0x32c03a8047021a) (w 0x21617086b50026 0x11e04280470545 0x2bd41fb838b0f4d 0x22e2398338810b)))) (q (q (q (w 0x100a065c37d1189 0x31740438a45064a 0x21458187a506fa 0x1d643e4800b0572) (w 0xa0c3e882e115e6 0xa2436a8287050a 0xdf40428bcc821b 0xca442d8a6b0556)) (q (w 0x231436a810d0e26 0x6fc57982830512 0x1f243c281e305c2 0x21f45d787590fae) (w 0xbd459d85a10bee 0x2f32042c0470026 0xa24095883b075a 0x2cec43e800b0daa))) (q (q (w 0x7a41e687be828f 0xae40d482f108e6 0x23ec1938325028e 0x78c1708125055a) (w 0x1d643eb87c90f0a 0xbd459d85f7175e 0x32a092c0850026 0x216c52282ab05c6)) (q (w 0xbbc59d887d165e 0x21a400c804a8197 0x4ac065834b1076 0x494178808b0f4a) (w 0x1f243c2800105c2 0x21f45d787590fae 0xbd459a86751676 0x21425880470026))))))) (q (q (q (q (q (q (w 0xa0c5bc8b928197 0x32c38988f90652 0x1e1458a860d010a 0x21602382e105ea) (w 0x6fc579810d1189 0x16842fb887d05c2 0x2ebc3c280471676 0x19412f40cb8026)) (q (w 0x212420189a90a1a 0x2040fd804b067e 0x21a455e806f0032 0x2de414182971076) (w 0x12c40f2808b0f4a 0x71c0e480630196 0x1f245d785bf081e 0x168433a82f50f0a))) (q (q (w 0x2cec59a86af10fa 0x4c170808500ea 0x78c023800100d6 0x18e4d284d88097) (w 0x19611982851041 0x11c290890d0495 0x19943bd87350ad6 0x21f403286ad0d26)) (q (w 0x1dfc3be804b1676 0x2f242bb40818026 0x12c04080858aa2 0x136c1118c2e8197) (w 0x4342538574821b 0xb84065812589b6 0x32e02580470026 0x2740d8834b0761)))) (q (q (q (w 0x24415c81011606 0xba43a686ef14d6 0x21f4170820103ba 0x1c459d85a10bee) (w 0xbcc3568693055a 0xf3423987b68123 0x7a441d88690032 0x216c193834b113e)) (q (w 0x1f2c3a482391752 0x1c417782f10122 0x2cec43e8013055a 0x12c06586ad0d26) (w 0xb84092804b0546 0x6602580470026 0x4c17084a70219 0x92a048c0470096))) (q (q (w 0x794040409d80ca 0xa8c00c801300ea 0x15d404880138096 0x11c025801309b6) (w 0x1cbc103805c8027 0x11e34280668033 0x11a025cb1506aa 0x12c3b44047962a)) (q (w 0x1db4040c7710097 0x4c3988767031a 0x11c494409189de 0x1cbc38a87250e4e) (w 0x13bc1a380010e56 0x400c40478122 0xd1c04880470033 0x114c35340478122))))) (q (q (q (q (w 0x237c2cc850f02fe 0x7f419283270d0a 0xa2c4348b15099e 0x1dc43b4876b06aa) (w 0x1d9c0c6876d15d6 0x11c009875d0e62 0xe408980348123 0x20ec037867f1022)) (q (w 0x198c434887d03f2 0xa2c11c8b3b103a 0x1cbc38d87290e4e 0x24402380010e56) (w 0x3f201ac091068e 0x10c63d804787ca 0x4c38c872f071a 0x161a048c001006a))) (q (q (w 0x145c19184a50266 0x1ae41448b2f04c2 0x24401480930056 0x1c64397803500ba) (w 0xd2014c0010026 0x4c38c872f040a 0x24c243402b8002 0x174014802b00de)) (q (w 0x1c643978b3b10fa 0xb4a014c0010026 0x4c0c381ad0396 0x2ac0c284308057) (w 0x16ec19488f9029a 0x2032048c80b10b2 0x1bf401583c3008e 0x1cc43ae80350122)))) (q (q (q (w 0xa455887650ece 0x34c36f40478026 0xca41818aed1726 0x1dc43ae802b0dfa) (w 0xae58a860d0026 0x1b7c21a81110571 0xf941f0830306c6 0x19143b883c3101a)) (q (w 0x1dac01580e91016 0xae0098029008e 0x9f413f823704b1 0xa2419283270176) (w 0x25c35f8b930e66 0x21f4015806f012a 0xa458a8b3b0c1a 0x4c3b487670eba))) (q (q (w 0xd1c01480351576 0x640c640298052 0x6341a380130052 0x2d200cc0130052) (w 0x2cec494887d064a 0x52400c40298516 0xa015c0010e5e 0x1bc2d9827d046e)) (q (w 0xd8c00f83e10206 0x33439188ff08fe 0x245c50286250176 0x81c495812d0822) (w 0x1c6c3978bed0fea 0x643fe818f0e2a 0x21f440586450516 0x4c38c802b1676)))))) (q (q (q (q (q (w 0x27c01540358002 0x401a872b008f 0x26541ce8546806b 0x7e449589b3092e) (w 0x8e43958be900de 0xa2c2e48b3b10fa 0x21f438d80190e56 0xac01a87291676)) (q (w 0x1dc2015c0470002 0xd1c00c80130292 0x4c05c40198056 0xac05c8018806b) (w 0x42447440198026 0x43c015c1d108be 0x1cdc0db839d0dc2 0x169c60180430fda))) (q (q (w 0x17c44986c100de 0x1e0438d8b35087e 0xd2401987350ef6 0x11e25287e70032) (w 0x19ec26887e111bd 0x20c03e81b10b26 0x2ec4f18325064e 0x1eec3a2892900be)) (q (w 0x2c543428c8d0f6e 0x25659d887d028a 0xc94193830d0045 0xa2c4948be50176) (w 0x1cac39387230c4a 0x1a441ce8477012a 0x300c59a88f11126 0xd2401985a70086)))) (q (q (q (w 0x12943f384ef0032 0xa8c00c4047808e 0x640238084812b 0x2ac4039809a808f) (w 0x862039c057075e 0x17c1ee8083033a 0x1dec3c0871b0ef2 0x1ba2042c3c50e6a)) (q (w 0xbfc1ce86d9191a 0x14345a685070c0a 0xa4450822f0612 0x1a1443e8477028a) (w 0xc9419388930d22 0xa2c59a8b151676 0x13bc2b580131252 0x85c02180730962))) (q (q (w 0xa600c83490066 0x1f1439581310f75 0x10c04280290ea2 0xd240198073042e) (w 0x11c25884ef0032 0xa425089da8053 0x27e2014c019008e 0x1fd40198c271116)) (q (w 0x641a48bed1256 0x1a5c59940298052 0x20c03e839308d6 0x17c34882d1008f) (w 0x1cdc05d8b351252 0x4c39a877b121a 0xcc08f80290ad6 0x21602b83490032))))) (q (q (q (q (w 0xfd41f0838b16c5 0x8e405d80c6812f 0x25c36780110d96 0x1dc03e814503aa) (w 0x21f4192832700de 0x4c59d89290902 0x15c019811f0516 0x21400c80290692)) (q (w 0xca423986f68023 0x47c49480110e36 0x15c1a480190066 0x102c05f85448023) (w 0x1a441688047015a 0x1de459a892900be 0x1dec3c0871b121a 0x642b580130e6a))) (q (q (w 0x45c1b640338052 0x8e418684bb0f72 0x9640f4886909a2 0x6e431186ad0cca) (w 0x85403e80830726 0x1bba042cb150d0a 0x3dc0758043151e 0xac40a78ba9104a)) (q (w 0x2140ea40978032 0x24a424082d1064e 0x21f41e280130516 0x48c18b40859676) (w 0x1f4c00e8aa3015e 0x25c04287c517ce 0x2cec433887d028a 0xd2400c856b166a)))) (q (q (q (w 0x21600880330052 0xe9c2cc899704b1 0xb4419381fd0d22 0x2cbc4348b35132a) (w 0x1c8c394828b0472 0x1c943958727114e 0x15ac01980850e2a 0x25400880290032)) (q (w 0x25407680188023 0x6f4008c0290022 0x191c1ce87ec8067 0x1c6c39482391236) (w 0x2cec43e85c900de 0x1cac14580290022 0x6425389db0066 0x4600c82a30052))) (q (q (w 0x5ca014c019008a 0x5ac5f6403380de 0x4601480190022 0x66400988750eb9) (w 0x56401140298022 0x23c41ce8be5061a 0xc9c2d380430322 0x202c597864d064a)) (q (w 0x1db43b487650516 0xa400c80130ece 0xd1c25287e70022 0x11cc3b240238022) (w 0x2cc443486fd02ae 0x1db4575876b0516 0xd1c00840458026 0x2540148023008a)))))))) (q (q (q (q (w 0x6415e8b408047 0x441a380230026 0xa615e8c188047 0xd1c01180130032) (w 0x4c00880b90022 0x4c03f87188023 0x67c1e840198022 0xa2c116402384fe)) (q (w 0x11638f872b07d2 0x3e0088019001e 0xaf4145829f1879 0x444e387470ee2) (w 0x3c1a380130eda 0x4442b8b12801f 0x4397800f031e 0x4c007818d068e))) (q (q (w 0x1a8c49d8c168033 0x25e41fd8914810b 0x19141b28bef006e 0x16204ac18f1016) (w 0x3a417682c705b6 0x235c46d8085012a 0x1fd400887f7035e 0x1294009818d1236)) (q (w 0x5b43f8405993f2 0x20a43238979073a 0x1a402c8a0b0472 0x443fb800d13f2) (w 0x1abc33b847b0fea 0x117c09d40599236 0x6bc02c81130072 0x4c007818d17da)))) (q (q (q (w 0x2fb43fa802b0032 0x64009800f031a 0x3a015c0190546 0x181401540599256) (w 0x640078bed00b2 0xfe4007c00f006a 0x29b445c89e68033 0x2eb4545801904d2)) (q (w 0x3c02e80390226 0x4c00087190e5e 0xfc4ee813c8033 0x129c53680e309ba) (w 0x1c6426f8265154a 0xae000800f0026 0x137c0158341032d 0x4c00087190032))) (q (w 0xb2405a402b801e 0x2de41418a8b165e 0x3c00986af10de 0x8e425887250e2a) (w 0x64015871b00a6 0x6600086630002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(2,8634116677870652866695),(3,1085496717242646642),(4,14161666199),(5,118208171581585),(6,1761313),(7,1966266),(8,1695930),(9,1523767),(10,3033037473240267884638032850695813261940629518),(12,74960263725565241120137248),(13,517972787932028935),(14,8855491124144945102947),(16,127008023109774),(17,827035228702344553836226936846),(18,8892371095452879601778),(19,136903627751538),(20,136905372385334),(22,72846303991413845055160352),(23,1058472920454586482),(25,15975524437557988556831),(26,12483551265),(27,47834259308566),(29,66196436616743308373516302),(32,504460888599355468),(33,14362820694),(34,1080977170870042654),(35,503637843795645457862946876370693350637583),(37,337599989490849358820214285651784153448480),(38,262474420308425724203454652439),(39,58830448975883),(40,14430101657),(42,7637843847213172793483),(43,14698537099),(47,4169414539314941124622),(48,1072090532207288853195393327126),(49,297139463225707119624679915554),(50,1360145918250639405),(51,911160443089524823708710445090),(53,16174653495),(54,4868313148474243369226288166404230),(56,203417369485362),(57,8671010166567827914886),(58,15704342561),(60,43435675607057),(63,113262180171807),(64,41210936217144696826428755488111083552),(69,1085494517682323613),(70,7969961763792337756186),(71,11437499269896189689875),(72,3689758674745876021277),(76,901329760518984575620118863948),(78,4126125196258387079856862742101209727734571042),(79,16174530593),(80,1040430481513177223),(81,8523364149783419871370),(82,571990866776021933899389329430),(83,968389382498361479),(84,1121528812796190873),(86,409845160357314579),(88,1085496718316191858),(89,986406528108871734),(100,14698135585),(102,581901642010817710317032857633),(103,136905372786833),(106,32342455257716895141478406),(107,492748808054210104164257477494990757494818),(108,465521978768795551508016021619),(109,1787947744971800582),(110,127006882013353),(112,284758551601791832739608313890),(114,8892389116448660373618),(115,8523413693780991590534),(118,1121524965579546739),(121,127008023109664),(126,1085496716772892814),(130,299615644871555431480852471835),(131,16712106137),(133,23576673167860408946712586),(134,1121528813870399670),(140,19109822904840388575423500195379535894),(141,6287829258592954823230600203386895),(142,1058470171944542378),(144,1823976541990764550),(147,1841990940500246534),(148,131953945624688),(149,166031557738513),(151,12322888955435275247623),(155,1282446674325913446501296919814730836045250594),(156,6490985164274471726193355281817632),(162,20268843043),(165,9186996512698122256406),(169,132506923524303),(173,16711589920),(174,143611321533501596293037899782),(176,9187496464489939107954),(177,4665494005708967104870681561120800),(178,4316988519395361128487),(180,66194370739048437453832234),(184,222657816199244),(185,15975330754185635553294),(186,136905372819570),(187,2373289539141448788160346780221446),(188,14430126103),(192,132506990280849),(196,4381426374125137645248894987280414),(197,20267163662),(198,12214255649),(199,704545),(201,1085496714960543858),(205,4243161012350258241551),(208,1288047087694594062),(209,1540279456911474758),(210,33798563564536711057407633580128467764726517219334),(211,5030634339836542319843886406320183),(213,69520835506141546326319119),(217,113254932422687),(218,1085485721588998279),(221,127008090284239),(224,1085482420772519966),(226,1085496167688233167),(230,5801383212056397883288890477117471),(231,411077715827796721407591144832127819989007),(233,517972787999858726),(239,71032472540147878844317811),(240,94018043199622),(243,111234457600773039487164461),(244,14905419600110310195234),(247,99515601338502),(262,8782565638935489725668479438503968),(263,100066833784966),(264,14942272545964605792262),(266,202317723639856),(267,136904701567183),(272,2040052),(273,1044962122311057585),(286,1585384729061826592),(287,10994736881380184383498),(292,70729835063185730297741448),(293,503677388429974213412066381604505008832546),(299,1085481322938507406),(300,31133529438102815655477258),(304,132506923581626),(309,72543223819644666194804872),(311,391858252256043039),(312,1245217),(334,1085496718316462287),(337,2039922),(340,284757040001741422287091154976),(345,11289668611578869784594),(348,14362787926),(349,517972787932479526),(350,14564114486),(352,279804675270969081088132251676),(353,1837535175132258380),(361,16644489368),(373,4169450606049607680042),(398,490934144315301922),(405,8671010155020405497970),(408,1017933926738837618),(409,12765556775507206553623),(410,117660227412000),(426,1117024661197520928),(427,819698566112215071),(429,1117024662809133088),(435,50180385232885341968700090921890496518),(439,1468229558850871302),(450,391843406298734606),(457,1823976542863245327),(458,14351814606019314769930),(461,8523328107241766830103),(468,12175256455500821782538),(470,127008023109647),(473,2028377149487147582856308617043978),(487,122414291183437625738649622),(489,130869909538289826031460366),(494,2332729671694228797331117286088726),(518,916177787583101432530488442964),(521,120410953375858),(523,118211661160562),(537,1540279456911474710),(538,1540279456911376406),(539,1540278906820018198),(543,450378656582459409),(554,1837523628850413593),(555,15975330746489054158865),(562,190221619183690),(564,190221619118106),(567,127008760782983),(571,1666451723256750181),(572,1504258906229694481),(578,4243233078744013463607),(580,43432857034774),(591,10551929453568162258970),(592,129208120270962),(593,15705358563),(594,15436898419),(595,15705333875),(608,3357699275819103510550),(626,5302231072),(630,212942008510136900825406062598),(633,43432857034778),(639,136903627546777),(655,1121528264315601077),(660,136354877718583),(665,1121528814205984944),(669,136351656951841),(670,950359589014364275),(677,842271545871089778),(678,30226244885672274507923490),(687,118207768846450),(688,1058473471284658290),(716,15089887040847405711394),(717,3449143),(719,655392),(723,1121516168412782707),(738,3514655),(748,11031603344631304355874),(753,17594266599438),(755,56628540162062),(761,409871548636438542),(762,1292563332980850710),(763,3547447),(770,16711999641),(771,247606446115881701997610811420),(777,3547457),(780,3318087),(786,711649014735487006),(790,1035908187906162790),(793,3481935),(794,3514703),(801,3449175),(802,3514711),(805,65289927034731647728173070),(806,3514715),(807,136904365719666),(811,1771058585456223633422),(817,136350046289950),(818,3449191),(819,3481959),(826,3416427),(827,3481963),(835,1040445877024596103),(840,3416435),(841,3449203),(850,98968060395688),(851,720928),(853,48382538547232),(854,420),(855,424),(858,136355549462640),(875,136905036890226),(877,124256962101362),(883,1117022462577901683),(885,74962256307208068395270259),(898,127007485730958),(904,120410952876146),(918,124257364779122),(926,1080990366620844071),(928,16107610289),(931,66528037437472),(951,1040455773166624883),(977,9150670557277918281843),(981,70729761325728686972256298),(990,1121525511442636914),(1009,1504246261309063238),(1018,10604478497),(1022,1058472916629209118),(1029,428),(1030,5906235424),(1031,8671010166567827783815),(1038,544997684231667760),(1039,3547423),(1040,1360143716006101034),(1042,17594266632214),(1044,109412029908202684592807978),(1045,114363101986887),(1048,846820507706706249576388157522),(1052,1085494518420791410),(1058,8043712770668483002454),(1061,132506923630800),(1067,1080977170870444062),(1068,3514721),(1069,58827899101234),(1072,517973337956999210),(1074,136355146809450),(1076,3221569574),(1077,1040449725382910154),(1078,1117012560395837527),(1079,3481903),(1080,56826525286097205461726659307928371206),(1085,56628540211214),(1086,3547439),(1089,1117010367546597430),(1095,896339319089276680710371368990),(1099,108203325485551235583762470),(1107,8633787858466026315806),(1110,1040455772025569414),(1116,16175014064),(1120,119310971953294),(1123,136355146186807),(1128,63779392602162),(1130,1612345298024710199),(1131,129207784136843),(1135,202317723697256),(1137,132506923581610),(1141,1040455773166420102),(1146,132505044304014),(1148,3959816221),(1152,1657439569421631536),(1157,8120885280),(1159,1040455773166624934),(1164,233649442471950),(1165,126454441230369),(1169,819734300642762767),(1171,846816880043695580120248672326),(1172,7583793184),(1173,10604380193),(1177,1121528813870252205),(1178,1040449725517127830),(1180,114363102093451),(1188,13208413754460270772294),(1189,136904701575337),(1193,193522167373856),(1197,1058466323049701515),(1201,1121528814205984976),(1208,1080967826968477808),(1210,1085496717980942542),(1212,119857371365409),(1217,33853944681719847509622818),(1223,127008090284182),(1224,1288072926284996630),(1225,16175169735),(1226,58830449360938),(1228,103366957998188231465033759),(1233,168229171781655),(1235,1121528809910419486),(1240,136905036882101),(1241,15503999142),(1245,132506923491538),(1246,136905372311697),(1247,16175161561),(1251,1080977172481056822),(1258,1044962122311057576),(1260,12618090908207934595091),(1261,136904701657295),(1265,226506979254304),(1266,136905372663977),(1270,136905372819688),(1275,120410348306460),(1276,711649014735487009),(1279,10551929453568162258958),(1281,515045622238861879591110434838),(1288,16175161520),(1296,355814609279770649),(1303,136905574121681),(1311,1040449725315334286),(1312,968387729405624455),(1314,1747451634491203618),(1316,1819509228529131554),(1317,819754099772031030),(1321,7637771781922016583734),(1330,3246987262537337356302),(1331,29922832695026112912244742),(1334,810742502202261534),(1337,15638126742),(1339,129207784399021),(1347,8634112154473641828406),(1350,132506923434153),(1354,1630362445917470779),(1359,927841589400092687),(1368,129207314800782),(1370,13208337187767973437495),(1380,124806650757288),(1381,98967590600871),(1385,2040017),(1392,1053941280395296874),(1393,98967926169768),(1394,1035941176207327271),(1397,1053944579600334891),(1399,1035926881885814886),(1401,1117019163639873575),(1402,1085495067438088337),(1407,136349978919002),(1408,175929444237344),(1413,72543223797119520225738892),(1418,413),(1419,91284894117785883143143462),(1421,16712081643),(1431,4026925088),(1433,112443752355270242096021554),(1434,416),(1437,432),(1439,891425031574052344718489354278),(1441,767614100285683726121861111835),(1446,503637843795665278203456558679590902759458),(1456,111829881547431942942285874),(1460,936862535235256395),(1462,136351656935452),(1469,75264229273503114548084790),(1475,1121528812259319953),(1481,11807033199946923212832),(1482,1771058585456223633425),(1489,100066162319390),(1490,136351656951838),(1499,7969808679346547925142),(1509,63228026216474),(1510,136353267761230),(1511,1116992775227015336),(1513,1080962878159519856),(1519,13208386729564038815799),(1524,166033839439910),(1526,10604445729),(1528,1085462078800461854),(1529,9150638968851158327395),(1536,131955220398129),(1537,129207784562827),(1543,9150287688078612226075),(1546,1288047087694594065),(1548,16712081624),(1554,203417369329699),(1555,129206508986507),(1557,5792966772361025167496),(1561,1085496717980688557),(1562,1085496712611577990),(1565,127558852821201),(1566,62129386946608),(1569,1085497266461343889),(1585,1080977170870697999),(1596,196819494387753),(1608,131951999451169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x400c81d10cc5 0xc9c229854c8033 0x2cbc40682fd0602 0x1c9438a872f09ca) (w 0x1ae438f83eb0512 0x64000871b0022 0x1a9c1f382c28033 0xc0414285990b3e)) (q (w 0x1c543978b2f05fa 0x1c7c38d83290e4a 0x6437b80110002 0x27c00740018002) (w 0x4403f40018002 0x216c16589828033 0x31e427d80d70742 0x1ca4453888f0472))) (q (q (w 0x14844d38261049a 0x1c5438d856b001e 0x19d4393871f0e4a 0x443578667166a) (w 0x640088027094a 0x26f44d340278002 0x11e435c8001001e 0x18cc02187270e3e)) (q (w 0x4400c80270d5e 0x269c0e08932804f 0x640008027001e 0xc72000c00f013e) (w 0x1bf447c801985fa 0x20a41df876508e6 0x1dac5758a9509f6 0x1abc33b87a3150e)))) (q (q (q (w 0x1cc43b087690ee2 0x129400780130eba 0x9e00083470022 0x1dc2015c111131d) (w 0xb4a021c013066a 0x4c15e80430056 0x41a380270002 0x9c01a8000804f)) (q (w 0xae1a38000804f 0x30640074035831a 0xd1c0098027057a 0xc0c00a40278002) (w 0xfac095832504fe 0x2e4c03d82890602 0x18343b887670d7e 0x2cec43e8b150b5a))) (q (q (w 0x54005823c802b 0x1d843ae8b150ca2 0x400987710022 0x5644186a68017) (w 0x9c00980438166 0x1d74048876480a7 0x14c00987670e62 0xac009800b0dfa)) (q (w 0x5d4005c013006a 0x27b2015c00f004e 0x14840ad87bd16f6 0x9c0078013031a) (w 0xb640b0400f8016 0x143424b864f0dae 0x9c00587ab132a 0x443b0876b0746))))) (q (q (q (q (w 0x1d940078aeb0026 0x23e2005c01308e6 0x2bac1948b3b041a 0x1d9c3ae80270056) (w 0x4c00586fd031a 0xc1c000c001068e 0x3e19b80008017 0x2008c2430001)) (q (w 0x5f400040138a96 0xae0bd8000804f 0x201ac16f0001 0xc84000405382ce) (w 0x17619e800080b3 0x203dc00b047d 0xd14000407f8686 0x24618f8000810b))) (q (q (w 0x268a04ac31b0001 0x26c400040978016 0x2ae4ad80008137 0x2057c00b162d) (w 0x2c30340b58e5a 0x31e005815c8173 0x2065ca770001 0x2c16040d39866)) (q (w 0x38e4b8800081af 0x2075c1290001 0x2c159400181b2 0x40e005811a81b3) (w 0x182026c00b0099 0x2c02340618016 0x30454385448017 0x1e92023c0f5017e)))) (q (q (q (w 0x113c39787d11332 0x2fe15c88311106 0x2092084cbf30fa1 0x202c2e281a1002e) (w 0xac013862c802f 0x220c202826e821f 0x191415c892710da 0x9c0f741119016)) (q (w 0x85401940278056 0xd6c342828b1562 0xce58a8b3b174a 0xc8c02e87f506a9) (w 0x2bcc17a804a8227 0xa2c5f48145042a 0x1abc4378b150d0a 0x1ad4277822f0097))) (q (q (w 0xa2c410891a822f 0x634357886f045e 0x1baa08bc6b5022e 0x45c08986e704ce) (w 0x9f441081aa8227 0x1ad208bc28b17d2 0x1340d040338066 0x12e02586b4809b)) (q (w 0x1342f1411b89de 0xb4413c81ce809b 0x1ad4038828b00be 0xa8435280bb0426) (w 0xc8c02c80010196 0x21bc08d81d906aa 0x2cd43578ba50d22 0x237a038c113094a)))))) (q (q (q (q (q (w 0x93428681e9043e 0x2ec09086eb0dce 0x17c000808300fa 0x51419182d1042a) (w 0x2c5434283550516 0x2e9435a86af10de 0x1c629d811300e2 0x2ac402881630571)) (q (w 0xa2c41081170dda 0x405d83668227 0x47e11782790237 0xc8c17982f10226) (w 0x1bc1ab892905a2 0x51459d83d30106 0xa2c10a86af10de 0x2a089cb150d0a))) (q (q (w 0x237c17584b513b2 0x2fa41458b150d0a 0xf3a091c6af10de 0x9740f4825901ee) (w 0x1abc4378be90246 0xf4c03e892905a2 0x1a1414582151676 0xae4109811f162a)) (q (w 0x32c2d387651496 0x44c3b487611562 0xd5c1e9806f0106 0x2cec038856b094a) (w 0x1a4440586450b8a 0x1abc4378145166a 0x85449482d10646 0x44e58a86850516)))) (q (q (q (w 0x2be12885d9015d 0x1c64100882105e2 0x51427781130e4e 0x24a416886af10de) (w 0x2c54342828b042a 0xfd401f82488227 0x14415c816300ae 0x208408b86ed0d9a)) (q (w 0x1bc21f8357045e 0x21bc0a28b3b07a6 0x1a1414582150d5e 0x79a08bcb1505e6) (w 0xd9c33781e90402 0x45c00080bb0242 0xc8c038856b05e2 0x20c089892905a2))) (q (q (w 0x51459d83d300fa 0xa2c10a86af10de 0x5a208bcb150d0a 0x20943b2822f0186) (w 0x2ec02380ad0002 0x45c543876b0016 0x2cec038856b07a6 0x21bc0a28b350d22)) (q (w 0x24a416883230d5e 0x2c54342828b042a 0x6c08d400b8226 0x208443d82f1045e) (w 0x1c9c38c87290402 0xb4410a81130016 0x24a414581450646 0x2c54357868510de))))) (q (q (q (q (w 0x2ee0658a6c8017 0xbbc5248367165d 0x84c07f83cf015a 0x1eec2d38bd30572) (w 0x318c0418ab10196 0x1714437804d00de 0x1c4252880b0d5e 0x1db439587c50ea2)) (q (w 0x13bc005873d0f9a 0x21bc333809c815b 0x1f4c59a86af0d22 0x1db43e680ad003a) (w 0x15ac00587510f8a 0x66c2f3400b80e2 0xba41508059045e 0x1ab42cd818f01fe))) (q (q (w 0x11cc4bc891b0402 0x30aa038c7f500ba 0x164000803d01a2 0x1c45f4822f0176) (w 0x1abc4378c91094a 0x1fd402e8bed1256 0x60c6891b0402 0xaec0e9813716c1)) (q (w 0x1014612800100ea 0x11cc100847712f2 0x63c00687f51236 0x2cd43488c91031a) (w 0x25437340018016 0x2e25288e30a2e 0xbd457940718002 0x3841f1873a80eb)))) (q (q (q (w 0x26541b184ab073a 0x231c24c82bb03a6 0x2562f3806f0112 0xa1c0e984ab01a9) (w 0x21ec026804701f6 0x1a4c40585c50bc6 0x2760ec86ad05de 0x9443e481090495)) (q (w 0x27413a8b2f05ea 0x199c290809503b2 0x25635686930d5e 0x2cba056c0750a52) (w 0xefc37383230032 0x6643089950a1a 0x2ee13c827302e5 0x156c2f780d90a81))) (q (q (w 0xd9406a800309da 0x178c3b08047003e 0x1a4c141827515ea 0x1cc422b86bf0d5a) (w 0x133425e876b0476 0x1d9c05d84b909a6 0x1abc3338a871676 0x1bc12b40d18ed2)) (q (w 0x3441ab83d30ec2 0x6405d84bd06c6 0x1dc43b584570d7e 0x1cc43b38769150e) (w 0x1abc3338b3b015a 0x40388ba50033 0x2b845c3879e80e3 0x310c35d40ad8d9e))))))) (q (q (q (q (q (q (w 0x12ac070850d0e76 0x2b45ef82bb10c2 0x208404480770506 0x92a068c2010bce) (w 0x12645ef80650956 0x2740448077015a 0x148410080d103b2 0x1abc333886f0ad6)) (q (w 0xae204ec6ad0d26 0x288407f86ed0152 0x1b345c3879d0912 0x1d243e08aef08ae) (w 0xa459d806b013a 0x1c640358bf08053 0x1c42b58b1b0052 0x62c02640298002))) (q (q (w 0x1abc437880b0b8a 0x1c60448bcc809b 0x27625c821f167d 0x8cc03140a98402) (w 0x18e43d85e7043a 0x442056c35110f5 0xfdc55883e106c6 0x2b403780890366)) (q (w 0x2c6c0c6800d1256 0xa448d80010052 0x126417a809c81a3 0x306204ec521118e) (w 0x2741fb80d99182 0xe4c337892b0366 0xabc056806f0112 0x3fc10082e903b6)))) (q (q (q (w 0x1abc333818f031a 0x34448d86ad0b36 0x2a04ec0290002 0x2e25280d3134e) (w 0x1bc1f083f71255 0xd8c5d182ef00c6 0x2f7c24282bb0e3e 0x1abc333800b0e52)) (q (w 0x1c5439287270402 0xa40c7818d013a 0x12a000c0010a42 0x232005c4ef04ea) (w 0x1efc22d81e90422 0xb4c128821505e2 0xcc1aa86b505ea 0xb24005886903b2))) (q (q (w 0x8040008b150d0a 0x2e277804d0106 0xa60a287c906cd 0xba406183550516) (w 0x3fc24f82f505e2 0x20c00582b90d6a 0x4164804d0402 0x1abc437880b0b8a)) (q (w 0x14a427786ad0b36 0x2c2b382208017 0x2bc5f4400b8002 0x12e145892905e2) (w 0x1c94393872b0402 0x4164800b0e2a 0x2e27786af10de 0x14342be84cd0a4d))))) (q (q (q (q (w 0x19c3b8809b0ace 0x24a4026c7670e62 0x1da415e876d0516 0x1a1400084ef0016) (w 0x8ec085400b962a 0xf1410a81190576 0xbc44328be90696 0xd541ad86b5028a)) (q (w 0x2c54342800f0a3e 0x23610086af10de 0xbd4191851f0fa1 0x23604687cd1252) (w 0xabc17480c10a89 0x2fa443d801b01aa 0x8045ef84d10516 0x1c9c3958729114e))) (q (q (w 0x21bc164808d0e4a 0x1a4c2cd86af0cce 0x2da44ca408d8d5a 0x207413c836307ca) (w 0x1abc33388971292 0x147c3b8409d80de 0xa2c1918a9f013a 0x2a1c3b5892900be)) (q (w 0x1d9c3b487190eda 0x4005808d0e62 0x23610088688017 0x26a056c9190d5d) (w 0x14a400580010a2e 0x23e07a808e815f 0x284411782830119 0x2c25280af11c6)))) (q (q (q (w 0x2a7c4c988f4815f 0x8bc141827d00de 0x21bc47185171422 0x2c25280af0d5e) (w 0x8ec0fd83b2815f 0x2b413f85e30466 0x2eda060c6af10de 0x50c22e870b03a2)) (q (w 0x3bc1ca82b90dda 0x178c4ff81a101d2 0x3463a4880b0b8a 0x42613b808f0725) (w 0x1b341fb80d90a51 0x1bc04480770f3a 0x1f043a482c90182 0x42406885288183))) (q (q (w 0x10fc5248a450d9a 0x1f0439387cb0182 0x2c00082c90e92 0x30605786ad0b36) (w 0x126403d825106a5 0x49c2ed86710152 0x1484047808301b6 0x1240ec856b0402)) (q (w 0x2e92024c1f5134e 0x21ec02480a9812a 0x199c58a860d011a 0x804356859b0d5e) (w 0xa0c45c8c188093 0x30410080490152 0x126057800b0002 0x8ec119804704b1)))))) (q (q (q (q (q (w 0x21bc056827f0bc6 0x2a635686930d5e 0xd8c27d80bb0575 0xfdc1ef83e1073a) (w 0x2a40378a9f1246 0x1abc33b8b3b0592 0x2a1c38c87690ece 0x7c25e40a98ed6)) (q (w 0x11c027812104b2 0x202c2e285e30342 0x1ab434986af0cce 0x9d407084bc803f) (w 0xa14524801f04ee 0x1c64543876b0152 0x12439887670ed2 0x2c05786af0cce))) (q (q (w 0x27c005c0010592 0x9c4083853a803f 0x4007805905ba 0xa2c64840018016) (w 0x634000822f011a 0x6005891b003e 0x2e252809111c5 0xbc417782e706cd)) (q (w 0x1f34580828b001f 0x78200fc7490f82 0x169c015811d1482 0xa2015c4a511ae) (w 0xbbc17a828b05e2 0x80401586b506aa 0x2c543068017003e 0x3d407486af10de)))) (q (q (q (w 0x1bc41280ff0572 0x2c40585c50342 0x1ea014c001027e 0x17745f48b0104a2) (w 0x2b94631873b0726 0x3d40d0807d0052 0x20942e2860d10de 0x2c4058b150d5e)) (q (w 0x13bc000813f09e6 0x12617a8bf08053 0xbbc025872b01a6 0x1c5427786af10de) (w 0xa439382010e4a 0x17ec1824029894a 0xae407b80f10242 0x1dc4525802b0426))) (q (q (w 0x24a41688067009a 0x32c037807d0516 0x171434280e90342 0x2c5441280170ec2) (w 0x4fc25284f31016 0x1c643b3873109de 0x2c3b68769057a 0xaea005c0290002)) (q (w 0x42c46a40298216 0x1abc3338751003a 0x1e7c39d8028803b 0xe7423488448057) (w 0x6d41ef83e1021e 0x1e74366801f07ee 0x38415d401f827e 0xfdc06c8094809b))))) (q (q (q (q (w 0x1aea027c2010d9e 0xd8c1f0810b07ee 0x13e100804f0576 0xa2015c2010055) (w 0xbbc02540298402 0x51401487c300cf 0x804015804f003a 0x11c037807d003e)) (q (w 0x13cc00b81a10572 0x4fc24f8825182a 0x207c43e8b150c1a 0x1a4c405864d1676) (w 0x87c0d240178d5a 0x2f7c349801b05ea 0x13411986ad0cca 0x18a00dc20105de))) (q (q (w 0x6c13f828b05ea 0x2f7c59d887d05de 0x229c10086ad0cca 0x1c9c38a87250e52) (w 0x5e0058001002e 0x25c168809d1665 0x1ab434989290516 0xeec1ba80268037)) (q (w 0x6449c83e107be 0x6c3b68c1907ee 0x1dac3b482bd150e 0x13cc3b08c150d7e) (w 0xe4c34b85f100de 0x1ab43498825008e 0x207c000813f0342 0x1c64398800b1676)))) (q (q (q (w 0x3c494400b802e 0x28fc3cd87a11802 0x127c07480f50572 0x224041806f104a) (w 0x2cec43e8145103e 0xa2c10a8366801f 0x2c54342892905e2 0xba41658b3b10fa)) (q (w 0x5142fb8083011e 0x130200bcb3b10fa 0xefc1f183a906c6 0x19d44ca84f7073a) (w 0x24045014019966a 0x299a00dcb150d0a 0x36c315801905de 0x224041807d00de))) (q (q (w 0x660fd8279033a 0x10cc468842502c9 0x143c00c80c3018a 0x9e410a801b0a22) (w 0x2c54342801704ee 0x21f40a2880b0c8a 0x1ad200bc19d1676 0x1dbc15c801713b6)) (q (w 0x5e005800f094e 0x6e33781e703d1 0xf3c0a089f70f31 0xbc4177801b0726) (w 0x1e6c3d082f51252 0x207c58a86850112 0x67459d887d028a 0x5c4ed8864803b)))))))) (q (q (q (q (q (q (q (w 0x2c258800f003a 0x292413d400f894e 0xbd417887c901aa 0x974501401785de) (w 0xae436a801907ee 0x9e448782f5165e 0xe4c00b81f904ee 0x2cec43e80770106)) (q (w 0x5e0ce84a7021a 0x5045b682f515fd 0x129c086801702a2 0x209424f839a802f) (w 0x2d0a00ccb3b103e 0x5c0ec81db03ae 0x17dc43e806f0032 0x43403888651676))) (q (q (w 0x3e253800b001e 0x292200bc46f01cd 0x48414582ef0f8a 0x3d4140827f0476) (w 0x21f40c585e301f6 0x662f182e71676 0x643e987c300bd 0x6659d887d0316)) (q (w 0x103200ec2e704fd 0x1e6c33d863b0132 0x299c257835d06be 0x8ec06a83950006) (w 0xa1c173828105de 0x64290801d050a 0x2cd433a86ad0d26 0x21f40c580fb01ea)))) (q (q (q (w 0xe2f180ff1676 0x21940018017147d 0x178c07480ff0572 0x3c00c84a7021a) (w 0xb8c0a540038016 0x5e4ed8ba4801f 0xc253810d1749 0x5c00180450016)) (q (w 0xe253800b0006 0x263c00bc9530571 0x21642f180e9057a 0x2c08687711016) (w 0x660018719094e 0x7e3b3873100bd 0x1c6400c80278eda 0x254c3b840198006))) (q (q (w 0xae458a865113b6 0xaf400c8a9f0376 0xe00584a70006 0x2d3200cc06b0091) (w 0x1a4c128804b05c6 0x2b417882ef10fa 0xbd459d89290d5a 0x1c5427784b10516)) (q (w 0x1cac00580030e4a 0x6402240298032 0x11640780728057 0x12c39082e7001d) (w 0x2e94177887d042e 0xac02287231676 0x64395802900de 0xc27787150e4a))))) (q (q (q (q (w 0x12245e6400f8016 0xa64df898e8033 0x1a4c3ac87c91699 0xa1c17a82ef05ca) (w 0x13bc1ab86ad050a 0x2c00c84b1179a 0x258a015c003001e 0xc28b802b15a6)) (q (w 0x4402c40478016 0x111429e80e317a6 0x1bc422e84ff1296 0x740d0828b027e) (w 0x21f440f80e901de 0x3c0018b3b0bc6 0x46015800b008e 0x44023c3850571))) (q (q (w 0x18143724011801e 0xac008808905e6 0x2762008c00f0016 0x6c30c839306de) (w 0x21f43428145042a 0x2c5417882ef0c8a 0xa2c494880b1676 0x12c41ee402b8106)) (q (w 0x1eec3a880ff078a 0x11c03780450056 0x15ac10b82b91636 0x3c00580030962) (w 0x72024c011078a 0xa2c2f18b3b10fa 0xc14e83ad0d6a 0x124008800f0016)))) (q (q (q (w 0x11e0078047003b 0x11c35a82f50055 0xf14007800b0962 0x7415c80490022) (w 0x1efc09c8c0e8057 0x2cec412861305ea 0xae407f802b02a6 0x3c0088049003a)) (q (w 0x1e2007c00b0006 0x2b8c35f8507073a 0x14cc06789e50136 0x2a7c00f876d0a2e) (w 0x1c6415e80030ec2 0x248a008c00b001e 0x1db402f806f0e0a 0x1c6415e80111832))) (q (q (w 0x2c00787670e62 0x122407480288023 0x196c00b8770803b 0x74508828307a6) (w 0x1c643b08a9f004e 0x2c00187670e62 0x1c6200bc00f0022 0x3c3b3873100be)) (q (w 0x1cc444182a8803b 0x54c00fc7650572 0xc258801d0eda 0x5c0dd83c50022) (w 0x7600782bd0016 0x740378045003d 0x4400b83c50376 0x12c4001800f057a)))))) (q (q (q (q (q (w 0x112c32540038016 0x49c22a84ec8017 0xa007c0bd02aa 0x237c3e2400380fe) (w 0xa008c4ab095a 0x6f400140178192 0x3406681de803b 0x162006c0350006)) (q (w 0x22b402984a70a02 0xfd434383db13f2 0x1740a582a100aa 0x2fb43fa892b035e) (w 0x63c202803706c6 0x24c002401f8006 0x9ac06e8ac8800b 0x5da013c0b70446))) (q (q (w 0x15140d187e3055e 0x132424b83630a7e 0x18d4202820f13aa 0x1ab4349880b0c8a) (w 0xe24034806c8053 0x6bc0138b0b016e 0x14fc2ab8a2e8057 0x1c8c2028c3b092e)) (q (w 0x63c3568693003a 0xf401540378006 0x1c5401481f303e2 0x2fb43fa892b0e4a) (w 0x21c01b806f0e46 0x18d459d887d0046 0x63c61e84cd1016 0x1c7c42b80170516)))) (q (q (q (w 0x74001872b031a 0x117c01881888053 0x2dc3a0826b004e 0x6bc01b80290072) (w 0x1bc5f687f51256 0x18d459d887d0046 0x5c61e84cd1016 0x1cac14588570006)) (q (w 0x745d2801d0e3e 0x2f2c391401780fe 0x8e0c7813f006a 0x3b2000c07f0001) (w 0x3600187f5001a 0x37c01f845f0269 0xfd461386870c4a 0x24ac0d7801f01d2))) (q (q (w 0x1c8c0018bed0fea 0x119200fc01d001a 0x40419980c7074e 0xd8c21b892701f2) (w 0x129c3948005115a 0x24ac38a818d003e 0x202c32686450386 0x740068723080a)) (q (w 0x1603f8003031e 0x1403f801d1749 0x8c0004005802e 0x7400180018fea) (w 0x1fc5d14005800a 0x1449580cf0e5e 0x74000801d0006 0x23aa000c0850006))))) (q (q (q (q (w 0x1a001c0010942 0x643fe40058002 0x18459d40078002 0x5e00082a2801b) (w 0xdcc4d980a11159 0x1fc25086db0196 0xe04195401d8002 0x300c06580130d4a)) (q (w 0x4250801d016a 0x1fc00b82d2803b 0x26ec0048a72803f 0x1e72004c3f31096) (w 0x459d848900c2 0x36000800c8047 0xcc401780ab0025 0x9e00084a10826))) (q (q (w 0x1d844e3810514c9 0x1dc4441876d153e 0x15841b1800701fe 0x2d44d98acb044e) (w 0x12843fe801d0196 0x9e01382b90002 0x5c01380010161 0x5c019402780fe)) (q (w 0x30d408a87108053 0x4209855f0156 0x10421a402b803e 0xf9c2948365156a) (w 0x199405f83fb0076 0x2244c885c10c86 0x14845e682b901fe 0x9c00b80290056)))) (q (q (q (w 0x1afa013c017174a 0xd5c14182890302 0x9c38c87610a2e 0x1fc01481530052) (w 0xa6081849e804f 0x440a281710035 0x1a144f1886f089a 0x1abc05282f105de)) (q (w 0x3fc2588929162a 0x166c2e280288037 0x3fc00085e50bd2 0x401780028053) (w 0x1e07f80068007 0xae400e80010ffa 0x17cc06b402b8006 0x1d9454f8883138e))) (q (q (w 0xac39887670ec2 0x7400087fd004e 0x1db2015c0170006 0xc15c802b000e) (w 0x43fe8017003a 0x7c028835a8007 0xa40334007802e 0x1f443ac8af30cae)) (q (w 0xbd407f828b0f92 0xc27780070572 0x1d9c0404007802e 0xc27780070e62) (w 0x1ad400b8ba5002e 0x392001c07f002e 0x1f42003c001003a 0x125c0008771034e))))))) (q (q (q (q (q (w 0x76003801712ea 0x1400e82f50029 0x310c36a4005802e 0x3f200ec2830512) (w 0x195c36a806f07ee 0x2bcc07f801d172a 0x2e200ec5170ee2 0xc0417e8bcf049a)) (q (w 0x64c1f98a8d0d56 0x1cc400b80010dfa 0x60c23a40298ece 0x5c00488830052) (w 0xa2462186be8053 0x7417a80290506 0x145c00280090572 0xc00b8027000e))) (q (q (w 0x6f403f8017174a 0xe03f8017174a 0x2f32002c0f306b5 0x242c24486b50036) (w 0x5c00282b901fe 0x1e0008042800b 0x24d2004c005002e 0x16c52980a3082e)) (q (w 0x7c000886b0042 0x1f441588708037 0x17c321806f0106 0x6c15c88830d5a) (w 0x271c1f883ed0d7e 0x243b2874707ca 0x1cc43b387710eda 0x92002c017000a)))) (q (q (q (w 0xdcc47a40098002 0x12242f1806f179a 0x5c00482b901fe 0x441c4009800a) (w 0x7600480050037 0xbd43df808b0399 0x3fc00c880b0b8a 0x5c004801d0572)) (q (w 0x2cc0164009800a 0x6600480050002 0x2400c801b0059 0x2642002c0050002) (w 0xa845e680750bea 0xc25180010662 0x5c000841302f2 0x29c0094009800a))) (q (q (w 0x104c198800900ae 0x14251801f0002 0x343e840098006 0x2415c80ff1216) (w 0x5c0038017000a 0xe8c00586a6800f 0x1f5c3df87a50112 0x2601182f501d2)) (q (w 0x1f400680650765 0x17c17887d105de 0x2194008814505ea 0x400481c501d6) (w 0x1abc4378b150d0a 0x3fc03085288013 0x459d80090572 0x1c00b80050006))))) (q (q (w 0xe8c097800e8003 0x2a7c3b081a10bc6 0x1abc31987670e62 0x1dac00f842900a2) (w 0x171400a87690eca 0x1400180011016 0x5c5d28007002e 0x5c5d281bd00fe)) (w 0x8500fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  intro h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h100 h110 h112 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u23 Z935 23),Z2070,Z3594⟩,⟨(R u23 Z316 23),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u63 Z2396 63),Z3817⟩,⟨Z532,(R u32 (R u28 Z1412 28) 32),Z2745,Z3947⟩,⟨Z670,Z1791,(R u126 Z3221 126),Z4061⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z986 18),(R u34 Z2119 34),Z3642⟩,⟨Z353,Z1235,Z2525,Z3866⟩,⟨Z557,(R Z1498 u125 125),Z2859,Z3970⟩,⟨(R Z748 u31 31),Z1855,Z3339,Z4110⟩⟩,⟨⟨(R u100 Z186 100),Z1057,(R (R Z2217 u111 111) u123 123),Z3718⟩,⟨(R u1 Z421 1),Z1280,Z2630,Z3902⟩,⟨Z619,(R u126 Z1546 126),(R (R Z2934 u59 59) u61 61),Z3996⟩,⟨(R u48 Z792 48),(R u34 Z1917 34),Z3463,Z4141⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1103 82),Z2276,Z3774⟩,⟨Z488,Z1341,(R u100 Z2681 100),Z3924⟩,⟨Z645,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u126 Z2992 126),Z4038⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2009 u111 111) u119 119),Z3536,(R u82 (R u65 Z862 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z952,Z2080,Z3603⟩,⟨(R u23 Z320 23),(R u32 (R u23 Z1190 23) 32),(R u63 Z2402 63),Z3830⟩,⟨Z541,Z1452,(R Z2751 u125 125),Z3953⟩,⟨(R Z697 u46 46),(R u100 (R u98 Z1827 98) 100),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4081⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1008 82),Z2170,Z3661⟩,⟨Z382,Z1245,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z562,(R u32 Z1503 32),(R (R Z2883 u55 55) u64 64),Z3976⟩,⟨(R u95 Z758 95),Z1874,Z3382,Z4116⟩⟩,⟨⟨(R u1 Z206 1),(R Z1072 u87 87),(R (R Z2222 u111 111) u123 123),Z3735⟩,⟨(R u65 Z437 65),Z1288,(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨Z624,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2947,Z4005⟩,⟨(R u48 (R u32 Z797 32) 48),Z1962,Z3488,Z4149⟩⟩,⟨⟨Z275,(R u82 Z1113 82),(R (R Z2300 u46 46) u61 61),Z3791⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u100 Z2692 100),Z3930⟩,⟨Z651,Z1765,(R (R Z3015 u106 106) u114 114),Z4044⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2019 48),Z3542,(R u18 (R Z900 u2 2) 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z966 u87 87),Z2089,Z3618⟩,⟨Z331,(R u32 Z1200 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3835⟩,⟨Z545,(R Z1468 u31 31),Z2757,Z3958⟩,⟨(R u110 Z707 110),(R u100 (R u98 Z1837 98) 100),Z3321,Z4095⟩⟩,⟨⟨(R u65 Z129 65),(R u23 Z1025 23),(R Z2191 u59 59),Z3680⟩,⟨Z401,Z1254,Z2594,Z3885⟩,⟨Z593,(R u32 Z1514 32),(R (R Z2906 u119 119) u128 128),Z3983⟩,⟨(R u32 Z780 32),Z1893,Z3424,Z4121⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1081 18),(R u48 Z2230 48),Z3758⟩,⟨(R u65 Z446 65),(R u28 (R u18 Z1299 18) 28),Z2654,Z3914⟩,⟨Z631,(R u32 (R u28 Z1623 28) 32),(R (R Z2960 u123 123) u125 125),Z4009⟩,⟨Z814,(R Z1983 u55 55),Z3495,Z4156⟩⟩,⟨⟨(R u23 Z303 23),Z1126,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z519,(R u32 (R u28 Z1399 28) 32),Z2710,Z3936⟩,⟨Z656,(R u100 Z1777 100),(R (R Z3092 u59 59) u64 64),Z4048⟩,⟨(R u82 Z906 82),(R u48 Z2031 48),Z3560,(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z974 18),Z2109,Z3633⟩,⟨Z344,(R (R Z1229 u87 87) u96 96),Z2499,Z3849⟩,⟨Z551,(R (R Z1473 u31 31) u61 61),Z2783,Z3964⟩,⟨Z724,(R u100 (R u98 Z1841 98) 100),Z3328,Z4104⟩⟩,⟨⟨Z172,(R u23 Z1038 23),Z2198,Z3697⟩,⟨Z405,Z1265,(R (R Z2616 u55 55) u59 59),Z3897⟩,⟨(R Z615 u92 92),Z1534,(R (R Z2910 u119 119) u128 128),Z3991⟩,⟨(R u32 Z785 32),(R (R Z1901 u97 97) u102 102),Z3452,Z4128⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1088 18),(R u100 Z2257 100),Z3763⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),(R Z2673 u36 36),Z3919⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),Z2968,Z4013⟩,⟨(R u18 (R u1 Z836 1) 18),Z1997,Z3517,Z4162⟩⟩,⟨⟨Z309,(R u23 Z1141 23),(R u63 (R u48 Z2388 48) 63),Z3808⟩,⟨Z528,(R u28 Z1404 28),(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨Z660,(R u100 Z1781 100),(R (R Z3121 u92 92) u123 123),Z4055⟩,⟨Z917,(R u100 Z2056 100),Z3582,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u23 Z936 23),Z2074,Z3595⟩,⟨(R u23 Z317 23),Z1182,(R u63 Z2398 63),Z3823⟩,⟨Z533,(R u32 (R u28 Z1413 28) 32),(R (R Z2747 u119 119) u125 125),Z3949⟩,⟨Z671,Z1792,(R u126 (R u110 Z3222 110) 126),Z4062⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z997 82),(R u34 Z2125 34),Z3644⟩,⟨Z377,Z1236,(R (R Z2537 u97 97) u114 114),Z3868⟩,⟨Z558,Z1500,Z2872,Z3971⟩,⟨(R Z749 u31 31),Z1866,Z3341,Z4111⟩⟩,⟨⟨(R u100 Z187 100),Z1058,(R Z2218 u111 111),Z3719⟩,⟨(R u1 Z423 1),Z1282,Z2636,Z3904⟩,⟨Z620,(R u127 (R u95 Z1592 95) 127),(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1918 34),Z3464,Z4143⟩⟩,⟨⟨Z244,(R u82 Z1107 82),Z2294,Z3784⟩,⟨Z497,(R u28 Z1343 28),Z2682,Z3926⟩,⟨Z646,Z1746,Z2995,Z4039⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2010 u111 111) u119 119),Z3538,(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z953,Z2083,Z3613⟩,⟨Z322,(R u32 (R u23 Z1191 23) 32),(R u48 Z2453 48),Z3831⟩,⟨Z542,Z1453,(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨(R u110 Z701 110),(R u100 (R u98 Z1828 98) 100),Z3317,Z4083⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1009 82),Z2174,Z3665⟩,⟨Z384,Z1247,(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z564,Z1506,(R (R Z2884 u55 55) u64 64),Z3977⟩,⟨(R u95 Z767 95),Z1875,Z3384,Z4118⟩⟩,⟨⟨(R u1 Z207 1),(R Z1075 u87 87),Z2223,Z3738⟩,⟨(R u65 Z440 65),(R u28 (R u18 Z1290 18) 28),(R (R Z2646 u119 119) u123 123),Z3910⟩,⟨Z626,(R u32 (R u28 Z1617 28) 32),Z2948,Z4006⟩,⟨Z804,Z1965,Z3489,Z4153⟩⟩,⟨⟨Z276,(R u82 Z1114 82),(R Z2302 u61 61),Z3793⟩,⟨Z513,(R u95 Z1384 95),(R u100 Z2693 100),Z3932⟩,⟨Z652,Z1766,Z3071,Z4045⟩,⟨(R u82 Z901 82),(R u48 Z2020 48),Z3543,(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨Z88,Z970,Z2102,Z3619⟩,⟨Z333,(R u32 Z1202 32),(R (R u48 Z2460 48) u64 64),Z3837⟩,⟨Z546,(R (R Z1469 u31 31) u61 61),(R Z2778 u62 62),Z3959⟩,⟨(R u110 Z715 110),(R u100 (R u98 Z1838 98) 100),Z3323,Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R u23 Z1027 23),(R Z2193 u59 59),Z3684⟩,⟨Z402,Z1256,Z2598,Z3886⟩,⟨(R Z612 u92 92),(R Z1525 u62 62),(R (R Z2907 u119 119) u128 128),Z3984⟩,⟨(R u48 Z781 48),Z1894,Z3427,Z4122⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1082 18),(R u48 Z2235 48),Z3760⟩,⟨(R u65 Z447 65),(R u28 (R u18 Z1302 18) 28),Z2656,Z3915⟩,⟨Z632,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2961 u123 123) u125 125),Z4010⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1984 u55 55),Z3496,Z4158⟩⟩,⟨⟨Z305,(R u23 Z1130 23),(R u126 (R u110 Z2365 110) 126),Z3801⟩,⟨Z522,(R u32 (R u28 Z1400 28) 32),Z2719,Z3937⟩,⟨Z657,(R u100 Z1778 100),(R (R Z3118 u123 123) u128 128),Z4051⟩,⟨(R u82 Z907 82),(R u100 Z2043 100),Z3575,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u28 (R u18 Z981 18) 28),(R (R Z2112 u97 97) u106 106),Z3635⟩,⟨(R Z347 u87 87),(R (R Z1230 u87 87) u96 96),Z2511,Z3854⟩,⟨Z554,(R u95 Z1475 95),(R u126 Z2788 126),Z3965⟩,⟨Z726,(R u100 Z1850 100),Z3333,Z4106⟩⟩,⟨⟨(R u100 Z176 100),(R u23 Z1039 23),Z2200,Z3703⟩,⟨Z406,Z1268,(R (R Z2619 u55 55) u59 59),Z3898⟩,⟨(R Z616 u92 92),(R u126 Z1535 126),(R Z2911 u128 128),Z3993⟩,⟨(R u48 Z786 48),(R (R Z1903 u97 97) u102 102),Z3456,Z4129⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1089 18),(R u100 Z2258 100),Z3764⟩,⟨Z455,(R u82 Z1322 82),Z2678,Z3920⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),Z2969,Z4014⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),Z3521,Z4163⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R u23 Z1151 23) u31 31) u55 55),(R u63 (R u48 Z2390 48) 63),Z3810⟩,⟨Z529,(R u32 (R u28 Z1406 28) 32),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨Z663,(R u100 Z1782 100),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4057⟩,⟨(R u23 Z922 23),Z2064,Z3586,(R u23 Z922 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z941,Z2076,Z3596⟩,⟨Z318,(R u32 (R u23 Z1184 23) 32),(R u63 Z2399 63),Z3826⟩,⟨Z536,(R u28 Z1418 28),(R (R Z2748 u119 119) u125 125),Z3950⟩,⟨(R Z694 u46 46),(R Z1798 u97 97),(R u126 (R u110 Z3223 110) 126),Z4063⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z999 82),(R u34 Z2131 34),Z3649⟩,⟨Z378,Z1239,(R (R Z2538 u97 97) u114 114),Z3875⟩,⟨Z559,(R u32 Z1501 32),(R (R Z2880 u55 55) u64 64),Z3973⟩,⟨(R Z750 u31 31),Z1867,Z3357,Z4112⟩⟩,⟨⟨Z194,Z1059,(R (R Z2219 u111 111) u123 123),Z3722⟩,⟨(R u1 Z424 1),Z1285,(R (R Z2641 u119 119) u123 123),Z3906⟩,⟨Z621,(R u127 (R u95 Z1595 95) 127),(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨(R u48 Z795 48),Z1958,Z3465,Z4145⟩⟩,⟨⟨Z247,(R u82 Z1108 82),(R (R Z2297 u46 46) u61 61),Z3787⟩,⟨(R (R Z509 u66 66) u106 106),(R u28 Z1344 28),(R u100 Z2690 100),Z3928⟩,⟨Z648,Z1763,(R u126 Z2998 126),Z4040⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3539,(R u82 (R u65 Z866 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z963,Z2086,Z3614⟩,⟨Z328,(R u23 Z1192 23),(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3832⟩,⟨Z543,Z1455,Z2753,Z3956⟩,⟨(R u110 Z704 110),(R u100 (R u98 Z1829 98) 100),Z3318,Z4091⟩⟩,⟨⟨(R u65 Z127 65),(R Z1021 u92 92),Z2179,Z3668⟩,⟨Z386,Z1248,(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨Z565,Z1508,Z2897,Z3978⟩,⟨(R Z772 u111 111),Z1877,Z3392,Z4119⟩⟩,⟨⟨(R u1 Z211 1),Z1076,(R u48 Z2224 48),Z3739⟩,⟨(R u65 Z441 65),(R u18 Z1293 18),Z2647,Z3912⟩,⟨Z628,(R u32 (R u28 Z1618 28) 32),Z2958,Z4007⟩,⟨Z805,(R Z1979 u55 55),Z3491,Z4154⟩⟩,⟨⟨Z287,(R u82 Z1115 82),(R u110 Z2307 110),Z3794⟩,⟨Z517,(R (R Z1391 u92 92) u123 123),(R Z2695 u114 114),Z3934⟩,⟨Z653,(R Z1768 u36 36),(R u28 Z3087 28),Z4046⟩,⟨(R u82 Z902 82),(R u48 Z2025 48),Z3553,(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z971 18),Z2103,Z3620⟩,⟨Z335,Z1224,(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3847⟩,⟨Z547,(R (R Z1470 u31 31) u61 61),(R Z2779 u62 62),Z3961⟩,⟨(R u110 Z716 110),(R u100 (R u98 Z1839 98) 100),Z3325,Z4099⟩⟩,⟨⟨Z139,Z1032,(R Z2195 u59 59),Z3686⟩,⟨Z403,Z1259,Z2604,Z3895⟩,⟨Z613,Z1532,(R Z2908 u119 119),Z3985⟩,⟨(R u32 Z783 32),Z1898,Z3445,Z4125⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1083 18),(R u48 Z2236 48),Z3761⟩,⟨(R u65 Z449 65),(R u28 (R u18 Z1303 18) 28),(R Z2670 u36 36),Z3916⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨Z830,Z1985,Z3498,Z4159⟩⟩,⟨⟨(R u23 Z306 23),(R u23 Z1132 23),(R (R u110 (R (R Z2377 u102 102) u106 106) 110) u112 112),Z3803⟩,⟨Z524,(R u32 (R u28 Z1401 28) 32),(R (R Z2721 u55 55) u61 61),Z3938⟩,⟨Z658,(R u100 Z1779 100),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4053⟩,⟨(R u82 Z910 82),(R u100 Z2044 100),Z3578,(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z983 18),(R (R Z2114 u97 97) u106 106),Z3639⟩,⟨(R Z349 u87 87),(R (R Z1232 u87 87) u96 96),Z2512,Z3858⟩,⟨Z555,(R u95 Z1484 95),(R u126 Z2794 126),Z3967⟩,⟨Z735,Z1852,Z3335,Z4108⟩⟩,⟨⟨Z184,Z1043,Z2205,Z3706⟩,⟨(R u1 Z417 1),Z1271,(R (R Z2620 u55 55) u59 59),Z3899⟩,⟨(R Z617 u92 92),(R u126 Z1536 126),Z2912,Z3994⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1906 34),Z3460,Z4130⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1094 18),Z2259,Z3765⟩,⟨Z478,(R u82 Z1323 82),(R u100 Z2679 100),Z3921⟩,⟨Z639,(R u34 Z1724 34),(R Z2990 u62 62),Z4034⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2006 u111 111),Z3524,Z4165⟩⟩,⟨⟨(R u23 Z314 23),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u63 (R u48 Z2392 48) 63),Z3813⟩,⟨Z530,(R u32 (R u28 Z1407 28) 32),Z2732,Z3944⟩,⟨Z664,Z1789,(R (R Z3123 u92 92) u128 128),Z4059⟩,⟨(R u23 Z924 23),Z2065,Z3589,(R u23 Z924 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z951,Z2077,Z3602⟩,⟨(R u23 Z319 23),(R u32 (R u23 Z1187 23) 32),(R u63 Z2401 63),Z3829⟩,⟨Z539,Z1447,(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R Z695 u46 46),(R u100 (R u98 Z1826 98) 100),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4079⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1000 82),(R u34 Z2132 34),Z3651⟩,⟨Z380,Z1242,(R (R Z2539 u97 97) u114 114),Z3880⟩,⟨Z560,(R u32 Z1502 32),(R (R Z2881 u55 55) u64 64),Z3975⟩,⟨(R u95 Z756 95),Z1872,Z3372,Z4114⟩⟩,⟨⟨(R u1 Z205 1),(R Z1070 u87 87),(R (R Z2221 u111 111) u123 123),Z3733⟩,⟨(R u1 Z426 1),Z1286,(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨Z622,(R u127 (R u95 Z1598 95) 127),Z2946,Z4003⟩,⟨(R u48 (R u32 Z796 32) 48),Z1959,Z3467,Z4147⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1109 82),(R (R Z2299 u46 46) u61 61),Z3789⟩,⟨(R (R Z510 u66 66) u106 106),(R u28 Z1349 28),Z2691,Z3929⟩,⟨Z650,Z1764,(R u126 Z3004 126),Z4042⟩,⟨(R u18 Z890 18),(R u48 Z2013 48),Z3540,(R u18 Z890 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z964 u87 87),Z2088,Z3617⟩,⟨Z330,(R u32 Z1197 32),(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3833⟩,⟨Z544,Z1464,Z2756,Z3957⟩,⟨(R u110 Z706 110),(R u100 (R u98 Z1836 98) 100),Z3319,Z4093⟩⟩,⟨⟨(R u65 Z128 65),Z1023,Z2185,Z3670⟩,⟨Z400,Z1251,(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨(R u28 Z575 28),(R u32 Z1512 32),Z2904,Z3979⟩,⟨Z777,Z1892,Z3397,Z4120⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1077 18),(R u48 Z2229 48),Z3756⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),Z2652,Z3913⟩,⟨Z630,(R u32 Z1620 32),(R (R Z2959 u123 123) u125 125),Z4008⟩,⟨Z808,(R Z1982 u55 55),Z3493,Z4155⟩⟩,⟨⟨Z300,(R u82 Z1120 82),Z2320,Z3799⟩,⟨Z518,(R u32 (R u28 Z1395 28) 32),Z2700,Z3935⟩,⟨Z654,(R Z1769 u36 36),(R u28 Z3091 28),Z4047⟩,⟨(R u82 Z903 82),(R u48 Z2026 48),Z3559,(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u28 (R u18 Z972 18) 28),Z2106,Z3632⟩,⟨Z341,Z1227,Z2488,Z3848⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),(R u126 Z2781 126),Z3962⟩,⟨Z718,(R u100 (R u98 Z1840 98) 100),Z3327,Z4103⟩⟩,⟨⟨(R (R Z165 u2 2) u36 36),(R u23 Z1037 23),(R Z2196 u59 59),Z3688⟩,⟨Z404,Z1260,(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨(R Z614 u92 92),(R u126 Z1533 126),(R (R Z2909 u119 119) u128 128),Z3986⟩,⟨(R u48 Z784 48),(R (R Z1900 u97 97) u102 102),Z3451,Z4127⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1087 18),(R u48 Z2242 48),Z3762⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),(R Z2671 u36 36),Z3918⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),Z2965,Z4012⟩,⟨(R u18 (R u1 Z833 1) 18),Z1988,Z3500,Z4160⟩⟩,⟨⟨(R u23 Z308 23),(R u23 Z1135 23),(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨Z525,(R u28 Z1403 28),(R (R Z2722 u55 55) u61 61),Z3940⟩,⟨Z659,(R u100 Z1780 100),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4054⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2047,Z3579,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u28 (R u18 Z985 18) 28),(R (R Z2115 u97 97) u106 106),Z3641⟩,⟨(R Z352 u87 87),(R (R Z1233 u87 87) u96 96),Z2513,Z3861⟩,⟨Z556,(R u95 Z1487 95),(R (R Z2802 u102 102) u114 114),Z3969⟩,⟨(R Z747 u31 31),Z1854,Z3337,Z4109⟩⟩,⟨⟨(R u100 Z185 100),Z1048,Z2211,Z3716⟩,⟨(R u1 Z420 1),Z1277,Z2623,Z3901⟩,⟨Z618,(R u126 Z1545 126),(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨(R u32 Z791 32),(R u34 Z1911 34),Z3462,Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1100,(R u100 Z2269 100),Z3773⟩,⟨Z486,(R u82 Z1334 82),Z2680,Z3923⟩,⟨Z640,(R u34 Z1726 34),(R Z2991 u62 62),Z4036⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2008 u111 111) u119 119),Z3531,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z315,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u63 Z2394 63),Z3816⟩,⟨Z531,(R u32 (R u28 Z1411 28) 32),Z2736,Z3945⟩,⟨Z669,Z1790,(R u126 (R u110 Z3220 110) 126),Z4060⟩,⟨(R u23 Z934 23),Z2067,Z3591,(R u23 Z934 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
