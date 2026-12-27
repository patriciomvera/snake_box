import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 548875) (lf 7046897705) (lf 99739700883462732043010058) (lf 1982646)) (node (lf 81605370723237347941498886) (lf 11745444006) (lf 6107603027) (lf 3293509)) (node (lf 7969714099905612644488) (lf 12685058197) (lf 121510733389981) (lf 100066027552796)) (node (lf 1318945) (lf 8389107757) (lf 68727060930605) (lf 133053121708086))) (node (node (lf 4765048839) (lf 58827026554891) (lf 7315497035) (lf 139104664395965)) (node (lf 1812127763) (lf 132503030849705) (lf 7852433491) (lf 3162467)) (node (lf 87421711769747) (lf 1515577) (lf 827491) (lf 113260301500446)) (node (lf 88521357631641) (lf 4026990640) (lf 1974385) (lf 16912449603))) (node (node (lf 2885787659) (lf 1417261) (lf 43435743043599) (lf 3350935)) (node (lf 46732801187861) (lf 63225878437907) (lf 5503500310) (lf 10939924496)) (node (lf 6862900449933387776138) (lf 101716906541208) (lf 925801) (lf 13825761358)) (node (lf 1384611) (lf 125358554317000) (lf 1085497268139327664) (lf 16107044965))) (node (node (lf 112710479126669) (lf 15906218125) (lf 7583965261) (lf 3260711)) (node (lf 84022336846697872777953286) (lf 1482805) (lf 120410617757850) (lf 95667712540696)) (node (lf 8117414157133615939724) (lf 103366643826842) (lf 58830449360938) (lf 11677491246)) (node (lf 3154436103) (lf 14564270279) (lf 2007157) (lf 3154436103)))) (node (node (node (lf 1335431) (lf 12416589993) (lf 129206509478091) (lf 950328)) (node (lf 1771031555610981269512) (lf 3288719377) (lf 7718264915) (lf 3342667)) (node (lf 1269787) (lf 31339772796967) (lf 995415378645057692) (lf 10469810204)) (node (lf 2214846489) (lf 139100906021045) (lf 139104396091627) (lf 119859250413626))) (node (node (lf 13355901063) (lf 102816082665643) (lf 14027432139) (lf 139104597278908)) (node (lf 5570256915) (lf 797232803100295312) (lf 16443416787) (lf 3244397)) (node (lf 102814874558611) (lf 3825655833) (lf 1876195) (lf 128653464518686)) (node (lf 88521290514584) (lf 581699) (lf 62129454063665) (lf 128656685744206))) (node (node (lf 2885902347) (lf 4094042157) (lf 43435675926542) (lf 3293455)) (node (lf 1237015) (lf 102816619602099) (lf 51133398278219) (lf 9664225296)) (node (lf 8043618171440365453450) (lf 33539064422427) (lf 7584161865) (lf 1335397)) (node (lf 1482921) (lf 647239) (lf 63779392733266) (lf 16912449637))) (node (node (lf 43431850270727) (lf 26941189349391) (lf 7583965201) (lf 3211569)) (node (lf 100615985504407) (lf 4094107701) (lf 8389369947) (lf 113259898847256)) (node (lf 18144022454287) (lf 1548349) (lf 129207851638955) (lf 15369355310)) (node (lf 96218610196615) (lf 15638077641) (lf 8389566549) (lf 96218610196615)))) (node (node (node (lf 89070240874630) (lf 15637749897) (lf 120410416439435) (lf 68727329366077)) (node (lf 792721505079361672) (lf 7583703085) (lf 102158438020455122562727954) (lf 3260753)) (node (lf 50029859676187) (lf 30790016974870) (lf 6174670880) (lf 133051376877596)) (node (lf 2214830105) (lf 139100905971869) (lf 139104127639725) (lf 131953878499386))) (node (node (lf 84122371432583) (lf 129205167038635) (lf 14832771277) (lf 3162371)) (node (lf 10403111059) (lf 1080961228892078224) (lf 14564368533) (lf 3309941)) (node (lf 120409073885339) (lf 3825639449) (lf 7047241767) (lf 11677319203)) (node (lf 352291) (lf 696393) (lf 62129386946608) (lf 14630559834))) (node (node (lf 11476770955) (lf 12684992683) (lf 13960339658) (lf 3244315)) (node (lf 3691192343) (lf 133602810945683) (lf 50583642456090) (lf 128652524994576)) (node (lf 3394471143134332092428) (lf 32989308600346) (lf 131957033566376) (lf 16107044899)) (node (lf 1876149) (lf 113812943986823) (lf 16443662563) (lf 138554169589866))) (node (node (lf 25840603750411) (lf 26391433527310) (lf 132505178595529) (lf 3326259)) (node (lf 819738705199775878) (lf 4279914871868140961812) (lf 6241820701) (lf 128653061865496)) (node (lf 17594266632206) (lf 8389107771) (lf 129207784521898) (lf 138550143057966)) (node (lf 819747502366670982) (lf 8560262142083443769480) (lf 139104664576213) (lf 819747502366670982)))) (node (node (node (lf 2617368583) (lf 58827026571307) (lf 1053955576194228362) (lf 68727262249020)) (node (lf 936845490254913672) (lf 91882494582086001678942224) (lf 133605361344659) (lf 3293523)) (node (lf 32437673615371) (lf 12282388647) (lf 106994141370980030466244642) (lf 95668115193886)) (node (lf 2214797329) (lf 4094107697) (lf 9298240007368016167084) (lf 1876035))) (node (node (lf 110511187435657) (lf 129205167022219) (lf 1695823) (lf 3260675)) (node (lf 14161240211) (lf 63225878454323) (lf 5570617367) (lf 3219847)) (node (lf 120407194820747) (lf 466969) (lf 6980124710) (lf 12482723875)) (node (lf 1400995) (lf 1876169) (lf 132506990739632) (lf 133055537627226))) (node (node (lf 13624500363) (lf 11879686285) (lf 5436465229) (lf 3260709)) (node (lf 30238650327047) (lf 133603213598867) (lf 120410684874907) (lf 85772107743256)) (node (lf 121508719763613) (lf 103916399583387) (lf 58830516477995) (lf 16912449571)) (node (lf 3154452519) (lf 7047028807) (lf 134706483585203) (lf 3154452519))) (node (node (lf 43432789794823) (lf 96768768688294) (lf 132505178546321) (lf 3178821)) (node (lf 252219172996694024) (lf 16443154611) (lf 105181121517887267174711324) (lf 86871887822876)) (node (lf 87971601793174) (lf 68723570860061) (lf 62129722712109) (lf 12214640694)) (node (lf 2751782921) (lf 58829979639883) (lf 1135041812513980596) (lf 2751782921))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879653543) (lf 99740291179273090748661770) (lf 7852597305)) (node (lf 1187857) (lf 1450033) (lf 7718215763) (lf 3342661)) (node (lf 7969822190145161576596) (lf 16443220149) (lf 139103053766813) (lf 102265050841116)) (node (lf 2214846493) (lf 8389107741) (lf 110016382146554406048989228) (lf 138550679928886))) (node (node (lf 10134560903) (lf 58827831861259) (lf 6241787981) (lf 139104127525053)) (node (lf 3422740499) (lf 132503030849681) (lf 7852499029) (lf 3309923)) (node (lf 87421711769739) (lf 3825655861) (lf 860261) (lf 119857371365406)) (node (lf 88521357631633) (lf 4026990624) (lf 62129722695761) (lf 119860592590926))) (node (node (lf 1812062219) (lf 3288703019) (lf 43985767317574) (lf 3326217)) (node (lf 86321931657363) (lf 92484965266054652776169490) (lf 14564360392) (lf 95667175669776)) (node (lf 8043492070650799079562) (lf 1531963) (lf 7584161865) (lf 14630469667)) (node (lf 1417379) (lf 1630279) (lf 1990771) (lf 16108003440))) (node (node (lf 918828891648401546) (lf 8707709976289488486540) (lf 5436448785) (lf 3162411)) (node (lf 87421443301523) (lf 3825639475) (lf 1810525) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 103366643761306) (lf 130307900334283) (lf 113261375242286)) (node (lf 3691307015) (lf 15638012103) (lf 8389566579) (lf 3691307015)))) (node (node (node (lf 1204363) (lf 11879653513) (lf 129207314784459) (lf 852024)) (node (lf 97316510998665) (lf 7583703087) (lf 6107586579) (lf 3178833)) (node (lf 17044376608787) (lf 31339772796951) (lf 6241787937) (lf 15369207836)) (node (lf 2214846481) (lf 103916399599773) (lf 132507057873101) (lf 12483076154))) (node (node (lf 13356032135) (lf 96218878664843) (lf 14832738507) (lf 139104060407996)) (node (lf 5570453523) (lf 1080961229026328744) (lf 14295916693) (lf 3309933)) (node (lf 120407060603027) (lf 466999) (lf 1908965) (lf 131951999451166)) (node (lf 88521156264080) (lf 614467) (lf 62129655578704) (lf 131955220676686))) (node (node (lf 5033385995) (lf 7315267629) (lf 114912858300615) (lf 3162391)) (node (lf 17044108140563) (lf 100617462112403) (lf 51133398278171) (lf 113259361976336)) (node (lf 8043618172539877081226) (lf 32439015923739) (lf 7584161833) (lf 1876131)) (node (lf 1876137) (lf 5302181895) (lf 63779392733234) (lf 16913309820))) (node (node (lf 25840603766799) (lf 26941189316623) (lf 101553901283135817486237712) (lf 3162419)) (node (lf 100615582834823) (lf 7852204085) (lf 6241869853) (lf 119856968712216)) (node (lf 18144022421519) (lf 4094124085) (lf 129758144512202) (lf 128654538260526)) (node (lf 100616656707719) (lf 15638143177) (lf 8389566517) (lf 100616656707719)))) (node (node (node (lf 1105927) (lf 8560118009301034123400) (lf 129206509461643) (lf 68727329235005)) (node (lf 936836693155217544) (lf 3288670225) (lf 133605361361107) (lf 3342673)) (node (lf 50031738724379) (lf 30790016876566) (lf 655392) (lf 138548935098396)) (node (lf 2214830097) (lf 139100905906333) (lf 139104396091597) (lf 133053390143546))) (node (node (lf 92918464454791) (lf 102816082649227) (lf 15906513101) (lf 3187075)) (node (lf 12013723795) (lf 1466419) (lf 16443482325) (lf 3342709)) (node (lf 102815008776339) (lf 466997) (lf 7047012391) (lf 11678277678)) (node (lf 417827) (lf 11953940565911115726914) (lf 132507057856689) (lf 15369715802))) (node (node (lf 13624254603) (lf 11611234445) (lf 13960339654) (lf 3178789)) (node (lf 30238650327059) (lf 102816619585683) (lf 50583642390554) (lf 131951059927056)) (node (lf 103914654638235) (lf 32438948806682) (lf 128108407095464) (lf 16107462768)) (node (lf 1026919682631073954) (lf 13423403142) (lf 16443662547) (lf 133057014022256))) (node (node (lf 43432789794827) (lf 26391433494542) (lf 114912858284177) (lf 3277117)) (node (lf 819742003734659206) (lf 12416622771) (lf 8389369933) (lf 131951596797976)) (node (lf 17594266599438) (lf 33539064504349) (lf 1941613) (lf 102266795671606)) (node (lf 1384489) (lf 1663051) (lf 139104664576181) (lf 1384489)))) (node (node (node (lf 4764852231) (lf 58827831877675) (lf 1053962173263995018) (lf 68727262117948)) (node (lf 7674638256168252833928) (lf 97318524526737) (lf 133055135768722) (lf 3342675)) (node (lf 50029859659787) (lf 12282388631) (lf 128658163130530) (lf 100066161770526)) (node (lf 2214797329) (lf 4094107681) (lf 8855504637150434525356) (lf 15704342595))) (node (node (lf 900812294652502150) (lf 6862972516324592599178) (lf 44535523139655) (lf 3285391)) (node (lf 14161436819) (lf 63225475784723) (lf 671814) (lf 83572547584016)) (node (lf 120409073901723) (lf 101717107974297) (lf 6979895334) (lf 12483584058)) (node (lf 1466531) (lf 1745101) (lf 1085497268139327664) (lf 138553095848026))) (node (node (lf 9887797121270329483274) (lf 15906250925) (lf 5436465225) (lf 3309861)) (node (lf 2080563207) (lf 6863008549520194945170) (lf 120960977617098) (lf 86871619387416)) (node (lf 6936696433977169445004) (lf 102816351084699) (lf 59380809351242) (lf 16912769148)) (node (lf 3691323431) (lf 7047094345) (lf 16309313747) (lf 3691323431))) (node (node (lf 43433863536647) (lf 96768768688294) (lf 941365585509941392) (lf 3195205)) (node (lf 119307817394327) (lf 12685090997) (lf 139103053766869) (lf 10469269532)) (node (lf 10738720922) (lf 4094074909) (lf 68726792478797) (lf 15369420854)) (node (lf 3825606697) (lf 50033081278475) (lf 1103514964915290292) (lf 3825606697))))) (node (node (node (node (lf 1138823) (lf 11342766217) (lf 99740291233316286277107722) (lf 950376)) (node (lf 44533509398543) (lf 3288719405) (lf 63228026200147) (lf 3162443)) (node (lf 7969822190145161576584) (lf 9002857885867424759956) (lf 139103053717661) (lf 113260167282716)) (node (lf 2214846493) (lf 95509714816837451367415836) (lf 110016824868412175078228012) (lf 12482797626))) (node (node (lf 13355786375) (lf 90067113590792198824411146) (lf 7315529805) (lf 139104597410012)) (node (lf 5570224147) (lf 132503030833297) (lf 14564368595) (lf 3342691)) (node (lf 102815008792731) (lf 3825655861) (lf 893029) (lf 10604027934)) (node (lf 88521357598865) (lf 4026925088) (lf 62129722695729) (lf 13825253454))) (node (node (lf 2885804043) (lf 4094009387) (lf 43985767317518) (lf 3178765)) (node (lf 99516339658901) (lf 92487031301390908245950482) (lf 14564262040) (lf 100065222246416)) (node (lf 8043618172539944263826) (lf 33539064487979) (lf 860233) (lf 14631067738)) (node (lf 1482915) (lf 5302198343) (lf 64329148555347) (lf 16241279077))) (node (node (lf 918828892453707914) (lf 1433647) (lf 7583965257) (lf 3309867)) (node (lf 100615582834835) (lf 4094074931) (lf 6241869909) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 846779546229620890) (lf 130307900334251) (lf 119858445107246)) (node (lf 88858040197222780681601030) (lf 13490512009) (lf 7852679253) (lf 88858040197222780681601030)))) (node (node (node (lf 1335435) (lf 15637815465) (lf 120410282221707) (lf 2072701)) (node (lf 114910844559501) (lf 62125695688721) (lf 7718199315) (lf 3211601)) (node (lf 17044376608779) (lf 31339772698647) (lf 753744) (lf 128653330300956)) (node (lf 2214846481) (lf 139100906021037) (lf 132507057873069) (lf 15369453626))) (node (node (lf 891803995751907463) (lf 129204361732267) (lf 15906480331) (lf 1139544861982818492)) (node (lf 10403094675) (lf 1080961229026328720) (lf 14832836821) (lf 3342701)) (node (lf 102814874558603) (lf 3825655849) (lf 1941733) (lf 133051511095326)) (node (lf 1335331) (lf 680003) (lf 62129655578672) (lf 133054732320846))) (node (node (lf 5033517067) (lf 7315365933) (lf 114363102478534) (lf 3211543)) (node (lf 17044108140551) (lf 102816485367955) (lf 51133398212635) (lf 119856431841296)) (node (lf 1286173) (lf 32989308665898) (lf 132506789159081) (lf 15704342563)) (node (lf 1482925) (lf 5302181895) (lf 63779392602162) (lf 131957099724906))) (node (node (lf 43432789811215) (lf 25841409253391) (lf 132505178595533) (lf 3277107)) (node (lf 100615985488019) (lf 4094074901) (lf 68725718605853) (lf 10201374744)) (node (lf 17044242358287) (lf 4094124077) (lf 129758144512170) (lf 131953073193006)) (node (lf 100617059360903) (lf 14564270217) (lf 7852433461) (lf 100617059360903)))) (node (node (node (lf 1006706695) (lf 1400875) (lf 129207314768011) (lf 68726792364093)) (node (lf 936845489248239752) (lf 7583703081) (lf 120410819158163) (lf 3162451)) (node (lf 32437673615379) (lf 30239925518358) (lf 1859683) (lf 10603487262)) (node (lf 2214830097) (lf 851282596235411612) (lf 139104396091565) (lf 138550948364346))) (node (node (lf 92919001325703) (lf 129205167055019) (lf 15906611405) (lf 3195139)) (node (lf 14161207443) (lf 32439284441139) (lf 16443416725) (lf 3252619)) (node (lf 120407194820755) (lf 3825541145) (lf 6644359207) (lf 12214255651)) (node (lf 811043) (lf 1679561) (lf 132507057660081) (lf 128657491050586))) (node (node (lf 11476885643) (lf 15906218155) (lf 13893189830) (lf 3195173)) (node (lf 2080563219) (lf 133603213631667) (lf 50033282596890) (lf 133050571571216)) (node (lf 121506840682651) (lf 103916399648939) (lf 1925227) (lf 16241279011)) (node (lf 1368103) (lf 1646665) (lf 16443662515) (lf 138554572243056))) (node (node (lf 43433863536651) (lf 25841342136334) (lf 132505178595473) (lf 3309885)) (node (lf 1253401) (lf 12685058227) (lf 6241755165) (lf 133051108442136)) (node (lf 87971601793174) (lf 68723570860085) (lf 68727060930667) (lf 113261912113206)) (node (lf 3288670247) (lf 50033081294923) (lf 134706483601589) (lf 3288670247)))) (node (node (node (lf 2617434119) (lf 32438747488267) (lf 5436448843) (lf 68726725247036)) (node (lf 1204243) (lf 132503030849709) (lf 1744981) (lf 3244381)) (node (lf 50031738740763) (lf 12282290327) (lf 133056209641634) (lf 102265185058846)) (node (lf 270361) (lf 4094042145) (lf 9298226494919463764140) (lf 16107044931))) (node (node (lf 900812294652559497) (lf 8633859947400709554314) (lf 44535523139599) (lf 3293443)) (node (lf 7748434236364146507923) (lf 32439284424723) (lf 671766) (lf 85771570872336)) (node (lf 120409073868947) (lf 101717107875993) (lf 6577242150) (lf 1335363)) (node (lf 1859747) (lf 1876173) (lf 132506990543024) (lf 15704342629))) (node (node (lf 86321394720907) (lf 12684992653) (lf 7583965263) (lf 3326245)) (node (lf 3691241495) (lf 8929043885775664726162) (lf 120960977617050) (lf 10200834072)) (node (lf 8117288054694580748428) (lf 846779546229620890) (lf 59380809351210) (lf 100067235512366)) (node (lf 30239724199943) (lf 468418346611163144) (lf 16309313715) (lf 30239724199943))) (node (node (lf 43433863667727) (lf 11812593834) (lf 1080978823225868432) (lf 3227973)) (node (lf 119307280490633) (lf 12416622741) (lf 121510733455517) (lf 10940022812)) (node (lf 10738720918) (lf 8389107765) (lf 68726792478765) (lf 128655075131446)) (node (lf 3288670217) (lf 58829174300683) (lf 1135041811574325428) (lf 3288670217))))) (node (node (node (node (lf 1204359) (lf 15637749927) (lf 120410416455883) (lf 7785480248)) (node (lf 44533509398541) (lf 3288719401) (lf 63227623530515) (lf 3244363)) (node (lf 7969822190145161560200) (lf 1499191) (lf 139103053652125) (lf 119857237147676)) (node (lf 2214846489) (lf 103916399665309) (lf 110016824881924623227781164) (lf 113262180548666))) (node (node (lf 11208417415) (lf 90068884532266470469812234) (lf 7315628109) (lf 139104597409980)) (node (lf 3422773267) (lf 132503030800529) (lf 14832804051) (lf 3178861)) (node (lf 120407194837147) (lf 3825655849) (lf 958565) (lf 15369224222)) (node (lf 88521223381137) (lf 3758489632) (lf 62129722499121) (lf 15369617486))) (node (node (lf 5033287691) (lf 7315234859) (lf 43985767284750) (lf 3244303)) (node (lf 117108525703317) (lf 92487031319405306755432466) (lf 1794139) (lf 102264245534736)) (node (lf 8043618172539944263818) (lf 33539064487963) (lf 860201) (lf 1876003)) (node (lf 1417385) (lf 598087) (lf 63228563054643) (lf 16242221170))) (node (node (lf 17043571204107) (lf 26941189349415) (lf 5436416017) (lf 3326251)) (node (lf 87421443301511) (lf 7852171315) (lf 6241869901) (lf 10201096216)) (node (lf 1302559) (lf 102816283967642) (lf 130307900137643) (lf 11677769774)) (node (lf 100617059377319) (lf 14564335817) (lf 7852679221) (lf 100617059377319)))) (node (node (node (lf 1335443) (lf 15637881001) (lf 129207314800843) (lf 68727329366109)) (node (lf 114910844690577) (lf 3288702993) (lf 63228026183699) (lf 3244369)) (node (lf 32437673631771) (lf 30790016974886) (lf 753696) (lf 131951865233436)) (node (lf 270367) (lf 139100906021021) (lf 139104127639757) (lf 128655343566906))) (node (node (lf 9740205152083657170950) (lf 102815948431499) (lf 13758980237) (lf 1139544861982818492)) (node (lf 12013707411) (lf 1080961229026295952) (lf 16443449557) (lf 3285391)) (node (lf 120407060603019) (lf 3825655833) (lf 2007269) (lf 138549069316126)) (node (lf 319523) (lf 811075) (lf 62129655382064) (lf 138552290541646))) (node (node (lf 10403029131) (lf 11879686315) (lf 114363102478534) (lf 3277079)) (node (lf 2080579607) (lf 133603213615283) (lf 50583642456138) (lf 15369109520)) (node (lf 3394471143134332141580) (lf 32989308665882) (lf 131957033566408) (lf 15704809578)) (node (lf 1876141) (lf 581639) (lf 63228495937586) (lf 133056611369066))) (node (node (lf 43433863553039) (lf 26391433527334) (lf 114912858316945) (lf 3309875)) (node (lf 100615985488007) (lf 7852236853) (lf 8389369941) (lf 15369175064)) (node (lf 17594266632214) (lf 4094124061) (lf 129758144315562) (lf 133052584837166)) (node (lf 783718705347707014) (lf 15638012041) (lf 112434676543674628493180980) (lf 783718705347707014)))) (node (node (node (lf 1543626759) (lf 32438747504683) (lf 981897982156300426) (lf 68727262249052)) (node (lf 936845490254913676) (lf 7583703057) (lf 133604958691475) (lf 3277139)) (node (lf 50029859659795) (lf 100617327796375) (lf 7718396003) (lf 10940039198)) (node (lf 270365) (lf 1135011022027194524) (lf 9298240007368016167116) (lf 14630469699))) (node (node (lf 92919001391241) (lf 129204361715851) (lf 15906480269) (lf 3227907)) (node (lf 12013756563) (lf 32439150206995) (lf 9003002018649834406036) (lf 3187075)) (node (lf 102815008776331) (lf 466985) (lf 6980124742) (lf 12215148598)) (node (lf 1368227) (lf 1745097) (lf 132506990739664) (lf 131956025983066))) (node (node (lf 13624369291) (lf 12685025453) (lf 1712209) (lf 3227941)) (node (lf 3691175955) (lf 133602945163411) (lf 121510733373595) (lf 138548129792016)) (node (lf 121508719730843) (lf 103916399648923) (lf 59930564976683) (lf 16241680498)) (node (lf 30239724216359) (lf 5436416071) (lf 134706483716307) (lf 138554706460786))) (node (node (lf 25840603750407) (lf 97318524510375) (lf 132505178579089) (lf 3350935)) (node (lf 252219172996694036) (lf 12148170901) (lf 8389369885) (lf 138548666662936)) (node (lf 87971601793174) (lf 68723570860077) (lf 62129722712141) (lf 119858981978166)) (node (lf 3825541159) (lf 58829174317131) (lf 139104664330421) (lf 3825541159)))) (node (node (node (lf 4764917767) (lf 58827831894059) (lf 6241755211) (lf 139104664527069)) (node (lf 1812111379) (lf 97318524493969) (lf 6241820755) (lf 3318163)) (node (lf 85232590957988797898440714) (lf 828762948696850582) (lf 1876069) (lf 10603749406)) (node (lf 270353) (lf 3825606689) (lf 9298240007367613317292) (lf 16241279043))) (node (node (lf 1138699) (lf 8633913990596238000266) (lf 44535523106831) (lf 3326211)) (node (lf 46732801122323) (lf 63225878470707) (lf 573462) (lf 86871082516496)) (node (lf 120409073868939) (lf 101717040857256) (lf 1908841) (lf 13825064995)) (node (lf 10773348927599370633250) (lf 1876181) (lf 132506722107568) (lf 15705350250))) (node (node (lf 95118293082253) (lf 15906349229) (lf 5436465169) (lf 3211559)) (node (lf 3691175943) (lf 8929061900174174208146) (lf 120960977551514) (lf 10939990040)) (node (lf 8117414157133615939732) (lf 103366643826858) (lf 59380809154602) (lf 102266258800686)) (node (lf 3691372583) (lf 14027399367) (lf 1099011914909499570) (lf 3691372583))) (node (node (lf 81605370651179753903570950) (lf 11812593830) (lf 1728595) (lf 3260741)) (node (lf 6789122479188201341064) (lf 16443187381) (lf 139103053766861) (lf 95667980976156)) (node (lf 10671571094) (lf 4094009373) (lf 68727060930637) (lf 131953610063926)) (node (lf 7046832169) (lf 58829979607051) (lf 1990839) (lf 7046832169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b0a3ecc5250b09 0x110a3edc2970516 0xebc29b47dd88ba 0x6d429c47df8752) (w 0xf9c1e047e1835e 0x1f9622b84508fc7 0x1f9e22a83df08a1 0x16c23f4c3c30a6d)) (q (w 0x4740b747eb8fb6 0x1fbe23784508fdb 0x18123f8c18f0a25 0x11a435f47f38a82) (w 0x1a7c32d47f58e56 0x1fde1d981bf0d02 0x16c23fcc40f09b5 0x11cc1e047fb8a82))) (q (q (w 0x1ad435447fd88de 0x6fc2c286570fff 0x16143ff867c9003 0x8d414045858766) (w 0x200e0ef826e8fff 0x1c3a402c28b074d 0x1fb2403c7b709d6 0xdbc387480981ba)) (q (w 0x20361e184529017 0x203e0be80b102f5 0x204638c82350e39 0x5c2409c0e702f9) (w 0x205e0c78815823a 0x9c23f5c5410fd5 0x6042894819843e 0x6ec16c80109037)))) (q (q (q (w 0x19ae35b866a903b 0xb160df82c50ca6 0xe8240fc32b061d 0xdc41d1482186e2) (w 0x20962c485b69047 0x1c1c382840f0e19 0x20a62c4856a904f 0x42415c33d01fd)) (q (w 0x1cec3c4812b025e 0x1d163a28010905b 0x20b40988129025a 0x20be3ad8010905b) (w 0x48c39dc73b0021 0x101c26f48318242 0x2c0a2483389fe 0x1d2c0084145828e))) (q (q (w 0x1d2e09c8010828f 0x14942ad4835826a 0x14bc31248378a42 0x1cdc00848398a5a) (w 0x20ee27f83c08e6f 0x1964163863b0cd9 0x20f633c83b28c77 0x20fe296852f0c4d)) (q (w 0x1d6e3e5875b03a5 0x19060df86410cb9 0x4cc32ec0e302f1 0x210e09d817e9083) (w 0x4ec09b81330e89 0x211e11a827a908b 0x114a424c13702fd 0xdbc389484b87a6))))) (q (q (q (q (w 0xe0c1d2484d86e2 0x1c441b78792909f 0x214e2a0853a90a3 0x4242ac7330021) (w 0x145c39447418e82 0x9f242cc72d10af 0x6dc0f7485b8466 0x16e41f4855283df)) (q (w 0xefc261485d8b7a 0xfac2df43b98772 0x10cc2cf485f87ce 0xeec23e48618a5a) (w 0x38c3a54863876e 0x1d2e0be817b01ce 0xe9a432c21f06a1 0x10a420d48678512))) (q (q (w 0x242434c45308aa 0x10cc2ce486b80a2 0x72c10785bf0b72 0x1384215841890db) (w 0x824154486f89ba 0x21ce2a085aa90e3 0x167243ac19f0d7d 0xbec1b0459d8a5a)) (q (w 0x94411e487785e6 0x18c243cc36106ce 0xc329887b8d6e 0x864110887d837e) (w 0x22062f2860890ff 0x1cba441c21f04e9 0xacc18f48858bc6 0x18cc3188002910f)))) (q (q (q (w 0x18ce1ef83d28c63 0x1732444c02908a5 0x18cc228488b8bc6 0x93c11f463388aa) (w 0xa02446c28104fe 0x2234447c1b70372 0x2246195875c911b 0x1caa449c13b09b9)) (q (w 0xf0244ac55b0aea 0x178c30d489788e2 0x226e0ef853c9133 0x22760de85290a39) (w 0x15c244fc4f70c2d 0x1152450c05500ae 0xfa423d48a3881e 0xe9a452c5b90b7a))) (q (q (w 0x150430548a78656 0x11a414685b09153 0x22ae2c4856c851b 0x9fa456c5e10c49) (w 0x8d413e48af8056 0x22ce1b486289163 0x162431248b58bc2 0x14762ff851c916f)) (q (w 0x136c41dc4fb1075 0x17242b988ac9173 0x22ee09e84dc915b 0x22f631583030c49) (w 0x22fe12a825b04f9 0x2306128825704f9 0x9f245fc8bf0c56 0x9c0f848c38406)))))) (q (q (q (q (q (w 0x231613e82810406 0x231e44680550501 0x2152464c2bf069d 0x136a465c011111e) (w 0xb6a466c4fb0926 0x17fc31485df05ea 0x2346254849a919f 0x166a469c47108a5)) (q (w 0x145c2b048d58b6a 0x23662b9862a91af 0x16da46dc5730ab5 0x12cc31548dd8ae6) (w 0x1a5635b869491bf 0x1adc34248e18cf2 0xecc20086790d0b 0x23962f187ae91c7))) (q (q (w 0x21e61b381b910f1 0x239e1f283e30425 0x23a63b682890da5 0x23a2475c2650516) (w 0x15d430e47db8fb6 0x23b610a836691d3 0xf02477c5750b5d 0x73415848f1895a)) (q (w 0x16f4106855291e7 0x129c1e048f58b6e 0xabc0e382ac91ef 0xabe456855a855b) (w 0x19e236fc6df0021 0x19e61d9800310f6 0x21ee15a82bd10f9 0x17f631083030bf9)))) (q (q (q (w 0xd9a0e0c1c10021 0xda4315462185aa 0x12be257862491f3 0x146a473c8e707a5) (w 0x11a4289451b8a52 0x13fc20584de91f7 0x23fe207844c91fb 0x6fa480c6290ee1)) (q (w 0x178c304463b8c76 0x241627484ce9207 0x241e1fa83fb0cf1 0x137426d80570831) (w 0x242e1c183a29213 0x243617c85d90bf5 0x1812487c13b06c1 0xd9a488c53f0bc2))) (q (q (w 0x15d42ad45698ad2 0x941f2803a9227 0x122c24086788077 0xa0c29f85be922b) (w 0x245e19c83a70c16 0x24661fc811109a5 0x246e287839b0c11 0x247617c830306bd)) (q (w 0x5ba48fc06d02e1 0x13a42694921821e 0x230e46182809247 0x186a492c05708a1) (w 0x1a2248dc5e31236 0xc201863f0cee 0x24a62c7856a924f 0x6940be492b8812))))) (q (q (q (q (w 0x150c23285aa925b 0x24be093817a8a87 0x1b0a0bac1a502e9 0xda41b14931833e) (w 0x24d622e85aa9267 0x144a49bc1970dfd 0x11743b6493988b6 0x13a43b885890a26)) (q (w 0x138c287493b8a1e 0x24fe10181ee927b 0x143a4a0c1850dfd 0xe3c37f494389ee) (w 0x251627484eb0ee2 0x143a480c4e91202 0x138c480494789d2 0x25260c787189203))) (q (q (w 0x143a341c6830765 0x250627184fd1282 0x15c24a5c8910c11 0x150429b494d8a2a) (w 0x25324a8c76d129f 0x2244188494d84aa 0xf4c22a49538eba 0x255e06884be92ab)) (q (w 0x12fa4acc18102f1 0x32425f495b81ba 0x6044afc17d12bb 0xf244ad87191276) (w 0x1d8c2ff875d1277 0x1c624aac76512aa 0x138441a84db1282 0x185a4a0c73312aa)))) (q (q (q (w 0x1dc42f0857309d2 0x248a4aac7650be2 0x6040bc8719023a 0x143a4b0c4e90a1e) (w 0x254a4b1c1790302 0x2cc4b1871901ba 0x1d743998011016e 0x5ea4a9c4e90566)) (q (w 0x256c38c817f01f6 0x228420987630792 0x17fc3ae856312a6 0x1504448860a81f7) (w 0x16244a9c76d1123 0x17fc26280fb0ee2 0x2cc4b0875e81f7 0x1ccc008881d016e))) (q (q (w 0x24ee49d8762898b 0x1d741f984c50826 0x25542ef87650bfe 0x5e438c44c58ac6) (w 0x143c37f8181030a 0x2cc25b84e30a0a 0x1ccc00880b7015e 0x12de0c0817a815f)) (q (w 0x11744ad85130e32 0x228420987630792 0x177c2ff875d015e 0x13143b885890eda) (w 0x25542ef876501f6 0xc42057c9410ac6 0x1c6207dc0d1065e 0x1316399883512b6))))))) (q (q (q (q (q (q (w 0x20743af83790c39 0x13f425986ff0bbe 0x131426e483589c6 0x2dc2ef44c5906a) (w 0x1dc427d85f109ba 0x1d8c00883c9098a 0x1d74057840f082a 0x1ccc4a085630bfe)) (q (w 0x5f438c40af8ae6 0x20d60ce850e898b 0x11444a0c4570a19 0x15043f4845492c3) (w 0x1d8c1e4894e8fd3 0x1d8a3f4c76d0fd2 0x227c37f496588a2 0x15cc4ad8719024e))) (q (q (w 0x103c3b183c90ee2 0x12cc4aa84db09ba 0x17fc3ae85e10be2 0x115c22e8964913f) (w 0x15cc3b685410b56 0x258e073896292ab 0x17fc3ae89611275 0x25542c4877109d2)) (q (w 0x14644a8493b8eca 0x114c34f83c30d46 0x119423083b30d02 0x1d9c398876108ae) (w 0x1dc24aac76d0aaa 0x138c2748901119e 0x255443948cf8e66 0x1b82439c5730eda)))) (q (q (q (w 0x63c0ce87191026 0x158c467850f0302 0x2bc44f80071276 0x25342cf48cf8eca) (w 0x8ea3f4c7690fd2 0x24062ee857106b6 0xda41bc835f0ebd 0x24042ef85650c3a)) (q (w 0x1dc437f87e90b1a 0x136c46684e309fa 0xeec2b9873309c2 0x233c057889f000a) (w 0x1b0c0d2874a815f 0x1c64370844308be 0x1d74399895b01f6 0x1d8c15983c901f7))) (q (q (w 0xfcc2b1840f0bbe 0x17fc44f88cf015e 0xde61b8861c815f 0x11443b185411269) (w 0x1db4219842d0ae6 0x1da405783c10b16 0x158e1e484ba815f 0x21cc3b145658ec6)) (q (w 0x15cc3b68541126a 0x1fa606e816e8e97 0x159233ec67d0765 0x21ce216843308a2) (w 0x21cc1e0849d0e95 0x2bc23f85c30ed2 0x4420984548e97 0x424268487387a6))))) (q (q (q (q (w 0x374370871912c6 0x1ccc43984bd01a2 0x1d942b284e90eba 0x1dc41e084970926) (w 0x17fc3a585890b16 0x2be3b480af08fe 0x143224bc11d06a5 0x474269456588ba)) (q (w 0x1a0634083b28e67 0x11122c2c24b0b09 0x23841d9474b80da 0x138244fc49110e7) (w 0x37418848cd827e 0x23863f9876c919f 0xf0c286845708a5 0x1892480c4e912a2))) (q (q (w 0x16420b493b89f6 0x227a4a6c56d0ad6 0x110c052854508b2 0xf2425f84bb0a6e) (w 0x13a43128770913f 0x258e286895589c6 0x254a4b2c4e90a21 0x14fc2dc49538bfe)) (q (w 0x23d422b896292cf 0x254e05789530ed2 0x25424b4c4e30a19 0xacc07d496b8792) (w 0x3ee2b585df07e6 0x17fc1e4896b0a2a 0x103c271896092db 0x2bc4b687630ff2)))) (q (q (q (w 0x136a4b0c9530eca 0x145444f83f312d2 0x12742e187670ec2 0x1d942ff80fb0eca) (w 0x25a43fc40fb8792 0x23d422b80fb0ec6 0x1da44a9876512c2 0x24043b840fb815e)) (q (w 0x15ac21885150c4a 0x15943b1840908a2 0x1d8a44fc76d12aa 0x1454218845112d6) (w 0x1d94205856b09b6 0x258c3b2489f913e 0x115c214843109b6 0x3ec1e0889f11ea))) (q (q (w 0x110a07dc0af0ed2 0xf243ee489f8792 0x3ec2f0894a9203 0x94411d40fb8bfe) (w 0xce41d1495386aa 0x258619483a692ab 0x146a3afc3510ebd 0x6ec16f451b837a)) (q (w 0x17ee29785fa85bf 0x8ea16ec1bb05b9 0x6e411f423b8372 0x8f60dc823c847f) (w 0x17e20f8c1b703e1 0x6ec16d45f98a5e 0x166e296859a85b7 0x153a2a8c52b0aa1)))))) (q (q (q (q (q (w 0x14b42cf454f8a56 0x165e29685968b3f 0x154a2ccc52d0b31 0x6f428e45538a56) (w 0x2436297890c8a3b 0x254a2fec4b30bf9 0x149c2f749538376 0x10161d584048bdf)) (q (w 0x1002201c3ab0805 0x6c411344018756 0xb1e0d982c6844f 0x792161c1b30585) (w 0x14942c341e5835e 0x160e29285828b0f 0x892248c3ad0921 0x6d428c42258362))) (q (q (w 0x235629688d48a33 0xb12447c88f1189 0xeac49342c58366 0x21fe0d8887e918b) (w 0x2452483c3ab120d 0x18f40014915875a 0x18fe31f80028c7b 0xa31ac6350005)) (q (w 0x18e400146378c6e 0x18e632981be8007 0x6fa329c655037d 0x19640df46558cae) (w 0x6fe32d81be8caf 0xeca32cc67b0765 0x1adc35043b38cfe 0x192e35b864a8cb7)))) (q (q (q (w 0x18d2331c6b70cc5 0x1ae432946358d72 0x196635c86588ca7 0x195231bc6b50c6d) (w 0x1ad433e46558d6a 0x198635786608cf7 0xa33ec6af0d21 0x1abc32b40038d5e)) (q (w 0xece35783b28caf 0x1a62324c69f0c91 0x1a7c31e467f8d3e 0x1a0634f86808c7b) (w 0x199a321c6770c85 0x19dc33846678cee 0x18fe33b863e8ce3 0x420dbc1b70021))) (q (q (w 0x6f400841c5838a 0x6b60d68010837b 0x420dcc1b90021 0x70c00841bb8376) (w 0x19de39e80108387 0x42348c7490021 0x1d5c00846998e2e 0x1a863a980108d3f)) (q (w 0x42357c6fd0021 0x1b0400846b58e9e 0x2600481d28023 0x74a006c00d03a5) (w 0xebc28c400f801e 0x12a448641d38a42 0x17f629785fc8a33 0x227a35bc43311a9))))) (q (q (q (q (w 0x154c2df46b987f2 0x1b062ce825b038e 0x240dd46fd91ea 0xdbc1d14717801a) (w 0x1d2614183a48e7b 0x1d3e2a285470fed 0x21e23a9c0550479 0x19ba3abc00b0172)) (q (w 0x101c228489f8c7a 0x24362c988f491ab 0x16dc2df825b0b39 0x1dac489876c924f) (w 0x18a412f859a92c7 0x25ae092836092d3 0x5cc06d80d50c7d 0x25be1c0864092db))) (q (q (w 0x25c61b189251039 0x16f44b9c283074d 0x3c004885492eb 0x1c0a44977801a) (w 0x42423f84dc92f3 0x123c483497b897a 0x212e002884a891f 0xe924bec4a90c51)) (q (w 0xe3c314497f86d2 0x260e12a859e9303 0x12f24c2c56b0ae2 0xda41d1498781a2) (w 0x262e2c4894c9313 0x26362c186810d55 0x12fa4c7c5e30fe5 0x13642284991901a)))) (q (q (q (w 0x264e077817c89b3 0x1fda4cac0c902f9 0x18922c0c5810afe 0x42426f496992d2) (w 0x26661f984da932f 0xe924c2c40f1309 0xc0c315499b86e2 0x267e18185fa933b)) (q (w 0x18aa4d0c3f9099d 0x15aa4cfc625133e 0x91c2c349a38856 0x269e2b089a58ab6) (w 0x143a4bbc76912ed 0x251431549a9832e 0x257c38c494589c6 0x17fc3ae83c912b6))) (q (q (w 0x14324afc7630ede 0x10ee25d84cf0876 0x19ec3548517134d 0x269e1fc89a1090a) (w 0x1d8c4d5c4890ac5 0xf024afc76512be 0x1ab24d6c5050a0e 0x63c26249af8c82)) (q (w 0x26c61dd84c2898b 0x178437f83910c4d 0x14fc4bb8605032e 0x16f42db82a7054a) (w 0x143422b845f0d86 0x12ba4d9c7710a1e 0xa944bb44af895a 0x11644d349b5854e)))))))) (q (q (q (q (q (q (q (w 0xe8a4d3c50d08b6 0x12242e449b7833a 0x26ee09088549373 0x206c263843912bd) (w 0x1aa42c149bd88ba 0x1dc42c489b28b07 0x185c29f88dc9367 0x115c4d985e30c0a)) (q (w 0x15f40df48dd8a1a 0x185c30d82e90402 0x178c48186810c0a 0x1dac4d089a7090a) (w 0x143422d845911ba 0x1db439887610ece 0x245c37048dd937a 0x115c22f86c3034e))) (q (q (w 0x10e44af81810a26 0x237427586ff098e 0x16da46ec9bd0eda 0x16e24afc3e307be) (w 0x6fa4d3c5bd07d2 0x10c22449b38702 0x74483863109a6 0x1a8c0e984bf0a7a)) (q (w 0x143422c8681107a 0xf2421d84810916 0x5c22446a387aa 0x3ea1e5c3cb097e) (w 0x1d843b385550d46 0x10ec23f876f0e62 0x241e1e484488d47 0x20f41e586310086)))) (q (q (q (w 0x134c286845b08b2 0x1204351876b07f2 0x1d843b3843b0916 0x17ba21dc8dd0e62) (w 0x17be302860b05d6 0xf2425d84c90fb9 0x16242af876a8d47 0xda43af47dd8ae6)) (q (w 0x1143ee862b128a 0x110c224845b122a 0x12ec26484cb0796 0x1d9c351876d0792) (w 0x1dc427384e30e62 0x242221dc43b09d2 0x10e4351c5890b26 0x5418681e48ebf))) (q (q (w 0x111c29d860b03f2 0xecc22d854507ba 0x7e63b087670cc2 0x151417486811365) (w 0x240c30286190402 0x7e434b84910bc6 0x15cc3af877109e6 0x1d9439887610ece)) (q (w 0x29424f847f09c6 0xece1e484bb097e 0xf76211841f0885 0x16dc2dc89b508f5) (w 0x14fc4cf83b70776 0x18942f083030c0a 0x1a431f43038c56 0x111c22186c3008e))))) (q (q (q (q (w 0x1d842db845708f2 0x115c47a40698e62 0x5c31f447b8ed2 0x19862238443008e) (w 0x294330806908f5 0x1cc41e484bf0976 0x14fc2a286830ec2 0xc0c3b885e30c0a)) (q (w 0x7e434b84910b86 0x127c05283b307ba 0x1d9c1e484bb097e 0x138c21d84390ec2) (w 0x12fc052849080d3 0x49c0bb41f98976 0x1a6a1d9c16b0e32 0x12fc05284910cc2))) (q (q (w 0x10b420c447b8976 0x3240c083b28cc3 0x1d7e43981f88767 0x13e2439c30b0585) (w 0x11ea27cc67b0d3a 0x1fcc4a884bb0b8a 0x10ec39887610792 0x1a76034876d08ba)) (q (w 0x1a434e84a311c1 0x162c205856a80d3 0x16c421385848d3b 0x156a2c2c5410b56) (w 0x158a46ec427083e 0x164c484895188fe 0x246c3b883030b12 0x1db421d87650872)))) (q (q (q (w 0xc0e2e180690aca 0x1dc42b2c503126d 0x1d94181850f1236 0x186a181c0690876) (w 0x1d7a48dc6090736 0x1d9c1e4891b0bd2 0x143c181843b0ec2 0x1a4286845908b6)) (q (w 0xecc4cc84488607 0x12fc23f81970dfe 0x159428783c90976 0x1d9428783030ee2) (w 0x8f2034c0690876 0xd82181c367071a 0xd821d9c6290bb2 0xbd416e443b8262))) (q (q (w 0x20922b2c36706c6 0xd8a3afc3e707d6 0x24de11c891b825a 0x266626f80b90935) (w 0x17024d9c5ff0eb9 0x2ec3ab49b58ae6 0x26f61e484be8eaf 0x26d22bfc57f0b55)) (q (w 0x106426f49b58a7e 0x126c00580b9137f 0x22d41d149c19212 0x23e41d248b58c12) (w 0x270e09d817a91f3 0xf024e2c45d0a21 0x260a280c50109fa 0x260e2b58571086a)))))) (q (q (q (q (q (w 0x156a4e3c2c10b99 0x68c0bd49c98c1e 0x17224e6c1271397 0x137c23f83f31392) (w 0x13dc37f812709ba 0x273e27b85109393 0xaba223c3c9088d 0x137426f847f07e6)) (q (w 0x123406a84c0855f 0x274e2c5856a93a3 0x1f8e25684310fc5 0x24a24ccc99909b5) (w 0x2dc16e49298816 0x26624eac35f06c6 0x145c2e449d787e6 0x276e1c9862a93b3))) (q (q (w 0xdc08249dd8b22 0x27861f984d493bf 0x25de1c8839312ed 0x1bfa247c485091d) (w 0x277627184eb13ba 0x1bfa4f1c4570b7d 0x138c275862912ee 0x279e21883c093cb)) (q (w 0x2424f4c4e3132d 0x165431349eb80be 0x260c1dd899893db 0x13447149ef930a) (w 0x238e2038998809b 0x19a24f8c2550475 0xe9a4f9c2990ca6 0x1a1420149f58b52)))) (q (q (q (w 0x12a43fc4403907a 0xeec47146858966 0x5c4086896c91c7 0x27be20789ee93ef) (w 0x11424fcc40f08a1 0x146431649fb8826 0x274e20489d28a33 0x103c3fc84d909bd)) (q (w 0x27fe1db850893fb 0x280614882950c81 0x280e2a381db0a71 0x26ea502c0dd02e5) (w 0x11440bd881300ae 0x65c0c786ff0e32 0x6040ce84570dc2 0x1a43b1850f0a1a))) (q (q (w 0x282617182c4940f 0x13160c080c90989 0x16da204c4090fdd 0x11b444b47ef885a) (w 0x26c61da89b0912f 0xb6a360c42d0d81 0x1fbc49342db85ea 0x1b0636088f48fdf)) (q (w 0x23da505c2d906cd 0x176c312856b0856 0x1da407d80af0ba6 0x177c1ab84dc8bb7) (w 0x23de2f884930c52 0x173a506c66d0585 0x150c0264a0f8566 0x1d9c28b89630aba))))) (q (q (q (q (w 0x1db42ba80690ec2 0x22744f7404d8ed6 0x13bc0348763009a 0x281c274876509e6) (w 0x144a026c7710ede 0x138c4fe854388ae 0x258e0348763140e 0x15ac2b8858d0475)) (q (w 0x137c098812f113a 0x13dc37f84e3081e 0x1d8c50384e90eca 0xf6c41e49fd80d2) (w 0x12e402285370c62 0x4240b7817101b6 0x1724055847f09ba 0x15842ad860f0b96))) (q (q (w 0x144c22b845107e6 0x1cc43b087670a2e 0x1d9427984ef09c6 0x1a43b18a0709d2) (w 0x1343b889fd0ed6 0x88c2b0404d8ede 0x1dac28b89c893fb 0x1bfc09384df081e)) (q (w 0x13a43b284e309ee 0x1c640348763140e 0x1363b8876f009a 0x26ca4e4c80d0975) (w 0x42409387190fd2 0x115c4e4847f09ba 0x1a43b1804d0a26 0x13a43b284f70dfe)))) (q (q (q (w 0x13650384e30ee2 0x15ac2b684130475 0x25162c489dd128a 0x20324d9c4650a25) (w 0x1d8c28984bb08ae 0x1d943b7848900d2 0xeec2c9899e9393 0x168c2db876c93bb)) (q (w 0x15cc1e185370a7e 0x144c2ad845708a6 0x1fe41f9876b0a2e 0x1d8c50384e309b6) (w 0x168e3b789c900d2 0x144c157845709b1 0x27223b5c76b0a2e 0x138c2d1876b12c6))) (q (q (w 0x1d8c4e4804d140e 0xf022d1c76f00d2 0x11c4412476b8866 0x175c4bb80fb0a9a) (w 0x25142c488b70c56 0x3ee27586ff09c6 0x175e34086b10bdd 0x1db42ed83d50a82)) (q (w 0x1d8c3b0876701f6 0x168c2e1860d00d2 0x1d9427284e7009a 0x24341e040fb940e) (w 0x212c1dd841a8bb7 0x2382486c4510bb6 0x10404448e18bc2 0x1f7448a802f008a))))))) (q (q (q (q (q (q (w 0x34406f82830a8e 0x16fc2f7846b0992 0x1ac434684bb097e 0xf0c4af83e30c86) (w 0x114c34186810cb2 0x22443b6890d07aa 0x17fc3ae851308ae 0x1d843b3876901f6)) (q (w 0x183403487630e62 0x139c2d185c3009a 0xbe503876509ca 0x182a020c3bb0b35) (w 0x136a044c51313ea 0x10cc203883309b2 0x2dc1ab82da81f7 0x114a16dc4dd0bbe))) (q (q (w 0x137c208885507a2 0x124c24c84d90782 0x3ec3b485ff05b6 0x189431480690ec6) (w 0x146c50384e30a86 0xbc02685a312c6 0x252c2ff85a2805f 0x2522017c02f0bc2)) (q (w 0x13dc3b286ff125e 0xbc0c0877109d2 0x122425e404d940e 0x5da16dc4c501f7) (w 0x82c4bb44c58242 0x1740b080970126 0x122425d44d9924a 0x1dbc16d802e8b47)))) (q (q (q (w 0xe4c2cd42db8eca 0x17c43128629015e 0x1da423784730782 0x16bc1418098815f) (w 0x18944f28573006e 0x2bc0ce86e111c2 0x1bfc285818109c6 0x1d8c0178a0709d6)) (q (w 0x24c4026876d00d2 0x2be3b2802f05b6 0x1c644e588131375 0x1b840c0818f09b2) (w 0x1bfc0578475033a 0x138c026876509d6 0xbc0348763140e 0x136017819f0d86))) (q (q (w 0xbc02689cd1291 0x24c401781970dfe 0x20741b0402f805e 0x1a60768178809b) (w 0x1a0a057c3e108a5 0x189a16dc2c30ce2 0x2ec24d44d98be6 0x1b0e12d86268c87)) (q (w 0x1602370c0e902f9 0x18a37fc5eb0bd2 0xe3c3804719885e 0x1cc627484eb0f06) (w 0x1cda3aec23306c5 0xdbc1d247618242 0xcdc17481be8ec7 0x8d41b34767849a))))) (q (q (q (q (w 0x1db602a81b88ed3 0x16062a4854b0b01 0xe8a3b0c1230ec1 0x18e23b8c33306fa) (w 0x18f23eec285050e 0x161a42ac1170236 0x13ac4d44891884a 0xdac19883a291c3)) (q (w 0xa1414381be921b 0x251617a83669263 0x3439b494986c6 0xd8a4a5c77b001e) (w 0x244a549638262 0x25de0ce86e29297 0x154a4d4c23506c5 0xa7413e49bb840e))) (q (q (w 0x2736071817e9393 0x279646181f10501 0x136a4fac2f50c51 0x1802503c4df0172) (w 0x1cda508c51b0bbe 0x105a509c1370266 0x28562b8856d085a 0x4c41c783b309b9)) (q (w 0x1dec4a543b38a06 0xb6616c83609297 0x285e1c7812902bd 0x24c04b820b0075) (w 0x286610381f08077 0x286e1b180b706bd 0x1be250ec2570b79 0x20ec26e4195832a)))) (q (q (q (w 0x2886238844c943f 0x1a1a511c2f905b9 0xa7442e4a258caa 0xc5c1b34a27838e) (w 0x2cc0dd4a298502 0x137c25389e69457 0x15f430c49e789c2 0x28be122887c945b)) (q (w 0xa02518c1ed1119 0xe92519c1b9036e 0x15aa0c9c36f0326 0x4024f8c57113e2) (w 0xf7c4f34a3587ca 0x5ea1efc45508a2 0x76443e49e78272 0x10d42844a3783c2))) (q (q (w 0xc3a51cc6290c4e 0x148443e4a3b857e 0xfcc2b04a3d875e 0x290612f859e947f) (w 0x266a521c5e30c0d 0x140c26f4a458512 0xc0c1b04a47824e 0x126c25384de8607)) (q (w 0x2c07848cd919a 0x129c24d40f1800a 0x234e1e888d29493 0xedc27d897d143d) (w 0x292e0ea826e92fb 0xd32526c47107a5 0x157215ac2b506ea 0x10ac20d43758a2e)))))) (q (q (q (q (q (w 0x29461f183d2949f 0x172a529c12302f5 0x10b42b84a558a2e 0x1f435f4a578ada) (w 0x1ac3654a5980de 0x5ca52cca590e42 0x11742894a5b80fa 0x1f544a1870e94bb)) (q (w 0x298606e84bc94bf 0x1e1c390810f0e09 0x1cac087870e94c7 0x16342b64a658f22) (w 0x15b452083628b1b 0xdc41a64a4194ae 0x89431e866494cf 0x34004869e94d3))) (q (q (w 0x4d432e4a6b8f8e 0x6e40db827a94db 0x29c6006800914df 0x1e0a539c48909a1) (w 0x29d627184ed0c56 0x9f2538c00f14e1 0x3434c4a778452 0x1c9c00787270012)) (q (w 0x189c25985fa94f3 0x10cc2ce4a7b8c56 0x138253ec5b90b7e 0xbec1af4a7f8176) (w 0x2a0e1c689d49503 0x223246fc8df0bf5 0x289a542c281045a 0x16442b64a878b2a)))) (q (q (q (w 0x23041b14a89845a 0xbcc5404a8b8452 0x17e646f85f89503 0x237e22f84690f55) (w 0x2a3627484eb0e25 0x110a547c4eb0e05 0x15411f4a9187f2 0x1b4414d87169527)) (q (w 0x13a42684a958f7e 0x2a6609d8362952f 0x2a3438384f70f75 0x2a6e47287ac951b) (w 0x178c2f387590e9d 0x178c3e74a9d8a46 0x1b5c2f186d4953f 0x2a8e1e487749543))) (q (q (w 0xfd61fd83f51229 0xd7a1fdc4350b35 0x8d450a4aa58712 0x2aa601387fe954f) (w 0x18a2555c5750e51 0xbfc1fdc62707f6 0x2abe0f4827e955b 0x8a411981b914f2)) (q (w 0x9c13f4ab184fa 0x10c441d85089567 0x163255ac4b3135a 0x15042d64ab7845a) (w 0x29e255dc28b1573 0x40255ec2a5054e 0xe3c4b14abf8072 0xb8c051887292c7))))) (q (q (q (q (w 0x16244ce88b690e7 0x189c55a862a933b 0x2b061fc8444956b 0xe8a561c0570281) (w 0x21642e54ac58652 0x16243134ac78e5a 0x2b2e1fc87229593 0xf02566c3f909a5)) (q (w 0x4c426e447988f2 0x2b461c88628959f 0x1c8a569c21f0ab9 0x138c3154ad589d2) (w 0x2b6602b814a95af 0x14f24b0c19d12c1 0x7b40164adb8a2e 0x4e40db4add81de))) (q (q (w 0x81c13f4adf826a 0x106c3f34ae1841a 0x3b40bf4ae3876a 0xd8c1198a2a95cb) (w 0x63c43a4ae786c2 0x1dfc22e877490eb 0x2bae029806495d3 0x1dd2576c0c5020d)) (q (w 0x17dc1e04aef80fa 0xdbc0cb83a495e3 0xfac1f7810695e7 0x14a428e41078aa6) (w 0xfbe12d86b687d7 0x7c228ec0530e31 0x17c449d46b78056 0x1c5e00787168e33)))) (q (q (q (w 0x2a1a49dc0e71259 0xf9c0574a87839e 0xf9e0da8a3c815f 0x29a2201c3ab0805) (w 0xefc4be4a3d8362 0x1606291858092fb 0x1bfa27dc4fb11ed 0x6bc51b46ff8a4a)) (q (w 0x1d3e291874e91ef 0x289a51bc5e51539 0x6744aa4a27839e 0x166e12a859a92ab) (w 0x29a631b86470101 0x2a7602b84d70835 0x50600280070281 0x14e257ac4e309b9))) (q (q (w 0x144bc4af78a2e 0x2be620783de92f3 0x1b5a50cc02b1431 0x1c1257dc7af08be) (w 0x167257ec6bd08be 0xc740bf4aff876a 0x2c0e0ea827e9603 0x29362288a4d08a9)) (q (w 0x2c16295852d0b71 0x2172583c3c90f5d 0x2bfc2a94b0983ce 0x2c2e090806895ff) (w 0x21a4586cae307a5 0x2c4602c8632961f 0x9f24f0c9e108a1 0x171429b4b1380aa))))))))) (q (q (q (q (q (q (q (q (w 0x2c5e0748178962b 0x15b42b580590475 0x2c661e389148477 0x2c6e07680ef1465) (w 0x59258ec40f1119 0x295c2cf4b1f818a 0x3c519459f8ada 0x7b4077831e9643)) (q (w 0x1420986329647 0x2c9e1fc8560964b 0x192594c5b50ad5 0x2c41b04437886e) (w 0x2c40f7831e9657 0x17e44f64b2d800e 0x178c3e545f98b2a 0x178c53549ed8f8e))) (q (q (w 0x24006800f105e 0x3c0de49ed93da 0x2cbe2948009001a 0x6da598c2c90e2d) (w 0x178c3e94b33801e 0x13b43dc4b358faa 0x195c3394b378e22 0x19ce45784548caf)) (q (w 0x50a457c8850e59 0x2ce650d836300ae 0x29fe09e8a7f06c1 0x2cee086810b0c7d) (w 0x23a259ec13109bd 0x19340704b3f8706 0x17fc457464d8c6a 0x2d06151827c915f)))) (q (q (q (w 0xd9c1b1838b1661 0xe1c164835c9687 0x16e02d8150968b 0x1a0a0a8c2d506bd) (w 0x2acc34c4b479402 0x2ab60e68aac9693 0xfec53d80410bf5 0x2d160968b448083)) (q (w 0xe5a5a5c2d306bd 0x96c53d4b4d8592 0x96c2b64b4f8082 0x2bfc53e4b518b3e) (w 0x2bd623f8af495ff 0x21645a9c5410a71 0x2d5e1e4872096ab 0x181223dc3c908f5))) (q (q (w 0xafc18845818b02 0x2d6e1c4836096b3 0x3c00680090d69 0x8a450d4b5d8f7e) (w 0x3c00481b896bf 0x34004874096c3 0x1dd25b1c7a7001e 0x43c3834b6583be)) (q (w 0x2da623b83c096cf 0x1eb25b3c11d16cd 0x87c3be4b6b80de 0x13ac3a24b6d8ee6) (w 0x8fc13e4b6f8d5e 0x47437c4b71800a 0x33c3714b738226 0x340084b7581ba))))) (q (q (q (q (w 0x29ae0078a6a96ef 0x2de62b983f30abd 0x11225bdc4750b7d 0x2dfe1e48b7d80fa) (w 0xe925c0c0dd0625 0xaf418a4b838516 0x7dc17581be970b 0x1ac0b942eb8a4e)) (q (w 0x24c10582aa970f 0x96c04b4b89812e 0x138c0b04b8b84c2 0x2e3e0358170971b) (w 0x1a025c8c24b0c31 0xdf44b74b9389de 0x2e56092817a92df 0x157a2bfc4610afd))) (q (q (w 0x13cc3a74b97842a 0x2e6e02282269733 0x2e7627984ef0d05 0x9ca5cfc4150ae1) (w 0x2e4a5cdc26f1736 0x15243414b9389e6 0xcb419286408a93 0x2e8e09289ca9743)) (q (w 0x2e962d686030c31 0x16b25d3c05d02b5 0x1972308c6070c22 0x11fc2e4465d8242) (w 0x2eae24c88ba9753 0x9f251fc215147d 0x8545254bad846e 0x2ebe0f6827e9497)))) (q (q (q (w 0x2ec63208b9d0a1d 0x2625d9c7711272 0x28fc26f4bb5834e 0x10442284a3f86ce) (w 0x2ee608c8630976f 0xe8a2c1c6550b05 0xe41e04655831e 0x155e2ab84d29777)) (q (w 0x2d1a5dec0d90c61 0x269c41d4b4788c2 0x2f0610a827c977f 0x14421f3c54b07cd) (w 0xa2c4cd454b89d6 0x217c21a83c09787 0x75c1874bc58b7a 0x4545dc4bc7865a))) (q (q (w 0x2ef60698bbc9773 0x18f25e4c21f0699 0x13525e5c07700e2 0x17c43144bcd808e) (w 0x2f462c485bc979f 0xf7a5e2c4ad1789 0x11e25e9c57100aa 0x29c504447788ee)) (q (w 0x110a23cc351069a 0x1a0c20283c508b6 0x17c04b46898d12 0xbfc17d86269413) (w 0x2f5e28b85ce97ab 0xe8a5ecc1e704fd 0x26bc2c3447988f2 0x10843568586935f)))))) (q (q (q (q (q (w 0x2f6e56985610c82 0x24c25eec07d1029 0xcec5764bdf9796 0x1c442f1871297c3) (w 0x2f96195870097c7 0x1dda5f3c4891115 0x227c1634be9928e 0x2fae1148a7c913f)) (q (w 0x246a5f6c289114d 0x194408f491b8466 0x18f4498411f8c6e 0x2fbe22b80948ca3) (w 0x227a5f8c27f005d 0x113a44fc1b3014e 0xa4c1d34bf38786 0x195e32b838497eb))) (q (q (w 0x13a430d4bf785ca 0x2fee1e4889a97f3 0x47a5fec3230c71 0x144a5ffc07300f2) (w 0x2bec2894c0195fa 0x300e2878c0109ee 0x237c365845d0da5 0x3016088816e91bf)) (q (w 0x13a4603c45f0f45 0x9f2604c50f0a26 0x30361148c0b8536 0x1b8a577caef0e35) (w 0x1e0a607c32b0672 0x34436d4be997d2 0x117c3664c1196ea 0x30560678a5a9827)))) (q (q (q (w 0x2d8260bc29f17b1 0x127c27c4b61801a 0x306e275850e9833 0x307615282a70e2d) (w 0x12f260fcc1b0e19 0x3086287816f0996 0x3002535c7c714d5 0x1b12600c50f09d6)) (q (w 0xe8c1448c238656 0xcac1d14c25874a 0x30a62a685be984f 0x19824f1c53f13c5) (w 0x15ba330c0590ace 0x13a43664c2b882a 0x2b543974c2d8dae 0x1c3c1c187d495ab))) (q (q (w 0x30c631886a6985f 0x1a0a619c6811261 0x1c6a27ac4f509e2 0xccc6194c35984e) (w 0x30de1c188989867 0x134c26780a90c61 0x30e603d8075087a 0x9c261dc3d703f1)) (q (w 0x2f443d443498692 0x2f443864c3d8f56 0x148c3024c3f8e1e 0xdb40df4c418a4e) (w 0x310e3408333066e 0x31162338867074a 0x2822623c0dd0eed 0x63c1d34a09854a))))) (q (q (q (q (w 0x312e20e84d29893 0x582626c4e70a22 0x1c0a14c4f80be 0x20146174143800a) (w 0x2cc45ad4c518746 0x3c5bb4c53801a 0x4743b94b778012 0xe4e1c98c4e98ab)) (q (w 0x13f4627c0c702b9 0x315e06280fe89fb 0x1a3e33d868f08d5 0x5ba62cc18f1841) (w 0x1e743284c5b81aa 0x277a328c28b0f82 0xdbc35e49df867a 0x317e14588a698bb))) (q (q (w 0x1dc5e5885518b5 0xa9c2a68b7a98c3 0x318e17089308a9b 0x40c07f83ed1359) (w 0x65c0cf86bc98cb 0x31a62758a7298cf 0x1432635c0e50d31 0x123c2684c6d88b6)) (q (w 0xcac305448f89a6 0x2416244890498df 0x18f2638c3c90a79 0xe1c53c4c73808a) (w 0x15d43d54c758716 0x67c1d24c778f52 0x31ee195877498f3 0x1aba63ec32b1295)))) (q (q (q (w 0x31fe0068009001e 0x5d2640c1750fb5 0x140c3154c838246 0x2400786a0990b) (w 0x1e5c3fb4c87801a 0x1fda644c7b10e86 0x1fde3a887c10f3a 0x322e3e884e90f69)) (q (w 0x784646c4830cf1 0x12ec1fe83f708b6 0x2dfc22389d115b6 0x313434143f78792) (w 0x1dc0b5816d0c7e 0x2943264c8f80e2 0x12fa326c4bf0976 0x17ba58cc4bd1632))) (q (q (w 0x1ac43418c918a8a 0x143c630863f09ca 0x2c640b580d5128e 0x312a0b5c07700e2) (w 0x139c287850d02d2 0x87c24b416982d6 0x125e275891882d7 0x46c48cc3ff09a9)) (q (w 0x312e1278b609633 0x125c3814c61841a 0x26ac3d444978f1e 0x325608781709927) (w 0x325e0c2818d0d79 0x32663c8821f0f99 0x65664b81950d7d 0x16ba64bc1851241))))))) (q (q (q (q (q (q (w 0x6743794c9b8ae6 0x63c0ce86da993b 0x316662c87b6993f 0x1d12610c0cf1841) (w 0x3286007800d0012 0x1eda643c7c3190d 0x3282651c79117ba 0x1b3c5bb4ca18f66)) (q (w 0x1bdc60a872e96ef 0x1c1427b87ae982b 0x143c2748afa994b 0x30543d74ca78a26) (w 0x25ee4bd816e982b 0x2642654c40f13e1 0x175a4c8c51308ae 0x162411d45d78946))) (q (q (w 0xd844be86429957 0x190e0988503159e 0x329c6168c090f75 0x117c36a497d8a1e) (w 0x240c3e94c098f5a 0x11746524cad8faa 0x1fca657c50f0a26 0x87c3e84cb197c6)) (q (w 0x27b43f94cb38f2a 0x32d61648c8713db 0x2a863698aa10fe5 0x2cce00680091665) (w 0x1eaa361c6c307f5 0xbe416f4cb794b6 0x2a3e54787889973 0x175a65dc60f0b55)))) (q (q (q (w 0x143c3f9846108ca 0xa322ebc5410a26 0xac0f7428d8a82 0x1f3459a8a54997b) (w 0x15d454f4cbf8fa6 0x330647b826e953f 0x297a157c517055d 0x306c3db4a5f995e)) (q (w 0x1c2c63f4cc38e1e 0x102c4c1899898ff 0x13dc57e440b8776 0x114c46f498395f6) (w 0x10cc5c54afb88ae 0x1a22cbc5990b2e 0x22a43504599826a 0x2dae5b586d49717))) (q (q (w 0x10da54ec42b1539 0x6bc175426184c2 0x10de1838c1085d7 0x1972556c2fb1559) (w 0x68c5294c118342 0x2ce0598b2a998b 0x17e242ecb0510b9 0x4cc57245f9839a)) (q (w 0x2cae05b8b2c95cb 0x160a4c6c5251319 0x62c5c345838a4a 0x26be29289ae965b) (w 0x190a43dc1b310f5 0x2c145e24643871e 0x2f160c28c04970f 0x6e2205c69d0815))))) (q (q (q (q (w 0x1fca602c0ef01da 0x2a82663c7ab1536 0xeec4df4aa188d2 0x129e437849b094e) (w 0x26fe1d485a30f3d 0x1eda664c1bb06cd 0x9545b04ccb9572 0x2dbc539869e84ab)) (q (w 0x333609b8109108a 0x14241da843111e9 0x74431586270966 0x18a44ee8af08863) (w 0xc7a284c1d11076 0x93c11e4ccf83aa 0x1b3414687b699a3 0x120c15c874e851b))) (q (q (w 0x17242e5857b0afa 0x334e2f1851715a6 0x2b3a2e3c5c70ac1 0x15d455c4cd588fe) (w 0x28360018a0c99af 0x33663e88b0715b5 0x2f8a57fcaff10b9 0x2f8e30e861909ee)) (q (w 0x32b266dccd90fad 0x250c3814cdd9152 0x2d543954cdf8f2a 0x30b62348c2c96ab) (w 0x1cba670c53104dd 0x1c4e3ca8713192a 0x1d3a671c7f30e55 0x7544464ce58bce)))) (q (q (q (w 0x33a61148b6099cf 0x1e4a550caa10a25 0x33ae3ca8791131e 0x143a676c3391009) (w 0xce436f4cef951a 0x81610281ee99e3 0x297e096892514bd 0x1a2679c28b04dd)) (q (w 0x4946664cf58266 0x4dc0ce86de999b 0x33d464f818102f6 0x1bd267ac181193e) (w 0x33de37986f7131e 0x33da12fc25f1435 0x1b9267bccdd0672 0x17fc67b4cf9833a))) (q (q (w 0x2e2e6788b8a99ef 0x114a678c1a300d1 0x96c4304b0d961a 0x104c13e856f08a2) (w 0x2124350456f846e 0x604370484995ca 0x1a7c4c7882e8dc3 0x1cb44c7872e90c3)) (q (w 0x33ee02c845095cb 0xda46638a5f06c6 0x144c5c18a5d08ae 0x33f60d2884094bf) (w 0xda418f8a4b1695 0xa2c66e8b830642 0x218407282d3005e 0x292e0178cf714be)))))) (q (q (q (q (q (w 0x4b458b88af19c5 0x22bc3f94a5f9962 0x63c52f88611082 0x33dc5258181032e) (w 0x25bc49883a4915f 0x292e2878b9d1726 0x1c3c3958125162d 0x60452fc197031e)) (q (w 0xccc30285451496 0x1f5459a8cad066e 0x22bc3a8879d0f82 0xd72457ccf7005e) (w 0x32d41aec3a506d2 0x24944618c0d0506 0x297422b8cc710b6 0x2a8611985131542))) (q (q (w 0x214a520c8a11481 0xc7c0ea84530786 0x29741908457198e 0x3941698cdd0a26) (w 0x33dc4578aa110c2 0x63c3708ae490a7 0x214e67b885310c3 0x1c3c3db8cd50b91)) (q (w 0x250c4a3851709c6 0x2902550c7cd0a1e 0x97c3504a418466 0x290411a856d0b3e) (w 0x63c370872a84bf 0x1f4c12f8aa11483 0x22bc42987d5166a 0x97e2ff889d19ee)))) (q (q (q (w 0xd443958109162d 0xe92429c181031e 0x1a0c0df8a0106da 0x1f843f984a30d02) (w 0x119462085410fbe 0x143c19b833308c2 0x33ac4308cdd0a26 0xe92430ccf704be)) (q (w 0x1d3c125824710a6 0x13cc27786050c32 0x1d4466e88990666 0xdc43e98b350f3a) (w 0x97c67588610faa 0x3314350425f99ee 0x97e2ff825e90a7 0x21861b1838d18a5))) (q (q (w 0x2186430822f18a5 0x6ec49b822f0081 0xd8416982c905aa 0x18b2457c38f06c6) (w 0x138c1b48abb0ae6 0x1fcc28783a50bc2 0x2a8612f802f0516 0x67464f8b950db1)) (q (w 0x2b965508181032e 0x2d2e36a80fb0d99 0x314e39680fb0e45 0x8e411782c90081) (w 0xd9a117c36306c2 0x32c607281b91456 0xd8c1b082d30371 0x2c5c45786f8996b))))) (q (q (q (q (w 0x65c0c08ae504be 0x1be2457caa1031e 0x31aa572c137025a 0x4943574c6b81d2) (w 0x4a434c4cc78266 0x22bc5728cc70df2 0x22be5508197031e 0x1641b18369136d)) (q (w 0x1f4c07d87b7119a 0x26de19c800b0bfe 0x5bc3e984cd11ad 0x1f3410a82d5106a) (w 0xe3c49b836306c2 0x2b963db8bc50e1e 0x1a0a4dbc0c9136d 0x18fc27384e50a8a))) (q (q (w 0x32c06688350c16 0x1e743a887b715ca 0x33619c803f0f82 0x16426f84e31069) (w 0xd8c1b4865495cb 0x5fc39580cd15ca 0x97c3798339136e 0x104465b40cd915e)) (q (w 0x17fc3958c59119a 0x2c01780c901d2 0x8bc1b48c78936f 0x22bc0ba8c810da6) (w 0x8ba572c5ff04be 0xfda117ccc3071e 0x1f343d583f780fa 0x1d4446684150822)))) (q (q (q (w 0x1f4c00587c10f3a 0x17fc572872b045e 0x97c01780cd136e 0x23ac1d240cd915e) (w 0x23ac5f78512845f 0x330c47e8065074a 0x39418f893f040a 0x2d844aa86f3067a)) (q (w 0x2d6c1b4838f071a 0xb4c65a830306ce 0x97c01780cd0d42 0x330a066c8af0f86) (w 0x330a102c12d027e 0x1a8447ec13d0252 0x33645780cd040a 0x3340c08a5f1939))) (q (q (w 0x26b41c940cd915e 0x22be0498b890072 0x11bc4d68c4f0781 0x22be02e88af08e6) (w 0x1c844dbc45d0ff5 0x21d437c8727115e 0x65c0c7817b193e 0x2a840c0802f0516)) (q (w 0x69c07f48af84be 0x272c0084a5f8186 0x3a008c6990d5e 0xe4c0af8ae58722) (w 0xdc01c8bc5935a 0x1be40728a5f0186 0x1a464f88750e4e 0x60430583210022)))))))) (q (q (q (q (q (q (q (w 0x31ac0bc40118a82 0x425f7c6df0d32 0x2a840cb819f031e 0x18b2008c25f115e) (w 0x2e2412b8039135a 0x115c2b980970126 0x1b62316c7fb1572 0x2572457c12301d2)) (q (w 0x115c22e872117e6 0x22be02b88af0ff6 0x1c9c67185e10c59 0x5f464f8875028a) (w 0x604017828b115e 0x2a840ce818f032e 0x44027825f019a 0x5f409786f88c5b))) (q (q (w 0xbc14588af0c5a 0x6740c781970302 0x1b7a316c0111542 0x5f2457c0b118d6) (w 0x63c0ce88af0302 0x13442508402915f 0x4ac391440389a6 0x87c20186990df2)) (q (w 0x11842328351043a 0x1fec1cd850b08ba 0x1c743928ce31152 0xa2c084862d115e) (w 0x2a840c78197005e 0x3112008c0cd0022 0x139466286d311d6 0x144c2878423100e)))) (q (q (q (w 0x1edc3e0879d0ea2 0x5fc06484bc8807 0x138c26e847f0c5b 0x1e44017850f0806) (w 0xdb43288cc09543 0x5ac1a882e50146 0x1e743a887cd1932 0x19463c8811d0f82)) (q (w 0x19444fd84570fe1 0x205c4fdc7ab00ee 0xbc3db8ca30fda 0x11225c4c03f0f22) (w 0x158403e82750a6a 0x10443e68c990f56 0xd4229ac3f3082a 0x5c41b78af304d2))) (q (q (w 0x140c5328bf38e1e 0x1cac5c4853509be 0x97c3c8802f1542 0x27ea29ac011019a) (w 0x1cac0b781711946 0x1e4401787b70806 0x1caa201c109007e 0x100c09c812f17e6)) (q (w 0x14d40848791005e 0x219a201c0cd0022 0x1b4c37985358672 0x27ee0348cf10342) (w 0xf5c58a4aa19986 0x151428986050bde 0x1ccc26a84e5191e 0x19443588555118a))))) (q (q (q (q (w 0x1dc0388bcb189a 0x328c3f68817023a 0x1d443db8aa10e56 0x2743c887c10f3a) (w 0x23ac0d286f28ca3 0x1c3c1b78af312aa 0x235a462c06913f6 0x1eac47f87cd1932)) (q (w 0x1f4c25d8b7f0786 0x13741f9847f0932 0x143c22b84e309be 0x1944462872b0a26) (w 0x194635087910c1a 0x231609a8121100d 0x14dc47fc5c50975 0x15141eb86050bde))) (q (q (w 0x1ac4345846b0762 0x1dc0388bcb0c62 0x1cac0b8806b00fa 0x144c2878423118a) (w 0x42404e879d0ea2 0x183420186a10ca2 0x44066802f04be 0x1cac5858852819b)) (q (w 0x67c0c7870f0da6 0x440668181032e 0xe941268ab88023 0x128c3418a010c82) (w 0x22a43f983370666 0x31042a087df0fc2 0x144c287846108ca 0x100e11b8b9e819b)))) (q (q (q (w 0x194611a82d306cd 0x2d4429c93d1175 0xc7c190860a93f7 0x1be24fdc2d313f6) (w 0x2fba550c197031e 0x2a841c7891b031e 0x60467a86e101ea 0x5ec5d38aa09617)) (q (w 0xb7c17a82f70302 0x2e260c78c52962b 0x1c825aac18f16a9 0x2d545928b9f831e) (w 0xc7c0ea853b0792 0x2fce28184dc974f 0x32425e8b8908fe 0x2a8443a8b15174e))) (q (q (w 0x15040c0817b0bfe 0x2c2e58588a90642 0x2c560c7819d17dd 0x32d2585c1811616) (w 0xee45e24bef871e 0x297c08180370072 0x21d406188a90642 0x1a464f80e51542)) (q (w 0x4412f8b0b0302 0x4b45504b0b819a 0x1b625e2ccf50dc2 0x48c622c197033a) (w 0x17fc5c44c4f8dc2 0x31940b24c598192 0xb7c0e882f505ee 0x327c0058181174e)))))) (q (q (q (q (q (w 0xc8462c85ff1542 0x2a8409785411152 0x2e9e0278bc5189e 0x5f25c5c6e11715) (w 0x2e9c0c08b8b0162 0x2e2e12f80cd1616 0x4a45e2c18f0d31 0x16445724c599542)) (q (w 0x26b4257862916aa 0x17fc0ea83b90986 0xc7c08180370072 0x1fcc19085e114be) (w 0x21d464f81811152 0x2dc05880ad1542 0x2c2c5d38b8b178a 0x1eaa066c0cd04be))) (q (q (w 0xf2422b84af88a6 0x32425f85130786 0x53a2c8c0cd02fe 0xdbc579854b010e) (w 0x1bcc074892d0da6 0x1edc403836f12aa 0x48c09c87910e1e 0x143a043c109026e)) (q (w 0x164404386a1118a 0xa0c13f4087819a 0xda40f383a50273 0x53e119836310c2) (w 0x191c49c84670101 0x35431f86370d06 0xdb43a74081802e 0xce44aa890d0c16)))) (q (q (q (w 0xe9462183a68b23 0x321a323c08508ce 0xe4c04b80c5053e 0x1b4c02e81a702ba) (w 0x115c2c886f30c8e 0x143c28984e309ca 0x330c3e0879d0ea2 0x1edc08e8817189a)) (q (w 0x21863e1814f0f22 0x5c462c0a30c61 0x13c40b8834f107a 0x1c3c532836f192e) (w 0x1cac3e0879d0ea2 0xe4049490d8f22 0xce437981a715cb 0x127425183c10c12))) (q (q (w 0x24e4486814d09f2 0x14c20687ab11be 0x115c21184df0822 0x1e74287851309c6) (w 0x131c01f87c30f82 0x1f0c306814f10c2 0x32c418f440d8e56 0xc8419c81e70de6)) (q (w 0xe241c68655190e 0x97c65a82d306d2 0x334350872b0022 0xc8401b8a5e90c3) (w 0xda41c88655190e 0x30c0d3839302be 0x164432386f30da6 0x1fb440b84e50192))))) (q (q (q (q (w 0x1e743a887b7100e 0x144c21184e30f82 0xf2425743938a1e 0x137423f84bb0786) (w 0x144c27184570726 0x21843c886a10a1e 0x1cac008825f081a 0x81212fc0cd010e)) (q (w 0x2c7a102c25f019a 0xa6c1d2800d06d2 0x24c04b80370506 0x191c37986d3034e) (w 0x138c27284570b22 0x1e743a8850f0a26 0x313440b87c30f82 0x1cac3db81450f22))) (q (q (w 0x21f2027c04f0212 0xccc19b80a30486 0x2bcc32a834f06a2 0x13c097870f06de) (w 0x1e440b78171002e 0x1d44008803f040a 0x21c39587c10f3a 0x13e12f8109019a)) (q (w 0x135424485ff0fa5 0x1d441328081008e 0x31340b787c10f3a 0x144c27281710f6e) (w 0x21c39587b70a1e 0x334008825f0212 0x6fc00b8c728023 0xcdc1218171040b)))) (q (q (q (w 0x2bcc32a83510666 0x4ac387836f02de 0x27447e87910022 0x1e743a8804f0d42) (w 0x334043872b0f82 0x3272008c25f0212 0x4606680111482 0x1c14027c80d0b45)) (q (w 0x144c4d58457010f 0x1baa066c4eb0e22 0x3a648b817f01d2 0x3a212fc0c902fd) (w 0x143c066851308ae 0x3ec3b740e98bfe 0xf0c2d186f48727 0x115c43384530672))) (q (q (w 0x3241c985131696 0x3314529817f0342 0x14425a81628727 0xd8c1b082f90bf6) (w 0x329c271838f0c52 0x68458b40518a1e 0x5fc02c8a2882c7 0x17fc07486330726)) (q (w 0x3a466280510022 0x1eb21c9c0110bfe 0xa74650440d8792 0x8cc42d88c3168a) (w 0x12bc4338764895f 0xe4c37586cd0672 0x440748cc502c6 0x144c22b804e81d3))))))) (q (q (q (q (q (q (w 0x1c8c39689ab0e42 0x21a027c5ff01d2 0x115c37d871107ee 0x144c27589bf1882) (w 0x2d32043cc1f0a1e 0x22ac1b383630b1a 0x21c01740e98472 0x2a34385814e810f)) (q (w 0x3a4043850f09d6 0x173a043c5ff113a 0x18fc1c9c1b3036a 0x36c06a83c70d06) (w 0x12be24480fb0b46 0x85425ac5730abd 0x5c41b1862b099a 0x1d543e78169071e))) (q (q (w 0x31044a384af0fae 0x143c27384e509c6 0x164601f802f137e 0x12bc3eb87c7029d) (w 0x26fc62084e509ce 0x164401f850f128e 0x69c04b45918bfe 0x251c0288457182a)) (q (w 0xbc1d282830a26 0xa8413e405182ce 0xda4029800d00a2 0x2c942c68b450a5a) (w 0x15b449b88ab0ae2 0x4404385910472 0x1462ff889d009e 0xf4c31f83d509e9)))) (q (q (q (w 0x264422980db01aa 0x53c01783f70f46 0x143c28987bb08ae 0x3a438387b51286) (w 0x1e5c44e803f0022 0x1ee43d987430f62 0x21e028804f0bfe 0x1ac23583d51095)) (q (w 0x18fc08f869302e2 0x1e8c4c880db01aa 0x1e5c01f85a107ee 0x143c46e87430f62) (w 0x144c22b87b50a2e 0x151405582da81d3 0x178c30285cb0b92 0x53c3dd877109de))) (q (q (w 0x143c46e80e90eca 0xd0c18387b50a2e 0x3a63d987b10f2e 0xda43dd85e30c31) (w 0x15b449b88ab0ae6 0x21c0a680e90472 0x17fc44e80510f72 0x30da027c04f0022)) (q (w 0x1463dd8707151a 0x33ba043cb6f0a1d 0x21e04382d30606 0x173c1eb85e705b5) (w 0x12ec04e80e98b92 0x20bc08fc5170912 0x13942738c8b0fae 0x144c4a389bf1882))))) (q (q (q (q (w 0xfde183814f8a1e 0xfda2c8c48917ad 0x13c1a1808717de 0xe9461983a2810f) (w 0x122425d836907ae 0x139c3eb8759196a 0x251c4df8c4109ca 0xfde017850f0a26)) (q (w 0x115c1d28283187d 0xda4287851309d6 0x15541fb8bef196a 0x13c00885a1010e) (w 0x194411a8cc8810f 0x114c19088e687ef 0x1c141d182a103ce 0x26ac1b48c7f08ae))) (q (q (w 0x1c4465a8b5b0a26 0x143c5b784eb05a6 0xc1c1a1814f150e 0x21c027801107ee) (w 0x13c1fb814f17de 0x21e04383070686 0x28dc1d382490745 0x182427387d70f42)) (q (w 0x17ee28789470c16 0x292a043c5ff010d 0x1dc430283370a8a 0x23d242dc5e31206) (w 0xc0c2c4899f076e 0x138c22b885b0f76 0x443b2850f0a26 0x1ecc3a187b10f2e)))) (q (q (q (w 0x1ee4027874505a6 0x151416d4765810e 0x1dc427786050b96 0x39418f42db8bc6) (w 0x3c37581e7067a 0x1eec5438b5b122e 0x144c46e845705b6 0x1e5c1a183070a1e)) (q (w 0xb4c04e87b30f62 0x1d941fb87b50a2e 0x13c3a280110f72 0x1ba2027c5ff010e) (w 0x12bc382872102c6 0x168c1e184531356 0x5a440a4087807e 0x1c4437a81630e5a))) (q (q (w 0x245c04387930eaa 0x139c27584e5137e 0x143c620851308ae 0x21e008804f005e) (w 0x5a64d584af0e41 0x26bc12684cd06a1 0xcdc28b8ad30ac2 0x17ec64587590666)) (q (w 0x251c3ca8cb30fae 0x245216dc50f09ce 0x12f43aa83cf07ae 0x5a21e7c0fb097e) (w 0x1ca43968adb101a 0x20440a44cd807e 0x139425787930eaa 0xa023b2c50f09ce)))))) (q (q (q (q (q (w 0x13340b481d519f6 0x99401f87650e5a 0x115c28784e709ca 0x31041e780c902fe) (w 0x143c28984e7137e 0xcdc5fa44cd807e 0x21c02784cc90c3 0x2d045928ca6899b)) (q (w 0x21c26682371156 0x1ce2043c011113a 0x13360d881b306a6 0x2092043c5ff010d) (w 0x138c22b88b71222 0x2f62473c50f0a26 0x3a42d148fd8542 0x139427380e98912))) (q (q (w 0x1e2c183850f0a26 0x1e3c28b809d0f0a 0x382486c7930e76 0x20f43258911922e) (w 0x3ec2d1801f07ae 0x24de4df84571882 0x1c4448b81630de9 0x28de3f68c529453)) (q (w 0x324c0b48b190e41 0x1eb2520c4891356 0x2c2e520872d17ba 0xf0c04e84530e81) (w 0x115c2d189ab126e 0x115c18381671452 0x2c5e3198b0a9453 0x24344ee841b1452)))) (q (q (q (w 0x168416d8c41010e 0x13ac27284e30022 0x26fc289850f09ce 0x2c5a514c04f005e) (w 0x17fc5144b17937e 0xf0c2298b069453 0x251c22b87d70b46 0x9442fc4b1f8a26)) (q (w 0x2fe25a2ccab1156 0x2c7a5a5c5e306e2 0x28a4027889d168a 0x2c1a514c5ff0022) (w 0x115c3eb85a3161a 0x3a25a6c513128e 0x47c3c740e98a2e 0x1d0208fc73b0f26))) (q (q (w 0x1a7c4d585a3101a 0x24425aac51308ae 0x290404e830702ce 0x3ec2d1801f1882) (w 0xf5c41e864b08a6 0x310422b85a30786 0x191c5a086d48c97 0x1bd40b1872d102a)) (q (w 0x192c3aa8711122e 0x31044df811f16aa 0x139427584e708ae 0x2a1c11f850f0a26) (w 0x28a40088307169a 0x20ba043c04f010e 0x191e39d869f1696 0x267441c88fd001d))))) (q (q (q (q (w 0x21c4738b1e8c97 0x11b42ed40878022 0x17fc043446d8776 0xbe417a862e810f) (w 0xf243d142f585be 0x14fc5288537089a 0x15741f985730b6e 0x115c10f851711ae)) (q (w 0x1eec47385130f6a 0x1d0c3d8879710b6 0x1d3a488c7b90f12 0x1dc430286190496) (w 0x13bc2f183711336 0x28a6289850f0846 0x14e4233868105d5 0x2d043a786cd0c16))) (q (q (w 0x120c2ae82150436 0xbd42e785cb0ae6 0x1d0c3d887970566 0xbae3dc85170f12) (w 0x3244de89910f45 0xf2422987a285eb 0x754520cadb0786 0xcec17582f5063e)) (q (w 0x32843da86eb05c2 0x1eec54388e7122e 0x138c21184571452 0x1d0c3cb850f0a26) (w 0xbc47e87b90f12 0x9ea175c0111222 0x1e8a17ac2a103ce 0x2b6c20d83c908a2)))) (q (q (q (w 0xcec18f81d513ba 0x39417a800f0596 0x245c11f87b50dd6 0x115c3dd8a8711ce) (w 0x143c2898a2909c6 0x1e243d987430f2e 0xbc175800b0f72 0x13c04380111222)) (q (w 0x292c33f8c3a809f 0x13bc3b882871262 0x21e289850f1336 0x1814569839919c1) (w 0x18ac2f085730c12 0xb2e10f83690c52 0x13a33fc3d70a75 0x944655404f8bfe))) (q (q (w 0x2c46642519156 0x1d7465a48fd80b2 0x2c7e20a88cc8ebb 0x2eca328c65107ee) (w 0x178c54d879f0eaa 0x1e7c3aa8a4a9537 0x2a6c30285cd07b6 0xa1c1428c410a26)) (q (w 0x292e1d18333074a 0x292c5a5cb070975 0xd8c1b383690566 0x20ba525c41100b2) (w 0x6b433b869f10b6 0x310423f87571496 0x143c27184dd09be 0x1d2413e4a4b805e)))))))))) (q (w 0x233600588cd00b2 0x26d630289b50c31 0x1a7c2af82d311d9 0x26d42f1860f0f9e) (w 0x144c1d284570506 0x4426f83f30a1e 0x24f4027875d06d2 0x11db)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,16107626630),(23,1425454),(29,7674741838960152158348),(32,76473487395749536770457772),(38,8965964399367460831366),(39,981885334416572448),(40,1135026963334717530),(45,44531004028663239178086170507574640650),(52,824246703410593939),(64,1115151608261791676274649434722275392347037706),(67,2535583481011882071265094651887648),(68,7583760416),(87,14564319433),(89,103366643605651),(102,1089956877972496416),(116,156547669236541607285700316199814468911122),(120,100065759912075),(125,7718264854),(131,8597011493049802629268),(143,22107821705011147610934301792772706066081679622198),(156,11745411121),(160,837756402579759239),(161,981871590655615111),(162,981886983952629915),(163,125903880405126),(167,41875590789770763635344380302029406240),(168,1094478076094898346),(177,824246153520562329),(180,4178567602164965360109083251195914),(181,3948013091778883608607),(186,716157013416132753),(201,32438814482449),(202,86871888756769),(214,80273610948643),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(233,194621209395299),(242,10846928735012546469894),(247,95668787273862),(248,100066833784966),(252,1522279352254496838),(258,16616688715104353277841031299877453839),(274,10994520702001000833034),(275,10994736881380184383498),(279,1080943079433035808),(285,8707921672960638042284),(286,1053937981860438154),(287,1053944578930204810),(296,76473450479738993235148974),(298,1067478468093370536),(303,10671570967),(304,130302598029450),(326,1080983767000760367),(342,131953275027600),(343,9335043413621913575531),(346,562982392705753130),(353,11289668611578937106450),(354,282280554095039643588122443794),(355,11289920815357093109778),(357,9335043352043020836911),(364,1094478076094660755),(365,5111766453829439136490812034375712),(366,1089971177462849682),(367,1089973376486105234),(373,599228872334306084766301765664),(378,1085468127255675049),(385,76473192009122789901680778),(420,2250768515762013560846),(430,6899884017769867771936),(442,63229167231018),(444,68726725247035),(457,7718191139),(473,1139544311085883549),(476,1876185),(485,5302206471),(487,73143701845371908392140810),(494,51132592922694),(495,1026941125456904346),(499,279806186833950364108616450054),(501,1859767),(503,130307833077937),(506,247615513981987629636415406086),(507,71031291808897980798419078),(509,9335151511563211866284),(512,12175256455500821782538),(513,1058470171944280203),(514,12175328519691929477130),(516,129206509478033),(517,9298249013467222335693),(518,133054732320839),(536,76473450484238194748858524),(539,86871619592215),(541,986391685037965469),(547,5369356302),(566,9335137994165448188104),(571,1085492868750647441),(572,2312442300960211757623673771851808),(573,34457706651296553664790562),(583,2332724720236450689190755142156294),(584,12470512453668838203410),(587,70729023338862801624449055),(595,73148646149313139567640714),(599,284756435538813594525875036170),(602,130299309146154),(603,10671570977),(610,720663362091008147),(614,12482535450),(620,1139544312226742453),(634,15052993575241854238749),(636,2515266406971510306941989988876316),(637,9335147000265996673211),(638,66196547657538609962229900),(640,1026942225773822109),(644,76473487400244890865991861),(652,9335115471769533120691),(653,1917155),(654,111611974123661),(666,25840670941201),(673,1712160),(676,123314603037785776271753282),(677,50033148035101),(678,1085481323140030609),(679,16108036296),(680,16108036264),(681,15638003880),(683,4021872143812453031962),(689,671823),(690,8929066404872709161106),(692,8670992143371883397274),(695,9298240006266692165771),(703,68727060889677),(704,309520072839568992172507562018),(705,277331515939561726010775109666),(706,2515298597341909615994951604699202),(707,13429788193594314162220),(710,1085496717980573866),(712,63229099991090),(715,9298240007368015610001),(716,986388934446801043),(717,1080994218401956011),(718,1135037413930401964),(719,9298240006267967209642),(721,7718264902),(739,4243233067748024541226),(747,4575306002766607433760),(749,9335137994165783757000),(759,1675407238754009172),(764,1139543762806472877),(765,1135040153111691296),(766,16443482301),(776,4612194982363979513904),(784,1094477526070542490),(790,10671571026),(792,14351864145614343323654),(793,13893189766),(794,14499438098204019736582),(795,14647012050793696149510),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,1139543761330069661),(803,76171255697603117731332187),(804,3318031),(805,626470506329994807685303074963),(806,173331554768378378709507325958),(808,599234011486542590547351257222),(809,14499591230488700059682),(810,4026990623),(811,2515266397298923014271456770277404),(812,14499591248083033849922),(813,3187043),(814,720663362091032723),(816,130305953980587),(817,3186987),(819,3350827),(821,3186995),(824,3350835),(825,932356185352691847),(827,80273610948675),(828,2028448957264014187361744988487686),(829,14647165200672710262850),(830,3285329),(831,57180041060390),(832,14942313105852063088706),(833,15052993570294320398402),(834,1103511116020621519),(836,8275485591804676316233558735208458),(839,2271877489007275099306782794203152),(840,80273610948709),(842,3187027),(844,711649014735487006),(846,1085496717980950733),(847,1089951383434608754),(848,1080944184179867760),(849,76473450488742895968469198),(855,702641815480746012),(858,1053922586415644778),(859,109413622153383),(860,58829979648079),(864,76171219020332837100937416),(865,9335151511563211866289),(879,684627416971264024),(880,100615985504289),(894,76171219020332837100945608),(895,309520375071023889232731373602),(905,76169189536171569312956430),(907,1026919683100868776),(908,1139544312226996437),(920,6973711533054328791094),(921,414381198463688735),(923,819735405792378934),(925,837749804301860922),(926,32439351377949),(928,927821796849270862),(930,981864992377716826),(932,11878760480),(933,360331405865246737),(935,31737402160198258094604322),(937,1053937981860438171),(939,1053958323832209555),(941,1135006073687965820),(942,6936818045462168944774),(943,1139543212648243401),(944,6715331001493094449206),(945,32438814507037),(946,329424237758836721862091639710007490174986),(947,14905460158896376586274),(948,1058448728716075162),(949,1067478470241165512),(950,94018647244934),(952,8389042208),(1004,13429788191944845393964),(1005,131953073455153),(1006,14315123789751940145186),(1007,852035),(1008,852003),(1009,125359158403281),(1010,13893189713),(1011,13893189833),(1012,30238717501466),(1013,95667176218704),(1014,409860003831472150),(1015,9298244509318241714379),(1016,655391),(1017,950385),(1018,1080950781651853342),(1019,594245071879327059109264850984),(1020,1058466873409683663),(1021,7583957040),(1022,1026937277300465809),(1023,129205167055014),(1024,2515288693821595256373964144181282),(1025,30239791374378),(1026,62126165450784),(1027,1080983767806247005),(1028,409860005374984223),(1029,1080949679992578107),(1030,13960339527),(1031,10738720915),(1032,8670739917045080899614),(1033,87971601784967),(1034,409860003831472142),(1035,50031738740750),(1036,481917598943272974),(1037,1318992),(1038,1094477525801844870),(1039,3691397158),(1040,68723436617776),(1041,68723436617760),(1042,1139543212648366288),(1043,7490080713748104462364),(1044,1139543212648317130),(1045,55314591967526261657600136),(1046,707150362641645626),(1047,1134987379708313724),(1048,6862904954082770862138),(1049,1139531116141191322),(1050,753689),(1051,7181475914),(1052,16980418780),(1053,1139536064883155144),(1054,14315123807345938333762),(1055,16980418748),(1056,842261101920067731),(1057,120409073901718),(1058,842260551895662682),(1059,1058448728581857446),(1060,72542449083407470905311344),(1061,114363102462091),(1062,138548934582331),(1063,68722698223645),(1064,1089973374874959933),(1065,986403779665616928),(1066,122407096840658888262115334),(1067,1053929181941620766),(1068,1089999763288121374),(1069,37783175064490364681601056),(1070,132506990280872),(1071,132505715417264),(1072,2751725585),(1073,131955691233424),(1074,481918149437284378),(1075,30789479956497),(1076,1053962173465280650),(1077,6494024117452704669832),(1078,76171219020309195453202601),(1079,8634062630277010899082),(1080,833263249520951440),(1081,1378133375638200343),(1082,10604380193),(1083,102816753819802),(1084,8633918497494601515146),(1085,2028404386284037923462673126735878),(1086,2028404384168011861222355525255174),(1087,2170465435547780508135207559380998),(1088,7718215736),(1089,481917598876090382),(1090,1134993975368638494),(1091,828762947891413043),(1092,114363102060679),(1093,68727194927154),(1094,1053944579131490442),(1095,100067303571607),(1096,13429788193594314203180),(1097,990912328639144095),(1098,72541378911013826571354142),(1099,1085492868750647503),(1100,68727195009084),(1101,53880767832111),(1102,1982691),(1103,282270278373146871828672757766),(1104,129207784136843),(1105,129207314800838),(1106,8892393606303452627088),(1107,3691380768),(1108,925752),(1109,1139543212648317098),(1110,9335043356444288893010),(1111,6752224488539861073953),(1112,129205167063215),(1113,139104597278781),(1114,139102985322528),(1115,1139544862318485724),(1116,9335079442422691348680),(1117,990912328639144083),(1118,139104060407989),(1119,139102986297517),(1120,12685009069),(1121,11745444009),(1122,117570471157442691138142214),(1123,1053944579131490459),(1124,517946946456313882),(1125,80273610948654),(1126,599229174602618452172377391136),(1127,30790016974879),(1128,134706416476306),(1129,132505044328583),(1130,120410483581133),(1131,63229099851818),(1132,139102986403949),(1133,130299309342794),(1134,58830449516621),(1135,131955220938833),(1136,745501),(1137,1089992070801252557),(1138,1135020363647705166),(1139,139104396075040),(1140,563012083009683516),(1141,131951059410991),(1142,40213893419385849152253015343550668832),(1143,563012083009585200),(1144,1026942225639637192),(1145,1080963428250878096),(1146,1085497267870892232),(1147,247607957051772773401360482314),(1148,1139540462861156384),(1149,7583563793),(1150,8929210522809631195275),(1151,64329148555334),(1152,7583948874),(1153,8389550136),(1154,68727195000906),(1155,5302206478),(1156,8634067138824709456076),(1157,68723235094557),(1158,4908922536243892542545543884652576),(1159,986391685037965471),(1160,599235824838373993800326832160),(1161,563012083009732682),(1162,247615513981974117185715519494),(1163,132505110052889),(1164,481935193410846731),(1165,846779546028187787),(1166,134702725243050),(1167,355801964828901393),(1168,265729972281516054),(1169,68725584248858),(1170,114363102093451),(1171,9298244509318241714380),(1172,1139539913509396685),(1173,1139539913509298381),(1174,87421443293329),(1175,120407261962397),(1176,14905419600110645796898),(1177,102815746965565),(1178,62129655578703),(1179,329433376505543888120740811896022370598930),(1180,5302198304),(1181,87421443252359),(1182,1810464),(1183,97318457368710),(1184,1712220),(1185,8388870173),(1186,851283146058317978),(1187,8389353504),(1188,102816485294234),(1189,819754099772031030),(1190,8707921672962785788108),(1191,7584104518),(1192,1728591),(1193,851278747542053002),(1194,491545),(1195,4698071065),(1196,87421510402081),(1197,4698071071),(1198,1237062),(1199,132506990485703),(1200,3691380761),(1201,1139531114798727325),(1202,68725584298016),(1203,132506990280809),(1204,9335151511563212128460),(1205,846779546229530781),(1206,123615100178953544371650570),(1207,15089999657227509891106),(1208,601701730873113600380110192774),(1209,11878727712),(1210,1085497266527469600),(1211,100065759117345),(1212,981886983818403975),(1213,990912316692488214),(1214,1135026966690398240),(1215,12683968544),(1216,1139544860908806301),(1217,9298086840444423741521),(1218,76171182131347190535807180),(1219,5503377433),(1220,12684034080),(1221,76473450479738995181469900),(1222,277331515939597768003812868140),(1223,8389550193),(1224,13891797014),(1225,100616052662407),(1226,10738720791),(1227,120960977551387),(1228,1089992070801293514),(1229,68723436552224),(1230,1139543212648267957),(1231,1139543762471190740),(1232,481935743771099215),(1233,1062978719844114637),(1234,901257829432717505183217172523),(1235,132506990485680),(1236,1058449279075868826),(1237,7718264911),(1238,1139536064882999453),(1239,307042983687456028022492430370),(1240,1777869),(1241,7583899680),(1242,8892267489015909744700),(1243,7583948848),(1244,63779392733275),(1245,15638003879),(1246,647190),(1247,16241090627),(1248,73148646153823889913397452),(1249,120409073909919),(1250,62128581632032),(1251,522480784196984851),(1252,132502896615594),(1253,87421711761553),(1254,87421510426771),(1255,68724845707293),(1256,63226616471571),(1257,1085496717980852429),(1258,8929070911221921120426),(1259,1089992070801293387),(1260,63779392806994),(1261,1139540462862180509),(1262,1139543762806735053),(1263,65288746528717261354746001),(1264,936862528054116378),(1265,132502963167313),(1266,100067303571590),(1267,120407261962379),(1268,120410079993883),(1269,6494033124652764766344),(1270,9298248983227028275313),(1271,76171255940846431783051471),(1272,8670987639222433071242),(1273,2271877479334687806636249575604240),(1274,1139544860908757171),(1275,123615100178953544371773454),(1276,129207314809039),(1277,66195588530434515827228704),(1278,481939041164943371),(1279,995415378108162204),(1280,15089945614031377539106),(1281,6577119273),(1282,30238717501454),(1283,120960977551507),(1284,8892267487368991449233),(1285,1094477525197996179),(1286,1338782651207984607975840436797446),(1287,98414009008210),(1288,1099006966033203378),(1289,6899902026121131114550),(1290,8670987648019868237962),(1291,76472675500278829288685715),(1292,128106460790951),(1293,103366643761299),(1294,1085497266528559277),(1295,9335079442422691332250),(1296,1085481323207401670),(1297,1103514961828012178),(1298,12212194965348715659298),(1299,132506990272685),(1300,4612203968672378929184),(1301,98416425255046),(1302,563013732276863021),(1303,16616688737389691836617105506075492358),(1304,8633913996643820191879),(1305,96217066455174),(1306,65289410746611903719719060),(1307,73148055578719975297515542),(1308,9335151499467107565724),(1309,517946396499173414),(1310,163425616307353245215308726278),(1311,66499000594979886581244002),(1312,8043717228088957550630),(1313,68727195107384),(1314,562982392168710161),(1315,1139531115805270173),(1316,133055739748498),(1317,5111766453829476034516648169881632),(1318,132505044336774),(1319,1053963823470960778),(1320,15637995654),(1321,87971601817739),(1322,63779392806962),(1323,129207784546474),(1324,927828394320977935),(1325,355810211233259542),(1326,7583948832),(1327,55616380669045303061651592),(1328,5503377439),(1329,7600896314770914394139),(1330,8855274911783164182555),(1331,68723436568618),(1332,1582191371073917348503010435743750),(1333,1089970077414260850),(1334,986376289995923603),(1335,792729751483662470),(1336,8412526042313250930856),(1337,63228093358106),(1338,71333560152741101678542877),(1339,102816149790893),(1340,810742502202261534),(1341,1139543762470928564),(1342,9298244509318241452204),(1343,986399381686542483),(1344,102816753819818),(1345,76473487157030168680571050),(1346,837765749569536138),(1347,139104395583661),(1348,1139539913509036205),(1349,102816082665626),(1350,138553096110173),(1351,981886983817895994),(1352,481935193277063238),(1353,1053944578930204827),(1354,4746529559774594979481672800354320),(1355,68725584314394),(1356,986391685037899935),(1357,5111766445363526994035723322327072),(1358,128657693171867),(1359,8929278042715557077101),(1360,10604478497),(1361,113261912055862),(1362,1139513522210095274),(1363,71032730812578761746538634),(1364,1058448728514551943),(1365,8633787863964255625246),(1366,1139542662825058485),(1367,96768768680071),(1368,56523923687580201645129758),(1369,96768768532615),(1370,9335115476167445512380),(1371,1085496717980590253),(1372,7584186416),(1373,7584186415),(1374,8892141388778314014750),(1375,65289410570967669760229521),(1376,481935193277063182),(1377,7490215850328657715346),(1378,32989040082969),(1379,8929278060857431310366),(1380,1139544862318485692),(1381,8043492043707663343646),(1382,481935743771074586),(1383,990912328639144093),(1384,1139544860908757149),(1385,486447590205251631),(1386,1135026963468754974),(1387,139104060145757),(1388,8043694749126906568850),(1389,63229099819046),(1390,7305734908138730094727),(1391,986380138286637190),(1392,15637799081),(1393,1053962173465305226),(1394,7674750846159474008204),(1395,6936818041062713122950),(1396,1080977172481056822),(1397,918845935957803149),(1398,65288783476248604570755208),(1399,7600878300365559554063),(1400,9335156008563756302517),(1401,3959816221),(1402,120406858768467),(1403,63229100097574),(1404,1058471271456170138),(1405,131954684067921),(1406,927827294809628700),(1407,9298244509314483323048),(1408,100616522424474),(1409,11812593703),(1410,16175112368),(1411,138552290541639),(1412,72846488521905530851418279),(1413,2698708707548469158322098339690625381469380640),(1414,8634058125577938878598),(1415,1053962173464789126),(1416,113810930229382),(1417,96768768565387),(1418,55314259899107488025329697),(1419,2698708706883855244612283416029164786623569952),(1420,481935193410887691),(1421,824254949747777674),(1422,66196326490280453752537226),(1423,73148683042790841626280075),(1424,68915413334124902462079110),(1425,6789226075725204021383),(1426,15772278923),(1427,481939042305957930),(1428,8892389113699277291697),(1429,6789226073525710971027),(1430,25840603807761),(1431,124806650757288),(1432,8412557571359201657000),(1433,1026919682631073959),(1434,1135040163111411824),(1435,8929206002164486258781),(1436,65893947393870761792094364),(1437,123615100178952994481725446),(1438,990912328102273181),(1439,563012083009683485),(1440,132502896590993),(1441,68915671624569631903293594),(1442,76473487400253688703828142),(1443,2292159898610926742703633380810786),(1444,53199193135121246081597470),(1445,138552290541650),(1447,76473487395749536770457777),(1448,9298240006267967250602),(1449,7584104486),(1450,8928881733096314724384),(1451,113260301443102),(1452,517946396499173398),(1453,1139513522210095258),(1454,1053941280395296874),(1455,846779546028318867),(1456,1026919682631098536),(1457,927840490828922958),(1458,927841584031326247),(1459,981870484633411611),(1460,8892357580805304287377),(1461,8929151952371149299727),(1462,8633913996085943459883),(1463,8043483057952845250653),(1464,8633913992795529773191),(1465,711654509138894875),(1466,100065758928919),(1467,810742502202146832),(1468,130305751867434),(1469,1085495067438088337),(1470,355825057190502431),(1471,43435675738143),(1472,30790016876575),(1473,62126433886240),(1474,265742617134940179),(1475,1085489020795486384),(1476,1089990967194558486),(1478,6936696433977169379421),(1479,211686776753045521),(1480,563013729122656301),(1481,14942425704639981224002),(1482,102815075917981),(1483,94015492808778),(1484,309516747555582689106666553378),(1485,90068884532268669761585190),(1486,15053106169082238533698),(1487,113260301500449),(1488,15089887043596923011106),(1489,102815008792721),(1490,4612194984562935668784),(1492,116006262300770),(1493,1094495670428459155),(1494,129204428857483),(1495,100617126535303),(1496,2535548810227415836540813604831264),(1498,7674638254519522304136),(1499,120410483581067),(1500,117570471193471488694116358),(1501,8412670172893012959369),(1502,117570471175457090184601610),(1503,76473450484243694521901232),(1504,11812593707),(1505,563012079788089376),(1506,711649014735487009),(1507,30239925592105),(1508,481918149437308975),(1509,122406174417886809864421391),(1510,409872647812407307),(1511,1139544311153205436),(1512,1139543212648169648),(1513,71032804635591001771688075),(1514,139104060121269),(1516,100617126535337),(1517,1382798666589732142444542366306068702817484834),(1519,2028404384168196360188290884845583),(1520,65288746582760457151651976),(1521,9298248970029734133820),(1522,100066027577372),(1523,68727195000882),(1524,1135026965079048224),(1525,623994626214584604382704558251),(1526,30239724142609),(1527,76471457997153916479946886),(1528,11812519982),(1529,1139531116342124698),(1531,2515266397298923009767857142906908),(1532,68727262109756),(1533,53881371811887),(1534,117269494108169190139822114),(1535,14955417426364607916704153666395979791),(1536,927827294809710624),(1537,1135020366265188384),(1538,824252750724522122),(1539,981897974504890385),(1540,1089984369185931345),(1541,96218878656657),(1542,102816082665617),(1543,12215058489),(1544,87421711753363),(1545,981863889644429391),(1547,100617059377297),(1548,2515266406971510302438390361505820),(1549,6107168797),(1550,8892357563211104788625),(1551,1053928081825947680),(1552,50029926801433),(1553,100065222270992),(1554,819734301045547040),(1555,4026982432),(1556,1085481872895901865),(1557,1062978719373934731),(1558,9298140877040802046033),(1559,1135039057962598461),(1560,13466420430076284846086),(1562,819741997626818590),(1564,7890085144293779429479474461425679),(1566,76472232863998246252265550),(1568,101),(1570,10470228001),(1571,981884780364947479),(1572,3758489631),(1573,1026919682966642856),(1574,50032946708506),(1575,824246153386221601),(1576,9298239962825848381472),(1578,6863008500583537827867),(1579,55617266144289887205113992),(1580,6899793937529910116385),(1581,17594266632211),(1582,702640710801121296),(1583,62126098341920),(1584,1049464069583937707),(1585,14905784418068741873698),(1587,10470162465),(1588,63228025741338),(1590,6174662729),(1591,852023),(1592,6577315878),(1594,6973711525362110013470),(1595,8855491110951476633678),(1597,113261912113209),(1598,819754099772031033),(1601,5866771764703841624203),(1602,1139540462795194525),(1603,1080962878159519856),(1604,539769061058762446553242501160),(1606,19109680885889549608608827686720192518),(1608,1675407238753845321),(1609,1053955570220744795),(1610,265729972281516046),(1612,8855491099955487432747),(1613,130299711848496),(1614,131951596797985),(1615,10604445729),(1616,981883686357368922),(1618,1135020366264770638),(1620,71032730817082911062605962),(1621,76473450479738993033724076),(1622,1135040163111370808),(1623,1135020366264934432),(1625,9298212957725321977899),(1626,6936818045460759527558),(1628,1103514962096447634),(1629,4612213001713177305168),(1630,109413085282471),(1631,9298249016216537399346),(1634,87421711687819),(1635,6899798441129537486876),(1637,1080983764584841264),(1638,73148055709361754329989254),(1639,828762948696719399),(1640,1053939631262097546),(1641,309519770386735135336115331106),(1643,68727060914224),(1644,9298212968720438812710),(1645,9298249012916123566118),(1647,1135009371148206112),(1650,289712729684287504548744232994),(1651,1053944579131260967),(1652,8412557569709665771688),(1654,62125561348121),(1655,138553096110112),(1657,62125561430054),(1660,102264782405665),(1661,114363102224523),(1662,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c28b84e3147d 0x20bc3eb87d10a1e 0x1d741b488cd11da 0xd8a476c04f1496) (w 0x2c7a47eccb511fa 0x216c34f4a3f8016 0x292e34881ad0cee 0x7bc103893f0b71)) (q (w 0x137c05a8567063e 0x186c19084e309ba 0xb4c1b385e30746 0x26d42078a9a83df) (w 0xa0c142828709be 0x144c1d284e308ae 0x292c0f787c50a1e 0x103c5a541ef805e))) (q (q (w 0x138c26e84df08fe 0x28fc0f78a4b8a1e 0x23b432888fd06d2 0x30f20f7c04f0022) (w 0xebc28b86410d12 0x1eb2328c5cf036a 0x18b4328872d16fe 0x104402c83670566)) (q (w 0x18b61f984c7007e 0x18b2328c1bb0605 0xa1423f849b093a 0xd8c1b483a50506) (w 0xccc19b865100b2 0x137c45a8c410eae 0x138c211845709ba 0xbc2d0850f0a26)))) (q (q (q (w 0x239c008804f03de 0x2efa316c1ef0022 0x1a2658286238c46 0x14fc10389fb0381) (w 0x115c14185bf14e2 0x23341c48513074a 0x1d7449e883906d2 0x13c0f7862d150e)) (q (w 0x6cc42d41c18022 0x235c3e841ef9116 0x21a316c1ef1966 0x18b43c987d70eaa) (w 0xfcc62084bb0752 0x138c26e84df08fe 0x70401784c70a1e 0x7bc3d64087809e))) (q (q (w 0x12ec58383a90792 0x137426f847f081e 0xbc28784e31882 0xe92043c04f010e) (w 0x2e744b786411722 0x11fc2e481b5075e 0x181462084dd07b6 0x240c2718333066e)) (q (w 0x7be2f1850f0a26 0x6fc0ea867f1725 0x157c10a821b04f6 0xcdc307860307e6) (w 0x1dc41d189b509be 0x144c14184e308ae 0x1f3c1b8899b0a1e 0x1e4c3e2879f0eaa))))) (q (q (q (q (w 0xcdc4d7460f83de 0x179c1a2821b0746 0x17242e785610ab6 0x137426f847f07e6) (w 0x144c28b84e30846 0x1f5c3ca87d10a1e 0x183e2d0860f0eb2 0x2d424a8bbb14bd)) (q (w 0x1054207869f1812 0x137426f86f50642 0x138c38889550746 0x1f1c28785131286) (w 0x1a740f7879306e2 0x183c525860f113a 0x4402781c1010e 0x70617c89f4810f))) (q (q (w 0xf2415784530f51 0x114c3d641ef8786 0xf0c1e481ef082b 0x115c26e847f0976) (w 0x239c287851309c6 0x17fc0278011010e 0x21e0968cee809f 0x7be3a28947105d)) (q (w 0x7bc307c12919dd 0x21e0278087009e 0x1e5c3dc885b0f75 0xbc26682db1882) (w 0x42400885a1010e 0x18cc6014087809e 0x15c02a812d1682 0x7be0088087009e)))) (q (q (q (w 0x53c3dc882d00a1 0x13c18381ef0686 0x18cc4a38cda80a3 0x15c005805105d6) (w 0x154043828103aa 0x191c3a24087809e 0x115c5868cda829f 0xc7c0ea8513128e)) (q (w 0x2c405b85fb0642 0x13c0288087029e 0x1eec5148788810f 0x21c3cb87430f72) (w 0x13dc44c405180a2 0x1a7c4178383010f 0x4c409e813f0d5e 0x32cc4a1870c83df))) (q (q (w 0x337c4268351043e 0x300c22b892485b7 0xb6c0178b410a26 0x17ee0848055025e) (w 0x20bc33b81ad1451 0x2f020d6c73b0d3e 0x21341d283510506 0x4ac16d802f19be)) (q (w 0x7bc08485fb035a 0x146027801100a2 0x1a7c4178489152d 0x2284084860f0e8a) (w 0x7be0278051113a 0x4f43578943105d 0x13c45081ef0262 0x13a0f7c051113a)))))) (q (q (q (q (q (w 0xb6e028889d1142 0x12bc2fdc4891799 0x251c27289bf0fae 0x1eec514882c8c1f) (w 0x5c430787970f72 0x108c620812115aa 0x13342878513151a 0x90c162460f8212)) (q (w 0xb6c307814e8c5b 0x1c4a0a7c04f03de 0xa643d0872f1796 0x6fc2c1866917c6) (w 0x90c17183370ca6 0xe941a783a30106 0x1fe4426898306a2 0x337c27184231882))) (q (q (w 0x1554266850f0a26 0x27405c81350256 0x22744508109035a 0x168402881ef029e) (w 0x1be2028c04f0022 0x13ac4df8711095e 0x10042b0414f89ca 0x18dc43f807d0d0e)) (q (w 0x13c406d80d50102 0x1c1c28b816f02e2 0x1d0c3dc87b50e46 0x144c211814f0f2e) (w 0xcdc199814f8a1e 0x143c2718c41116a 0x42401f8137025a 0x139458c84ae835b)))) (q (q (q (w 0x143c2448699189a 0x1a7c3488677199a 0x4240d686b50e8a 0x6e20d6c051009e) (w 0x440d688ab1142 0x6b6028889d009e 0x13ac38880e90e19 0x1ed2074c42309ca)) (q (w 0x407487b91482 0xccc18f814f03aa 0x310445a8321066e 0x143c28984e308ae) (w 0x604e8343060e 0x22ac1ac843114f5 0x4a4000889d0b12 0x6b405b80b10266))) (q (q (w 0x14402781090022 0x6dc190831e8003 0x32427188b50376 0x4fc34c816f0a1e) (w 0x424000813b027a 0xbaa000c051009e 0x3362878001019a 0x3340918b550e89)) (q (w 0x2c2c3b240cd809e 0x18cc0b4872d0f26 0xbac1e784e5137e 0x13c0a5803f15b2) (w 0x310428785130846 0x1c42066c001019a 0x244427584e5126e 0x301c36640e98846))))) (q (q (q (q (w 0x8fc5a08c010297 0x2c34074802f150e 0x59c287851308ae 0x14400883070242) (w 0x13c066809d0016 0x2c5c08f40e98002 0xeb424f841b09f2 0xf4c25d83b507aa)) (q (w 0x2c2a0a7c4230786 0x108c48684e5137e 0x3104017814f08a6 0x2c0a2814d0a1e) (w 0x115c02883070c1a 0x3a402780cd0a26 0x4401789110002 0x106c319414f8002))) (q (q (w 0x324c48c8168835b 0x1cc04041698912 0x5a439687ad102a 0x26fc08f8a37161a) (w 0x108c22b84cd09ca 0x47e620850f0a26 0x14f40b4c4b90b91 0xa0418281d50bc2)) (q (w 0x145c1c886eb0676 0x1ed4650891702de 0xbd408f87b90e46 0x53c1328a87047e) (w 0x424183851308ae 0x514056800b00a2 0x13c06680b701d2 0x192a066c0010022)))) (q (q (q (w 0x228451381b9127a 0x3342c488ab168a 0x44028889d009e 0xb2c1a840cd8002) (w 0x3a635a873b043e 0xe543408c630749 0xea41eb859506d2 0x127425d86250c52)) (q (w 0x136c4cc847f11a2 0x13340748057025e 0x144c21184e30212 0x28ca074cc410a1e) (w 0x26ec13f411f924a 0xda41d282830b7e 0x24241db84a90c52 0x3a4017811f1382))) (q (q (w 0x144c271845713ba 0x334008804f0a1e 0x16fa074c00100a2 0x2cac18f8207127e) (w 0x22d419080b1016e 0x5c40228080816f 0x1c7446b84f112f6 0x1e143c9878f0e06)) (q (w 0x144c21184e3099a 0xeb460c40818a1e 0xa0c25d83d50ec6 0x114c13e83c307a6) (w 0x994543823f0102 0x242462083f3016e 0x115c2118a0713ba 0x4ac287851309c6))))))) (q (q (q (q (q (q (w 0x3a400580b9026a 0x44306804f0212 0x402880cd098e 0x2de02b86328103) (w 0x2674315812b0729 0x15ac51384d70372 0x16244558b451142 0x14400080cd0102)) (q (w 0x17fc0278011113a 0x67c0ce86ba8003 0x32425b8b88809f 0x1ca4566872080a3) (w 0x2762040c72315aa 0xf941e940b98912 0x33623a84530126 0x1c8c39689ab0e41))) (q (q (w 0x17406680e9831e 0x5e40c088751542 0x40c0801100a2 0x1460008181162a) (w 0x33616987570179 0x28d208fc8850b91 0x11d422983d307c2 0x2a8407280c301d2)) (q (w 0x1440348c9f10ea 0x14600081810022 0x1a609b8197198d 0x1440008c4f115d) (w 0x2a840968c58828b 0xf940568100829f 0x114c5e283d307c2 0x3a40648475016e)))) (q (q (q (w 0x21d464f81811712 0x40088051028a 0x65c35740518bfe 0x166425b8c4f024e) (w 0x104422640ad8302 0xf0c1e4872108ea 0xe7c2e2860881d3 0x5c0f082730a7a)) (q (w 0x3a425f84bb0c9a 0x63c38a871f007e 0xc1c5e2818f0e5a 0x327c07a88750022) (w 0x402880ad005e 0xf0442f89de807f 0x63c3938c75157a 0x2f42058387092a))) (q (q (w 0xb4c0668bef196a 0x2c44e88750302 0x2a8464f80c301ca 0x90411d40cd815a) (w 0x13bc2798573131a 0x334c44c86190e52 0x1cbc30283710a8a 0x1c5438f85a1110a)) (q (w 0x1ca2074c71d005e 0x1cb42818b45055e 0x3340c7872d01d2 0x2a84008889d007e) (w 0x17fc0008051015a 0x4bc0958bc4807f 0x2b4550803f019b 0x2c9a01fc00100a2))))) (q (q (q (q (w 0x216408f40e98a2e 0x2f423f818f0e5a 0x3941fb82d317de 0x2a8464f8bc50186) (w 0x51623a880c823f 0x2da20f7c18f0e4d 0x21ac27e80970072 0x8ee1518b4100ba)) (q (w 0x7bc11d85ff023d 0x2b464f88751542 0x40c0803f00a2 0x11d4229411f8022) (w 0x18641238b988533 0x299c19984831132 0x182430285cd06e2 0x1c5438f88850e5e))) (q (q (w 0x39405e82b317e6 0x63c38e872d0186 0x7bc0c0823b178a 0xfc64f88751542) (w 0x144056811f0022 0xa64390411f8002 0x11fc25d83c30792 0x4443a818f023e)) (q (w 0x47e0008051015a 0x47c24c82d70179 0x8ec5e280e50186 0x327c01f81810022) (w 0x2b40f78aa110ea 0x2a84066800100a2 0x60008051015a 0x323201fc321199d)))) (q (q (q (w 0xc844c44051891a 0x235c1f98632815b 0x39610482b0819b 0x9fc140820919d1) (w 0xabe1198366823f 0x1fba165c2d30605 0x1bf216bc6c10a56 0xaa216dc9270a56)) (q (w 0x14b42db42eb846a 0x124c48443cf8a56 0x66437943bb8776 0x3c40bf43e18da6) (w 0x26412c806487cb 0x15d42af440b8126 0x83412782ea8863 0xbae2de856d0b6e))) (q (q (w 0x223411f81c70d6d 0x4cc09b86a0889b 0x12be11989e4892b 0x1eea219c4330ad5) (w 0x12e63e887af159a 0x1c8c39089a10e51 0x13f608e84d0899b 0xb122ccc19f0da1)) (q (w 0x63c39142c58146 0x183e0c787288b8b 0x1bc2323c11309a5 0x117c288464b833a) (w 0x19a60ef82748c9b 0x19de15382a51941 0x19fe19681db0625 0x1eda348caab0e55)))))) (q (q (q (q (q (w 0x9fa34ec7a308ba 0x16244d346af8546 0x1b061da89fe8d6f 0x1bf6390845d0e55) (w 0xb2389c3330c71 0x65c387473b83aa 0x1d9660783a68e8b 0x1c5a3c2c1df0d89)) (q (w 0x1d2a3f7c2cf0452 0x246c026474b88be 0xd8c3f78360809b 0x4b40948a6e8fdf) (w 0x20b640e88788ff3 0x216e02e805f0479 0x1572435c2a1155d 0x22be3d787a918ee))) (q (q (w 0x207409481b906bd 0x6e2026c91b009a 0xa0c13e48cd8466 0x23b60ef877e91cf) (w 0x1c6a473c8e7074d 0x2b2c39448fd831e 0x162455a88f4921b 0x9f40174911907e)) (q (w 0x2dd421b871a9233 0x8d459c8570886f 0x144421385ae924b 0x139c288492788c2) (w 0x26b40b2493788b2 0x25ee0988b42927f 0x19e624f80a90cf1 0x12400e81f7145d)))) (q (q (q (w 0x5c413982710142 0x28724c1c2e902e6 0x266c3ec49998b2a 0x15d43eb49b5843e) (w 0xe9c4c183a49377 0x3dc04f816e9307 0x48434f409f8196 0x320c49d80cb82f2)) (q (w 0xc8c1b583a0937f 0x85c10e863d037e 0x9cc13881d703ba 0x67c4df86d483bb) (w 0x67437a81970e22 0xc8e0c0818f0e5a 0x38c0738cc50d3d 0x1bd438886d50646))) (q (q (w 0x6740cb819f0e5a 0x38c34f4323831e 0x2340b249bf81ce 0x57407e809a811b) (w 0x87c1a9415d80c2 0x27661c18b8282cb 0x1ffa4fac1a30e21 0x2d443749fb83da)) (q (w 0x2a2c00649ff827a 0xd02503c2331186 0x122426a434190ee 0xbee17d8628943b) (w 0x161a513c2a1005d 0x10ac20b4a299862 0x340048b20882f 0x2540298260801b))))) (q (q (q (q (w 0x106c228405388a2 0x145884a2f99f6 0x8f251bc23f146b 0xa040174a35946a) (w 0x29063538586947f 0x28a6111821b1451 0x28462ef83eb1421 0x292e126824706a1)) (q (w 0x276a537c88f005d 0x4240b749db8b2a 0x2a6e2c48ab4952f 0x25362b584291299) (w 0x29da089c11310c9 0x1a8c3124a77853a 0x1c45de816e9557 0xce43744acb8306))) (q (q (w 0x239e11a88e695b3 0x302a583c3c70a6d 0x12242e6422d845a 0x6c40da85609617) (w 0x2c46167889c961b 0xe9258ac4750b79 0xfcc2694b178512 0x2c860188098963f)) (q (w 0xd601a80eb1055 0xaaa415c85b06c5 0x186242dc1c9039a 0x96c4584b2b8aea) (w 0x2d2e23485109687 0x18ea5a6c0a30c75 0x24743134b5585ca 0x278c305491d8712)))) (q (q (q (w 0xfe42af49e38a26 0x5cc06c8b3a96d3 0x1d4c1af4b7582e2 0x2fac13e475386c2) (w 0x12241fc84d496ff 0x2e263bb87750efa 0x1b124b8c97106bd 0x86c43e4b8b833e)) (q (w 0x5c41a88045002e 0xd443b94b9182de 0x4241b4821506b2 0x1da40138a2a9733) (w 0x8cc4474ba78ffe 0x2c3c2fe8892911f 0x8540664bb39422 0x2d45d9878106ce))) (q (q (w 0x1df45738a2b0e6e 0x284c0bf888f174e 0x222422b881a819b 0x134a447c17f02f6) (w 0x2e641b8878315ae 0x1dcc10a810906a2 0x1ddc43482350ace 0x9c140888f000a)) (q (w 0x2b5e014845507e6 0x115456b813b1639 0x223c00280270052 0x1f9c23e845095af) (w 0x18ac2c785670b12 0x68c0a989470f06 0x143bb814902aa 0x5f40c0888f000e)))))))) (q (q (q (q (q (q (q (w 0x163e3ff828115ae 0x1c0404781930d89 0x1dcc2c7812713f2 0x223c13f87ff0506) (w 0x28e22c7cad702fa 0x150c229486390c6 0x163c58ec02b1473 0x163e56b817d0302)) (q (w 0x252c5b883ef1179 0x1444681e9117e 0x2dc64e78782917f 0x115c0938701117e) (w 0x1154229886909ae 0x223c002888d0056 0x163c56b817d0302 0xfbc55a8b70917f))) (q (q (w 0x5f40c0877b08ae 0x4943808ae315ae 0xac140835904fe 0x163c002813b10d2) (w 0x134a1f7c88f117e 0x114421683f314ea 0xa041ac83ef145e 0x1ddc43487010056)) (q (w 0x163c45f813b024a 0xfbe002888f0212 0x2794226822b146d 0x7c2226c3ef019a) (w 0x16411f888d038e 0xfbc066844d08aa 0x27920f8c3ef13ca 0x152c3bb444d87de)))) (q (q (q (w 0x6043b08701026a 0x8dc39b80b102fa 0x115c1f781f1089a 0x152c40d817a8a97) (w 0xf0c4ae454b88ae 0x1c0427586468b1f 0x163c0bf46478eee 0x3343b986470242)) (q (w 0x114c1f782370e6e 0x152c22883f313f2 0x1dfa066c1f1089a 0x117c28941f194ba) (w 0x11361b7895487df 0x1dd22a5c81b02f9 0x1b8a2c7c0cd137a 0x1dfc0c081a5122e))) (q (q (w 0x117c22e817d0d8a 0x324066877508ae 0x3242a540cd8b1e 0x24fa066c0cd0b1e) (w 0x21f2045c0390116 0x7f400a824905da 0x3e41d3809f01ee 0x178c30b401582e6)) (q (w 0xa3c1498712813f 0x12ea07bc3a50746 0x119c41e40f9922a 0x78429e41fd88c6) (w 0x2b0c26e429383a6 0x60c39e42ed89b6 0x1784361827c88c7 0x15c43e685170b96))))) (q (q (q (q (w 0xacc3e9889d00ae 0x286c1af81510d42 0x1eda02bc1ed0eba 0x178409e87d30172) (w 0x1f341fd86a10bfe 0x15c11a82290466 0x321a02bc1ed0eba 0x79c02b8389071a)) (q (w 0x145c5d480bc80af 0x1da411987cd0d42 0x5a40b740b986ce 0x167c3e6851715b6) (w 0x60c05c810906b2 0x1f4c59a88490e56 0xc0438785ff07d6 0x1f0c5988c87070e))) (q (q (w 0x15c0f681e703aa 0xc641b340b99182 0x2e40f6875c817b 0x4a409686a082a3) (w 0x8a418c835e825b 0x1541af41698172 0x17fc53987d280ab 0x1a8409e87b709da)) (q (w 0x1f0c0b48b3100aa 0x2e402b87d503ce 0x544096870f0212 0x15e140805583da) (w 0x9ec1aa8041197d 0x32fa05cc2b3108e 0x5a63ff8151969e 0x2e40b483550501)))) (q (q (q (w 0x54205cc2b3038e 0x9ec12b825b0ada 0x227405c8c870452 0xb2415980550bfe) (w 0x32b41c787448173 0xc842ff83690746 0x54605c8055063e 0x32b4020caad0081)) (q (w 0x15c11a822902a2 0x17fc05c831f0642 0x541d1405580aa 0x61c0b9816f0086) (w 0x1f043a8879d0e56 0x1a8424a82ae802b 0x15e02a80ed01de 0x1c3c395818302dd))) (q (q (w 0x42414081ed025a 0x154064805706ce 0x15c18b828080af 0x63c1d2405780aa) (w 0x1cac18e827f0506 0x15c1198c0506d2 0xce400a40b980aa 0x2c435080eb0de6)) (q (w 0x3014064831b06c2 0x15c05c80550466 0x1f44276870c802b 0x12fc623872280ab) (w 0x4743c840578b46 0xecc32140b98f6e 0xd842fe84dc825b 0xba0a8c5d50ba6)))))) (q (q (q (q (q (w 0x165442e4169853a 0xafc1a94187838e 0x1f3c10f826e855f 0xdac0df43018f26) (w 0x1f741b584788637 0xa14143801d1772 0x20640b9827502e2 0xdac31c401d843e)) (q (w 0xc760b68bbd069e 0x5bc1888bb917f9 0x15c218ec87b063a 0x22da1d9c413046e) (w 0x11c444b883b0d0a 0x104e2078bd287d7 0x2c09e875710dd 0x13b60d38abe88f3))) (q (q (w 0x14f65e8820d1049 0x32122a5c40f0fcd 0x80c3ff458f871e 0x23c22e9c23504fa) (w 0xfb607f810307da 0x2322fec38f12d5 0xfcc4f4408d811e 0x191e3f18b868c2f)) (q (w 0x9ec361c29d0e2d 0x1c8a389c2c905ea 0x12f23abc72d1372 0x2baa3aec50f15ea) (w 0x94c11e442f885e 0x29543da481b812a 0x173424487b9108f 0xf843ed83a49093)))) (q (q (q (w 0x21f661783a490bb 0x2460c0809110e9 0x1af2446cad50a21 0x8d42b6488f8706) (w 0x230614585b0917f 0x23c6402816f0e55 0x2c6a49fc02b10d1 0x1405b495d964a)) (q (w 0x25ae5ec8a70816f 0x10a622a842908a5 0x12ea4f4ccbd08a5 0x13fc4714a3788fe) (w 0x29c61ac827c91c7 0x5fa53ac1cd1505 0x2afe09d8a8381de 0x3ac0f5833d063d))) (q (q (w 0x25401881a8867b 0x2cc0bf41a9812e 0x95629682549587 0x331a21dc38f0875) (w 0x8c42c64ad7826e 0x13fe27f89dc8b1b 0x27fa115c22b1391 0x2c16549c98016)) (q (w 0x27fe5a188be8597 0x23d2323cb050c8d 0x20fc55a48f5879e 0x6260c48c20907f) (w 0x281a33cc3ad0cf1 0x69c0ae4a07826e 0x1461d6805082bb 0x28a211dc1a70475))))) (q (q (q (q (w 0x91c4da4a298362 0x4be097823a848f 0xf0211dcacb02e1 0x5442ef49b587a2) (w 0x2b2e073817e956b 0x2bae1c68389165d 0x227a57ac32b0e35 0x233c1bd80430032)) (q (w 0xe8c50287e91702 0x1f9c3b584508033 0xdde1bb8a2c8ed7 0x2e323f3cbe70e45) (w 0x133e26a84cf0212 0x16da38bc1c10e2d 0x162c4a685bd18c2 0xce4372458b94ae))) (q (q (w 0x1361c7804c929b 0x1c843d1811d0f0d 0x6360c6864c945b 0x1caa326c2e3113d) (w 0xcac3b94a57831e 0x2cbe195877e960b 0x208a2c5c58b1315 0xa5c35f4b358656)) (q (w 0x33b437442978e56 0xce41d34b438f56 0x2e1e27487ae96e3 0x2e36395807d0f55) (w 0x213438183830f29 0x2b462f98ad0909b 0x1b0a5c3cb870f45 0x68c4c946c38542)))) (q (q (q (w 0x137c52484e09733 0x15ac12a85709493 0x66e0cd851284ab 0x1f5a225c44b1651) (w 0xf243d54b29966e 0x2e9e06e8920966f 0x2d5c25d8a611545 0x116c5ce4a618976)) (q (w 0x1b6a551c50f0a26 0x164c3154ba98672 0x29e25d9c9ad0782 0x26214dc29b053e) (w 0x2cc50b81010fc6 0x2ce1c787270186 0xdc14d8aa11562 0x182a01bc181193e))) (q (q (w 0xe842798a010a92 0x2cac2f585e911d2 0x1c9438a871f0e52 0xa6c45845498e56) (w 0x280657a88a88fc7 0x2b845bf8ab18e56 0xa6c01b87e3182e 0x2c445a840378392)) (q (w 0x22c4151829b06be 0x1f8e1a182651022 0xe6c477850b11d1 0x3fc0648311073e) (w 0xbcc38d86990062 0x60415982c9059a 0x21642ae48e9818a 0x122c1f348ef8e52))))))) (q (q (q (q (q (q (w 0x13441ce83810c22 0x17fc56a8af50a92 0x1ca42ae855f07fe 0x1cbc348872b05c2) (w 0x2a8401b8c750fc6 0x1a6447780130e46 0x85408481310252 0x1a44474835f06c2)) (q (w 0x1f8c394872f0e56 0x2a8401b8c751236 0x11d404042e1993e 0x42409887f91642) (w 0x2d241f640818546 0x21dc0af8061059a 0xa8c040815b06c2 0x1c9c0c080c505c2))) (q (q (w 0x31d448d87e3193e 0x165a040c0371542 0x8a402f826314ee 0x604040829b14f2) (w 0x2a8401b8c750fc6 0x3ac57a86088103 0x56e18280ff0bc2 0x3241884263955a)) (q (w 0x1c6c57a80ff059b 0xacc16482f305c3 0x246c094869904c6 0xb82094cc75018a) (w 0x2d6c43b82b30592 0x3fa094c0c50252 0x286c54086991552 0x4a41a182651022)))) (q (q (q (w 0x246c39382a30116 0x56a045c0c518ea 0xbfc5ad87f90062 0x7341fd80c505f2) (w 0x2cc07941299162 0xe42768be11642 0x14144d6864708ee 0x2c82059c0c50e4e)) (q (w 0x285c2fb869908ee 0x22c09480b31302 0x31d448d8727018a 0x2ce01889ea8117) (w 0xa6c53c8b5f0d32 0x31d4040891b0116 0x60464f80371542 0x2060368c5c806f))) (q (q (w 0x253a045c8a70ef9 0x402062c3c90a2e 0xac2094c10505fa 0x56e0e581cf079e) (w 0x1e240888b730e05 0xdbc382426396ce 0x64e144819285c3 0x1dda179c18b0d99)) (q (w 0x2c2c3e742f998aa 0x2e0c59742fd96d2 0x2d5c4a743058746 0x60c38743e78e56) (w 0x16443e641838e56 0x16ba1f6c7d30f6e 0x3143da44d18516 0x96404982ac89db))))) (q (q (q (q (w 0x152610a826e84b3 0x52a17dc2ff05f5 0x143c2898afd09d6 0x87403a86688297) (w 0x165e06b8b8485ff 0x17de10081f70a71 0x2082308c505179d 0x87c5e4826f0612)) (q (w 0x65c36c430986e2 0x1a4628b878e8c8f 0x200a34cc5170ef9 0x38c3b647e3843e) (w 0x24b40bd8b411026 0x2f4429e82a88edb 0x16244d1898a8ff3 0x23a61f988da9023))) (q (q (w 0x1caa477cc9b0ad5 0x143248dc6d30316 0x2c2413f492d89d2 0x66e22f819a9317) (w 0x117e0c08993193d 0x268e244811d09a9 0x21dc0988195074d 0x9fc1418321023e)) (q (w 0x235c5b886f0823f 0xa422a83f310ea 0x854164831f01d6 0x27ec13f82830502) (w 0xa418f487783da 0x17fc524845506b6 0x160250bc1ed0502 0x2ae40c58a9f0ee2)))) (q (q (q (w 0x1d3436887290fa2 0xf0424e88d70f36 0xb41aa83d1169e 0x16061418215063e) (w 0x2224556c4570ff5 0xa8410580150b02 0xa041148877001a 0x17fc4fd827f0506)) (q (w 0x26ec00a420b83da 0xc7c16486c3169e 0xda437a855f01d6 0x1f3c1d383a50672) (w 0xfcc203820b0646 0x85455f811f142e 0x7b413f82830502 0x285a08fc5ff13f6))) (q (q (w 0x62c1f983a70642 0x1f1c3df872711ae 0xa0410a8abf0d9e 0x27ec0f6827f0506) (w 0x100208fc11f0bfe 0x1494210824d144a 0x6bc0fb83750417 0xba4138826f008e)) (q (w 0x12342fb887e8803 0xacc2e585cf0a4e 0x100410a855906be 0xe941b483a705d2) (w 0x1ac4c144018756 0x160639686d50ab3 0xeac20087c50eaa 0x1e7c2c043ab832a)))))) (q (q (q (q (q (w 0xd7c2468a0e8803 0x235c2fb821510fe 0xe9c174848d8a2e 0x1c7a2c0c3a506d2) (w 0x12322c0c581171e 0xba420085810d92 0x2c341d28369074e 0x4ec0ca83ab106e)) (q (w 0xeae26381090262 0x14941d7848d0801 0xd8c10a855f0ac2 0xe9c1d282e906d2) (w 0xfcc43a8b0d005e 0x4c1d58a491506 0x10e42ff811f005e 0x115c3f886be8757))) (q (q (w 0xebe52484510276 0x99c2b989670a71 0xebc1f988d70ab6 0x23ac14486d50a2e) (w 0x47c01783ab0506 0xa242ac43ab8bfe 0x1b44394818b0a73 0xeac3cd87bd0e9a)) (q (w 0xeae08f802f157e 0xbc0b8806b075d 0x292409881950212 0x152c23e43af881e) (w 0xfac477872a88fb 0x1be4144884f0e5e 0x15ac29683af0d7e 0x4c422b8195113a)))) (q (q (q (w 0xeac2078a4908a2 0x2afc2ff811f005e 0x20ec3428628823f 0x27bc296876b06b2) (w 0x227423a856b0ae2 0x103c4fc854b1492 0x11bc4b443ab8bfe 0x2a8428943af88ea)) (q (w 0x2afc1d788d1159e 0xeac41d85ff08ae 0x138c41c43af88e6 0xebc393818f0a22) (w 0x275a1d7c457157e 0x63c288891309c6 0x1c9c3e187cb0a2e 0xefe1df87c70f7e))) (q (q (w 0x2b3c06384a50201 0x117c55080eb0062 0xefc3fe85430302 0x17fc22b8475157e) (w 0x14045508510894b 0xebc1df84a509c6 0x2afc22b847508e6 0x22521d7c5ff0756)) (q (w 0x26416483f3183a 0x216439788791492 0x4c401880370e52 0x7bc5508c9f031e) (w 0x17fc1d58abf0302 0x206a1dfc11f075e 0xa7c4f6447399a2 0xacc1648cd1197e))))) (q (q (q (q (w 0xc841b4831f06c6 0xa0c02f83a7074a 0x9401480990126 0x12962ff84530056) (w 0xbc23989331705 0x2a5446b8a6a8a03 0x9fc606829f042a 0xb2465f85010502)) (q (w 0xd022acc0830566 0x21e418f827f053e 0xac01280290ab2 0x17fc25281a708a6) (w 0xd0446982d68683 0xeac0988a4907e6 0xefc08f83af0bfe 0x129616b84508683))) (q (q (w 0x2a7c55d458191a6 0x12322fbc7d10fe6 0x145c48987a10f92 0x13dc59f448d8bee) (w 0x13de3e787110fae 0x2e0c27b82e90919 0xd5c140802f197e 0xd0416d855906b6)) (q (w 0x17fc1d58013077e 0x114401283d1080e 0x14003811f075e 0xc84015831f0566) (w 0x2d3c02942db8052 0x1684280835714f6 0xcdc199887e86af 0x1cac3e689d111ae)))) (q (q (q (w 0x12363ce87c10fa6 0xf3c47a8c1d00a5 0x9941ab848c80a7 0x9fc1aa8b4e86af) (w 0x14c1ab802f0502 0xb6c096840b0302 0x94014831f0592 0x4c1e183d10056)) (q (w 0x101c1d585ff157e 0x47c1d7832108a2 0x1c5a16dc005000e 0xb6c22943579072) (w 0x47c1d7845107e6 0x2ebc01742db800e 0xe9c1418c510817 0xb6c1df83410b02))) (q (q (w 0x1c00283ab075e 0x5c41bd8bde8683 0x1d44395870f01aa 0x2014478879d0f82) (w 0xa041b1802f0212 0xda40d4806504a6 0x2a841d383a30506 0x141d782db157e)) (q (w 0x17fc003834111c6 0x258c2cd858e877f 0x238c00383ab077e 0x6a21d5c5ff0682) (w 0x4b41308aa112e6 0x2afc1d588d311ea 0x1c00283af05b6 0x7ac4f4412d8682))))))))) (q (q (q (q (q (q (q (q (w 0x1c1d7812d03da 0x2a0208fc007023e 0x163417580090ace 0xf442388a210836) (w 0x47c2a98005076a 0x83c29585ff113a 0x114a096c20f0aa2 0x6a62a783d107d2)) (q (w 0x14843d889b90f89 0x28c506420f8a4e 0x2c642e484bd05ce 0x1b4424485910a2e) (w 0x1f8429c86d50d9a 0x98610783070fbe 0x1794439866b03f9 0x219c28980fb0b22))) (q (q (w 0x1ca442c87230eae 0x98435f871f0e5a 0x21220fec20f10ea 0x306c388426191fe) (w 0xacc29b82610f72 0xc7c0c081250786 0x3bc4c98a83005a 0x844570802f03fa)) (q (w 0x4c5718553040e 0x1429f85ff0686 0x1b5a0fec11f025a 0x98636a86cd17ce) (w 0x100416dc7e70e5d 0xa243ef87e10a72 0x28e2175c20f04c2 0x844016434190ea)))) (q (q (q (w 0x3bc4698553040e 0x1c1a103c1a90682 0x84650e87bb109e 0x8443dc8b2909a5) (w 0x15c41f982610512 0x424092835b1156 0x47c4c98a830302 0x27ec01785ff113a)) (q (w 0x254c48843418566 0xbaa1d5c0051156 0xacc1a083ab0122 0xa42a9831f041a) (w 0x81c1e8802b004a 0x274c2c6802f00c6 0x140d481fd13f6 0x14fc2ff889d023e))) (q (q (w 0x264c43a4063825a 0xbcc39140918302 0x23ac04883a6825b 0x8a407241a98642) (w 0xbc0f6828104fe 0x335c3e740e58352 0x168c3dd41a98fae 0x2d3c0d488490bc6)) (q (w 0x72418f82b306aa 0xa0c15883c30052 0x5413f822910d2 0x140f6828113f6) (w 0x6a6072811f0bfe 0x18a454e886308a1 0x4940c08b8306d2 0x13420fec9931506))))) (q (q (q (q (w 0x10d42b9841b0fca 0x81e00286290c4e 0xda41c781951705 0x1b42103c1fd040e) (w 0x62c42c420d8b22 0x4b424485cf041a 0x1c8c2c887288317 0x1e6c3a689828563)) (q (w 0x836106859100d6 0x1d0c3cb85390d99 0x62e0c582b1041a 0x8441f98aad08a1) (w 0x2a0c09281810212 0x1784103818b1326 0x83c3ed802f1092 0x17fc08f81a907da))) (q (q (w 0x7f42f087f28317 0x49438889d90fae 0x1d5419184011506 0x1f6c01783ed0316) (w 0x47c2ff81a9041e 0x7542a4835e8317 0xa443441fd863e 0x24fc18f4207800a)) (q (w 0x140c582b3040e 0x246a0c5c0e5023e 0x15b44c9857309a2 0x115c1d282150302) (w 0x7ac4f4836904de 0x227418f81fd03aa 0x7f63ed802f0bfe 0x1f6c1b480910749)))) (q (q (q (w 0xfcc0848a1c840f 0x133a106c57106c6 0x84a108c3f30a3a 0x84e12a8455004a) (w 0x122410682310422 0x6041918195025a 0xb2415680e500c6 0x6a40c582070632)) (q (w 0x4b608f85ff113a 0x29ec130806b05b5 0x6bc20082130ace 0x83c10a826f04e2) (w 0x8343aa8400832b 0x6542b685731996 0xbc0728063025a 0xacc10782ad0fb6))) (q (q (w 0x62c10383190592 0x47c2ff889d0352 0x83455d87d2825b 0xd6c2b685731996) (w 0x2274103812d1506 0x17fc0d487db005e 0x2172096c18b023e 0x159c2d7835f06d2)) (q (w 0x1ac39541958ae6 0x85413887eb0da6 0x115422b81950ada 0x3bc075802908a6) (w 0x1f6c0c5812d03fa 0x227407281a9005e 0x244289406b8bfe 0xa422980e588ae)))))) (q (q (q (q (q (w 0x2e3c16d872c825b 0xda41b1810904c2 0xd0404885ff074a 0x14f42b3831f0566) (w 0x21c4154841b0406 0x16dc141825b085a 0x4b407284510b7e 0x18c08f8005005e)) (q (w 0x150c252406380d6 0x18c4fd809111a6 0x11b451740e580d6 0x234c072854302b6) (w 0x47c0f6827f0502 0x1ac03189fb0122 0x1ae3ed83a680c7 0x39622b845f0a25))) (q (q (w 0x1d4412484a319c9 0xe9c30487d30f3a 0xce43058ced12aa 0x4b6289850f0846) (w 0x22423286810ecd 0x1bcc2728b831576 0x4b437586dd0dce 0x83c289850f0846)) (q (w 0x17fc017845f023e 0x108c272868e825b 0x168c289850f078e 0x1bb437386f508be) (w 0x18c04184390dd6 0x32220adc5a1023e 0x108c12482870bce 0x182430584a307b6)))) (q (q (q (w 0x143c28983a3074e 0x117c48b418b8f72 0x17fc072812d02b6 0xe3c488841a81cb) (w 0x13ac3eb871108da 0x1f1c191850f128e 0x11d422983c30b46 0x18c23a845111a6)) (q (w 0x2ed2096c005023e 0xc7c16480530cee 0x4b42e2818b0642 0xac469803101d6) (w 0x18c49d847508a6 0x3942ff802f023e 0x26c425889b480a7 0x80c01a89df005a))) (q (q (w 0x26412c82ab0396 0x1a02096c03101d6 0x109412681bf08ca 0x1fec2a08abb0fbe) (w 0xf0453d849d10fa 0x9bc2048567035e 0xf4459c821508e6 0xaac0f98203005a)) (q (w 0x24ec10780eb005e 0xba41b4885b034e 0xa0c1d38451074a 0x60408f85ff000a) (w 0x18c0188053025a 0x93c59c415b81ca 0xaac0e5815a8317 0xe941b484510316))))) (q (q (q (q (w 0x60449d811f0506 0x18c029812d034e 0x10bc228415b81ca 0x97412983628317) (w 0x50c0ad80950316 0x24ec08f812d034e 0x394031803100a6 0x295c14587fa825b)) (q (w 0x4b422b85130287 0x18c07280531276 0xef45984053805e 0x115c1908a2f063e) (w 0xa0422f8513074e 0x305c13f8283181a 0x47c00288690052 0x18c02981ed0ffe))) (q (q (w 0x2cc419d831e81cb 0x168c3d9412d9896 0xb41e1812d0f8e 0x39407580310bfe) (w 0xa0460b827f181a 0x18c08f805303da 0x18e19d8c5680a7 0x31c08084ad0119)) (q (w 0x17c12b80930ffa 0x17fc16f409393d6 0x4061e884c281cb 0xd44ef802d018e) (w 0x18c049800903d6 0xc44c98aa103de 0x24607581810122 0x28c2049c0e5063d)))) (q (q (q (w 0x24422f40e5800a 0x56e00284ae8123 0x7b4114829d04f5 0x14442d383788317) (w 0x72447941959336 0x7ae4ff859e8353 0x2b9c50382331289 0x6d4593874c83e7)) (q (w 0x6d42ae41fd8362 0x169c28942038362 0x144c2328b9c840f 0x4dc34f420d8a1e) (w 0x7ae11a81ea8423 0x5ea109c3c30e75 0x846420893b0422 0x1a7a118c4131951))) (q (q (w 0x204c129ca6d13ce 0x924251874e84b3 0xe9c304860b05de 0x143c28984230746) (w 0xce40ce879f0eaa 0x140c59e425b8dea 0xe342ca862a84bb 0xa1c19a83a684c3)) (q (w 0x6660cc886684f7 0x69c098882b02c1 0x5860988af9127a 0x18e411d810b0c61) (w 0x47c008410b864e 0x1c441bf810b0f02 0x168412d87c702c2 0x20145c182e906d2))))))) (q (q (q (q (q (q (w 0x1f43d6807700e2 0xc8c145879f1306 0x42e3b787c50eaa 0x59208fc3230a85) (w 0x18e45dc816f118a 0x27e43e7830103ee 0x42c3c9836d023e 0x1c44028b8305d2)) (q (w 0x260c03e87ad00ee 0x1d54191828b0f3e 0xb12085c76f0f8a 0xc040b581f7061a) (w 0x1fb43b787c50f9e 0x13420b0c3230f26 0x1aac41e87d908ca 0x13940528bcb0c62))) (q (q (w 0x11441f9873309aa 0x1fb408e81610aaa 0xba4493879306da 0x1dc03888051706) (w 0x1e7c4c1807d0f5a 0x1f143aa83230516 0x7dc5cd41618ede 0x13520b5c665037e)) (q (w 0x18f411dc16f014a 0x11441f9816b10aa 0x45c62d416b8aaa 0x16b214ec7b90646) (w 0x13ac088826f0aae 0x6fc1c281f70402 0x2e0c174816b0f9e 0x1eb403b8071100a)))) (q (q (q (w 0xa2c3cf898300fa 0x1dbc3e287550646 0x5860b083430cea 0x119434184e50a1d) (w 0x1f143cf824d09a2 0x1dbc14589271706 0x251c0b0416b8646 0x1c431f87b902d6)) (q (w 0x42c14e8bcb00ee 0xc8c145879f1306 0x150c3aa876f0f8a 0x45c11d410b8646) (w 0x5ae191851282c3 0x143c0fc84e90bdd 0x11ac1d883db0646 0x1a2c34b850f0846))) (q (q (w 0x2f2c31880030d62 0x114c1e184390106 0x1c408587d308ea 0xc8c3cf898300ee) (w 0x5ac3b787c50eaa 0x7dc06a84be83ef 0x1f4c23a84530786 0x2b3c3c941f78216)) (q (w 0x1c44fb801d0e22 0x1a5c34d87cf0006 0x1d543dc849113f2 0xc8c3b787c50f3e) (w 0x12d43e7401d88fe 0x5c45e885bd04d2 0x7427484cb0fae 0x12ec06a80db093e))))) (q (q (q (q (w 0xfcc3b7895b097e 0xa0c22983c308a2 0x11d4191850f09c6 0x760fb810b0fa6) (w 0x96c0d380fd0131 0x1a0424e83c081fb 0xccc07f89310072 0x57c1b486550642)) (q (w 0x3243e3815d01fa 0x1e7c4c1828314b6 0x5c408487c50eaa 0x96c0d3876f00fa) (w 0x144c22d845908ae 0x143c271801d0f5a 0x2b40af40fd8646 0x69c59040ad8206))) (q (q (w 0x1a7c02e809681ff 0x3f405680c301fe 0x144c287845709c6 0x260c1418a5b0192) (w 0x4243e287550f3e 0x743d6807d02e2 0x96c0d383230ede 0x3041bd805a80bb)) (q (w 0x1a0c27a89310c8a 0x116459d863d0c62 0x2df422283d7003e 0x434050828500fa) (w 0xfcc49e84de80b7 0x1c4408887b900b6 0x260c0b8810900ba 0x743d6807d14b6)))) (q (q (q (w 0x1dbc3e2879f0eaa 0x14e200ec0830646 0xc8c3e2879f0eaa 0x763b7801d0daa) (w 0x2f443fc82570c55 0x26642fc405b8b12 0x26fc065405d8ff2 0x96c49d81a5198a)) (q (w 0x94a04bc01d0e5a 0x1cb412d81a51276 0x26fc0bf40ad803a 0x1c440d08b948183) (w 0x96c1b883830f26 0x1b52065c01d0e5a 0x1dbc04b80fd962e 0x3f2065c0cb0646))) (q (q (w 0x250c38840fd815a 0x1e4a065c3230196 0x25c10887110226 0x2f4436a87cf034a) (w 0x1cb412d82830512 0x32c3eb811f003a 0xc8c5c187d30f72 0x3f419183a50ede)) (q (w 0x1f5a07ec3230ede 0x3f41b480cb11b2 0x210c42840ff89c6 0x9645db81a1137e) (w 0x96c056816b1812 0x3f408f801d0e5a 0xd8c67d80c0815b 0x47c00e872d04b6)))))) (q (q (q (q (q (w 0x2c7a060c0fd06d2 0x494388845109d6 0x7439680c10212 0x30605687b9023e) (w 0x204c6088a530d3d 0x96c06088510342 0x30607e801d0e5a 0x69404b821110a1)) (q (w 0x3f400e872d04b6 0x30245b58ac0803b 0x1dbc00e87b90f5a 0x25e3e780c1015a) (w 0x11a428880ff09a1 0x1b5404b805d0fa6 0x47c06587d7003a 0x200200ec76f0646))) (q (q (w 0xd1c188405d884a 0x28ac0998768812f 0x74554801d0d3e 0x1f4c35786d4815b) (w 0x743d68a5d0336 0x3042a188888183 0x26fc37a8323004e 0x32419189908183)) (q (w 0x13ac4fa817a8197 0x143c0cd87b90daa 0x4cc06587ad1392 0x2b437a80c10d3e) (w 0x7ca056c323137e 0x4dc00e87c7000a 0xc8c54b40ad815a 0x1400580f28183)))) (q (q (q (w 0xc5c1ae40cb815a 0x9f414182810196 0x30400e82330646 0x30606480ad0e5a) (w 0xa0c0138a2b06b9 0x5bc084827d0502 0x1ee2013c0c9003a 0x2d44298323128e)) (q (w 0x32e19180c10d3e 0x1f4c28885a70abd 0x138431184e307e6 0xa0c08887b91176) (w 0xda41c783a50e22 0x5bc06587d715ce 0x1f1c34f80b1016a 0x8543e780c9003a))) (q (q (w 0x2b439680c1004e 0xa8c3e940b58646 0x22243d68c09138a 0xc8c00e851108ae) (w 0x157c2b988f88197 0x32c27184df07e6 0x1f3c064816f0212 0x1cb40608027042a)) (q (w 0x2acc1418323015a 0x2a4207ec01d016a 0x18c441e845b078a 0x45c27384e50f5a) (w 0x1e7c3aa87b910d2 0xe9207fc7cf0f8a 0x1f5c1f9855f0c2a 0x138c07f80fd09be))))) (q (q (q (q (w 0x5cc06581090086 0xa4559828302de 0x32400e80b50026 0x30401382150f9e) (w 0x9e19180ad0e5a 0x1a7c51580b10ed1 0x7406080271552 0x2b61978312804f)) (q (w 0x2a6a05ac623116d 0x20fc2de40c18d6e 0xcdc1d340cb934e 0x3fe264844281fb) (w 0x16622a805910d1 0x1f3a085c96f184d 0xfcc4d48363172e 0x138c30a8b3d0262))) (q (q (w 0x1e4c4a3850f0f72 0x1f5c1c1899b0e22 0xc8c1d28369003a 0x1eb412682fc821b) (w 0xacc59887b90ba6 0xc7c32180530bc2 0x1e0400081ed0c52 0x195c1208245114e)) (q (w 0x1f143aa814d066e 0xba41b4801d0f8e 0xc8c1d38321074a 0x9c08683430c1a) (w 0x1a043598c90804f 0x1d5419b81bf0c82 0xe9417487c50f3e 0x13c41bf8323074e)))) (q (q (q (w 0x18341d280270e22 0x143c21184e3021a 0x1c5a013c16b0646 0x24c18f81c9039a) (w 0x44600380eb03da 0xce43c086f50002 0x143c2718027114e 0xe9c190801d0f8e)) (q (w 0x1052013c10d0646 0x14ea086c45708ba 0x4341e181139606 0xa0c581801c821b) (w 0x203429d4117804e 0x115c2df853f022e 0x1034013828302d6 0x115c2df853f0226))) (q (q (w 0x74013828302d6 0xa3c2338bb08227 0x208bc77110c2 0x57613f811f83da) (w 0x44c3e985a90219 0x5ac00e80270506 0x9fc50c8452803b 0x3060608bd0804f)) (q (w 0xe8a013c0270b7d 0x23d204bc16f012e 0x173a086c3b50b26 0x18c433d82bb090e) (w 0x161c4d786a70d52 0x6c12581ff0b4a 0x9d413783d9008e 0x145c2b0842115ee)))))))) (q (q (q (q (q (q (w 0x5ae2f18b2a8227 0x73609181210371 0x7ce1a8839d04dd 0x7de27284e71079) (w 0xfd207fc0ff0a19 0x30e422483f90526 0x1164285883d0cb6 0x120424480ff08b6)) (q (w 0x3244de40ff8792 0x8060c08c9f02fa 0x11bc21480610075 0x12fc1e385848077) (w 0x127426989230aaa 0x1ff41f9841b0de6 0x222422a845708ea 0x1bbc37686e70076))) (q (q (w 0xa406484c70302 0x5f408481210dbe 0x8043748cc51396 0x6040278c9f0c8e) (w 0x13e2b983788077 0x191c64f8181125d 0x1dfa01dc03b0dd6 0xd3a030c6f301a2)) (q (w 0x72100c3730572 0x282c00e42118ba2 0x2bd414b83a68477 0x202c0c183a48483) (w 0x1f40b842538f22 0x96e068803a84b3 0x160a13ec18f0535 0x15043e642818496)))) (q (q (q (w 0xa4e2f185c8851f 0xa5e3c2806f16c9 0x7214ec5c305bd 0xb3c00e42a98bfe) (w 0xab6168801c8557 0x7215dc5f50039 0x177c00e42c58be6 0xb4640e801c859f)) (q (w 0xb7216dc5dd0039 0x17c400e42dd8b86 0xba6249801c85bf 0x72175c5c30935) (w 0x176400e42f38932 0xc062e1860085fb 0x7218bc5d50039 0x170c44e42d585aa))) (q (q (w 0xc8e2e1899e8633 0x270219ac7190039 0x170c4ee433b8b86 0xd762e189ee8683) (w 0x721b9c4fb0039 0x170c2fc42d985b2 0xdfe2e18a7a86f7 0x32b21c2cbab0039)) (q (w 0x170c28443ab8b86 0xec62e18cbe875f 0x13fa1dac5c31689 0xeec00e43bf8b86) (w 0xf163f7801c8777 0x721e8c82d0039 0x170c25343d98c42 0xfb62e189d487d3))))) (q (q (q (q (w 0x288a1faca110039 0x54400e44018b86 0x10264b8801c82a3 0x2b1a206c5c30ac9) (w 0x2ad400e44138b86 0x10a62e18a74882b 0x72026c04d0039 0x184400e443595a2)) (q (w 0x117e2e188488887 0x32e2107c5c3041d 0x170c02044678b86 0x7626c801c8083) (w 0x21b2237c80b0f21 0x23341b141c7838e 0x8dc4f242d985b2 0x164c5784487800a))) (q (q (w 0x12360e8862b0c52 0xae45e482ef0b99 0x124e2a08af68923 0x143a24cc465168d) (w 0x29743c3449b951e 0x31b424744a58f22 0x129e473802e891f 0x18c408d85fb02e1)) (q (w 0x144c28783d703ee 0x12b607d80d501b6 0x12be3bb81890dc5 0x1c02258c93b0ec1) (w 0x12c425b44b5832e 0x25dc5c584b511fa 0x12d61b48c248963 0x113a261cc0f10cd)))) (q (q (q (w 0x2c5450c859d085a 0x10b613f847516f6 0x18220c3c257030d 0x61c2ca86270bc2) (w 0x65c38141878656 0x113e1b48c2684af 0x7452f80c901f5 0x761c8803917aa)) (q (w 0xfd2265c18f0999 0x132c23f8489055a 0x138c00e85890c3e 0x7bc4d685030b8a) (w 0x6b200ecc9f10ea 0x140c00580070b12 0x2f5400741ad8a0e 0x2c542db82a5020e))) (q (q (w 0x26b40c0854d035a 0x141443a81ef08ee 0x7600e8c9f0186 0x17e152805f0135) (w 0x17c00782a71851 0x26b423b8039003a 0x60443a81ef193e 0x3ca007caa10a0a)) (q (w 0x2f542d983f10052 0x2e7c07f84cc803b 0x1c94151802f015e 0x21d439187150e3e) (w 0x140c271885f0ebe 0x2a8428285070782 0x745764029831e 0x26455e8be10252)))))) (q (q (q (q (w 0x327c23b80390052 0xf04007818110ea 0x2a842828507031e 0x67401d400f83de) (w 0x120c25185c8803b 0xe61ed8b068053 0x26e25881f10ee9 0xc4412d880500c1)) (q (w 0x4740bd8726815f 0xfcc07fc4d301e7 0x72c29481d104aa 0x1ecc3c6883909c6) (w 0xffc0428a68820f 0x1ccc40b8017014a 0xe9428887ed09fa 0x10e40bd81ef14f2))) (q (q (w 0x72c1b487990e8e 0x5643d981070f7e 0x140c271878d02ae 0x189c0e781d1072a) (w 0x99441c852d0a5e 0x1e9c1fc80fe810b 0x1ecc08387bf010a 0x138c3c6815702b2)) (q (w 0x73c0e883950a06 0x20e4296852f0c4e 0xbc0798864810b 0x1ecc08387bf010a) (w 0xe540ab81590a06 0xda40e781d10f1a 0x20e4296852f0c4e 0x65c49e8838810b)))) (q (q (q (w 0x14bc313838f0e16 0xdd2042c0850a5a 0x24143d940f38aea 0xfcc48087a7130a) (w 0x1d6c1de852904aa 0x73c0e581d1010a 0x11443d340ff8f86 0x145c48983f308ba)) (q (w 0x1d6c3e180ff0f7e 0x73c0e581d1010a 0x90c5d240ff88ae 0x8343098ba10abe) (w 0x15d43f988a90a1e 0xfcc3d989f90f7e 0x1d1c28f8451128e 0x72c042875b0f32))) (q (q (w 0x11743d381d1039e 0x1dec22b83cf0f86 0x115c1e780fe810b 0x3fc154808481ff) (w 0x38c08140858a26 0x40a3833f0186 0x1bbc5bb8cc51276 0x65c0ce819f0e16)) (w 0x72c0e883b903de 0x2160428181039e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1499270),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682832433320),(7,1139543211708235809),(8,16107626630),(10,1080966727188471920),(12,282270278373164888426541211677),(14,1245217),(19,8892267506062165672111),(20,63228496027733),(23,1425454),(26,6752269527285920596103),(27,6899870500373311791134),(28,6577332297),(29,10200817688),(31,824256598410469415),(32,76473413581726355199197299),(38,9334894770645156020338),(39,130300517253179),(40,284756435243629658348332335110),(41,113812004331655),(42,9298212941231439978587),(43,981884784929038406),(44,1053962173465280683),(45,76473450479735695975235728),(46,2515288693821595278891962281033762),(47,72845455256526777952116872),(48,1080963976328511511),(49,55315034689386229911437448),(52,842260551895662625),(53,1080959577744670752),(64,47153419983081675790999567),(66,229),(67,68727194746909),(68,7583760416),(69,1053942375476756512),(70,66498631664601462463430801),(72,113811735502881),(73,56221839838157080735432850),(75,2176968032515577339926),(77,131955221250102),(79,68727195140188),(86,30239120105494),(87,72542264476298514136449071),(89,53199119357155449502834823),(90,626471413245788026278073835696),(91,13892804747),(92,8855419042361449373723),(94,842273747042099354),(96,9335137998015148032176),(98,63229502775375),(101,1139543212715114672),(102,100067303481398),(114,1053944579668435079),(116,517972787127246890),(120,100065759912075),(121,563013182924087338),(123,14315123794148979900433),(124,247615513723701684655760687110),(125,7718264854),(126,3221561376),(128,977397681265107079),(133,123617277192004462493057056),(134,139104395854029),(136,5132014196879569847026981633466503),(137,168799163856272482235711170389340238168098),(139,309515235955505238910819368977),(143,12282355879),(150,37886791143605540932545076570524688534),(151,596756015787733446905841197195),(156,11745411121),(160,837756402579759239),(161,1080950777356607521),(162,132505043869767),(165,981897978934591520),(167,842260002139848737),(168,1103502317779632242),(173,102816552444043),(174,12282364079),(176,409868250168680467),(177,824246153520562329),(178,481917599077490714),(180,132503030833198),(181,563013182924087356),(186,716157013416132753),(193,1080950782457413665),(195,139104395567159),(196,6107160601),(197,8892172917275381571719),(198,50582836731921),(201,32438747373585),(202,563012082002780192),(204,30789479899153),(205,5301805073),(212,131953543487632),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,14905419600110310195234),(224,139102986346675),(225,95117554827398),(226,99515601338502),(227,9298244509315087335593),(230,770202957992124550),(233,194621209395299),(238,2028404386284037909953523109478414),(242,10846928735012546469894),(245,9298240006267967332527),(249,2176927492972508094490),(251,14315123812294747291714),(252,1522279352254496838),(254,128648968003619),(256,517946396297633818),(257,7248633891),(258,16616688715104353277841031299877453839),(259,62129722236960),(261,2211005499581924213504224828604426),(263,14630674533),(264,16443531378),(265,675614719956541479),(274,10994520702001000833034),(275,10994736881380184383498),(277,132502896615563),(278,129204361732241),(279,1080943079433035808),(280,71032804635591001771557038),(285,842266599142613106),(286,1053937981860438154),(287,1053944578930204810),(288,8855256897383848738846),(291,901253294632512176744873418784),(296,76473450479738993235148974),(297,8855274911783164182576),(299,102265050841121),(300,355810211233259546),(302,1139531115805499549),(303,10671570967),(304,1139543211641364653),(305,8043618172539943247899),(317,25841274978329),(318,6641625099887354978337),(320,277331515939561726011110653986),(326,1080983767000760367),(327,131957099675753),(329,68727195058258),(331,7600878292668508332047),(332,132505044304017),(333,6641625099887354978334),(334,837768498751094899),(340,1499250),(341,102816485367922),(343,517946396431958042),(344,8634058098083973447710),(346,562982392705753130),(349,134704470073458),(353,11289668611578937106450),(354,139104664068210),(355,11289920815357093109778),(357,76473192009125538680750227),(358,83016886444082),(359,1099002567986659442),(360,842271545871089778),(362,102816619585650),(363,9298244509316631060680),(364,6936818041062712983666),(365,15235178610),(366,819754100241612915),(367,139104664330354),(368,927827290380279867),(372,120410819158130),(373,116562393710707),(374,66499000698567076326113426),(377,120410684416114),(378,1085468127255675049),(380,8043618185727237677083),(381,139102986379445),(382,134704335839346),(383,355816809846661131),(384,1491059),(385,76473192009122789901680778),(386,1080963970153963552),(388,4612167936026800947247),(395,16443138162),(396,1859699),(397,122105197404644304371384354),(398,1115127104275570395223909618900013957127421958),(401,1139540462862499955),(410,1139540462795399282),(413,70730278001253119375802483),(414,824256599686324359),(416,1139543211641512051),(420,2250768515762013560846),(427,1139531664017686696),(430,76171182131347190535807091),(441,9335070435223637811314),(442,63229167231018),(443,563013732276854829),(444,68726725247035),(445,1139543209493766259),(447,1139540460714754163),(450,990912327095312498),(457,7718191139),(469,1135039055211135032),(471,76473450407667105478910067),(472,9298240005710761820210),(473,1058470171138973835),(474,76473450479738993033724019),(477,8634067138824910782578),(479,1139543211574403187),(482,68915708536074926610923634),(485,5302206471),(488,70729060313450380912541810),(492,842273747041992818),(494,51132592922694),(495,1026941125456904346),(496,1080947483117223969),(498,819742553691848843),(499,1080977170870583326),(500,70730241049186286936604787),(501,76473450479740094760231119),(502,6936818044912748806259),(503,5301862417),(507,71031291808897980798419078),(509,9335151511563211866284),(512,1103481976277581939),(513,1058470171944280203),(514,12175328519691929477130),(516,62871780418786778531545202),(517,100617126207534),(518,6899902032168378056819),(521,8633787859016587034654),(522,68312389427989571186147442),(523,995415378242396298),(532,9334894774494520754291),(534,5111763977948954719381432126767249),(535,111611974221965),(536,563012083009536042),(537,1058470171273437386),(538,1139531664151781490),(539,100066162573335),(541,1139531114798792861),(545,1139527816330846322),(547,5369356302),(549,72846451619424479909306545),(550,3959660569),(551,12684025888),(559,1053962167357694002),(561,32439351369757),(563,1103484175300837491),(566,9335137994165448188104),(567,1080966175620202557),(569,70729835076710823032340616),(571,1085492868750647441),(572,8634062628076712738963),(573,34457706651296553664790562),(574,72544220132995625224077456),(579,129204831510667),(582,9335137989766931775669),(583,284756435575738609517805649926),(584,4243233067197262110767),(585,63229502775334),(586,8855279415932480438384),(587,70729023338862801624449055),(588,279804675123404140096965189666),(589,981886983817609248),(594,1080977172749303840),(595,1058448720527736864),(598,284756435538755042231013605407),(599,981884784525885471),(600,12214255649),(602,851280394795212832),(603,10671570977),(604,76170960693846110863327258),(609,819738698219520017),(610,720663362091008147),(630,8634058074444339560527),(634,15052993575241854238749),(636,2515266406971510306941989988876316),(652,9335115471769533120691),(653,1917155),(666,25840670941201),(668,30225580672271335360290833),(673,1712160),(677,129207314800841),(678,1085481323140030609),(681,15638003880),(689,671823),(692,8670992143371883397274),(695,9298240006266692165771),(703,68727060889677),(705,277331515939561726010775109666),(707,13429788193594314162220),(709,626470506330030860124707995828),(710,1085496717980688557),(715,32439284318227),(716,128652524994593),(717,1080994218401956011),(718,1135037413930401964),(721,7718264902),(738,119857371365409),(739,4243233067748024541226),(745,129205167055017),(747,4575306002766607433760),(749,9335137994165783757000),(766,1139513522008613021),(775,128653464518689),(779,120402764980251),(790,2312442299146564760276648040136722),(792,14351864145614343323654),(793,13893189766),(794,14499438098204019736582),(795,14647012050793696149510),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(804,3318031),(805,128653061865505),(806,282270278373169389826809610246),(808,626468388938715869480406302854),(809,14499591230488700059682),(810,4026990623),(811,2515266397298923014271456770277404),(812,14499591248083033849922),(814,720663362091032723),(816,130305953980587),(817,3186987),(819,3350827),(820,30239724224526),(821,3186995),(824,3350835),(825,932356185352691847),(828,2028471242300489109506482273075206),(830,3285329),(831,3691323414),(832,14942313105852063088706),(833,15052993570294320398402),(836,9335137990317962666160),(840,1053944575104409658),(842,3187027),(844,1053942376081154102),(846,1080983771161509969),(848,1080944184179867760),(849,76473450488742895968469198),(855,132502896558225),(858,1053922586415644778),(859,1139543212648112304),(860,58829979648079),(864,121510666248348),(865,8892357563211104788655),(880,100615985504289),(894,1080977170870444062),(895,309520375071023889232731373602),(905,596756014607177867081553363110),(920,6973711533054328791094),(923,819735405792378934),(926,32439351377949),(928,927821796849270862),(930,131951865233441),(932,11878760480),(933,43435675607057),(935,31737402160198258094604322),(937,8633923006042299809964),(942,120406858268694),(944,6715331001493094449206),(945,32438814507037),(946,100065759068192),(948,1058448728716075162),(950,8892118861434395500689),(952,8389042208),(1006,14315123789751940145186),(1008,852003),(1009,481917599413043247),(1010,13893189713),(1012,30238717501466),(1014,409860003831472150),(1017,950385),(1018,1080950781651853342),(1019,594245071879327059109264850984),(1021,7583957040),(1023,129205167055014),(1025,30239791374378),(1026,62126165450784),(1027,1080983767806247005),(1028,409860005374984223),(1029,1080949679992578107),(1031,10738720915),(1032,76473450479738995382894798),(1033,87971601784967),(1034,409860003831472142),(1036,481917598943272974),(1039,3691397158),(1040,68723436617776),(1041,68723436617760),(1042,1139543212648366288),(1043,7490080713748104462364),(1044,1139543212648317130),(1047,1134987379708313724),(1048,6862904954082770862138),(1049,1139531116141191322),(1050,753689),(1053,1139536064883155144),(1054,14315123807345938333762),(1057,120409073901718),(1058,842260551895662682),(1059,8634058074994229592114),(1061,114363102462091),(1062,138550948626493),(1065,986403779665616928),(1067,1053929181941620766),(1072,2751725585),(1074,481918149437284378),(1075,30789479956497),(1076,1053962173465280650),(1077,132502896582791),(1079,8634062630277010899082),(1082,10604380193),(1085,2028404386284037923462673126735878),(1087,2170465435547780508135207559380998),(1088,7718215736),(1089,481917598876090382),(1090,1134993975368638494),(1091,828762947891413043),(1092,114363102060679),(1093,68727194927154),(1094,9298140884735168348190),(1095,702640715096104976),(1096,13429788193594314203180),(1097,990912328639144095),(1099,1085492868750647503),(1100,68727195009084),(1101,53880767832111),(1103,282270278373146871828672757766),(1104,129207784136843),(1105,129207314800838),(1106,8892393606303452627088),(1107,3691380768),(1108,925752),(1109,1139543212648317098),(1110,9335043356444288893010),(1111,76171182126832587670929450),(1112,129205167063215),(1113,139104597278781),(1114,139102985322528),(1115,1139544862318485724),(1116,9335079442422691348680),(1118,139104060407989),(1119,1062978719843836079),(1120,62129386946607),(1121,11745444009),(1123,1053944579131490459),(1124,517946946456313882),(1125,80273610948654),(1126,842269349062525062),(1127,30790016974879),(1129,132505044328583),(1130,120410483581133),(1131,63229099851818),(1133,130299309342794),(1134,58830449516621),(1135,131955220938833),(1136,745501),(1138,1135020363647705166),(1139,1058448728513773600),(1140,130305751867490),(1141,131951059410991),(1142,1080963973643624487),(1146,132506990543048),(1147,247607957051772773401360482314),(1149,7583563793),(1152,7583948874),(1153,8389550136),(1155,5302206478),(1156,8634067138824709456076),(1157,68723235094557),(1158,8634058098081557733406),(1159,986391685037965471),(1160,1139543212648104124),(1162,247615513981974117185715519494),(1163,132505110052889),(1164,11812552750),(1166,1139540460647653546),(1167,355801964828901393),(1168,265729972281516054),(1170,581900130816564151434351984796),(1171,62127574745120),(1172,1139539913509396685),(1173,1139539913509298381),(1174,8389353552),(1176,14905419600110645796898),(1178,62129655578703),(1179,50033081294880),(1180,5302198304),(1181,87421443252359),(1182,1810464),(1183,8634058125025498710151),(1184,1712220),(1185,8388870173),(1187,8389353504),(1188,102816485294234),(1189,819754099772031030),(1190,102264782405689),(1191,7584104518),(1192,1728591),(1194,491545),(1195,4698071065),(1196,87421510402081),(1197,4698071071),(1198,8670902060383414247575),(1199,132506990485703),(1200,3691380761),(1201,1139531114798727325),(1202,68725584298016),(1205,8412539555311223431340),(1206,123615100178953544371650570),(1207,15089999657227509891106),(1210,1085497266527469600),(1212,981886983818403975),(1213,68916852234211894783967389),(1214,1135026966690398240),(1215,12683968544),(1216,1139544860908806301),(1217,247607956904198815313656274958),(1218,76171182131347190535807180),(1219,5503377433),(1220,12684034080),(1221,8892393618396671246511),(1222,277331515939597768003812868140),(1223,8389550193),(1224,13891797014),(1225,100616052662407),(1226,10738720791),(1227,120960977551387),(1229,68723436552224),(1230,1139543212648267957),(1232,481935743771099215),(1233,517963989893210143),(1234,901257829432717505183217172523),(1237,7718264911),(1238,1139536064882999453),(1239,307042983687456028022492430370),(1241,7583899680),(1243,7583948848),(1246,647190),(1249,120409073909919),(1250,62128581632032),(1251,522480784196984851),(1252,8634062628076712550547),(1253,87421711761553),(1254,87421510426771),(1255,68724845707293),(1261,1139543211641249949),(1264,936862528054116378),(1265,132502962765856),(1267,120407261962379),(1272,8670987639222433071242),(1273,2271877479334687806636249575604240),(1276,129207314809039),(1278,481939041164943371),(1280,100066162253854),(1281,6577119273),(1282,30238717501454),(1284,8892267487368991449233),(1286,1338782651207984607975840436797446),(1289,6899902026121131114550),(1290,8670987648019868237962),(1293,103366643761299),(1294,63228026109978),(1295,9335079442422691332250),(1299,132503030800430),(1300,20605305834445075151186452002658992134),(1302,8043708259925788049435),(1305,96217066455174),(1306,1053956123936522411),(1307,1728582),(1308,13893156896),(1309,517946396499173414),(1310,163425616307353245215308726278),(1311,11409866798),(1312,14315231909132372639788),(1313,68727195107384),(1314,562982392168710161),(1315,1139531115805270173),(1317,59927343505434),(1318,132505044336774),(1319,1053963823470960778),(1320,15637995654),(1321,87971601817739),(1322,63779392806962),(1323,131951999451169),(1324,927828394320977935),(1325,355810211233259542),(1326,7583948832),(1328,113261912768594),(1329,7600896314770914394139),(1330,8855274911783164182555),(1331,68723436568618),(1334,986376289995923603),(1335,100066967871534),(1336,851283145722814619),(1337,63228093358106),(1339,132503701938349),(1342,9298244509318241452204),(1343,986399381686542483),(1344,102816753819818),(1345,100615985512583),(1346,837765749569536138),(1347,139104395583661),(1348,1139539913509036205),(1349,102816082665626),(1350,138553096110173),(1353,1053944578930204827),(1356,986391685037899935),(1360,10604478497),(1361,15053106169081298960416),(1362,1139513522210095274),(1363,71032730812578761746538634),(1364,1058448728514551943),(1365,76473561187221736735260878),(1367,96768768680071),(1368,131953610440734),(1369,96768768532615),(1371,1085496717980590253),(1372,7584186416),(1373,7584186415),(1374,8892141388778314014750),(1377,846779544954421395),(1378,32989040082969),(1380,1139544862318485692),(1381,87421510426759),(1382,481935743771074586),(1383,990912328639144093),(1385,486447590205251631),(1386,1135026963468754974),(1387,842260551895662620),(1388,113259898847289),(1389,63229099819046),(1390,7305734908138730094727),(1391,986380138286637190),(1392,15637799081),(1394,7674750846159474008204),(1396,1080977172481056822),(1397,1139535512979595432),(1399,7600878300365559554063),(1401,3959816221),(1402,100066161795102),(1403,63229100097574),(1404,1058471271456170138),(1405,131954684067921),(1407,9298244509314483323048),(1408,100616522424474),(1410,102266795671609),(1414,7181254691),(1415,1053962173464789126),(1417,96768768565387),(1418,1085497266461343889),(1421,824254949747777674),(1422,113810661761056),(1425,6789226075725204021383),(1426,15772278923),(1427,481939042305957930),(1430,25840603807761),(1431,131953610063929),(1432,8412557571359201657000),(1433,1026919682631073959),(1434,68723436609568),(1435,131955220676679),(1440,132502896590993),(1441,8855364980471941685280),(1445,62128581246993),(1446,2312442300355490579888528234397719),(1449,7584104486),(1450,2312442301262406305528384630046738),(1452,517946396499173398),(1453,1139513522210095258),(1454,1053941280395296874),(1456,1026919682631098536),(1457,927840490828922958),(1462,8633913996085943459883),(1463,8043483057952845250653),(1466,1012654901440759694338514198542),(1468,130305751867434),(1469,1085495067438088337),(1472,30790016876575),(1473,62126433886240),(1475,1135026966689980494),(1476,70730204155713530599227418),(1478,8855364983772758269967),(1480,1193225992035504769351963476334033625973735442),(1481,14942425704639981224002),(1482,102815075917981),(1484,824246153520488583),(1486,15053106169082238533698),(1487,113260301500449),(1489,102815008792721),(1491,265742616732360733),(1492,86871619608606),(1494,129204428857483),(1497,76473450448206100000374941),(1500,117570471193471488694116358),(1502,117570471175457090184601610),(1505,563012079788089376),(1507,30239925592105),(1508,481918149437308975),(1509,122406174417886809864421391),(1517,1382798666589732142444542366306068702817484834),(1522,100066027577372),(1524,1135026965079048224),(1526,30239724142609),(1528,11812519982),(1529,1139531116342124698),(1531,2515266397298923009767857142906908),(1532,68727262109756),(1533,53881371811887),(1535,14955417426364607916704153666395979791),(1537,1135020366265188384),(1538,824252750724522122),(1543,12215058489),(1545,981863889644429391),(1547,100617059377297),(1549,6107168797),(1551,1053928081825947680),(1553,100065222270992),(1554,819734301045547040),(1555,4026982432),(1557,1062978719373934731),(1558,9298140877040802046033),(1562,819741997626818590),(1568,101),(1570,10470228001),(1571,981884780364947479),(1572,3758489631),(1573,1026919682966642856),(1574,50032946708506),(1583,62126098341920),(1587,10470162465),(1588,63228025741338),(1591,852023),(1592,6577315878),(1597,113261912113209),(1598,819754099772031033),(1610,265729972281516046),(1612,8855491099955487432747),(1614,131951596797985),(1615,10604445729),(1618,1135020366264770638),(1621,76473450479738993033724076),(1623,1135020366264934432),(1625,9298212957725321977899),(1629,4612213001713177305168),(1634,87421711687819),(1637,1080983764584841264),(1644,9298212968720438812710),(1647,1135009371148206112),(1651,1053944579131260967),(1655,138553096110112),(1657,62125561430054),(1660,102264782405665),(1662,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207fc4e30c5d 0xcac044410381ca 0x4a64028790820f 0x20120a3c47f0981) (w 0x2d2a0abc72b15ea 0x1b143bb870109d6 0x87c33441598efe 0x9bc14b8270835b)) (q (w 0x73e04283c08397 0x220e8c0851075 0x2144d64009810a 0x7c604283de83df) (w 0x287a106c0851171 0x21444b4255810a 0xa5e0428b3084b7 0x176a152c08516c1))) (q (q (w 0x21423642ad810a 0x4be042812e867f 0x11da1cac0850789 0x21400643b9810a) (w 0xef6042897a801b 0xfaa1e0c0851895 0x2144b543c5810a 0xf6e0428b32879f)) (q (w 0x2eca1efc0850e25 0x21436143eb810a 0xfd60428af887e3 0x262a1ffc0850b15) (w 0x214096446d810a 0x8c60428230825b 0x44205ac0850169 0x2140604111810a)))) (q (q (q (w 0x2b606880ac810b 0x182a060c1c715fd 0xcbc05689570a66 0xe9a068c6db015b) (w 0xda404241c7861a 0xcac1d38c270506 0xea41d684ba861b 0xfdc09e81b6865f)) (q (w 0x5c20dbc1ed0806 0x16f21d4c0730236 0x10cc4fc43ad8772 0x22f21fbc985081e) (w 0x70416e440389ae 0x2a2c4a4800c8383 0x18aa219c2350ba6 0x20d436d447789ae))) (q (q (w 0x10c326448389c6 0x1fa450283151702 0x30b43ea44c1865e 0x132e28989470a1e) (w 0x2be40280af0efd 0x92c1458287135d 0x6460c8873c899b 0x143c28984eb0d39)) (q (w 0x1eac63d8804899f 0x71c3bc898289a3 0x296c03e8273035e 0xa2c4db41c7865e) (w 0x1d4318427389a2 0x1e4203dc32f00f6 0x9d410a834506be 0x28c17287dd00f6))))) (q (q (q (q (w 0xc4c18788a70566 0x1d443bf88ed165e 0xda426882730f82 0x28143bf4273860a) (w 0x2ef4172863889a3 0x9ac0388313061e 0x229c142828709a2 0x1dfc3a887c1060a)) (q (w 0x1312268c32f165e 0x9ac26044c58346 0x3740b983a700ee 0x13562a286048983) (w 0x22aa26cc8111339 0x6d463842398472 0x2ef40fb44eb835e 0x144c287845b0752))) (q (q (w 0x13641ff44f1865e 0x1fa4084843287ff 0x2414b8aa48867 0x13de23783a289b3) (w 0x94c1a882691929 0x11bc38787910e56 0x81464a44fb8306 0x94c15c824303f6)) (q (w 0x5bc1a7835109ee 0x1e4439587c10ea2 0xcbc0c1846f0e1e 0x4d4084809d0552) (w 0x1fa204ec12b027a 0x4d439581090306 0x27604e877f0256 0x11bc1b88bf30fa9)))) (q (q (q (w 0x274395818f184e 0x13720c1c79105e6 0x1d14179809d127a 0x816179809d17e6) (w 0xe8c0c08a6d1939 0x2cbc10287d506e2 0x1dfc0c183070f22 0x15a420a41838552)) (q (w 0x13840c1800705a2 0x146c005809d05e6 0x1c0c182d1082a 0x276179809d0016) (w 0x60e25f843f0a25 0xc02102cb2f0755 0x27604e80070002 0x94e3958b8d1409))) (q (q (w 0x1f321d5c0070021 0x60c0b9443f8a2e 0x1386008877e8307 0x1c24a846f184d) (w 0xeac09087450efe 0x11bc56243ab939a 0x666194819888df 0x203c090818108dd)) (q (w 0xd0c1d586f302fe 0x642237c00709c2 0x4e401741918652 0x664270c3a70273) (w 0x7544e586d307c2 0xca40c883130e1e 0x2c406483ab0de6 0x2c623780ed0efe)))))) (q (q (q (q (q (w 0x143c3ea85fd100d 0xb4c076cc9d128e 0x2c43c8809d0f6e 0xb4407641918756) (w 0x1c0c8806101f6 0xeac04e87b70016 0xba005c0b10f22 0x2c9a04ec32f0a72)) (q (w 0x1dfa058c3f9134a 0xcbc43f40ed8fd2 0x66619786368323 0x18f2001c32f0005) (w 0xcbc31f43e1865e 0x13f6197896c88df 0x1a0227cc32f09f1 0xcbc41e44ff865e))) (q (q (w 0x141619786828a03 0x18c2283c32f0cb1 0xcbc31a4509865e 0x147e19786fe8a3b) (w 0x23da294c32f1479 0xcbc3a7452b865e 0x14be197898c8a5b 0x11ea299c32f1725)) (q (w 0xcbc5ce447b865e 0x14f61978bca8a77 0x21ea2a4c32f1779 0xcbc5dc454f865e) (w 0x13d619784f48aa3 0x2ffa2abc32f113d 0xcbc2eb4559865e 0x15a619789828acb)))) (q (q (q (w 0x7722c0c32f1451 0xcbc5c841dd865e 0xc76197831c8b0b 0x622c5c32f16e9) (w 0xcbc24c4019865e 0x163e1978aa28933 0x283229cc32f0a71 0xcbc0894591865e)) (q (w 0x45e19781168227 0x12b20fbc32f03ed 0x23b4189432f865e 0x98a256c77f005e) (w 0x1a40a7426382ce 0x6160c28c1a80d3 0xd260b883490749 0x18ca2c9c10f06a1))) (q (q (w 0x1cba208c411000a 0x29743ea459f831e 0x16ce28485008b53 0x1be144806f04e1) (w 0x19e220fc41f0a21 0x18e22dbc3d70846 0xe941d38381066e 0x325438245bd8ee2)) (q (w 0x170e48387870e42 0xe8c1a78321110d 0x24c104800c8ba3 0x299427d409384fe) (w 0x9fe1fe89fc8413 0x17b405f82b705e1 0x141c329836b0666 0x2fe0f2865f0a3a))))) (q (q (q (q (w 0x13342ae85310c15 0x7961b8836b0732 0x140419985ed0c11 0x219405385090a56) (w 0x35c28442b79792 0x1f043c8836b0c72 0xc2c0b742f18ea2 0x1cc235430b869e)) (q (w 0x141c284868d00ce 0xff627284e703ee 0x28ca273c5090c71 0x13ee5298813101e) (w 0x11ea283c18f0e39 0x256c38a8af51206 0xdd223dc3c9125a 0x8dc61541138226))) (q (q (w 0x13a44ce8794846f 0x7bc246451d89c6 0x138c45a41ef8722 0x116420f8444891b) (w 0x111628481f6883f 0xdac1b681f513e5 0x174e61388a7103e 0xd4410b821d0a9d)) (q (w 0x6e450a4217869e 0x2d0401745d5837a 0x23241cd8b588baf 0x9e613c802e8bb3) (w 0xba2edc6410a09 0xa8c017427d84fa 0x177e27188988bbb 0x18722f6c28b0ad1)))) (q (q (q (w 0x16b40df850b0492 0x15fc28f84ff0b56 0x32ec286451f8bd2 0xc94302851f08ca) (w 0x1ad2192c60b065a 0x38e0bc80e3198a 0x38c09181210d69 0x16640cb870d1276)) (q (w 0x38e0c0860f0c96 0x48e0cc86870809 0x15820bcc4f10fd9 0xba0cbc0490096) (w 0x62c01741998452 0x8a6545802e8317 0xe8a202c48d0a1d 0xce428786090c26))) (q (q (w 0x10ce219802e891b 0x168a286c8e70e39 0x88c284432f865e 0x1e9439f85b68a3f) (w 0x6c0c1850f0a26 0x12f40b781730086 0x754189401b897e 0x1c844d58722897f)) (q (w 0x7e434a85008aff 0x144c1ee84ef08b6 0x12c48341f98a1e 0x158c028807302e2) (w 0x144c06d83dd08b6 0x1461e489bd0a1e 0xf763c3878b0e72 0x13ac52e87c100a1))))))) (q (q (q (q (q (q (w 0x1e244a387948b33 0x251c3ac832e8b6f 0x2bd4044872a8bdf 0x17ce06e80fa8be3) (w 0x17d656a81950e5d 0x24022fbc9ab1825 0xcbc3db45f987f2 0x1f742de45fb8ea2)) (q (w 0x1e0c40487948bff 0x6bc13a46018f76 0x2cd428646118362 0x184e16f825a8a1b) (w 0xc9230ac7790ac9 0xe44564461d8a82 0x15840454391858a 0x1c741b88c348117))) (q (q (w 0x1dd43bc81f88c43 0x74c23786a483f3 0x1c040c287768c47 0x144421e84d2830b) (w 0x18d614189e28c63 0x4745828637874e 0x1e2c27887728c7b 0x148405887bc8c7f)) (q (w 0x58428446438d4e 0x1de43be850107f2 0x152432146458752 0x139449c864502f2) (w 0xea40fe89370c62 0x13960b8807902de 0xdb40fa82230639 0x229c1578a3b01b2)))) (q (q (q (w 0x31ec3f688151192 0x1e1c51687a90eea 0x88e0b387a50e7e 0x1e1c3ba8b350f5d) (w 0x2c144818794863b 0x190e18687728c63 0x3dc430836d0635 0x278218dc50907c2)) (q (w 0x191e244811d0a86 0x10b2325c32b119d 0x10b623a82a31412 0x19ba326cb050111) (w 0x14942d643e187c2 0x19343c846538a46 0x116427985108c9b 0x1966320858e88b3))) (q (q (w 0x12a412a43318662 0x21435b81cf016a 0x213404340b5877e 0x1e0a043c7950e06) (w 0x192a32dc99b114e 0x197e3c1864b857e 0x5bc05285e5138d 0x19042a885090a0a)) (q (w 0x1dc038836d0c72 0xccc19b846108ca 0x201428985ed1706 0x199603e85ec88c3) (w 0xc8a1e2c3c513f1 0xcdc4f943238b12 0x148c29289348ceb 0x13bc125852e8cef))))) (q (q (q (q (w 0x248403985488cf7 0x152627c8501192a 0x4241f985c702c9 0x11fc10f8255041a) (w 0x171e06c817284ab 0x1a060b781090eb9 0x1a0e0d78cf30ea1 0x18a42ca82c518f9)) (q (w 0xb7c1f546858c56 0xda41b786290e02 0x1a36236802e8d0f 0x1a3e613816b0f05) (w 0x125e3c484970f0d 0x1a5612c82e110c9 0xba34bcc1f0f69 0x1a5c34a869b8206))) (q (q (w 0x6160c2849704c6 0x58400985090d4d 0xfe41d480010162 0x1e3c3b98691126e) (w 0x2c63c487390f0e 0x1c41eb83930889 0x143c40a85a30912 0x1443d143938a26)) (q (w 0x14601783930e86 0x241ab82fb063d 0x8fc02881ed05ea 0x138c4ed8001000a) (w 0x36c064820f0a1e 0xc641ff801b01aa 0x1dd417c84e480a3 0x61405880510eee)))) (q (q (q (w 0x1684306831907fe 0x1abc3a586c680a3 0x2c63c38773023e 0xa8c1d2808105c1) (w 0x59c2e1846d0506 0xed42c4856b07e6 0x2abc0dc40818632 0xa945f982a10256)) (q (w 0xc8c45b899d0952 0x2adc45580810a06 0xc641da8589046e 0x4ae1b785928103) (w 0xda45f9810906a1 0xc8c45b862b0952 0x20409587010a06 0x15ac10a83f30162))) (q (q (w 0xc642c483b51156 0x78415b408180a2 0x87c441893903ca 0xd243868709050a) (w 0x43c08c841f0c22 0x1a52058c25900fa 0x2c40b387a914c6 0x2041ee869b0163)) (q (w 0x7960028000830b 0x96408484df0832 0x145c45683748543 0x11fc15087a9043e) (w 0xda43a442a19212 0x12a40f78629079e 0x24244ed833b076e 0xa8401742b78a06)))))) (q (q (q (q (q (w 0xf740c28503056e 0x61602883bf0102 0x4ac121891f0ce9 0x2bcc08784630402) (w 0x1de43ba87010162 0xd2c2c240b18e6a 0x15cc32a8375066e 0x1784314862506d2)) (q (w 0x173c2e482c10572 0x2c4281890908fe 0x1de439a877d0d32 0xefc04083dd030a) (w 0xc34028c5a100a2 0x1c1c38481788103 0xabc5d382e10362 0x2c613184971192))) (q (q (w 0x280c188824317ed 0x18fc4538c2701d2 0x1e1c3c78b050d22 0xc1c3c4878b0e72) (w 0x1392058c0b1029a 0x107c2a4412b823a 0x24e42f2806d031a 0x1d0c3d888470ba6)) (q (w 0x1b615f83070256 0x6b20bcc2230f45 0x4ac03687b500fa 0xc1c0588179060e) (w 0x2c6582840480db 0x34c273412b860e 0xdb40ed81e304fe 0x207c28b809706d6)))) (q (q (q (w 0x1bec3848be5184e 0x2e9c15f83070e1a 0x1784227862882f3 0x616484847f0b9a) (w 0x61428181790e09 0xefc09582bf174e 0x1834028808100da 0x147428740518b42)) (q (w 0x2adc000886b001a 0x20a42078789076a 0x1b602886430632 0x21ac006893d1339) (w 0xc641da8ab70002 0x103c32387768103 0xc3404083191052 0x23d2036c05100da))) (q (q (w 0x11d4469845111d2 0x39401785390d8e 0x1e3c39c878b0002 0x1b402886910162) (w 0x156c0b085808103 0x1fb440a80170ac2 0x5e62a184508257 0x14469833f0836)) (q (w 0x1b402881858002 0x5e61f98178831b 0x1df434c8c4d0256 0x18340c6877705f2) (w 0x20403680510b42 0xcac06e80968257 0x2d72095c0810256 0x7bc0d380c7006a))))) (q (q (q (q (w 0x12ec378847f05da 0x23d41e189170b2a 0x234c22982ad03a2 0xbc29c86d108ea) (w 0x1d34000800701ca 0xd60b3877d0f7a 0x154431c821b11ad 0x18e428f855e818f)) (q (w 0x31c2c2836d135e 0xccc19b80db01aa 0x108c62084050d02 0x183458685130a1e) (w 0x192c0bc80350b42 0x14403680810256 0x1ce43c5832e806b 0x1cfc19740518f12))) (q (q (w 0x1a742fd8a5d00db 0x20601a820f0a26 0x12644d18af309f1 0xccc2f283f30fc2) (w 0x1fcc22884650a82 0x115c21185fb0112 0x31e10785130a1e 0x4742a887b10c71)) (q (w 0x183406380808257 0x1292028c051006a 0x115c4fc4081806a 0x15ac2b985ab018f) (w 0x1e442a08081081e 0x20601a80510632 0x1ba20c6c5990f55 0x138c06783210222)))) (q (q (q (w 0x1664287801b1152 0x1cfc23040cf8002 0x446289845d0f4a 0x33c52e8c7b0111) (w 0xd40c68111005e 0xf0c51b40818102 0x103c2a588a3041a 0x33e2a189f88113)) (q (w 0x20602880890101 0x1fcc0a685e509f1 0x50421184651882 0x6341f4850f0a26) (w 0x59c0088005000e 0x131c01a80810c1a 0xdb4178408980a2 0xe8c501827f01b2))) (q (q (w 0x2cbc3bf8517012e 0x2fa088c7ab0f9a 0x237414882950042 0x27142d8894f04fe) (w 0x1a64249893908ba 0x1f843be87750ef2 0x129408881070a82 0xd4040808904e6)) (q (w 0x9b410585608043 0x2e0c199833700e2 0x4a42f68abb0926 0x1ce43c787910d22) (w 0x3f44d740898f16 0x4242488a4b099a 0x108426d84df08fe 0x140c2b0855d07e6)))))))) (q (q (q (q (q (q (q (w 0x1f341048c990a2e 0xd4a05fc60d0ea2 0x154428482470582 0x149432086390d5a) (w 0x1c42a08abb0fc2 0xdb41a48927066e 0x2e0c145880506d6 0x3940178089017e)) (q (w 0x131c0b380110026 0x339c51d40898872 0x1344597877f005e 0xf0c51c40bf8822) (w 0x41c07ec699129e 0x84044864d017e 0x8602880350102 0xd601782a302b9))) (q (q (w 0x14618f81d518e1 0x47c35783ef0dad 0x1f41f989068103 0xc64040802f13e2) (w 0x1862040c001000a 0xdc44cd861b0cf6 0x24e404085e308b2 0xa02040c5a10aaa)) (q (w 0x186c30c833709e6 0xdc4411899b0ee2 0x1cfc3d788e50113 0x2062d085550102) (w 0x27cc31c8551123d 0xdb40f181f503be 0xafc613881f06d6 0x2fe3c187c90eb2)))) (q (q (q (w 0x186439a83370501 0x11641b888230ee2 0x196c05f85e3166a 0x16841ee8081063a) (w 0x1e22040c5550042 0x2fe3ca8947019e 0x4463dd87c90bdd 0x13cc12587430b05)) (q (w 0x143c30c8bf9066e 0xdc44cd88230ee2 0x2fc06781110bc6 0x2042d080210aaa) (w 0x1e444c787948103 0x1ebc1ae8110817f 0x44618c87d514ba 0xdc45fc87f30f6d))) (q (q (w 0x81c30c41418bc6 0xc641fb818d1336 0x4440a085e306e2 0x2060108081017e) (w 0x14442bd811708d5 0x14cc2c785bd013e 0x19bc338866b0cfa 0xc1c318409f8cda)) (q (w 0x172c055809f0586 0x17242d0877109aa 0x1e5434880bf0bc6 0x27e3c587390f1e) (w 0xd2435382850b0d 0x2fe12c807d0aa2 0x2fc3d7847508a1 0x158436b842107e6))))) (q (q (q (q (w 0xbc659853915a6 0x168400080130206 0x1f4428b87590f92 0x84040809f0cbe) (w 0x2263a68088817f 0x46408a81b309cd 0x57401788651792 0x1864292824b0112)) (q (w 0xe8c1418333066e 0x168400080131336 0x13542ed411186e2 0xcdc1bb87790e6a) (w 0x13cc277832b0666 0xdc428783a30112 0x2fc2f181110bc6 0x84040809f0b42))) (q (q (w 0xc4075802c8113 0x430583390dee 0x31bc3c140bf8a82 0x1b5c0ea83c3017e) (w 0x150447d8493129e 0x2fe3e887d50a2e 0x1fda088c2070f99 0x92c088816b09aa)) (q (w 0x143c30c84f309de 0x208c0fd85e30ee2 0x22405f83711336 0x860408021013e) (w 0x1c2428b821f17b5 0x172040c70d0df6 0xe6455c85b1049a 0x1762a08333066e)))) (q (q (q (w 0xce437986ed0dba 0x27e27f86aa8113 0x18f205cc5650171 0x2e43c480210552) (w 0x207a05cc0210f16 0xd1c06c812b03b6 0x309c04b824906d6 0x4743a188a70656)) (q (w 0x2fe02e8804812f 0xaa417c41119706 0x25e01080b9012e 0x1e5401082a90161) (w 0x2e612d84528163 0xdb41e380f708d5 0x1a2c31c85630976 0x137439a855108fe))) (q (q (w 0x37406d8333066e 0x101462084e30846 0xaa4289850f0eba 0x3de01085a10212) (w 0x103c081809d08d5 0x158c25d87af078e 0x13f43c1847f0d26 0x5b406e84dd09be)) (q (w 0x143c3ae84e30846 0x1f242d081090a26 0x2c408c80f70eb2 0x1854597409d812e) (w 0x13e425186090552 0x137423f84bb07ae 0x1d74271842301ba 0x131c289850f1882)))))) (q (q (q (q (q (w 0x25c08480b1021e 0xaa204bc09d0042 0x115c47a409d8042 0x3de000851311a6) (w 0x3e2081c3e311e9 0xf240398c4d1272 0x1fa43bc87350eea 0x5bc0b88017188e)) (q (w 0xc6a07cc0210552 0x40c412406780ce 0xf541fe41038b12 0x106c28785131096) (w 0x11442298103021a 0x1cd403386c508ea 0x311c3f480d50ef2 0x5bc0b8801701f2))) (q (q (w 0x3e601085a10552 0x1fa4086c6150efd 0x2c407c8021021f 0x1802058c09d012e) (w 0xba058c0b1013a 0x3743b940e581ca 0x24e424f85b281f3 0x59c63d8a6100e6)) (q (w 0x153434240738a1e 0x1df42c283690d0e 0xccc19b807313f2 0x101422b84e30846) (w 0x19c36285130a1e 0x1fa406a87790e6a 0x5bc07c8171002e 0x84058809d012e)))) (q (q (q (w 0x25c04e8021021e 0x19c06e878280cf 0x19e04b809d02de 0x42c7801308dd) (w 0x46c0f1855680e7 0x2c143f48b81119e 0x25e01087890ee6 0xd3c1a880d50c59)) (q (w 0xcdc17c877902de 0xdc432d8823166a 0x843b8809d012e 0xc4204bc0670c1a) (w 0x16f2058c67f16aa 0x1c429e85091262 0x12c09140718ee2 0x36c2238449083a))) (q (q (w 0x149c292861881b7 0x5cc053855881f3 0x19fc5aa41158622 0xe8c1888381014e) (w 0x8403380dd022f 0x2c143b987390f16 0x2743b987e9013a 0x14ec1eb84ba8237)) (q (w 0x5b426e84fd08fe 0x143c289875d09c6 0x42408c8b350e6a 0x27408d837101f2) (w 0x18b204bc067012e 0xd440b783330146 0x3e404b830b069e 0xdc44cd83a303f6))))) (q (q (q (q (w 0x8601080670236 0x2c52033c2df116d 0x4241fa40978546 0x25445f9409d8fd2) (w 0x46e1fc89068233 0x8208ec2a90961 0x18442b44021831e 0xc9c14a83a68247)) (q (w 0x1e603c85c68257 0x5061168c170019 0x22ac655824f0109 0x4540b7408584a2) (w 0x162449488a4822b 0x144c4a3869c829b 0x15e1e1805682bb 0x9a0b3c1b50c45))) (q (q (w 0xb8c2ab402788ea 0x77c03b83150626 0x5b60b781730086 0x1e420c6c4cb0519) (w 0x28ca0d6c6c711f6 0x144a0dac80f090e 0x1bf444641d18dfa 0x2e1c0ae85a883c7)) (q (w 0x239452a415d8a1e 0x7d65c3850e83df 0x7ee207847d08a1 0x143c28980c71519) (w 0x1b1c0cd8786818f 0x158c374419b8dca 0x37c0b34201930e 0x79e0f3802e82cf)))) (q (q (q (w 0xba103c235005d 0x7a401741ed83da 0x826132823c83d3 0xba105c233005d) (w 0x9dc017420d853e 0x88e463802e8437 0xc0a119c8c3005d 0x2a1c017423584ca)) (q (w 0x91e542802e847b 0xba126caa7005d 0x1ffc017424f95ba 0x98e58d802e84a3) (w 0xba13bcb23005d 0x19cc017427f9566 0xa36570802e8503 0xed2148cc17005d))) (q (q (w 0x994118429584ca 0xa7e17a802e8463 0x1942150c56f005d 0x99404242a384ca) (w 0x4be097802e810b 0xba15bcbad005d 0x9941e842df872a 0xb8e1328a3485c3)) (q (w 0xba006c00d005d 0x2c4c01742ed924a 0xbd63b4802e85e3 0xb2a115c22b005d) (w 0x9943a942cb84ca 0x336066802e85f3 0xba00ac015005d 0x2a240174303917e))))))) (q (q (q (q (q (q (w 0xc561d9802e8617 0x11e218dc8b1005d 0x21ac017432384ca 0xce6538802e864f) (w 0xba19fc3df005d 0x2abc017434792ba 0xde01b802e8693 0xba1a5c3f1005d)) (q (w 0x99402d429b8536 0x1ae132806a80b7 0xba1a9c76d005d 0x56c01743578d5e) (w 0xd76132847282b7 0xba0f5c1eb005d 0x13401743779552 0x47e08f802e809b))) (q (q (w 0xba1c9c8cd005d 0xb64017439594ee 0xece243802e85b3 0x12b20dbc1b7005d) (w 0x1434017426584ca 0x24e049802e876b 0xba11bc237005d 0x9c01743cf89f6)) (q (w 0x5060a0802e804f 0xba0dac1b5005d 0x10b4017422d845a 0xbe04b802e87a3) (w 0x1c9438a861d0e5d 0x2640128a50812f 0x2fec17f8166804b 0x841838ab08133)))) (q (q (q (w 0xbc43a830c82cf 0x177443a402f8b12 0xabc084830d016a 0x15b410a802f07fe) (w 0x8438e8319052a 0xeb2017c1670b12 0x2a8443a8391157a 0xc3400780670b12)) (q (w 0xbe0108167005e 0x1cbc1b880970745 0x8431040678e3a 0x21d423a89f8812f) (w 0x10942974097812e 0xde412585e90a8a 0xe845fc892d0c16 0x25c3918ad506e2))) (q (q (w 0x1c743978af50aaa 0x16ea04bc0210e56 0x11ec22b850b009e 0x158c29f86090942) (w 0xe8c1d0828318de 0x19c39580970e42 0x2bd4017872f06e2 0xbe01083070e3a)) (q (w 0xac0d18afb0a25 0xa0c13f8bf102fa 0x22a43c8404f874e 0x25e183830080cf) (w 0x28ec1d381d50271 0x59e0d083ce8273 0x19a09cc32b0271 0x31ba033c307160a))))) (q (q (q (q (w 0x13c465424b8a82 0xcac083800b09ee 0x13e01783070766 0x6040da88130039) (w 0x13e0178307009e 0x13dc13281a31329 0xcac1838c5f00d6 0x1a820dac04f005e)) (q (w 0x22a4005827f9026 0xcac0ce803b0302 0x6d601781b5164a 0x1eac13285970131) (w 0xc1c03388a911da 0x25c0da804f0656 0x40c229404f8aaa 0x319c32e88ca812f))) (q (q (w 0x67401d83531026 0xda4488403b8302 0x2661418471074a 0x22dc41284e31281) (w 0x182430585e10a7e 0x6d623a8096833b 0x676027832b0339 0x11542a985670b71)) (q (w 0x734469802b03d2 0x75418980c902fe 0xa0c426891917e2 0x13c0ce88a70746) (w 0x226a1c8c02f0656 0x28ec1e186a503a6 0xa1c1b584530c82 0x229c1d18475050a)))) (q (q (q (w 0x1f2443381df0dae 0x74e19587950eb2 0x1b1c23a89f90b6d 0xe440e9882310ce) (w 0xcac027819d0aaa 0x42c2a3860a83a7 0x1e2c3ca87870b1e 0x27ca1c8c32b0e72)) (q (w 0xdac1f78c6f0a8e 0x1ebc45383a30492 0x13c2d087590f92 0x6740e983910656) (w 0x74c1c8832b1046 0x37c2a743cf833a 0xbfc0ef8313103e 0xa1c1b8831d0f92))) (q (q (w 0xf3c45383a3050a 0xcac0ce83070722 0x4240bb41d383a6 0xee1d9803a85ff) (w 0xbfc0f98345042d 0x207c18980c901be 0x1f240ef860b0a8e 0x7ce19581810f2a)) (q (w 0xc761c082850741 0x207c18980a30c76 0x240c30485470bd6 0x1ce43c581df0c16) (w 0xbfc10b43458656 0x77c18980c901be 0xcac10bc3a1050e 0xcac305852305ff)))))) (q (q (q (q (q (w 0x7cc1a283710723 0x74c01d8181033a 0xbe183802f009e 0xee29385210b95) (w 0x272a027c10902e9 0x67c40986c71062 0x5d60c08cf904ae 0x29342b585b50501)) (q (w 0x9a0cec40f13f2 0x25e40bf40278bba 0x6941a941d39112 0xa065fd878684af) (w 0x7721a2c13507e9 0xd3c157839d04da 0xec0d789590212 0xc4406480d71476))) (q (q (w 0x69407840d7857e 0x77614585ac835f 0x7420bac1750a0d 0x29743d442af8042) (w 0x3242ec43538f9a 0x6040be817b0212 0x1d0c074873e8743 0x6c434143b38362)) (q (w 0x12ac06182ea879f 0x30e2818bf302be 0x14b20afc4bf0445 0x31bc30484230946) (w 0x9241b5850f0a26 0x1d4459788a7184e 0x88e0338307020e 0x324017832b02bd)))) (q (q (q (w 0x57e0c0817b02fa 0x88c18380211402 0x3274529827e85d7 0xbac3a2872b0016) (w 0x2e11181810042 0xbfc13fc39d0fc5 0x2c558824b0f82 0xc1c111818101c6)) (q (w 0x2e017802100ce 0x2dec23a802508a5 0x2c31a88a6804b 0x5d41838b0500cf) (w 0x14fc5bd8aaa82eb 0x3c63782b10bba 0x173c23f806710ea 0x1ca420985e10a2e))) (q (q (w 0xbc005830715ea 0x88e0ba82bf0042 0x5d41d0813902e9 0x2bd420241398446) (w 0xac619580668447 0xee41dd86b90b89 0x182c29f85bf08ae 0x3c2ee8027173e)) (q (w 0xbae0718af510ea 0x5f40bd8a9314dd 0xc1c158818105d6 0x2c0108187005e) (w 0x2bd403341398272 0x2f22033c021060e 0xafe39482bf1166 0x2e7c1f989971219))))) (q (q (q (q (w 0xda45bd855f10ca 0x18943148abd0ae6 0x14fc2f082bf086a 0x21d40078c6f0c12) (w 0xc1c57a80671542 0x4e4394871d043e 0x19e01780210016 0x1b1a15fc32b0809)) (q (w 0x67c44d8281028a 0xbc00580d70d22 0x644142826e81af 0xb9c05180df0c76) (w 0x18242a3881f0626 0x1ce43c58c6f03be 0x6041c841458656 0x35c0a280e304fe))) (q (q (w 0xbc15f80e300ce 0x200a033c32b0272 0x2d3206bc219050a 0xc3c189837d050e) (w 0xde209cc3a3074e 0x27cc23d857d0a16 0x7fc30485eb0bd2 0x20c6378821173e)) (q (w 0x2bd438a872507a2 0xc1c55088750b3e 0x57c07181810b42 0xac401780670016) (w 0x1422005c1750042 0x1f7418980170086 0x77c3348865057a 0xdc41848a67056a)))) (q (q (q (w 0x167c57a87150e4a 0x7ca00bc21f060e 0x60410b404380ce 0xdc407c8309073e) (w 0x5d400580170086 0xbc07180670042 0x7fc137400b8562 0x5e19681d70c16)) (q (w 0xa0c454805d0749 0x1c5439280110816 0x84005871b0e56 0x9dc17d8092805f) (w 0x18a4465846703da 0x5f40a981550242 0x23c205404382fe 0x103c0fd89f90c66))) (q (q (w 0x42033c34702fa 0x10c033808392f2 0xc6418a892b0616 0x2c066834702fe) (w 0xbe2aa860d005e 0x10e39585f50e39 0x1e0c3bb84e90329 0x19e00587730efe)) (q (w 0x102c12381a90125 0x68c09088cb03da 0x5fc041817f02fa 0x10c1508067068e) (w 0xc64010802f07ee 0x2c34d871a805f 0x3f43bf40438042 0x42033c02f0016))))))))) (q (q (q (q (q (q (q (q (w 0xbe017806701ca 0x8400582a90e35 0xaa40664067805e 0xbe017800b00ce) (w 0x42033c00b0199 0x2c25880838122 0x2dc0bd402f805e 0x2c010871a811f)) (q (w 0x3da049c00b019a 0x266c39740b78b12 0x42058283016e 0x8438e8093005e) (w 0x26434640438086 0xbc0498589012e 0xba04cc0930d36 0x404940b7833a))) (q (q (w 0x112c24489e081cb 0xf44cd824f0f76 0xc9c4bc828302ce 0x7b420588d306ae) (w 0x42401785b701ca 0x5fc18c8099016e 0x1a6c0498043068e 0xbe04982a90126)) (q (w 0x12c401ec0910001 0xbe005802f0087 0x2f0c048c0bf0609 0x1cd43bc84b10efe) (w 0x1554017800b0ee6 0x2de5e181108133 0x1cac38e87150e4a 0x2e644bc40bf8042)))) (q (q (q (w 0x222072c0ef02fe 0x634035822f0c1a 0x5240be81a30342 0x1c00280ef02fe) (w 0x2fc18c82310022 0x1ae04c802f0aaa 0x8c420883450379 0x1ac1544089805e)) (q (w 0x1ae04c803d0132 0x1fc02388d70c29 0x6fc40c864911f6 0x7840ec836b06da) (w 0xc145e1828b04de 0x12c43bf8b6d0efa 0x2c3b987350ef2 0x1ac01780210872))) (q (q (w 0x41424e8100808f 0x3ac0d38505005a 0x443fa89b30062 0x1be432081d50aee) (w 0x2ea419b826f03ba 0x1d8c1b5836d0642 0x201410f85410ff6 0x1c94394828b1706)) (q (w 0x84395871d0e2a 0xb6023806b005e 0x1ef43c780b70f99 0x44023407f879e) (w 0x253449d81ac8133 0xfc67940b78252 0x27c448403f900a 0x10fc1ba80290072))))) (q (q (q (q (w 0xdc41b682b3007e 0x2dc10f835102ca 0x143c2898c410846 0x424017806b00fe) (w 0x26402380ef02fe 0xf402382a9005a 0x25c56a4029808e 0x144c28780cf08ae)) (q (w 0xaa2016c0210052 0x115c22883f311ae 0x87c005871b0a26 0x1c74017802d0e52) (w 0x130c362402d8042 0x1d840bb81a30342 0x25c3c140398016 0xa4289894708ae))) (q (q (w 0x2c01680890eee 0x309402786e2807f 0x1c041b7844d10ca 0xbc00587730072) (w 0xe406489908073 0x2c016803f0efa 0x196c14180248073 0x1e0a012c1b50346)) (q (w 0x309452283691222 0x94063403f8d8a 0x96469803f036a 0x150c2288b7911e9) (w 0x234c0128b6d0efa 0xbc00587730072 0x4012c02d0052 0x16dc5cc805a8073)))) (q (q (q (w 0x33c24d845709c6 0xe401485130a1e 0xfe012802f005a 0xdc436b85350ded) (w 0x74c2e88b990342 0x114c4fc81030056 0xfc084817d005e 0xb401c80ef02fe)) (q (w 0xfe2a180250052 0xaa407b869111b5 0x115c22883f30f1e 0xa401f80250a26) (w 0x49c12a8826808f 0x10e40c282a9098e 0x17441b7845111a6 0x12ec0bf81090056))) (q (q (w 0x11c2a184530786 0xb401c802901de 0xb5c017803f004a 0xfc2a1845111a6) (w 0x2c02180390052 0x26a014c2af004b 0x2b62016c0250016 0x4446f88a91276)) (q (w 0xa401680250a26 0x25943bb402f94ba 0x255437940398f06 0x445cc893b1016) (w 0x1e44016851311be 0xa601780250052 0x2cc0a0823f04f1 0x18c002829b023e)))))) (q (q (q (q (q (w 0x2c25880eb0062 0x1bf400881430302 0x12c464f8aa110ea 0x8401280290016) (w 0x6044c98010805b 0xa4016800b0962 0x242a1805e8053 0x1c14e8029067a)) (q (w 0x1c6c01880eb00c6 0x14cc498402d8016 0x266c3b883711132 0x1c6c0168000805f) (w 0x1c6c15480210016 0x18da016c00b0042 0xa4016803f9752 0x69c01f402d8042))) (q (q (w 0xb60108029005a 0x1afc01283ef0e41 0xb6010802d007f 0x2c38d8035007d) (w 0x143a01fc0210052 0xa14320893909ea 0xe8c1d28333066e 0x1c741b787250e2a)) (q (w 0x1be401280210e42 0xb6010803f005a 0x21d201fc64109e9 0x8438d8029006a) (w 0xd42021c02d0016 0x9c4483839d0096 0x193c001821d00ea 0x26f42b180a501c2)))) (q (q (q (w 0x1c6c00080130016 0x1c8438a871d0016 0x84021802d004a 0xe0168c9f01ea) (w 0x860148c0f13c5 0x5fc09a83ff19dd 0xadc60281b9098a 0x7b42eb8319004a)) (q (w 0xc5f882570042 0x2c02016c0290bba 0x2fc411e823f05e2 0x7344e540438052) (w 0x98c1158afe808f 0x7b41488adf02fe 0x175c2ee804317e2 0x11c67780030052))) (q (q (w 0x840f6802d0086 0x175c12b85dd17e2 0x5fa010c0290006 0x3014513800d0806) (w 0x20a44558237029a 0x9411e858907fe 0x1d72016c0290006 0x300c093804384be)) (q (w 0x944be4047804a 0xc640168047808e 0xb6001802100ce 0x12e3d483ef0da1) (w 0x28fa027c2b300a1 0x400281ed047e 0xc0338029047a 0xc0108047005a))))) (q (q (q (q (w 0xb619984cc8043 0x291c380873d15e6 0x3a421083f30eee 0x1df45b68ad30ac2) (w 0xbc3c182950d32 0x1cd43bc87751272 0xc64014800b0ee6 0x24ec000402f804a)) (q (w 0x1cc4aa86f6808f 0x6c410e82c1194a 0xd441a78c410a1e 0x5fc4268cdf0212) (w 0x21400080ef1732 0x11c01283190052 0x17e541800080a3 0x2140288c03024e))) (q (q (w 0xbc01283190052 0x1bc2028c0030042 0x18e3c7870d089a 0x202033c94d0809) (w 0xdb41b786d904f6 0x19c0b288650572 0x2e640bf810900c6 0xa42d0800101de)) (q (w 0x18a033c0470c1a 0x213466f810910ca 0x40778b9902fe 0x1b1a023c04700ce) (w 0x18e012878707de 0x19e36881930e19 0x1ae36581930e09 0x1cf41a68321009d)))) (q (q (q (w 0x1bc35e851706de 0x94033821f00d6 0x10645238063009f 0x94000800501de) (w 0xa41df802f008e 0x66c09381628053 0xfa2031c025010e 0x3bc031804f024e)) (q (w 0x40148005000e 0xbc0128051008e 0x2014c0030042 0x5f2023c02f01ca) (w 0x1b2a027c0ef0342 0x17dc02786e90a6a 0x11c00085130296 0x94010802f0052))) (q (q (w 0x13fc49840218006 0xbe370801c8053 0x2c01084b10006 0x1dd409381188043) (w 0xe001800b004a 0x122c264807b0891 0xf2428784bb03ee 0x1de439a87771272)) (q (w 0x11e00580250eea 0xc3c183c903f1 0x1dd40108047098e 0xe0058093004a) (w 0xa1c1428333007d 0xdbc57983a30a1e 0x1de439a851308b6 0x1c0404980250eea))))))) (q (q (q (q (q (q (w 0xe00587730006 0x47400180210551 0xd0c001c0210016 0x2cbc4808c7a8017) (w 0x103c5508003094e 0x7ac2b8896307e6 0x8600182070632 0x2cbc0678a5d18f5)) (q (w 0x81c4b18aa1094e 0x2a841d240258006 0xda419c81310506 0xc103835f06ce) (w 0x9416d81ea807f 0x860018021007e 0xa5c2d7820d11bd 0xc1418015007e))) (q (q (w 0xc2c2b98279081e 0xc0c0db81eb0ae2 0xc01082070632 0x214a010c0210552) (w 0x13d2012c0030176 0xfe4e284410b16 0x140c5f986610a31 0x4c41c7825d0876)) (q (w 0xcac52140478006 0x13e3be87d1051e 0x1e0c3978759007d 0x22bc2b0894f0a4a) (w 0x26cc28b837501e6 0x158421e858a807f 0x1f5421f858f139e 0x1d443e087ab0e56)))) (q (q (q (w 0xa01fc03f0efe 0xaac00140518592 0x19e1c4800280c7 0xa035c3870005) (w 0xb44001406f840e 0x1d609f800280e7 0xa03dc13d0005 0x4ec001407f8262)) (q (w 0x21609b80028103 0xa043c35b0005 0x4cc0014089824a 0x25e1af80028127) (w 0xa04cc3630005 0xd84001409f86ca 0x2de1c780028167 0x89a05dc3670005))) (q (q (w 0x2c16340bf8016 0x38600582c2818f 0xa072c00b0449 0x66400140f385aa) (w 0x3de105800281eb 0xa07cc2d30005 0xe3400140fd86aa 0x40e1c580028203)) (q (w 0xa082c3590005 0x284c0014111908a 0x47642180028233 0xa090c3730005) (w 0x8ec00141258e62 0x4a650d8002824f 0x14a2098c2350005 0x2a6400141338016))))) (q (q (q (q (w 0x4de1268002826b 0xa09dc2510005 0x2b3c001413d8452 0x5064b18002827f) (w 0xa0a2ca810005 0x29fc0014149852e 0x54e5ad8002829b 0x195a0aac3850005)) (q (w 0xa8c001415f8016 0x59667e800282c7 0xa0a7c14f0005 0xb7c001416795ae) (w 0x5de24a800282eb 0xa0becb950005 0xf64001418585c2 0x64e1f68002831b))) (q (q (w 0xa0cac2ed0005 0x224c001419985ea 0x6764e480028337 0xa0cfc3bd0005) (w 0x270c00141a38596 0x6b648e8002834f 0xa0d8c2f90005 0x5440014015802a)) (q (w 0x6d618d800282a3 0xa0dfc4090005 0x129c00141cd8646 0x2f605e800283a7) (w 0xa0ecc43b0005 0xce400141dd95d6 0x66005801883e7 0xa0fdc33f0005)))) (q (q (q (w 0x103400141ff9586 0x82e005863a840f 0xa10bc5fd0005 0x243c00142198b1a) (w 0x87e20a8002843b 0xa112c4290005 0x26040014037806e 0x56e0ad8002844f)) (q (w 0xa114c00b0b21 0x4b400141eb83d6 0x8ae1308002825b 0xa029c0530005) (w 0xddc001418b8316 0x8c64a48002845f 0xa034c0690005 0xe4c001404d809a))) (q (q (w 0x8de1ca8002846b 0xa11dc2d90005 0x6dc001423f9746 0x91e00584c0836f) (w 0xa11cc2390005 0x1364001424d8866 0x45e00581168007 0x2c208ac00b0229)) (q (w 0x2c0b640b18016 0x2e005813882db 0xe92006c2330019 0x173a09cc243048a) (w 0x34c05180a50d32 0x4ce09c81328467 0x8c404c81030019 0x4f4006410380fe)))))) (q (q (q (q (q (w 0x4f608481398462 0xbf431742438fd2 0x140c4198bf30b36 0x93e03f80b703b2) (w 0x1854128c0dd0d01 0x6438742558c1a 0x93c12a877f165e 0x6601083010be2)) (q (w 0x9563c189430e01 0x3743c184310ef9 0x37408b42578d02 0x1f043ea8b2f0fd2) (w 0x95a08bc77f0ea2 0x842f8811702f2 0x6600c82150602 0x26e04d82510be1))) (q (q (w 0x26a0bcc20d0691 0x90c08640198032 0x64180860d0be2 0x40e08182548137) (w 0x6408182430be1 0x93c0a040198136 0x3104192409b9542 0x167c2a087e10207)) (q (w 0xc0404d84b114ae 0x51a04dc0210032 0xdc1e4886f01ba 0x2a8443a8b9f00fe) (w 0x6401084b101ee 0xcac188409b8136 0xdc05d80dd0566 0x26c550887500fe)))) (q (q (q (w 0x4200cc0190962 0x3dc1f4409b80a6 0x836008810d800e 0x742020c041063d) (w 0x41402080c902de 0x3d41068109010e 0x32ba020c01103da 0x54020820d00fe)) (q (w 0x64010809b0552 0x26e02980008083 0x10400881ed147d 0x5ac15440418032) (w 0x764059859f06d2 0x5ae550807f002a 0x3cc062809b173d 0x104071801502d6))) (q (q (w 0x137a00cc0210032 0xa9420c8a270d12 0x3dc0378067077e 0x234c46a81ce8043) (w 0x6e4530804184b6 0x87c23f82f305d2 0x146c18080f70032 0xaec16740f380de)) (q (w 0xc9c020800905d2 0x32c30f86a28013 0x10616282a5144e 0x300c2ee817915fd) (w 0x298423f82cf0082 0x6e4004807f020a 0xc0407b80f300f6 0x1bc00c82370a36))))) (q (q (q (q (w 0x2401282348013 0x2bd44ad8698804b 0xa0c1e183a70116 0x144c22b85c108a6) (w 0x7242a9806f042a 0x234c1d7859d07e6 0x1bc00382dd01fa 0x21c01281f1080e)) (q (w 0x1e00c82370012 0x1c03780870219 0x5d2003c009004a 0x3f40038073064e) (w 0x6407b8009010e 0xda43a481f2800f 0x22aa004c0970176 0xd2c48c402583ba))) (q (q (w 0x1c180800900c6 0x175c43a40078032 0x10600c806f0013 0x2e7c43783c9028d) (w 0x4bc01b80dd004e 0x327c550887500fe 0x6400384b10082 0x7ec18c81b6800f)) (q (w 0x1060378199031a 0x71411781ed063d 0x25c0128397028a 0x1ec48c81690292) (w 0xa7c0cf804100ea 0x26c003402580de 0x10640a683e88083 0x861df80f70042)))) (q (q (q (w 0x8f401080bd04f1 0x79c18f4021804a 0x3e40ce8aff0182 0x9407a80f707d2) (w 0x47c13c40758042 0x25fc059407580ea 0xa0c0b48a270292 0x167a03ac2a900ea)) (q (w 0x21bc010847f0526 0x21d409785dd0a2e 0x1d40718c9f1542 0x6401280410552) (w 0x102c11a4021800e 0x1c010807b1232 0x3ac0b784828083 0xe9c190831f0192))) (q (q (w 0x8d41d783b70676 0x424082821b0782 0x1ec04d807f1542 0x52414180250042) (w 0xefc0208a2702d2 0x400180070032 0x1c0208a2702d2 0x1042ee8c030032)) (q (w 0x8404d807f1542 0x1c15480070032 0x6649f8bf0800f 0x1dfa010c40107f5) (w 0x7ba012c68f184e 0x57a020c3b114ba 0x15d42bc87830256 0x81402082e50366)))))))) (q (q (q (q (q (q (q (w 0xdd4292803f004a 0x4942874025809e 0xfe1b48c270eee 0x9041e1895b0c29) (w 0x8ec0ba817910d2 0x1060ad860d007e 0x1bc0208b2f0809 0x2dc0bc81748083)) (q (w 0x13e5508875009a 0xc0402780070081 0x4040f483da8083 0x26405d81bb147e) (w 0x56c02081270462 0x308c27040418602 0x5d447d81e902f2 0x2982027c03f0476))) (q (q (w 0x24dc03c8939122a 0x1edc3bf87ab0752 0x13c3a887c10e56 0x13e0208301000e) (w 0x2e7c2e285f914ad 0x104003804f01c6 0x2a8401f404180de 0x10404c8007016e)) (q (w 0x13e0838be88083 0x10418085f1022e 0x80c0814075800e 0x167c52b85750a82) (w 0x1bc03a84b101c6 0x1e92020c1390082 0x2ba401c40758cee 0x56c02b88688073)))) (q (q (q (w 0x1e6037800700af 0x424306810f0be1 0x1caa03cc0790082 0x1e4027807b81da) (w 0x13e0208109000e 0x1bc4ad83c300b1 0x1c02784b11562 0x114c271808c809f)) (q (w 0xbdc665802b09a6 0xa0c51f81c50352 0x65404b81290326 0x15cc0ad803f036a) (w 0xc642b883f30ada 0x10400380570212 0x2c7451f402b809e 0x56c01f809700e6))) (q (q (w 0xae027802b000e 0x25c039893f147d 0x166031800c80af 0x12c42e285f31561) (w 0x8b402c809680c7 0x1665508875016e 0x4ec52b81d516a5 0x16602c81eb0a2a)) (q (w 0x53c035827d0031 0x1c02b8aa110ea 0x13c015806300b2 0x66020800702b6) (w 0xae3bb80e90ee9 0x181c28885e101fd 0x13e2b985a50b4e 0x15e3db80e90f55))))) (q (q (q (q (w 0x15c453832b009d 0x941a983750056 0x10410a806f020a 0x4da027c019000e) (w 0x229c38d40579142 0x4a4010809680b3 0x15c0278225007e 0x1c02080190632)) (q (w 0x11411981328043 0x940b7817101b2 0x15c01081e30072 0x10408480070632) (w 0x18342b240218032 0x8400c807b00ea 0x1c0ae80410212 0x256c01b40218032))) (q (q (w 0x12c45cf88750792 0x6600c8021004b 0x862678a5d0e09 0x1bc2c481ad0019) (w 0x1ddc19581d2801b 0x9344a38782806f 0x6411b800d006e 0x2bd41da4037800e)) (q (w 0x3401b871b0e5e 0x640048019046e 0x19c0ba400980de 0x4245878327054a) (w 0x234c1f5400d82de 0xde05b804d0886 0x3740b7800d0279 0x1c0460d8776801b)))) (q (q (q (w 0xe400682228073 0x56c0038301006e 0x3600c8009046e 0xa0c53e828d15fd) (w 0x6401bc237114e 0x345f48009001a 0x640138875000e 0x9e15f8776801b)) (q (w 0x191200dc0dd0035 0x24e41fc89370796 0x6c39a877d0eea 0x88c53080270902) (w 0x6e004800d000e 0x145c2c78a0312dd 0x1ec43da87bb184e 0x9e3bb87a30e86))) (q (q (w 0x2fe4122866701c9 0x178c01583a90b1e 0x1de43be87750f06 0x42a013c027006e) (w 0x1c8442b858f1406 0x1c6c38a87250e5e 0x1c00d8019004e 0x207a00cc009001a)) (q (w 0x19c406981db018e 0x1dc4485811512de 0x1eec1958c270b1e 0x9e3d187430f62) (w 0xfe40b084f10161 0x1d643e487d10f5e 0x229c6138249128e 0x9e5f480270656)))))) (q (q (q (q (q (w 0x640138ad50a1d 0x2400680070036 0x4da004c00d004a 0x1c18c809b03ca) (w 0x3600482a90012 0x1e8a00cc09b0011 0xcba00dc01509da 0x6c00a80750766)) (q (w 0x6c06287208037 0x2e7a00dc01506a6 0x5400d80e3018a 0x1e8c1f786cc8037) (w 0x7dc24289a0804b 0x58423785090a0a 0x7f449b83a91272 0x12c012806d07f2))) (q (q (w 0xd4009857f041e 0x6c01a88750002 0x640068009000e 0x10a003c0090552) (w 0x12dc004c0070102 0x33ba006c0070102 0x262405940198112 0x5fc60782cd0566)) (q (w 0x113c11d401b9596 0x33200dc3010036 0x1a013c007057e 0x9c06680190036) (w 0x1a2006c007001a 0x5f4622817b1026 0x36003800d0302 0x663d18c690e09)))) (q (q (q (w 0x2fc40d58a270259 0x540c58357147e 0xaa4289801908ba 0x407781ed1326) (w 0x26c02f81090112 0xbc00680070012 0x29ca003c007001a 0x424004c11116de)) (q (w 0x3604980850112 0x29cc50e83f900a9 0x6e4428412802b 0x1a013c07f1541) (w 0x194c048402b84e6 0x30a017c28b079e 0x6045508c9f016e 0xe9401683a2806b))) (q (q (w 0x15cc210837f06d2 0xb630683750ac2 0xde13682670245 0x78421085091481) (w 0xfe13a83750ac2 0x226430c84270cf1 0x106055822905ca 0x1040f0801f15b5)) (q (w 0x172c0b98171032e 0xa0c138404189aa 0x73c4af80b88087 0x135c21584170966) (w 0x20a4082862b0c4e 0xc6445585890472 0x20a40828476808b 0x12e1ff88ab0b12))))) (q (q (q (q (w 0x502026c11315b5 0x194c02e4047808e 0x13e4028b830516 0x2cdc02ac0d501b5) (w 0x1eac0b981711356 0x18341e7804f171a 0x1992027c555000e 0x36a02bc28b0ca6)) (q (w 0x28402b89ab166e 0x15e03e8a5b04b2 0x15c3d588e50fe5 0x1554003804f079e) (w 0x84c29b404f83a2 0x124c2a080eb0062 0x17b45a18a590a2e 0x1d400883cf0cca))) (q (q (w 0x13c003830106a6 0x140419988808063 0x65c00985090c72 0x28449c843f0022) (w 0x5cc12c8285050e 0x1eac3e68569083e 0xc43e08751171a 0xc602780070602)) (q (w 0xf9a020c0410b91 0x13c01887290a2e 0xcc44b783a28063 0x13e2c78285050e) (w 0x222a02bc0bf04e9 0x1dc03880a9014e 0x173202ec16f02e6 0x1c2031c0a3014a)))) (q (q (q (w 0x854021406780ee 0x1c455804b016a 0x1794014404387fe 0x26ac02a40298bce) (w 0x1d641e48a5b04b2 0x1c18c807d0086 0x5240a940558aaa 0x9c2036cb6300d7)) (q (w 0xa0c03682a714b2 0x12c1ff80b5042a 0x86402a87af1156 0x1c18c80310602) (w 0x400283e880ab 0x1b612c81090346 0xec2b4802908bd 0x24e400281310566))) (q (q (w 0x1f43088001083e 0x1c03682590212 0xfc1338cd880db 0x15a428b8285032e) (w 0x28403687c90fa2 0x1f452d82590c22 0x642036c0070b42 0xacc00f85cb0bce)) (q (w 0x85413380bb15b6 0x65c1428287007e 0x5c42b481090142 0x13200fc51702e6) (w 0x2bda01fc26904d6 0x172c0168603006e 0xdec0d882b300a2 0xfc1d283a706d2))))))) (q (q (w 0x1ebc3d48517003e 0x15403687a50e7e 0x1c01885a10602 0x2841e480da803f) (w 0x296c12c807d0c22 0x14ac3318056806f 0x18442b482850fba 0x14dc1e68228809b)) (w 0x13429185210076 0x2843b880370752 0x1f452d82590c22 0xde2aa8007060e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1499270),(1,9334876754598251790471),(3,46),(4,4421959005682383016582727368335386),(5,20771499876439061652454516574141038624),(6,981872140344148083),(7,1139543211708235809),(8,16107626630),(10,76170960414572903972593690),(11,30239724224553),(12,8043708243430227951642),(13,9298212942331555233822),(14,1245217),(15,7600770195286898507807),(16,8855419053359519113248),(18,981897978128842784),(19,120407127711777),(20,289712729499784032814465671202),(21,131955221250080),(22,5131895322898580712688585701343264),(23,72542264350229064073994272),(24,1080977170870722592),(26,9335038876487181557793),(27,71031143973703622351650847),(28,981884784794320928),(29,7718346802),(30,13893034017),(31,307043890308141847441525981199),(32,1393954485036238166646414331702621013559992334),(33,76473450479738994375417870),(34,1139543212647735411),(35,139102919442589),(37,9335137998015013961883),(38,2150183021712703934058728144355338),(39,309515235881641700322804236313),(40,12282405043),(41,13893034119),(44,819741996821512222),(45,76473450479735695974989871),(46,309519770128219491931796004886),(47,12282224794),(48,1080963976328511511),(49,63779392118803),(51,309515234700982517364443725839),(52,10402971681),(53,9334876759546188333210),(56,2535548802670448782249523002073094),(57,98415552807026),(64,14698143899),(65,131955288367137),(66,10671579275),(68,10671595675),(71,113810192195723),(73,10671579283),(77,1695927),(78,8670956116765028122655),(79,103366039781530),(86,450585),(87,72542264476298513800880160),(90,76473450479735144071774323),(91,16980091037),(93,11946770586),(99,1378164161628233746),(103,129207314800672),(104,86871619592222),(107,58827563458605),(112,1378131176279400466),(120,100065759912075),(125,7718264854),(136,87421577379930),(140,819742553758810166),(141,58829979639822),(142,14698143894),(144,1139534965237260402),(145,3689565013364695097358),(154,120409141100703),(159,120960977617053),(161,1080950777356607521),(165,981897978934591520),(168,134704872505458),(170,120960977100914),(171,8855256897377339179038),(172,72543592777034791599390752),(177,76473191860486407596326959),(178,87421443268753),(179,87421577379868),(182,4206105372625954136086),(187,1080951332146298992),(190,10738720925),(193,43432857034774),(194,8633769856713981050927),(195,139104395567159),(196,6107160601),(203,58830448975883),(205,120960977617055),(211,14698152095),(215,6715340009791592472715),(216,1053945678844493871),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,7674777883151541780594),(224,9335043393282626437235),(225,95117554827398),(227,6714970653592272502815),(229,7600878292668575506474),(230,1053962723153567791),(250,1135026966689857568),(252,510086306922568617153517764640),(255,103364764582035),(256,113259898880055),(259,819748601005752435),(260,1053936882281431087),(261,282280554021248159845097685010),(264,16443531378),(267,139100167594141),(268,132506923581613),(270,120409141166239),(275,139104597278877),(276,16322417255883433553510406),(277,139104395952301),(287,10671595665),(291,4206109880624634658847),(293,925751),(297,72543149947066436284702752),(300,355810211233259546),(301,132505379938511),(306,8855256872089175842838),(332,132505044304017),(340,1499250),(342,1139543211104665800),(365,15235178610),(369,1053956123802296367),(384,1491059),(386,1080963970153963552),(390,1139543212646916128),(395,16443138162),(396,1859699),(398,68723235217453),(410,1139540462795399282),(416,1139543211641512051),(430,70729835063185730029289519),(445,1139543209493766259),(469,1080951332012187760),(470,1085497266796888209),(476,132505379938449),(479,1139543211574403187),(482,1139543212648259791),(496,1382623778508455942),(498,819742553691848843),(511,9335137998015014060238),(514,16979001376),(520,14698537099),(521,8633787859016587034654),(527,43435876941838),(535,111611974221965),(538,1139531664151781490),(539,100066162573335),(545,1139527816330846322),(547,5369356302),(582,8388870169),(583,284756435575738609517805649926),(599,981884784525885471),(600,12214255649),(602,851280394795212832),(603,10671570977),(604,76170960693846110863327258),(629,647203),(653,1917155),(662,3874194599632636837922),(665,1824026575273435208),(668,3689560502618242146321),(678,1085481323140030609),(689,671823),(690,558509033540845600),(692,30224916589484681816432654),(703,981897979068571678),(719,138549069316129),(746,8670951612621752713350),(751,121504424419388),(767,117270416639026010528170016),(775,128653464518689),(776,3154403342),(777,9335156015710917484658),(779,120402764980251),(793,13893189766),(812,309515235881655209472821575712),(821,3186995),(832,120398670979094),(848,1080944184179867760),(858,1053922586415644778),(864,121510666248348),(894,1080977170870444062),(923,819735405792378934),(928,927821796849270862),(946,100065759068192),(952,8389042208),(1006,14315123789751940145186),(1010,13893189713),(1026,62126165450784),(1027,1080983767806247005),(1039,3691397158),(1047,1134987379708313724),(1067,1053929181941620766),(1075,30789479956497),(1095,702640715096104976),(1115,1139544862318485724),(1120,62129386946607),(1129,132505044328583),(1136,745501),(1138,1135020363647705166),(1141,131951059410991),(1153,8389550136),(1155,5302206478),(1156,8634067138824709456076),(1158,8634058098081557733406),(1160,1139543212648104124),(1163,132505110052889),(1176,14905419600110645796898),(1180,5302198304),(1181,87421443252359),(1182,1810464),(1185,8388870173),(1189,819754099772031030),(1200,3691380761),(1210,1085497266527469600),(1220,12684034080),(1267,120407261962379),(1319,1053963823470960778),(1323,131951999451169),(1324,927828394320977935),(1325,355810211233259542),(1337,63228093358106),(1345,100615985512583),(1350,138553096110173),(1360,10604478497),(1368,131953610440734),(1374,8892141388778314014750),(1380,1139544862318485692),(1381,87421510426759),(1382,481935743771074586),(1394,7674750846159474008204),(1396,1080977172481056822),(1399,7600878300365559554063),(1402,100066161795102),(1403,63229100097574),(1430,25840603807761),(1431,131953610063929),(1463,8043483057952845250653),(1476,70730204155713530599227418),(1507,30239925592105),(1522,100066027577372),(1524,1135026965079048224),(1526,30239724142609),(1537,1135020366265188384),(1543,12215058489),(1553,100065222270992),(1554,819734301045547040),(1570,10470228001),(1572,3758489631),(1583,62126098341920),(1587,10470162465),(1615,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3842e585310c09 0x1f74024866b04ea 0x1dc40b88569009a 0x19c024c05d00c6) (w 0x1cfc472805d00c6 0xc1c2aa80370f4a 0x10201bc60d000e 0x178c30880490a2e)) (q (w 0x65c0f082288083 0x14843de803b15ee 0x2843b880410a46 0x1f452d82590c22) (w 0x17403180668077 0x1e9439f88e50082 0x7c30680370076 0x7e1808307000e))) (q (q (w 0x2964153806b1579 0x12c1ff8043016a 0x864003801f0602 0x196201bc0310632) (w 0x1c9438a8285050e 0xe0419b86588077 0x1dc401d83a5074e 0x1c9438a80370e5e)) (q (w 0xde00f80070e42 0x172423f893d1211 0x107c014403b90ae 0x1c8439287151272) (w 0xdc01883bf0076 0x18a2014c007003e 0xa41d28369127a 0x7c1df803b0bc2)))) (q (q (q (w 0x241a014c031006e 0x1c8401b8029121a 0x9b457b4029803e 0x144209802d0c06) (w 0xda41bd81b10566 0xa401f83a5074e 0x1c9438a80310e5e 0xdc42b87290602)) (q (w 0x17fa014c01f000e 0x172405580e10cd6 0x18342f187710036 0x1c9401b88570052) (w 0xc1c003801f0e2a 0x6e180809b0602 0x7e00d80270069 0x50a013c18f0035))) (q (q (w 0x1c013801b0dfa 0xa404183008053 0x3c11340298036 0x182439785e1005b) (w 0x177c09f40319206 0xe6c00f847f0e5e 0x1c84018857f0ac6 0x6c01380291542)) (q (w 0xf457a8030803f 0x6c5508029003e 0x6e4103401b804e 0x58c0d283e4803f) (w 0x7fa013c00702f6 0x6bc0bd402986d2 0x6ec04f403182fe 0x20400640358372))))) (q (q (q (q (w 0x201c53987b6806f 0x311449d800c8077 0x36040808918ce 0xc1201ac1ff0069) (w 0x1c208801f0052 0x317c597401f8036 0x23ac0d083a702b2 0x5fc047803101e2)) (q (w 0x7c1828369006a 0x7e015801b000e 0xda43db82b30439 0x3ec1828805015e) (w 0x5fc06480e7181e 0x7e00d8007003e 0xa608c8c5f02ed 0x1d9449d84691845))) (q (q (w 0x144c01d828b100a 0x42404080890052 0x7e00d8007003e 0x7c00d8a830022) (w 0x20404480208023 0x123a010c01b0022 0x1f043a887b7100e 0x20408480210f56)) (q (w 0x4400080130112 0x4029801b003e 0x340bd4001803e 0x4006c1810036) (w 0x80423f819a8003 0x17c00d401189c6 0x2b3435a40138602 0x2dbc4a1882f0096)))) (q (q (q (w 0x4440b38741037a 0x24c04480850212 0x250c383401f8102 0x2a3453987bb0043) (w 0x2240848001008a 0xa600d80130102 0x9201acc0f0809 0x6c40e084e314e6)) (q (w 0xd449d8c2506d2 0x82012cb89030e 0x9454684b9002a 0x1c00f80290032) (w 0x24c04481090002 0x5600d80130102 0x52c01982a70129 0xd04032851308ae))) (q (q (w 0x2a3411582090006 0xa401b850f09c6 0x2140008007002a 0x6c00980810112) (w 0xc0402980088003 0x20404480930002 0x6c0098109010a 0x6e405d4001801a)) (q (w 0xe8c44786d68007 0x4154400990ce 0x1ba41948774801b 0x1b8c02787828027) (w 0xa1400540158ef2 0x1cbc0ef83a70033 0x1dd400982468037 0x1c00084370306)))))) (q (q (q (q (q (w 0x13c4b04013993e 0x101439287150e5e 0x1b6c390871b0652 0xaa40038c9f0026) (w 0x22425b40138002 0xaa010cc45003f 0x77c0054025803a 0x1bb436e86f70702)) (q (w 0x24f445b400b8746 0x40238151188a 0xa60098081004a 0x85c5648c451311) (w 0x41ff82db0422 0x4428740338026 0xe9a008c013003a 0x12c439a8775002a))) (q (q (w 0x1c60780290022 0xbbc275852c802b 0xa140fa84230946 0x144c304860b0a1e) (w 0xa600383a3074e 0x946078033003a 0x8c1ae4015802a 0xc401383b9023a)) (q (w 0xda40d381350356 0x1e0c02381210746 0x44371848d0a36 0x940008081039a) (w 0x540108007181e 0x101401440118026 0x4c60780210022 0x201403082648023)))) (q (q (q (w 0x4600680108027 0xaa40038c0f0025 0x16244ba40138002 0x76186871a802b) (w 0x5423a81890d99 0x1aec23a8974802b 0x162400e8b2d002a 0x4c1e28c0f086e)) (q (w 0x400882a9000e 0x41238006802b 0x1c6a012c4af0047 0x245c36d402781a2) (w 0x10dc090825b0d02 0xaa400a851b0026 0x9a008c0010022 0xaa46078011004a))) (q (q (w 0x1c2008cc9f0002 0x5bc25e80770152 0x1cd43bc878302e6 0x4400384370046) (w 0x4e00082a9181e 0x1c9438a801900b1 0x77c38d8001000e 0x4c38d80158e5e)) (q (w 0x41548007181e 0xd2008cc9f0022 0x2a009c0010552 0x41548c0f015a) (w 0x1c02005c0070026 0xe8c3628383047e 0x4c005878310ce 0x41548007181e))))) (q (q (q (q (w 0x2e00880210022 0x46003800102d9 0x3122009c253000d 0x2ac4003828b0656) (w 0x2ba422340138026 0x1c009877515de 0x15043f288c08027 0x103c0ab809d0efe)) (q (w 0x42009c0070026 0x7400d401181ba 0x4438a872515ea 0x6600980070002) (w 0xa0c14483ad0d89 0x162419a81c7000e 0x1e0a00dc001000e 0x1dd41e4801b03f2))) (q (q (w 0x131c00080190e36 0x2bd400a40138026 0xaa406780128033 0x155401740138002) (w 0x91a00dc60d000e 0x4395877f165e 0x445f4401d800e 0x7400d81570043)) (q (w 0x41548013000e 0x2dc49e862a8037 0x1ddc47085890e02 0x6e00d8013061a) (w 0x4e00d80130041 0x6c00980190e35 0x18aa009c00d000e 0x4a007c589001e)))) (q (q (q (w 0x92c52b4019831e 0x12c455080b7001e 0xc74105400f8026 0x17ac40f83130146) (w 0x2bd430586090a8e 0x6438a872503be 0x1c258800f0b3e 0x3e00680130002)) (q (w 0x4e577811b0ee9 0x143c483861704b1 0x440038aef0eea 0xab446987368033) (w 0x1dfc27181550242 0x144c2b2850f08ae 0x443bc80190822 0x3c28d80010c1a))) (q (q (w 0x12ec1e385328033 0x4fc091847f1262 0x138c380877100ce 0x1a04287894301aa) (w 0x4439a87790f06 0x252a00cc0070032 0x10d422182ad0a9a 0x1dfc27184570456)) (q (w 0x143c2898013016e 0x14e436280390aca 0x1cd43bc877d0eee 0x1c000860d0022) (w 0x640108019001e 0x1c6c00a80068023 0x4457a840515ea 0x460c7800d801a))))))) (q (q (q (q (q (w 0x18242f0802d1561 0x340088af51542 0x88406f83e08027 0x5c18980a3018e) (w 0x400381d7178e 0xc4c051820a802b 0x540ef80d7103e 0x4c2cf86090bd6)) (q (w 0x4438a872515ea 0x3430780010962 0x4154800f000e 0x10445658184801b) (w 0x5dc01886a0801f 0x5f2008c3ab1276 0x20400740138342 0x3e0058001000e))) (q (q (w 0x5600581a502f5 0x5e04280810ba9 0x42009c0130015 0x59404787370496) (w 0x3400581a51276 0x11a461188048023 0xac00380110a26 0x1dfc5f686d28033)) (q (w 0x1c01580110032 0x24ec03480148023 0x56006800b0022 0x60400a817d18cd) (w 0xa008c00d0022 0x400b803100e6 0xe00581651276 0x1c04089e70309)))) (q (q (q (w 0x2c49d81a50002 0x1d045b78acc802b 0x42404281110d6a 0x24ec0d2801302f6) (w 0x3400a800b02ca 0x2b92001c00d0006 0x18cc1e981c3085e 0x8fc14c8475011e)) (q (w 0x69449d81650006 0xe008800d0016 0x1012005cc230011 0x1c61281cb0732) (w 0x85409a814a802b 0x4c6128369002a 0x560038003001a 0x3400a80131805))) (q (q (w 0x184c02d40158006 0x5e0008007116e 0x5c36084b51221 0x4c0018007078a) (w 0x5e0068011002a 0x142288a4f0c51 0xb8c0d881bf062e 0xe4289818708ae)) (q (w 0x30941b480070002 0x1c0098017001e 0x4400a8003001a 0xe0c5f68782800b) (w 0x4c005800917ca 0x340038005184a 0x7c63340058006 0xaa40068003000a))))) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h43 h48 h51 h55 h59 h60 h61 h71 h95 h96 h97 h112 h123
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u44 := (R u60 (R u48 (R u43 Z2229 43) 48) 60)
  have u115 := (R u51 Z2594 51)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u18 Z985 18),Z1874,(R (R u123 (R (R Z3068 u107 107) u115 115) 123) u124 124)⟩,⟨Z323,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2065 43),Z3639⟩,⟨Z613,(R u82 Z1331 82),Z2364,Z3944⟩,⟨Z777,(R u32 Z1515 32),Z2768,Z4047⟩⟩,⟨⟨(R u1 Z104 1),Z1039,(R u34 Z1911 34),Z3222⟩,⟨(R u1 Z417 1),Z1215,(R u34 Z2125 34),Z3765⟩,⟨Z645,Z1394,(R u34 (R u18 Z2551 18) 34),Z3969⟩,⟨Z804,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2859,Z4101⟩⟩,⟨⟨(R u1 Z200 1),Z1076,Z1971,Z3328⟩,⟨Z478,Z1254,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3899⟩,⟨Z665,(R (R Z1446 u96 96) u124 124),(R u60 (R u51 Z2652 51) 60),Z3994⟩,⟨(R u82 Z901 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2911 u128 128),Z4145⟩⟩,⟨⟨Z288,(R u82 Z1121 82),(R u48 Z2025 48),Z3503⟩,⟨Z533,Z1288,(R (R Z2328 u111 111) u125 125),Z3922⟩,⟨Z721,(R (R Z1496 u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4020⟩,⟨(R u51 Z936 51),(R u98 Z1827 98),Z2965,(R u51 Z936 51)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1007 82),Z1881,(R (R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64) u188 188)⟩,⟨(R Z374 u136 136),(R u32 Z1190 32),(R u43 Z2076 43),Z3670⟩,⟨Z618,Z1343,(R Z2377 u112 112),Z3953⟩,⟨(R u48 Z784 48),Z1533,Z2781,Z4055⟩⟩,⟨⟨(R u65 Z129 65),Z1051,(R u98 Z1932 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z424 1),(R Z1229 u96 96),(R u98 Z2151 98),Z3813⟩,⟨Z650,(R u32 Z1400 32),(R u98 (R u82 Z2577 82) 98),Z3976⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 (R u1 Z1663 1) 34),Z2878,Z4109⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1087 18),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3388⟩,⟨Z512,Z1262,Z2281,Z3904⟩,⟨Z669,Z1455,(R u60 Z2664 60),Z4003⟩,⟨(R u82 Z907 82),(R u51 (R u43 Z1763 43) 51),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4151⟩⟩,⟨⟨Z307,Z1132,(R u48 Z2031 48),Z3546⟩,⟨Z544,(R u18 Z1299 18),(R u48 Z2332 48),Z3928⟩,⟨Z726,Z1500,Z2745,Z4027⟩,⟨Z949,(R u98 Z1837 98),(R u60 Z2977 60),Z949⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1012 82),Z1893,Z3195⟩,⟨(R Z400 u71 71),(R u32 Z1197 32),Z2089,Z3692⟩,⟨Z622,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3958⟩,⟨(R u32 Z789 32),Z1545,Z2788,Z4061⟩⟩,⟨⟨Z172,Z1058,(R u98 Z1942 98),Z3317⟩,⟨(R u65 Z443 65),(R Z1234 u96 96),(R u98 Z2158 98),Z3848⟩,⟨Z654,(R u32 Z1406 32),(R u51 Z2598 51),Z3981⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1720 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4125⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1107 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3445⟩,⟨(R u43 Z522 43),Z1271,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3913⟩,⟨(R Z697 u142 142),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2695 u115 115) u124 124),Z4009⟩,⟨(R u82 Z914 82),Z1779,(R u123 Z2940 123),Z4161⟩⟩,⟨⟨Z314,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2043,Z3561⟩,⟨(R Z562 u107 107),(R Z1311 u154 154),(R u48 Z2342 48),Z3935⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u32 Z1504 32),(R (R Z2752 u119 119) u125 125),Z4033⟩,⟨(R Z967 u115 115),Z1850,Z2997,(R Z967 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1027,(R Z1901 u97 97),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R Z404 u71 71),Z1205,Z2109,Z3704⟩,⟨Z632,(R u123 Z1382 123),Z2513,Z3963⟩,⟨(R u32 Z794 32),(R u32 Z1617 32),Z2801,Z4088⟩⟩,⟨⟨Z185,Z1069,Z1958,Z3323⟩,⟨(R u65 Z450 65),Z1242,(R u43 Z2185 43),Z3868⟩,⟨Z659,(R u60 (R u32 Z1413 32) 60),(R (R (R (R u51 Z2616 51) u55 55) u59 59) u179 179),Z3985⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),Z4130⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1114 82),(R u48 Z2013 48),Z3493⟩,⟨Z529,Z1280,Z2320,Z3918⟩,⟨Z713,Z1481,Z2719,Z4015⟩,⟨(R u51 Z924 51),(R u34 Z1802 34),Z2948,(R u51 Z924 51)⟩⟩,⟨⟨Z318,(R (R Z1176 u71 71) u95 95),Z2056,Z3632⟩,⟨(R (R Z590 u44 44) u140 140),(R u82 Z1323 82),Z2354,Z3940⟩,⟨(R (R Z773 u95 95) u111 111),Z1510,Z2757,Z4042⟩,⟨(R u18 Z973 18),Z1866,(R Z3013 u124 124),(R u18 Z973 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z997 82),Z1875,(R u60 Z3086 60)⟩,⟨Z353,Z1182,(R u43 Z2067 43),Z3641⟩,⟨Z614,(R u82 Z1332 82),Z2365,Z3945⟩,⟨(R u32 Z780 32),(R u32 Z1516 32),Z2776,Z4049⟩⟩,⟨⟨(R u65 Z116 65),Z1043,(R u34 Z1916 34),Z3223⟩,⟨(R u1 Z420 1),Z1218,(R u34 Z2134 34),Z3773⟩,⟨Z646,(R u32 Z1395 32),(R u34 (R u18 Z2557 18) 34),Z3971⟩,⟨Z805,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2871,Z4104⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1077 18),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3359⟩,⟨Z486,Z1256,(R (R (R Z2270 u107 107) u112 112) u124 124),Z3900⟩,⟨Z666,Z1447,(R u51 Z2653 51),Z3997⟩,⟨(R u82 Z902 82),Z1746,Z2912,Z4146⟩⟩,⟨⟨(R Z296 u66 66),Z1126,(R u48 Z2026 48),Z3517⟩,⟨Z539,(R u18 Z1290 18),Z2329,Z3923⟩,⟨Z722,(R (R Z1497 u95 95) u125 125),Z2732,Z4022⟩,⟨(R u51 Z937 51),(R u98 Z1828 98),(R u60 Z2966 60),(R u51 Z937 51)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1008 82),Z1886,(R (R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64) u188 188)⟩,⟨Z391,(R u32 Z1191 32),(R u43 Z2077 43),Z3689⟩,⟨Z619,Z1344,(R u48 Z2450 48),Z3954⟩,⟨(R u32 Z785 32),Z1534,Z2782,Z4057⟩⟩,⟨⟨(R u65 Z130 65),Z1052,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z426 1),(R Z1230 u96 96),(R u98 Z2152 98),Z3816⟩,⟨Z651,(R u60 (R u32 Z1401 32) 60),(R u98 (R u82 Z2583 82) 98),Z3977⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4110⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1089 18),Z1985,Z3422⟩,⟨Z513,Z1264,Z2283,Z3906⟩,⟨Z670,Z1464,(R u60 Z2665 60),Z4004⟩,⟨(R u82 Z909 82),(R u43 Z1764 43),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4152⟩⟩,⟨⟨Z308,Z1135,Z2034,Z3553⟩,⟨Z546,(R u18 Z1303 18),(R u48 Z2333 48),Z3930⟩,⟨Z729,(R u32 Z1501 32),(R (R Z2747 u119 119) u125 125),Z4029⟩,⟨Z951,(R u98 Z1839 98),(R u60 Z2978 60),Z951⟩⟩⟩,⟨⟨⟨Z88,Z1021,Z1894,Z3196⟩,⟨(R Z401 u71 71),(R u32 Z1199 32),Z2096,Z3696⟩,⟨Z628,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176),Z3960⟩,⟨(R u32 Z791 32),Z1546,Z2793,Z4062⟩⟩,⟨⟨Z173,Z1063,(R u98 Z1943 98),Z3318⟩,⟨(R u65 Z446 65),Z1235,(R u98 Z2160 98),Z3849⟩,⟨Z656,(R u60 (R u32 Z1407 32) 60),(R u51 Z2604 51),Z3982⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2898,Z4126⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1108 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3488⟩,⟨Z524,Z1273,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3914⟩,⟨Z700,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2697 u115 115) u124 124),Z4010⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z1796 u97 97) u107 107) u115 115),(R u123 Z2941 123),Z4162⟩⟩,⟨⟨Z315,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2044,Z3602⟩,⟨(R Z564 u107 107),(R u82 Z1316 82),(R u48 Z2343 48),Z3936⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z1506,Z2753,Z4034⟩,⟨Z970,Z1852,Z2998,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1032,(R Z1903 u97 97),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z405,Z1211,(R (R Z2114 u97 97) u107 107),Z3706⟩,⟨Z633,(R u123 Z1383 123),(R (R Z2537 u97 97) u115 115),Z3964⟩,⟨(R u48 Z795 48),(R u32 Z1618 32),Z2802,Z4093⟩⟩,⟨⟨(R Z191 u66 66),Z1070,Z1959,Z3324⟩,⟨(R u65 Z452 65),Z1245,(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),Z3895⟩,⟨Z660,Z1423,(R (R (R (R u51 Z2619 51) u55 55) u59 59) u179 179),Z3986⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),(R Z2908 u119 119),Z4132⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1115 82),(R u48 Z2016 48),Z3495⟩,⟨(R u43 Z530 43),Z1282,(R (R Z2323 u111 111) u125 125),Z3919⟩,⟨Z718,Z1490,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4016⟩,⟨(R u51 Z926 51),(R u34 Z1811 34),(R u123 Z2952 123),(R u51 Z926 51)⟩⟩,⟨⟨Z319,(R (R Z1177 u95 95) u119 119),(R Z2059 u112 112),Z3633⟩,⟨Z598,(R u82 Z1325 82),Z2361,Z3941⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u32 Z1512 32),Z2761,Z4043⟩,⟨(R u18 Z981 18),Z1867,(R Z3015 u124 124),(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z999 82),Z1877,(R (R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64) u188 188)⟩,⟨Z363,(R u32 Z1184 32),Z2070,Z3661⟩,⟨Z616,Z1337,Z2374,Z3949⟩,⟨(R u48 Z781 48),Z1525,Z2778,Z4051⟩⟩,⟨⟨(R u65 Z118 65),Z1044,(R u34 Z1917 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z421 1),Z1224,(R u98 Z2145 98),Z3774⟩,⟨Z647,(R u60 Z1398 60),(R u34 (R u18 Z2560 18) 34),Z3973⟩,⟨Z808,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2872,Z4106⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1081 18),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3372⟩,⟨Z497,Z1259,(R (R (R Z2274 u107 107) u112 112) u124 124),Z3901⟩,⟨Z667,Z1452,(R u60 (R u51 Z2655 51) 60),Z3998⟩,⟨(R u82 Z903 82),(R u51 Z1752 51),Z2920,Z4147⟩⟩,⟨⟨(R Z298 u66 66),Z1129,(R u48 Z2028 48),Z3524⟩,⟨Z541,(R u18 Z1293 18),(R u48 Z2330 48),Z3924⟩,⟨Z723,(R Z1498 u125 125),Z2733,Z4024⟩,⟨Z938,(R u98 Z1829 98),(R u60 Z2968 60),Z938⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1009 82),Z1887,Z3177⟩,⟨Z395,Z1192,(R u43 Z2080 43),Z3690⟩,⟨Z620,Z1349,(R (R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64) u176 176),Z3956⟩,⟨(R u48 Z786 48),Z1535,Z2783,Z4058⟩⟩,⟨⟨(R Z139 u71 71),Z1053,(R u98 Z1937 98),(R Z3228 u125 125)⟩,⟨(R u65 Z437 65),(R Z1232 u96 96),(R u98 Z2154 98),Z3817⟩,⟨Z652,(R u60 Z1403 60),(R u98 (R u82 Z2586 82) 98),Z3978⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4111⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),Z3424⟩,⟨Z517,Z1267,Z2285,Z3908⟩,⟨Z671,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2692,Z4007⟩,⟨(R u82 Z910 82),(R u51 Z1765 51),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4158⟩⟩,⟨⟨Z309,Z1141,Z2040,Z3559⟩,⟨Z550,(R u18 Z1305 18),Z2339,Z3932⟩,⟨Z735,(R u32 Z1502 32),(R (R Z2748 u119 119) u125 125),Z4030⟩,⟨Z960,(R u98 Z1840 98),(R u60 Z2981 60),Z960⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1023,Z1898,Z3197⟩,⟨(R Z402 u71 71),(R u32 Z1200 32),Z2097,Z3697⟩,⟨Z630,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2488,Z3961⟩,⟨(R u48 Z792 48),(R Z1547 u96 96),Z2794,Z4064⟩⟩,⟨⟨Z175,Z1064,(R u98 Z1948 98),Z3319⟩,⟨(R u65 Z447 65),Z1236,(R u98 Z2163 98),Z3854⟩,⟨Z657,(R u32 Z1411 32),(R u51 Z2610 51),Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2901,Z4128⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1109 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3489⟩,⟨(R u43 Z525 43),Z1274,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3915⟩,⟨Z701,Z1478,Z2700,Z4011⟩,⟨Z917,Z1799,(R u123 Z2942 123),Z4164⟩⟩,⟨⟨Z316,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2047,Z3603⟩,⟨Z565,(R u82 Z1319 82),(R u48 Z2344 48),Z3937⟩,⟨(R (R Z771 u71 71) u95 95),Z1507,Z2755,Z4038⟩,⟨(R u18 Z971 18),Z1854,Z3001,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1037,(R u34 Z1906 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z406,Z1212,Z2117,Z3745⟩,⟨Z634,(R u123 Z1387 123),(R (R Z2538 u97 97) u115 115),Z3965⟩,⟨(R u48 (R u32 Z796 32) 48),(R u32 Z1620 32),Z2804,Z4095⟩⟩,⟨⟨(R Z193 u66 66),Z1072,Z1962,Z3325⟩,⟨Z455,Z1247,(R (R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59) u171 171),Z3896⟩,⟨Z663,Z1428,(R (R (R (R u51 Z2620 51) u55 55) u59 59) u179 179),Z3991⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),(R (R Z2909 u119 119) u128 128),Z4143⟩⟩,⟨⟨Z275,(R u82 Z1119 82),(R u48 Z2019 48),Z3496⟩,⟨(R u43 Z531 43),Z1285,(R (R Z2325 u111 111) u125 125),Z3920⟩,⟨Z719,(R Z1494 u95 95),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4017⟩,⟨Z934,(R (R Z1824 u44 44) u164 164),(R u123 Z2953 123),Z934⟩⟩,⟨⟨Z320,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2063 u112 112),Z3635⟩,⟨Z606,(R u82 Z1328 82),Z2362,Z3942⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u32 Z1513 32),Z2762,Z4045⟩,⟨(R u18 Z982 18),Z1868,(R Z3017 u124 124),(R u18 Z982 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1000 82),Z1880,(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188)⟩,⟨Z369,(R u32 Z1187 32),Z2074,Z3665⟩,⟨Z617,Z1341,Z2375,Z3951⟩,⟨(R u32 Z783 32),Z1532,Z2779,Z4053⟩⟩,⟨⟨(R u65 Z128 65),Z1048,(R u34 Z1922 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z423 1),Z1227,(R u98 Z2148 98),Z3810⟩,⟨Z648,(R u32 Z1399 32),(R u34 (R u18 Z2561 18) 34),Z3974⟩,⟨Z814,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2875,Z4107⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1083 18),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3385⟩,⟨Z498,Z1260,Z2276,Z3902⟩,⟨Z668,Z1453,(R u60 (R u51 Z2656 51) 60),Z4002⟩,⟨(R u82 Z906 82),(R u51 (R u43 Z1754 43) 51),Z2932,Z4148⟩⟩,⟨⟨Z302,Z1130,(R u48 Z2029 48),Z3525⟩,⟨Z543,(R u18 Z1297 18),(R u48 Z2331 48),Z3926⟩,⟨Z724,(R (R Z1499 u95 95) u125 125),Z2736,Z4026⟩,⟨Z948,(R u98 Z1836 98),(R u60 Z2969 60),Z948⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1011 82),Z1892,Z3194⟩,⟨Z399,(R u32 Z1196 32),Z2083,Z3691⟩,⟨Z621,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64) u176 176),Z3957⟩,⟨(R u48 (R u32 Z787 32) 48),Z1536,Z2787,Z4060⟩⟩,⟨⟨(R Z165 u2 2),Z1057,(R u98 Z1938 98),(R Z3229 u128 128)⟩,⟨(R u65 Z440 65),(R Z1233 u96 96),(R u98 Z2157 98),Z3823⟩,⟨Z653,(R u60 Z1404 60),(R u98 (R u82 Z2587 82) 98),Z3980⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4113⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1103 82),(R (R Z2006 u71 71) u111 111),Z3427⟩,⟨(R u43 Z519 43),Z1268,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3911⟩,⟨(R Z695 u142 142),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2694 u115 115) u124 124),Z4008⟩,⟨(R u82 Z912 82),(R u51 (R u43 Z1766 43) 51),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4159⟩⟩,⟨⟨Z310,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2041,Z3560⟩,⟨Z555,(R u18 Z1306 18),(R u48 Z2341 48),Z3933⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u32 Z1503 32),(R (R Z2750 u119 119) u125 125),Z4031⟩,⟨(R Z966 u115 115),(R u98 Z1841 98),Z2990,(R Z966 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1025,(R Z1900 u97 97),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z403 u71 71),(R u32 Z1202 32),Z2100,Z3703⟩,⟨Z631,Z1381,(R u51 Z2499 51),Z3962⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1552 u96 96),Z2800,Z4083⟩⟩,⟨⟨Z184,Z1065,(R u98 Z1950 98),Z3321⟩,⟨(R u65 Z449 65),Z1241,Z2166,Z3866⟩,⟨Z658,(R u60 (R u32 Z1412 32) 60),(R (R (R (R u51 Z2615 51) u55 55) u59 59) u179 179),Z3984⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z4129⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1113 82),Z2011,Z3491⟩,⟨(R u43 Z528 43),Z1277,Z2311,Z3917⟩,⟨Z707,Z1479,Z2710,Z4012⟩,⟨Z922,(R u34 Z1800 34),Z2946,Z4166⟩⟩,⟨⟨Z317,Z1156,Z2053,Z3613⟩,⟨(R (R Z588 u44 44) u140 140),(R u82 Z1322 82),(R u48 Z2345 48),Z3939⟩,⟨(R (R Z772 u71 71) u111 111),Z1509,Z2756,Z4040⟩,⟨(R u18 Z972 18),Z1855,Z3010,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1038,(R u34 Z1910 34),Z3220⟩,⟨(R u1 Z411 1),Z1214,(R u34 Z2122 34),Z3756⟩,⟨Z643,(R Z1388 u95 95),Z2541,Z3967⟩,⟨(R u48 (R u32 Z797 32) 48),(R u32 Z1623 32),Z2805,Z4097⟩⟩,⟨⟨Z194,Z1074,Z1965,Z3327⟩,⟨Z469,Z1248,(R (R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59) u171 171),Z3897⟩,⟨Z664,(R (R Z1442 u96 96) u124 124),Z2647,Z3993⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z2910 u119 119) u128 128),Z4144⟩⟩,⟨⟨Z287,(R u82 Z1120 82),(R u48 Z2020 48),Z3500⟩,⟨(R u43 Z532 43),Z1286,(R (R Z2326 u111 111) u125 125),Z3921⟩,⟨Z720,(R (R Z1495 u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4018⟩,⟨(R u51 Z935 51),(R u98 Z1826 98),(R Z2963 u125 125),(R u51 Z935 51)⟩⟩,⟨⟨Z322,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2064,Z3637⟩,⟨Z612,(R u82 Z1329 82),Z2363,Z3943⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u32 Z1514 32),Z2767,Z4046⟩,⟨(R u18 Z983 18),Z1872,(R u127 (R u123 Z3057 123) 127),(R u18 Z983 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
