import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12886327360) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 15906480331) (lf 9150688575524852891828)) (node (node (lf 114910844559503) (lf 15369715802) (lf 114910844559503) (lf 114910844559503)) (lf 4094074931) (lf 16443449557) (lf 3473695)) (node (lf 119307280507029) (lf 9150418326558640242840) (lf 6510338079) (lf 3342685)) (node (lf 53330676293657) (lf 581699) (lf 15772442827) (lf 126453501706256))) (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 1504253957554880526) (lf 68727329366109)) (node (node (lf 5570453523) (lf 15705350250) (lf 5570453523) (lf 5570453523)) (lf 31339772796951) (lf 136903762043093) (lf 3359031)) (node (lf 32437673615379) (lf 103366643826842) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 1417379) (lf 6912811079) (lf 1135037413930598572) (lf 128653061865496))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 106114751783085) (lf 1728595) (lf 1056863)) (node (lf 954862087250813074) (lf 66524279136309) (lf 12765570287955625001034) (lf 3408193)) (node (lf 12684894363) (lf 12953559227) (lf 56631493189671) (lf 3309941)) (node (lf 127005875314855) (lf 14027399367) (lf 1666395641519816786) (lf 15435874334))) (node (node (node (lf 13758472331) (lf 1876035) (lf 13758472331) (lf 13758472331)) (lf 92487031319405306755432466) (lf 120410953375891) (lf 3260675)) (node (lf 100615582834835) (lf 101717107974297) (lf 68725718605909) (lf 3359055)) (node (lf 18144022454295) (lf 35738222010417) (lf 108807751456828358694338600) (lf 3408255)) (node (lf 12416589993) (lf 99740291233316286277107722) (lf 68727329415253) (lf 14631067738)))) (node (node (node (node (lf 1204363) (lf 1425504) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 14027432077) (lf 66528306077753)) (node (node (lf 114910844559497) (lf 136354072559706) (lf 114910844559497) (lf 114910844559497)) (lf 12416622771) (lf 16443416725) (lf 3195173)) (node (lf 119307280507017) (lf 33539064487963) (lf 778327) (lf 3440993)) (node (lf 12953329809) (lf 696393) (lf 7315742797) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 6510223433) (lf 14020102025498824769596)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 1396146674501730326) (lf 136903762043033) (lf 3522871)) (node (lf 50031738740763) (lf 35738222026805) (lf 1089999767986790562) (lf 3178861)) (node (lf 1876137) (lf 5839052807) (lf 1892527) (lf 286750))) (node (node (node (lf 11476770955) (lf 117660629778496) (lf 11476770955) (lf 11476770955)) (lf 106114751783057) (lf 63228026216531) (lf 8658067553)) (node (lf 17044108140551) (lf 31339772715033) (lf 121510733439179) (lf 3547567)) (node (lf 12684845197) (lf 12685107373) (lf 1612345298024710182) (lf 3408249)) (node (lf 127005875298439) (lf 14564335817) (lf 134706483716307) (lf 16912449566))) (node (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 102816485367955) (lf 981902380739747986) (lf 3350935)) (node (lf 118209782161559) (lf 136902151184567) (lf 12839492372788973043788) (lf 3162451)) (node (lf 10551960966121102983190) (lf 11806492703664571351088) (lf 1049465172316979368) (lf 3539327)) (node (lf 15637881001) (lf 129207314768011) (lf 112434528969722038816768052) (lf 1876131)))) (node (node (node (node (lf 1105927) (lf 15704899690) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 8707854109071898132620) (lf 1693423836756508728)) (node (node (lf 7674638256168252850316) (lf 15435874400) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685090997) (lf 1540282755446358038) (lf 3326245)) (node (lf 119309428007061) (lf 1414163272303001626) (lf 12987084341976450695248) (lf 3260771)) (node (lf 417827) (lf 1745097) (lf 8389501005) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 105565599039546) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 663569) (lf 139104664395965)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 977398781112287384) (lf 3391803)) (node (lf 12550627475) (lf 68723570860077) (lf 893029) (lf 3408241)) (node (lf 1026919682631073954) (lf 118210990497927) (lf 7315529777) (lf 12482723870))) (node (node (node (lf 13624270987) (lf 15369502784) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 102157552558725185994768402) (lf 8658034753)) (node (lf 30238650327059) (lf 66524816023605) (lf 990912328639266970) (lf 3260741)) (node (lf 14832607381) (lf 139101174472885) (lf 1908841) (lf 3187075)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 134156727894194) (lf 12215148598))) (node (node (node (lf 2080497671) (lf 15369683030) (lf 2080497671) (lf 2080497671)) (lf 133602945163411) (lf 6241820755) (lf 3547567)) (node (lf 963853893275631750) (lf 106115288703129) (lf 14832853197) (lf 3408215)) (node (lf 1318945) (lf 106115557171377) (lf 1630362445917470762) (lf 11678122000)) (node (lf 58827831861259) (lf 128657491845258) (lf 136905641320661) (lf 15704809578)))) (node (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 5033746447) (lf 136905573990584)) (node (node (lf 3422740499) (lf 16912449632) (lf 3422740499) (lf 3422740499)) (lf 16443154581) (lf 118761685926086) (lf 3309867)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 1859683) (lf 3408231)) (node (lf 1466531) (lf 1876181) (lf 139104127639725) (lf 119856968712216))) (node (node (node (lf 1138699) (lf 12483035194) (lf 1138699) (lf 1138699)) (lf 35737416572945) (lf 6510223377) (lf 139104597278908)) (node (node (lf 117108257235091) (lf 136355683172466) (lf 117108257235091) (lf 117108257235091)) (lf 101167352037526) (lf 1794139) (lf 3244349)) (node (lf 14698373275) (lf 11658900734477227950124) (lf 1941733) (lf 3506545)) (node (lf 10846928731713944436742) (lf 1646665) (lf 1657395038596497456) (lf 14630469662))) (node (node (node (lf 7453250302387237781643) (lf 136352327729216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284424723) (lf 133605092925651) (lf 3162371)) (node (lf 47830836371463) (lf 94298575369917379513745432) (lf 1810525) (lf 3293511)) (node (lf 990895282853200020) (lf 16980091061) (lf 66527500755017) (lf 3416479)) (node (lf 11879653543) (lf 7181393995) (lf 2007157) (lf 12886237248))) (node (node (node (lf 95667109314694) (lf 136353804124246) (lf 95667109314694) (lf 95667109314694)) (lf 8929043885775664726162) (lf 14832804051) (lf 3277083)) (node (lf 1253401) (lf 136902151184553) (lf 1135028616763703500) (lf 3391835)) (node (lf 35736342749201) (lf 106115490054304) (lf 15906726091) (lf 117657408552976)) (node (lf 102815948431499) (lf 6241787981) (lf 139104933028053) (lf 16912449571))))) (node (node (node (node (node (lf 1138823) (lf 1425475) (lf 1138823) (lf 1138823)) (lf 8633859947400709554314) (lf 13758980237) (lf 9298262528114529304756)) (node (node (lf 97316510998665) (lf 126458467762266) (lf 97316510998665) (lf 97316510998665)) (lf 4094107701) (lf 14564368533) (lf 3490079)) (node (lf 101715631349911) (lf 9150449853405299277976) (lf 6376087639) (lf 3318163)) (node (lf 53330676293649) (lf 614467) (lf 1062978719843958954) (lf 128652524994576))) (node (node (node (lf 11208351879) (lf 12214599734) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488486540) (lf 1712209) (lf 68726792364093)) (node (node (lf 10403094675) (lf 16242221170) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 119311441764505) (lf 3408183)) (node (lf 50029859659795) (lf 103366643761306) (lf 133606435250403) (lf 3391851)) (node (lf 1482915) (lf 56630687899719) (lf 1067481769849749676) (lf 133051108442136))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 50033618231379) (lf 25636634718)) (node (lf 1237015) (lf 35737953558569) (lf 12765570287955625000986) (lf 3440961)) (node (lf 14832378011) (lf 139101174472891) (lf 1612345848116297798) (lf 3342709)) (node (lf 127004935774343) (lf 14564270279) (lf 1666395641519816754) (lf 15704342558))) (node (node (node (lf 11611021453) (lf 15435874371) (lf 11611021453) (lf 11611021453)) (lf 102816619602099) (lf 133605092909203) (lf 3285391)) (node (lf 118207768879251) (lf 136901614297269) (lf 68725987057749) (lf 3440975)) (node (lf 18144022421519) (lf 35738222010401) (lf 136904835915977) (lf 3441023)) (node (lf 11879653513) (lf 129207314784459) (lf 68727329415221) (lf 786467)))) (node (node (node (node (lf 1335435) (lf 1425509) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 15906611405) (lf 1693423836756607080)) (node (node (lf 114910844690577) (lf 138553095848026) (lf 114910844690577) (lf 114910844690577)) (lf 12685058227) (lf 9003002018649834406036) (lf 3227941)) (node (lf 119309428007063) (lf 33539064422427) (lf 6376054815) (lf 3490145)) (node (lf 106113677861009) (lf 696397) (lf 7315742765) (lf 10200793112))) (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 11745452199) (lf 663625) (lf 14020102025498287898684)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 136903762026649) (lf 3211577)) (node (lf 50031738707987) (lf 35738222026797) (lf 1876069) (lf 3244397)) (node (lf 1482925) (lf 6912794631) (lf 15705358510) (lf 1335326))) (node (node (node (lf 13624254603) (lf 119859653066816) (lf 13624254603) (lf 13624254603)) (lf 106114751766673) (lf 50033618214931) (lf 8658067521)) (node (lf 30238650343447) (lf 66524279136297) (lf 121510733439131) (lf 3178821)) (node (lf 12684894349) (lf 139100906021037) (lf 128108608643271) (lf 3424633)) (node (lf 8486285992611741450374) (lf 15638077641) (lf 134706483716275) (lf 1425443))) (node (node (node (lf 17043571204103) (lf 119861129461846) (lf 17043571204103) (lf 17043571204103)) (lf 133603213615283) (lf 1089988771796639890) (lf 3449251)) (node (lf 118209782145171) (lf 101717107875993) (lf 139103053766869) (lf 3277139)) (node (lf 10551960966121102983182) (lf 11806492703664571351072) (lf 1117020815994978472) (lf 83572547584016)) (node (lf 8560118009301034123400) (lf 128657491853515) (lf 112434676543674628493180980) (lf 15435874339)))) (node (node (node (node (lf 1543626759) (lf 16241770610) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 5436432455) (lf 136905641107641)) (node (node (lf 7674638256168252850312) (lf 15704342624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622741) (lf 1540282755446259734) (lf 3211559)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 12987084341976450695200) (lf 3309923)) (node (lf 811043) (lf 1876169) (lf 8389500973) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 6510223437) (lf 139104127525053)) (node (node (lf 14161436819) (lf 138553901154406) (lf 14161436819) (lf 14161436819)) (lf 828762948696850582) (lf 1117012018962530456) (lf 3506491)) (node (lf 14698111123) (lf 68723839311925) (lf 958565) (lf 3441009)) (node (lf 1368103) (lf 127008023044231) (lf 1657395038865129552) (lf 12885426206))) (node (node (node (lf 11476885643) (lf 126456722931776) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 102158438002440724053245970) (lf 1056865)) (node (lf 47830836371475) (lf 66524816023593) (lf 120960977617050) (lf 3293509)) (node (lf 14832607373) (lf 12953559213) (lf 8121032807) (lf 3219847)) (node (lf 3825606697) (lf 1663051) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 133603213598867) (lf 7852433491) (lf 3383707)) (node (lf 963870386017198226) (lf 136902151184565) (lf 16980353243) (lf 3424599)) (node (lf 18144022437905) (lf 106115288670369) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 10994520700901422022666) (lf 1679437) (lf 136905641320629) (lf 16241680498)))) (node (node (node (node (lf 4765048839) (lf 105565330604086) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1504253957957566534) (lf 136904768684216)) (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 9002857885867424759956) (lf 118761685926038) (lf 3162419)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 63229100089443) (lf 3424615)) (node (lf 1859747) (lf 125358554317000) (lf 130307900154029) (lf 10201333784))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 4362477609) (lf 14027423944) (lf 139104060407996)) (node (node (lf 12147925139) (lf 138554706460786) (lf 12147925139) (lf 12147925139)) (lf 100617260679318) (lf 51133398278219) (lf 3277117)) (node (lf 120409073868947) (lf 11658900736126696718380) (lf 2007269) (lf 3391859)) (node (lf 100617059377319) (lf 5436416071) (lf 1990771) (lf 786462))) (node (node (node (lf 9731940491) (lf 138551351017536) (lf 9731940491) (lf 9731940491)) (lf 63225878470707) (lf 118211795902611) (lf 3187075)) (node (lf 47832447049751) (lf 94300641405253634983526424) (lf 53332555817045) (lf 3342663)) (node (lf 990895282853200012) (lf 16980091053) (lf 66527500754985) (lf 3539325)) (node (lf 12416524455) (lf 6107521035) (lf 68727597867123) (lf 14362001443))) (node (node (node (lf 26940249612303) (lf 138552827412566) (lf 26940249612303) (lf 26940249612303)) (lf 8929061900174174208146) (lf 16443416787) (lf 3359007)) (node (lf 31338296188951) (lf 136902151184537) (lf 6510338139) (lf 3490139)) (node (lf 53328528793617) (lf 106115489988768) (lf 15906726059) (lf 119856431841296)) (node (lf 129205167038635) (lf 7315628109) (lf 139104933028021) (lf 16912769148))))) (node (node (node (node (node (lf 1204359) (lf 14362722390) (lf 1204359) (lf 1204359)) (lf 8633913990596238000266) (lf 14832771277) (lf 9298276040562678857908)) (node (node (lf 114908697043081) (lf 128657491050586) (lf 114908697043081) (lf 114908697043081)) (lf 7852204085) (lf 16443482325) (lf 3522847)) (node (lf 119307817394327) (lf 1531963) (lf 778331) (lf 3375457)) (node (lf 10805780625) (lf 680003) (lf 1941613) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 6510223437) (lf 14020102025498824900700)) (node (node (lf 12013707411) (lf 16643981413) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 136903762043081) (lf 3424567)) (node (lf 32437673615371) (lf 102816283967642) (lf 1053968771944571042) (lf 3457387)) (node (lf 1417385) (lf 56629748359175) (lf 1925351) (lf 136349643374616))) (node (node (node (lf 5033517067) (lf 138550948364346) (lf 5033517067) (lf 5033517067)) (lf 106114751783081) (lf 63227757764691) (lf 8658067577)) (node (lf 17044108140563) (lf 35737953558553) (lf 12765570287955624935450) (lf 3506497)) (node (lf 10403094669) (lf 12685107381) (lf 1612345848116297766) (lf 3252619)) (node (lf 100617059360903) (lf 15638012103) (lf 1666395641519685682) (lf 16241279006))) (node (node (node (lf 13758505101) (lf 15704342595) (lf 13758505101) (lf 13758505101)) (lf 100617462112403) (lf 133605361344659) (lf 3293443)) (node (lf 100615582834823) (lf 106115288719529) (lf 68725987057741) (lf 3457359)) (node (lf 17044242358287) (lf 35738221944865) (lf 136904835915945) (lf 3473791)) (node (lf 15637815465) (lf 120410282221707) (lf 68727597867093) (lf 1335392)))) (node (node (node (node (lf 1335443) (lf 1876142) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 14832738445) (lf 13872528070710125199416)) (node (node (lf 6493974569610265067656) (lf 827488) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170901) (lf 1761367) (lf 3260709)) (node (lf 101715094446217) (lf 32439015923739) (lf 778271) (lf 3514795)) (node (lf 319523) (lf 11953940565911115726914) (lf 68726792478797) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 136351656640566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745452175) (lf 794705) (lf 139104664527069)) (node (node (lf 14161207443) (lf 128658296356966) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 136903761928345) (lf 3277113)) (node (lf 10404368998033136959498) (lf 68723839311931) (lf 827491) (lf 3285391)) (node (lf 1876141) (lf 98531217821732469624815622) (lf 7315726417) (lf 1425438))) (node (node (node (lf 10403045515) (lf 12885688384) (lf 10403045515) (lf 10403045515)) (lf 106114751733905) (lf 63227757748243) (lf 1056889)) (node (lf 47830836387863) (lf 66524279136281) (lf 121510733373595) (lf 3195205)) (node (lf 14832607393) (lf 16980091067) (lf 15504007367) (lf 3449251)) (node (lf 8486322021408760414342) (lf 15638143177) (lf 134706483585203) (lf 1425571))) (node (node (node (lf 2080514063) (lf 14362083414) (lf 2080514063) (lf 2080514063)) (lf 102816619585683) (lf 1089990970819895442) (lf 3482023)) (node (lf 118209782145159) (lf 136901614297257) (lf 14832853205) (lf 3342675)) (node (lf 10551960966121102950414) (lf 11806492703664571285536) (lf 1925227) (lf 9663922192)) (node (lf 1400875) (lf 119860459298954) (lf 112434676557187076642734132) (lf 15436374118)))) (node (node (node (node (lf 2617368583) (lf 16644423800) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 5436432399) (lf 136905574121688)) (node (node (lf 7674638256168252833928) (lf 16241279072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443187381) (lf 12617996332616565440534) (lf 3162411)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 1368227) (lf 1745101) (lf 110016824868412175078228012) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 4362477613) (lf 6510223433) (lf 139104597410012)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167352135846) (lf 1117012018962432152) (lf 3522875)) (node (lf 12550627467) (lf 68723839311917) (lf 1876195) (lf 3457393)) (node (lf 56628540153895) (lf 126458200129735) (lf 1657395038865129520) (lf 548894))) (node (node (node (lf 13624369291) (lf 128655746220096) (lf 13624369291) (lf 13624369291)) (lf 32439150206995) (lf 102158438020455122562727954) (lf 1056833)) (node (lf 47832446984211) (lf 66524816023577) (lf 120960977551514) (lf 3342661)) (node (lf 846764701211852940) (lf 139101174472877) (lf 7047274569) (lf 3375485)) (node (lf 7046832169) (lf 6107537483) (lf 1099011914909499570) (lf 12483584058))) (node (node (node (lf 96216999387271) (lf 128657222615126) (lf 96216999387271) (lf 96216999387271)) (lf 6863008549520194945170) (lf 7852499029) (lf 3211543)) (node (lf 963870386017198214) (lf 136901614280857) (lf 16980353237) (lf 3490135)) (node (lf 35736342749209) (lf 869298094524989600) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 10994736873683535806474) (lf 5436448843) (lf 139104664576213) (lf 16643981347)))) (node (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 1504253957957566478) (lf 1121530463204868280)) (node (node (lf 3422773267) (lf 15436914790) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 118761685827734) (lf 3277107)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 10773348927599370633250) (lf 1630279) (lf 139104127393965) (lf 15369175064))) (node (node (node (lf 2885804043) (lf 15369453626) (lf 2885804043) (lf 2885804043)) (lf 3288670225) (lf 14027423888) (lf 1139544861982818492)) (node (node (lf 12147957909) (lf 138555109113976) (lf 12147957909) (lf 12147957909)) (lf 1515577) (lf 51133398278171) (lf 3350935)) (node (lf 120409073868939) (lf 106115557187765) (lf 1892455) (lf 3424627)) (node (lf 96218610196615) (lf 7047028807) (lf 64329148555347) (lf 827422))) (node (node (node (lf 112709673787531) (lf 14362001475) (lf 112709673787531) (lf 112709673787531)) (lf 63225878437907) (lf 133605361361107) (lf 3195139)) (node (lf 47832446984199) (lf 94300641436780481642561560) (lf 53332555817037) (lf 3244363)) (node (lf 990895282450497676) (lf 9298023808194401697964) (lf 8121032777) (lf 3359103)) (node (lf 11342766217) (lf 7181262859) (lf 66528306159701) (lf 14362632278))) (node (node (node (lf 44533509398543) (lf 14630518874) (lf 44533509398543) (lf 44533509398543)) (lf 8929061901273685835922) (lf 14295916693) (lf 3408159)) (node (lf 84122774184073) (lf 136901614182553) (lf 6510338135) (lf 3539291)) (node (lf 53330676293663) (lf 106115221553312) (lf 130307900334283) (lf 9664462864)) (node (lf 102816082649227) (lf 14027432139) (lf 9298276040563618513108) (lf 12215238710))))) (node (node (node (node (node (lf 1335431) (lf 14631157850) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 15906513101) (lf 2039929)) (node (node (lf 114910844559501) (lf 133055537627226) (lf 114910844559501) (lf 114910844559501)) (lf 7852236853) (lf 14832803989) (lf 3178789)) (node (lf 101715094462601) (lf 33539064487979) (lf 6376087583) (lf 3408225)) (node (lf 12953329817) (lf 811075) (lf 8389501035) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 11879702699) (lf 663629) (lf 14020102025498824900668)) (node (node (lf 14161191059) (lf 16644874360) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828630) (lf 119311441666201) (lf 3506487)) (node (lf 50029859659787) (lf 1548349) (lf 1089997568963535010) (lf 3506539)) (node (lf 1482921) (lf 6912925767) (lf 1925295) (lf 138548666662936))) (node (node (node (lf 10403029131) (lf 12885450816) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 63228026200147) (lf 1056893)) (node (lf 47830433718291) (lf 66524816023607) (lf 12765570287405265141786) (lf 3522881)) (node (lf 12684845205) (lf 139100906021045) (lf 1612345848116068390) (lf 3375481)) (node (lf 127005875364007) (lf 13490512009) (lf 1666395090623021106) (lf 16643981342))) (node (node (node (lf 918828891648401546) (lf 16643981379) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945179827) (lf 1089990970954121427) (lf 3326211)) (node (lf 118207768879239) (lf 106115288719513) (lf 12839366271999406669900) (lf 3490127)) (node (lf 86441664234464075638292494) (lf 35737953509409) (lf 136904835670185) (lf 3506559)) (node (lf 12416524425) (lf 129206375243915) (lf 68727597867061) (lf 1876003)))) (node (node (node (node (lf 89070240874630) (lf 15436464230) (lf 89070240874630) (lf 89070240874630)) (lf 4094042157) (lf 15906480269) (lf 1693423836756607032)) (node (node (lf 7674566190327676371080) (lf 1876064) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16443154611) (lf 1540282755446358086) (lf 3309861)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 53332555735073) (lf 3539297)) (node (lf 352291) (lf 1679561) (lf 68726792478765) (lf 11678187544))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 792729753094504590) (lf 6510223377) (lf 139104664527037)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 101717107957911) (lf 1117012018962530504) (lf 3359035)) (node (lf 10404369013426299748362) (lf 68723570860085) (lf 860261) (lf 3375473)) (node (lf 1876149) (lf 127008023060679) (lf 7315726385) (lf 12214255646))) (node (node (node (lf 11476787339) (lf 12885729344) (lf 11476787339) (lf 11476787339)) (lf 797232803100295312) (lf 63228026183699) (lf 8658034785)) (node (lf 47832447000599) (lf 35737953542169) (lf 120960977617098) (lf 3227973)) (node (lf 12684796045) (lf 12953559221) (lf 1044962122311188646) (lf 3506553)) (node (lf 1384489) (lf 14564270217) (lf 134156727894226) (lf 12214255651))) (node (node (node (lf 2080497675) (lf 14362124374) (lf 2080497675) (lf 2080497675)) (lf 133603213631667) (lf 1744981) (lf 3514795)) (node (lf 819738705199775878) (lf 136901614297241) (lf 139103053766861) (lf 3359063)) (node (lf 10551960965571011592206) (lf 11806492703664302850080) (lf 1630362445917470794) (lf 10939924496)) (node (lf 58827831877675) (lf 128656552321162) (lf 139104933028083) (lf 15704342563)))) (node (node (node (node (lf 4764852231) (lf 16912859260) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 5436399631) (lf 136905574121656)) (node (node (lf 1812127763) (lf 16643981408) (lf 1812127763) (lf 1812127763)) (lf 16443220149) (lf 119311441748119) (lf 3244331)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 12987084341976450596896) (lf 3359079)) (node (lf 1400995) (lf 1876173) (lf 139104127639757) (lf 117657945423896))) (node (node (node (lf 900812294115631238) (lf 119859250413626) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702993) (lf 5436416017) (lf 139104597409980)) (node (node (lf 10268876947) (lf 138554169589866) (lf 10268876947) (lf 10268876947)) (lf 101167352135830) (lf 1117012018828214424) (lf 3178813)) (node (lf 14698111115) (lf 11658630518499585720364) (lf 1908965) (lf 3482023)) (node (lf 56628540137479) (lf 126457260597382) (lf 1657395038864932912) (lf 14362001438))) (node (node (node (lf 13624500363) (lf 133053792796736) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 120410953392339) (lf 8657838145)) (node (lf 30238650327047) (lf 66524279021593) (lf 120410617757850) (lf 3211591)) (node (lf 990879889287708812) (lf 16980123837) (lf 7047274537) (lf 3391869)) (node (lf 7046897705) (lf 7181279307) (lf 133605831098546) (lf 12885426211))) (node (node (node (lf 79174434898054) (lf 133055269191766) (lf 79174434898054) (lf 79174434898054)) (lf 8929061901273753084066) (lf 14564368595) (lf 3244315)) (node (lf 963870385950048390) (lf 106115288604825) (lf 16980353229) (lf 3359067)) (node (lf 53328528793625) (lf 106115490054320) (lf 15906726115) (lf 105562780467216)) (node (lf 102816082665643) (lf 6241755211) (lf 139104664576181) (lf 16644333688)))) (node (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 1504253957957533710) (lf 2072701)) (node (node (lf 5570256915) (lf 15704342629) (lf 5570256915) (lf 5570256915)) (lf 31339772796967) (lf 118211594469526) (lf 3309875)) (node (lf 1269787) (lf 103366643826858) (lf 106994141352965631956762658) (lf 3506535)) (node (lf 1384611) (lf 5839069255) (lf 1135037413930598604) (lf 126454038577176))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 4362477585) (lf 14027391120) (lf 1139544861982818492)) (node (lf 14295441557) (lf 35737953558581) (lf 51133398212635) (lf 3375425)) (node (lf 981886983751221386) (lf 106115557187757) (lf 57731273482279) (lf 3277173)) (node (lf 100616656707719) (lf 7047094345) (lf 64329148555315) (lf 1875998))) (node (node (node (lf 11610988683) (lf 786499) (lf 11610988683) (lf 11610988683)) (lf 92487031301390908245950482) (lf 133605361377491) (lf 3227907)) (node (lf 84023517546404981246148614) (lf 106115288719541) (lf 68725987057755) (lf 3342667)) (node (lf 990895282853150860) (lf 1581121) (lf 8121032745) (lf 3383707)) (node (lf 15637749927) (lf 58829979607051) (lf 66528306159669) (lf 14630469667))) (node (node (node (lf 97316511015053) (lf 14630559834) (lf 97316511015053) (lf 97316511015053)) (lf 3825639475) (lf 14832836821) (lf 3440927)) (node (lf 101715094462613) (lf 7084382990303170461848) (lf 794719) (lf 3244381)) (node (lf 53328528744465) (lf 869298094524989600) (lf 130307900137643) (lf 15369109520)) (node (lf 129205167055019) (lf 14832738507) (lf 9298276040563618513076) (lf 12483674170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x165245fc45f0931 0x8fc40048c18a62 0x13fc20d48c38ee2 0xe1c2a148c5885a) (w 0x64c2a248c78702 0xf241cd48c9831a 0x233611f87869197 0x19ea38bc75f0e2d)) (q (w 0x233e35f867b8ebe 0x23464488553112d 0x5a2469c75f0d7d 0x19c436348d58252) (w 0x235e3a6874a8d8f 0x1cce3a5874d0e65 0xe6a46cc1291071 0x1d3438448db894e))) (q (q (w 0x237628b874b8e96 0x140428b48df8c1e 0x154c30548e182fa 0x239633d870491c7) (w 0x19ce339875d0c85 0x1c12473c75f0e8d 0x1d7c3ae48e98ebe 0x23b6321870511d7)) (q (w 0x1d7c35748ef8a2e 0x23c621c87808d5f 0x67436987030d1d 0x19b438e48f3871a) (w 0x1d1a47bc54911eb 0x23e632188eb91d6 0xaf415b48fb91c6 0x23fe1fe88ca91fb)))) (q (q (q (w 0x1caa480c6710d09 0xe342ca86cf0e8a 0x1cae3b386428b2b 0x1a1432186710ed1) (w 0x240e06182b68d0b 0x241621c817f0a2d 0x5aa483c0e70939 0x5e43be49098252)) (q (w 0x9cc007490b82fa 0x1d4434d490d8332 0x1a6e0ce825f0d0e 0x1812487c32d06d1) (w 0xcbc3134911852a 0x1272489c6450bce 0x5b248ac3c10792 0x9d248bc1770196))) (q (q (w 0x85c31b49198512 0x61c426491b842a 0x1bfc3a286ce923b 0x186a48fc4e7071a) (w 0x17bc2e949218952 0xdb4467816c9247 0x216c1a08844924b 0x24a617881b0924f)) (q (w 0x249c1ab834d1061 0x24ae3ee800e924f 0x1b92496c70d0e15 0x24be3b286e58e6e) (w 0x1a92373c70d0dcd 0x239428a466b8cd6 0x1d5c3ac86c08d4b 0x4cc09b800e9263))))) (q (q (q (q (w 0x1bde3af86f69267 0x1ac249ac66f0d65 0x24de33e86b18eb2 0x226249ac9350df5) (w 0x20e249cc839069a 0x226249dc8310cae 0x1f84007493d8c96 0x24fe37b87548fc3)) (q (w 0x3a4a0c7fb001d 0x1f9400747d98fb2 0x1f563ea800e8fcb 0x24a23b1c7630c85) (w 0x128c46d492985ee 0x1414284886a91b7 0x143428487b69287 0xe6c3f4800e928b))) (q (q (w 0x251e3af86a08fd3 0x94418849498d7e 0x25363a686f29297 0x1bba4a7c4930cfe) (w 0x19ac33f49518ebe 0x1f463e8800e92a7 0xdea4aac94d0dc5 0x25661aa89578482)) (q (w 0x212440f82c710f1 0x2576277839a92b7 0x1d5a4afc9510e09 0x19bc34149618eb2) (w 0x213416388968cdf 0x1d4c34446839046 0x24a24b1c19d0d56 0xcfc1a188ab0ff6)))) (q (q (q (w 0x259e12081b092cb 0x25a645587fb102e 0x1a720b3c94f02cd 0x198e34682610cc6) (w 0x25a64b48245102d 0x1f7643887dd0361 0xc7a4b5c6cb0719 0x18da4b6c1970332)) (q (w 0x24a44b7c5390a76 0x1fec0d8492992da 0xbdc49487fb9156 0x19a4348496d85e2) (w 0x17bc30c4669833a 0x259e12289668d23 0x14d44b8c53b0ba1 0x25d61a1832092e7))) (q (q (w 0x25de0ca81990575 0x1b824bcc5ef0ba1 0x25f6382897b8ebe 0x21624bfc7590df1) (w 0x21624c0c64b0c8a 0x1a024c1c64d0caa 0x261e20f89858dca 0x26263268653112d)) (q (w 0x262e0ca81990569 0x26363d6850b1009 0x259c114828b0569 0x253c0b649679316) (w 0x262e28687ac929f 0x190c1b688d30eb9 0x212c22488568ebb 0x263e2a9854691a7)))))) (q (q (q (q (q (w 0xb6e452896305b5 0x3a4c8c7cd001d 0x146c3e1497792ee 0x146c44949938f8a) (w 0x14d429d85ce932b 0x128c22d849a932f 0x72e0ca81ca9333 0x5b24cdc70d0ecd)) (q (w 0x98c18f499d8d0a 0x14ec30b499f867a 0xe6425749a18a6e 0x9b415b49a38726) (w 0x19b439a49a581c2 0x6940d583008cdb 0x1cf63a6873c934f 0x126024804f0119))) (q (q (w 0x134c26b83ff07dd 0xf460f483d0809f 0x26a614482910641 0x1a1c4d5c7510cb1) (w 0x183a4d6c19d0002 0x1d6439d49af8bba 0x1cec3ac87189363 0x1cee1e780368e33)) (q (w 0x26ce45a82c710a9 0x24dac2510565 0x1cc232cc65b0cb2 0x176c2e2465b92c2) (w 0xb1416387a48e63 0x1ff41638800936f 0x19c633886b49373 0x149e0cd85350a4d)))) (q (q (q (w 0xa9235ac6af0ea9 0x154c308453f8a7e 0x13fc28687ba9377 0x26fe2ec8634937b) (w 0x18e24e0c25b1071 0x16e24e1c5d9064e 0xb1c3d949c58872 0x2576275895c938f)) (q (w 0x120430049c9899e 0xdac4a482a69397 0x273626583229293 0x1c924e7c5d90c71) (w 0x96c18847258e6e 0x1c8e3ac872293a3 0xc3a4e9c24d0119 0x121431d49d58ce2))) (q (q (w 0x1ba63a886e893af 0x16da4ecc3430c71 0x161c31549db8462 0x277e166885893bb) (w 0x126c4f0c3c3076d 0x117c26b49e3893e 0x279e2c385b693cb 0x127a38dc74d0e35)) (q (w 0xe6a4f4c0270056 0x239c37049eb88fe 0x27b61ff84d291cf 0x185430d82950c05) (w 0x27c63ac86f093df 0x27ce429851b10a9 0x15a217fc28905fd 0x27d630a861903d2))))) (q (q (q (q (w 0x3a4fbc7250ae5 0x8c41be478d8f1a 0xdf4148837a93f3 0x44d586ca93f7) (w 0x169c29246cb871a 0x9644d649ab8b52 0xa5c302425984a6 0xd4c0aa49fd8c62)) (q (w 0x67c007405f80be 0xde40f08300833f 0xf2c1cd430186f6 0x27fe13782ba8797) (w 0xc8a500c26f0649 0xc9c31d4a03867e 0x20142818806940b 0x149629a8524940f))) (q (q (w 0x2826324865710b5 0x1ce2505c4390a2d 0x117c24d4a0d8e1a 0x241e46d8906941f) (w 0x134c508c4850b9d 0x129430a4a1388ba 0x7a430c4a158ace 0xf0c24d41e98c2a)) (q (w 0x18e440b4a17893e 0x198e331819c9433 0x175a4f6c9ed09ad 0x99415b4a1b84de) (w 0x287e3ac867c943b 0x23ae32188eb0c1d 0x23b42894a218bb6 0x28964bf87609447)))) (q (q (q (w 0x1b2a513c6430982 0xc4a514c3d507b6 0x1541f74937926e 0x5b2515c4d3099e) (w 0x1802516c2a712a6 0x190a517c28f0b9a 0xc342e34a318caa 0x25f42884a338aea)) (q (w 0x15ba51ac42d083a 0x257c28b4a378b0e 0x61c1bc4a398926 0x1be650f86f89477) (w 0x287e22584430d95 0x1cdc3b2c7650c85 0xc7a38ec71d0e6f 0x145a51ec28f052e))) (q (q (w 0x1b4217816b11ca 0x154c46e861091cb 0x28fe26f84c491bb 0x1742506ca0d0e15) (w 0x10d42d94a4184de 0x5c41b54a438aaa 0x254e4a982a6948b 0xbe40d84a4782d2)) (q (w 0x16c02c4a499002 0x292e214851680b3 0x72a526c24d06f9 0x14842a14a4f83b2) (w 0xd5c1bc4a518e26 0x29560bb878e94a7 0x266e321899b0de9 0x1d843214a578926))))))) (q (q (q (q (q (q (w 0x137c1a6881694b3 0x286626f8a1914b7 0x29760df82eb0571 0x286252fc4df1445) (w 0xd0451d4a1989b2 0x1d5c3ac876094c3 0x1894531c6430ec3 0x1b5636a838c94cb)) (q (w 0x5c4533c1170f1d 0x144c24982bd01f6 0x1d2438386f10c1e 0x137c31287570eb2) (w 0x12042fa8489102e 0x176447d40fb8bb2 0x1d5c4f884928de3 0x137c07d86250186))) (q (q (w 0x3ee2ec85f5102e 0x20523a4c3571475 0x1bc62e785f10de2 0x1c762a9871d0a85) (w 0x1a824f8c0e90f1d 0x24c431546a191d2 0x24c62bb85ce91d3 0x29ae24c8a698902)) (q (w 0x28e606781811471 0x1bd2536c5f11261 0x1d8431546f58e1a 0x3ec4984a6f8c86) (w 0x29c62c28505074e 0x201252bc0db14ad 0x29b4404881514e2 0x203c40383b714d6)))) (q (q (q (w 0x29b6338876894d7 0x24ca538c643062a 0x15e453584d70f9a 0x1aa636486a89267) (w 0x1b2632182a70ed2 0x29ae24c80290935 0x172c3784a6994d2 0x15dc2eb46f1901e)) (q (w 0x60451146f18de2 0x281c378893094e7 0x189a378c93314d2 0x24c23b0c6430ec2) (w 0x15e437884cf090a 0x16cc50685108de3 0x24ce15e837c9263 0x2022378c5a50de1))) (q (q (w 0x1bc63788a698ca6 0x126253ac42d0a21 0x1dc253bca6b076e 0x1ec0b882310122) (w 0x1c1c53a407b80d2 0x176431287570eb2 0x205c32385cf0e0f 0x1d66176861a8eaf)) (q (w 0x13ec2c285770ead 0xe6c2cb881709be 0x29223abc80d0de2 0x185c3b382891462) (w 0x24c438585510e1a 0x28c640687cd0a22 0x2022524c0cd0f59 0x9c0e547578eae))))) (q (q (q (q (w 0x201a0e5c2b5056e 0x102c2008757099e 0x1bc640686f10736 0x1d5e32985cd1461) (w 0x1742383c6530e0d 0x10b438385770eae 0x205c26f86f10b0a 0x166e27d85970b36)) (q (w 0xe6c23b847b13e9 0x166e378880d0b36 0x16cc383c7370e69 0x194c27d842d0e6b) (w 0x166c40a85530b0a 0x107a2cdc80f1012 0x1b8c28b85b700f6 0x1d7c3a687050e5e))) (q (q (w 0x13f424786ef0de6 0x11042c283a7085a 0x5a203dc80f0de2 0x1ec40246e381b6) (w 0x1924207840708be 0x11741cd8597102e 0x2034378859b100e 0x23e4308407b9012)) (q (w 0x1b4c38187408b37 0x10cc142838d0bd6 0x290c2d9860b0c22 0x154c329872f0e8e) (w 0x1bce2a985428de3 0xad239bc1e10571 0x1b3c1c6474d85ca 0x16cc32d86248d9f)))) (q (q (q (w 0x1ee2d2807a8cb7 0x137c3abc8ed0a21 0x13643ab4a3189f6 0x28c440b85ef0c6a) (w 0x28c621684fb00f6 0x1eb253ac5ef0c69 0x3c0718a5594aa 0x262c32147cd8f9a)) (q (w 0x1444385870d0ece 0x133c26c898b085a 0xe6c518880707c6 0x23a3b3c809101a) (w 0x29a43b34a31805e 0x15543818a508ecf 0x4c0008a1f0cca 0x123c24983db0896))) (q (q (w 0x1b8437788c5083e 0x1c14386875f0e3e 0xe9c27e85110e16 0x77c2b446ef885a) (w 0x131253cc61b14a3 0x257c2884a7b8252 0x1b4c1c6495f8926 0x150c38183a10da7)) (q (w 0x173c0ce85190d1e 0x17642f285e703a6 0x1ce447186110b72 0x1c2c386874f0e3e) (w 0x193449885110b26 0x133a385c42d0aa6 0x136426f880707c6 0x200c404898b0e16)))))) (q (q (q (q (q (w 0xfcc407880b0f96 0x1d9c40a880d0736 0x1ce628c85ce8e3f 0x173c2eb828f0c09) (w 0x238c26c89be8e9f 0x193438287470a22 0x202427d842d0ce6 0x1d9c40a864d00f6)) (q (w 0x1d9e38f8817101e 0x201a53ec3e31391 0x1c7c40b8a7d0ece 0x165238fc80d0736) (w 0x5f43d642118422 0x10744be85148b2b 0x128453b476780da 0x1d7c37088c492fb))) (q (q (w 0x1444377870507aa 0x11fc53a881709be 0x29a44fa83a7085a 0x203440587cb1006) (w 0x203c03d856d0b76 0x1c3437d46e18be2 0x12e450386e08df7 0x1c7c4be8809100a)) (q (w 0x27d423f84ce8dc3 0x4f426b470d8b02 0x25f653686428ebf 0x2034370870d100d) (w 0x1b8638f85f10b9e 0x1bba386c0db054d 0xe9c07d84df0b22 0x1f2c4018a77100a)))) (q (q (q (w 0x20542b685bb1016 0x205c240880f0dc2 0x203a07dc71f0bea 0x23ec40746ef8e3a) (w 0x231447388e2940f 0xf4c53b8805074e 0x205407d8807099e 0x12042ec880f0dc2)) (q (w 0x3ee404871f090a 0x120407d8a771319 0x164449840fb8e3e 0x154c40384df0e16) (w 0x200c2c084cf085a 0x2054404880b0f96 0x205c2e7880f0dc2 0x3ec38f847f0c6a))) (q (q (w 0xe9c38e458180f6 0x146440a880f100a 0x3ec3708a770b9e 0x2fc24540fb8b02) (w 0x3ee4c580fa8917 0x27c22c0c97d0621 0x1c2e40089b905aa 0x205a38ec64f1011)) (q (w 0x136426f871f8c6a 0x24c6193837691cf 0x1b8440a871d01f5 0x190c51284c281f7) (w 0x1c761a083208dc3 0x23124bec3a70835 0x169407d498d874e 0x27c60d9854481f7))))) (q (q (q (q (w 0x123a512c06d1339 0x24bc3214a6d9336 0x29f6036816a925f 0x261e036898702d5) (w 0x149253fc2e90c31 0x66413d45258336 0x17f629d85fc84f7 0x180a300c53b0c01)) (q (w 0x66c29446038a76 0x9e60cc82788a53 0x80a102c1970409 0x6540e64203832e) (w 0x9f60cc827c839b 0x9da2ffc53b0bfd 0x66413a42778332 0x244629d891084eb))) (q (q (w 0x168a302c53b0c09 0x14dc2b445a38a72 0x15ae29b856a8ad3 0x16822cfc5390b3d) (w 0x66448c45a18a72 0x230e1af88c29233 0x26aa4e5c53b1395 0x14ec51749ab8336)) (q (w 0x27f624289fc945f 0x238a0fac18f03e9 0x14cc2f548e38c9a 0x238632b88e08bd7) (w 0xf821d6c3810759 0x14bc2b043e18706 0x17b629985ec8ac3 0x9822f4c5330bd1)))) (q (q (q (w 0x64412f42618322 0x6e60c681b884bf 0x114222ac38508a9 0xe142294451870a) (w 0x7ce0c781f288a7 0x147228fc1930a3d 0x64c290451d8326 0x245e28089168a43)) (q (w 0x23524ccc0e31331 0x39452e48d58a0e 0x28fe27d8a3e94bb 0x25b2482c6531209) (w 0x194c505496592ca 0x1a6e0c8869a92db 0x28d216dc7f505b5 0xe0c5144a358ca6))) (q (q (w 0x239628688e49453 0x287a52fc4fb14bd 0x13f44af4a1f870a 0x257e286898689fb) (w 0x235246ec64f11b9 0x1994000498782e6 0x199e33380008ccb 0x232ec65d0001)) (q (w 0x1984000465f8cbe 0x1986343819c8003 0x672343c6890339 0x1a340ce46898d16) (w 0x676347819c8d17 0xe32346c6cd0719 0x1da4321438d8da2 0x1a3e3a886948c87)))))))) (q (q (q (q (q (q (q (w 0x1a1a32ec7530cb9 0x1d4c34646878ea6 0x197e3a2865e8d1b 0x1b3a344c7450d11) (w 0x1cb438846958e8a 0x639680008d9b 0xe32345c72d0d15 0x1c0c36c438d8e5a)) (q (w 0x199638186648d9f 0x199a368c7030da5 0x65400746678d7a 0x68e0d1800e832b) (w 0x3a0cdc19b001d 0x6640074197832e 0x6860d0800e8333 0x3a35ec7ab001d))) (q (q (w 0x1fcc00746d38fda 0x1c0e3fb800e8db3 0x3a388c7f1001d 0x1c0d8400f8ede) (w 0x2e00581b0800f 0x147a006c00d0361 0xe1c28e41b1870e 0x147e1c385208a3b)) (q (w 0x14720d8c52d0361 0x14b428f451d8a5a 0x148629a85288a3f 0x28ba294c5351355) (w 0x14ec4fe472d88f6 0x1d46325890e8e8b 0x1b8a3a9c3431251 0xdc44b346e38a16)))) (q (q (q (w 0x1da627f8a3486e3 0x297a3b7c17b11c9 0x142c52b47ab8c92 0x12540b284208fdb) (w 0x25fc4a686e5098e 0x1fc652c87630eca 0x24623f9c3d912f9 0xd8430647f7855e)) (q (w 0x243e05985d091cb 0x24a600580070331 0x243e2e7890f08d1 0x29624b3c3d9098d) (w 0xf64513497d92fe 0x15642ad88f29357 0x18962c386248ab3 0x1afa4fec0530405))) (q (q (w 0x1c1c2db4a278ce6 0x1a7e332869e8e0f 0x28424aac9550841 0x11ec2eb4a1188f2) (w 0x26140b54a2f8ba2 0x28da52bc421146b 0x7ca52fc7650e4a 0x297c408412b8256)) (q (w 0x1a64095865894bf 0x8341fd86d112d6 0x131c01e83a9073e 0x106c2b785750982) (w 0x1b9439286fb083a 0x200c40587650e56 0x168a095c3d90f96 0x2a0e31c8a81843e))))) (q (q (q (q (w 0x5b406c80d30ccd 0x2a1e19a8668950b 0x1ce2544c35306f5 0x2b423447398882) (w 0x24be497841c9517 0x2642546ca2706dd 0x2a3e005800d000e 0x944548c4410ba5)) (q (w 0x1a1634281689527 0x1b42188a350839 0x2a560f788f2946b 0x23f2537c58714dd) (w 0xd0c31d48fd84a2 0x24c615e8930952f 0x1ffa383c5870e0d 0x76415a4a998272))) (q (q (w 0x47c22084d29537 0x118c24f4a9d8922 0x2a865318628953f 0x2042551c6c706d5) (w 0xaf41bc4aa58b4a 0xbcc17c8a8e954f 0x289c1b54aa9901a 0x276e2c289da9557)) (q (w 0x291a4fcc9f90b6d 0xb545334a4784b6 0x1c2e40082bd0e16 0x15742af820f11e5) (w 0x16cc2db86271226 0x240a533c72f0eaa 0xec263490384a2 0x1b443904aad883a)))) (q (q (q (w 0x2abe2d2880e8e43 0x59e1d3806d02cd 0x126c53580a91321 0x133c26980551563) (w 0x1d8222bc4571567 0x164447947618b0e 0x8c42dc4ab58b26 0x184415e860906fa)) (q (w 0x1d1c305872f0e8e 0x2ade2c385b28c13 0x134a541ca830c69 0xf4c2674ab9823e) (w 0x1b9c24a841b0882 0x2aee3b1872b129a 0x1c7a55ec32d0eb9 0x180238fc5d90bb6))) (q (q (w 0x28c0604abf852e 0x127a560c15f02b6 0x9424f4ac3873a 0x18d455f863a958b) (w 0x18e403d8a80957f 0xe6c2fa84d911ce 0x204c3ab8a81901a 0xf450f4ac7885a)) (q (w 0x15d4462841d0752 0x1f2c40583d90256 0x1b9c52c8723085a 0x4ae0d88aa50e56) (w 0x157426d86d10e26 0x235c496860b0a22 0x202c40287630e56 0x14f421688151006)))))) (q (q (q (q (q (w 0x1a3436b83ac9593 0x231420e855d002e 0x1cac46b86e70c16 0x136c565c42d0ec6) (w 0x14f41f988031016 0xf642468815140e 0xe242294acd900e 0x199c36d86ed075a)) (q (w 0x131400b803b013e 0x25ec37b88c50982 0x2b3428887690e0a 0x10b43e5880307b2) (w 0x281c29e8807158e 0x2b24552848d102a 0x2b1c1f98815140e 0x1a420e409f900e))) (q (q (w 0x8c446183d90122 0xd5c2db88111002 0x16142078597080e 0x144426c88e70c72) (w 0x19cc373892d0e5e 0x17641c4c42d0e56 0x27e4038ac7013e 0x13021f9c80d151d)) (q (w 0x27c40b46db87b2 0x136452d863a813f 0x230e1d38aae8ed3 0xaf412882b71371) (w 0x18ec47585c506ae 0x1244061873d0e3e 0x26e64028763129a 0x131c02080970ccd)))) (q (q (q (w 0x199a52dc3d90ae6 0x171c04c8a29155a 0x26e42c28a5b0a3a 0x136c36886d50e26) (w 0xe7c1d484d909ba 0x123c2488511074e 0x25fc39186e7125a 0x2964395894d0e7a)) (q (w 0x200c405842d0ec6 0x26e640284490f96 0x123c26084130a21 0x1cac4a6897f125a) (w 0x202252dc76314b2 0xeb2547c8151372 0x107446283ad802e 0x8241894aad885a))) (q (q (w 0x18e40ce87ff064e 0x202c2ec85df1432 0x170250cc4d90f96 0x12fc28e8a190976) (w 0x1b5c3898aad07b2 0x157c2ae868d0da2 0x202c2d985b70aa6 0x10b426d84dd1006)) (q (w 0x1d8c39e86430ce2 0x19cc397872b0dce 0x23ac1ab870a9433 0x2afc38f863b0912) (w 0x16ec50c858511ce 0x202426c848d102a 0x10b43ab4489951e 0x205c40484890e17))))) (q (q (q (q (w 0x1d5e2248a5a8913 0x201c4048489013d 0x13d427b839a813f 0x20041ab863b0913) (w 0x14543d6880d02fa 0x122a547c72b125a 0x2022245c5f508b2 0x12344dc4aad8e16)) (q (w 0x26e640a88091432 0x16144738481157d 0x136440485bb1372 0x1bc42ec8aca9373) (w 0x200c40586730712 0x1ec40883d9102e 0x204c24688150b0a 0x28661ec8aa48de3))) (q (q (w 0x1374401880b1596 0x1764503853d09b6 0x12bc24686f111ce 0x26e44098a81072a) (w 0x202455684dd09b6 0x201c04f8817102a 0x1bc651984c6813f 0xdaa4dcc1810f1d)) (q (w 0x74c3064a078302 0x1c2a540c55f0b72 0xb444754aa589be 0x8d4368819d0bbe) (w 0x16cc2db855f0aba 0x13743b2866d085a 0x12e404f4ac789b6 0x5c428b4ac9954a)))) (q (q (q (w 0x2b3622084989597 0x2b3e46284c1073a 0x8c4400835706f5 0x2afc2c285b7158e) (w 0xe443b2866d0b76 0x1cac4968acb1592 0x205c38584d9085a 0x200c3e58815154a)) (q (w 0x2b42364ac79016 0x106a564c49d0932 0x10821d6c41d075a 0x28a432c84c50076) (w 0x147c24985490032 0x1094368896b0e26 0x25fc373892d0a22 0x2964395894d0e36))) (q (q (w 0x296c221844b0ec6 0x108200cc80f074e 0xea61d484930026 0x10842ba83a70361) (w 0x203c50c83ac9453 0x1a3436b842d091a 0x17aa346c8031016 0x238c36bc611050a)) (q (w 0xe3439f868d0aa6 0x24b4565809f0772 0x1d8c39588d70dce 0x2054401880b085a) (w 0x137c26d84dd0972 0x173a04fcac70e16 0x182a346c5f508b2 0xd5c1bf46d78dae))))))) (q (q (q (q (q (q (w 0x123c25d88c486ff 0x1c4c095880e9433 0xe9c401880b0da2 0x25343738a19073e) (w 0x136c26e87630e56 0x2b1c385809f100a 0x4ae074849c813f 0x1e3a563c5f70ba1)) (q (w 0x106a524ca3b1492 0x199a565c3f907ee 0x107c20d803f0026 0x124c04d845495a3) (w 0x11345684ad3891e 0x1a541cf848f0926 0x2b5627486ff0e02 0x1bb256bc1630f59))) (q (q (w 0x124c04d845515a2 0x10041f74455891e 0x10a41cf845495b3 0x3ec1dc838c873f) (w 0x123c56984410dd6 0x2b6e40988031016 0x189a56ec18906f5 0x164c56fc5b7041e)) (q (w 0x14742e1827f033a 0x182c2ae86d10e26 0x1cf42ed8a211502 0x29644b0876311ae) (w 0x182a28ec7650cda 0xcda540c5b30c42 0x299c1b38283041e 0xa0e2ed8a210c4e)))) (q (q (q (w 0x8240ce891303e5 0x6c452f857107ba 0x20442c385b70506 0x1f2c401880b155e) (w 0x29644b087230ce6 0x154c38987650cda 0x1a5436886970d72 0x138c540855f0aba)) (q (w 0x235c401880b09ca 0x145c3b2866d0ec6 0xcde216872b125a 0x8c41b3837f1001) (w 0x244e1fd837f8b6e 0x200c40582bd15aa 0x205c0b8842d0f96 0x200c4058ad494cf))) (q (q (w 0xd641f94a818f96 0x2b5c2de8490955f 0xfec1fb841d0ade 0x253453388eb1502) (w 0x1b9c52c87230ec6 0x24b428b87650cda 0x13a2533c42d0e56 0x244c274c6950dfe)) (q (w 0x200c40582bd0dff 0x13a2489c81702e2 0x173a540c8031016 0x2b5c28c84910882) (w 0xfec1fb841d0ade 0x244c47585d91502 0x20445338813073e 0x1f2c401880f0b4a))))) (q (q (q (q (w 0x29643918763129a 0x145c3b2866d0dce 0xcdc216872b125a 0x244e04f8815100a) (w 0x1bbc24785bd08a9 0x244c29e83a711c6 0x27c40a87cb1006 0x235c4a6842d100a)) (q (w 0x1bbe39586e70ec6 0x244e40088e10f59 0xaf448983571491 0x11c423a849111d6) (w 0x24b419b88170dde 0x10b43b1872b129a 0x2a19bc815100a 0x39c24f46ef869e))) (q (q (w 0x106c01f83e09227 0x100c0474a49883e 0x7c3c7818511b6 0x30c333849f018a) (w 0x5ac0b4806900de 0x108c214850f0daa 0x1f2c401880b101a 0x7e00884e309ca)) (q (w 0x5dc1ce89130f1d 0x1dc400f85170836 0x1eb44c88ab10ede 0xf4c08f80550266) (w 0x136422f84cf09a6 0x1ae414185b6803f 0x157428e86950b0e 0x182c216851711c6)))) (q (q (q (w 0x138c00f88130bb6 0x1f2c401880b09ca 0xcdc04f8807102a 0x235c32189010ce6) (w 0x1b9c52c89610ec6 0x1d94336872b125a 0xaf42ae86fe818b 0x200c40588eb0c16)) (q (w 0x1d94336876311ae 0x24b428b8171102e 0x1b3c1d642838e56 0x200411a819d0aa6) (w 0x1574274835707ee 0x16142d985b70abe 0x17642ef871f0c72 0x1f2c401880b0506))) (q (q (w 0x1d9433686e709b2 0xa0e395842d102e 0x2afc15e858506fd 0x5c4141846f135e) (w 0x20542dd842d0a2e 0x235c19b848d09b2 0x19b4395892d0ec6 0x27c06288170eca)) (q (w 0x1f340738a54818b 0x106c1ce849f0507 0xf4c02a842d0a2e 0x204c22f84cf09a6) (w 0x1cac373892d018a 0x27c403833709b2 0x16e41fd8210813f 0x8462a980c58b66)))))) (q (q (q (q (q (w 0xcde1fd83f70add 0x1c2a1bfc45f1565 0x4dc4f2409f813e 0xfde1d78498875b) (w 0x18921d6c3e90759 0xd0c19143fb8bb6 0x18e42e6832088df 0x1a5609c83208a3b)) (q (w 0x9e235cc2970c09 0xc9419186cf8516 0x1c7e1d8849c8dff 0xa9a352c6a502d1) (w 0x4d4191476f84a2 0xdba100c2010f9b 0x2c423549af8d7e 0x47c4a54a5589aa))) (q (q (w 0x123a533c4d30ba6 0x11042474a81874e 0xb4c11d83689563 0x18a42f385e5156a) (w 0x16442d94ab38c56 0xe441d78ac88b23 0x134c22085c495ab 0x2b861a0837a95af)) (q (w 0x135204fc09f1011 0x9bc15a4ae387de 0x23ac4e1836a95cb 0x13c4276839a9387) (w 0x1a2434b81f495cf 0x2bae476851495d3 0xdda2b0c7210ac1 0xa2413d472185d2)))) (q (q (q (w 0x1452576c2bb0572 0x12841cd4aef885a 0x58c28b4af1894a 0x1b941d38abb083e) (w 0x10b4395892d0eca 0x127414185169577 0x5dc28b4283873a 0x1442579c4a90f1e)) (q (w 0x12ac1cd4af589c6 0x2aec4034af7895a 0xfa4141841a9577 0xc4c54c428387a6) (w 0xdf254cc11f0c46 0x1e3c4008af985f6 0x14540b8817702fa 0x13542c181ed1532))) (q (q (w 0x16e42c282310506 0x20344f785510b66 0x1b9452c86b1102e 0x1cac49687650cda) (w 0x2bcc04f8457085a 0x27c55d8805085a 0x149c40387ad1012 0x1694407872b125a)) (q (w 0x11fc20288ca8507 0xa0c26c8aac88af 0x232e52a84ce8507 0xd5c4f7c2fb06f1) (w 0x5dc0be878f1002 0x10b428b4a5582e2 0x1cac4968a551533 0xa0c3d68809013e))))) (q (q (q (q (w 0x2956196836a8507 0x134a0eac1d50ac1 0xcb41b645618266 0x19cc39789f89577) (w 0x5f43c7880105f6 0x10b404f817102ee 0x10b42c388ef13f3 0x1eb440488171022)) (q (w 0x1c1454c42838506 0xd6c1f94a998ce6 0x26d615e89b495e7 0x161457dc3570c75) (w 0x145c47089f91002 0xb8c30b49f9885a 0x23b44fc4afd8bf6 0xa0e3d688090506))) (q (q (w 0x202414184d90e15 0x17ec1a386388507 0x1e3c51c87fc91db 0x2aa417e82ed1002) (w 0xc8c05782789473 0x28e41f94aff863e 0x2c062d285269473 0x2c0e330868f03e5)) (q (w 0x17063b1873d0b81 0x2c164048aa5102d 0xb8c30c4b078506 0x2c2e14b86029613) (w 0x18ea586c11f0d09 0x2aba587c59906b6 0xfca557c63903d2 0x154430d8afd05da)))) (q (q (q (w 0x2c462c285990b66 0x674140853f0b85 0x20040c0823506d6 0xaf417e82f90f1e) (w 0x1ff436885510c36 0x2c4452185b70b66 0x1f2c401880b0b0a 0x7d4189453f839e)) (q (w 0x1ca41ed84bf0d1e 0x16cc1d088c1118a 0x8d430d8551018a 0x202c1b5836d057a) (w 0x10b426d84dd1006 0x12fe019811a818b 0xd5c40085950189 0x1da431d87ff064e))) (q (q (w 0x17ec1f9842d0a7e 0x136c5878aaf0bb2 0x20242b684d909ba 0x1afc583809f0c3e) (w 0x1cac37386730e5e 0x1ac43b1873d0cd6 0x203c409828314b2 0x1d5c14140c58b4a)) (q (w 0xbf44dc453f9026 0x2aa41f9868f9002 0x154430a861b0bf6 0x1ca62c285990b66) (w 0x10b404f8567151d 0x186c554868e9183 0x10b428a83f31182 0x27c2fd86730e0a))))))))) (q (q (q (q (q (q (q (q (w 0x15a41e28ac88d1f 0xf4c10985829183 0xe7440088c506f6 0x1a3c1ad8ac90b2a) (w 0x5c439586e70bf2 0x10b438285150e52 0x14fc40284b90a4e 0xa0c339872f018a)) (q (w 0x27c4048b070b4a 0x27d41c888c08a4f 0x2014293861503d2 0x20242d280c50a7e) (w 0xa0c25c809f101a 0x1e3c06787fc818b 0x196a293c2ed05fa 0x297c21685870b7a))) (q (q (w 0xa0c26f89ab07b2 0x14fe2a888111026 0x1d5430a85d90c49 0x137c408809f0ce6) (w 0x202440b853f0506 0xd64579453f818a 0x189626c863b0b2b 0x10b42d985850e16)) (q (w 0x14fc404809f0aca 0x196e339872f0aa2 0x1bc40f8844f0ccd 0x136c3b486d50ffe) (w 0x1f2c401880b09ba 0x113e2b785850aea 0x20142278acd1355 0xe741d383ab0742)))) (q (q (q (w 0x196c407851b0a86 0x1bec38d873d0e46 0x204c395876314b2 0xa0c062881107b2) (w 0x113e2a8853f1012 0x16dc2d983bd03a9 0x202c2c2842d118a 0xef629e86071006)) (q (w 0xe7431281db0a9d 0x137430d83bd118a 0x281c40043bd89b6 0x1ff417782e90f1e) (w 0xaf42e1830704b6 0x1ffc30a861b0bb2 0x15bc2ba85850ed2 0x1c8c1de880f0a36))) (q (q (w 0x1afc39786e70e7a 0x19cc395876314b2 0x20441ec85211026 0x14fc4048283018a) (w 0x20121dec44f013e 0x1b9c37d8449159e 0xf64409872b1356 0x202414180c51022)) (q (w 0x2a9414140c5877a 0x13644fc87ac877b 0xef440b88050eae 0x204c14186730e0a) (w 0x20043098a52889f 0x145c0b881810712 0x2bc4254878f085a 0x20343398705089e))))) (q (q (q (q (w 0xef440b80c50506 0x2a02062c809013e 0xef64cd82838892 0xc7a227c5f31611) (w 0x175a0fdc26f03f6 0x257453a453d88ca 0x1ee406807b0a7f 0x184e26c85950c71)) (q (w 0x18964bd86f7159d 0x133a32dc5850c6d 0x29d2347c40b0802 0x1a3c57846f189de) (w 0x15942ca46f788be 0x1d5e202839a8e53 0x1eb23b4c26f0641 0x12a43c787ab02ee))) (q (q (w 0x623ffc809013e 0x15b407d85a50772 0x16ec3e588031016 0x202452d8441018a) (w 0xec3898a288033 0x109450f86d10082 0x14441d48a3f0852 0x1b9c37a86fb0e46)) (q (w 0x19cc3958a590e0a 0x110c00c881107b2 0x137c3ff880514b6 0x16ec3e588031016) (w 0x1c2a07dc809018a 0x1c1433786e7003e 0x201c40486730e56 0x2ada00fc0c501f6)))) (q (q (q (w 0x2ac42e743a9885a 0xee64078525074e 0x1b9c37a84e308a9 0x10b41d3872b0e16) (w 0x16ec3e58803084b 0x169440780fb1012 0x1ffe00f8805018a 0x16dc272839f03a9)) (q (w 0xea4212870b15ea 0x1cbc382842d0b0e 0x1cac37a86e70ce6 0x20143ff81d59022) (w 0x202c40b80fb003e 0x16ec30387cb1006 0x7e404809f018a 0x2bc42cb84f714e9))) (q (q (w 0x31400f809f101a 0x1b9c37a8a1881f7 0xe9c404872b0032 0x3ec40285a5101e) (w 0x1b7c1c58a488033 0x25ec4a88ad108aa 0x144427e8705018e 0x16641488a38818f)) (q (w 0x31c26c8a750c72 0x185c2d2880f074e 0x12b41e6842d0f1e 0x201400c880700f6) (w 0x1f2c401856d01f6 0x27c2f788090b76 0x1c2a00cc0c5003e 0x17bc40485650c26)))))) (q (q (q (q (q (w 0x1ee062801f013e 0xe241938a451001 0x1364309863905f2 0x1ec30b82bd155a) (w 0x7c04f85ef1012 0x1ee33986bf018a 0x27c4068af10b56 0x6942d140c78032)) (q (w 0x1ec55688e70c26 0x7c04f85ef1012 0x20141dc8019018a 0x17bc39586f5018e) (w 0x64062801f013e 0x2bc437b86f080f7 0xa9c5498490818f 0xdac35f894712a2))) (q (q (w 0xbb43c787fd0302 0xfcc40082fd0a4e 0x185c15e82911552 0x18e4193821f0e52) (w 0x202455684d914ea 0x201c06388050bde 0x27c062801f00f6 0x110453640fb901a)) (q (w 0x203c29283a70b9e 0x201c063880501f6 0x7c2f7801900f6 0x6604f80c5101a) (w 0x7542dd88c315b5 0x181c3e588031016 0x138c39586f50b76 0x2014404881709ca)))) (q (q (q (w 0x27c55684d906fe 0x640628b05100e 0x1ee031808c803f 0x1cbc2d985950cb5) (w 0x17bc1a6863681f7 0x10b433980fa83ab 0x18542a881e91012 0x7c06280190bde)) (q (w 0xcfc1bb4019813e 0x27e0f28568803f 0x16da062c5990c6d 0x2b9c26a40fb941a) (w 0xe26396863c86ff 0x18a205cc0b90169 0x1d2c289438b8bb6 0x8d411d8668873f))) (q (q (w 0x156c0da85448773 0x109606d816c87e7 0xde222ac27f0d35 0x1d042f444fd8312) (w 0xffc4f545278da2 0x118c075849a8ab7 0x184e2f885ce8b2b 0x196e232813b09ad)) (q (w 0xc9236fc28b04e9 0x1b443a046f184e6 0x16cc50685168def 0x1d060f885748e53) (w 0x11b2232c4650ac1 0xe542d1456188ee 0x1f2e22484908e97 0xc823ffc449091d))))) (q (q (q (q (w 0xd3c0aa480b921a 0x203e2fd8618901b 0x28b240bc5fb0c71 0x17dc31c48c18196) (w 0x1c9e37387269187 0x62462c6710625 0x86c31b401994d2 0x251e118837691cf)) (q (w 0x25b24a8c4810c05 0x151207dc43901f6 0x2ad24cdc1b30a32 0x18324dcc5e70bca) (w 0xd3441749f58d06 0x7f419149f989be 0x286616a882c941b 0x28a62ae855f1569))) (q (q (w 0x199a474c8e91575 0xdaa51cc121024a 0x1992522c2d10666 0xc92524c123024e) (w 0x1f42529c3230516 0x296e413800d0016 0x296a52fc1390645 0x11dc2e74a5b800e)) (q (w 0x11dc2344a698902 0x286050869a94db 0x2a0626a80b1099d 0x2a2a4a7c0cd129d) (w 0x25541414a8b88ee 0x9ac18f4283874e 0x12cc1c884b492ab 0x12d637b86d68967)))) (q (q (q (w 0xdf237bc82714b5 0xde252dc24d05ee 0x2a22547c34f05e2 0x9243fe4a938496) (w 0x2aa61398320954b 0xd34556c13102b1 0x2ac61a78378955f 0x2ade1a9834f0ded)) (q (w 0x57a05dc0bb1559 0x14f2051c15b0146 0x1742556c7d1121a 0x28da566c26b0be6) (w 0x2bc18f47398e72 0xbdc37b4acf8646 0x12a43cd4ad185e2 0x151256dc2c50d06))) (q (q (w 0xa3c13c4af38e36 0x1c6638c85c295eb 0x134a582ca371131 0x2522583c39b08fe) (w 0x1272320c641058a 0x2ac0cc49498ac2 0x135423c87569613 0xa3c13a475789ae)) (q (w 0x278a587c5d70b9e 0x117c2eb4b1188c2 0x173c14785d69627 0x9d42eb4b1588be) (w 0x1bfa58bc45f162a 0xf0c58346ff83fa 0x2c1e24f849b13da 0x208a58cc1810f31))))))) (q (q (q (q (q (q (w 0xebc1cd4adb95b6 0x2c7647188969637 0x171258fc9a1114d 0x14b44d64b219362) (w 0xf1424e4b23870e 0x18c45854b25879a 0x126c01289e09617 0x17bc2e749e1893e)) (q (w 0x94c197830e964f 0x2cae2c386269653 0x9d2596c5ef1481 0xffc1458583062e) (w 0x2cbe2cb86350c6e 0x18dc26483170b05 0x18cc4e644c98c6a 0x18e418c84d48c67))) (q (q (w 0x13242bc857b0c66 0xf3448786171232 0x2cc597839b15e2 0x29a42f785d10b9e) (w 0x14e40ea82748633 0x173c0598319035e 0x18da18cc5ef0ba2 0x14dc49485990696)) (q (w 0x7a430a89190512 0x173c05983190c32 0x6218cc5ef0ba2 0xe9c20f44c99316) (w 0x15ee21885b88af3 0x1666329842d0e51 0x21343d9817b0eed 0x1ca62d384c88c67)))) (q (q (q (w 0x10724c5c0db1459 0x275432149cd885a 0x199434c49d5865a 0x92442b469983e6) (w 0x1c36c4a2d8f0a 0x1a597c8a30016 0x24a2598c2450482 0x812599c2450482)) (q (w 0x1efc0064b35842a 0x2c00387d4966f 0x1c35e47d5907a 0x2cde59b87bf0016) (w 0x2ce611785a90399 0x11b23eac00d0fa9 0x1f6259dc4cb08f2 0x2144003800b001a))) (q (q (w 0x71407282ba967b 0x17445178910967f 0xe7e1cf860e9683 0x2122307c5a91001) (w 0xc7a400c853074e 0xd2c57f4b438522 0x2d1e23c8468968b 0x168a4ebc9d70c01)) (q (w 0x18e431b8b498816 0x168a5a6c91b1697 0xe54242863b042e 0x16942904b4f969a) (w 0xa245a14b518a9e 0x7840ed822e9687 0x275e4eb85fe96a7 0x278a5aac5290ba1))))) (q (q (q (q (w 0xf6420d4b578b52 0x2d6e23189e296b3 0xaea5aec22d0645 0x7e41914b5f838a) (w 0x1e242ed878483f3 0x2d8e2f7863696c3 0x287a5b2c33d06f1 0x2d221eac3db07aa)) (q (w 0x2d2631c863703fe 0x2a425b3c2951686 0xbe41be4a918bb2 0x2dae2c387c296d3) (w 0x2d9e19e8b6706f1 0x2db624d8a6b01dd 0x2dbe03a80730d79 0x91c0de8075045d))) (q (q (w 0x18641e68a5096e3 0xe4453c4b738c2e 0x29e65b986030902 0xfa45bac13709a9) (w 0x10f41c7843e96ef 0x10fe2a985b4887b 0x297a5bcc0350229 0xd0c1bb4b7b869a)) (q (w 0x14141ec892e96fb 0x17ec1a38636925f 0x26f432b8a7296ff 0x2e0617c8b7c94e7) (w 0x13125c1c3d90f71 0x4e42694b8587b2 0x2b2400283b6970f 0x161c39a4b8988da)))) (q (q (q (w 0x137c3dc47358c8e 0x2e3602a813e9717 0x2e3e1e381890125 0x24f6504893d1099) (w 0x2a32504c2e90569 0x2e460c08657058a 0x23de28d88f70ec9 0x186a5c9c37106f1)) (q (w 0xb941be4b9585d2 0x9ea5ccc245172f 0x2e6e14785cd0166 0xad25cec3d9116d) (w 0x1cbc2d94b9f851e 0x2e8e058849a9743 0xdda5d2c5a90f81 0xf1453b4ba78452))) (q (q (w 0xa5c5d34ba98932 0x9041aa8376974f 0xad4055827a9757 0x8a415a4bad8572) (w 0xd4c1a78b36975f 0x2ece20780669763 0x2ed617c82f3166d 0x2ede17d834106f1)) (q (w 0x242c3b681830f75 0x92c12686f68307 0x242e05e811c8def 0x2a2a5dccaf705ea) (w 0x12145854a8b892e 0x2cee0588b3a9617 0x2b42528c53714a1 0x60c3194ad185ce)))))) (q (q (q (q (q (w 0x2a3e0c38a8e8c67 0x2eda5ddc18b14b5 0x192c55d4bb7830e 0x29ee2838a7a9577) (w 0x2ea4f3c64713cd 0x3449440bb868a 0xe2e322838a9253 0x1f2a4eec64713b9)) (q (w 0x3b45af47cb8a06 0x122e251848a96bf 0x29f23f9c5050fe5 0x141c4844a7d8a1a) (w 0x29163228a449213 0x2b6a212c50b0849 0x13fc2cc4adb86be 0x2c8e0c98b228b33))) (q (q (w 0x281a5dec65315dd 0x265c3a74a078cae 0x149e29985268e9f 0xef21d4c6530751) (w 0x63c34c43bd8a0a 0x2d9e0d58b668d33 0x28aa5b9c9a116e5 0x193447d4bbf8b4e)) (q (w 0x2ee60d78bb891f7 0x1c2a510c6451441 0x143451a470b8ca6 0x2ad62988ab4946b) (w 0x28a207dc65301f5 0x14c44dc4a298a5e 0x156629785589373 0x2a124a7c50b129d)))) (q (q (q (w 0x14240b34a858a16 0x1fc628687f082cf 0x3d2304c64d0c11 0x290a079c0f3000a) (w 0x13d424540f58ca6 0x1ffe28187fe8917 0x2ef24e6c4ff1399 0x19341fd4a4389fe)) (q (w 0x1bfe00486fe87f7 0x26aa385c4ff0e15 0x142414149ab8a0a 0x2af63258abc8507) (w 0x8424eac64b13a9 0x269c00f42118c9a 0x1f5641e87d4977b 0x2f0651786050ba1))) (q (q (w 0x2bb2562c0211589 0x2cd41174aed838a 0x2f0e26c84d2966b 0xdda5e2c51b0a89) (w 0x1e225e3c2df06a2 0xb7c1bb4bc9885e 0x2f3638a851e9797 0x22ca5e7c44113c5)) (q (w 0xedc24e4bd1874e 0x2f5601082b897a7 0xae45ebc1c716e5 0x1a1c35582d897b3) (w 0x22cc2a988bc8d0f 0x2f6e218877c8d57 0x2f7630b828f056d 0x2eba5efc5531749))))) (q (q (q (q (w 0x154c45c4baf84ce 0x154c45a4be1915e 0x343694be3915a 0x9141208b310016) (w 0x227442982df17cb 0x2c006870297cf 0xba45f4c8a7000e 0x2fae0f0824105be)) (q (w 0xc825f6c3d90ae9 0x27f41904bef8152 0x27f619e81ab133e 0x2d025f8c0e9056d) (w 0x10dc55a4bf384de 0x228c2ed88aa886f 0x176c5974bf5914e 0x2c00687031282))) (q (q (w 0xc7a4a0cbf5000e 0x66a156c22f055a 0x14d4003800b001a 0x2fe6131892897ef) (w 0x7a5fdc00d0329 0x8941bb401f8482 0x2c0a5fec33d133e 0x1a2c35d4bff8416)) (q (w 0x30062ed882c8d77 0x300e17c824506ed 0x173a602c5530c19 0x117c5354c0788be) (w 0x302e09c84d49813 0x2fe23afc3e90ebd 0x303619283230692 0x2fe22c1cb010b05)))) (q (q (q (w 0xc7a580c24b049a 0x9c15b4c0f84de 0xada608c26f15ca 0x9e01381bf17f2) (w 0x18da609c0750d79 0x2cec31c49d793ae 0xf0c4f5472d8e5a 0x11a259dc49b093e)) (q (w 0x1d2c3004c158996 0x237a3a5cb4b13ae 0xa543a54c178872 0x306e2d38b4a9833) (w 0x180a5eac02317a9 0x151260ec26f04c6 0x154c2a247198e32 0x1d2c10d89d6983f))) (q (q (w 0x135e1e984d69843 0xdda5e1c4411785 0x298c1c54c23862e 0x2a443144a638c8a) (w 0x264c60f46298986 0x307e2f3819c9523 0x254630b89510c35 0x2fda612c25b054d)) (q (w 0xc82613c2e305da 0x1b9c2104c29868e 0x15c4f24c2b8e56 0x343c64c2d80a6) (w 0x1e74003879d0016 0x2c0038710985f 0x2b3a388c8a1001a 0x1c0cb4c3183ee)))))))) (q (q (q (q (q (q (q (w 0x99415a4c33801a 0x30d62f7861684cb 0xc7a61bc3d910f9 0xd0c31b4c398686) (w 0x36c06587969877 0x30fe3278aea987b 0x2c00680070fc9 0x56402380669883)) (q (w 0x193c477406782be 0x1e44066881e9887 0x5dc3be4c3d987a 0x2c0074c4582e6) (w 0x31064478c40988f 0x2c00680070da5 0xde2625c89d1893 0x345974c4d86a2))) (q (q (w 0x16141e98572965f 0x2c1e22f8b06989f 0x31461e283cd117d 0x314e1e083c9117d) (w 0x284445f854b1751 0x2794628839b0ab6 0x156e22f84d313da 0x1d92286c50d14ad)) (q (w 0x36c1544a578c8e 0x315e1358ac698ab 0x3166162817506d5 0xc3c188804103e9) (w 0x744142819c98b7 0xb8c0774c5d8a66 0x317e004800305ea 0x318629d85370c29)))) (q (q (q (w 0x10741d383d91159 0x19541b4441f883e 0x2a361638a8c98c7 0x174a632c24906f5) (w 0x2ac24d4c6784de 0x31ae125837a98d3 0x31b632384310e0d 0x291e40f8c3d148d)) (q (w 0x31be110821b0121 0x1832638c4d902b5 0x1b1c50348f991f2 0x31ce27186d0940f) (w 0x2012543c333150d 0x10cc2c84c758492 0x31de1dc87428b23 0x139427182850a4d))) (q (q (w 0x161c4ee862706d6 0x139427186d498f3 0xccc1dc8a2318f7 0x1cbc3aa80f518f2) (w 0x31e62c386730d7e 0x31de1428c770bd1 0x1b52639c4e518e5 0xb043344c7d8aba)) (q (w 0x16c0aa4c7f8596 0x320e09883209903 0x188e2db86230a29 0x1452642c7250ae1) (w 0x49432c4c8789be 0x322e2d388749913 0x32362c38c8514ad 0x1d82462c8c50c85))))) (q (q (q (q (w 0x5f45554761928a 0x1a5c62d4aab8a02 0x19c455e82090d12 0x21b432189d502fa) (w 0x192c3ed886f137a 0x17643b04689865a 0xcb432585250ba2 0x322c2d4856d1092)) (q (w 0x178437584508ec3 0x4a42e185c70d16 0x16044d881ef0242 0xcb43258a5913aa) (w 0x1afc0b0836a88a3 0x1bae33985810d92 0x2124196864b128a 0x207c43b825b0f6e))) (q (q (w 0xaac00a899c98b7 0x7bc0908b2301ae 0x11440be86a903e2 0x21b432189d50b02) (w 0x192c3ed886f137a 0xafc00ac25b065a 0x1d8443b8c5b0586 0x20d4424881f1916)) (q (w 0x5f443644518f6e 0x250c09485808ec3 0x2caa647c7b710d6 0x28bc2344c918bb2) (w 0x25fc3144a2f8bae 0xd4c3ee462992c2 0x2d5464888749927 0xbdc3ee4c918b4e)))) (q (q (q (w 0xdec1be8353192b 0x324264bc187151e 0x32463238a5912c2 0x1b45478c3d1339) (w 0x92412087790fba 0x25146484c99848a 0x155c639819c9923 0x21b42c383a901ea)) (q (w 0x295c2c3866d14ca 0x2d5443a85d90c8e 0x21742d488730b4e 0xcbc19887db10de) (w 0x32466488945106a 0x2a3c12282410fb9 0x10e44774c97992e 0x1de432389bd10da))) (q (q (w 0x6cc1174c9b8492 0x245c1558069193b 0x325c0f68797187a 0x24043548671061e) (w 0x26f443686490c86 0x326c40f887704b6 0x188a48bc8350f6e 0x1cac21c866d125a)) (q (w 0x191c4de886d14ae 0x188e11882490ef2 0x26f443686490d91 0x30f43118377057a) (w 0x1edc48b8327192e 0x20d440f887704b6 0x245e1a78c928c47 0x188e2288c910c45)))))) (q (q (q (q (q (w 0x32460bb8c970f2d 0x1f740b98a8f0f2d 0x91412482410ef2 0x188c648886c9927) (w 0x295a228c4510f6e 0xbcc30c46238cda 0x305c4364c9b8be6 0x191c21c8c86982f)) (q (w 0x327e06b8658990f 0x1a242d48c7910e5 0x2aac16382c3057e 0x1f6c437885d157a) (w 0x2124196864b103e 0x114412885010b76 0x1d8443687b7106a 0x1a22555c7b71092))) (q (q (w 0x316c16182bf002a 0x207c3db8aab10ee 0x20d4424845104a2 0x1a261248adc802b) (w 0x7b40d98c99045d 0x1aa4034830f0556 0x2964321899d0d62 0x30f46488501103e)) (q (w 0x543db8649192e 0x2aae41a845104a2 0x6241be82bd0d91 0x26b256ec81f0492) (w 0xb2401d806b0242 0xcbc364899d0d0a 0x2b743bc8aab0662 0x1e5c3248501103e)))) (q (q (q (w 0x9446488c97187a 0x21bc3ed883508a2 0x21b43db801510ba 0xd641ad87dc802b) (w 0x1ae2d488728077 0x1b0c46b860d0aa6 0x176443c895b06d6 0x5443d863514ea)) (q (w 0x2d52164c8490caa 0x21ec19382c90c5e 0x18c45aa42c9802a 0xb2600a887b0592) (w 0x21cc4a2855311f1 0x17bc43c895b0b52 0x5443d86390bb2 0x23aa228c8490caa))) (q (q (w 0x18dc43c895b0bb2 0x1406424865516c6 0x250c280862d16a9 0x21ec164845109e6) (w 0x10b461f42c9802a 0x17bc475887888a3 0x1b22280c9bd0bb2 0x1492316c6850612)) (q (w 0x230c3ee462f8b2e 0x289c62c46318076 0x1e5c1628c3d0c5a 0x11cc2f6462d903e) (w 0x6dc06b82aa8bdb 0x16a433088730cb2 0x484092830f0412 0x160435886a9057e))))) (q (q (q (q (w 0x2964321875d0dd6 0x96c3ed886f10ba 0x1b0e32a81cf10ee 0x1b0e361803b0c71) (w 0x16044d8811f15ad 0x21dc12d8c8f14b2 0x1b0c32a85d9103e 0x21ec42489450f6e)) (q (w 0x1b0e41a881f002a 0x322c035c51b00d5 0x176452c89b10b86 0x207c43b825b0c72) (w 0x5443d8655064e 0x251436188351092 0xa3c31c48c38592 0x256c37548f98516))) (q (q (w 0x944424881f106a 0x173c2b2862e8dd7 0x7a40598c3515ee 0xd6401d827505fa) (w 0x1bac2f78a750c72 0x21ec43889450d86 0x195400a88c30f6e 0x6145d9403b9092)) (q (w 0xa3c0ac815d0c7e 0x2405780a50356 0x2eca13bc27d04ee 0x5640ae81850442) (w 0x2c3c00480af014a 0x18e431d85cb1736 0x230c01d832704ee 0x21da01dc01510f6)))) (q (q (q (w 0x20d4128825b0592 0x19043164277903e 0x19543cb881f187a 0x194428042c98f6e) (w 0x21ec31c85ef10f2 0xc9c40f8797058a 0x9dc01d88490592 0x291a280c835002a)) (q (w 0x171422089451572 0x235443586390bb2 0x1a9c351866f1362 0xc9c2808877184a) (w 0x1e5c61e82c50592 0x21ec40f88350076 0x9dc3db8849002a 0xb2649685128077))) (q (q (w 0x4a432b83110d66 0x2514279886b10da 0x140642484d90f6e 0x29ea164c2c90d89) (w 0xf401f8315126a 0x5ac06880d70cb2 0x144a01ec12902d2 0xf418ac67b0e0a)) (q (w 0x21bc42e82c30cc2 0x212432b881f0fb6 0xf411d86608c5b 0xc543ed886f10ba) (w 0x195c164862d06de 0xca4279886b10da 0x212440f85010656 0xec4de84d90f6e))))))) (q (q (q (q (q (q (w 0x5443d883504ee 0xee42487b70ec2 0x16da01ec9bd11d5 0x17bc31c42778872) (w 0x25b43508c248593 0x1e5c61e8877059a 0x21e440f8c970c62 0x9243bc8241048a)) (q (w 0xc5643689bd1926 0x1e5c61e898710d5 0x1c3c4808c9709e6 0xc5426c85018a2a) (w 0x1de44de886d0872 0x324c43c864d0492 0x5443d88350f6e 0x273c60b43158076))) (q (q (w 0xddc0c482bd0ef2 0x5443d835706f6 0x324443c864f137a 0x1edc18a803b10da) (w 0x541ab887a862b 0x193460245b78076 0x288a317c5d90c5b 0x193c4de831509b2)) (q (w 0xec4368c9110f2 0xd4440b43158f6e 0x18c612282410fba 0x21dc61e825b0d91) (w 0xddc16482bd05f6 0x18c440f87b70b6e 0x21b432989bd106a 0xec00a887b062a)))) (q (q (q (w 0x1de421c85008c63 0x194c4de84d90492 0x14063db886d1922 0x1de409484390d49) (w 0x1364279818910d6 0x30f432989bd0f6e 0x16dc1bd837705f6 0x20d44368c910a02)) (q (w 0x18c43db803b062a 0x187200ac01510f6 0x484644403b8ace 0x327a280c661062b) (w 0x147c2a245b781a2 0x18c617983788c3b 0x171a00ac0151009 0x17aa2f6c5c30bda))) (q (q (w 0x2cc13a45eb88ea 0x1a8661e87b68c83 0x252c26f81290c51 0x27422a46298252) (w 0x1eda352c313061e 0x240c18846c382fa 0x1afc33d86af11aa 0x171a357c12906da)) (q (w 0x176447d46eb8a36 0x30d41e6809e8e1f 0xf34244409f8d22 0x205e3488c350592) (w 0x17ec2b483cd0c31 0x99c563483595fa 0x296439185749187 0x169c40249358a36))))) (q (q (q (q (w 0x10b432b88ee9287 0x1b0c42489bd10da 0xad232bc84910da 0x282361c28b0522) (w 0x9c429e40a184fe 0x5060a084d28a7b 0x19442a988e5087d 0x25160dd8bac91cb)) (q (w 0x1f723b0c7610f6d 0xb7c172891718d6 0x245a4a5c0150cae 0x252c1bc837d049a) (w 0x1a7c13049178cae 0x1a7e524819c84c3 0x4ba3e6c1fd0f99 0x982097c65f0cee))) (q (q (w 0x1b8a130c191013a 0xce233bc0db12a6 0xafc33043398d76 0x1bc038812e8d77) (w 0x11fc1e684b09297 0x2a824a9c6190c2e 0x28643c8495b89be 0x277c3ca49ad936e)) (q (w 0x33c3c549b7936e 0x30ca4e7c48d187a 0x12f424849df8016 0x1cac51186850dea) (w 0x28664cb88a2897b 0x2b62513c8a3165d 0xad22bfc0570afe 0x137c3bd4a47832a)))) (q (q (q (w 0x2e2c3e44aa18f12 0x2ae609486849557 0x2eb256bcbc915d5 0x14bc3054ad98382) (w 0x36c410452f8a66 0x18c0ad486b90d6 0x2bf6019808c95bb 0x311a597ca8718f5)) (q (w 0x20ba5c5c007001a 0x4a440c4bb38f56 0x2b761ad8adc9793 0x2e3620880a31719) (w 0x305e27680bf02ad 0x291a619c0bd0225 0xbac25f4a478332 0x37e33a80de897f))) (q (q (w 0x19d6170826717e1 0x14361c083830a19 0x320a293c3bf0a4d 0xf3c2444c4784da) (w 0x189a62cc1170226 0x16c0474285850a 0x307660e861898b7 0x16025c6cb8d02b5)) (q (w 0x17cc30c4c7984b6 0xe9c2a44c8385ea 0x322613583208a93 0x323e1a48345166d) (w 0x171a648c0bf022d 0x55a649c25b0892 0x23210ec35d043a 0x1760848af700ba)))))) (q (q (q (q (q (w 0x185a16ec96305b9 0x111436549638be6 0x1f2c0b084c28d97 0xf7c2634c998892) (w 0x4d43ec43df824e 0x328610989de993f 0x2df2651c3430e95 0xd445fb4ca58ea6)) (q (w 0xd445a54ca786aa 0x62c1bd4ca98356 0x69c0d5824e9957 0x30fe2178c3e995b) (w 0x1e52657c33f18d5 0x1e2a658c17d02ee 0x12f2659c17d0302 0x1c3f044bd819a))) (q (q (w 0x30ba3f0c00d0016 0x5ec0bb876b0496 0x1f8644087e0996b 0x2fe465bc9df1871) (w 0x6245b44cb992de 0x292460f4cbb849a 0x3243e988331086 0x14cc0b6816b1212)) (q (w 0x5ec0bf878a9067 0x1db40bb876a82ff 0x1b0c5d6417f82fe 0x56c24380c09493) (w 0x2c7c4944c1f82aa 0x6241258374997b 0x33061a78a26997f 0x1d8c342894d1539)))) (q (q (q (w 0xd3c3f04a9d819a 0xd5c27e4cc386a6 0x3316494897889fb 0x1a4453485670961) (w 0x11d425a4cc7986a 0x127c01589e29993 0x29a43a7402b8572 0xe542428a2a9997)) (q (w 0x62448b49119222 0x144c5058aa0922f 0x32fe1a98cbe9417 0x333642281291115) (w 0x12da667c1891525 0x3b40cd4cd1872a 0xd4c3774cd381d6 0x2b660d38ad899ab))) (q (q (w 0x238a4fec26313f9 0x2d863c388f116c2 0x2fee005800717f5 0xf0c2a6868d096d) (w 0x2d2a66bc49b093e 0x2a2c2e748e791ce 0x31266cc5ef0d22 0xf0c25b40c586aa)) (q (w 0x2dca1e1c49b093e 0x154c2cd44b78bde 0x33760c4815899b7 0x2e8266fc0691339) (w 0x23ec38586730c42 0x33225d0c42d0aa6 0x23ec3a38433086a 0x154c3398c431446))))) (q (q (q (q (w 0x1dfc5478b8a9993 0x86c1274b8b82f6 0x338637a87ca849f 0x2eb250ec0e11439) (w 0x3d2671c9a114f2 0x1ab4345838d0b26 0x166c2f285e705b2 0x154c2c8874711c6)) (q (w 0x10fa16cc6730e5e 0x1e241c6c7830b0e 0x22b42ed8b2a8b27 0x2992345c8b3115e) (w 0x10e45b046ad8b0e 0x19cc3a388ef115f 0xd040c383749657 0x279e47889e696c3))) (q (q (w 0x31ba13bc2770f0d 0x167e2d0859f080e 0x1b4e3698cdb0e05 0x317229bc5370ab5) (w 0xa744e7455b831a 0x245e48b8656939f 0x15e25f2c89d17c9 0x14145ac45098a12)) (q (w 0xf7e28383de8af3 0x2fba283c2e317b9 0x191c2c84b598156 0x13fe27f8a4a8b23) (w 0x321a21fc64d087d 0x32d46584a4b89f6 0x2e3e1e08b8e97bb 0x2ffa581c18f1605)))) (q (q (q (w 0x142c4c54bef831e 0x237e32788de8a17 0x96220fc503083d 0x19244ad42598322) (w 0x262e4d08a7892b7 0x326253cc5051855 0x14bc25a45038a06 0x18a627d8628896b)) (q (w 0x13fa559c6551565 0x14145c24bff8c9e 0x2e1616f8bfc8a0b 0x1c1a546c6511519) (w 0x13ec4ad47078c8e 0x176082805c89f7 0x2b8a314c6490c51 0x13c2358479072a))) (q (q (w 0x10e42c3878292b7 0x2522571c5b90b6a 0x277a4a4cac5004a 0x24a465b4ac5842e) (w 0xd446568bca97fb 0x80e10982029857 0x31325cbc24d172d 0x161c4494c4d85be)) (q (w 0x179416b843698bb 0x18442da85b90bce 0x30dc14142d78c16 0x24743cd428390fa) (w 0xe9c3e04437819a 0x11bc10b8ca298df 0x267210bc34313ae 0x2d9221bc171086e)))))))))) (q (q (q (q (q (w 0x19b421f4b6585be 0x25044758be8990f 0x328e670872a9933 0xc7c56781350331) (w 0x28843554cb59406 0xb9464c4cb78b36 0x92c5f44ce1857a 0x2e5c1bc837b05be)) (q (w 0xcfc19e8be899cb 0x33a61a08a5e99cf 0x2fa2675c34f1881 0x33be6678ced869e) (w 0x220a678c34f06e9 0x33ce24987cb074e 0x142267ac587087d 0x23442cd4cf78862))) (q (q (w 0x2c00686d299f3 0x91400c4cfb800e 0x6ec1a08bac99fb 0x33f41bb81a70992) (w 0x16a400c4cfd85ca 0x10fc39988e299ff 0x224c14188908e67 0x662141c86d112a)) (q (w 0x176c3994d0184da 0x225444988910b0e 0x8c40b88b2b1132 0x1cce26483770492) (w 0x22d43c3858701f5 0x9243998897117a 0x13240b883770462 0x6240b88b2a81f7)))) (q (q (q (w 0x226451088948e67 0x297a399c2bd0e66 0x6244574b2b83ee 0x225c33988ef0e8e) (w 0x16a40b880fb0e66 0x5c454c40fb8992 0x13242d380fa8e67 0x22be67a8be481f7)) (q (w 0x2f862cd8cb717c1 0x310265bc5a70031 0xd3c1a98cf59532 0x3ee07d8cfd02e2) (w 0x91415e82df1931 0x23ec5f24c998482 0xde41a78be91282 0x16a412082451932))) (q (q (w 0xdf41a98ce09933 0x132464c89fb06f6 0x6bc1b840fb81f6 0x2f045c28ae486e3) (w 0x9143998c409933 0x641b98baf0482 0x624478473381f6 0x154c67c8baf91de)) (q (w 0x1e1a670c59b02e2 0x33f644b896d0312 0x5c4339870519c2 0x1ccc1bb8ce1857a) (w 0x340e66488988e67 0x1de43b68a9d0ed5 0x1c14511896d1542 0x1f439a476b8ce6))))) (q (w 0x1eec44982d7086e 0x1dac436877d0f36 0x23246818189029a 0x5c41af8553118e) (w 0x14bc3b1871b0e5e 0x16bc6730e8e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,117660227911766),(12,1425502),(15,869297544769167533),(19,68915671629080378624761991),(21,8486470663287348846742),(29,9187577545777181294761),(30,70376865300536),(36,6494024117452704669832),(39,1053962723422060682),(44,7453250302387439124619),(46,5050884557557899726109563908374667),(47,7121222423158688219275),(51,66498447197157976790171792),(53,7895994656711577985110),(61,6494033124651959435400),(79,9335174031210347692209),(80,282280555164973319511150526504),(81,990895282853142668),(92,64383048328715367900954771),(93,990894734506721427),(98,1139544861915488429),(99,76473745663674071132086487),(111,118477903405421912725274630),(121,117659959230615),(122,1657384043413250121),(125,76171477310759422921801822),(149,972895730301067417),(151,222849156487367540645478612998),(160,990912328639160481),(179,31133049732677758961762321),(191,83572548182049),(193,9664208929),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194621209362531),(220,1324087979945549830),(229,8486331036855090659496),(230,1035927981128999046),(234,1139547611231781051),(244,136905573990569),(249,1342104577746755594),(250,1342130966025822218),(252,846779545893945483),(253,8966176069101918019757),(256,129205234262155),(257,1053939631262097546),(258,1053944578930204810),(264,500916249595990120877827675837286534676546),(267,626472622208496606211439231130),(270,5111711971772919562686223011233940),(295,1067450430144184464),(300,2028404386284037923462673126735878),(303,11289920813158069854226),(304,282270278373146871828672757766),(306,828762948898177171),(314,837769598330101906),(315,911198827628094809293187719216),(316,1089971177462849682),(317,1089973376486105234),(318,1089973376620322962),(321,73148646198859336564604942),(322,114852675792881972318511157),(342,465521978879489530049099808910),(356,1139547611231649980),(363,2810212434871060374525306316054868791059603550),(364,11693407059935912938236920897239676782354983305240),(365,614054529363309102598229131288),(366,2434136759790973803798492227059736),(383,7084382990303103352984),(384,74960522106096258303393944),(394,117570471193471488694116358),(396,9335174031210683580598),(411,1630361895557636173),(412,307039355139028688265558687778),(440,7121294493398922043567),(447,1026941125121343642),(452,76473708738656327737770163),(453,14020088512500852293692),(454,7464506133608252709607241985425424),(463,316949224343182218854402555936),(468,1657393389530579041),(470,1094503916765896843),(476,15089887047994768236578),(478,576523981134979159),(481,9150553451042148909206),(485,1049464071731683532),(488,65289669010057027776749704),(490,247615514129579596624601300998),(495,12765628834200420605963),(496,12175328519691929477130),(505,13208413748962376736809),(507,1040450275608510665),(509,14020088512500852416604),(527,100953940049925980071526414),(530,10551929453568162258958),(542,1712272),(543,1657391190574424112),(551,1121529912375042229),(552,544988887534764064),(553,12470512451469814947858),(554,282280554205729115229634494482),(555,125359158403281),(562,133605428519059),(567,1139516821147566234),(580,139103523545288),(581,1139544310817661081),(601,136354006220952),(602,62476312257366017395436917140472004674),(603,9335174031210347692199),(606,316941969976580766386052390937),(607,65288746528717261354746001),(612,174),(619,120410617364555),(628,307039356319764441765379637314),(637,563013731606028348),(638,139101174431889),(639,1585337444088750112),(640,16616688732437931716369072554770653190),(641,856757874586225719177164103711),(642,1558304301117038618),(643,1121523862846480534),(644,1504258906229702670),(645,26296202859679909463449614),(646,301758769300455438),(654,76473524199153047258488986),(655,194621209395299),(656,16242262243),(658,15705358563),(659,2434178864865653283477311055216692),(660,1859759),(663,206716776947813),(667,1094502817254269082),(670,1094498968963309715),(671,76473745663678469782593736),(676,1612345298024849446),(684,2454431560583041301546289728946210),(685,1819518574713471015),(688,1089990971155439762),(692,128108541313192),(693,136355079848104),(700,1504261105521393734),(701,1657395038596235281),(703,15906463915),(704,4722789854223926706202),(705,1090000867967975594),(712,1657393389329195085),(713,7464550726651088233947452372549648),(714,1094493471136735379),(716,59380608016416),(717,576527279736995896),(719,9298226494914899878030),(720,138554371817644),(721,130307833036972),(731,117570471175457090184601610),(736,4722888963654916227154),(756,13724918087124272185396),(757,13724936101522781741108),(758,921139219441970303187357696050),(766,1135043461982863572),(767,1135043461982863540),(768,1117027414004367540),(769,1135041812513849524),(770,1135043461982617780),(772,15200986399433804283984),(775,15503720512),(777,1121529913046376658),(782,108211921663782136115421222),(785,24764194910),(786,1022603762376520149584294142026),(788,8458542304514273450104985848602655),(790,1693419988130259000),(791,1693488158186725432),(792,1121502422705283232),(793,12886081569),(800,950361788171845811),(801,28992077918),(811,14362869846),(812,14351864145614343323654),(813,1094495119531794579),(814,14499438098204019736582),(815,14647012050793696149510),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(822,3481969),(823,3514655),(824,3547451),(825,27717009502),(826,1094492919233421465),(827,26296202859679909463449626),(829,3383583),(833,1116998272918749241),(834,4722789838828884672534),(835,2028399433919380983149711151349784),(836,106115489980561),(837,7707939644316080791568356947574844),(838,1139544311555875029),(839,130306826453197),(840,1139547611231617208),(842,120409141239986),(844,19949416044135956002979846),(845,282280554095039643588122443794),(847,16617195810009183558124995084640542726),(848,963870386016665623),(850,52174511276858908223245567086349860904),(852,3547447),(853,1135043460975263849),(854,4722929496601922355292),(855,30575955900950688850275705920032079903),(856,3416379),(858,3121467),(860,1135043461982617789),(861,960671696029278924051612762146),(862,80273610948638),(865,103916131229862),(867,3547457),(868,4722789852024635015190),(869,156546505898354161178027518096747805097990),(870,3285347),(871,1089975025887764626),(872,14942313105852063088706),(873,614087778107247297475147186232),(874,15052993570294320398402),(875,931043344366755122988932989012),(876,1089951383434608754),(877,12765628835850359627858),(879,851282596369686674),(880,4722789871818260496410),(881,10551929453568162258970),(882,3481935),(883,3514703),(884,3187027),(885,13651108587333000773682),(887,8412584596255030968459),(888,1094477525197996179),(889,1612355193965133894),(890,3514711),(891,7121262966551994310710),(892,2842911),(893,3514715),(895,8929066404873044705419),(897,1116972981198831736),(899,563008783602286640),(901,794716),(902,11437373169657520209951),(903,134698295418974),(904,1053941280395296874),(907,3383655),(908,35063091988392191935791142),(909,3449191),(910,106115422896282),(911,972895730502123655),(912,1121502422705299632),(913,3416427),(914,3481963),(915,2974031),(916,235),(917,28723642462),(918,76473708765672976156090523),(920,13651153631026661179442),(921,5111781307900062413282032787390558),(922,563008784273490000),(923,824256049930616982),(924,109416789780675346681192522),(925,977373487780929670),(926,3449203),(928,13355924648406880313355),(930,136355885326525),(932,139101174431897),(933,76473708765685620539818156),(934,869295345343209638),(935,9298276039463033012434),(936,11806479192865622130736),(937,9334921798841869369497),(939,8412701700842472407194),(940,1121523865061089449),(942,4722789856972772868128),(943,1058466323049701515),(944,117653516066849),(945,28186771550),(946,28455207006),(947,2596388618048186500220581025406993),(948,1094478076094898330),(951,1396214294534086678),(966,684627416971264024),(981,68725987041312),(997,1540294300586926102),(998,103366643802251),(1000,819735405792378934),(1002,837768498281513018),(1004,864771402066083904),(1006,963869287847886934),(1008,981883686357368922),(1010,80273610948704),(1012,7822338331537795268742),(1014,576508585757302815),(1016,38688983926947801253593119),(1017,12322906983029065572432),(1019,837771247530205330),(1021,1135006073687965820),(1023,1540294300586926150),(1024,1035945574924869696),(1029,8965964399367460831366),(1030,7121258451955707183244),(1031,1139547609419415733),(1035,9335174031210213507256),(1049,26127107312885360010047456800451178254117927854094),(1050,76473745605103084304244904),(1077,8043744286519219970071),(1111,61149153238214233394747677820184256560),(1119,1094495120471548102),(1120,232749654376493142173167067150),(1121,1139544311555612853),(1122,4722789854223926640666),(1123,196819561537603),(1124,196819561537571),(1125,8929215044004330766538),(1126,1116971880478679089),(1127,2629919),(1128,136354877743200),(1129,8929206021953145167936),(1130,10551947470165694996502),(1131,3449209),(1132,837722313356206107),(1133,1026940026482163865),(1134,36573806509522562973106208),(1135,36574286124868479421448224),(1136,1585320400517603359),(1137,206716307144807),(1138,931042135182645055383241498685),(1139,1139544861848338609),(1140,2596457946921626782605488307961888),(1141,576527280542302264),(1142,1139547609687875765),(1143,576514084926259232),(1144,1035907085978312785),(1145,2028448957264014187371642338213922),(1146,3481959),(1147,38689869460746878073749542),(1148,139102986346675),(1149,66528238952542),(1150,100615380738099),(1151,1026940026280878283),(1152,3547423),(1153,101167351095319),(1154,1585320401456799761),(1155,8412683683694915035271),(1156,10551947470165694996494),(1157,7969822201690503454856),(1158,1094477525801844870),(1159,9003105606939157643476),(1160,76171477324292764208873657),(1161,968389381894381703),(1162,118211527385238),(1163,117660227608662),(1164,837771247731761298),(1165,139104596893867),(1166,88520954478656),(1167,247617025508246573941046968386),(1168,1121523864993988761),(1169,1139547611231568050),(1170,2596381181642057859973874815516686),(1171,103912170848314),(1172,1026919683100868776),(1173,963850593868234838),(1174,3514721),(1175,576519582283071502),(1176,106114683740217),(1177,106114684551225),(1178,38689869460746878073782314),(1179,1292566082363932698),(1180,103912171110458),(1181,105565599572026),(1182,16913006721),(1183,3121499),(1184,76171477310752275358351477),(1185,15772336214),(1186,73146875104243433854066857),(1187,106115490054193),(1188,73148055835457595490033799),(1189,222849156487367542845105913871),(1190,3449175),(1191,3210048738393644539918),(1192,9298280542513306992820),(1193,9187577548526832779416),(1194,1094478076094881962),(1195,869298093920985248),(1196,1139516820342284448),(1197,73148646149317537614151818),(1198,1139536064883155144),(1199,2951794321361710825489),(1200,3416445),(1201,1121529913448792245),(1202,7121285487298574753916),(1203,12765628835850292445210),(1204,1135013221050491004),(1205,14315123807345938333762),(1206,1585320401456857105),(1207,16980418748),(1208,133606032556210),(1209,16309330098),(1210,1139516821147631770),(1211,824241204979908742),(1212,1139547611231699122),(1213,3383631),(1214,23287824478),(1215,3416411),(1216,136352327803005),(1217,16644571265),(1218,2744607),(1219,86441553675596823252877329),(1220,2031745),(1221,76171514204267911373553831),(1222,1504258906900848714),(1223,1612355193964904486),(1224,95667310641286),(1225,1089999759597133854),(1226,1053905541636317280),(1227,16309330130),(1228,118211795427475),(1229,1612413472376422503),(1230,4722789838828884639758),(1231,869297544702107818),(1232,16711983288),(1233,136354811551958),(1234,842274297670213779),(1235,1116994424628682904),(1236,102816753819802),(1237,576519582350270546),(1238,1116992773347090489),(1239,15200693613226860347424),(1240,3416435),(1241,9150639008432972570679),(1242,824250001340702771),(1243,1116998270905163831),(1244,309521584144417456451582492706),(1245,1693423836756500536),(1246,95),(1247,139104060407925),(1248,837732759052410931),(1249,6490997537324055928356929943306272),(1250,13577380156183648010257),(1251,864757652734271518),(1252,9335079442422691348680),(1253,1117027414004408500),(1254,183624952004622),(1255,83568722632727),(1256,11585073225236054728730),(1257,58336906516558436010918024),(1258,4612109392530448465962),(1259,9335169527061367193780),(1260,1139544860908855483),(1261,1657454966879551568),(1262,1711436585058926652),(1263,1026919682631098536),(1264,1035946125889290383),(1265,1035946125889290374),(1266,1094495120404332698),(1267,911193387461893025515791196208),(1268,118211594215559),(1269,1026942225639637192),(1270,120410617782426),(1271,1121502422705111193),(1272,1612380482799722594),(1273,8634112159971199967296),(1274,7626800087267668160892827654226016),(1275,1914089222441615402),(1276,57128644878783260614418486),(1277,106115020226720),(1278,8633945524040772264110),(1279,1094477526070509718),(1280,1094477526070542490),(1281,869297544030929050),(1282,139104060407869),(1283,15975317252734481530905),(1284,1121502422369714342),(1285,871585958026972440025950306336),(1286,846779546028163211),(1287,1094495120471548054),(1288,133605831188693),(1289,1094498968963555482),(1290,1121530462063894697),(1291,118211594494102),(1292,15369650290),(1293,1094498968359362743),(1294,828762948898070675),(1295,2028466291749516060052333485178886),(1296,563016481593081912),(1297,576514084926357536),(1298,4722789838828884639761),(1299,1089970077414260850),(1300,309521583849251543470790049826),(1301,1053963273782313164),(1302,8929021365024385925136),(1303,8966135553199758000274),(1304,62870046267194771252543623),(1305,7505387856700126030729720984199195),(1306,333283966692048913),(1307,1630371791766306890),(1308,123615100291544634567647238),(1309,106115490054297),(1310,134702725243050),(1311,12765709902292852490266),(1312,1099011914909311159),(1313,193520556802080),(1314,11806479223652350337056),(1315,828762946549137542),(1316,8929075414271926919334),(1317,12987070831177366765585),(1318,869295894494970001),(1319,1035925232752582790),(1320,128108541313191),(1321,102816485294234),(1322,96718788498638895130804256),(1323,28455182430),(1324,27918336094),(1325,869287647553724561),(1326,100616656593031),(1327,120409141239978),(1328,106115422945433),(1329,4612231017210527318076),(1330,4722929496601989464156),(1331,777500098112323837167787278395),(1332,133605831155925),(1333,118761685926023),(1334,981904030141407378),(1335,4722929491653247598652),(1336,4722789853673566847002),(1337,53332488495129),(1338,1139547611231781084),(1339,1035946675981140168),(1340,576510785049116686),(1341,12765561280205473407007),(1342,1288047087694594065),(1343,1121530462130938039),(1344,120960977551507),(1345,1139544861848600780),(1346,8296213655892576140887563882840074),(1347,123617277192009961460531234),(1348,106114684657824),(1349,119861331779735),(1350,4464535439940503601184),(1351,12953493657),(1352,108207790133549826729885726),(1353,106114483224721),(1354,145657470096019569166547312004427082432546),(1355,1139540462862344379),(1356,70375254507552),(1357,828762948696940713),(1359,1094492920239800467),(1360,9298140877039728304144),(1361,15975456864322930016288),(1362,869294795520090166),(1363,106115489857593),(1364,1094478076094660755),(1365,1135026959375114270),(1366,601707171482019217629267410998),(1367,9335043396030130454675),(1368,106115221594272),(1369,517282369375258673271751436169384236122146),(1370,309517956149306867213540851746),(1371,869298644146520118),(1372,38689094625413994817773590),(1373,11806479192865622065184),(1374,4612109392530448449568),(1375,9335169527061367455956),(1376,66498742345067554189541516),(1377,118211594076231),(1378,1067478468093370536),(1379,1139544311555596466),(1380,8929206035155875692742),(1381,1504253958830006342),(1382,1121529913046163637),(1383,103366643761299),(1384,869296444452053046),(1385,846853145309238580850876645446),(1386,8929264583050610270409),(1387,623965305852262767755510120480),(1388,8929264565456276480169),(1389,8006855301971831169081),(1390,9335043388333549109393),(1391,940945655755223051409396727853),(1392,106115422879904),(1393,911194596387726160839586881584),(1394,1094477526137757862),(1395,125359158419656),(1396,262473513392650549699564290058),(1397,4722803383716721328160),(1398,73146875099735434166681735),(1399,12987084341976450695200),(1400,1121521666105204940),(1401,1896072624640639014),(1402,1103514961828012178),(1403,1121521666105114777),(1404,1121502421899804825),(1405,139104060408001),(1406,53198971783200660266270860),(1407,8929070911221921120426),(1408,68915893003520062491336849),(1409,30225285546889652440727562),(1410,13356577675302262276170),(1411,8966144560948835467414),(1412,98416425255046),(1413,134706416558269),(1414,5719067175281458667542),(1415,8966135548799832473746),(1416,8486488680432355401862),(1417,1094498968963571890),(1418,1094498968963571893),(1419,73450582456316567458594962),(1420,8043465016613079097377),(1421,8523422700980582056135),(1422,1693489807118622816),(1423,15369437304),(1424,1878064824006098994),(1425,29922832695026112912244742),(1426,128107534688406),(1427,1139547611231699154),(1428,11585118260682304167978),(1429,986391685037940909),(1430,9335174031210079281335),(1431,20771215915288153484462613428554760226),(1432,8412584591307564245127),(1433,68915892971992665942253714),(1434,579413066993516285054074077322),(1435,98967590600734),(1436,55012618834602977764950150),(1437,8412710711340798935190),(1438,864790096045736000),(1439,824256600088977543),(1440,9298276039463032791218),(1441,102816753819818),(1442,76473487157030168680571050),(1443,995415378779332754),(1444,76473560948512811589664939),(1445,1139544861848338604),(1446,1139544861848338603),(1447,1139539362880913579),(1448,1089998668676251814),(1449,833262149740863630),(1450,134156727500975),(1451,968389380350853254),(1452,103366643605651),(1453,8966153565944704819334),(1454,846779546028163215),(1455,968374537145409671),(1456,869297544769175705),(1457,1139547611231781052),(1458,869297544702107808),(1459,9334921798841600958624),(1460,1121502421899878560),(1461,128651249950750),(1462,7969961829223346929810),(1463,788210208870621214),(1464,788223404620783751),(1465,1121530463070388391),(1466,120960977551499),(1467,129207382007947),(1468,65289410570967669760229521),(1469,139102919286954),(1470,1139516821147680944),(1471,1139547610761617589),(1472,9335174003719671251113),(1473,119853948690462),(1474,7121285486199667286183),(1475,120960977617083),(1476,599232500292505206097327055048),(1477,477896845173195353846318374943),(1478,4787193425973211725245750300639372),(1479,7416487440071770906766),(1480,3579091724402445123609),(1481,68915892990009263474991264),(1482,1121523865061171383),(1483,869295344739156113),(1484,869295345141883040),(1485,134704335896755),(1486,1135035757280059467),(1487,1103483076057931942),(1488,4722929499350433013854),(1489,972895727415115923),(1490,11744886814),(1491,9039773892012980691111),(1492,1049465171511795922),(1493,1139516820946280621),(1494,8929061902373466046630),(1495,569510754682499440879659106336),(1496,106115557031966),(1497,9297978721614216740896),(1498,1121502422503882782),(1499,136902151200921),(1500,9187397382547881271432),(1501,106114214731921),(1502,74960522101592658407694488),(1503,990912328639283375),(1504,9298276039463032750258),(1505,120406858768467),(1506,13208386729564038815782),(1507,1139516820879220912),(1508,6863008500583537827867),(1509,869298094457921712),(1510,224308023345251),(1511,1035946121862627411),(1512,1135033558256771143),(1513,8486475169636828758150),(1514,101167351849095),(1515,9187577528183787217063),(1516,9187577528183787217046),(1517,9664462929),(1518,54408192786748712834834463),(1519,96215388463134),(1520,623996742129907795524573708344),(1521,1117021365884239977),(1522,8486371567602402451558),(1523,69520060747404500412448832),(1524,1116991675178483832),(1525,7121276479000144109688),(1526,1630361895557619754),(1527,30225396254380090508771338),(1528,968375087236792473),(1529,76171477315281164759933111),(1530,1135043461781430389),(1531,124806650757288),(1532,8412557571359201657000),(1533,1026919682631073959),(1534,76472970675220451356410024),(1535,1585333595798052896),(1536,9150404784419448447030),(1537,1121502422705234089),(1538,13872528070710125191224),(1539,1099011914909573335),(1540,1094495120471548039),(1541,120960977551547),(1542,8412557571358597644442),(1543,1094478076094898346),(1544,1094477526137757831),(1545,6457018031068129869854),(1546,8154424767462272884882),(1547,8080633258976679764108),(1548,626472622319213121990771024044),(1549,1139544858761224364),(1550,623997043402050974995499638963),(1551,56826155070414719626133644),(1552,76473708765685620539818161),(1553,7121285486749288890539),(1554,11437499272096421175318),(1555,1121521114201645228),(1556,1139513522210095258),(1557,9334921796642577694864),(1558,1094495120404078731),(1559,810742502202212376),(1560,846779546028318867),(1561,6789217058628868161672),(1562,1139547611231748280),(1563,119853948862539),(1564,1139516821147631786),(1565,1139544861982597307),(1566,963870386016215063),(1567,4464548966684787212305),(1568,98967590600800),(1569,544988887534665760),(1570,79167052046361),(1571,103366643867795),(1572,8486529193589024817254),(1573,1035926881885814886),(1574,1139516820879220896),(1575,1630433370859986986),(1576,1094502817254269129),(1577,1094495120404390089),(1578,11437373169657520111647),(1579,1139544311555645621),(1580,626466576804410083844172202132),(1581,7674566190327676362888),(1582,128651249950816),(1583,1121498024188764299),(1584,16711983320),(1585,1441187618913452080),(1586,869298093920878737),(1587,1099011913835569335),(1588,972895731106341011),(1589,869298093786661009),(1590,563008783602024465),(1591,126449676247070),(1592,846764701211787357),(1593,122408351372412926619615298),(1594,963876435008823382),(1595,2434178864865468816027776591470626),(1596,38689869402176441069002778),(1597,123315045737123898500644930),(1598,123314898185690955624579138),(1599,123617129618052973334986786),(1600,6936696432327499325579),(1601,1121529912375025817),(1602,1914089222441812010),(1603,1914096369334542384),(1604,1094478076094881946),(1605,117659489091670),(1606,563008783870836778),(1607,103916399558686),(1608,7969952807728964640918),(1609,111829881506892948957519927),(1610,64684652625860011387723862),(1611,963876434874671190),(1612,41875712506513726133523588216052400303),(1613,1121529912375124149),(1614,792729753094307879),(1615,7084391982656736247872),(1616,1026919682966642856),(1617,4722884448509946945558),(1618,9334921798841265389721),(1619,1139535513248047272),(1620,1139544861848379573),(1621,869298093987930257),(1622,99517682008208),(1623,869297544030847121),(1624,864774697848676383),(1625,83569393803297),(1626,7121289991997781000326),(1627,1925214),(1628,626455997486016870419141066920),(1629,136902151053457),(1630,6789212565475876470904),(1631,106115221528721),(1632,8929093430318898413682),(1633,981890834323800154),(1634,626472924476817994559859818664),(1635,626472924476808980763803721880),(1636,21270163250965454466994218360239570976),(1637,9298276039463033053394),(1638,9298140900131283918875),(1639,12953428113),(1640,1117012018358452376),(1641,1022435325195247754),(1642,1026926830597505163),(1643,626472622245376595656147402902),(1644,76473745663672971553079447),(1645,576527279669887032),(1646,8117436690524714205329),(1647,5276345317512429428758),(1648,74961887187677358939177054),(1649,623997044361362731071933178036),(1650,74960522106096806716907640),(1651,9150454359204419666040),(1652,120409476784298),(1653,869298643475431520),(1654,9150454359203413033080),(1655,9150454359203144409208),(1656,869295895300407456),(1657,103371644061172647825432598),(1658,6641602578038913744928),(1659,1504258906229186574),(1660,74961886894908194425651256),(1661,5030607103039098860677273788071992),(1662,106394622580431174134120480),(1663,1892446),(1664,842273747645841542),(1665,41873278322699821365423412903800225824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10de0b88baf1121 0x16ec21b82d719f9 0x169c339870502e2 0x61c39980fb0032) (w 0x2b8a16bc0190b52 0xd3c6208be50aa6 0x8c412282490482 0x672399c37d06f2)) (q (w 0x288c6398cfb040e 0x15743f58863113a 0x336c67c85e70abe 0xb7c172803d0c22) (w 0x1cbc2978733057a 0x225a2afc6730e8e 0x642d3855f1532 0x3324459455f85ae))) (q (q (w 0x21a445488bd1132 0x3ee07d85bb0abe 0xdf444b82bd19f1 0x23442c385b50462) (w 0x157e339872f1126 0x22745f38a8919f5 0xaf416f82e519b6 0x19cc397835f0e66)) (q (w 0x33945cb8cee8c23 0x18443d289050f0e 0x19cc38280190abe 0x1e9c0bb87c88abf) (w 0xb5c2d3855f1132 0x1c4207dc0fb0032 0x9041a7855f915e 0xdf41bc8231048a)))) (q (q (q (w 0x9141208cec8c23 0x255a399c37d06f2 0xdc41bc476b86a6 0x18421b8c2e706fa) (w 0x25a45f48a570cda 0xdf4122824106e2 0xb5c2d480fb05ce 0xad207dc0190b4e)) (q (w 0x8c42af42d793e2 0x2a443e04371848a 0x47c0b886848abf 0x157c19e831d06f2) (w 0xad406181b3044a 0x1cbc1b88263056e 0x7c3b1871b0ce6 0x18461a08376844b))) (q (q (w 0x337c1174225844a 0x6641be81fd02e2 0x98c59980c301da 0x6cc15a82b904da) (w 0x1aac3e4851b0a8a 0x22ec45588b71166 0x2c32434c7630e36 0xadc18e81730186)) (q (w 0x9245fc8ce70f0e 0x7b430888a7048a 0x1f1c28d85870ae2 0x22e445887a5116a) (w 0x3ec00f8869044a 0x89652c87230032 0x2f8218ec24106e1 0x18461128371857a))))) (q (q (q (q (w 0x5b404b80c90cbd 0x7cc034869702d6 0x15c41568171008a 0x81c0fb837b146e) (w 0x2fa4673851b0b0e 0x1e9445a8beb0f8e 0x1fd443388bd1162 0xb7c17286111172)) (q (w 0x29644808723044a 0x32600c83050c86 0x3245f9826f1931 0x32600c85a70a4a) (w 0x22742a9851b0e31 0x1c44513894117f2 0x6400f81bb17d2 0xae40d9826304a2))) (q (q (w 0xb9c5f8826f01d2 0x32639480fb0192 0x7ce4b486230639 0x154c21f8ae318b9) (w 0x81e339872f086e 0x81c355857b0f11 0x92411886730e5e 0x7cc0d78b930032)) (q (w 0x31b43c342078032 0x92410388bd116a 0x151a103c0190462 0x6cc15880b31586) (w 0x8961458bad04f6 0x1cd2173c3530e21 0xd3c173431d882e 0x157c2a3899d063a)))) (q (q (q (w 0xad406181b30376 0x1c6c2a98225056e 0x19cc3aa868b0ec6 0x89416b42e7864e) (w 0x1aac28d87630e36 0x89645d88b71166 0x15142ab855511e5 0xcdc0f78a490366)) (q (w 0x18ac2b885e30bc2 0x1d5447a87250c4e 0x19cc52b85870a36 0x22944588843116a) (w 0xb9c45c87f510ce 0xddc0b88327044a 0x3ec064801906fa 0x7cc00c4207840e))) (q (q (w 0xb5e103822585be 0x81c16b8beb1029 0xb9e1b8820685af 0x1e1c0b8896d112d) (w 0x1c141a98ccf06f6 0xb5c1738be90ce6 0x81e10382df05ca 0x20ca16bc4391541)) (q (w 0x21f40e7807d046e 0x31043cd877d0f76 0x61c1a9818905ae 0x27740b885530e6a) (w 0xd3c2c383270c4e 0xc9c31385d9180e 0x10fc118837d06ee 0x1f2203ec0fb0b0e)))))) (q (q (q (q (q (w 0x222c3d380c3130e 0x2c5433a8789056e 0x14940f9824904ce 0x22a468142d7908a) (w 0x16ec16b837d02e2 0x1c6c46386431202 0x1f0a16bc5530ec6 0x22143d080c3130e)) (q (w 0x2c5433a838d056e 0x8c40f9824904ce 0x224a0f9c8410a4a 0x5c40c4878312da) (w 0xb5c03e81f306fa 0x1c1439787550032 0x3ec32186731202 0x1f610380c90a4a))) (q (q (w 0x1e7c06189870f81 0x19d43c082b71106 0x2f941248267162a 0x22420f9c9010032) (w 0x1764603888309be 0xddc19389dd0c4e 0x190c339875503e6 0x22cc41f88ad0b0e)) (q (w 0x32429280fb00fa 0x326112807d840e 0x1f40f9c2bd19b5 0xdec1a98c48844b) (w 0xb7c112889d086e 0x1f6064807d05ca 0x326603845f1221 0x8961bd82410031)))) (q (q (q (w 0xddc22f84d90281 0x10e4118888915d6 0x225c3c382771496 0x19cc38281710312) (w 0x50439980188283 0x50652b866d0b0e 0x225c52580c91111 0x1e1c45e80fb02e2)) (q (w 0xb7c1728be9199e 0xb945f48353044a 0x19cc382814105be 0x1f445e88b501f6) (w 0x1f665b8525040e 0xdda064c1a71289 0x1f207dc3530482 0xb9456c407d99fe))) (q (q (w 0x81e22f84ce8283 0x2ac2112c3f70735 0xb94064427785be 0x3084113899e85af) (w 0x23ec3e042e78686 0x17640b886850f8e 0x30c08f834311ce 0x30a41b98b850566)) (q (w 0x9141208bf91842 0x1f41a1896f0032 0x21e420f88888567 0x176438288df12f6) (w 0x50c21686390a2e 0xaf40b88b2b0506 0x85c56282ad00d2 0x2f2c17289d71972))))) (q (q (q (q (w 0xd0c4b782b316fa 0x2782141c01900fa 0x30e415682af0e5a 0xb944eb8217158a) (w 0x25bc1738b7d1796 0x308210bc5a70686 0x85c141837b16ca 0x1f400c85a70686)) (q (w 0x7dc3a68cb8842f 0x303c2928ac70456 0x6410b85a704de 0x72a10bc07d0686) (w 0x24a42e841cb9536 0x31431b8bf70a72 0x8a45cf8b4a8507 0x32467a835706ee))) (q (q (w 0x640b8807d1756 0x25b43c040c9842e 0x1cac4968cf919b6 0x225c4b68786842f) (w 0x169c67080c8855b 0x1c3c5f240c98032 0xaf45d583771696 0x6241ab82ad042e)) (q (w 0x230c395892d02e2 0x1f406485a70a4a 0x9141be40c98032 0x19cc2168608842f) (w 0x31045f48c4b0aa6 0x313400c89591732 0x31aa03ec07d0192 0x33fc03e40c986aa)))) (q (q (q (w 0xab6126837480fb 0x164a159c1f713bd 0x22b2172c553138a 0xb9617288b313ce) (w 0x3ac2e984810785 0xb9e231859504e2 0x1eca18ec42d0a11 0x1e4a1b8ccb11966)) (q (w 0x28f20c0c8310302 0x2fcc5e08ae50456 0x8ae137852916aa 0xdce03e83711531) (w 0xe363f788651569 0x291a1fbc0e912ed 0x195a20fc19b17e6 0x10de06180e90926))) (q (q (w 0x10fc2dc84351371 0x154c46388c911f6 0x1d8c38d86730e5e 0x10e666d82d30f92) (w 0x295c2c381d3190d 0x216c42a82d919b6 0x211c42787d710a6 0x336c1b3843885b3)) (q (w 0x2a640be87c102fa 0xa7400c85a705b2 0xb6603e837301f2 0xd343e68c470fb1) (w 0x10e60988c9e86e7 0x1f143db8ca30f71 0xc8413681968a73 0x122456e45458646))))))) (q (q (q (q (q (q (w 0x2dc0c281128abf 0x5641ac800c8b27 0xf0a2cac48915ba 0xfdc3c645e181f2) (w 0x18260c2815487ef 0x67c0d180f90605 0x1af20d1c3f7148e 0xdcc3e6830382fa)) (q (w 0x5c46404373869a 0xfde13d828b051a 0x124429c817d11a5 0x184627984d28a73) (w 0x30c24885390882 0x195c31983f7056e 0x144419b82108c47 0x12d42e784330a32))) (q (q (w 0x12441d1844108e6 0x14bc2a980c3086e 0x3242108c5bb0bb2 0x10ce2e7890f14da) (w 0xae40d983a70a8d 0xdc430f86230422 0x19cc3a3872f0e0a 0x2964391872b0dea)) (q (w 0x154c3b1871b118e 0x195c47d8cdb057a 0x11ce0f982b6886f 0x157c59e43f787ee) (w 0x157c59b44b590a2 0x129c25a817d0f7e 0x6ec2a3839d093a 0x3a431981710366)))) (q (q (q (w 0x7cc15c44b586e2 0x3a41fb8675096a 0x154c3b1871b086e 0xdce319837106e6) (w 0xfde429817d0f81 0xc0c3ec437386e6 0x16521b9c373086f 0x45c01980351346)) (q (w 0x2dc66d82bd0b26 0x287425a82b88abf 0x157c0f9837101c2 0x18cc2a987630e36) (w 0x1f40b8837101c2 0xb6403e837307ee 0x14e20f9ca990032 0xdc430f80c30422))) (q (q (w 0x19cc3a3872f0e0a 0x2964391872b0dea 0x154c3b1871b118e 0x57a108c65711f6) (w 0x6bc145828d18b2 0x240b882b704f6 0x266c219437386e2 0x176410883730572)) (q (w 0x5c466d88fb057a 0x1c6c2a983710012 0x259c42542118ec6 0x16043d8437390aa) (w 0x11041b9817d06c6 0x151c1ce849f0b4e 0x2fc415c82510366 0x336c1b880e9057a))))) (q (q (q (q (w 0x1d8c37d871b0422 0x4dc1fb85530e56 0x84608f8047026a 0x10ce08b873b0225) (w 0xc0e21c81310605 0x2bc054847307ed 0x1f40f98211086e 0x7ce54c801905b2)) (q (w 0x1f1a108c28506d5 0x216454c828582fa 0x2f4a0f9c07d03e6 0xb66236839108ee) (w 0x10e60c881930b8d 0x278a239c4490dd5 0x1afc4e142d985b2 0x28342a244b58ce6))) (q (q (w 0x1516104869a8a73 0x175a0d1c1a31255 0x2cf2057c0af0162 0x4d4181455f82fa) (w 0x165628d8bec8607 0x188e3df817d10a1 0x2c1a33ac44d0d95 0x23f4188468b81d6)) (q (w 0x1aae36286b306d6 0x2522359cbf31821 0x1ca429246c5800a 0x1bae2b387588d97) (w 0x1c3e13884630bad 0x2dd238cc0eb1621 0xf94267472d87ca 0xf161e283b68e67)))) (q (q (q (w 0x14840cd8cd3153d 0x1cce3998a2a8a43 0x1a8239ac5a90991 0x14a426446a1939e) (w 0x1d364a385b48e77 0x22fa1c6c5870719 0xbfc2e847599636 0x175217fc61903d2)) (q (w 0x302242c479090a 0x26dc40d4781814e 0x22dc282888a902b 0x211e4be85049067) (w 0x21a601280210939 0x221641380cb0f39 0x22763dc89ab0f85 0x22ae4de81290985))) (q (q (w 0x22aa457c4411355 0x1eea45cc8d50df2 0x5fe0bf879b188a 0x215245dcb8b1881) (w 0x212a461c89302fa 0x1f0a463c7b902fa 0xc2c4ee48c39186 0x1bec3aa85730a0a)) (q (w 0x295c39586730e4a 0xf644de85870c8e 0x234e58c884a8617 0x23ce4de86531445) (w 0x30fc42c48fd89b2 0x1dde4de884d0eee 0x288a482c9bd1579 0x231c43e490f937a)))))) (q (q (q (q (q (w 0x26f442388929223 0x8964cb8224908f 0x224a495c8ab1139 0x136418589418e16) (w 0x2516385887c8617 0x9d2185c4d90616 0x32dc185427588c6 0x6d4154430b937a)) (q (w 0x2ac3fb41b58596 0x25261778bf0928f 0x24fe4ee893f0a09 0x18a24abc9bd0ce5) (w 0xbcc13a46298d62 0x29fc30c85cf0ba2 0x25a64348a3092cf 0x22f2312c9bd0c49))) (q (q (w 0x2a3c3fd496d8c9a 0x26f457549879776 0x261e66789869337 0x1b6c3e1499f8f4e) (w 0x268e1228b688db7 0x85a4e1c4d90e15 0xf6451b421785ee 0x1494457874e938b)) (q (w 0x270c44c48af916e 0xec4483430b8616 0x24b42898892920f 0x273e4de872b1356) (w 0x275e4de8a2310f9 0x224c61b8a7b0f75 0x2c3c05585d693c3 0x126c07489e78936)))) (q (q (q (w 0x2bbc4f0449b8882 0x2964395897f125a 0x22ac36d49f1937a 0x13644f846db937a) (w 0x1b6e4be86da9157 0x260c26c82250882 0x27c64de84f509ee 0x2784495849b06e1)) (q (w 0x26f41828a5912fe 0x136445589f10a4a 0x114224dc9830616 0x126c444887d118e) (w 0x2782228c9bd09b2 0x45224dc9bd12fa 0x1142455c0b701c6 0x1c7a228c9bd196e))) (q (q (w 0x118c3fb471f81da 0x2c942928ba90ba2 0x1a4418284890ac6 0x11442f7861518c2) (w 0x173a228c7290616 0x16a42928b5504ea 0x14923fbc01904eb 0x1f43fb4225844a)) (q (w 0x11441858ca91312 0x279a3fbc9bd060a 0x19343e34225844a 0x26f44c486da9257) (w 0x1dec63280188db7 0x10b4575817102f6 0x262436d887d0f72 0x114426c82250882))))) (q (q (q (q (w 0x13dc3a285f5060a 0x17d64de87f70616 0x17d436dc98900f9 0x26f465b89bd08a2) (w 0x5c4632817e8beb 0xe6c23c84988ef7 0x149420585630a96 0x2fdc65380c516c6)) (q (w 0x18540f4896705e6 0x17d42f7869118c2 0x316185830508a2 0x2242205c4d90935) (w 0xb5420585a519b6 0x225c42688db0f36 0x13dc4c180c5111e 0x136438589bd0616))) (q (q (w 0x236c46989d688a3 0x13dc228888110fa 0x31418584d91306 0x102e4c4840a88a3) (w 0x1cbc31b85850e99 0x336c33985d9057a 0x169444888d111f6 0x102c44b898906ae)) (q (w 0x270c4de830b08a2 0x11464e1887c8817 0x33645ec440b8816 0x9d42d482e90a4a) (w 0x9d600c85ef1952 0x13044288a070df9 0xaf41ec832706ae 0x22843ce896f0882)))) (q (q (q (w 0x223c44089971342 0x12a418584d90912 0x26f4062840b094a 0x216a062c9bd196e) (w 0xc2e4c088bd0ca2 0xc2c42d8a6f10a9 0x176439c440b937a 0x296435689ab0e46)) (q (w 0x25b224dc9bd07b2 0x7dc49444a58c8e 0x10bc3b3454b84d6 0x1ab66348b6c8beb) (w 0x17d237ec7cd1015 0x1a7c28245f5937a 0x8e44bf80d70bce 0x296451288eb0466))) (q (q (w 0x1df44118683151a 0x217c3f188930f76 0x1ddc3d58897111a 0x152c1904233937a) (w 0x8cc56b42398646 0x27fa2a5c9bd127a 0x224a34fc1c901da 0x4c40cd47399356)) (q (w 0x8cc2a588988e9b 0xc7a119c30b0c66 0x1bf44868131032e 0x4d4486430b8f9a) (w 0x1d322a5c31f0646 0x317444c46fd826a 0x309c0e082b48e9b 0x5ec2fa476784de)))))))) (q (q (q (q (q (q (q (w 0x13644d588408beb 0x1d45184777894a 0x273a119c233030a 0x1acc119873906e2) (w 0x5f43d542338a4a 0x227420588af0e72 0x1364119830b064e 0x1d3c2208777094a)) (q (w 0x13e42068405018a 0x6439a85251422 0xbdc5b04233937a 0x307c0b889ce8817) (w 0x8e41358b330816 0x25fc261811f0642 0x26f41a084a514b2 0xe5c20682330032))) (q (q (w 0x31426c877709f2 0x28443a784630882 0x25144de87350a4a 0x136424d423389b2) (w 0x9ae42286471082 0x2262205c93d0935 0x13644a0840b0e16 0x10360a1837a8817)) (q (w 0xc2c6018b310472 0xe5c20584c90682 0x3141358acd09f2 0x8cc39a85251422) (w 0x26f400c85a708a2 0x11e423f8a768467 0x194c323889884d7 0x1ec40be8512872f)))) (q (q (q (w 0x20e426c86730e0a 0x3144de893b1062 0x1e4c0bb87b08817 0x89446d8a2308a3) (w 0x210441e89ab0882 0x13d44de88430c9e 0x20dc41c84d909ee 0x8ca112c233018a)) (q (w 0x102c11289bd04ea 0x3fc0aa42258e52 0x1aa4061876e84eb 0x11043218b3b0bae) (w 0x102e4de84d91356 0x224a23fc889116a 0x288c24dc87d0816 0x14944c184d9136e))) (q (q (w 0xc2c00c44a5937a 0x13dc25284c3920e 0x8941a6896f0912 0x12964de87350466) (w 0x13642528a231045 0x26f465b89bd1306 0xa161428896894b 0x13e6411817d0f5d)) (q (w 0x5f4463840b0f85 0x13dc39a85250936 0x13e4163896f1306 0x1294112834d050a) (w 0x102e4de8cb70466 0x122425284c306e1 0x13dc2058851109a 0x26f41198225069a))))) (q (q (q (q (w 0x2d2c4738bbc8817 0x26f437044a58686 0xf344f4854e8987 0x173466b86ad01de) (w 0x50c55483210b96 0xd0c25285f70602 0x84c2a545cb875e 0x2984483837b0ea6)) (q (w 0x122427b85cb030e 0x208a2a5c34312de 0x237a2e5c989121e 0x172c23f849b085a) (w 0x89c2ec8b7d057a 0x11bc2d58989094a 0x136418081710286 0x315c27b834312de))) (q (q (w 0x8cc205854b0a4a 0x32d223fc9bd044a 0x241c1bd87530426 0x84e1a1818714c2) (w 0x12241098cb708fd 0x102c1a1896f09ee 0x84e4de8233044a 0x27a205c3d90be9)) (q (w 0x2fdc662447f83c2 0x66409a81548937 0x2c9448380ff0206 0x8844bc82ff04e6) (w 0x158c40b8b4b0a4a 0xd344b78af10c2a 0x14a400c41038bde 0x122427b81030632)))) (q (q (q (w 0x664de834d12de 0x2b14473840d08dd 0x285400c82f30506 0x7544b78489102e) (w 0x89410985ef069a 0x4ac0c040198466 0x1c140f98515075e 0x20c432886250e3e)) (q (w 0x40e4de842d1086 0xb5446e8cff107d 0x40c25387930302 0x20e44188843085a) (w 0x122442083d9137a 0x31426c883d106e 0x303a081c0190466 0x68c0c0c76900a6))) (q (q (w 0x16ac5208b5f0e8a 0x9bc24687350a4a 0x278a081c0190206 0x38438785210a9a) (w 0x1400482e708c6 0x40e39480190206 0x620d1c34b03f5 0x40e4de81030db6)) (q (w 0x2c9429282af12f1 0x2bc434886150ac6 0x17bc00c84f70912 0x31441e82330206) (w 0x2fda062c9bd196e 0x6041a3834b0ece 0x118c596869f0336 0xada0c0c5ef18ce)))))) (q (q (q (q (q (w 0x309c34881d59516 0x319c0c085250346 0x3142f78b2d04de 0x6611980190206) (w 0x6453b826b1711 0xc4435a838a818b 0x6064de839e8207 0xaec5af80eb032d)) (q (w 0x5a64de81688347 0x123a0b6c9bd02d9 0x26f428b41fb937a 0x8864de85128427) (w 0x5ba0b5c9bd02d5 0x26f4262416f937a 0x8ce4de84c0844b 0x1442141c9bd0a29))) (q (q (w 0x26f424942e7937a 0xc664de849485ff 0x131a1a3c9bd0921 0x26f420e434b937a) (w 0x10364de841a873f 0x249220dc9bd0841 0x26f44ce441d937a 0x123e4de8a208843)) (q (w 0x190a248c9bd0d91 0x26f43b14493937a 0x12964de8a58892b 0x1d92260c9bd0e55) (w 0x26f453844c5937a 0x14464de8ad2898f 0x2b2a289c9bd0d09 0x26f44774515937a)))) (q (q (q (w 0x14864de89d48a2f 0x17022a5c9bd11ed 0x26f45c8454d937a 0x17064de88fa8ac7) (w 0x298a2e5c9bd14c9 0x26f42c045f5937a 0x18964de8c6c8b03 0x295a321c9bd1885)) (q (w 0x26f46464673937a 0x1a7e4de87068d0b 0x24d2356c9bd0eb9 0x26f446246b3937a) (w 0x12f64de84bc8d93 0x31e236dc9bd1181 0x26f466446e1937a 0x1c3e4de8cda8e0f))) (q (q (w 0x33ca38fc9bd1741 0x26f4369472b937a 0x1ce64de8a0a8da7 0x1f22cdc9bd0b35) (w 0x26f40f9407d937a 0xdce4de837283e7 0x2ae23a9c9bd1531 0x26f425a475d937a)) (q (w 0x1d8e37a82fe896b 0x1a8661e86a10f5d 0x7a20eac1d50ba9 0x142c41445d58be2) (w 0x1e422f8c8730f82 0x2bfa285c78b0a16 0x1d965be834305e6 0x1d94179896f0565))))) (q (q (q (q (w 0xace5be83431702 0x55a362c0210d89 0x8fc20e476580b6 0x2e7c30c441d80da) (w 0x2c942b4476785c6 0x1fde09c8c0c8eef 0x31ec3348a870421 0x202e0be87c48423)) (q (w 0x193c260892d05cd 0x5244e98a26902f 0x204a0a4c353069e 0x41c1be483d8492) (w 0x1e1442b8a2d011a 0x32fc1268a2690a3 0x3f407f80bd011a 0x134428881290bf))) (q (q (w 0x204e3c287a300b6 0x474428c2f1144d 0x57c22b824b049a 0x228c42f808f011a) (w 0x12e4530813e9143 0x120427e85fc9147 0x221c09c827d0536 0xbc45dc811d1146)) (q (w 0x18c0a4824d144e 0x214213ec14500ca 0x9f41ba829b85ee 0x740a488a100c6) (w 0x204c36c802101ca 0x1e143d188570152 0x52614d837c803b 0x2bf213ec83d00c6)))) (q (q (q (w 0xd4c1a78a27049a 0x9f613e885f02aa 0x93451380bd1019 0x32fa0a4c14900fe) (w 0x524031835304ea 0x1e8c3c2801d04fa 0x5c43e2817702f6 0x289a00ec80b10ae)) (q (w 0x2a4c14d80bd149a 0x5540198cc08293 0x2a4c14d81490226 0x9d61568a268293) (w 0x9f614d80bd029e 0xcc0418cf1144d 0xa6c0a4827d0226 0x1f140bd87851526))) (q (q (w 0x74405885702e2 0xcc5478a268293 0x9d213ec29b0226 0xa6c13e8147017a) (w 0x45422b809484eb 0x1e14667827484fb 0x202c42b817102f6 0x763e28149003a)) (q (w 0x743d181770f89 0x526043815e803b 0x5bc13ac9010925 0x7600e88948537) (w 0x255c36387551565 0xab6325832d0926 0x2522fec9610949 0x1b660328157021e))))))) (q (q (q (q (q (q (w 0x256a273c70109cd 0x8ba380c26d0636 0x31c348478597ae 0x11241a547a399b2) (w 0x1be637c834a9017 0x21321f6c3ff07d9 0x277a1ffc6530caa 0x2bfa17ac2fd05ea)) (q (w 0x26b440a480d9686 0x18565d486149027 0x29f2233cb8908cd 0x26ba40ac39f130a) (w 0x257431c483d92ae 0x1bae375839a90a3 0x150a42bc66d0989 0x3341a343a38746))) (q (q (w 0x221e37a831890bf 0x1292450c5fd0c4d 0xd0434448a39642 0x23065518492915f) (w 0x231603a802f0125 0x27ea3b0c7611091 0x2b82469c17118ea 0x32bc46987dd049a)) (q (w 0x1312469c171122e 0x234c3b048dd93ee 0x234e1a083228ec3 0x212446fcc971009) (w 0x1d843bc87b702f2 0x1e5c0b987b691cf 0x5ce3b0877911ce 0x55a3b0c8df0cad)))) (q (q (q (w 0x1941e54779816e 0x144a1e5c08d03d6 0xbcc4b148df823e 0x23ae39284c491cf) (w 0x22822eaca690ba9 0x23be2c388a18c8e 0x32ba47bc0b304f1 0x325247dc9650316)) (q (w 0xa04331491785e2 0x249621682128cc7 0x21b249acc970d41 0x24d4289493b8ca6) (w 0x20140b987b71276 0x1a842484935823e 0xaf448b864d127b 0x914601837710f2))) (q (q (w 0x944438881f0472 0x24d419181f70642 0x277a11cc015100a 0x2d2c147874b1806) (w 0x1ac2b8491783ee 0x1c9448b887b0b0e 0x8e443b893b098a 0x24d4190832303da)) (q (w 0x21d400a880510e2 0x1ae00a83411286 0x8e60d585fb1695 0x8d419c82811279) (w 0xb142b1836b0476 0x1f6c43787610f2e 0x54182881f02e6 0x1afc035884907fe))))) (q (q (q (q (w 0x13fc10840158c3e 0x158c11d823514e6 0x21ec2c387610f2e 0x21743ed886f002a) (w 0x21241ff881f02e6 0x1d5438286bf00d6 0x1614472401590da 0x255c00a42118bb2)) (q (w 0x2014645806b07fe 0x1ae37384c0802b 0x3052140c3d911b9 0xb1619085d7015e) (w 0x11e426580b108d1 0x11a626f899a8673 0x18aa265c3d90695 0x1b440a44ff8bfa))) (q (q (w 0x19344dd88288ac7 0x1ac3f945fd905a 0x10ac21386d48ec3 0x118422f82788f2f) (w 0x1fce3b184c08fb7 0xcb427f4805874e 0x172e2ed85ca89ff 0x7ca40accad06ed)) (q (w 0x134117481f8b52 0x2d4c02683249093 0xffc252485d83fa 0x21c6475857490df) (w 0x1ffc17f886b0f71 0x210c16388308fff 0x21de658884c90eb 0x131a43dc74509a5)))) (q (q (q (w 0x15bc43248dd84b6 0x15a2432c383070e 0x11d42f448e5879a 0x1d5419684ff0c4e) (w 0x14040b545e992ae 0x35c15f82c30656 0x108441e86ad1202 0x14061af83ff0926)) (q (w 0x16dc18883290cc1 0xc5435d48eb82ca 0x96447585130922 0xd7c1ff84930ce2) (w 0xb0c03780710d77 0xdb41b785010656 0xd7c1ff89570d7e 0x23ae2798c0a8a03))) (q (q (w 0x241a48bc18516f1 0x259451d4907871e 0x45c1e789ea926b 0x4c40aa493b8226) (w 0x22e0458148927b 0x2e620a4c18b0129 0x12524a0c7fb030e 0x2bc4375494395e6)) (q (w 0x10f407880510822 0x8403b85a10baa 0x53411785a70a52 0x2e6459989410296) (w 0x2ac1ae8bad1976 0x268449481bb0572 0x19540bc841c80ef 0x1f240398789124e)))))) (q (q (q (q (q (w 0x30c19380211612 0x25440f2822f060a 0x6ec15c807704de 0x1eea03bc9a11252) (w 0x18cc2108b6b0b32 0x5f43a940f18c8e 0x1cc3ec86bd0fca 0x1a432380c301e2)) (q (w 0x169c2a883410042 0x1dc4a881df0572 0x9b40fe804d0a72 0x98c15781a50042) (w 0xf3460e407784de 0x9bc4a885690722 0x1dc2d482af04c6 0x3c6216869e80ef))) (q (q (w 0x1f020a5c6530f75 0x77e1ff87b7100a 0x1f0444881770f3d 0x15a6580837c883b) (w 0x1e6c3dd817510ed 0x5fc2b4837186e2 0x2654448456982e2 0x224425e879e8bab)) (q (w 0x191e44187c110e6 0xea63e183a90f91 0x25344878bc3068d 0x1c041174655892a) (w 0x9b413785a71666 0xac44d084c904c6 0x340407682af17aa 0x256c46f81de8dd7)))) (q (q (q (w 0x9bc4d085690b52 0x3b407280c304da 0x1bac26485a707fe 0x21b20efc2af1a02) (w 0x16a43238753100a 0xffc4d085690992 0x3b407282af0186 0x8ba0efc1df1a02)) (q (w 0x26842648b331846 0xac46808bd503be 0x77e1368263055e 0x24a40f2834d12a1) (w 0xabc4d0826f0432 0x77c0fe822f04c6 0x7960ef87cd0562 0x13403b834d0a71))) (q (q (w 0x1de0ef800303ca 0x13220efc47b08d9 0x77c30c407780ee 0xf9c2c141df8ac2) (w 0x9b655587ba83cb 0x5c431981350ec9 0x11ee311888e855f 0x18ca2b4c42d17b5)) (q (w 0x1eea30cc171011a 0x235c24a46238a26 0x60632781808c8f 0xb9213ac2751211) (w 0x2eb2172c4c50cda 0x277a23fc1d908fe 0x113a375c1db1352 0xb8c13385f303aa))))) (q (q (q (q (w 0x113e124837c83ab 0x55a067c0cf05fd 0x6ec26445f3823e 0x1e7e12484c88e03) (w 0x21ce1aa824b0e41 0x32a246fcc030991 0xf34528490f8bf6 0x99c64d88e71412)) (q (w 0xb7c361837891cf 0x144c48185808d87 0x9dc0c488149207 0x72a13bc2df069e) (w 0x98c16f89fd0b4a 0x1dc15c41cb978e 0xb7e1748a0900ef 0x8543758bf712e1))) (q (q (w 0xa440ed826f1402 0x9bc15b82bb0ed2 0xaee0fe84c8842b 0x6ac5a246eb832e) (w 0xe442fc88508ed3 0x1de03b82b48bf3 0xdd20dfc1bf05da 0x1a5240ac24d05ee)) (q (w 0x62c40a4695869a 0x1c660028718902b 0x17e2428c64b14a9 0x194c49243998732) (w 0x249632781f28bf3 0x9aa49ac3411269 0xffc0f9426b8722 0x25160c78ae89283)))) (q (q (q (w 0x1b6225ec1770979 0x12343ff46d9830a 0xe161c286748fff 0x1c7a162c4850589) (w 0x194425a44858ca6 0xb9632782e4896b 0xdb61af83ff06d9 0x241a327c6071249)) (q (w 0x193438743938726 0x172e32285ca8c9b 0x20d227fc64b09fd 0x194c3a9464585c6) (w 0xbdc17880068c97 0x19d63a285d28ca3 0x1322387c2170991 0x271c3d7471f848a))) (q (q (w 0x241e0de8194906b 0x2ff203ec98900f9 0x31c2492c34312de 0x8ce1a58233023e) (w 0x69c03e82e908fd 0x159461a814088ff 0xad20a0c07d05d2 0x181c58f8cbd17f6)) (q (w 0x11fa2b2c07d05d2 0x31342b2847f8282 0x16a4322495186fa 0x1f4174895092c7) (w 0xf343d184b092a3 0x30d453482b9020a 0xb5c0dd85250d22 0x2eac2d385650282))))))))) (q (q (q (q (q (q (q (q (w 0x1f41748607163e 0x1e8e3d18cc68963 0x29d429f801912a5 0xf342d587a30aee) (w 0x2eb42f78691186a 0xba43038b1f0572 0x13220a0c14100fa 0x2f5c61543cd8482)) (q (w 0x14fe03e82e90bf6 0xddc0ec83cd0ac9 0xe5c27e853f06ae 0x2d8a29fc07d05d2) (w 0x21cc5d68377049e 0x6ac0d283551756 0x93e03e82df05d2 0x159434881050281))) (q (q (w 0x254417482b9175a 0x9dc03e82df049e 0x258a082c53f072e 0x12c40a0c07d034e) (w 0xe5c1278951020a 0x41603e853f05be 0x251434b82550cbd 0xc440c7804503ea)) (q (w 0x161c39083270626 0x8c411e82370a62 0x1ac4336857b0b66 0x257c33e86810756) (w 0x1f453e8a350a1a 0x1592022c06d0862 0x13220a0cbab0282 0xdf45e38b7d0962)))) (q (q (q (w 0x5020fac07d05d2 0x7d423f807d05d2 0x102c40341418992 0x20243b888110f5a) (w 0x13644398105027a 0x159410d8a970b4a 0x8a40e58ca108de 0x1dc0ec8607163e)) (q (w 0x50403e81f505d2 0x328456781c91322 0x181c58f82290396 0x1f4174807703b2) (w 0x8de0a0834303ea 0x160c10084cd07d9 0x86c54b82370b56 0x32842b2846f181e))) (q (q (w 0xd0c0ec82290396 0x2c7c0fa814100ee 0x50603e82e90c0e 0xa3c3b388e50c2d) (w 0x5041748ce305ae 0xb7c50484c90b52 0x2cd439041cb80fa 0x2c7c5ea87291662)) (q (w 0x239c16f82e90c0e 0x1f426485a90396 0x282415c80ab148e 0x15920e5c07d05d2) (w 0x1f417488e701f6 0x13242d481cb0376 0x262c5d38b7281f7 0x72c26485a901f6))))) (q (q (q (q (w 0x3ee03e82e90282 0x33da0e5caab1335 0x1ddc28341f580d6 0x338c0d384210186) (w 0x504082807d05d2 0x4a429b887c8403 0x22642a88045023e 0x1b40fa886d0282)) (q (w 0x4a42b14045820a 0x21220a0c87d186e 0x278c4f682b11666 0x50422f8c2d1626) (w 0x20240228b9515e2 0x239c39485251126 0x1b40fa886d0402 0x20e44488bdb0f76))) (q (q (w 0xba43038b1f0efa 0x24001810500fa 0x116082875301f6 0x7c0dd8b850ac9) (w 0xba402280770992 0x6241be401f80fa 0x7c03e82e90492 0x8a4527401f8992)) (q (w 0x2ccc26440458006 0xdf40228a090d86 0x181c58f801f02e2 0x3ec004807d05d2) (w 0xff41f5401f8e6a 0x22542ea8942808b 0x32c248407d9122 0x1eec3cd8897059a)))) (q (q (q (w 0x333441940fb9046 0x11c0af41058f92 0x8740ac4141827e 0x45c0c5803683eb) (w 0x61c3b541198232 0x86e1a6830a8403 0x175a10ec1290995 0x1cda114c46304e6)) (q (w 0x13409f41d983b2 0x8f602883f0846f 0xa02127cb9d1115 0xe5c43e88930e9a) (w 0x29d410f892884ab 0x56a13bc9790592 0x23444fa42d782e2 0x216216fc989112e))) (q (q (w 0x20d43e34285850a 0xc2e43a881885d3 0xd563e08c050f8d 0xfae31d89db06ed) (w 0x29d21aac64706a9 0x214210fc2c9043e 0x102e44483ed858e 0xe7e2b78727073d)) (q (w 0x22aa218c0e30b25 0x72c3dd447f91b6 0x2d607180b48397 0x7ea0a0c14102b1) (w 0x2a3c0bf44b1874e 0x133619688e88997 0x141e41480db0f81 0x143632b801f0029)))))) (q (q (q (q (q (w 0x14fe0b882170c65 0xd1c0fd83a70a0d 0x84c2148c7a868f 0x8244a242138442) (w 0x886188830f0082 0x2cda29fc53f02fd 0xdc22b1c243048e 0x15960b8834d18ca)) (q (w 0x1ee43db84491139 0x136427984f711b6 0x86c55781150f8a 0x1efc00280b716b2) (w 0xd5210dc34d0b4e 0xf2c2ec82bd05fa 0x6f44628b4b169e 0x1af42d4807516e2))) (q (q (w 0xd343e685a70436 0xcc2b187bf07fe 0x32940b881a50aca 0x86e0d285630aca) (w 0x13941dc8c7d0b35 0x258435f89dd06d2 0x21bc4ab85e70bca 0x1ea43da87c311de)) (q (w 0x169c3d983ff0f7a 0x1f2415e82fd0f8e 0x1edc4028ba486ab 0xd542c984310186) (w 0x85c3dd83ff0066 0xf2408e436982e2 0x234204843b029e 0xd541b48b6f0126)))) (q (q (q (w 0x1eec019821b064e 0x53e0b88563042e 0x1eec03a830316b9 0x1a7a181c171042e) (w 0x1ecc3e4835506ca 0xf2c05b890686ab 0xe441e48355023a 0x108c204805b0876)) (q (w 0x1f0c1818093011a 0x1efc3dd814f0b4e 0x158c10b80330436 0xdec1b8414f82e2) (w 0xc0e1a083708437 0xd563db86a11009 0x86e18181710435 0x86e10d824906e1))) (q (q (w 0xdec19e833f166d 0x53a181c249042e 0x1eea0a7c21b034e 0xd8c34f89dd0a1e) (w 0x44c06182a706ce 0x125401789610cd6 0xa243d786bd094a 0x5c4128826304d2)) (q (w 0x98e05e87b307fe 0x4e43dc82810f85 0x98c18f832103da 0x5c418183ff16d6) (w 0x1f342d387c30f92 0x98e10d814f191e 0x88c6188c130b3d 0x158c59b81f700c6))))) (q (q (q (q (w 0x169c0b887cd04c6 0x24f2111c14f191e 0x2e0c4384263816e 0x28f44c9869503da) (w 0x2d2c62b87c1051e 0x1f0c0d585290b52 0x323c18183ff0b4e 0xa9e017807a851f)) (q (w 0x30c435e830380ea 0x1f341478563166e 0x86c0a78c8f0446 0x24ac1aa414f82e2) (w 0xe9c28d86f28447 0x46c1498114851f 0xcfe2f781e88527 0x1ac4612893113a1))) (q (q (w 0xd5633f866b0cfa 0x20821b2c071143d 0x192c44b43699792 0x13964f280188797) (w 0x126a2b2c00516b5 0x1a4419f8c610522 0x148c057433f8592 0x148e2e0882c8937)) (q (w 0x1ed43de87070f8d 0x145c47885230cee 0x1eea291c989002a 0x47c29188230cee) (w 0x9e448c85bb0646 0x148e00a82bd04a2 0xcfa2bbc6e70835 0xcf4644433f843e)))) (q (q (q (w 0xcf619e89548af7 0x22422c1c4df102d 0x255c3a38517163a 0x167e23b81148b27) (w 0x16ae44985d51609 0x179e3d281750f8d 0x17ee42888cf11a9 0x30ca30bc00515d9)) (q (w 0x11f42cf42e185c2 0x2c4056821488fb 0x2b61378a1b145e 0x24144cd85b109fd) (w 0x167e271870a842b 0x31fa2d8cccb14d5 0x167c63d8a2915be 0x1cbc160842d0e16))) (q (q (w 0x1d1c305855d0eaa 0x16b42e5459f92ae 0x191e4ab870505ce 0x2c3c60387450645) (w 0x19d232bc45f09a6 0x25ec20646758dbe 0x32c46a46778e0a 0xd3c1a9800c8d03)) (q (w 0x1b0e2d488908d2f 0x63c0c98bed0fdd 0x11a632484688e43 0x16fc2f4c7430bd1) (w 0x2ca42b885210772 0x19c433987250b0e 0x1c9e19688ef0926 0x16d22f4c3b90bd1))))))) (q (q (q (q (q (q (w 0x148439385bf0a4e 0x1c943368b290ae2 0x11d424986710ce6 0x13fc1fc832d11de) (w 0xefc54a45278b0e 0x16d416183f90a4e 0x19cc33687510d3e 0x23bc23a84930d8e)) (q (w 0x149e2c384ff065a 0x225a2dfc34d181d 0x19b600f83ff103e 0x19ce0c781930ae1) (w 0x1c9e27084431355 0x2a9a38ec1390e39 0x26c1a54737864e 0x130437d81230a26))) (q (q (w 0x1d4e1d382fe8ea3 0x145a3b3c57f0c75 0x8ba00ec653003a 0x194c28b477183da) (w 0x76216801c8a2f 0x16a415c81c50c9d 0x7140e3864e8eef 0x23041848490838f)) (q (w 0x1e8e1af83ff0a26 0x183a00ec01d1129 0xf4c519460f803e 0x13cc22084d50f5b) (w 0x117c53347b58c22 0x1f362ed88ee8f8b 0x16e2035c06b0af1 0x27122bcc60d06ce)))) (q (q (q (w 0x13744b548078a36 0x32cc3cd44db89b6 0x2026589801c89bb 0x204614a824d17b9) (w 0xd5c27e837b0c72 0xdea40fc17109e6 0x20460b883791022 0x20ce1ba82490f1d)) (q (w 0x13743ca88110f15 0x11945b648358f36 0x1ae42ff84590902 0xd4c1a78c2f1976) (w 0x1e2c40f801f106a 0x17fe3cd84dd0f2a 0x1d141a78cbb185d 0x1e2c2ff881106a6))) (q (q (w 0x17fe3cd84dd0f2a 0x20ca408c9c30f35 0x5c43d3848f057a 0x13743ca881f003a) (w 0x246441948358f36 0x117c23285d3170e 0x7c3d28811106a 0x1e540b885ff0f16)) (q (w 0x1e540b8863109ba 0x2f741bd446589ba 0x119418081711976 0x1e540b8878b003e) (w 0x1242180c79b09ba 0x119612d86e102c2 0x174c27889471675 0x19c400e845f0f8a))))) (q (q (q (q (w 0x1e7415e849308ca 0xd043c983270f16 0x9341be801f0f22 0xc041a9834f185e) (w 0x207c3d386490bfe 0x13743ca81710f16 0x72180c17f0f36 0xd5c37087a70c52)) (q (w 0x1e2c094877b064e 0x1e441808799094a 0x1e5400f879b0ca6 0x2d2a180c78f09ba) (w 0x59c3b944659832 0x17c403a82230db6 0x94448686a10a16 0x2d7418f811f009a))) (q (q (w 0x5c400a8069045a 0xe3c1da41678b52 0x67c54b802d0b46 0xd0c18d80af058a) (w 0x142a116cc57124a 0x1dca162c015129e 0x1d8c35344dd80da 0x5416284dd0e1a)) (q (w 0xb1600f86a102e2 0x2e3c16282230f81 0x2434016839d076a 0x3cc116897504a2) (w 0x259400f837b057a 0x76c5a585ef0c3e 0xddc62b892503ce 0x59c11781fd0686)))) (q (q (q (w 0x2d2c49285ef03b6 0xddc15e861f12ca 0x315c1a185a706f6 0xb600f85a90a52) (w 0x3ce1648339164d 0x59e19c85cd13b1 0x59c2e785d90a45 0xc7c07989a711f6)) (q (w 0xb40fb8c311406 0x7c2d4852918ae 0xdec0b883770c3e 0x17dc5a4402d8686) (w 0x9141208925067a 0x306a016c343005a 0x89c51e40f38686 0x3ce122892501e6))) (q (q (w 0xacc40681ff08c9 0xd0c00f80f306ee 0x7dc3b440f3805a 0x132400f802d01e6) (w 0x3ce3298822805b 0x21f20b3c6530f35 0x50c16441db8ca6 0xd0c237823915fe)) (q (w 0xffc00f83971312 0x7f62eb801c83cf 0xc3a111c6531071 0x194c620422784b2) (w 0x4a41aa8680845b 0x32a2162c3ff0196 0x8e411643398bee 0x262426482411806)))))) (q (q (q (q (q (w 0xacc111433d87fe 0x3cc26485bb058a 0x248a159c3ff003e 0x19fc220866b0ede) (w 0x79c11186811172 0x17bc164891b09b2 0x59c06582b3003a 0x300c00f822d01e6)) (q (w 0xddc17d82f3057a 0xcf41bd81711312 0x79a159c3ff0992 0x2efa0f3c4c903ee) (w 0x1a8c4d885c50882 0x17642ce825b184a 0x87c31c863b003a 0x32c0f3822309e6))) (q (q (w 0x2eac15e82fb02ce 0x76c487822d12b2 0x300c00f82b301e6 0x52c1ff89890992) (w 0x52e578880e81e7 0xd5c26485a701e5 0x2222079c39707fe 0x59e07988b5125e)) (q (w 0x76e60387db10f5 0x14a42e785d90b25 0x136c44b41e781e6 0x19640f384411356) (w 0x59c03580710742 0x22c43fa88a510ce 0x222445a83d90ea2 0x225a0b3c0f30b4e)))) (q (q (q (w 0x14a40ed8167085a 0x10ac213836482cf 0x1d843f8842103b7 0x1fd4452888907b2) (w 0x79e07983a7116a 0x1d3c2608441110d 0x79c5098b7b01e6 0x59c43c80db074e)) (q (w 0x20b452983251162 0x14a401c83231402 0x339a0b3c7c70b4e 0x79e0b88285042e) (w 0x79c2f3834110b1 0x23320b3c32302ce 0x79e118822f00ea 0xd243c38b7117d1))) (q (q (w 0x294c42c83cb02f2 0xc8c1a087c70646 0x59e1928167121a 0x2fa43568a5d0bcd) (w 0x79c193822f0432 0x3cc00f8859038a 0x1e1c0bc86ac8447 0x79c3e3822300ea)) (q (w 0xa2c00f81c510b2 0x140b383270d9e 0x21e20bcc32301e6 0x2cc584847316ae) (w 0x7445881790e06 0x94424a873d02ce 0x13c44441e781e6 0x1c0c05988b503ce))))) (q (q (q (q (w 0x1bfa059c5a702f2 0x59c0bc80b30cda 0x26ac310854c8167 0xf6426287250ade) (w 0x2cc192416781e6 0x5e6378801c8167 0x21520f3c5650039 0x166a111c85b0f9a)) (q (w 0x157421585b906ce 0x8b607989570e5e 0xace0b8876b10ed 0x2be210dc21b02fd) (w 0x157c2b142c58492 0x1302164c243048e 0x215c2dc433d81e6 0xcb4188434381e6))) (q (q (w 0xafc11043558252 0x162110c1d304b6 0x165c0a5405980e6 0x6bc4878b7f005a) (w 0x117c00e414b85e6 0x9ee2dd827a86cb 0x72133c2670039 0x173c00e43978ba2)) (q (w 0xffe2e9801c876b 0x180a215c5bb0c01 0x243400e445f8b76 0x11be2e4801c88cb) (w 0x9e21b7c0f306dd 0x16ec23642798b76 0x11ce2f7801c88db 0x1832260c0f30c15)))) (q (q (q (w 0x116400e44dd81e6 0x117622e801c88b3 0x72235c5bb08d5 0x3cc2d9446388c6) (w 0x148e079862a8a17 0x189a2aec0f30b69 0x3cc141455f81e6 0xb9e07982e68507)) (q (w 0x72137c26f0039 0x9c400e427384e6 0xdae079836a84e3 0x10822b2c0f30b71) (w 0x279400e442181e6 0x16762dd89ca8b27 0x722d9ca1b0039 0x1d3c00e45b59426))) (q (q (w 0x124607984908b73 0x2afa2e2c0f30fd9 0x16ec56445c98b76 0x173e346801c8b9b) (w 0x255a2e8c0f30fe1 0x3cc01e45d381e6 0x122e245801c807b 0x1252249c0f30925)) (q (w 0x3cc252449581e6 0x131607984c4894b 0x1b5a2ebc0f31355 0x3cc26345e781e6) (w 0x17be508801c898f 0x2b52289c0f30a25 0x22fc00e45f18b76 0x31e063801c8bef)))))))) (q (q (q (q (q (q (q (w 0x722ffc5bb1195 0x147400e46018cb6 0xef607983bc8a3b 0x72301cb170039) (w 0x2b3400e460b962a 0x189e2dd86fe8c1b 0x2c2a314caad0039 0x3cc2a5462b8b76)) (q (w 0x1536079854c8a97 0x72318cb410039 0x2d5400e464992f2 0x196e5f9801c8ca7) (w 0x72336cbc10039 0x301c00e467f9812 0x1a36079899a8d03 0x72351c5bb17e9))) (q (q (w 0x303c00e46a79822 0x1b5e2dd874a8d9f 0x160236dcc2d0039 0x14dc00e458181e6) (w 0x1bc6629801c8a6f 0x29e237fcb070039 0x314400e474b81e6 0x1abe07986ae8e9f)) (q (w 0x72356c0f30d59 0x27c00e46918d22 0x1d8e517801c813f 0x14ba359c0f30d65) (w 0x3cc364452f81e6 0x12f607984bc8d93 0x1c1a370c0f30dc1 0x3cc369470781e6)))) (q (q (q (w 0x1ce607987388da7 0x166a25bc4b70039 0x8ac00e459b81e6 0x7ce07981f28457) (w 0x1aaa29ec53d0039 0x3cc3ae46ab81e6 0x1b162dd86c48ebb 0x7216cc5bb05b1)) (q (w 0x1a2c00e441f883e 0x2be057801c8d17 0x7200cc0190039 0x1d6400e4207840e) (w 0x130e07984c28eb3 0x723b4c5bb16a1 0x16ec4ad476f9402 0x1e3e2dd8afe8f0f))) (q (q (w 0x119a3cac0f31079 0x2c9c00e44678b76 0x1f6e2dd8af48f8b 0x20123f6c0f311b9) (w 0x3cc43847f181e6 0xa060798280900b 0x19523b0c0f30ec1 0x3cc14d465581e6)) (q (w 0x188e07986228537 0x77a3f9c0f30fe5 0x3cc48141df8b76 0x7962dd81e4901b) (w 0x1f22b0c5bb0ac1 0x228a03ec0f30b76 0x25cc00e480f81e6 0x7560ea801c9023))))) (q (q (q (q (w 0x72309c6130039 0x139400e421f843e 0x9de13b801c89cb 0x133240fc0f31181) (w 0x3cc07d44cd81e6 0x9d6079827481f7 0x72a109c0f30425 0xeb400e41cb81e6)) (q (w 0x8a6114801c875b 0x721f5c0f307d5 0x15ec00e45bf8b7e 0x126e24d801c8af7) (w 0x211a33ac6750039 0x3cc323483381e6 0x85607982148c8f 0x185a293c0f30a4d))) (q (q (w 0xcfc00e46178b76 0x20d6507801c867f 0x23da2cfc0f30b3d 0x16c400e45bb8b76) (w 0x17a607985e88b63 0x1c9a056c0ad0039 0x195c00e472781e6 0x1d4607987508caf)) (q (w 0x15e2035c0f300d5 0xce400e40f381e6 0x76641801c8673 0x1d522bccc370b55) (w 0xd94027483d8ba6 0x21262ed84dc908f 0x215e12382430015 0x219e262851b1909)))) (q (q (q (w 0x56a35ac6b50abd 0x2f12438c0a3027e 0x69c32248738aa6 0x19163258838834f) (w 0x5ba43ac25b0921 0x23f4411487780e2 0x21ee1c78cd090f3 0x1f2c44ac94d0929)) (q (w 0x227614683208f97 0x4e40ac80a70182 0x204c24740a788ee 0x30f432a48a3905a) (w 0x100c57848b9802a 0x20bc3c081571146 0x29c1a68341068a 0x209c6058b8708ee))) (q (q (w 0x5dc45c88fd0272 0x29e09c88230f22 0xc9c1a687cd105d 0xf8c201882b02b6) (w 0x12a4278837f105a 0x4e441388db094e 0xaf424748a3814e 0xf3c5578113105e)) (q (w 0x11dc23584af016e 0x195426c80c3170e 0x5409c882311e6 0x13645c343cf905a) (w 0x1cc426084410c8e 0x1c7441782511802 0xf3c0be881b005a 0x1d1c0538823105a)))))) (q (q (q (q (q (w 0x228c24a873d0ba6 0x11ac2018778879f 0x12ac4f684f106fe 0x228c1e78af7095a) (w 0x29e4138139014e 0x18ec1ef85971055 0x136426d89f90cb2 0x1eac47983bb105e)) (q (w 0x2edc40d817d11c2 0x20743e7882515ee 0x174c3828823104e 0x202a1e7c33d0df6) (w 0x1964093816b007e 0x190c47983bb09b6 0x19bc3e580d301b2 0x20ba1efc33d0df6))) (q (q (w 0x140c40d84df005a 0xf3c41683df02fa 0x34c37a86fb0ffe 0x11243e5833d01b2) (w 0x20743e78825002a 0xf3e41087af1046 0x57c417811109f9 0xf7e41184d909be)) (q (w 0x32641780c91269 0x32460086470981 0x1dcc1a0806507be 0x208c0be817b1036) (w 0x24b43a385f9105a 0x236c254833d0ba6 0x1ebc4118827079e 0x23b456040c99042)))) (q (q (q (w 0xd341ca887b00ca 0x30414c8638879f 0xd34051815f0906 0xd340a2889c8183) (w 0x144c06183c2828b 0x15840a28159023e 0x12cc060834d0176 0x208c3c88177014e)) (q (w 0xd3431c84810b3a 0xf3c57840bb89b2 0x5441384d90176 0x29c4108791097a) (w 0x1e440bb88f31046 0x103c56040bb9046 0x128427b863b11da 0x19a060c34d15e2))) (q (q (w 0x18e42ce82990356 0x2ec060887b10f2 0x540bb8827069a 0x29c4108791097a) (w 0x1e440bb8bb31046 0x208c05388210192 0x27bc40d40678f5e 0x29e0bb817d0f22)) (q (w 0x2adc37b80330291 0x206c3b98153069e 0x5f40bd80a70f22 0x1ebc411887902ee) (w 0x1a1a05dc82708ae 0x13040eb8331065e 0x2094600848f0bea 0x52060c82d0f9e))))) (q (q (q (q (w 0x122441084a70a06 0x1e44060882f09e6 0x1bd437d817702fa 0x174c19e88f30e8e) (w 0x208c41384d90176 0x19e03388190f5e 0x2ee411817b0f5d 0x1afa060cccf15a1)) (q (w 0x24ea064cc630ba6 0x206a0a2c395090e 0x206a0a4c4f9154a 0x75e37b815389f2) (w 0x5240494299817a 0xdf440d414982e2 0x21e043817109f2 0x54c197c34f0ded))) (q (q (w 0x209c08e84570116 0x21c046829902e2 0x2ada043c1710292 0x13e440d83751776) (w 0x2060b880870102 0x13405480210fa1 0x25419786088293 0x2eec34b429982e2)) (q (w 0x206c14c807f06ea 0x209c3e880a909f2 0x5c408980210102 0x19c272407f810e) (w 0x14402680f702ae 0x8403f800900b6 0x21c0b8811d0226 0x16c0eb80948043)))) (q (q (q (w 0x5c401080bd0102 0x1f4403a87fc80ff 0x21c01080b700fe 0x2adc13e815e8043) (w 0x209c17882f70dee 0x18c088810b02e2 0x1fe010815315a2 0x840318ad102a5)) (q (w 0x21e10c835c8103 0x2adc046814902a9 0x5c417882f70dee 0x84040815301fe) (w 0x1bdc55b8caa8103 0xa4c27c881b05ee 0x5c4010807f0102 0xcc55b81528043))) (q (q (w 0x2a941ba407f8042 0x5c427c881b020e 0x45a040c02100fe 0x13e440d80670182) (w 0x32aa033c1710102 0x12ba054cad10496 0x209c0548119028a 0xbc033801902e2)) (q (w 0x208c3d780a70066 0x13e440d807f02e2 0x8401a882715ce 0x1bdc1ba40678102) (w 0x2060b880bd021a 0x18c0418ad106e9 0x206c040806702be 0x5c4010807f09f2))))))) (q (q (q (q (q (w 0x8405d87728043 0x19e22083b48043 0x1e4441181770f5d 0xf8c10340218042) (w 0x1b044b0855e80ff 0x20e26586328103 0x29e17882f70015 0x3e3f2817b001d)) (q (w 0x2cda054c77b0991 0x1aa424940bb842e 0x45e1a88c408183 0x238c28c85d90d01) (w 0x1d641ce88290de6 0x19d208cc8270bee 0xffc61d86370156 0x238c2cc85d90b0a))) (q (q (w 0x20a42fe88130aa6 0x2cec08c85a511b6 0x209c27584ef06ca 0x1c2446b87050e2e) (w 0x20b401084d91486 0x2bc05586fe8233 0x80a055c6031012 0x2df41918b330db6)) (q (w 0x208c0c082bd1026 0x2bc441687450b72 0x1764305802111b6 0x2ac40482730d02) (w 0x27b429285b5104e 0x2be1b284d309b2 0x8421686770505 0x2bc2fb839d1046)))) (q (q (q (w 0x134c2c984d907a6 0xd945c340af86ca 0x2ba0a2c8270156 0x19fc3ac87d10ebe) (w 0x9cc1b289ed15e2 0x52641380ab1012 0x2ac1b285b90272 0x20a20a9c5ef104e)) (q (w 0x20b446b854f11c6 0x1f14384874f0762 0x208c0a98a4312ba 0x8409e862913d2) (w 0x176441380ab06ca 0x2ba09ec4d90d02 0x27a4014854f0232 0x208c41386ff0a6e))) (q (q (w 0xd942f781490b72 0x1f4436d86568053 0x202413981490052 0x4f42f788270156) (w 0x14a43fe4029828a 0x11d42a640298052 0xefc1d140af888a 0x208c010864a8233)) (q (w 0xa340528278827b 0x208a052c32102b2 0xc408941458c96 0x526163836a8063) (w 0x219a0a9c83d13b9 0xaf440641818b0e 0x20443208a1883af 0x3b430b4203835e))))) (q (q (q (w 0x11ec325888e8497 0x9cc1ab896e84e7 0xa3645784c88507 0x5ec3df429984e6) (w 0x23cc14cc2990efe 0x6a414187fb09be 0x1efa197c1af035a 0xbec4d0433182ee)) (q (w 0x1c343ee435184e6 0x298405282bd0d02 0x209c29d8535030e 0x1c741288139003e) (w 0x6a41398341166e 0x2c7a052c1af035a 0x221424882bd059a 0x94459b80a50f3a))) (w 0xa6447984d90e3a 0x124c354832f1102 0x6a4139801f104e 0x52c1af035a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,5387097863744825597983),(10,14362787926),(12,121510666362994),(14,1121515066619011186),(15,1581239),(16,12214255649),(19,68915671629080378624761991),(20,986406528108871734),(21,8486470663287348846742),(22,139102583791803),(24,55616823422429918951276679),(29,9187577545777181294761),(30,8121122872),(34,128657491894475),(36,6494024117452704669832),(39,1053962723422060682),(44,7453272829182273003659),(46,5050884557557899726109563908374667),(47,7121222423158688219275),(51,134155586125907),(53,58829979648070),(59,1121499123901980838),(61,6494033124651959435400),(62,8634112117639264075814),(63,8670960626972464095346),(64,1445724207648178236),(65,12147884065),(67,9298023808194401697969),(69,8117508748120295637137),(79,9335174024060435046514),(80,282280555164973319511150526504),(81,990895282853142668),(82,15369461857),(83,8412584594056007590027),(84,106115489792033),(85,68917110632761708053446770),(86,8338910223695779127410),(87,517967839459205205),(89,74961887160650264221007992),(90,64987511238522682488291475),(92,64383048328715367900954771),(93,58337312412496896646651934),(96,311),(98,8486497689285307326664),(99,76473745596115128784969842),(100,35738154893360),(103,1540278906014588953),(111,118477903405421912725274630),(120,68726658179120),(121,931042135182645053182674739233),(122,1657384043413250121),(125,1116992773347344434),(129,309521584070553912365539541018),(130,104581381609640745281486940),(139,9334921799940508549216),(140,13208332681419567013961),(149,972895730301067417),(151,222849156487367540645478612998),(158,1490998),(160,66498963705999737239011474),(162,12214255648),(164,11806461178467179749408),(165,1139547607875936437),(167,842269347316768798),(169,68726658138172),(179,4612203991214985011282),(180,1288047087694594070),(181,1288047087694594062),(182,1288047087694561294),(183,1288046537603203086),(185,14362001441),(188,842266599142613106),(191,10201727009),(192,563013182521401386),(193,9664208929),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,64986515114354248252702858),(211,1139547610358931637),(216,194621209362531),(218,11437526317883373985814),(220,1324087979945549830),(223,1121499123834757255),(227,824254950284402785),(229,1135026958233763870),(230,1035927981128999046),(234,9187496482082192269426),(235,55310570122401846132989978),(236,100617193595030),(237,2028466291749516082549440699817994),(239,9187460449436949430387),(242,8707921661414691922035),(243,1035946121862733938),(244,136905573990569),(249,1117019163707097185),(250,623988277804297955955711361172),(252,846779545893945483),(253,188022327492678),(254,124258908258418),(256,106114617548953),(257,125906565120114),(258,1053944578930204810),(259,990912328974811250),(264,931042139757982528364947710013),(265,123323420671525002857168928),(266,4612122918173140279328),(267,869290946692645017),(269,102816082493473),(270,12765628834200420835359),(271,1139547609687761010),(272,52174531574135881825911143057186021425),(273,76170960576705790703304764),(274,1558296054712582170),(275,427411269541433626037819477481425268195334),(276,1017931725836279922),(277,9298276008673821450354),(278,66525352960033),(281,104579020093090050704293962),(283,981886983751221391),(284,1139547610627408053),(286,128657491845263),(293,7932937721842857205875),(295,1135035763588563019),(298,1135035763588333610),(300,2028404386284037923462673126735878),(303,11289920813158069854226),(304,282270278373146871828672757766),(305,6936818032816308773004),(306,828762948898177171),(307,100617462112370),(309,126458670014677),(310,138553095594014),(311,102816619585650),(312,100617327632498),(313,1876160),(314,409860003831472142),(315,626472923923406661850783613042),(316,819754100241612915),(317,837768498751094899),(318,37887480728195765903539943364824760456),(320,59380809293866),(321,2072805),(322,136352327729185),(326,12953542801),(327,13208413755560050876503),(329,7969808679346279465096),(333,17044175241230),(339,53199119357153249942683783),(342,2535600812172505880590685340917794),(343,8117432186374928293921),(345,6457139632101057110047),(349,12550758539),(354,9187347839653445312657),(356,58035080966602086868066337),(363,990895282450432033),(364,69521278376613707965841523),(365,614054529363309102598229131288),(366,2434136759790973803798492227059736),(367,113648177664769181986226272),(368,6752323570481449058440),(370,76170960747855221330026544),(371,193520556802128),(372,1116998272918429726),(378,9187505471138766872729),(383,188022327394326),(384,968357486728060952),(385,53199193202680188764299399),(389,9150449853955188408377),(394,117570471193471488694116358),(396,1540278906820018198),(398,1504258906900848654),(408,125900591210521),(411,1630361895557636173),(412,1139539361538678898),(414,428),(415,1139547609688113266),(417,6979977264),(419,1540357528612429906),(421,1558295504352788506),(424,16711983257),(426,94905288935630121780789279),(434,120410953375858),(436,8043618185727237677083),(437,1441187618913452064),(438,1441187618913386528),(439,1441187618644951072),(440,12886147105),(441,104580717454782197068726298),(447,1026941125121343642),(450,2332724718724998253256490438705158),(452,76473708738656327737770163),(453,14020088512500852293692),(454,70726772624412777812230184),(457,118210990121095),(459,134155586650226),(460,1139547609620979900),(463,3984978658962830868494),(468,13577938674006167920670),(470,1058466323384852594),(474,134155586912370),(476,15089887047994768236578),(478,63228831555671),(482,128108541304966),(485,16643981344),(486,12953460909),(488,65289669010057027776749704),(490,247615514129579596624601300998),(496,12175328519691929477130),(501,111230510447945214617649232),(502,96718677800160054364004384),(505,13208413748962376736809),(507,1035933474257379361),(509,14020088512500852416604),(511,134154512908402),(517,6490985157319089344654892337651744),(518,183623811153990),(525,183623408467982),(526,126454038577185),(527,623996740100554288130782445682),(528,17594266599438),(530,10551929453568162258958),(533,1117027411990839411),(536,7932928698149049081992),(537,455612715245090992391564951686),(539,7084207325725359611937),(540,203417369329699),(542,1712272),(543,1657391190574424112),(551,869295894897623185),(552,837753100084658209),(553,12470512451469814947858),(554,282280554205729115229634494482),(555,125359158403281),(556,118211795902578),(558,120410819158130),(559,1135041810500321395),(561,118211661160562),(562,842271545871089778),(563,69521278381151396816289907),(564,563003285842821152),(566,981901281160478835),(567,134705409843314),(569,139104933027954),(574,7859263322892843270280),(575,68916704736807853248110728),(578,68727597752417),(580,139103523545288),(581,1139528917520162930),(583,68727597850680),(584,30790016974870),(585,432),(586,420),(589,1058472916428152946),(594,416),(600,188023401275474),(602,9335043359739870642208),(603,9335174024060434964594),(607,65288746528717261354746001),(608,206716307144808),(609,50583642456090),(610,424),(611,32438948806682),(612,174),(614,37782916774043986778521632),(619,120410617364555),(621,117269494288334069109948482),(622,1693419988130267192),(626,995413728706117746),(627,15052975560844552863820),(628,307039356319764441765379637314),(637,563013731606028348),(639,563009333223759931),(640,2028404388097574244853803695472671),(642,1558304301117038618),(643,1035927976699158551),(644,1504258906229702670),(645,202317388120144),(646,1753174),(648,103375628089504463476916294),(649,17594266632214),(650,183624683593798),(651,6510215200),(654,76472675608380615521681522),(655,194621209395299),(656,562985691509047338),(657,1711436585126035516),(658,15705358563),(659,170161124050871441018041038352705722384418),(660,1859759),(663,25233924197),(668,6936818045462168944774),(670,1017933924591100018),(671,96218610008097),(674,2312442299146564760276648040136722),(676,1612345298024849446),(677,517972787932479526),(684,2454431560583041301546289728946210),(685,1819518574713471015),(686,202317388120112),(687,1711436585663037500),(689,810745251450986526),(690,202317119488048),(692,1179729),(693,136355079848104),(699,235850210787342),(700,896344759403363214929823621216),(701,869297544567668850),(703,15906463915),(704,32989308665882),(705,563016480385097808),(712,1657393389329195085),(713,986406529451376754),(714,13355960682153648021546),(717,8121024568),(718,1117027412326383731),(719,2535600817008504419544371539927074),(720,138554371817644),(721,130307833036972),(725,109417084888105854285119562),(728,76171477238713925323776114),(729,1017928977057505394),(730,1017933926604423282),(731,117570471175457090184601610),(732,9298276030116244635762),(733,950359589014364275),(735,1139513522344247410),(736,8121122919),(738,47833453879327),(740,9335169523761758765171),(741,563016481593196636),(742,8043753311868605218931),(743,1139534964968824946),(744,3357699279667662995487),(745,413),(746,1053968764360220768),(747,58830046847058),(752,9150553451042148892697),(755,113652751979878864227467348),(756,20771621605574722358410737808524582946),(757,13724936101522781741108),(758,921139219441970303187357696050),(759,124259646742642),(760,8523377665534265466995),(761,990879888884989979),(762,563016481593065532),(763,986407080079966322),(765,309512515282083774287235506198),(767,8117553798412569755763),(768,986399381619105906),(770,1135043461982617780),(772,6936669410179979288716),(773,1017933926738862194),(774,1121520564580032626),(775,15503646784),(776,139102919475354),(777,1121520566325100658),(778,9187577553474769576146),(779,6863013050369096867955),(780,7084342435913606955041),(782,108211921663782136115421222),(785,52778705829910),(786,68726657777681),(787,6899902034917157068915),(789,134705007009907),(790,1693419988130259000),(791,1693488158186725432),(792,9298276030114432434290),(793,12886081569),(800,950361788171845811),(802,12482723872),(804,1139547610090455154),(805,794656),(806,8121016376),(807,1035928528602734689),(808,8412584594056007590023),(809,134152365400178),(810,8080367511959551344662),(812,14351864145614343323654),(813,76171477238698530483658866),(814,14499438098204019736582),(815,14647012050793696149510),(816,14315123789751604543522),(817,2312442301262406305528384630046738),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(822,9298276030114096889970),(823,3514655),(824,3547451),(825,199018853261347),(829,3383583),(832,1099002568590942322),(833,1116998272918749241),(834,68726658187306),(836,106115489980561),(837,68916852360312683276427378),(838,53332488618016),(839,130306826453197),(840,1139547609419415666),(842,139102919286962),(843,1026926830597505171),(844,19949416044135956002979846),(845,282280554095039643588122443794),(847,68726658039856),(848,117659959230487),(849,1135043460908097651),(850,52174511276858908223245567086349860904),(851,842274297670066290),(852,3547447),(853,1059731987518848873676346228762),(854,35738154827808),(855,3732416480631746550397719739105311),(856,3416379),(857,517972787932512298),(858,1418702609883955260),(860,1135043461982617789),(861,9135121246392914320891094153031535434934031302662),(862,80273610948638),(865,11744886880),(866,981902925864427635),(867,3547457),(868,32989308600346),(869,1884387),(870,3285347),(871,846779546565165170),(872,14942313105852063088706),(873,9150620968747843764280),(874,15052993570294320398402),(875,76473708729631534216478835),(876,544759209186050283942486155409),(879,851282596369686674),(880,517946946456313882),(881,10551929453568162258970),(882,3481935),(883,3514703),(884,3187027),(885,102815814008966),(887,8412584596255030968459),(888,986406529921523826),(889,1612355193965133894),(890,3514711),(892,1292583126337929242),(893,3514715),(894,124807120380038),(895,8412701704137785655410),(896,12282306727),(897,1116972981198831736),(899,307045703955139225257006088224),(901,794716),(902,11437373169657520209951),(903,106114214789273),(904,1053941280395296874),(908,1035948325248360595),(909,3449191),(910,120409476784306),(911,12953460905),(912,199027308847139),(913,3416427),(914,3481963),(915,563008783401017429),(916,235),(917,12618608894186114179094),(918,120960977576075),(921,1053963273782313099),(922,231),(923,106113609998393),(924,12987642854854053601312),(925,227),(926,3449203),(928,13355924648406880313355),(932,139101174431897),(933,50032745693198),(934,138554169466976),(936,409868250168680467),(937,188023401275414),(939,8412701700842472407194),(942,409860003831472150),(944,481941791085092944),(945,8338910223695174844530),(946,8117288053044910629003),(947,1139531665628430507),(948,1044962120431878259),(949,106114617548960),(951,842273747041992818),(952,792729752825872427),(955,6789226074074258546785),(956,8117288053045246189708),(960,954879131560116373),(962,616567890828341943905113424014),(963,70730241085215083955568755),(966,684627416971264024),(967,6936818044912748806259),(970,35737886392352),(971,1837523629186359362),(975,12953460881),(977,19647221536770239666315286),(981,68725987041312),(982,7505387883296789250697935456788507),(986,61484137663792735275636012979342237723),(994,1139547610090717298),(998,563016481593188412),(1002,837768498281513018),(1004,864771402066083904),(1005,1103481976277581939),(1008,981883686357368922),(1010,80273610948704),(1012,7822338331537795268742),(1014,517946396431958042),(1016,6912925718),(1017,5839044630),(1019,8412701688746569187496),(1021,1135006073687965820),(1024,1035945574924869696),(1026,58830449360938),(1027,13356005722548236771419),(1028,1017933926738837618),(1029,12765664862997775466522),(1031,63779392602162),(1033,1116998272919207993),(1034,869298093518168209),(1035,66526963794000),(1039,35738154893344),(1049,1053895095537590298),(1050,986407080079573106),(1059,8634062633022300176498),(1060,13872514559911175979064),(1064,11806479192865622130720),(1067,8412526042863006523531),(1070,6899915547366716153995),(1071,1540278906819698713),(1074,199027308986435),(1075,517973337956999210),(1076,118761685377159),(1077,8043744286519219970071),(1079,3408064),(1080,66498963705999737238945930),(1081,13208413755560050876454),(1082,517946396499173398),(1083,1288046537603203079),(1091,1932092074401251350),(1098,343),(1104,68727262249020),(1109,7969961801733610037384),(1117,477899263172476094639711199263),(1121,128655746220065),(1123,981890278393331745),(1124,196819561537571),(1127,2629919),(1128,136354877743200),(1129,106115422830746),(1130,10551947470165694996502),(1131,3449209),(1132,837722313356206107),(1133,1026940026482163865),(1135,136902151209129),(1136,1585320400517603359),(1137,206716307144807),(1141,139102919409851),(1143,68727262240828),(1144,1035907085978312785),(1145,6510313504),(1146,3481959),(1148,139102986346675),(1151,1026940026280878283),(1152,3547423),(1154,562985691509030944),(1156,10551947470165694996494),(1157,7969822201690503454856),(1160,119859653066785),(1161,968389381894381703),(1162,118211527385238),(1163,7969898747490334834833),(1166,88520954478656),(1167,247617025508246573941046968386),(1168,1121523864993988761),(1171,103912170848314),(1172,1026919683100868776),(1174,3514721),(1177,106114684551225),(1179,1292566082363932698),(1180,103912171110458),(1183,4612167954171158822938),(1184,9150620994039631102049),(1186,32040223802813787805122570),(1188,1121514516997619865),(1189,222849156487367542845105913871),(1190,3449175),(1196,1139516820342284448),(1198,1139536064883155144),(1200,3416445),(1204,534855084408654759800486330503),(1205,14315123807345938333762),(1211,824241204979908742),(1215,3416411),(1219,1135013219238289532),(1222,1504258906900848714),(1223,1612355193964904486),(1228,118211795427475),(1231,1135013218701246488),(1233,1121502421832769696),(1234,842274297670213779),(1235,1116994424628682904),(1240,3416435),(1241,9150639008432972570679),(1242,824250001340702771),(1244,309521584144417456451582492706),(1247,139104060407925),(1248,837732759052410931),(1249,1810529),(1252,9335079442422691348680),(1254,183624952004622),(1262,1711436585058926652),(1263,1026919682631098536),(1265,1035946125889290374),(1270,120410617782426),(1273,8634112159971199967296),(1281,869297544030929050),(1282,139104060407869),(1291,118211594494102),(1308,123615100291544634567647238),(1309,106115490054297),(1311,12765709902292852490266),(1313,193520556802080),(1314,11806479223652350337056),(1321,102816485294234),(1325,869287647553724561),(1327,120409141239978),(1339,1035946675981140168),(1344,120960977551507),(1345,1139544861848600780),(1346,8296213655892576140887563882840074),(1351,12953493657),(1369,517282369375258673271751436169384236122146),(1373,11806479192865622065184),(1389,8006855301971831169081),(1390,9335043388333549109393),(1392,106115422879904),(1395,125359158419656),(1400,1121521666105204940),(1403,1121521666105114777),(1405,139104060408001),(1409,30225285546889652440727562),(1412,98416425255046),(1425,29922832695026112912244742),(1431,20771215915288153484462613428554760226),(1432,8412584591307564245127),(1435,98967590600734),(1436,55012618834602977764950150),(1437,8412710711340798935190),(1439,824256600088977543),(1443,995415378779332754),(1445,1139544861848338604),(1446,1139544861848338603),(1455,968374537145409671),(1459,9334921798841600958624),(1463,788210208870621214),(1464,788223404620783751),(1465,1121530463070388391),(1466,120960977551499),(1467,129207382007947),(1469,139102919286954),(1478,4787193425973211725245750300639372),(1485,134704335896755),(1489,972895727415115923),(1492,1049465171511795922),(1493,1139516820946280621),(1496,106115557031966),(1498,1121502422503882782),(1501,106114214731921),(1510,224308023345251),(1511,1035946121862627411),(1512,1135033558256771143),(1519,96215388463134),(1521,1117021365884239977),(1524,1116991675178483832),(1526,1630361895557619754),(1527,30225396254380090508771338),(1528,968375087236792473),(1531,124806650757288),(1533,1026919682631073959),(1535,1585333595798052896),(1537,1121502422705234089),(1541,120960977551547),(1547,8080633258976679764108),(1554,11437499272096421175318),(1559,810742502202212376),(1560,846779546028318867),(1563,119853948862539),(1568,98967590600800),(1573,1035926881885814886),(1575,1630433370859986986),(1578,11437373169657520111647),(1581,7674566190327676362888),(1582,128651249950816),(1583,1121498024188764299),(1586,869298093920878737),(1591,126449676247070),(1593,122408351372412926619615298),(1595,2434178864865468816027776591470626),(1597,123315045737123898500644930),(1609,111829881506892948957519927),(1614,792729753094307879),(1621,869298093987930257),(1631,106115221528721),(1633,981890834323800154),(1639,12953428113),(1642,1026926830597505163),(1646,8117436690524714205329),(1652,120409476784298),(1653,869298643475431520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd443ce83310c95 0x14ac2cf848e8533 0x1fec41388610fce 0x229c0d481af035a) (w 0x80c14182990d46 0x223c139801f014a 0x6a621b87e4814b 0x6b646a81290df1)) (q (w 0x55a0d7c97f10dd 0xcf2025c04b00aa 0x6143b24203910e 0x3e00786bc830b) (w 0xad2139c1710095 0x1ae41ff4283857a 0x640a083570dbe 0x1bbc0a04299803e))) (q (q (w 0x23c0468405049a 0x4dc0268061197e 0x1682126c0a5026a 0x504208835706a6) (w 0x31742e58896859b 0x1364244810505ce 0x24b426485a7059a 0x15a421e833d0df6)) (q (w 0x1540308299014a 0x61c1268135026e 0x236c25384a30952 0x1c3c005424d814a) (w 0x61c0aa834f06a6 0x93405288db00c2 0x125c080810b0212 0x7c00180ef01ee)))) (q (q (q (w 0x42e0f1837c80c3 0x42a126c22f0991 0xc0778107030e 0x29466a410b803e) (w 0xb3623680188533 0x41c08582991475 0x41e00f800301de 0x41c08e805f014d)) (q (w 0x7c00180ef030e 0xdd202fc0a500c2 0x2a083c187079a 0x61c1ba81070e3e) (w 0x3bc02f80bd01fe 0x17e052801f0006 0xc07781870e1d 0x17e02f8299003e))) (q (q (w 0x4740ee81e30499 0xd4c14c8147014e 0x294029804d030e 0xbdc38f8374820f) (w 0x29c51d410b830e 0xc00f8b390482 0x41c08584c9014a 0x18402f804d00a6)) (q (w 0x17e00f800301de 0x23fa030c0a50735 0x29446d4107814a 0x51e052895c8217) (w 0x2a006c0a50019 0x294003400b814a 0x7760528af0800f 0x115a063c0a5018d))))) (q (q (q (q (w 0x29457341e3814a 0xb9e0528af68533 0x1d5a197c0a50911 0x2944944331814a) (w 0xe6e05289c886a3 0x9a1d1c0a51661 0x29459d4027814a 0xf0e05286fe877f)) (q (w 0x1721e6c0a513bd 0x2941bf405d814a 0xf3e052868a86ff 0x9f217ac0a505e9) (w 0x2943fb427d814a 0xffe0528bfa87bf 0x9da201c0a50ca1 0x29434b4277814a))) (q (q (w 0x10de0528856881f 0x29a21ec0a508fd 0x29405540a7814a 0xde41228116814b) (w 0x33aa055cbab06fa 0x1dac1be8379048a 0xde63b58c40822f 0x45e08b82f305f2)) (q (w 0x208c19c8b671381 0x123c3294445803e 0xa2407d84451132 0x225c00f82f1052a) (w 0xa261bc82bd022e 0x3ec12d8ae11071 0xa2417b81e1022e 0xe5a14ac01f1046)))) (q (q (q (w 0x235c12888910c5e 0x125407d85a90a52 0xaf414482f7052a 0x3ee08b8897003e) (w 0x225c118843f0d85 0x174c397874d06fa 0x2ae08b80fb0156 0x5c43cd80cb0841)) (q (w 0x1b400f88230156 0xd7c48e87bb0efa 0x2ae05581890156 0x207c356847518ed) (w 0x2ea07dc8ef02a6 0x2ee0c38201151e 0x8bc0d980c10549 0x30c418f8b6f04a2))) (q (q (w 0xddc15e8bb503ee 0xd0400f87af0492 0x50c10f81ca8183 0x7dc501878f0272) (w 0xddc1bd82f3176a 0x45e1a0821b003e 0x189459b814b0f91 0x1f0c08b82310482)) (q (w 0x10bc1a08c030b4e 0x2ec060876d0f76 0x2f7c1d440bb8f62 0x1eec2d385d30e5e) (w 0x45e0a781828183 0x6ac171802700ed 0x16b42d38864804f 0x1b943928543081a)))))) (q (q (q (q (q (w 0xe0424a84c50e36 0x218c40183870706 0x196a0a1c8030b52 0x6fc1e6414b8a52) (w 0x49c0b54027804e 0x13d431e418380de 0x6fc00341ab8902 0x6fc0a584c8837f)) (q (w 0x233c1b5414b8d4e 0xa0c06181bf82d2 0x1e340ca897702ea 0x1f6420f87631292) (w 0x4c408f86fd0d7a 0x9bc00f81350272 0xc9c1a283490296 0x2e20a5c6cf0b7e))) (q (q (w 0x24dc0b440b988b6 0x6564d184c882eb 0x6340c985490fd5 0x62e0c582c48397) (w 0xdb41b581d30d49 0x145a10dc6c70ce2 0x199210fc7f3082e 0x1c34155855b036e)) (q (w 0xefa141c14301b6 0x87c210428981c6 0xa5625d84b0843f 0x197a152c4630169) (w 0x50c00042c58286 0xc7e0a186648003 0x2a121bbc1430ccd 0x50c27443798286)))) (q (q (q (w 0xe0e0a186d08703 0x1b521c3c14312d5 0x50c32c43978286 0x10360a1865c877f) (w 0x247a20fc1431565 0x50c4dc442f8286 0x115e0a18a38888b 0x156222dc1430d31)) (q (w 0x50c639446b8286 0x11ee0a18c7a88ef 0x96223fc1430b6d 0x50c18a42598286) (w 0x4be0a1812e862b 0x252a130c14304c1 0x50c38344818286 0xab60a182ac8907))) (q (q (w 0x1402243c1430d75 0x50c3cb44898286 0x84e0a182128943 0x2cba255c1430a4d) (w 0x50c11344ad8286 0x50e0a184da844f 0x17a0a5c14b0edd 0xb345a3405f8012)) (q (w 0x20c4370881a859b 0x174c38288e0895f 0x12ee1b284d28967 0x16e2114c2290149) (w 0x1d426444bd8a4a 0x5f44c3885a80eb 0x5ec3c481770f4e 0x116a265c7c91132))))) (q (q (q (q (w 0xf645f6856f041a 0x7fe0ff84c8841b 0x11520e2c1c50991 0xc4222ac1d30412) (w 0x19a22dc36b136a 0x19e47184b10bb2 0xc421eec3dd0e81 0x144a26dc30f0082)) (q (w 0x1822274c5810542 0x1ec2275c437017a 0x216a277c83102fa 0x22a27ac7c902fa) (w 0x57a045c2c906b2 0x472164c06306b6 0xcf227bc2fd05ce 0x106a27cc3a70aee))) (q (q (w 0x20c227ec0710756 0x50a280c84b0252 0x103406f4143877e 0x242446a807101bf) (w 0x137c2e545038306 0x90c12086328a4f 0x39c01782928487 0x14ae12d81028a53)) (q (w 0x14d63d281770f8d 0x5dc29a80c10991 0x2ed2060c0a906ae 0x132229bc17f199e) (w 0x5fe0bf8537089e 0x96c37087370921 0x5dc0bf80c0889f 0x1e7c1ba40c182e2)))) (q (q (q (w 0x14de63284c882ff 0x1e4a29dc4410985 0x30405483410602 0x2a42d380aa8153) (w 0xdd465f8cea8153 0x2a605484c88183 0x67c180c0730991 0x2541fe83310d8a)) (q (w 0x129c0858065011a 0x296c054419f8066 0x24543f4433182e2 0x24c053840300ca) (w 0x43407f807b011a 0x1ee1ba8141017e 0x29e05b82c90019 0x8dc0ad805b00f1))) (q (q (w 0x50403d811110d2 0x31941ba82f1014e 0xd4c3fd40a786ae 0x29c265410d869e) (w 0x29e0b880a90662 0x21c4051804d00f5 0x1f84026c06302b6 0x1ee661837505e2)) (q (w 0xbc462083530099 0x29c03d84df0182 0x136419881710152 0x57c0888868809b) (w 0x1e203dc0630342 0x100c15e86d30b52 0x4cc1ba82fb00f6 0xffc1264079826e))))))) (q (q (q (q (q (q (w 0x1ee05482f1079a 0x1e403d82a70341 0x13641988133026e 0x2a40b88375009a) (w 0x12741d786d280f3 0x2dc07f840300c2 0x18c02d80bf0222 0x1e40ad8cdd00ca)) (q (w 0x2a41ba82bd05f6 0x2fa203cc4d902e2 0xdf415e82fb091e 0xd4c0868bf7014a) (w 0x13403c8357069e 0xcc4054801f02e2 0x1e60c584c8809b 0x58435489331849))) (q (q (w 0x2fa41c581030eb6 0x1f54052825b00f2 0xd4c5d8810d17ee 0x2a41938357069e) (w 0xcc40b8801f0042 0x1e60b88537009a 0x7f203dccab0151 0xbec5f4853b0a56)) (q (w 0x1f54094837d17ee 0x103c66186df021a 0xd5c1a783531762 0x13403c807b064e) (w 0x2a400f802102e2 0x1e7c0b88ae10662 0x1e605584c8809b 0x2a203dc25b101d)))) (q (q (q (w 0xc400340a3951e 0x10ca018c0e70806 0x3a053c1710a7e 0x13405480e300be) (w 0xbdc45d8bb080bf 0x29c05440c186a6 0x32053c05f009a 0x57c023800f0402)) (q (w 0x29c17b80c102b2 0x28c02680a902e2 0x11c1008030808f 0x132405180a902e2) (w 0x129c1e3849c808f 0xbdc05384c881ff 0x13405480ff006e 0x3041bd403780be))) (q (q (w 0x28c02f80370226 0x29e0b880a9009a 0x3104060c2430991 0xdc08982f7014e) (w 0x28c054817100be 0xde02384d90e16 0xdc05183a30991 0xdc018835306f6)) (q (w 0xc605481710146 0x3e003800b001d 0x22643c4817b0f91 0x11e1f2837e806f) (w 0x3c1a980c106e9 0xc405b80a302e2 0x1c3a02fc04d0152 0x17e02f80a902e2))))) (q (q (q (q (w 0x132203fc29900fd 0x17c17b800f0402 0x28c0548031016e 0x6643364031809a) (w 0x1024046404d8336 0x1d4047405f8126 0xec41e8407580ca 0x1940318061000e)) (q (w 0x18cc0b889688127 0x28e01883710062 0x24a053c03106e1 0x14a408d8115017e) (w 0x29c0738633005e 0x24e01881710146 0x20e2051c3f71121 0xbc03a40a989de))) (q (q (w 0xc40b8810b0c66 0x1d601883710126 0xdc2049c0310c65 0x24e0188093005e) (w 0x46c0f080c1000d 0xe4c030805f0a52 0x39c08a80bf10d2 0xc431983710126)) (q (w 0x91c26440c182e2 0x44c05e800701ff 0x40e319837102e2 0x40c14881e1000d) (w 0x5c4012805f0432 0x30408580e70126 0x96018863306e2 0x40e018891306e1)))) (q (q (q (w 0xd0c086c3671099 0x4462a984850c9a 0x12a414284230996 0xc403a83710182) (w 0x30dc1ec88c68227 0x15ac2a78519073e 0x17c0d280690046 0x2f42c3808706ba)) (q (w 0x4fc2d281571186 0xf24049842302e2 0x132c31984090952 0x18d408980a30006) (w 0x1403a81e3080e 0xdc4060810b004a 0x169446140238062 0x8c10387cd004b))) (q (q (w 0x18d426581130146 0x41c254828503c6 0x304251810b080e 0xc9c018807506e2) (w 0x174c3a384c08047 0xa140e1854f0aa2 0xc41b880c10952 0x28c1d9849f08de)) (q (w 0x10ac1ad80070b82 0x8c2ec82970d72 0x128c254828501ce 0x1e01883710182) (w 0x8e08887350145 0x30425482850846 0xdc41a684cb00ea 0x8ca003c031000e)))))) (q (q (q (q (q (w 0x230c1ec833d0df6 0xecc24f84410b4a 0x132c48881110146 0x39c211863b1816) (w 0x101c08384a9050a 0x5c40f180070946 0x30403a810b0812 0xc2a02fc03106e2)) (q (w 0x724220802100f6 0x15441d987690206 0x176c08884c10146 0x174c2658747091e) (w 0x21c4103859d0c7e 0x1c0af80bd00be 0xa140838409080e 0x78c25484a30216))) (q (q (w 0x1d421183710182 0x1e01881710006 0x230c0ad83270f99 0x5c402d8b77026e) (w 0x4cc268405f8c66 0x2dd40d4407588c2 0x1d6018800700ea 0x13aa03dc0590991)) (q (w 0x7b4024830f064e 0x124c33884c900b2 0x16c054817104b6 0xdc401a80070352) (w 0x23a024c0310c66 0x8407489150602 0xd402d81710092 0x139431983710532)))) (q (q (q (w 0x1c0d4813700ea 0x42c48b40498062 0x12407180b70532 0x18cc1b8807509e2) (w 0x184426540498062 0x226202cc4610266 0x10dc264407589ea 0x18401a808d0127)) (q (w 0x1441f280bd017e 0x6a4279805b04e6 0x1c0b8805900ea 0x124018863306e2) (w 0x56c05e808680b3 0x1a7a060c05b030a 0x23c04684230462 0x305c4618061006a))) (q (q (w 0x16c1f4805107ca 0xc4319837102e2 0xa6401a843c8207 0xa2c0fa410789e2) (w 0x118405a810702b2 0x5c408181a9016e 0xc43198371000e 0x4cc0d440b58c3e)) (q (w 0x12402c80b5026e 0x182024c0070062 0xd8c43a4059942e 0x1de423640b58dc2) (w 0x40e1ca84050812 0x41e1ad83590015 0x124488842300d5 0xc40128031073a))))) (q (q (q (q (w 0x4461e08007076e 0x11b2089c06b0049 0x230a081c1030162 0x8c03a406b80d6) (w 0xc41b884a9050a 0xb1c4df803c8047 0x23441b38342822b 0x1c05181f30c9a)) (q (w 0xc41b884a9050a 0xbac0e082b88267 0x84099863b020e 0x118c0d48023022a) (w 0x1c0b8849f0206 0x78c25482850846 0xdc408584070946 0x8c430c40238062))) (q (q (w 0xb1c19382370192 0x404010814102ae 0x8c08480e901c6 0xa14088804902e2) (w 0x42c20481e30952 0x1262011c03106e2 0x17cc05a410388b2 0x127424c80c308f2)) (q (w 0x40e05f810302e2 0x14c06482310499 0x5040ab8327046e 0x24c180808c822b) (w 0x5c408a80bd01fa 0x6cc319805b06e2 0x30c14282c70552 0x45624986a90042)))) (q (q (q (w 0x10dc0448c5f1215 0xf6401281cc8113 0x47c029834b045e 0x23401980fd02ae) (w 0xdc40b880730112 0x454264863300b6 0x4ac488833d0df6 0x127400381a906e2)) (q (w 0x8c24c82cd0882 0x40c02481110062 0x18cc00381a900b6 0x8c09580210152) (w 0x9601883710222 0x8c01280e30939 0x8e01883710222 0x1842028ba302ad))) (q (q (w 0x5c44558917010a 0x12ba012c0b701c6 0x126c03540538c1e 0x1c1ce83b700a6) (w 0x12428089110846 0x55c25380230f66 0x10240f1815f064e 0xdc405b81710216)) (q (w 0x55c058849f0062 0x9408581e30812 0xdc40b880e3016e 0x1862012c0310c66) (w 0x2f408782370126 0xdc40b8814105ae 0xdca029c63300b6 0x962035c5a5035e)))))))) (q (q (q (q (q (q (q (w 0xa84337820910ee 0x1604364834303a6 0x154c3268021067a 0x21614280a303e6) (w 0x1a403a808b0c31 0x1c2c14d84df0992 0x127c06181090202 0xc9c042806b0882)) (q (w 0x2444054842300a6 0x124280884f109a 0x16c01c80230f66 0x18cc00380250352) (w 0xc41b884a903c6 0xedc0898910804b 0x108c2538025073a 0xc4003804906e2))) (q (q (w 0x1bec3948372804b 0x1ecc0248501067a 0x126422080310046 0x10ea011c111004a) (w 0x8e0118391072a 0x9615e8bf10d05 0x149c2af832d1099 0x9426e40398bb6)) (q (w 0x95c183846b09f6 0x59c2e1844704a2 0x146c2c6858f0b2a 0x26c439188c30e42) (w 0xc414285db10de 0xa143aa80390e52 0x28c2e9874700ea 0xc405480491222)))) (q (q (q (w 0x19a41cb4025814e 0xfcc2e185df0bba 0xe84095802104b6 0x16242c586f3073a) (w 0x1c6c2a988c90a36 0xf642b78531092a 0x1ca446140398a36 0x1c8c14289110072)) (q (w 0x2a4051886f1362 0xe602480a70062 0x8f41f884370121 0x13245c6841106b2) (w 0x146c1ec856f0b0a 0x19448881711186 0x165c2e440538c66 0x129c085832f00a6))) (q (q (w 0x1c8c01280390946 0x12401880a310de 0x79a012c0a70046 0x43421f403981c6) (w 0x165c03a84850c9a 0x1cbc1f384110b0a 0x322029c2850ba6 0x193c36c82e90462)) (q (w 0x1ecc3dd8327023e 0xf6410e82330696 0x5c408580531186 0x28c19e86fb000e) (w 0xc4319805b050a 0x2c56e80c080a7 0x23c14981e1046e 0xedc1e3811b012a))))) (q (q (q (q (w 0x278c2208053093a 0x2a400c802302e2 0x6a402d80491222 0x9400380a70072) (w 0x252029c0310c66 0x16c05e80fd0126 0x234420a850a80d7 0x104426f829b0b0a)) (q (w 0xd2c261806104da 0x1bec488844108b2 0x1d42e9872f067a 0x42453b40858062) (w 0xcc01a8107010a 0x12c08f8237011e 0x30c035815702be 0x18cc0d4805b00a6))) (q (q (w 0xc4011800702e2 0x9401c80490032 0x21d40104025814e 0x186c06180e9057a) (w 0x173421e83c505b2 0x314135838f006a 0x12a431980070032 0x12e018817106e2)) (q (w 0xaf40ef8ba91241 0x30c074802110ea 0x14e254800705b2 0x26644f1891708cd) (w 0x1c02980e3016e 0xc41b884a90c66 0x12401280310152 0x21c11b809080a7)))) (q (q (q (w 0x21602d8141030a 0x302035c17100d5 0xf1c04a808f046e 0x214035849d076e) (w 0x7401c81a900b6 0x1c0258053067e 0x12a405486330092 0xc40b8802306e2)) (q (w 0x316a00ec735004a 0x6a401a86f100a2 0x164c4f682890532 0x5c409c83650976) (w 0xc43198371000e 0x2dc1524023803a 0x1c0d484650262 0x960188371003a))) (q (q (w 0x18cc012813500f5 0x55201ac031003a 0x9201cc0bd068a 0x23a024c01d0576) (w 0x56a022c033008a 0x11400583490032 0xe4024803500a2 0x9409a805b0e52)) (q (w 0xdc400e81710046 0x7e2011c0310c66 0xd2413181a9026a 0x74003817100c6) (w 0x96018863306e2 0x67a01ac3230039 0x18cc0b880e903b2 0x116011803106e2)))))) (q (q (q (q (q (w 0x149c2478adb1099 0x11c0f289110b0a 0xa1402287cd1186 0x8c25384a90216) (w 0x9400581350012 0xd3403a832706e2 0x2282022c031003a 0x1f3446181e50b0a)) (q (w 0x7a414240478bb6 0x940058023008e 0x3a425f40478062 0xe5422f80468093) (w 0x11e018802300ea 0x18ac22f80bf055d 0x1322025c34d06e2 0xcc0b8811d10ba))) (q (q (w 0xb7a028c63306e2 0x17d448885f109be 0x8c30385db00be 0xbf401d40538062) (w 0x174c3a38053050a 0x14405f815100c2 0x12413c80470096 0xc9c1a68075008a)) (q (w 0x240118633006a 0xdc409a80390016 0x940b8801d0062 0x9f2004c01d0576) (w 0x34019843103c2 0x38c05b803902ae 0x5c400481a90262 0x18cc1b8801d000e)))) (q (q (q (w 0x2e2004c0250062 0xcc030800d04d2 0x4c407180b7122e 0x1940d4810b087a) (w 0x18cc012800900b6 0x1c018817106e2 0x189c2644007803a 0x2e0a784c88013)) (q (w 0x674287820f0a45 0x11141c1850b0aba 0x142a00ec5e50b22 0x7421a88170c42) (w 0x1d1c16582c10982 0x174c2cd89610e5e 0x2eec388401d894a 0x8e4618353069e))) (q (q (w 0x18c38882f102fd 0x230c011881502e2 0x2f44e1815e804b 0x20540b88cbf0e22) (w 0x9601288c30046 0x941788ccf0e21 0x8e4618023102a 0x8c3d081770f85)) (q (w 0x1e0c0bd87c28047 0x1b741f040238046 0x8c3254025858a 0xd603884568063) (w 0x201201cc3650b61 0xaaa01dc0410086 0x7dc264404184b6 0x11e15e881e808b))))) (q (q (q (q (w 0x462024c535112d 0x12e1ea8377179a 0x2242028c45d0c25 0x1ee2029c7f1043e) (w 0x17e3db87c1077a 0x10a428886e9070d 0x2534372851509c6 0x125426288f30a2e)) (q (w 0xc6018889280c7 0x882032c8d910f9 0x36c020406b86c2 0x1ee21a85168083) (w 0x1afc482806b10a1 0x1ae25286b10ba6 0x20b2006c00d001d 0x3e41488250906))) (q (q (w 0x224c042c32d01f5 0x1f8c44680879132 0x762a9801c8113 0x22d4045c42d0ec1) (w 0x12aa046c8891162 0x14bc452408f8bd2 0x1a3420a82248123 0x28fc20a8582812b)) (q (w 0x2c63d58822814f 0xb6c16786690425 0x2e6017847c816f 0x195205ec0d702d9) (w 0x144a05fc513023e 0xdda01ac421006a 0xd601a80d701a2 0x202a060c83310f9)))) (q (q (q (w 0x1322062c87d186e 0x13cc26a40c98ee2 0x11043d640d1823e 0x40608f87b481fb) (w 0x1982081cc9d0991 0x426094831510fe 0x43638c824b0fc9 0xf4c101816509f1)) (q (w 0x13cc30884d50882 0xe1a087c3a7023e 0xcdc3a883bf088e 0x30dc1ee821d0742) (w 0x21f419e86fb0182 0x6c44687e31126 0x225c44886f310e6 0x175403288931072))) (q (q (w 0x1c8c24a871b0c96 0x30639a872910de 0x15d4088c2310ee1 0x105c20c84c90aca) (w 0x44e03485d30e5e 0x21cc468816b0366 0x225c44881010de6 0x192c2ea88931072)) (q (w 0x1c6c39e87230182 0xcf424a886f0cde 0x1702060c7350e52 0x225c44888990bb6) (w 0x30606087350c96 0x4560f7858f0ae1 0xc7a07ac0f508f5 0x5ac4028013007e))))))) (q (q (q (q (q (q (w 0x97418483070a26 0x19a40ce87430bda 0xcf433783290656 0xdaa01fc4950e7a) (w 0x135428040818102 0x13cc30880fd023e 0x1cf4418811f0a02 0x3f64378723092a)) (q (w 0x120a08cc64b1099 0x30441f88431076 0x84431c411d8e6a 0x20e2095c3270c76) (w 0x21fc241411d823a 0x19409488891106 0x4760608735023a 0xcf437383d31319))) (q (q (w 0x13cc25d850d112e 0x47c45888bd01a2 0x208c06d87a281a3 0xd9430841318d06) (w 0x13243bb800e8267 0xe0423a803d057a 0x134c22081fb0776 0x13641fc80c301b6)) (q (w 0x145c52180910caa 0x1c1425c81330a1a 0xcf437a85d30e8e 0x30408e811f01a2) (w 0x43c448400f8e6a 0x3041b2850d0e6a 0x474007811f0c22 0x22a424188b2801f)))) (q (q (q (w 0x13e40b287f0807b 0xf601e88988267 0x1cd408e80d1001e 0x3b4327400f8182) (w 0x121a08ec3c301a3 0x1224037823b046a 0x4fe13a80d7026b 0x1d4422085e101bd)) (q (w 0x1e5408884c68283 0x71c5af82bd04a2 0x872088c64f0eee 0x21f43f183d90282) (w 0xcf437d848d1126 0x173c009806f0186 0x5ac03481110a4a 0x144c061833d0cde))) (q (q (w 0x1cd4060829d0992 0x3c32283cb0e52 0x136415e84b48223 0x174c3828a430eee) (w 0x53e03388908283 0x6e44c741558a4a 0x55e31683a705a6 0x1ca4264814102a9)) (q (w 0x144c3a386f50186 0x44428685d3067a 0x3c1e580c10e6a 0x1cbc09588908223) (w 0x174c35f81490e8e 0x208a095c0191046 0x19bc095850d0dc6 0x1cd4088864b067a))))) (q (q (q (q (w 0x44600783cb0182 0x4ae22983770dd9 0x93c10e875108e2 0x1bc2d388b7020a) (w 0x9d400987f90992 0x144c19e86fb1116 0x3040078645091a 0x17ac28241058222)) (q (w 0x116c28f81570652 0x6cc38a87430d26 0x263c3798377081a 0x222c3fc8bd100de) (w 0x1434069829d1166 0x9d400980c1020a 0x1d1c35f86451116 0x1c6c19e86fb0ba6))) (q (q (w 0x30c2498671092a 0xf2c39a81110a26 0x22a409a4105801e 0x20bc44582750ff2) (w 0x9d42898013020a 0x191400781111116 0x13240a08838820b 0x211428980c31086)) (q (w 0x28142c04111801e 0xfbc404868f04a2 0x1540a387290a4a 0xf0c1b28a170736) (w 0x132202ac5130186 0x14941e5814f0282 0x1bd42e987470e52 0x154286833d0186)))) (q (q (q (w 0xf445e40558a26 0x30439a811100aa 0x149201ec105001e 0x294103805907c6) (w 0x1e94279848b06ca 0x20b406d80cb0a1a 0x6ac02c40558186 0xe6c19383e30afa)) (q (w 0x20d450b81490a4a 0x1661b28029014a 0x141c41284831045 0x15402c850d0dc6) (w 0x174c35f80c1020a 0x144c19e866f0186 0x1560078735007a 0x285c292807f0215))) (q (q (w 0x1e9c1b280a5106a 0x20bc06d80cb0a1a 0xf428980c300aa 0x41400780c10e6a) (w 0x20b4274881e801f 0x2aec04c8454807b 0x1afc1aa831310a2 0xcb433e867b0d62)) (q (w 0x441bb40558252 0x207a008c64f0426 0x6dc130405983ae 0x1b8c62a870d024e) (w 0x20fc41b88190616 0x2c0a03fc0c10e6a 0x10fc14082350476 0x210441f883b0b0e)))))) (q (q (q (q (q (w 0x174c35f8a450e5e 0x41641b81271086 0x1d441a584e10255 0x1bec03783d90a0a) (w 0xcf4337816b0026 0x20dc42081050a26 0x1ca400787350fa6 0x1322082c48d0182)) (q (w 0x1e6407480650eee 0x222440f82bd05aa 0xcb402c832d0252 0x1282088c00f020a) (w 0x13e4038814186ee 0x20ec3b083d90e4e 0x20dc09181270fa6 0x60c39381408247))) (q (q (w 0x3643e9883b0ec2 0x2104091851301a6 0x19bc286883f106e 0x8d40844123867a) (w 0x24140e987f101b2 0x214452287df1106 0x222409485d30d7e 0x48c19680590252)) (q (w 0x3c39a81110a1a 0x4a420541098e52 0x140c410411186d2 0x160427481910132) (w 0x204c07c81110a26 0x1234082832d10a2 0x174c35f833d0cde 0x1fa082c109001e)))) (q (q (q (w 0x208203fc843148a 0x1fc08886e30162 0x19bc33581050a1a 0x174c19e84950d7e) (w 0x20e203fc00f0212 0x4ba058c843023a 0x1fc4021809701b2 0x1434082c4b90266)) (q (w 0x30403f811f0162 0x2c639a883f0fa6 0x127c1db86cb0b61 0x4461b28109942e) (w 0x1f4c41d806f0021 0x44428680d31072 0x2c4289816b0186 0x174c19e87050cde))) (q (q (w 0x1fc060800f0c3e 0x92058c7351086 0x142420d83f50086 0x13b41f484bc804b) (w 0xb5440f41118e06 0x3b4088811d0f36 0xf0c2c984bb01d2 0x3a608f8365079e)) (q (w 0xe9c0b280d90049 0x1fd419e86e700a6 0x48425c856d1162 0xcf437a84b0804b) (w 0x16d42dc84411162 0x143408f80250a4a 0x9630f832d01d2 0x13240ce87771119))))) (q (q (q (q (w 0x1a7412f85210412 0x30c06c8001063e 0x74c14e81cb00a6 0xaf424a871b120a) (w 0x494196881f05a2 0x3a4012850d0242 0x157a012c32d0c3e 0x92074c5330a62)) (q (w 0x2c403f80c10e6a 0x82405b4025801e 0xc4455d827f03a6 0x19ec35886bf0e0a) (w 0x5a40df81750cfa 0x2de3fa88a5065a 0x187c05b80c30211 0x2de44b8365053a))) (q (q (w 0x42610480e90d35 0x74c3aa82d10132 0x207c28985810d92 0xa7405b89050ba6) (w 0x9fc08440b7865a 0x1b240e9875501a6 0x174c40f85130b02 0x9405b850d120a)) (q (w 0x1cd414e80b1065a 0x9603f800f0182 0x1244210809d0901 0x30c40c87d30163) (w 0x30403f84b90786 0x2de08f80250616 0xcd404e81b50cc5 0x125440f84910cd6)))) (q (q (q (w 0x3c05b850d01b6 0x210c3e9883b0182 0xc2c40c8735107e 0x2de289809d804a) (w 0x42c1f184f1040d 0x30c06588350f26 0x1cd40528525016e 0x9440c807f0182)) (q (w 0x143406d8512816f 0x9440c809d016e 0x39c0718702813b 0x149408f83ad0786) (w 0xa405283ed09d2 0x174c35f832d103e 0x2de06d87f08053 0xa428688b1105a))) (q (q (w 0x274196881f1026 0x1fc39a800f004a 0xeec0fd40cb8182 0x134c1bc844108f6) (w 0x145c32a84d902ca 0xfb43e781311486 0x1afc08f81250196 0xcf437a866f0e0a)) (q (w 0x14342e9875501d2 0xcb440f88130052 0x3c03f8025013a 0x1512014c7350182) (w 0x1b2428982d10132 0xa401e84e90b02 0x207c0e9875501d2 0x27419689050ba6))))))))) (q (q (q (q (q (q (q (q (w 0x3e060800f004a 0x9d419e86fb0129 0x2ffc04d8142804b 0x1f5c1b9802500de) (w 0x1d7413a8013109e 0x1bec2e987051096 0x20c42808859067a 0x3c426800f0e52)) (q (w 0x4401a881a8027 0x1432008c85b0426 0x184425d84410962 0x494090801109e6) (w 0x20c442787d7023e 0x1bd42e9870510a6 0x213c2414011867a 0xe428640298c3e))) (q (q (w 0xddc40d80d31282 0xa442d8213006a 0x144c0b5807100de 0x20c442787d70022) (w 0x304009885310b2 0x19bc2e987050a4a 0x1cd40078729067a 0x28a007c00f109a)) (q (w 0x1c0b98735077a 0x460078911001e 0x13e4009c1630fe1 0xa54014c00702e6) (w 0x5cc19e86f50073 0x110c2f3403d800e 0x1cfc2e987470986 0xcf437a80390d9a)))) (q (q (q (w 0xa201cc00702e6 0x8b420f402987b2 0x147c01c832d007a 0xe9c2a986f30052) (w 0x1f8c488800702e6 0x1d5435f817d111a 0xe624a871b0ba6 0x19343108367087d)) (q (w 0x4401c407f91c6 0xa1441c87350146 0x46007817d00ca 0x58c06c804b0a11) (w 0x72c01487f107b6 0x125438d833d0dce 0x130c00381730896 0xa619e86fb044a))) (q (q (w 0x1cbc116807f0559 0x5ca01cc5d30e8e 0x1d2025c007021e 0xa14051804b0072) (w 0x12e0be888d0fc6 0xe142de842701e5 0x5bc43b831900de 0x1d1c397800702e6)) (q (w 0xcf437a866f0ba6 0x2e40d4407f845a 0xf4c2ff8a81099e 0x1fc061816309f2) (w 0xdc40b885d516ee 0x13cc44687e30c66 0x1c6c379855302fa 0x5cc05183a7092a))))) (q (q (q (q (w 0x1bcc28c8067000e 0x174c3a38173074e 0x125438d833d0dea 0x12c14280a3000e) (w 0x3c0be87351072 0x4600780750022 0x22343f180390145 0x20e4142801102fa)) (q (w 0x46007873502fa 0x1fc437381630639 0x5cc4268853067a 0x4439a8039800e) (w 0x8ec1b7400f801e 0x1c405e40118586 0x185c5e7850c8097 0x1fe07581e680cf))) (q (q (w 0xbb40dd84970571 0x25619f82770f8a 0x87204cc42d0965 0x30c26480c500ce) (w 0x20e419e86230df6 0x19e449806510fa 0x1abc1aa823b0141 0x19f415e81ef0d62)) (q (w 0x23542fd8175035a 0x4aa04ec32d053a 0x1bec038821d0136 0x15435589090306) (w 0x24fc270809d0186 0xa7404a8899065a 0x64246888d0fc6 0x660ea8c3710fa)))) (q (q (q (w 0x1d842e8806f03b5 0x6428683a709f2 0x224c61b80670992 0x21f403287290a4a) (w 0x20e444887e3111a 0x6639a800f0132 0x21f4411813f0eb9 0x192c41c87e3111a)) (q (w 0x6ec11740198032 0x13540ae8057020e 0x1563c0813700b6 0x9441848047056d) (w 0x30c4f184410b8e 0xcf4337842102d6 0xc42023c4950e7a 0x9442ec811f0d6a))) (q (q (w 0x15e0fe83b509a6 0xd9423980c70c29 0xe64279805480b7 0x2524061832713c6) (w 0x9ec21b862300b2 0x125439e81a70202 0x1df403488930e32 0x169c2ea804700da)) (q (w 0x1c8c264824b021a 0x1cd441c801910de 0x1e1202ac64b001e 0x8c415e81ed0bb2) (w 0x241442881810abe 0x15444c874d065a 0x224c2ea804700d2 0x1afc264824b0b4e)))))) (q (q (q (q (q (w 0x224441c85d30eaa 0x11e007864b0e6a 0x1642a18557007d 0x169c08788930baa) (w 0x125438d86070c3e 0x224444684c9074e 0x1554217403f8fc6 0x27742a183d7015e)) (q (w 0x169c44985d50b56 0x132401f8899065a 0x1c8c023850d074e 0x1d5424a886f0e36) (w 0x12e439a88910ba6 0x223441c800f0032 0x1cc3b8403f8c96 0x86c0768b090562))) (q (q (w 0x8fc11a802b0efa 0x13343ad82bd0462 0x176426c855f0102 0x1d34340880900ae) (w 0x223414e85a70a4a 0x16c44c832d06ca 0xae39a84c91072 0xae425b85a7010d)) (q (w 0x334264879b05de 0xac28687f10186 0x223401f87351122 0x181c32588390fc6) (w 0x144a015c019001e 0x1ac45b403f8162 0x115c0b54047913e 0xcf4337804b026a)))) (q (q (q (w 0x2a0c347863480ab 0x170c2e385d90882 0x1fbc34287f880af 0x2fa02cc18f0326) (w 0x20c006405b81b6 0xdf412282490482 0x19615e800d82e2 0xaf4033c00d0991)) (q (w 0x8e011889280d7 0x1352036c4f315f5 0x1ce279806d189e 0x203c3248201134d) (w 0x17645cd85a307d6 0x135431c840111e2 0x1b418684410d12 0x1cc308835709e6))) (q (q (w 0x174c3978525003e 0x47c39a84a50e46 0x61c10b8c4a80db 0xcea039ca8f0402) (w 0x170c23f82870d6e 0x146c105818f03e2 0x1cf4370825b0fda 0x2aa040c513092a)) (q (w 0x1072041c4c90c96 0x20c264807380e6 0x150434240878e6a 0x1943868c55061a) (w 0x7c003802102e6 0x840b980db05fe 0x1254335833d0dea 0xda032c01f000e))))) (q (q (q (q (w 0xc40328177133e 0x21c04184c90156 0x1cd40368882806f 0xc401b87530252) (w 0x5cc06d84c90156 0x1c19e86f50042 0x113a01bc01f0106 0xacc617406581b6)) (q (w 0xd7c17d82f905e6 0x944318806d801a 0x5cc00682bd0e1a 0x5dc00f8021000e) (w 0x2ac24a866b0a4a 0x7c010803700ca 0x20c0b8800702e6 0x2fa2043c7350992))) (q (q (w 0xaf43268049042e 0xce44ac800d00da 0xdc0398065010e 0x1c0b9802102ee) (w 0x1324055808302e2 0x263a006c735003e 0x35c0db8421002e 0x3200bc4950e36)) (q (w 0x1914006c4c90b4e 0xaf43a48844806f 0x62c421864d003a 0x5ec22887750992) (w 0x20fc3e9883b006e 0x3441c801f1032 0x10c4e6400d8e6a 0x1a3201bc06f02d6)))) (q (q (q (w 0x20a021c42d04da 0x6c440240498e52 0x11dc20983a70e26 0x2ffc28b8a4300c6) (w 0x2082031c33d125a 0x23c428b406588d2 0x192432087c480df 0x110426b880480e7)) (q (w 0x20e24a873d0b8e 0x1322043c1bd0991 0x2cfc264409596e2 0x26e5af84c88133) (w 0x132204ec5390991 0x2dbc26440a18346 0x2be18184c88157 0x1322058c5630991))) (q (q (w 0x8ac26440b38166 0x2f60e384c88173 0x132205dc0bb0991 0x1b426440bf822e) (w 0x306003817280db 0x19a035c06b0c99 0x31bc067878b05f6 0x12403587c080cf)) (q (w 0x19a035c00d0f8e 0x1240608495129a 0x1ebc39a806b001a 0x166a006c00d003e) (w 0x14b42e14049858e 0x10c3dd40678a66 0x11a442540438032 0x1eca035c85b085a))))))) (q (q (q (q (q (q (w 0x92062c0c1016e 0x212c280885b09be 0x96006884d0f66 0x31e3e480b71165) (w 0x37409680010cf1 0x12442c084db01aa 0x1912000c4930ce2 0x2132065c00d0152)) (q (w 0xdc01a406b80d6 0xcf437384931202 0xde00680a8806b 0x202066c64b0f75) (w 0x214c42a89f301fa 0x20630f8729001a 0x192c27985d500ad 0x32c12d84950e7a))) (q (q (w 0x3d452140cf8e52 0x1ecc42a8587006a 0x1f5c429884d10b6 0xd62e9872f0e0a) (w 0x171c1eb847109cd 0x17542d584ff00aa 0x192c3f1874d1132 0x19c25c84a50e46)) (q (w 0x1ca424a873d04b6 0x19c0678035019a 0x32c24a873d04b6 0xd4023800d0e52) (w 0x32c12d8067019e 0x1ca424a873d001a 0x33400c8080808f 0x9202ac0cb001a)))) (q (q (q (w 0x11c06580550086 0x49405a4025801a 0x6340e8828305ba 0x1aa406d80410e1a) (w 0x96c03380c10926 0x2020c4950e7a 0x1ea419684ab06ce 0x4542f180410f66)) (q (w 0x324c25287230bb6 0x171c22680670b86 0x96c24a873d0a36 0x13cc02b40418182) (w 0x324c488804100ea 0xdc428d825b01f2 0x30446180a3006e 0x125439e800d004a))) (q (q (w 0xccc5f740258e52 0x212c40388548083 0x92021c85310b6 0x3c3d840258e6a) (w 0xa2c11c4047801a 0x1ca414e864900e6 0x11c02ac73b004a 0x23cc03d84ac80af)) (q (w 0x20e4023860701f6 0x34418883b0fa6 0x1afc0088841004a 0x3441887290ba6) (w 0xde01b8057108a 0x1f043e385530091 0x11e006800f0f66 0x1f0414282e90c99))))) (q (q (q (q (w 0x11e39a80468093 0xd401b405580aa 0x343948055109e 0x20042e240358e6a) (w 0x3401a80070182 0xd639a800d0f66 0x6405280c70029 0x154012829d001a)) (q (w 0x663948525006a 0x22b40db83a50a8d 0x2514113838d0b5e 0x8d42f4808509c6) (w 0x124c3388059042a 0x3a448284950e36 0xb0c15f8755065a 0x15e2e986bf10a2))) (q (q (w 0xcb442884e9024a 0x181c01b80250032 0x174c35f8035008e 0x1f2200cc72900aa) (w 0x187200cc01900aa 0x16bc38a88ad053e 0x17a41dc808509b6 0x124c338805900ae)) (q (w 0x3a448284950e36 0x214415f8755065a 0x9400c85d30d7e 0x181c3948055006e) (w 0x22439a8035008e 0x1ca402a8037004a 0x6601a80470c0e 0xd9c2f482530001)))) (q (q (q (w 0x54c28784df0d3e 0x3a40be80590b0e 0x3042e98755065a 0x1eea000c02300ea) (w 0x23c15f82530e1a 0x1f8c446874d1132 0x8c24986a90002 0x181c01a80190182)) (q (w 0x1ca40068055008e 0x514000c037004a 0x9600681188033 0x34012802b0199) (w 0x19441740198032 0x1ca4102824c804b 0x2ac05880bd015e 0xbc17080050006))) (q (q (w 0x5c4000802101ca 0x1eec1b8863303e6 0x1f1c00c80010042 0x3e39a800d001e) (w 0x1ecc42680130639 0x3405184c50dca 0x30c3f840138182 0x230c2a581b30572)) (q (w 0xe9c1b882ef0e52 0x3c060800d0146 0xae00080190042 0xbe07281c50571) (w 0x1a4425b805d0571 0x6401082ef013e 0x24c06440358002 0xad412882670a42)))))) (q (q (q (q (q (w 0x23bc2ec8b730602 0xc0401a8075065a 0xbbc01780a90352 0x8439488c306e2) (w 0xd600680190002 0xd40708271056d 0xdc417780130056 0x400c8021001a)) (q (w 0x343194001801e 0x1cd4000400d8032 0x1bd43954001801a 0xc14000400d867a) (w 0x4e3ed8b4a801f 0x1a5427988f90dad 0xe2200cc001069a 0x1a5427986110afe))) (q (q (w 0x409c834d11d6 0x11439480188057 0x2dec00040198002 0x302a00cc019006b) (w 0x172c2b984d907a6 0x146c45888b30b0e 0x4e438e82510106 0xde00084c50e4a)) (q (w 0x11e45881811179 0x22dc5f189b31091 0x174c3a3882b116a 0x7b401b803080ab) (w 0xfc1518082806f 0x22cc163851b10e6 0x12e441787c910b6 0xfe00784c511ea)))) (q (q (q (w 0x214c44d80110959 0x6041fd87cd1052 0x1d5435f807b007e 0x13c22084390ba6) (w 0x11c24a873d0272 0x219a01fc00100aa 0x28a02bc8910e9a 0xfc02cc0c1051e)) (q (w 0xdc02a804700ae 0x131447a81ed0576 0x33a400040378002 0x1ca400c8037007f) (w 0x88c0a4882e808f 0xc9c52f405d8f9a 0xdc2e986bf00ba 0x23d402c800100aa))) (q (q (w 0x2ca02cc055098a 0x401b80590272 0x663948019008e 0x944037851b0105) (w 0x409c871d051a 0x11e0bb806c806f 0x7b403c80370061 0x2ec3948079008e)) (q (w 0x13a00cc00f0032 0x294c19280090b76 0x6401f40098002 0xc602b88928033) (w 0x201bc2690001 0x1194000405783fe 0x19609d800080b3 0x2033c1390001))))) (q (q (q (q (w 0xd04000406d8636 0x1ce191800080df 0x203dc3210001 0xc940004081869a) (w 0x2261378000810b 0x2022c0450001 0xc5c000408f8576 0x27e1a480008127)) (q (w 0x249a052c00f1271 0x269400040a9801e 0x2be2d980008157 0x2058c6010001) (w 0x5e400040b58a3a 0x30e3068000817b 0x204ec09d0001 0x234c00040c787be))) (q (q (w 0x32e34a80008193 0x203bc0770001 0x15ec000400b8016 0x2b60568000819b) (w 0x2016c02d0001 0x2e400040b38166 0x33e37580008173 0x205dc00f0175)) (q (w 0x9c00040bf817e 0x34e0a58000804f 0x832000c8eb0001 0x3c08240d5801e) (w 0x3e007804081af 0x20400084f30ecd 0x10432580308083 0x1d2020c1ed0e52)))) (q (q (q (w 0x1acc0c083d30002 0x7b402080230146 0x22000c0190e52 0x6394800100ce) (w 0x26404806d108d 0x1f1c3e480630f85 0x7b425c805b0f7a 0x1f8c06b86e28033)) (q (w 0x64020c7bb1122 0x54249813d1202 0xac292808f0012 0x2d2a00cc7290002) (w 0xae23986490126 0x7f402dc441068d 0xf3400a88df0126 0xcf437a80450186))) (q (q (w 0x18e292808f0012 0x12b2029c0db00a5 0x1ecc07d8a430aaa 0x1f043e487c30752) (w 0x4f402987a90f7a 0x14e2e9872f0e0a 0x18c02980411045 0x2400a84931202)) (q (w 0xf340e78607011e 0x1494022802b0186 0x6600087290032 0x8a430585b10099) (w 0x6401a404186ca 0x14e0348102809b 0x10430285ef0e65 0x106305868106ca)))))))) (q (q (q (q (q (w 0x17dc1a883c709ed 0x774030809f029a 0x27b400180ef02a2 0x1cc42383c30976) (w 0x104028806706ca 0x149411488090c16 0x13400c80010e52 0x52403781188083)) (q (w 0x1afc0598073064e 0x14609e80670ba6 0x36c21280530555 0x2152029c6a91202) (w 0x8c41b680a901e2 0x3ec3d94061864e 0x1ea43de87c90f86 0x20ac07d881a80c7))) (q (q (w 0x14c3e78825105e 0x94401f806100c6 0x181c0398085064e 0x174c35f801500ce) (w 0x2dc44840538926 0x5402988230f76 0x64026804100a2 0x13a00cc0010e52)) (q (w 0x304033808f00b6 0x10600c8729112a 0x94401c82c70921 0x19c005808501b6) (w 0x10401f82850c66 0xe600c80210182 0x65c2b3808703d5 0x15cc1e980b106fe)))) (q (q (q (w 0xcc2c384c50e4a 0x18cc03382f501fe 0xac0ca807506e2 0x7b4022808f079a) (w 0xae061802302e2 0xfe05d804700f1 0x3dc39682e70235 0xcc04a84d900b2)) (q (w 0x27c1a8815305fa 0x1cc04280bd064e 0x18cc033803500ea 0x30c015803f06e2) (w 0x5c400380230072 0x1ca429280010032 0x94403680828003 0xa3c0d9886d0142))) (q (q (w 0x23c0f685d500fa 0x131447a88931122 0x21b442f879a8033 0x65c00480990882) (w 0x64044853d015e 0x225c468833d0dea 0x1ca4292864b0f76 0x212004c08f0002)) (q (w 0x207c4f9401980ce 0x110415c85c7057a 0x1e1c027832701a2 0x1cf400f80b300e6) (w 0x641288067092a 0x7cc0018005038a 0x37c16a864c8007 0x5ac21080970076))))) (q (q (q (q (w 0x1bcc0d9801b0226 0x21342ea8873051e 0x22443f1889311a2 0x1c9400187bb112e) (w 0x124c262890111ea 0x21b2001c01f053a 0x1bd432588910962 0x2bc4048441067a)) (q (w 0x149400480030112 0x1da001c7290002 0x2dca004c2ed0e02 0xf341718265052e) (w 0x9c0678065013a 0x40018009008a 0x40018009018e 0xc9c3e680b88007))) (q (q (w 0x19c065807b00ea 0x22200cc01f050a 0x8c1428019051e 0x28c06084c511ea) (w 0x1ca4000801f0006 0x2ac01780ce8033 0x6400482ef018e 0x400f800306e2)) (q (w 0x1a0c40f884c8003 0xd1c00a400380f2 0x33c01b86d68013 0x1ca4040807b008a) (w 0x540028012802b 0x1ca4040807b008a 0x4e0408072800b 0x62439c4005800a)))) (q (q (q (w 0x17c435800c802b 0x1c06080090892 0xcf437a864b0013 0x122006c7290062) (w 0x7b4006401982fa 0xb92006c001000a 0x541bd85370462 0x1ca42e9870500de)) (q (w 0x1bd403c80090166 0x1ca004c729067a 0x124c363805d064e 0x6439480550166) (w 0x131439280090086 0x2402a85790e52 0x1ca42628725001a 0x192a002c001000a))) (q (q (w 0x2442004c02d000e 0x30401180a30116 0x15c00080090c96 0x441438b228013) (w 0xc00b81830ea2 0x213444888971046 0x124c48086c700f2 0x17640408b4c801b)) (w 0x1e42e9874705be 0x2600980570012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1884379),(1,9150639002934743367712),(2,1117019163640152179),(3,1761313),(4,1139547060603109530),(5,9731055646),(6,2765610947132231835024320383441741146258407455),(7,37782621504539417389629450),(8,1441187618577784864),(11,4464575966838048153607),(14,309521583627868103734225813537),(15,1581239),(16,12214255649),(17,15704342561),(18,76170370235846239235522592),(19,1121496924073320583),(20,4665236490302370882483183667109914),(22,16980295873),(30,463921895017029663),(34,1417387),(35,1121502416597164063),(37,1288059732145463303),(43,1925291),(53,1135026965750218784),(57,12617859226),(58,138551351017505),(60,15705055328),(63,1035946124077326450),(68,12282388594),(70,74962034928281274018439255),(72,25234964581),(77,118209782366343),(81,126456722931745),(82,12684591200),(83,104576695627672738332885007),(86,1017933376915955826),(89,1117019162834845816),(90,9335043409226149085298),(91,56630687752223),(93,16711688222),(95,4362346526),(96,704545),(98,864747757599383585),(100,12953403546),(102,106115020046450),(103,11476811910),(105,12282314866),(106,109411734719758506624368646),(125,2535598340524221206903788415500320),(193,1288079523354763275),(298,1135035763588333610),(322,136352327729185),(327,13208413755560050876503),(333,17044175241230),(367,113648177664769181986226272),(414,428),(421,1558295504352788506),(439,1441187618644951072),(478,63228831555671),(486,98967590625448),(526,126454038577185),(578,68727597752417),(585,432),(610,424),(638,1504258905356886023),(658,15705358563),(738,47833453879327),(744,3357699279667662995487),(745,413),(746,1053968764360220768),(747,58830046847058),(793,12886081569),(805,794656),(823,3514655),(825,199018853261347),(833,1116998272918749241),(848,117659959230487),(867,3547457),(883,3514703),(890,3514711),(893,3514715),(903,106114214789273),(914,3481963),(916,235),(922,231),(933,50032745693198),(936,409868250168680467),(937,188023401275414),(994,1139547610090717298),(1039,35738154893344),(1146,3481959),(1152,3547423),(1160,119859653066785),(1512,1135033558256771143),(1563,119853948862539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1d4a009c42d0049 0x304003841d0d42 0x33438783cc802b 0x12140514019808a) (w 0x5400c801b80ea 0x192c0b880c1011a 0x402b833d0dea 0x324002c009000a)) (q (w 0x1ac163881e802b 0x240008013002a 0x1403983270166 0x4c064801a8027) (w 0x1600480050166 0x4e0f6805704a9 0x1cc19387290005 0x5605b80c08007))) (q (q (w 0x1eec44880130006 0x400480051046 0xe9c2e2800a8007 0x1606080a30c66) (w 0x19cc00e80a71105 0x171414d8bd10b0e 0x1c9419e86fb01b6 0x1f22004c0c1098a)) (q (w 0x243d487c1003a 0x1ca4011808d0122 0x30408f85d30e8e 0x1c0108005005a) (w 0x1600180010c96 0xb7c11a800d01a9 0x1d1c392836f0306 0x21343a886c71202)))) (q (q (q (w 0x174c26280170d06 0x224c03c8c370926 0x21f444888971046 0xef401440078e52) (w 0x21f400380c1007a 0x143dd8891111a 0xe0008003023e 0x1605f80bb0f65)) (q (w 0x11c0be80c50145 0xc3258021000a 0x136405280b4800f 0x11041a585d7023e) (w 0x2643e861f0f8a 0x226412a800f01f5 0x1d4406a85d50012 0x4461b81830096))) (q (q (w 0x1b1c48086fb0e4a 0x124c19e84c5109a 0x1ca4292889300f2 0x1eec41180030c0e) (w 0x1c43e87e3111a 0x1eec44880150002 0xa12001c0071046 0x30401180a3051e)) (q (w 0x131447a801f0c96 0x1d2a003c7290006 0x60c06a80710756 0x30dc1de80c10ea2) (w 0x224443e88930baa 0x240439280070f76 0x43948493098a 0x1fc06780d2800f))))) (q (q (q (w 0x1c04480ad0136 0xc00087290a4a 0x11401380ce800f 0x146c27e80d48013) (w 0xf642e8400b87b2 0x244400283a70892 0x1606080230146 0x1b9c39281830015)) (q (w 0xcf43a884c50cde 0x224443e8893186e 0x1ca4002864b0f76 0x1c001801f0002) (w 0x1fc00480d2800b 0x43948525015a 0x1cd40018007000a 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h39 h44 h56 h59 h61 h78 h79 h95 h97 h112 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4019 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,(R u98 Z1937 98),Z3015⟩,⟨⟨Z389,Z4126,Z389,Z389⟩,(R u18 Z1293 18),(R u98 Z2157 98),Z3464⟩,⟨Z595,Z1444,(R u63 Z2392 63),Z3749⟩,⟨Z796,(R u34 (R u1 Z1663 1) 34),(R u119 Z2738 119),Z3912⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1121 82),(R (R u39 Z1984 39) u55 55),Z3194⟩,⟨⟨(R u1 Z426 1),Z4144,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1344,Z2252,Z3572⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),Z2513,Z3799⟩,⟨(R u82 Z902 82),(R u39 Z1752 39),(R Z2801 u120 120),Z3935⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1210,Z2064,(R u63 Z3235 63)⟩,⟨(R Z509 u66 66),Z1398,(R Z2297 u61 61),Z3615⟩,⟨(R u78 Z700 78),(R u78 Z1529 78),Z2610,Z3848⟩,⟨Z952,(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4088,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1260,Z2103,Z3323⟩,⟨Z541,Z1423,Z2335,Z3680⟩,⟨Z725,Z1617,Z2671,Z3882⟩,⟨(R u82 Z1007 82),Z1877,Z2971,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4025 u23 23) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),(R u98 Z1944 98),Z3086⟩,⟨⟨Z398,Z4131,Z398,Z398⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3489⟩,⟨Z600,Z1453,(R u63 (R u39 Z2399 39) 63),Z3760⟩,⟨(R u78 Z817 78),(R u34 Z1720 34),(R u56 Z2756 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1162 119),(R u39 Z2016 39),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u31 31) u59 59),Z2259,Z3579⟩,⟨Z634,Z1501,(R Z2539 u97 97),Z3810⟩,⟨(R u82 Z909 82),(R u39 Z1764 39),(R u127 (R u119 Z2850 119) 127),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4068,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1216,Z2076,(R u63 Z3267 63)⟩,⟨Z517,Z1402,Z2307,Z3620⟩,⟨(R u78 Z705 78),(R u78 Z1534 78),(R (R Z2620 u55 55) u59 59),Z3859⟩,⟨Z963,(R u98 Z1836 98),Z2946,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z300,Z4101,Z300,Z300⟩,Z1267,(R Z2112 u97 97),Z3328⟩,⟨Z548,Z1427,(R Z2354 u14 14),Z3697⟩,⟨(R Z747 u31 31),(R Z1628 u31 31),(R Z2696 u120 120),Z3886⟩,⟨(R u82 Z1011 82),Z1898,Z2989,Z4004⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4029 u23 23),Z88,Z88⟩,(R u18 Z1089 18),Z1955,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z403,(R Z4135 u112 112),Z403,Z403⟩,(R u82 Z1325 82),(R (R Z2193 u44 44) u59 59),Z3496⟩,⟨Z607,(R (R Z1470 u31 31) u61 61),(R Z2456 u44 44),Z3771⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),(R u56 Z2767 56),Z3923⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,Z1182,(R u56 (R u39 Z2021 39) 56),Z3222⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,(R Z2271 u112 112),Z3591⟩,⟨(R u78 Z650 78),Z1509,(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨(R u82 (R Z916 u66 66) 82),Z1781,(R u56 Z2875 56),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4072,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2086,(R u63 Z3271 63)⟩,⟨Z524,Z1407,(R Z2324 u111 111),Z3637⟩,⟨(R u78 Z716 78),Z1539,Z2647,Z3866⟩,⟨(R u18 Z972 18),Z1850,(R (R Z2960 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4117,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1277,(R u34 Z2122 34),Z3339⟩,⟨(R Z560 u79 79),Z1432,(R u78 Z2364 78),Z3718⟩,⟨Z777,Z1643,(R (R Z2722 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨Z1043,(R (R Z1904 u97 97) u103 103),Z2994,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),(R u39 Z1971 39),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4140 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1334 82),(R (R Z2217 u111 111) u123 123),Z3524⟩,⟨Z615,Z1479,Z2488,Z3786⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),Z2788,Z3930⟩⟩,⟨⟨⟨Z194,(R Z4056 u112 112),Z194,Z194⟩,Z1199,(R u56 Z2031 56),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z489,Z4165,Z489,Z489⟩,(R (R Z1392 u95 95) u123 123),Z2276,Z3601⟩,⟨(R u78 Z654 78),(R Z1525 u14 14),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R Z938 u23 23),Z1799,(R u56 (R Z2884 u55 55) 56),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z244,Z4077,Z244,Z244⟩,Z1247,Z2093,Z3317⟩,⟨Z530,Z1415,Z2329,Z3649⟩,⟨(R u78 Z720 78),(R u78 Z1545 78),Z2655,Z3875⟩,⟨(R u82 Z997 82),(R u39 Z1866 39),Z2965,Z3988⟩⟩,⟨⟨⟨(R (R Z352 u79 79) u103 103),Z4122,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1285,(R u98 Z2148 98),Z3446⟩,⟨Z565,Z1438,(R Z2376 u112 112),Z3735⟩,⟨Z785,(R (R Z1655 u95 95) u128 128),(R u119 Z2729 119),Z3907⟩,⟨Z1057,(R u34 Z1916 34),Z3003,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1072,(R u98 Z1938 98),Z3016⟩,⟨⟨Z391,Z4127,Z391,Z391⟩,(R u18 Z1299 18),(R u98 Z2158 98),Z3465⟩,⟨Z597,Z1446,(R u63 Z2394 63),Z3756⟩,⟨Z797,(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),Z3913⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4041 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1126,Z2011,Z3197⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1355,Z2253,Z3574⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2525,Z3803⟩,⟨(R u82 Z903 82),Z1754,(R Z2802 u120 120),Z3937⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,Z2065,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z512,Z1399,(R Z2299 u61 61),Z3616⟩,⟨(R u78 Z701 78),Z1530,(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z953,(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4091,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1262,Z2106,Z3324⟩,⟨Z542,Z1424,Z2341,Z3683⟩,⟨Z729,Z1618,Z2681,Z3883⟩,⟨(R u82 Z1008 82),Z1886,Z2972,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4026 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),(R u98 Z1948 98),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z399,Z4132,Z399,Z399⟩,(R u82 Z1319 82),Z2166,Z3491⟩,⟨Z601,Z1455,(R u63 Z2401 63),Z3762⟩,⟨Z820,(R u34 Z1723 34),(R u56 Z2757 56),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 Z1168 119),(R u56 (R u39 Z2017 39) 56),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1367 u31 31) u59 59),Z2265,Z3582⟩,⟨Z637,Z1502,Z2541,Z3813⟩,⟨(R u82 Z910 82),(R u39 Z1765 39),(R (R u119 (R Z2855 u103 103) 119) u120 120),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4069,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1222,Z2077,(R u63 Z3268 63)⟩,⟨Z518,Z1403,Z2309,Z3632⟩,⟨(R u78 Z711 78),Z1535,Z2623,Z3860⟩,⟨Z966,(R u98 Z1837 98),Z2947,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z305,Z4114,Z305,Z305⟩,Z1268,(R Z2114 u97 97),Z3333⟩,⟨Z554,Z1428,Z2361,Z3703⟩,⟨(R Z748 u31 31),(R Z1629 u31 31),(R Z2699 u120 120),Z3895⟩,⟨Z1021,(R (R Z1899 u97 97) u103 103),Z2990,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4031 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R u39 Z1959 39),Z3113⟩,⟨⟨Z404,(R Z4136 u112 112),Z404,Z404⟩,(R u82 Z1328 82),(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),(R Z2458 u44 44),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),(R u56 Z2768 56),Z3924⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,Z1196,(R u56 Z2025 56),Z3223⟩,⟨⟨(R u65 Z452 65),Z4157,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1388 u95 95),(R Z2272 u112 112),Z3595⟩,⟨(R u78 Z651 78),Z1513,(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z917,Z1792,(R u56 (R Z2880 u55 55) 56),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4073,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,Z2088,(R u63 (R u56 Z3272 56) 63)⟩,⟨Z525,Z1412,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨(R u78 Z717 78),(R u78 Z1540 78),(R u56 Z2652 56),Z3868⟩,⟨(R u18 Z981 18),Z1852,(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z329,Z4118,Z329,Z329⟩,Z1280,(R u34 Z2125 34),Z3341⟩,⟨(R Z561 u79 79),Z1433,(R u78 Z2365 78),Z3719⟩,⟨Z782,Z1649,(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨(R Z1044 u23 23),Z1905,Z2995,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),(R (R u39 Z1979 39) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1337,(R (R Z2219 u111 111) u123 123),Z3553⟩,⟨Z616,Z1490,Z2499,Z3787⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1200 56),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u78 Z491 78),Z4166,(R u78 Z491 78),(R u78 Z491 78)⟩,(R (R Z1393 u95 95) u123 123),Z2281,Z3602⟩,⟨Z663,(R Z1526 u14 14),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨Z948,(R u34 Z1800 34),Z2912,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4078,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1248,Z2094,Z3318⟩,⟨Z531,Z1418,Z2330,Z3651⟩,⟨(R u78 Z721 78),(R u78 Z1546 78),Z2656,Z3879⟩,⟨(R u82 Z998 82),(R u39 Z1867 39),Z2966,Z3995⟩⟩,⟨⟨⟨Z361,Z4123,Z361,Z361⟩,Z1286,(R u98 Z2151 98),Z3460⟩,⟨Z571,Z1439,(R u63 Z2385 63),Z3739⟩,⟨Z786,(R (R Z1656 u95 95) u128 128),(R u119 Z2730 119),Z3908⟩,⟨Z1058,(R u34 Z1922 34),Z3004,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4023 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1074,(R u98 Z1942 98),Z3017⟩,⟨⟨Z392,Z4128,Z392,Z392⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3467⟩,⟨Z598,Z1447,(R u63 (R u39 Z2396 39) 63),Z3758⟩,⟨(R u78 Z814 78),(R u34 (R u1 Z1668 1) 34),Z2753,Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,(R u39 Z2013 39),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),Z2257,Z3575⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),(R Z2537 u97 97),Z3806⟩,⟨(R u82 Z906 82),Z1756,(R u127 (R u119 Z2843 119) 127),Z3938⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4064,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1213,Z2067,(R u63 Z3265 63)⟩,⟨Z513,Z1400,(R Z2300 u61 61),Z3618⟩,⟨(R u78 Z702 78),(R u78 Z1532 78),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z960,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4093,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1264,Z2109,Z3325⟩,⟨Z546,Z1425,Z2343,Z3684⟩,⟨Z735,Z1620,Z2682,Z3884⟩,⟨(R u82 Z1009 82),Z1887,Z2977,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4027 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),(R u98 Z1949 98),(R Z3093 u59 59)⟩,⟨⟨Z400,(R Z4133 u112 112),Z400,Z400⟩,(R u82 Z1322 82),Z2170,Z3493⟩,⟨Z605,Z1464,(R u63 (R u39 Z2402 39) 63),Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2761,Z3921⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R u119 Z1171 119),(R u56 (R u39 Z2019 39) 56),Z3220⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2269,Z3585⟩,⟨(R Z640 u14 14),Z1504,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u82 Z912 82),Z1770,(R u56 Z2871 56),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4070 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1225,Z2080,(R u63 (R u56 Z3269 56) 63)⟩,⟨Z519,Z1404,Z2311,Z3633⟩,⟨(R u78 Z713 78),(R u78 Z1536 78),(R u119 Z2632 119),Z3861⟩,⟨Z967,(R u98 Z1839 98),Z2948,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4115 u112 112),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1273,(R Z2115 u97 97),Z3335⟩,⟨Z558,Z1429,(R u78 Z2362 78),Z3706⟩,⟨(R Z749 u31 31),(R Z1630 u31 31),Z2700,(R Z3897 u79 79)⟩,⟨Z1023,(R (R Z1900 u97 97) u103 103),Z2991,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4032 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R u39 Z1962 39),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z405,(R Z4138 u112 112),Z405,Z405⟩,(R u82 Z1329 82),(R Z2196 u59 59),Z3517⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),Z2459,Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),Z2778,Z3925⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,(R u56 Z1197 56),(R u56 Z2028 56),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R (R Z1389 u95 95) u123 123),(R Z2274 u112 112),Z3596⟩,⟨(R u78 Z652 78),Z1515,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z926,(R (R Z1793 u97 97) u103 103),(R u56 (R Z2881 u55 55) 56),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4074,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1241,Z2089,(R u63 (R u56 Z3273 56) 63)⟩,⟨Z528,Z1413,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R u78 Z718 78),Z1541,(R u56 Z2653 56),Z3873⟩,⟨(R u18 Z983 18),(R u39 Z1854 39),(R Z2962 u123 123),Z3986⟩⟩,⟨⟨⟨Z332,Z4119,Z332,Z332⟩,Z1282,(R u34 Z2134 34),Z3424⟩,⟨(R Z563 u79 79),Z1436,(R u78 Z2374 78),Z3722⟩,⟨Z783,(R Z1653 u95 95),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨(R Z1046 u23 23),(R u34 Z1906 34),Z2997,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1119 82),(R (R u39 Z1982 39) u55 55),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4142,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3559⟩,⟨Z617,(R Z1494 u95 95),Z2511,Z3789⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2799,Z3933⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4058,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1201 56),(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z3228 u125 125)⟩,⟨⟨(R u78 Z497 78),Z4167,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1394,Z2283,Z3613⟩,⟨Z664,Z1527,Z2594,Z3837⟩,⟨Z949,(R u34 Z1802 34),Z2920,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z277,Z4081,Z277,Z277⟩,Z1254,Z2096,Z3319⟩,⟨Z532,Z1420,Z2331,Z3665⟩,⟨(R u78 Z722 78),Z1548,(R u56 Z2664 56),Z3880⟩,⟨(R u82 Z999 82),(R u39 Z1868 39),Z2968,Z3996⟩⟩,⟨⟨⟨Z363,(R Z4124 u112 112),Z363,Z363⟩,Z1287,(R u98 Z2152 98),Z3462⟩,⟨Z593,Z1440,(R u63 Z2388 63),Z3741⟩,⟨Z787,(R (R Z1657 u95 95) u128 128),Z2732,(R Z3909 u112 112)⟩,⟨Z1063,(R u98 Z1932 98),Z3012,(R Z4017 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u98 Z1943 98),Z3071⟩,⟨⟨Z395,Z4130,Z395,Z395⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3488⟩,⟨Z599,Z1452,(R u63 Z2398 63),Z3759⟩,⟨(R u78 Z815 78),(R u34 (R u1 Z1669 1) 34),(R u56 Z2755 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1159 119),(R u56 (R u39 Z2014 39) 56),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u31 31) u59 59),Z2258,Z3578⟩,⟨Z633,Z1500,(R Z2538 u97 97),Z3808⟩,⟨(R u82 Z907 82),(R u39 Z1763 39),(R u127 (R u119 Z2847 119) 127),Z3939⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4065,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,Z2070,(R u63 (R u56 Z3266 56) 63)⟩,⟨Z516,Z1401,(R Z2302 u61 61),Z3619⟩,⟨(R u78 Z703 78),Z1533,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z961,(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4099,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1265,(R Z2111 u97 97),Z3327⟩,⟨Z547,Z1426,(R Z2351 u14 14),Z3686⟩,⟨Z746,Z1623,Z2693,Z3885⟩,⟨(R u82 Z1010 82),Z1888,Z2978,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4028 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z401,(R Z4134 u112 112),Z401,Z401⟩,(R u82 Z1323 82),(R (R Z2191 u44 44) u59 59),Z3495⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),Z2450,Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2762,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z172,Z4049,Z172,Z172⟩,(R Z1176 u95 95),(R u39 Z2020 39),Z3221⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1370,(R Z2270 u112 112),Z3589⟩,⟨(R Z643 u14 14),Z1507,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u82 Z914 82),Z1780,(R u56 Z2872 56),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4071,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1231 u120 120),Z2083,(R u63 Z3270 63)⟩,⟨Z522,Z1406,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨(R u78 Z714 78),(R u78 Z1538 78),(R Z2644 u123 123),Z3863⟩,⟨Z970,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4116,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1274,Z2117,Z3337⟩,⟨(R Z559 u79 79),Z1430,Z2363,Z3716⟩,⟨(R Z750 u31 31),(R Z1631 u31 31),(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨Z1032,(R (R Z1901 u97 97) u103 103),Z2992,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4033 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R u39 Z1965 39),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4139 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1332 82),Z2200,Z3521⟩,⟨Z614,Z1478,(R Z2460 u44 44),Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),Z2787,Z3929⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4055,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u56 Z1198 56),(R u56 Z2030 56),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u78 Z486 78),Z4161,(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R Z1390 u95 95) u123 123),(R Z2275 u112 112),Z3598⟩,⟨(R u78 Z653 78),(R Z1521 u14 14),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z937,(R (R Z1795 u97 97) u103 103),(R u56 (R Z2883 u55 55) 56),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,Z2091,(R u63 Z3274 63)⟩,⟨Z529,Z1414,(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨(R u78 Z719 78),(R u78 Z1542 78),(R u56 Z2654 56),Z3874⟩,⟨(R u18 Z985 18),(R u39 Z1855 39),(R (R Z2964 u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),Z4121,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1283,(R u98 Z2145 98),Z3445⟩,⟨(R Z564 u79 79),Z1437,(R u78 Z2375 78),Z3733⟩,⟨Z784,(R (R Z1654 u95 95) u128 128),(R u119 Z2727 119),Z3903⟩,⟨Z1051,(R u34 Z1910 34),Z2998,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1120 82),(R (R u39 Z1983 39) u55 55),Z3177⟩,⟨⟨(R u1 Z424 1),Z4143,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1343,(R (R Z2222 u111 111) u123 123),Z3560⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2512,Z3791⟩,⟨(R u82 Z901 82),(R u39 Z1751 39),(R Z2800 u120 120),Z3934⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u56 Z1202 56),(R (R (R Z2062 u103 103) u112 112) u120 120),(R Z3229 u128 128)⟩,⟨(R u78 Z498 78),Z1395,Z2285,Z3614⟩,⟨(R Z670 u79 79),Z1528,Z2598,Z3847⟩,⟨Z951,(R u34 Z1811 34),Z2921,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z4085 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,Z1259,Z2102,Z3321⟩,⟨Z536,Z1421,Z2332,Z3670⟩,⟨(R u78 Z723 78),Z1606,(R u56 Z2665 56),Z3881⟩,⟨(R u82 Z1000 82),Z1872,Z2969,Z3997⟩⟩,⟨⟨⟨Z382,Z4125,Z382,Z382⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3463⟩,⟨Z594,Z1441,(R u63 (R u39 Z2390 39) 63),Z3745⟩,⟨Z795,(R Z1658 u128 128),Z2736,Z3911⟩,⟨Z1064,(R u98 Z1936 98),Z3013,(R Z4018 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
