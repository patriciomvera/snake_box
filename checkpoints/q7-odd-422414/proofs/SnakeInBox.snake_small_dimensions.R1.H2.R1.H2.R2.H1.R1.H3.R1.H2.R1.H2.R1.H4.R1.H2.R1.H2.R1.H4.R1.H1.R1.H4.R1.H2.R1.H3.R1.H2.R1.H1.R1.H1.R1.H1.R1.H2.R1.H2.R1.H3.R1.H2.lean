import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2526287 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 13825253454) (lf 548871) (lf 548871)) (lf 62126769446929) (lf 14564368595) (lf 3195173)) (node (lf 5570256915) (lf 11584834533905444192282) (lf 139103322218715) (lf 3473755)) (node (lf 10738679958) (lf 56630687899719) (lf 1925227) (lf 85771570872336)) (node (lf 15637881001) (lf 1695823) (lf 138554908639412) (lf 15033720928))) (node (node (node (lf 10134560903) (lf 123159932829786) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 12617996332616565440534) (lf 3309875)) (node (lf 116560313360530) (lf 68723570860085) (lf 6510338127) (lf 3506535)) (node (lf 10805813393) (lf 7047094345) (lf 68727060930637) (lf 286744)) (node (lf 102816082649227) (lf 53331750412361) (lf 14020102025498824769596) (lf 113261375242286))) (node (node (node (lf 5033287691) (lf 1876070) (lf 5033287691) (lf 5033287691)) (lf 12685090997) (lf 52233044189267) (lf 3547567)) (node (lf 10537361555) (lf 851282596235411612) (lf 123709823844512) (lf 3482023)) (node (lf 1482915) (lf 50033081278475) (lf 1974385) (lf 16912449560)) (node (lf 7315365933) (lf 132505178595529) (lf 8658067553) (lf 123157785346106))) (node (node (node (lf 43431850270727) (lf 138554572243056) (lf 43431850270727) (lf 43431850270727)) (lf 4362543157) (lf 53332555817045) (lf 3539279)) (node (lf 8043618171440365453450) (lf 96718788228420168508112928) (lf 57731273482311) (lf 3539321)) (node (lf 11745419399) (lf 1679437) (lf 63228563054643) (lf 10469916700)) (node (lf 96768768688294) (lf 63228026200147) (lf 3416479) (lf 15704342592)))) (node (node (node (node (lf 1204359) (lf 131955220676686) (lf 1204359) (lf 1204359)) (lf 132503030849705) (lf 16443449557) (lf 3162407)) (node (lf 10403111059) (lf 102816351084699) (lf 139103053766813) (lf 3375457)) (node (lf 1261718) (lf 56630687883271) (lf 1630362445917274154) (lf 9664200720)) (node (lf 58827026571307) (lf 12322848423588720590862) (lf 7852597305) (lf 1335398))) (node (node (node (lf 891803995751907463) (lf 128657491050586) (lf 891803995751907463) (lf 891803995751907463)) (lf 1482805) (lf 6510288983) (lf 3391803)) (node (lf 1252013892092182534) (lf 35738221912093) (lf 1843297) (lf 3441003)) (node (lf 123156108116112) (lf 14564270279) (lf 110016824881924623227781164) (lf 524312)) (node (lf 6862972516324592599178) (lf 62127843434513) (lf 139104597410012) (lf 11677769774))) (node (node (node (lf 13624254603) (lf 16108003440) (lf 13624254603) (lf 13624254603)) (lf 12416606359) (lf 12765570287955624935450) (lf 3260741)) (node (lf 102814874558611) (lf 4228341807) (lf 63229100089443) (lf 3391859)) (node (lf 1482925) (lf 120410416455883) (lf 13577380161132188991536) (lf 102265050841116)) (node (lf 12685025453) (lf 132506252353741) (lf 1056833) (lf 128655343566906))) (node (node (lf 44531361898509) (lf 4362543129) (lf 51133398294557) (lf 3277139)) (node (lf 85837127663781805736280084) (lf 811075) (lf 1612345848116068390) (lf 3391869)) (node (lf 2751782921) (lf 6241787981) (lf 1666395090623021106) (lf 12482723875)) (node (lf 11745444006) (lf 63227757748243) (lf 3547567) (lf 13825065027)))) (node (node (node (node (lf 1335443) (lf 15033172054) (lf 1335443) (lf 1335443)) (lf 797232803100295312) (lf 9003002018649834406036) (lf 3162411)) (node (lf 14161240211) (lf 103366643761306) (lf 123709890863261) (lf 3490145)) (node (lf 53328528777241) (lf 113263121064070) (lf 129758144512170) (lf 123154966773776)) (node (lf 58827026554891) (lf 114363102478534) (lf 1693423836420964440) (lf 16107462768))) (node (node (node (lf 92918464454791) (lf 15033213024) (lf 92918464454791) (lf 92918464454791)) (lf 4094107701) (lf 5973401625) (lf 3162431)) (node (lf 84628054252200188107210772) (lf 68723570745373) (lf 106390194929471084095471648) (lf 3244397)) (node (lf 417827) (lf 14027399305) (lf 139104127639757) (lf 14630469656)) (node (lf 8633913991695749628042) (lf 53331750363153) (lf 1139544861982818492) (lf 131953073193006))) (node (node (node (lf 15944059559947) (lf 15704342630) (lf 15944059559947) (lf 15944059559947)) (lf 1515671) (lf 121510733373595) (lf 3424585)) (node (lf 120409073885339) (lf 35738222010417) (lf 827491) (lf 3309941)) (node (lf 1368103) (lf 129207314800843) (lf 132506990739664) (lf 10469687324)) (node (lf 1433647) (lf 132505178546321) (lf 3162371) (lf 548928))) (node (node (lf 936845489248239752) (lf 33539064487979) (lf 68725987057749) (lf 3408215)) (node (lf 121508719730843) (lf 1876169) (lf 7047274569) (lf 3359103)) (node (lf 7046897705) (lf 100344827939109294114947084) (lf 7852679221) (lf 1335363)) (node (lf 62125695688745) (lf 120410819158163) (lf 3162391) (lf 835651)))) (node (node (node (node (lf 1543626759) (lf 15704342614) (lf 1543626759) (lf 1543626759)) (lf 63225878454323) (lf 52232641470535) (lf 3522863)) (node (lf 46732801122323) (lf 35738222026805) (lf 8265136760400524181660) (lf 3359079)) (node (lf 35736342700049) (lf 5436416071) (lf 68727060930667) (lf 131951059927056)) (node (lf 96218878664843) (lf 1712209) (lf 2072701) (lf 16912769148))) (node (node (node (lf 109962438246537) (lf 131956428636256) (lf 109962438246537) (lf 109962438246537)) (lf 93091568025198314593337364) (lf 6510288921) (lf 3440961)) (node (lf 32437539397643) (lf 139100906021037) (lf 123709890961569) (lf 3375473)) (node (lf 1466531) (lf 1663051) (lf 139104127393965) (lf 835608)) (node (lf 7315234859) (lf 101553901283135817486237712) (lf 778303) (lf 12482797626))) (node (node (node (lf 95118293082253) (lf 131957099724906) (lf 95118293082253) (lf 95118293082253)) (lf 1368215) (lf 120960977617050) (lf 3408207)) (node (lf 14698111115) (lf 96718788228421268288241712) (lf 1876195) (lf 3424633)) (node (lf 10847144904496058220550) (lf 981897982156300426) (lf 1085497268139327664) (lf 15369207836)) (node (lf 11142112670088899674150) (lf 8855446076609772716176) (lf 3260675) (lf 15033172032))) (node (node (lf 1812127763) (lf 11584834534455804051498) (lf 68725987057693) (lf 3539287)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 15637749927) (lf 14832771277) (lf 7852433461) (lf 1335382)) (node (lf 35737416605713) (lf 6241820755) (lf 3375389) (lf 16912449603))))) (node (node (node (node (node (lf 548883) (lf 15369617486) (lf 548883) (lf 548883)) (lf 97318524526737) (lf 14832804051) (lf 3227941)) (node (lf 5570453523) (lf 103916399648939) (lf 123709890977949) (lf 3490139)) (node (lf 10738679958) (lf 56630687948871) (lf 59930565173323) (lf 10939924496)) (node (lf 15637749897) (lf 44535523139655) (lf 134705476960436) (lf 1876003))) (node (node (node (lf 11208417415) (lf 14630559834) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 1777753) (lf 3326259)) (node (lf 1237015) (lf 68723570860061) (lf 6376087639) (lf 3211625)) (node (lf 15100813469) (lf 7047028745) (lf 68727060930605) (lf 1335320)) (node (lf 129205167055019) (lf 44535523123217) (lf 14020102025498287898684) (lf 11677646894))) (node (node (node (lf 5033517067) (lf 15704342629) (lf 5033517067) (lf 5033517067)) (lf 16443187381) (lf 51133398212635) (lf 3178821)) (node (lf 10537361547) (lf 1135011022027194524) (lf 123709823778976) (lf 3506545)) (node (lf 1417385) (lf 58829174300683) (lf 62129722695761) (lf 10469269532)) (node (lf 11879686315) (lf 132506252353743) (lf 8658067521) (lf 12483076154))) (node (node (node (lf 43433863553039) (lf 16912449650) (lf 43433863553039) (lf 43433863553039)) (lf 3825639449) (lf 53332555817037) (lf 3211601)) (node (lf 1286173) (lf 581699) (lf 57731273482279) (lf 3187075)) (node (lf 783718705347707014) (lf 5436448843) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 96768768688294) (lf 63227623530515) (lf 3449251) (lf 16107044928)))) (node (node (node (node (lf 1335431) (lf 13825359950) (lf 1335431) (lf 1335431)) (lf 132503030849681) (lf 14564368533) (lf 3211559)) (node (lf 12013723795) (lf 846779546229620890) (lf 139103322218709) (lf 3408225)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 58827831877675) (lf 12322848423038629232654) (lf 7852466233) (lf 15704342563))) (node (node (node (lf 1122313) (lf 131956025983066) (lf 1122313) (lf 1122313)) (lf 3825639475) (lf 53332287348761) (lf 3473723)) (node (lf 1237139) (lf 68723839311917) (lf 53332555800657) (lf 3457387)) (node (lf 1335331) (lf 15638012103) (lf 139104396091627) (lf 548888)) (node (lf 8633913991695816810658) (lf 62128917192781) (lf 139104597409980) (lf 15369355310))) (node (node (node (lf 11476885643) (lf 933989) (lf 11476885643) (lf 11476885643)) (lf 1515699) (lf 12765570287405265141786) (lf 3293509)) (node (lf 120407060603027) (lf 1432179870104240174) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 1876141) (lf 129206509478091) (lf 13577380161132188794928) (lf 10469507100)) (node (lf 11879686285) (lf 123709085556881) (lf 8657969249) (lf 131953878499386))) (node (node (lf 82209907356971112272592904) (lf 3825541145) (lf 68725718605901) (lf 3293523)) (node (lf 85837127663781805736280076) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3416479)) (node (lf 7046766631) (lf 7315529805) (lf 2007157) (lf 12483584058)) (node (lf 1450033) (lf 63228026183699) (lf 3383707) (lf 704579)))) (node (node (node (node (lf 89070240874630) (lf 827478) (lf 89070240874630) (lf 89070240874630)) (lf 1080961228892078224) (lf 52232775721043) (lf 3359023)) (node (lf 14161436819) (lf 846779546229620890) (lf 139103322218653) (lf 3514795)) (node (lf 35736342732817) (lf 13423403142) (lf 129758144315562) (lf 15369109520)) (node (lf 58827831861259) (lf 13960339658) (lf 1693423836420964408) (lf 933923))) (node (node (node (lf 110512261177481) (lf 15369764960) (lf 110512261177481) (lf 110512261177481)) (lf 3825639445) (lf 6510288981) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 106390194929471083827036192) (lf 3309933)) (node (lf 811043) (lf 15638143177) (lf 139104127639725) (lf 15033171992)) (node (lf 3288703019) (lf 62127843385361) (lf 1139544861982818492) (lf 11677876270))) (node (node (node (lf 24740957888523) (lf 16107044966) (lf 24740957888523) (lf 24740957888523)) (lf 12013854871) (lf 120410684874907) (lf 3342667)) (node (lf 12550627475) (lf 35738222010401) (lf 860261) (lf 3252619)) (node (lf 56628003282983) (lf 120410416439435) (lf 132506990739632) (lf 119857237147676)) (node (lf 26941189316623) (lf 132506252353681) (lf 3187075) (lf 13825065024))) (node (node (lf 936845490254913672) (lf 33539064487963) (lf 53332555767837) (lf 3424599)) (node (lf 121508719763613) (lf 1745101) (lf 7047274537) (lf 3383707)) (node (lf 7046766601) (lf 14027432139) (lf 68727329415221) (lf 13825064995)) (node (lf 35737416622097) (lf 14228807826) (lf 3424537) (lf 15704342595)))) (node (node (node (node (lf 2617368583) (lf 16107044950) (lf 2617368583) (lf 2617368583)) (lf 63225878437907) (lf 12617996333166656897094) (lf 3162419)) (node (lf 29139004497941) (lf 35738222026797) (lf 9298154428528259072156) (lf 3408231)) (node (lf 53328528744465) (lf 5973286983) (lf 62129722712141) (lf 9664610320)) (node (lf 129204361732267) (lf 53331750412365) (lf 68727329366109) (lf 102266258800686))) (node (node (node (lf 1138699) (lf 15033319520) (lf 1138699) (lf 1138699)) (lf 12416622771) (lf 5973286937) (lf 3473729)) (node (lf 50029725442059) (lf 139100906021021) (lf 123709890896033) (lf 3408241)) (node (lf 1859747) (lf 50033081294923) (lf 8855504637150434525356) (lf 15704342552)) (node (lf 4094042157) (lf 123709085573325) (lf 210015311609918) (lf 113262180548666))) (node (node (node (lf 918828892453707914) (lf 15704408170) (lf 918828892453707914) (lf 918828892453707914)) (lf 101167016493206) (lf 120960977551514) (lf 3440975)) (node (lf 14698373275) (lf 96718788228421268288241696) (lf 1908965) (lf 3449251)) (node (lf 11745435815) (lf 1053955576194228362) (lf 64329148555347) (lf 10469818396)) (node (lf 11142112670088899674126) (lf 1728595) (lf 3293443) (lf 827456))) (node (node (lf 3422740499) (lf 11584834534455804051482) (lf 68725718491165) (lf 3359067)) (node (lf 8117414157133615890572) (lf 1630279) (lf 131957033566408) (lf 3506559)) (node (lf 12416589993) (lf 15906513101) (lf 112434676543674628493180980) (lf 14630469667)) (node (lf 62126769446957) (lf 6241853525) (lf 3490077) (lf 13825130574))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825261646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132503030849709) (lf 16443416787) (lf 3309861)) (node (lf 10134659219) (lf 103916399648923) (lf 139103053766869) (lf 3539291)) (node (lf 1310874) (lf 47834057990151) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 1400875) (lf 12322848423588720623686) (lf 8658002009) (lf 1335397))) (node (node (node (lf 13355901063) (lf 15369715802) (lf 13355901063) (lf 13355901063)) (lf 12550824083) (lf 5973401685) (lf 3391797)) (node (lf 47830433718291) (lf 35738221977629) (lf 6376087631) (lf 3359083)) (node (lf 15100813457) (lf 99135754527527676485877768) (lf 110016382146554406048989228) (lf 11677319192)) (node (lf 129204361715851) (lf 62128917192783) (lf 139104664527069) (lf 119858445107246))) (node (node (node (lf 10403029131) (lf 15705350250) (lf 10403029131) (lf 10403029131)) (lf 12685058197) (lf 12765570287955625001034) (lf 3195205)) (node (lf 12550643867) (lf 4362592315) (lf 123709555343520) (lf 3539313)) (node (lf 1482921) (lf 58829979607051) (lf 62129454063665) (lf 10940022812)) (node (lf 12684992683) (lf 123709085573265) (lf 1056881) (lf 15369453626))) (node (node (lf 9961448974183116652550) (lf 35737953443865) (lf 68725987057755) (lf 3244369)) (node (lf 51129237069837) (lf 614467) (lf 1612345848116297798) (lf 3219847)) (node (lf 1384489) (lf 6241755211) (lf 1666395641519816754) (lf 11677319203)) (node (lf 11812593834) (lf 63228026216531) (lf 3482023) (lf 933952)))) (node (node (node (node (lf 1204363) (lf 138552290541646) (lf 1204363) (lf 1204363)) (lf 132503030833297) (lf 16443482325) (lf 3260711)) (node (lf 14161207443) (lf 103366643826858) (lf 123709890928797) (lf 3440993)) (node (lf 18143888220177) (lf 113812943986823) (lf 130307900137643) (lf 9664380944)) (node (lf 32438747488267) (lf 114912858300615) (lf 8657903705) (lf 15704809578))) (node (node (node (lf 13745036271623) (lf 14630666330) (lf 13745036271623) (lf 13745036271623)) (lf 3557187605) (lf 5973401673) (lf 3506491)) (node (lf 1237127) (lf 68723839311901) (lf 106390194929471084095537232) (lf 3506539)) (node (lf 319523) (lf 14564335817) (lf 132507057873101) (lf 13825064984)) (node (lf 8633859947400709554314) (lf 62127843418129) (lf 139104597278908) (lf 11677777966))) (node (node (node (lf 13624369291) (lf 1876082) (lf 13624369291) (lf 13624369291)) (lf 12416508055) (lf 121510733439179) (lf 3342661)) (node (lf 102814874558603) (lf 35738356260921) (lf 15302680738) (lf 3473779)) (node (lf 1876149) (lf 129207314784459) (lf 13577380161131920359472) (lf 10469531676)) (node (lf 15906250925) (lf 132506252353737) (lf 8657969217) (lf 12483182650))) (node (node (lf 114910844690577) (lf 12416614568) (lf 51133398229021) (lf 3342675)) (node (lf 103914654638235) (lf 1679561) (lf 1908841) (lf 3441021)) (node (lf 3825606697) (lf 5436448781) (lf 8389566579) (lf 524323)) (node (lf 35737416622125) (lf 102157552558725185994768402) (lf 3244303) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 1876054) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 48934106587207) (lf 3408175)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 139103053717661) (lf 3539297)) (node (lf 53328528777233) (lf 13826056326) (lf 129207784521898) (lf 9664512016)) (node (lf 90067113590792198824411146) (lf 13960339654) (lf 1693423836420833336) (lf 1335410))) (node (node (node (lf 92368641532038) (lf 15033221216) (lf 92368641532038) (lf 92368641532038)) (lf 7852204085) (lf 5973385241) (lf 3375425)) (node (lf 1269787) (lf 139100906021045) (lf 106390194929469984315408416) (lf 3342701)) (node (lf 1368227) (lf 14564270217) (lf 139104396091597) (lf 827416)) (node (lf 4094009387) (lf 62128917192721) (lf 1056863) (lf 138550143057966))) (node (node (node (lf 24740957921293) (lf 933990) (lf 24740957921293) (lf 24740957921293)) (lf 1466535) (lf 120960977617098) (lf 3440973)) (node (lf 14698111123) (lf 35738221944865) (lf 893029) (lf 3375481)) (node (lf 56628003266567) (lf 129206509461643) (lf 132506990543024) (lf 123155772080156)) (node (lf 25841409253391) (lf 8265082710607389065360) (lf 3195139) (lf 704576))) (node (node (lf 1204243) (lf 33539064422427) (lf 68725987057741) (lf 3473751)) (node (lf 8117288054694580748428) (lf 1876173) (lf 7584161865) (lf 3408255)) (node (lf 11879653543) (lf 14832738507) (lf 8389566549) (lf 13825761358)) (node (lf 62126769446959) (lf 119860996235410) (lf 3522841) (lf 16107044931)))) (node (node (node (node (lf 2617434119) (lf 933974) (lf 2617434119) (lf 2617434119)) (lf 11289668610479358230546) (lf 12617996333166656897046) (lf 3195187)) (node (lf 46731190542357) (lf 35738222026781) (lf 6510338139) (lf 3424615)) (node (lf 53330676293657) (lf 4899528713) (lf 68726792478765) (lf 138548129792016)) (node (lf 102815948431499) (lf 62127843434573) (lf 14020102025498824900700) (lf 11677466670))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 12685058227) (lf 14564360392) (lf 3506497)) (node (lf 50031738724379) (lf 139100905971869) (lf 123709622460577) (lf 3441009)) (node (lf 10773348927599370633250) (lf 58829174317131) (lf 9298226494919463764140) (lf 16107044888)) (node (lf 3288702989) (lf 132505178595533) (lf 1056893) (lf 12482953274))) (node (node (node (lf 25839664226315) (lf 138554169589866) (lf 25839664226315) (lf 25839664226315)) (lf 1515577) (lf 120410617757850) (lf 3457359)) (node (lf 120409073868947) (lf 96718788228421268288176160) (lf 1941733) (lf 3473785)) (node (lf 96218610196615) (lf 1053962173263995018) (lf 64329148555315) (lf 128653330300956)) (node (lf 11142112670088899641358) (lf 50033618231379) (lf 3326211) (lf 1876032))) (node (node (lf 5570224147) (lf 11584834534455803985946) (lf 123709890978005) (lf 3391835)) (node (lf 10805797015) (lf 47834058006599) (lf 131957033566376) (lf 3539327)) (node (lf 15637815465) (lf 14027432077) (lf 139104664330421) (lf 14631067738)) (node (lf 35737416572945) (lf 5973385237) (lf 3522845) (lf 119860592590926))))) (node (node (node (node (node (lf 1138823) (lf 128656685744206) (lf 1138823) (lf 1138823)) (lf 97318524493969) (lf 14832836821) (lf 3326245)) (node (lf 10403094675) (lf 103916399583387) (lf 139103053766861) (lf 3318163)) (node (lf 1310870) (lf 56630151012359) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 32438747504683) (lf 12322848423588720623630) (lf 7852597337) (lf 835619))) (node (node (node (lf 13356032135) (lf 14630568026) (lf 13356032135) (lf 13356032135)) (lf 837768498751226002) (lf 48934106603545) (lf 3359035)) (node (lf 47830433718279) (lf 68723839311925) (lf 6376054863) (lf 3391851)) (node (lf 123705863938193) (lf 14027399367) (lf 110016824868412175078228012) (lf 12482723864)) (node (lf 129205167022219) (lf 53331750412305) (lf 139104127525053) (lf 123156980039726))) (node (node (node (lf 11476770955) (lf 16107044965) (lf 11476770955) (lf 11476770955)) (lf 16443220149) (lf 12765570287955625000986) (lf 3227973)) (node (lf 14698127515) (lf 4362592303) (lf 1859683) (lf 3359091)) (node (lf 1876137) (lf 99740291233316286277107722) (lf 13577380161132188991568) (lf 95667980976156)) (node (lf 15906218155) (lf 132505178595473) (lf 1056865) (lf 12483084346))) (node (node (lf 1187857) (lf 4362543145) (lf 53332555816989) (lf 3162451)) (node (lf 85837127537679366701088780) (lf 680003) (lf 1612345848116297766) (lf 3375485)) (node (lf 3825541159) (lf 7315497035) (lf 1666395641519685682) (lf 11678277678)) (node (lf 11812593830) (lf 50033618214931) (lf 3514795) (lf 16912449600)))) (node (node (node (node (lf 1335435) (lf 14630469718) (lf 1335435) (lf 1335435)) (lf 132503030800529) (lf 16443416725) (lf 3309863)) (node (lf 12013756563) (lf 103366643826842) (lf 139103322218701) (lf 3473761)) (node (lf 35736342732825) (lf 13826064583) (lf 129758144512202) (lf 119856431841296)) (node (lf 58827831894059) (lf 114363102478534) (lf 7047159865) (lf 16107044899))) (node (node (node (lf 40133852274697) (lf 138553095848026) (lf 40133852274697) (lf 40133852274697)) (lf 7852171315) (lf 48934106505241) (lf 3522875)) (node (lf 48929945346069) (lf 68723570810909) (lf 106390194929471084095537184) (lf 3539307)) (node (lf 352291) (lf 15638077641) (lf 132507057873069) (lf 704536)) (node (lf 8633913990596238000266) (lf 62128917192777) (lf 139104060407996) (lf 128654538260526))) (node (node (node (lf 13624500363) (lf 16913309820) (lf 13624500363) (lf 13624500363)) (lf 1515687) (lf 121510733439131) (lf 3211591)) (node (lf 120407060603019) (lf 35738356162593) (lf 1876069) (lf 3506547)) (node (lf 1026919682631073954) (lf 120410282221707) (lf 132507057660081) (lf 113260167282716)) (node (lf 15906349229) (lf 123709085524113) (lf 8657838145) (lf 138550948364346))) (node (node (lf 936836693155217544) (lf 1531963) (lf 68725718605853) (lf 3359063)) (node (lf 121506840682651) (lf 1745097) (lf 7584161895) (lf 3539325)) (node (lf 7046832169) (lf 7315628109) (lf 7852679253) (lf 1335360)) (node (lf 35737416622121) (lf 102158438020455122562727954) (lf 3522833) (lf 1876035)))) (node (node (node (node (lf 1006706695) (lf 835670) (lf 1006706695) (lf 1006706695)) (lf 32439150206995) (lf 52232775721031) (lf 3457327)) (node (lf 15944596496403) (lf 1548349) (lf 139103053652125) (lf 3342691)) (node (lf 53330676293661) (lf 1646665) (lf 1941613) (lf 128652524994576)) (node (lf 102816082665643) (lf 13893189830) (lf 1693423835615526968) (lf 16912449571))) (node (node (node (lf 109962438189190) (lf 128657893703776) (lf 109962438189190) (lf 109962438189190)) (lf 7852236853) (lf 6510288969) (lf 3408193)) (node (lf 50029725442067) (lf 103916399599773) (lf 123709890961617) (lf 3285391)) (node (lf 1400995) (lf 8560262142083443769480) (lf 139104396091565) (lf 1875992)) (node (lf 3020251149) (lf 101553901350691461298487368) (lf 1056831) (lf 12482773050))) (node (node (node (lf 86321394720907) (lf 16912449638) (lf 86321394720907) (lf 86321394720907)) (lf 1466519) (lf 990912328639266970) (lf 3359055)) (node (lf 12550627467) (lf 70922862469153) (lf 958565) (lf 3408249)) (node (lf 10846892702916925472774) (lf 129207314768011) (lf 132506722107568) (lf 10469810204)) (node (lf 34637770711055) (lf 8855378520966094717072) (lf 3227907) (lf 14630469696))) (node (node (lf 3422724115) (lf 32439015923739) (lf 53332555702301) (lf 3490135)) (node (lf 8117414157133615939724) (lf 1876181) (lf 7584161833) (lf 3441023)) (node (lf 12416524455) (lf 15906480331) (lf 8389566517) (lf 704547)) (node (lf 62125695688721) (lf 1744981) (lf 3244315) (lf 933955)))) (node (node (node (node (lf 4764917767) (lf 16912449622) (lf 4764917767) (lf 4764917767)) (lf 11289920812058490978322) (lf 12617996333166656798742) (lf 3277107)) (node (lf 99516339626131) (lf 68723839311931) (lf 6510338135) (lf 3457383)) (node (lf 53330676293649) (lf 5973352521) (lf 59930564993069) (lf 10469212184)) (node (lf 129205167038635) (lf 44535523155985) (lf 14020102025498824900668) (lf 11677491246))) (node (node (node (lf 2885804043) (lf 835685) (lf 2885804043) (lf 2885804043)) (lf 16443154611) (lf 1794139) (lf 3522881)) (node (lf 10404224881745549475850) (lf 139100905906333) (lf 123709823844560) (lf 3457393)) (node (lf 1417379) (lf 58829979639883) (lf 9298240007367613317292) (lf 933912)) (node (lf 7315267629) (lf 123709085573321) (lf 8658067569) (lf 119859250413626))) (node (node (node (lf 43431850270731) (lf 16107061360) (lf 43431850270731) (lf 43431850270731)) (lf 35737953542169) (lf 1810525) (lf 3490127)) (node (lf 120409073868939) (lf 96718788228421268019740704) (lf 2007269) (lf 3506553)) (node (lf 11342766215) (lf 1053962173398212746) (lf 64329148424243) (lf 131951865233436)) (node (lf 97318524510375) (lf 63227757764691) (lf 3350935) (lf 835648))) (node (node (lf 3422773267) (lf 11584825526706189451290) (lf 123709890977997) (lf 3440987)) (node (lf 10738679958) (lf 56630151028807) (lf 128108407095464) (lf 9663873040)) (node (lf 12416524425) (lf 15906611405) (lf 138554908639444) (lf 15033172003)) (node (lf 62126769446953) (lf 7852499029) (lf 3178789) (lf 123159127523406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21960fb82010f39 0x219438281f50e11 0xe94250838490cb 0xb8c17484e490cf) (w 0x21ae134873c90d3 0x21b6096813309cd 0xe4a437c32d05f1 0xc9c1c948718732)) (q (w 0x21942a64873872e 0x21de379869890eb 0x1ce243cc4ef1069 0x1bcc31a487b8872) (w 0x21fe21c873c90fb 0x17a431f48819072 0x21ee43d88348c7f 0x1b62441c0b5051d))) (q (q (w 0x221e31c88858db6 0x222636c86db0d79 0x80416f488b8a9a 0x223e36d868c911b) (w 0x224e25988918db2 0x13bc2c848958b2a 0x17ac37885ba912f 0x226e37986f09133)) (q (w 0x12cc44ec5bb0d12 0x228643b86d4913f 0x1a24451c6f30c4d 0x214c1da8714914b) (w 0x22a62f2869e914f 0x226c36a48ab89d6 0x225c456c5bb1137 0x22c621c872e915f)))) (q (q (q (w 0x21ba459c35108a9 0x1bcc35c486f86e6 0x153445bc6f1116b 0x1b4c35848b98b76) (w 0x149e09e85270c06 0x225a45dc1a303d1 0x9a439c488b9116 0x22fe2188732917b)) (q (w 0x1d7a460c1f505bd 0x16ea461c82b08ce 0xbec1cb48c58df6 0x232614e875e918f) (w 0x1e72465c2fb0729 0x127c40748cd8592 0x128c41048cf893a 0x21d2468c8cf1022))) (q (q (w 0x63c0ed487589de 0xb1c162879a91a7 0x235e21488b091ab 0x153246cc10b0966) (w 0x1ae416f84b30b1e 0x41a46dc6350d12 0x1b8c30d48dd824a 0x4f410f85ff0c37)) (q (w 0x237e14f82d8843f 0x7c60f884f70a91 0x23862cb88890a91 0x238e2de851909de) (w 0xc9c18883bd05f1 0x220e14b88828623 0x23960e281c70b55 0x1f9a473c8a30c69))))) (q (q (q (q (w 0x23a63eb87d90902 0x1d72475c52b0aa1 0x23b63a9874f06a2 0x1304261840110dd) (w 0x143a477c45b08b2 0xaec3db48f18a56 0x1bac34548f38fce 0xf0c26248f58dd2)) (q (w 0x23e63bc801291ef 0x1a4247dc2c505b9 0x23fe31e88fd8d26 0x131232ec6c10cb9) (w 0x1a4c32f4901879a 0x1ba437586368cbf 0x4a482c2dd1207 0x19ea483c0cb019e))) (q (q (w 0x242e34489098de6 0x18a22f3c5e70c59 0x179c341462d8dd6 0x1f0415d883c8bcf) (w 0x1dac48387be921b 0x1df63be8012920f 0x241c06880c9019a 0x243e48486e6920f)) (q (w 0x244641784a3103d 0x4a489c7990025 0x1e0400949158ede 0x1dae3b58012922f) (w 0x193248cc0c10186 0x246e30382eb0bbe 0x122c48ec3bf05f1 0x247e26084c5091e)))) (q (q (q (w 0x16ea48ec47f1239 0x122c17c46f78dee 0xd4c3e94921891e 0x1294253880e9247) (w 0x185e2f28616924b 0x249e25084a71021 0x24a63ec849f0fa9 0x1f4c495c3bb05f1)) (q (w 0x128c412492d8fba 0x364009492f902a 0x221c2ca493181aa 0x137426f85a89267) (w 0x24de36d8672926b 0x1b54337c6f30cdd 0x24ee36086f89273 0x196a30cc5e90c31))) (q (q (w 0x121c17c493d926e 0x25063378688927f 0x53a4a1c6eb0dd1 0xbaa4a2c8150ef2) (w 0x137c2d549478c86 0x1e640a7494989ba 0x9640f44799909e 0x4f42ef86069297)) (q (w 0xbac119864d0bbf 0x25361a9845a8c0f 0xb724a7c08d08b1 0x36c084495191fe) (w 0x1f0424f87bc92a7 0x35c069877c92ab 0x35c084495781b6 0x2ac06a810292b3)))))) (q (q (q (q (q (w 0x195e379865692b7 0x257e1c4895d8d12 0x19c433ec6eb0cf9 0x1f624b1c44712c3) (w 0x19d24b2c5c90b8e 0x107c4b3c4e91152 0x25ae1a9845492d3 0x209a4b6c3130729)) (q (w 0x1d8a4b7c85507ca 0x1bc24b8c29f053a 0x1bc62dd82dd10fa 0xa743ad487d855a) (w 0xa743e649738f8e 0x6840f449758ec2 0x1f5c1f287e492ef 0x1d1c15687b492f3))) (q (q (w 0x25f627784e892f7 0x4a3b3c7670025 0x132441b47758eea 0x26060d081e492ff) (w 0x58a188c3110aad 0xcbc27f4163826a 0x1bea4c1c5550aa6 0x88414646fb8d26)) (q (w 0xcb41998556930b 0x26262f286be930f 0x20824c5c4290f45 0x26363aa883d08de) (w 0x263e26e837b0a7d 0x264617782f307b1 0x79a471c8e31069 0x238c0f5824f849e)))) (q (q (q (w 0x238e24f825d0862 0x1b544c9c6f30d49 0x151c4448596932b 0x127c4718732932f) (w 0x2666128810691c7 0x4a412880c70211 0x2664127899b8416 0x20f441b88e31072)) (q (w 0x9f2471c8d1093e 0x9f24cec5eb0c4e 0x1f043aa82a3031e 0x16e405a80db018e) (w 0x26861288108933f 0x20ea4cfc627133e 0x17ac36a85950ada 0x16d43998431133e))) (q (q (w 0x20dc41e88d104ba 0x238e24f88e30f4e 0x1b2a4cfc1f305bd 0xdcc1ae49a38db6) (w 0x1a924d2c395072e 0x238c40848b5916a 0x1bce37986c6934f 0x155c2a9837b0a79)) (q (w 0xd6a4d4c1470302 0x26ae22c845d06ea 0x93a4d6c225051d 0x36c0d781b10386) (w 0x4dc46889a10096 0x7944cd89988363 0x63c28c87a31036 0x189c374827d0b46))))) (q (q (q (q (w 0x18d431b85eb0bc2 0x25c408b847905b6 0x36c06389550ea2 0x234440f88191252) (w 0x238c12e85b90b6a 0x6c605a81b1134e 0xa52127c17b0421 0x6c44d048e38496)) (q (w 0x168448182da8363 0x45c23c82ad1333 0x165a4cdc5b90b6a 0x22d428449a78daa) (w 0x178c37648b58a96 0x14f22f1c6d90b42 0x13bc4cb46d989ba 0xa3a4cbc5b50a32))) (q (q (w 0x1b5a4d7c23b0482 0x239c13d46d79286 0x1cba4d9c2db1363 0x7140d649b5823a) (w 0x17424dbc28f052a 0x142ff89b98dc6 0x6240c889bb827a 0x26f62b785948323)) (q (w 0x1b524dfc6eb0d91 0x54427549c18de6 0x158c10a841904b6 0x106634c86c70aca) (w 0x1a6a34cc2690e65 0x96a34dc6c90dd6 0x174400246c7842a 0xc9c18945d18ba6)))) (q (q (q (w 0xd4c2e9c3970726 0x2ac00946c9800e 0x271636489c3815a 0x250c35d49c78212) (w 0x272e01283949393 0x253e06a894f0211 0x159a4e6c15104b5 0x70c0d749cf8ada)) (q (w 0x57c113825a93a3 0x146441c8983028a 0xb742cf81eb0a2e 0x1f0431a86e7053e) (w 0x35408585eb122e 0x41c20c80d901b6 0x15b426489c50212 0x20443ff883b106a))) (q (q (w 0x1e04419883d106e 0x249c0d885b90b6a 0x1cba0d8c92911a2 0x15b44cd841984d2) (w 0x79a4cdc49f103a 0x1d424e8c1e913a2 0x127c40f80c71336 0x23440d8899b9252)) (q (w 0x127c3bc87fb138e 0x6c649388d10362 0x274e09a813703d1 0x239c13e49d193a2) (w 0x275e06d845893ab 0x16822f4c5e90c5d 0xd44287462f8ada 0x276e051810893b3))))))) (q (q (q (q (q (q (w 0x4224cdc99b11a1 0x100c1f989dd8156 0x266c4efc45d08b6 0x6c446887fb06a2) (w 0x13324cdc49f0942 0x1b9a4f0c13b09b2 0x13428a49e39146 0x153c0f349e58096)) (q (w 0x279e0e381a9131e 0xe4c28a850f004e 0x249c3ff8351072e 0x266c3c081b113c2) (w 0xd441cb49e991a2 0x14544f3850e93d7 0x3644f4891693cf 0x23444cd80db01aa))) (q (q (w 0x155419783d493d3 0x27a44ef49ed8aa6 0x249c3ff49df91a2 0x266c46889df06a2) (w 0x127c3fd41b18362 0x23441a8899b8ffe 0x22442cb49df924e 0x13bc4d344b5896a)) (q (w 0xed40fb854c93d3 0x27c6277859693df 0x18ea4f9c52b0a21 0x15ac2d449f58bca) (w 0x5440c281e893ef 0x27ee01381e693f3 0x16e42da829d1365 0x27f60d181e49367)))) (q (q (q (w 0xb7c35fc9f50d7d 0x15ac14b85ac93eb 0x28061da854c93ff 0x4a2501c52b0b51) (w 0x12c22d4a05818a 0x145428781a90b4e 0x28260258104940f 0x36c00989fb0351)) (q (w 0x1b422d894f0d92 0x14c417c83d9090a 0x4dc26e85330a56 0xe4c19385150a1e) (w 0x121449f4a0b872e 0x282a506c455127f 0x23444ef81b113c2 0x249e493899a9417))) (q (q (w 0x127c48b499b9416 0x249a505c02511f2 0x36406a8a0b072e 0x23444ef8105020e) (w 0x10242c1499b9336 0x27de28b89f693bf 0x1b043554a0f8ac6 0x16a2509c62b1423)) (q (w 0x79250ac5af048e 0x79250bc1c7039a 0x16bc50cc1c50392 0x5d40f24a1b942e) (w 0x274402581e8943b 0x4c4e98766943f 0x1424509827c93a7 0x16a2511c18f1443))))) (q (q (q (q (w 0x1bac3534a258a2e 0x9f45098506944f 0x1e8c514c18f1427 0xa5c28b8a1f0992) (w 0x16b42d48027102e 0x36c20288f912aa 0x116c1f980b501b2 0x207449f8455129e)) (q (w 0x6c42dc8819102a 0xe4c19388d11336 0x28a2515c927072e 0x287c41a87a70992) (w 0x16a401382970a2e 0x101400989550b5a 0xfcc05a80d901b6 0x20ec22a894f08b6))) (q (q (w 0x1e044198837127e 0xe4c1938a2b093e 0x266c0d885b9072e 0x24a2514c92711a2) (w 0x1794315827d053a 0x13242858a2b8d56 0x20d451483390b72 0x63c0638755016a)) (q (w 0x266c41b8a1f0f4e 0x234408480db12aa 0x4c50580271076 0x249c1a98781129e) (w 0x4a2505ca2911a2 0x243415c853b078e 0xfcc20285ad0b52 0x9bc06d810508b2)))) (q (q (q (w 0x24364a788330b32 0x18ac13e80b5138d 0x63c28486ab0bca 0x14ec2a781e50f4e) (w 0xa5c28b81cf035e 0x6c42dc85ad0b52 0x28a41a983490672 0x20dc419878111a2)) (q (w 0x249c50583951336 0x10141f94a2d92aa 0x28ae5158508945f 0x6bc0f287a7031e) (w 0x16e428b85370a9e 0x28a41a983390362 0x20dc3c088d1124e 0x260a518c9551336))) (q (q (w 0x16bc16081430392 0x1d5405a88331462 0x15f45178459018e 0x282c1ca890d145a) (w 0x249c5148349129e 0x127c0d8899b11a2 0x1ae443c854c9463 0x7d413e86270bd6)) (q (w 0x286c3d38929031e 0x20dc0d885b90b6a 0x282c1ca83991336 0x25541608297124e) (w 0x1ae443c85469467 0x63c28486a50bd6 0x145c29d8a170f4e 0x28c441c8a330b5e)))))) (q (q (q (q (q (w 0x20cc19c85b50afa 0x2d44aa8399106e 0x28b45178459018e 0xd245058395121a) (w 0x127c0d8899b124e 0x1a964688a29129e 0xd2429d81490b05 0x20cc49388d11452)) (q (w 0x91c2c14a319336 0xbe41e08a310b5e 0xe544868a2d0d4a 0x28a41a481b11416) (w 0x127c41988d1124e 0xf041ca46a59336 0x1a9422889c6921b 0x249c468849f0f02))) (q (q (w 0x153c29d46a59452 0x249c06d89c68f03 0x271e352877911a2 0x249a505c4c90a15) (w 0x1a943bc88d1138a 0x28b628b85ae938b 0x9f42848a31852e 0x1a9e35386290b72)) (q (w 0xe540a787811429 0x286c0f2802702ba 0x6140c787a3143e 0x1e063bc88151032) (w 0x24a4519c41905b5 0x42c2dc85b5052e 0x1a9c2f08637020e 0x1de406a80130f02)))) (q (q (q (w 0x1144493834906a6 0x271408480b511a2 0x1a9440c89c712aa 0x6c451483391336) (w 0x16bc28b8a2a946b 0x4c3a88781146a 0x2d406a80c708a2 0x271c4aa89c50212)) (q (w 0xd4c35288190ef2 0x249c51483390692 0x266c0d885b911a2 0x1b2c36d86a88363) (w 0x9e2352c5630a0a 0x145c28246cb8bd2 0x1e0628b85508ef3 0x199a468c40d0b5d))) (q (q (w 0xfb432186678dc6 0x13bc25a492785d6 0x15b440644b5876a 0x247623e891c92ab) (w 0x12fa4cdc4c1098a 0x7ac0f349c58786 0x28a61a8845c938f 0x26da515c0d50ed5)) (q (w 0x22324dbc295026e 0x1c62446c5b90b6a 0x165a51ac7b103e6 0x7d451a4a378862) (w 0x219451a4a3983a2 0x27c62da89f0946b 0xa5251dc5190b45 0x36448a4a3d830a))))) (q (q (q (q (w 0x28fe22a845b0122 0x11fc17c83bf0725 0x9c51f8a4188fa 0x1f4c1a889290fba) (w 0x1f5425187d7094e 0x129c3e98351072e 0x290e3ea84a30fae 0x129c522c3970fa5)) (q (w 0x290422d4a478faa 0x1f5c49480271262 0x1f5425387d30946 0x29063ee876f148e) (w 0x1a9c2a585190fcd 0x18542f585e10d72 0x21940c781d90c26 0x5842dc85b50f3a))) (q (q (w 0xe541cc83c30fc6 0xce452187e102a2 0x2d401384a70fa6 0x1edc0928a4108a2) (w 0x128c3eb810901b6 0x24a401181070faa 0x1a9e2d787e68c27 0x184c49889dd0025)) (q (w 0x1f4c52083530ede 0x1f5425187d7094e 0x290601181088c27 0x4a2521c4530211) (w 0x14642a54a47818e 0x292e0a182c29493 0x24b234ec6db0d39 0x1152496c7d3077e)))) (q (q (q (w 0xa8c3a54a4d88fe 0x294620382f8949f 0x22d2529c1490425 0xb042d787e70a32) (w 0x50c0a288650a76 0xefc1e180390fc6 0x16d41ca80290732 0x1e740c786130fba)) (q (w 0x13fa45ac7b70fc2 0x29562a8855502fa 0x142428b85190fc6 0x9f431585e50d56) (w 0x295e3ee85b90546 0x16b428b82971441 0x102452b87e70b52 0xc341c682f9097e))) (q (q (w 0x27443ce818f116a 0xd441a487b70fc2 0x114406d81250e96 0x1f5c05a804d1262) (w 0x42408381230fa6 0x6c43ea84a70946 0x184c3b787dd0b72 0x102417c48b58672)) (q (w 0x288620484c09263 0x130a52bc1c90581 0xca417c4a598246 0x27064e0859494b7) (w 0x29763eb84a30fa9 0x1f9a52fc14304d9 0x129c3ea4a618b52 0x29960c787b694c7)))))))) (q (q (q (q (q (q (q (w 0x15240ec84e30a0d 0x179435c86150d56 0x18a431585eb0bc2 0xa8c28c827d0c4e) (w 0x21940c785b90b6a 0x1786218859489c7 0xe4c3e945e58ada 0x1e7230ac8b514c6)) (q (w 0x279c3f08a1f09c6 0x2d4309876f0b32 0x84c0f344e38f6e 0xb0429d8145140e) (w 0x1f9c2d485ad039e 0x1f7c4f087e309c6 0xeec1e283c3080a 0x31c3e9892d0e96))) (q (q (w 0x1f5425380d901b6 0x1dbc3ee845508b6 0x297430a88b50c26 0x184e2dc8a1289c7) (w 0x185427184bb020d 0x13243f044e38362 0x283c28246158fbe 0x18ae25f87d88c4f)) (q (w 0x270a45ac1a503d1 0x1f4c271876f06a6 0x1f5425187d7094e 0x28fc0128a448edf) (w 0x129c251876f0fae 0xe4a271c4e30faa 0x1f5c271847d125a 0x129c3e989290946)))) (q (q (q (w 0x24aa271c76f0faa 0x128c47c476f877e 0x1c8c00949298efa 0x17ac37385a28e47) (w 0x144dc86428bd7 0xbc016864385d6 0x2c4059809d012e 0xf3417c402f821a)) (q (w 0x13141bc84c09257 0xbb4179843d1373 0x1ff425187fa9387 0x129c40149e7924a) (w 0x129c47c4a07902a 0x246c09e4a0f8eea 0x130c19684c09237 0x28fe20485a89427))) (q (q (w 0x297640384a71031 0x298e38684a70e15 0x299e3d084a70f45 0x29a640d84a71011) (w 0x29ae3de84a30f7d 0x29b640780bd0ea1 0x29be40b84a3104d 0x29c63d184a30f49)) (q (w 0x29ce39784a30e61 0x29d640d84a31055 0xbe253bc1250209 0x12ba019c1470066) (w 0xed4259495192a2 0x29ee34986c294f3 0xe3a4d8c9b111f5 0x12042d64a7d86a2))))) (q (q (q (q (w 0x16ec44d859494ff 0x12ba540c56d1137 0x19f437a4a83913a 0x2a1e2dd8445150b) (w 0x2a2624e85c108ca 0x2a2e19d83410c85 0x116422a804d06b5 0x170c15682da951b)) (q (w 0x172449982da951f 0x14f61bf853c9267 0x9de28582770ad1 0x17ae22285eb0cf5) (w 0x19ee276856b0b21 0x12ca548c5190a09 0x190a549c41f1282 0x155a1eec3e707ba))) (q (q (w 0x165c1f3c1eb09da 0x24aa54ac26905be 0x73429e492b8792 0x1a0229ec5570aa2) (w 0x1114355c6ab0d82 0x224c2cb46c18a16 0x1122449c4ef0872 0x28740f44a9788ca)) (q (w 0x2a660268392943b 0x2a6e223890b095d 0x1a0c2b186930d9d 0x2a7e1348596953b) (w 0x14c42874aa18e4a 0x1a42552c34b1547 0x25741c2469194f6 0x14ac3da4a7b8966)))) (q (q (q (w 0x19cc44784ae954f 0x223e1d084b28ce7 0x2a0a554c439095d 0x5d40b14aab88be) (w 0x176c343860e955b 0x1394002816b02ae 0x1bec33b460f89d6 0x1bd42dd46fb8b76)) (q (w 0x2ac623c8a82955f 0x119c3da82bb0e8d 0x11945414ab388ca 0x1ba437586f4956b) (w 0x1bd62ce86e98b76 0x1c92326c64d05d5 0x1c9255bc79d023a 0x24ec34f4ab98862))) (q (q (w 0x1ec427784e50b76 0x24ee48185a28d3f 0xf5a33bc6930ced 0x2aee26084bf024a) (w 0x16ec14085e90df9 0x225c44485468503 0x2af63d687b109de 0x151a55fc2a30e8d)) (q (w 0xa8c13d4ac18732 0x1be637c85ba9587 0x1e72562c3c30725 0x10f425f4ac791aa) (w 0x2b2e48584b09593 0x1c9245bc8b70b75 0x1b545504acd84d2 0x13bc2724aa18f3a)))))) (q (q (q (q (q (w 0x1a3449b841c959f 0x191e32382ea95a3 0x2b4e2a389c90b39 0x18a631486eb155d) (w 0xce41c94ad584fa 0x2b661a5839295af 0x293256dc2f90ede 0x48c2604a4d869a)) (q (w 0x192e32582ea95bb 0x12ca56fc8910b21 0x1a4c341495f92be 0x2b8606f845c8d07) (w 0x1eb2571c8af0f61 0x2b8c3d6469f8d3e 0x143c027835895c7 0x18a413d4ae58a22))) (q (q (w 0x2b9e06d88d48c53 0x127c459847d0f4d 0x1ed2574c7a314e2 0x22742584aeb8b52) (w 0x2bb655c87a2913b 0x2a162dd8a85088d 0x2bbe26184070989 0x2b22578c3030709)) (q (w 0xc0c4334ac986e6 0x2bce1cc84b290cf 0x106a57ac15109cd 0x9a449949399272) (w 0xe641e2887495ef 0x89e09c822695f3 0x160a2bfc4df0afd 0x4dc0d4458389be)))) (q (q (q (w 0x6ae09b81aa8353 0x6b20d7c137035d 0x137c2c041ad826e 0x14ee26e853a8b03) (w 0x13ea27ec4db09f9 0x137429f44fb89b6 0x13fe26d84fe8a7f 0x13324efc4df13bd)) (q (w 0x171444b44cd8276 0x13e626984f8912f 0xd1a2bdc4d70af5 0x4c410e434785ca) (w 0x55e0968156843b 0x1492294c4d50a51 0xb9c1f7452589aa 0xfb617383ec87df))) (q (q (w 0x5620cac12f0329 0xb8c1854159825a 0x132e09984ca8617 0x7c254bc49d152d) (w 0xb1446f41f18b8a 0x29e62e58a7891bf 0x236210fc131043d 0x4bc0c848cf919e)) (q (w 0x127e24f8a928323 0x2542172c2e51515 0x128453d48d98b9e 0x29ee24e8ab492a3) (w 0x2a6a1eec2e707b9 0x170c43e4a8b893a 0x224e2e3889290fb 0x12d246dc5c911b5))))) (q (q (q (q (w 0x176c00244b58b96 0x17762ee80048bb7 0x122eac5d50009 0x176400245d78bae) (w 0x17662ff813c800b 0x4f22ffc6010279 0x181409e46018c06 0x8e63128238827b)) (q (w 0xbaa165c6310595 0x192417546038c8a 0xc96328832485d7 0x16ea1b8c65506e1) (w 0x1bac11c45bb8dfa 0x17ce36d85f28473 0x17ea192c6db0649 0x19042f745fb8d26))) (q (q (w 0x17d632085f48bdf 0x17c22fec6410bf9 0x1b8c30445f18dc6 0x182637186108c0b) (w 0x1872165c6e30595 0x1b942ea46118dca 0x17fe37285fe8bab 0x175a301c6e50c05)) (q (w 0x1b4c30045d78da6 0x187636986468c03 0x12306c6b70c19 0x1adc17540058d6e) (w 0x1896343866a85d7 0x192a2edc6870bb5 0x18cc31146318d0e 0x177631985dc8c47)))) (q (q (q (w 0x4a09ac1350025 0x4ec00941418282 0x4ae09580128277 0x4a09bc1370025) (w 0x4fc00941398272 0x18ce3b88012827f 0x4a320c7850025 0x1e5400946458f12)) (q (w 0x19263c880128c8f 0x4a325c7450025 0x1c0c00946518f1a 0x2e005814e8027) (w 0x53a007c00f029d 0xba426540118022 0x170c46f414f89a2 0x19562e388ce8997))) (q (q (w 0x25b2335c5c510e9 0x170453d4687800e 0x10b421286308d27 0xe641e5866a8d6f) (w 0x1b6e17d838e8da7 0x2bc2371c939112d 0x1bae3d086e5867e 0x1baa37ec67d0cb1)) (q (w 0x155a375c3990786 0x1b640e6814309fe 0x2b0a3a2ca550e07 0x278c2cf4771817a) (w 0x3c00581388f0b 0x1e3614e82da8f13 0x2a1a3c8c67d155d 0xc7c48d4795867e))))))) (q (q (q (q (q (q (w 0x219413482de90eb 0x233e39281250f3a 0x246a36bc6d7112d 0x168246fc4f109e6) (w 0x12c0d64939957e 0x3404889b692db 0x29ee44c863493c7 0x19f42d08883088d)) (q (w 0x220e44c8aaf0dce 0x1422543c8b70a95 0x289c2cf844b04ea 0x226455786e70cfa) (w 0x2a4e1a4839284eb 0x295254dc93d0715 0x25842254ab58a6a 0x155c0e686d8957f))) (q (q (w 0x73c29d4ac38aa2 0xa3a57dc5ad15e3 0x21942a54afd818a 0x177a57fc399078a) (w 0x30c0824b018556 0x2b4055813a9607 0x112c23583dc960b 0x17c08280b50892)) (q (w 0xe1c382830505fa 0x130c1cc83d3070a 0x151a583c7650f52 0x10c454a4b09916e) (w 0xb7a585c79d0e4a 0x24ec16e4b0d94f6 0x2c3e179843c9277 0x3dc04282450141)))) (q (q (q (w 0x130a042c10301ea 0x12441e580a1824e 0x9160b6821e81ef 0x2c4616f88870b2d) (w 0x15542a881eb09da 0x4400587669627 0x240704b15801e 0x2a1e28c8a86962f)) (q (w 0x12fa58cca350de1 0x3443cd4b0f961e 0x2a3c16d8747053e 0x43c06387469637) (w 0x2c6e1348b1b163b 0x494091897b1631 0xf6c22c4b198216 0x2c861e184c2963f))) (q (q (w 0x25ec35d89430b41 0x145c572879d15f2 0x13bc56985190f5e 0x11f4246845f0f62) (w 0x122c3da87b30ada 0x27843d687ab05f2 0xc1c1c446bb8732 0xfac1724ad380c2)) (q (w 0x1bf637e84449647 0xcec05b842d0c85 0x1114223841b0682 0x2b4c3d183e50606) (w 0x1b9c32b866f1212 0x12943ce897b0b42 0xf0c1e987a10e0a 0x1e7c3d483990d76))))) (q (q (q (q (w 0x1d1c22f83f70eca 0x15b423e87a5091a 0xbe424587b50f66 0x164a35dc7ad0f56) (w 0x16843768885159a 0x123422f879d12f6 0x122c3da87b30ada 0x1ec427787ab05f2)) (q (w 0x243c2234ad38f5a 0xc0c218841a964b 0xce41c987a10e4a 0x1ecc3d183e5088a) (w 0x1b9c33789090f5a 0x117c52a85170b3a 0x1ecc2b6847d0f4a 0x1eac17c848b0f6a))) (q (q (w 0x2a3a593c6bb15a6 0x145c134859d1206 0x42c52a87250f3a 0x2b4c59385b9098a) (w 0x1d1c203845f0d76 0x1ed43d9856d091a 0x1aee3d582f90916 0x17aa481c6e90b41)) (q (w 0x1a82569c519067e 0xc0c27284450d06 0x29ec16d46a1867e 0x2f459285a0964f) (w 0xa8c4814b298546 0x158c281859c9207 0xd72281c943088a 0x2cb61c98b2b8d0e)))) (q (q (q (w 0x16843b8855f088d 0x26fc10a85668abf 0x1d9a3b8caaf1106 0x19aa441c0ad0156) (w 0x2b3416f4b2f9312 0x2cce20285ac9663 0x168255dc6bb1575 0x15b423782ad120a)) (q (w 0x14fa59ac113120b 0x143c28a8b37838e 0x2cee35d84c09673 0x4942cb88890cd5) (w 0x10c4277879d04d2 0x2cf639287ad0f46 0x1ae416e8a3115fd 0xf1443288990c6a))) (q (q (w 0x1ec41cc8b3c9463 0x2cf635d84bf0982 0x26242d485170a8d 0x106c2b686750f6a) (w 0x1b8e27783030dc6 0x2cfe2b685191579 0x41a5a0c2691501 0x262457c4b438146)) (q (w 0x1b8c2cb87a10dba 0x1e7413487ad09de 0x2bbc1cc83e50f62 0x1c9420484230d76) (w 0x1eac17c8b3d0f46 0x178c2ca46e38f66 0x15b423782ad0bc7 0x16b414b8b26968b)))))) (q (q (q (q (q (w 0x18fc14b82e0968f 0x165c3da86e10b5a 0x4942778b4510ca 0x42c3ce87ad04d2) (w 0x1c9437181230e8e 0x1ec459e84230812 0x1ecc35d87ab05f2 0x1b8e4df85628dc3)) (q (w 0x1ebc2b68aa715c9 0x197436a86eb0b2a 0xc0c20d86750cde 0xf0c26687a10f5a) (w 0x1aec3ce82690986 0xf943928423087e 0x1bae3d987ab0f46 0x2cea553cb470f69))) (q (q (w 0x1d1a375c6e10dd6 0x1e741348123168a 0x2b9259dc7250862 0x1b943d78b3d8a56) (w 0xc0c20d86750cba 0x12fc1cc84cd0f5a 0x1c942188b3b0f6a 0x27143d0843f0f56)) (q (w 0xc0c3d64b4787ca 0x18c43594b498836 0x13e25a5c1c10a4a 0x1e8a27cc5ff0d46) (w 0x1a8e3d986bb168e 0x106c2828a110ce9 0xf9419f83030992 0x2d1c59687a0968f)))) (q (q (q (w 0x145c29587af0f5a 0x1aec59d87b50b52 0x1024211843f0f66 0xbe435187a3097a) (w 0x2d0455346a38f56 0x1a8c3754aa784d2 0x2cfc3d846a38dc2 0x1ebc28b89d88dc3)) (q (w 0x15b426686e1157a 0x1c9421883990f56 0x14ec1a8845a8dc3 0x29fc2d481cf01b6) (w 0x275c20286e10f6a 0x49425f83d70f46 0xbe43d984c1158e 0x41a370c6bb0f56))) (q (q (w 0x265454846eb815a 0x26562b684c9112e 0x100422c8ae70f39 0x1eac17c86e113b3) (w 0x1b8635187a50d76 0xe1419c80db08b5 0xf6c20d86750cba 0x1e8c218830313ae)) (q (w 0x1e8456383990e4a 0x27643d689c5097e 0x1aec3d582f90dc2 0x2c6a370c6a30f4a) (w 0x28c458c49d994f6 0x2aec08587b10f3a 0x28c635d84c1097e 0x28c255dc4530725))))) (q (q (q (q (w 0x10c457b4a318dc2 0x48c4bd8abd8e4a 0x2c6608585990ada 0x16a414b856b1579) (w 0x2c643da852b0b5e 0x27143d98a8d0f3a 0x2af635d84c10216 0x1e743928431154d)) (q (w 0x1eac17c8abd080a 0x1aec260810b0f66 0x1a8c3d28a310f46 0x15b45714a318dc2) (w 0xa5c58e8b26957b 0x9a44ec87b514fe 0x102439284590f3a 0x1e943708a310802))) (q (q (w 0x1aec3d582f90d46 0x262457c87ac8d47 0x1c94134888d0c76 0xf143d887050f3a) (w 0x13040858a67138a 0x289428246e1897e 0x18d42b689930f6a 0x26cc16d89330aba)) (q (w 0x42c3ce8269053a 0xce42dc87b30dd6 0x1ebc3b3879b0e8e 0x2d406d80d5018e) (w 0x1164574896b0e4a 0x10245388a6708aa 0x1a8c37084230802 0x1a8e35d87ab05f2)))) (q (q (q (w 0x1e7414f8acd05b5 0x1aee08588990c6a 0x1ed2370c46f1651 0x148448d496b8ada) (w 0x46458645218a46 0xab457b452384d2 0x289657d85a893b3 0x28c619c80b508b5)) (q (w 0x1bc2566c3511671 0x2f42af4ae9853e 0x1afc2a6455f88de 0x15b45754af985be) (w 0x21945984aeb8ad6 0x2c3612385ae95f7 0x165258cc2470b05 0x12fc36a837b15d6))) (q (q (w 0x1e74247866f04d2 0x2cec18187b50836 0x1e8c3d6843107ca 0x1ecc35189b90e4a) (w 0xa3a4dcc7a50f42 0x1112575c0b5042a 0x270c3514a9d953a 0x13b445685909637)) (q (w 0x2c762b6852d0aa2 0x2c662d48b190b5d 0x2c52593c3750a1d 0x45c46c4b158f56) (w 0x1e8c1f28b4891b3 0x1ecc3d086f7126e 0x125c17c4b298f4a 0x7242d74495892a))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c4c58b28892f 0x2cb62ef86b49653 0x2c5251fc407147d 0x2c62106c20f041a) (w 0x47416d4b39947e 0x2cfe28c859c9677 0x10fc25483811651 0x149635885249653)) (q (w 0x1542358c33f0f5d 0x154a5a4c32b064e 0x15ea5a6c555065e 0x15ee2c88597046a) (w 0x2d3e29585351519 0x5c0ab4b518702 0xc941c484e902d2 0x183417583a109e2))) (q (q (w 0x5e34e879f0f52 0x18c409e82ab0f39 0x167c0b884f10462 0xfbc2b68a810b22) (w 0x1ed423a80170cd2 0x1e7c3d4851716a2 0x221422f87a50eca 0x231432f8aaf1286)) (q (w 0x107c03e83f907b6 0xc0c37b89370836 0xda41b2838482d3 0x154c10683d48557) (w 0x2c6417782f30aa2 0x15ac123859109da 0x1772106c5af0b52 0xe14382804100c2)))) (q (q (q (w 0x15441cc83d10712 0x2952175c7650f3e 0x1772192c7ab0732 0xe241c280410032) (w 0xf44175832487a3 0x262c20f841b00fa 0x1e7c3b287a30606 0x164427684f10c9a)) (q (w 0xfbc10687b50ada 0x5a415580170cd2 0x106c20f83f900fa 0x231449b88850cbe) (w 0x1e7c3d483030dee 0x117c59484a90702 0x4f200bc98b0f46 0x1f41f7416984ce))) (q (q (w 0x19b2106c41b083e 0x107c03e83ef07a2 0x5c3d6407d8836 0x106c2ad807c802f) (w 0x1eb418188970d3e 0x1e8c59487650f3e 0x221449b83a51316 0x1ec4462865f0dee)) (q (w 0xffc571407d802e 0x5e4c5801700fa 0x15942b1808307d9 0xe14020834680fb) (w 0xd9428242eb8712 0x2adc541432586de 0x12ba00bc017068f 0xf462d0836591ea))))) (q (q (q (q (w 0xfb616d88ff095d 0x5a1f7c56d167d 0xd5c22d40179316 0xae40d6460d81be) (w 0x2b442574669852a 0x1a7e14e88d88cdb 0x2366196833311d5 0xa4247fc3330aa1)) (q (w 0xb7a568c1a7019a 0x2441f94b298c6a 0xd345268b3f88b6 0x1d1a526c2f308fe) (w 0x15b422f84831206 0x1e72481c0170f4e 0x12fc21187251682 0x5c3d387ab1256))) (q (q (w 0x2ae45714b4185de 0x293435189031682 0x15b43d180170f4e 0x2c72481c7b50f66) (w 0xe041e489b90846 0x26e600b87a70d46 0x5c3d381231635 0x2b8e49584c29573)) (q (w 0x1e9c0918a131571 0x15b43708747002e 0x1e8c3d283e50f6a 0x111c13985a09573) (w 0x268c33e89430ace 0x2ae422f86f7155e 0x1e8c48187a507ca 0x240e3da87b30ada)))) (q (q (q (w 0x1eac17986bb15c5 0x1a8a35dc0170f4e 0x1e9c3d986bb1682 0xa7c3ce46bb802e) (w 0x1aec3d885190b3e 0x2abc4a187b30ada 0x120c49c46bb8f5e 0x5c3d386bb08be)) (q (w 0x2abc4a187b30ada 0x48c58387b08d77 0x9d422f87470a32 0xf9419f87950dc2) (w 0x19f432f86bb0f4a 0x240c3d78aaf118a 0x15b43d180170f4e 0x9d63cd87b50f66))) (q (q (w 0x1a8c3d98a4d1371 0x156235dc0170f4e 0xf2458745598a2e 0xf943ca49038d46) (w 0x240c22f847f0f4a 0x1e9c35186bb0f5e 0x1aee3d987a3002e 0x1e72481cb410f65)) (q (w 0x2abc4a185a112f6 0x1e9c481845f0906 0x1aec3d9856d002e 0x2a9c39249038f6a) (w 0x12fc08584230f3a 0xf3417787ab15c6 0x1dc249cc0170f4e 0x1e941f2893908be)))))) (q (q (q (q (q (w 0x1ecc2b687a31206 0x9d435d82ef0afe 0xc0c20d42758f6a 0x1aee2c585a08aff) (w 0x1ed439284311579 0x240e04989e28ee3 0x1ecc3b8c7710f45 0x7ec09e427584ea)) (q (w 0xf341e486a29273 0x13b42ac49b9897e 0xdec1798b188ab3 0x278e50984c30d46) (w 0x1084212830505c9 0x2dc08180a3083a 0x19f42238445016a 0xf9437b8aaf126e))) (q (q (w 0x1e8c18b87650f52 0x124c24087470f4a 0x1eac4f1845f1242 0x1ecc00b87a704ea) (w 0x18c42b8893893c7 0x13d44de889b05be 0x1e74550826909ee 0x42c3b2879f0f52)) (q (w 0x18fc37b88851132 0x24e621187250b76 0x2cc2526c5351631 0xd6c22d4aa18c7e) (w 0xfcc00680911573 0x15ac44d4abd951a 0x108c3928aa704d2 0x1e9c3ce810b1372)))) (q (q (q (w 0x49457d49b9802e 0x26e43d885bb0c7e 0x1ecc00b87a70f3a 0x2b924dcc9e30216) (w 0x1e8a553c52b13c2 0x1e9422f879507ca 0x5c3d389b90902 0x1e9a57dc7b304ea)) (q (w 0x18fc0858017119e 0x1ebc55387b10b76 0x26e4247848115f6 0x1e9c13a838113c6) (w 0x18fc5854017802e 0x27fc16d4275910a 0xdfc59b48cf9136 0x14124dcc50f0a2a))) (q (q (w 0x48408249e38b36 0xce44f1856293ff 0x31c22c845b07b6 0x189a4f1c4790e8e) (w 0x116422d83db0672 0x2bee296850e8c4f 0xb6a583cb3f08a9 0xa7c47d4b0b853e)) (q (w 0xd361a68aa29637 0x2a8e29982b90b5d 0x6562ec86090329 0x182637b89a30ac5) (w 0x1a8a15fc2bf0b5d 0x23aa58ec2ef05e6 0xf845914b319256 0x12bc485844887c3))))) (q (q (q (q (w 0x15fe1f2857e9647 0x11a43214b378df6 0x2d060e785ac967f 0x16aa5a8c37905f1) (w 0xce436d4b538a6e 0x157e151855e8db7 0x2b344dc82f3160d 0x2d562008b069373)) (q (w 0x14b417c4b579166 0x2d6e1a48b0696b3 0x13925aec1c70351 0x2d8617d8b5f8992) (w 0x2d8e20684051165 0x2c624dcc3511371 0xe4a298c2f90a62 0xd2c57d4b6586aa))) (q (q (w 0x22cc55d845a95f7 0x231c20d4b6786a2 0x231e1a888b307b6 0x12ba5b4c66f0835) (w 0x180c32748919122 0x7ec0ff85de8c9f 0x1e9c4c5834696d7 0x2db6115821e868f)) (q (w 0x1542528c37514a1 0x28fc17c4b6f86ee 0x4125b8c52b11b2 0x2dd61cb8b73809a) (w 0x2b0a381c3770e05 0x1c0c52a4b6f96de 0x22b645685968e07 0x1b4230fc61f0439)))) (q (q (q (w 0x10a425946d18c62 0x1a2433788c696ef 0x2d9c1cc87a70966 0x5c3d0834708be) (w 0xfc61f88458918f 0x278a0c9c1930a15 0x13245578a27137e 0x31c22d83510f5e)) (q (w 0x1e9422f84790e8e 0x1e843d3834708ca 0x1ed43d987ad002e 0x256060809493c7) (w 0x1b3a56fcadf0965 0xe644654b678cee 0x19dc2598b798836 0x1e8444c88c50d12))) (q (q (w 0x1e8c1f287a7002e 0x29325bdc7a50f66 0x10a45bd4a4d85e6 0x227a5bdc7a70f46) (w 0x15443d84b7d8732 0xbec27284ed0a86 0x14141cc83950a2e 0x1a24513869d0966)) (q (w 0x132444c8aaf0dee 0x115445983390f5e 0x1e841a3845f0f4e 0x1ecc3d68b7b002e) (w 0x189c1cc8aba96ff 0x1a2451389bf0966 0x1ebc2648899155e 0x2dec46387a29577))))))) (q (q (q (q (q (q (w 0x117c3d38b7f1576 0x1e845bd89e3068e 0xd1e3d987ad002e 0x1e9a463c37b05f1) (w 0xd1e1a3898b9316 0x16b42d4837b15e1 0x2aee13085de93c7 0xb7a578c2f30a75)) (q (w 0x18d425985970a8a 0x1bdc44c88fd110a 0x1a442a64545918a 0xe52348c3b514f2) (w 0xf9420e4b7b861a 0x406060810096ff 0x15325c0c3e50835 0x2adc1a34b8389de))) (q (q (w 0x15b449943478f4e 0x2c743b78a58956f 0x1eac00b87a1068e 0x2e1e0558102970b) (w 0x2e1a4f4c89913d1 0xca41ca4b898182 0x124435184c51717 0xd1c58e876f170a)) (q (w 0x2e163d580170f42 0x2e3622289610841 0x2e161a381231709 0xe5417d86fb1701) (w 0x148e2918724971f 0x1dbc2118b8f0f45 0x5c3d08347163a 0x9f25c7c7a50f56)))) (q (q (q (w 0xdd41c945e78bce 0x1dbc5c784bf0936 0x5c3d087ab163a 0x2b0a5c2cb85068e) (w 0x1a8c199832914fa 0x29f63d58b1d0ede 0x1dc453e847f16b5 0x5c3d08347163a)) (q (w 0x9d43764a7d970a 0x2d2428b859d0dde 0x2c743b78351071e 0x9d62b6810b0f56) (w 0x13942b184150b21 0x1bdc34e89a3110a 0x14f43d684ed0992 0x1e8c2b682750f5e))) (q (q (w 0x117c23f86a30ee2 0x2e1453e84c5097e 0x1e841a38b1d0ede 0x1ecc3da87ab002e) (w 0x1056490853084eb 0x49438288650a45 0xd8449c45238f3a 0x9d449084c30d46)) (q (w 0x1e843d58b1d0ede 0x2e2c3d88347002e 0x1e841a38b1d0ede 0xd863d987ab002e) (w 0x1eac35189211499 0xd845c5834704ea 0x1e841a38b1d0ede 0x19321b0c7ab002e))))) (q (q (q (q (w 0x16ea298c21d0c46 0x1312311c10b1542 0x2c743b783610a46 0xd1c00b87a10f56) (w 0xcac1ca45238f62 0x7ac311879c8ee3 0x148c1ca832b0aae 0xd8426284bf1242)) (q (w 0x5c3d08b1d0ede 0x5e1a382750f56 0x1b9213ac56b14fd 0x19c21a3c33f0dfa) (w 0x24c1f943618dc6 0x5c2e4879c8a47 0x188e24089c4802f 0xf42371c47907a1))) (q (q (w 0x222a08ac479022a 0xf8c10e488b89de 0x186c0a785630aca 0x14842ef85d90d2e) (w 0x16dc2b685e2829f 0x15dc2ba852087c7 0x13dc27a814e8aef 0x225c15882af0546)) (q (w 0x16841f7859d0b22 0x1a2437985b70ada 0x1a34442868b1286 0xabe05e8446829f) (w 0x144a158c42b0f45 0x68414843ef834a 0xdb41fe86068d2f 0x3ac074816d037a)))) (q (q (q (w 0x99c118813c837b 0x68c14a436d8382 0x181e0d3829487fb 0xfb249cc4391505) (w 0xb6a1f6c43904d2 0x176253ec261054e 0x2c6a550c1ed03de 0xbe25adc29f13aa)) (q (w 0x14a2248c491091a 0x119c34f4b8586d6 0xa6412f82da8d3f 0x7b40f7813c84bf) (w 0x2e4611e8294971f 0x2a2a5c9c48b0b5d 0x82c0f24b9588ce 0x2e660d18290972f))) (q (q (w 0x258a5cdc20503c9 0x87a4b1cb8107ca 0xd445ab421f8106 0x116c048845496af) (w 0x2e7e10581e6973b 0x3145d0c1230209 0x269e33789a69747 0x25425d2ca130879)) (q (w 0x242c2224ba7874e 0x2a6c2bf490b895e 0x2afc2bf4a9b8606 0x258420d4abf87ca) (w 0x102421e4ba98896 0x14441bb83589757 0x1b442bd4bad8a2a 0x1b461e284c28af7)))))) (q (q (q (q (q (w 0xe4c1ca837514b5 0x7d42778b1094b7 0x165c45084e89623 0x16ba450c26909de) (w 0x15525d7c1c9039a 0x10142c14bb18392 0x2ed60bf80389767 0xe3a5dbc93f08b1)) (q (w 0x145c2834bb98782 0x1a6e34d85629777 0x260a5dec2970b55 0x23ea5dfc143040a) (w 0x8f416149d593aa 0x94c14a4bc18392 0x22c09c4bc383d2 0x116c2018b508117))) (q (q (w 0x7a2193c32708ba 0x23ea5a8c137026a 0x1c425e2c29d0226 0x7d40f98839078e) (w 0x14545ae850e978f 0x2f2617d84ea96bb 0xc9e1cb83270725 0x142a5e5c0d90209)) (q (w 0x54c4dd4bcd9422 0x19c094415382aa 0x16ac1bf849882ab 0x13242b14bcf8b5a) (w 0xb8c327830a97a3 0x193e4df85668617 0x26ea5e9c61903b1 0x142a5eac2e909a2)))) (q (q (q (w 0x15b42c94bd78672 0x2f6e2b6859c97b3 0x2f7606a808d0211 0x2f7e063848908b5) (w 0x2f8605680ab11f1 0x116a334c669051d 0x2b8657083f30806 0x2f840844be386a6)) (q (w 0x2f9e20183f297cb 0x2b0a486c30d1219 0x2eda5f4c3c10ee2 0x2cce17784851666) (w 0xeda5f5c3c10625 0x16ba1dbc6030cc6 0x23ac1ae45398a72 0x15b427683771222))) (q (q (w 0x2b142ca85971626 0x18e453a88850786 0x9a421882df1622 0x16e42da882d14de) (w 0x7cc539810b13ce 0x6c4092870f09c6 0x132428346638946 0x13145778a5a9627)) (q (w 0x2fb60d883c50da2 0x2fbe05680ab1251 0x2482331c663020e 0x261c5ac4bf19716) (w 0xefc1894b598aaa 0x2fce0d88393072e 0x28da5fac00706aa 0x18e44428a378b6a))))) (q (q (q (q (w 0x42c2dc85b505be 0x49438781f314e6 0x13b40d884e30946 0x2fe6195831297ef) (w 0x2fda5fdc5190b3d 0x2fde2718a7304d2 0x1424282818917a9 0x26c04b802d0f02)) (q (w 0xce44ed80b10166 0x20a453a8bf31532 0x29bc5fa84ef09e6 0x198c01d80070ef6) (w 0x2fdc091875313ce 0x17cc31a89930862 0xb7c31c8885146e 0x1c3c0f9810b0b6a))) (q (q (w 0x128c13485b9024a 0xb60d88a7309c6 0x145c2bb85a91221 0x29d427b84f515fe) (w 0x15ac01683c30976 0x22144c48a370b2a 0x9a416f86390c76 0x1c3c53981f30862)) (q (w 0x16d4085812509c6 0x1dec41181b10b72 0x279c0e884a30fda 0x4140268bf2805b) (w 0x279c331802d000e 0x6261948312805b 0x2fbc003831316e9 0x279c0d883bf020e)))) (q (q (q (w 0x2a64012877c877f 0x41404483bf072a 0xefe4f384a3020e 0xddc10985af0e05) (w 0x96c1ae817b06ea 0xa2414381a3032e 0xc3401381e903ce 0x4241ca839312ae)) (q (w 0x16d413482da89ef 0xa74539810b0b72 0x13dc3a984e314d6 0x48c49789e7024a) (w 0x128c5f781b1077e 0x14422bbc02d14e2 0x126c4758213142e 0xd740f281b1097e))) (q (q (w 0xbb41778329098e 0x29bc1898bf909d6 0x6140f48a1d02a2 0x18d4451887704fa) (w 0x38414e80090aee 0x42405a84f714d6 0x49449785b917de 0xefc27181230ea6)) (q (w 0xe5417d83930362 0x128c01689e714e2 0x13c4a5810889ef 0xe4c27b804d0aef) (w 0xb64f3802d14e2 0x10c416f888713e1 0x13de2dc85b504d2 0x804539810b14de)))))))) (q (q (q (q (q (q (q (w 0x279c01683c314ea 0x138c25181250e1e 0x26ea016c1b1077e 0x3a2028c05100aa) (w 0x159202ac0b7012e 0xddc28a43bf8992 0xc0c1c445f38a22 0x1e061d2870a8cc7)) (q (w 0x15324ddc30f0051 0x1a4c3eb49f18752 0x2184558875e942f 0x29ae1568754946f) (w 0x1442538c0c50205 0x3bc24d4aff8a5e 0xa425bac4bf098a 0x1b2c2dd4bd581b6))) (q (q (w 0x13a40eb88988d97 0xc0c32b88770712 0x119c565844883af 0x191a565c5b90b6e) (w 0x2fce426800f0016 0x1f14007800b0ed5 0x4dc09a81e297eb 0x2a2a5fbc00f0016)) (q (w 0xf945454bfd8852 0x300619f87c897ff 0xa425fac01117e9 0x445fb4c0381ae) (w 0x30160cb81e497ef 0xfd6227840307e9 0x113e2d5840d0b05 0x4448a4c078b5e)))) (q (q (q (w 0x65c0d0800b1813 0x3c6044c0b8fba 0x1b62604c7dd0016 0xdee2a9855706f6) (w 0x303619f83a71595 0x1f52607c8910b29 0x35c48a4c118852 0x24c22e4c1381a6)) (q (w 0x233646687b68127 0x30563ef83030fa9 0x1b82266c4cd1759 0x9041464c1787ca) (w 0x5ec0bb81e29833 0x14cc2278aa282ef 0xf945fe444f8572 0x22ac3404bfd8b6e))) (q (q (w 0x234646885829837 0x27425a0cb410b51 0x2da260ec1e90336 0x14dc5df4b698606) (w 0x66c2998510983f 0x65c50c82908a67 0x8ee11d8c189843 0x20222c0c8d10b01)) (q (w 0x1d8a468c3a7076a 0x1efa60cc46508ce 0x1eec3838749181a 0x35c06c8c238f92) (w 0x3546114c25816a 0x255a611c0b501a6 0x1dd4325876b181a 0x309461180130ca2))))) (q (q (q (q (w 0x34c48b4c0d816a 0x260a611c7c101ae 0x12ca297c14b0a5e 0x16e42db8a790f02) (w 0x2e562db8b948f03 0x1cc2612c4390e3d 0x23544664c278872 0x30a64958556919b)) (q (w 0x16e42db83a712bd 0x46c1da889292bf 0x1eb43d387b11857 0x1d22616c7250e0a) (w 0xe12617c7c108ce 0x287c0824c31867e 0x30d62328a8a9867 0x30de60482c71629))) (q (q (w 0x1bf62dc86fd0715 0x30643a98479105d 0x25564aa880a9833 0x15c43cb88df10ad) (w 0x1c6a61cc4d30ada 0x303a61dc71d0ada 0x2dfa607c5b90b6e 0x16dc33646738ce6)) (q (w 0xdfc29d466d8b72 0x30fe15a828c987b 0x2eb2620c1390529 0x8c0834c438346) (w 0x311e01188ba988b 0x312617682ef0935 0x284a4c6cc191319 0x30f42d64c4b9892)))) (q (q (q (w 0x31361218c3d8b56 0xf2e1e583cf05f1 0x1262627c02303cd 0x12541bc8921127e) (w 0x66c57f4379881a 0x8c41b48874881b 0x16742a381bb02da 0x12662df85490b3e)) (q (w 0x9ac131843b0a41 0x10ee1d284b084d7 0x7d443ac4ef0a91 0x106c49e838498a3) (w 0x8ac03d821c98a7 0x14ac5868a028457 0x16ac1bc85ae961b 0x315649584be86f3))) (q (q (w 0x116262bc33f0891 0x1a6c2724c5981a2 0x16fc28c8b088d37 0x316e0c785069613) (w 0xe4a30dc61b0bb1 0xf141c94c5d86a2 0x132445586f898bf 0x31861f28b8c9157)) (q (w 0x1f52631c4310e4d 0xb1439482c50862 0x319e1f282ae98cb 0xa2634c4310e45) (w 0x22fa635c0ad02c2 0x22c440848bf8852 0xbbc17983d69163 0x35406c813498db)))))) (q (q (q (q (q (w 0x22c645f88b098df 0x31c6396842b0ff5 0x16ca639c04f03d1 0x31d6179848b0a76) (w 0x15a263bc1a503c9 0x2d9e1f28b7f16ce 0x21ca5f4c2ed17d1 0x127a63cc2ed06ba)) (q (w 0x34c0844c7b8606 0x112a63ec959026a 0x16e419f84c91836 0xa440d0808a9837) (w 0x28b42a5408b851e 0x23ba516c6b908be 0x15f417c48ef8906 0xfd604883f498ff))) (q (q (w 0x292258dc5c31635 0x443c44a498b7e 0x18be2de862e8f13 0x2dfa51dc5bf1475) (w 0x52c60f4b7f8946 0x1b9625286e4983f 0x2e2a2bfc4a50afd 0x16f453e432d865a)) (q (w 0x97e162825e94fb 0x113a21dc5cb0875 0x1714628444f8292 0x2cee2e78b3a98a3) (w 0x2cda5a2c5bd1689 0xb1434f4b37894a 0x2d6e1628b5a8d3f 0x178a52dc40714b5)))) (q (q (q (w 0xbdc59945e38b6e 0x14be0a1852e9667 0x2a02457c5c5115d 0x16f44824a818b7a) (w 0x2cd62de8b34920b 0x14824ccc5c31331 0x129455f452189aa 0xfb62e383ec957f)) (q (w 0x2e325d4c4a31751 0x170408a4b8d8946 0x2ba61628ae8822b 0x237a0a9c12d02a5) (w 0x172445048df89a6 0x30b60d88c2c9143 0x2b7a629c4a718a5 0x15bc61c4adf8b8e))) (q (q (w 0x2c461638b109873 0x2a52350c4a70d41 0x128c5c04a958b92 0x10ee250843a9703) (w 0x2d6a34fc49d0d3d 0x52c5df4b5b8b86 0x1e562528794977f 0xfb2553c2ed154d)) (q (w 0x128c4b143ed823a 0x2a6e2538a9a92c7 0x2ba21a3c4a7068d 0x128c6304ae98b86) (w 0x2d1e2538b4698c3 0x75a588c5cd1621 0xa7437841d7894e 0x320e0e3853a9903))))) (q (q (q (q (w 0x3216026845106b9 0x26625fac7c517e9 0xf945ca4999855a 0x1841828388990f) (w 0x117c22c4c898b72 0x246e0e0891a9917 0x31942db80bd17fd 0x323e26484e6991b)) (q (w 0x42458bc007162d 0x324e1a883269923 0x325640683a70e39 0x325e38083a70e9d) (w 0x42236cc2ed0db1 0x326e0258c9984b2 0x1f5a04ac09f0129 0x1d2c4ee80d5182e))) (q (q (w 0x14ac3f3856d012a 0x56c12a89831812 0x2ac3ee85b90b6e 0x9bc46689e1081a) (w 0x79c16287d50fca 0x42204ac26f119a 0x25605580950122 0x56c0d781c71305)) (q (w 0x23343ee81e703ca 0xb1404a800d04de 0x27e2328bfc812b 0xe5a60bcc6f0211) (w 0x245264ec39317d6 0x79c0f281611936 0xb1413788cd012a 0x326e0478226812b)))) (q (q (q (w 0x327e26d84dd0aa5 0x32862a98b4d09fd 0x328e406830310ad 0x13fa652c15b1305) (w 0x16dc37146d98db2 0x42c50446e38b72 0x28c055849f122a 0xb143ea8c650b6e)) (q (w 0x329e63c83129413 0x30240cd8ca9934a 0x32b602785d29957 0x9fa646c4671919) (w 0x1f9a13fc5b70f0a 0x10442b5857d0dc2 0x16dc49684bd0976 0x2ea22bec2c50b72))) (q (q (w 0xe541c982fb0672 0x1f643e9857d0f0b 0x1f941f2810b172a 0x15fa2bec2c518ca) (w 0x32aa496c30312ce 0x56c3ea81070afa 0x1f5c13788cd02c2 0x2443a582c50fa6)) (q (w 0x12c48a80870182 0x31bc3eb892d03ca 0x2d4632815102c2 0x1f9413788cd0faa) (w 0x2543f187df09de 0x9bc46681e7058a 0x259e088874a925b 0x2454655c04b03c9))))))) (q (q (q (q (q (q (w 0x233449680ad0156 0x25a2496c2c504de 0xc0c52249698b72 0x1f7c277896905f6) (w 0x79c0f28151009e 0x2b405587d5122a 0x9bc4668c650146 0x42404a82c50fc6)) (q (w 0x2ac09b4095925a 0x13bc4d3841e925b 0x269e2dc85b70606 0xe94522c5b718f5) (w 0x32be277885698f7 0x20b2658c0d50211 0x243c3174cb3829e 0xa8c2b68114996b))) (q (q (w 0x12fa08acc650b72 0xbbc179840307ae 0x143c02781a8996f 0x88c12d41a98a22) (w 0xb24162879c8447 0x2c8e2338b229973 0x253c50f816116a1 0x32343eb845106a2)) (q (w 0x42408581210e96 0x1f9465c826f020e 0x2d42646c2c50faa 0x323465dc0ab015a) (w 0x2a642bb4c8d9972 0x1f4c1c98c8d0aef 0x323665c82c50e12 0x32322bbc5770725)))) (q (q (q (w 0x32361cc83b5074a 0x131265ec35113a1 0x81c0378037066a 0xe4c3e983a90e12) (w 0xe64082804d008a 0x13bc4b44037800e 0x28c3ea87df02a2 0xbec027810903d2)) (q (w 0x1f4c1ca83931532 0xdc09287090752 0x2541628c650fb2 0xde65c8c8d0732) (w 0x25a638883a90ffd 0x96a65fc3e51751 0x5140bd8cc1844e 0x307408381250426))) (q (q (w 0x330e48a8161015a 0x2d406a8cbf0fad 0xe4c08482fb0672 0x1c241d487d3072a) (w 0x1f5466180ab11ba 0x9bc01b87d90fca 0x32e404a82c518ca 0xde64683990a82)) (q (w 0x18ba646c329097d 0xd444394cc38546 0x17cc29f43d987b2 0x964619453f8a22) (w 0x13bc42a4c33820e 0x2b44f28914998b 0x41c0828c330156 0x12cc3ec4c3393c2))))) (q (q (q (q (w 0x23f4619810b024a 0x84c277854d0d86 0x16dc0a281490fbe 0xb14632826f0b72) (w 0x150465c809503d6 0x319c4744cc7806e 0xb042d64c6788be 0x1f9c3a58c67175e)) (q (w 0x225c3ec856d0246 0x242447e88850966 0x153435c86c30d7a 0x1f7c3f287d509de) (w 0x319413785b90b6e 0xdc04a81eb058a 0x445a846bd8216 0x30cc66386bc8d87))) (q (q (w 0x1af665c82c504de 0x31942db888b0fbd 0xdc04a81eb058a 0x584056825a806f) (w 0x319e0558cb09117 0xde35e856b006d 0x1af600383550ba5 0x2042193c353064d)) (q (w 0x20ec663c82116fe 0x332e19f844a9993 0x333640e856d103d 0x88a667c33f0a15) (w 0x77c0d28b511976 0x8241028c090a2a 0xdc3f18cb9012a 0x1f9a111c9e1058a)))) (q (q (q (w 0x17fc25d851d0c4e 0x55c504860b0fb2 0xe646448109020a 0x145c19f85510fae) (w 0x7a40c285070a16 0x13940a8816b09da 0x22a450889bf09d6 0x107c33a86710cba)) (q (w 0x1db463282c90b72 0x8a410587090fb6 0x1f8c10482051812 0xc0c04a8cb9006e) (w 0xb143ef84c90faa 0x1f9411187e113b6 0xdc3f18c9d0fa6 0x252a111c9a1058a))) (q (q (w 0x32e4164ccbb009e 0x2b2a111c2230212 0x41c3eb874b0216 0x32ec3ec80d50182) (w 0x1341cc83c316a2 0x32e41cb83950672 0x2d416280370fc6 0x2fac3f1494b8446)) (q (w 0x252e4a582c5006e 0x26862dc85b71645 0x1f5c3a5857d0fa9 0x24404380c1020e) (w 0x2a645a88cbb01aa 0x81460487d31296 0x32e401b87e30412 0x88c05a82c5012a)))))) (q (q (q (q (q (w 0x252e58687e68afb 0xcfc22f846f0fc2 0x30246328cbf12c6 0xdc3f18209040a) (w 0x1f9416280951972 0x1f543eb874b0606 0x2d4406a80c11413 0x2d41628cb90fbe)) (q (w 0x2822565c57d0446 0x1f7c56580d90186 0x15f411180b5058a 0x153c08a862a8447) (w 0x280c200850f0fce 0x28bc1f983f508a6 0xdc3f1820b0e12 0xb143f280951972))) (q (q (w 0xc3c01c8c6a87eb 0x315419a8c6a8afb 0xbbc22a850d1692 0x96c10a827e8c57) (w 0x178c287825d0a2e 0x15f4315845f08a2 0x454151856d0fb2 0x1c2410487dd18ca)) (q (w 0x25401b87e30416 0x2d43f281e9030a 0xb143a580e107ea 0x27444f080ad0212) (w 0x32e4137800702c2 0x143a08ac2230012 0x1f9c586852b08a2 0x81460480e1022a)))) (q (q (q (w 0x25401b87e30412 0x9bc4e88009058a 0x1c0b0810913c2 0x45611180ad1972) (w 0x1f645fe84650fcd 0x3bc09187d7161a 0x9fe05a810b018e 0xe4c1fac54f0a1d)) (q (w 0x9fc070811506a2 0x30cc08487e50faa 0x58405689d113c2 0x302411180070012) (w 0x9bc3f182050412 0xdc65c8095058a 0x25602685d2806f 0x22442cb4115800e))) (q (q (w 0x191c04f89128447 0x9fe4b6828e813f 0x158a162c5370b5d 0x16045a9457d87ca) (w 0x10d418545e38a6e 0x9ae21a826a8617 0x10d6426856d109d 0x44489856d17e5)) (q (w 0x10d621a800b001e 0x2c00780110275 0x8843c4462b89b2 0x21842b6885e909f) (w 0x1d84237882c9123 0x28260da819492db 0x2b3a4fdc9fb072d 0x13bc2c94acb8992))))) (q (q (q (q (w 0x374049828e9647 0x25c04d80508127 0x2922028c0eb01d2 0x213a4e4ca3b1392) (w 0x2d4e14a8291056e 0x2fae15982210515 0x31320a7c14f095d 0x16dc5544c338292)) (q (w 0x10c45bf4aa98b72 0x301c5788582989b 0x3345f54af1987a 0x11bc592862e97d7) (w 0x301a592c3e50b72 0x1a82632caf1039a 0x1b641bd4c8987ca 0x1b661ed8c8a86f7))) (q (q (w 0x1ba62de86e90c5d 0x23d625788f50c5d 0xa3a645c6fb16fd 0x197c1c54cb9856a) (w 0x2e1c3914cd1918a 0x129c1ca872c99a7 0x80449d4cd58e5e 0x1bfc3948519055a)) (q (w 0x2fa408581250e7a 0x117c1a8873b098a 0x120c38f85b90b6a 0x11fc39b847d05f2) (w 0xe4c0d884810e82 0x24ec1948cd49277 0x11fc39b847d05f2 0x7cc59a493b8362)))) (q (q (q (w 0x24ee49d8a72966b 0x1cdc49d891d14e5 0x129c397493b8362 0x1c8a49dc93b0e5a) (w 0x4da66ac0ab015a 0x5a66bc0110016 0x13246444ac7958e 0x288e01b8a229913)) (q (w 0x33663ff833f1041 0x1f0439385c71271 0x119c3be49398362 0x245a66dc64b122e) (w 0x337600780110016 0x337266fc5c7113d 0x2c3224cdd9066 0x3386420800f0022))) (w 0x16ea5f9c01117e5 0xdc3144bd397a6 0xc53 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,95663820357678),(22,14630510679),(23,3122240455364105195389349438561857214248787978),(25,954875282531164297),(27,516155),(40,25942769225118331704186684376394212782683042488326),(42,703177750965524787600633831443),(62,916177787583101432530488442964),(66,8117522243524672831628),(69,6936818041062713122950),(73,986399381686542483),(74,113809856487558),(79,41873643440738936577152090345757212698),(80,1013430876397346961),(123,123708816728209),(128,87971467542675),(138,13892804747),(149,80273610948643),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,14905419600110310195234),(159,95117554827398),(160,99515601338502),(167,95792390568106374489121824111977715692670677053341725),(169,2089335797133173826439968242941962),(170,123156108115985),(171,1324083581899038726),(172,1324114368224616454),(177,95668787273862),(180,122105197422657603906142242),(187,101716571013289),(196,14564253830),(200,2170465435547780508135207559380998),(201,13355924648406880313355),(202,2028384577127457100133599765872650),(212,8707921672960638042284),(213,1053944579064430763),(214,1053937981860438154),(215,1053944578930204810),(216,1835103),(222,212523165492200682788326650029407069528578917757329434),(235,1022577161913338461127598268463),(248,1657386792527454249),(262,6937420966373282454330931436748870),(270,1378133375302656018),(271,34458075581659033186435112),(273,316944085707459069980784918560),(275,102266662445202),(277,1378133375638200343),(284,126034796609696959604080660),(285,102816753819818),(290,282280554205720108030715330578),(295,833263249520951440),(303,96718788228419618550841369),(309,2535581007852255633105575079067673),(314,1139534415481241717),(315,7505387856700126030729720984199195),(319,70729097265498520043225259),(320,38689094494809606832078874),(341,12322848430735546228806),(343,104575551798932480008347677),(344,783679667449479193),(351,1139540462862180509),(354,1139543211641372845),(356,13624533143),(357,1751935443647545390),(370,2028466290842674116885172300431366),(373,6775141880085588885621298107613254),(389,2028461339686942996186841982640134),(392,72846340947968885637120134),(402,1630361895557636173),(403,1026941125456511115),(406,14564319433),(419,264950301641537240492568870991),(422,1139539913509396685),(432,1544798451580813394),(434,115154907121677145612156960),(438,122105529621681316286636066),(440,126941195970631135958482956),(444,9335115476167445512380),(445,76171219033846932370194600),(475,2271877492634163252127011237855298),(479,13651113095330943262770),(485,1026944424327389329),(488,2596457949339663019897467078934560),(492,594282251514012639668725186704),(494,2028466291749516060052333485178886),(496,2332724719933924086383570313297926),(497,37783175028473663364497464),(499,132505110650929),(502,29319919527907518889558041),(503,1062978718233125003),(504,990912328840200339),(506,8892389113699277291697),(510,1058448728716075162),(518,1085496717980590253),(522,9335110972568891982024),(524,5771894841),(538,1135006073687965813),(541,12987016787981905813536),(551,139103993028781),(584,1026944424931295389),(586,1139536064882999453),(587,1139540462862213293),(588,34714767393885933500583382057903757640672481845282),(591,316941969755201819257287737366),(602,279805582297433748676091838481),(613,11806479192865622130736),(614,8670996655219122978954),(625,778304),(635,279805582223624241738196189209),(636,2271889873848535090615370251567138),(637,16108036296),(638,16108036264),(639,15638003880),(641,4650209049288385189583074884517069763633700946),(656,2535581007851665260734022372622370),(657,14228807859),(658,14610325769466728251436),(659,2515288693821595256373964144181282),(660,13429788193594314162220),(663,132506923172013),(664,2028448957264014187374941410058258),(665,1139539913509036205),(668,1139531665762648237),(669,1080994218401956012),(670,76171219020335037466517712),(671,9298240006267967209642),(674,2596428233036211820100495746727968),(684,1085481871217631337),(687,517286693199637728055689100903967705489437),(699,114363102257291),(701,511805950012325080320407124920532285849666),(702,13651113095330339184727),(703,103367400792108542938767439),(704,134706013634740),(705,16443408564),(733,237503102304318),(744,14351864145614343323654),(745,13893189766),(746,14499438098204019736582),(747,14647012050793696149510),(748,14315123789751604543522),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,13872528067959399579673),(753,1139543209493823661),(754,113643749973271193246433305),(755,12802319643320634392602),(756,3547451),(757,2596457946921700691196017059119164),(759,3547409),(760,3186967),(761,129207784546474),(762,3547417),(765,3514653),(766,3547421),(767,14499591230488700059682),(768,14647165183078376472610),(769,14499591248083033849922),(770,3186983),(771,1058448728715903115),(772,38689906390261073732845630),(774,1058466873409495179),(775,59485042142221567771454224410639155206),(776,3219763),(777,267427390867306544109615136794),(778,128650578780224),(779,3481903),(780,3547439),(781,11326751249810657181730),(782,14647165200672710262850),(783,1801471740275482642),(785,9335137992516986142927),(786,3318099),(787,7505387898412236316570225952514146),(788,4722789854223926706202),(789,124806650757288),(790,3416379),(791,1711436585595797564),(792,14942313105852063088706),(793,80273610948675),(799,3547457),(800,80273610948709),(801,2028448957264014187361744988487686),(802,80273610948710),(803,80273610948722),(804,1080944184179867760),(805,702641815480746012),(806,15052993570294320398402),(807,1878064824006098994),(808,1053922586415644778),(810,1585386926407163984),(811,3383631),(814,3481935),(815,3514703),(817,100949106390486919353589774),(819,3187027),(820,76473192009122789901680778),(821,13577587343757813801040),(822,240188176162233725026115518486),(823,3383639),(825,21269980649851854681295169527417667606),(827,3514711),(829,1693488165703123032),(830,3416411),(833,3514715),(835,114363102462091),(840,2596428235151942711924780267995153),(841,4612122917624927993888),(843,846779546028163211),(844,123151745294393),(845,35063091988392191936053318),(846,3449191),(847,29319808829428677921341469),(848,2170475350252355925755882562535503),(849,8301953677456122576942),(850,35063092006408789468790858),(851,1062970470955974720),(853,2974043),(856,8633859902864313901102),(859,14942313108601580388418),(861,114852675792873178171670585),(862,15772278923),(863,3023169),(864,264948790558054204299589271594),(865,68915413334124902462079110),(867,101166211055667),(868,14698537099),(869,38689094494810157191938090),(872,1013430876330262673),(873,111229477380744087111344231),(875,1715935237286715480),(876,120406858768467),(877,114363101438023),(880,316950433268988321034756644893),(881,309520072249178594676352221213),(882,100949254004974105169363023),(884,4612203984067756539964),(885,1310855),(888,38689094508322055652769824),(889,3383667),(890,38690238436163497690366014),(891,230906032537662),(892,233105055793214),(893,188574834868286),(894,227808473316528056540720521230),(897,76171219020332837100937416),(913,80273610948632),(930,76171219020332837100945608),(947,783706608773414958),(949,837749804301860922),(951,1026944424327389391),(952,128107064975561),(954,927821796849270862),(956,1630433364417462346),(958,981864992377716826),(960,871572052649789120249944596512),(962,62871779981883183280570394),(964,1026919683100868776),(966,792320313167227029267520159773),(968,190773858123838),(970,38689574245281106435366974),(972,1135006073687965820),(1063,1026923531391565992),(1074,95667176218673),(1075,100949475365906288218857546),(1076,196819561537603),(1077,131948912058425),(1078,196819561537571),(1079,1026940026280878283),(1080,13893189713),(1081,13893189833),(1082,13577380161132188983344),(1083,3383655),(1084,123152886472800),(1085,15033221209),(1086,37782400143611082966302749),(1087,131948912320601),(1088,131956428636249),(1089,95667646185518),(1090,3449209),(1091,3088705),(1092,3088753),(1093,101167016566919),(1094,96718234961208694821617681),(1095,871548476862227118711013711904),(1096,138554572185712),(1097,279805582297442751477300068377),(1098,316947712484917911668748910624),(1099,1693417239149863000),(1100,227057741840446),(1101,4722888952109372784696),(1102,38689205319407381120532512),(1103,38689205319405182097276960),(1104,34155954829747712831045657),(1105,3383611),(1106,2892091),(1107,1080943082252017745),(1108,3481959),(1109,316947410622438425180156444710),(1110,4722834908913844338744),(1111,4280153588489666625598),(1112,1835097),(1113,1058466873409683663),(1114,129204361674891),(1115,202868486029374),(1116,38689795660254835611516976),(1117,129205167055014),(1118,6845636665),(1119,15033114711),(1120,792320314938127972791786790944),(1121,8855419025868775497821),(1122,235304079048766),(1123,1067478470241165512),(1124,8855139778499468304443),(1125,13960339527),(1126,12483674175),(1127,53174251825758665168948768517887819808),(1128,1080977166776803345),(1129,91277847263391892245962766),(1130,102266258858047),(1131,794713),(1132,1139543212648243401),(1133,8356632560473286184472718092927008),(1134,15100723345),(1135,259998541189180248672323338274),(1136,38689795678274732215959600),(1137,102816753729690),(1138,139104596893867),(1139,2629947),(1140,995363693812990016),(1141,1139543212648366288),(1142,7490080713748104462364),(1143,8412728727934975844506),(1144,1139543212648317130),(1145,851266649557827642),(1146,2596457949037431564993809785258016),(1147,1085491219751624864),(1148,80273610948694),(1149,96718788228420168709439520),(1150,3514721),(1151,1085497267132694729),(1152,1085491219751575712),(1153,1053958323832209555),(1154,309519769796259178792553283613),(1155,707150362641645626),(1156,3383643),(1157,2596388618048186549767876863672352),(1158,132505044328583),(1159,3121499),(1160,138553095848031),(1161,1134987379708313724),(1162,80273610948672),(1163,1008886590141939808),(1164,837755852756664378),(1165,18112759891526742782501747786997104674),(1166,8412728729038447321295),(1167,9335079445721628926112),(1168,1139536065151606984),(1169,986399928153129024),(1170,14630510671),(1171,2028463815567242959403672777801746),(1172,981864992377716831),(1173,1085492869623087313),(1174,94018378743942),(1175,15369715807),(1176,1103507267595632840),(1177,35062095688549283614097440),(1178,16980418780),(1179,3449175),(1180,8264979065134266138656),(1181,14831837208),(1182,2810191),(1183,1139536064883155144),(1184,2892119),(1185,3416445),(1186,98967590600790),(1187,14315123807345938333762),(1188,16980418748),(1189,8892389110398862721088),(1190,990912328437547147),(1191,14765744275),(1192,316941969755170293510409076768),(1193,14698373270),(1194,138552290484302),(1195,102814740168794),(1196,12550586507),(1197,14698152083),(1198,2892111),(1199,240186966904296145429062623246),(1200,2842967),(1201,34760011924706101771681818),(1202,1835137),(1203,702614872478982169),(1204,8265069165717538734161),(1205,1135002771461660718),(1206,981870489063276637),(1207,119853613244499),(1208,1134992872366907451),(1209,837755299443515453),(1210,837755300248821821),(1211,102816082608267),(1212,119852606578752),(1213,9297942725251046023214),(1214,1612350795918393382),(1215,8634085096041432768608),(1216,102816149790859),(1217,1085497267870630056),(1218,103366643851434),(1219,132505715417264),(1220,3481969),(1221,123156979982382),(1222,1135030266030686301),(1223,1135039063399211180),(1224,1080987070167130256),(1225,3383659),(1226,37783175123059703584325706),(1227,309519165923816336767138267192),(1228,309520072064607570597802934301),(1229,8412728727938734350496),(1230,15237289861050295205914),(1231,792320313167227027617648738321),(1232,240187873930720264126225162266),(1233,3449203),(1234,1053962173465280650),(1235,279805581965369832403850690582),(1236,76171219020309195453202601),(1237,8634062630277010899082),(1238,103366643630227),(1239,102816753819802),(1240,2596309380213084992756451431940122),(1241,235228254685759019721720832026),(1242,53332085841953),(1243,8633918497494601515146),(1244,9298240006267967594703),(1245,7600959369563341914247),(1246,13872528067409711112248),(1247,3416435),(1248,1670905838283980856),(1249,15101173920),(1250,1085491220020134095),(1251,11745411121),(1252,37783101309053563100954672),(1253,114363102060679),(1254,101167016362023),(1255,1666400589322010674),(1256,1053944579131490442),(1257,80273610948654),(1258,2596309380213084992755351517659162),(1259,120960977617083),(1260,309520071917033618006515884057),(1261,1261591),(1262,1261715),(1263,16443449524),(1264,227),(1265,9335151511563212128465),(1266,129207784136843),(1267,14631419999),(1268,38689795655751236521017400),(1269,129207314800838),(1270,72846488503903778604712080),(1271,111225898279992692725637137),(1272,111225898279992691517685777),(1273,1139543212648317098),(1274,111528129518700475409891360),(1275,139102985822317),(1276,11744403495),(1277,932356185352691847),(1278,129205167063215),(1279,10537353361),(1280,111225898279992692725645329),(1281,1139544862318485724),(1282,1008909131673985168),(1283,15369617503),(1284,2028392006581302911773276692037642),(1285,13355960682153647882282),(1286,9335079442422691348680),(1287,927821796849270879),(1288,3481963),(1289,123709823721632),(1290,139104060407989),(1291,65891069291913264071426080),(1292,12685009069),(1293,139102986297517),(1294,11745444009),(1295,1053944579131490459),(1296,1103505618529591456),(1297,32644945066126123295170586),(1298,9335151511563212128460),(1299,3416427),(1300,1058466323049865370),(1301,8080511659036887793722),(1302,1020139063865796266407922106416),(1303,16443400338),(1304,120960976511003),(1305,96718788322998509864714272),(1306,1080959577744744497),(1307,41875550031805708413145556999003947040),(1308,1080943079768596527),(1309,14020088508102268911676),(1310,102816283836459),(1311,139104060383445),(1312,11208441991),(1313,120410684874902),(1314,2089328376143321542761969745133590),(1315,1008926723860029584),(1316,13577366650333239574576),(1317,1135011022027169948),(1318,139104395952333),(1319,702630265642000443),(1320,1026942225639629000),(1321,1080963428250878096),(1322,1085497267870892232),(1323,851282596235452572),(1324,123709823778973),(1325,1026942225639669967),(1326,128656685744223),(1327,12416614573),(1328,1099008066215444544),(1329,113259362115600),(1330,837728358858350635),(1331,113261375381550),(1332,131955220676703),(1333,8264843975289668640829),(1334,981870486445580315),(1335,14630568031),(1336,102815075901590),(1337,14630510616),(1338,131956025983071),(1339,15100756113),(1340,106389641527148872540094481),(1341,176480206962750),(1342,11806479192865823432736),(1343,1139544861244612796),(1344,4612203984067488104504),(1345,38689205319407381657403424),(1346,38689094629935189986885658),(1347,316950433158366405036788400176),(1348,4612122917624525439038),(1349,316941969902793790644325449754),(1350,8634067138824709456076),(1351,96718677547956825762299933),(1352,13356005721448725102666),(1353,120410483581133),(1354,7626978365443625596448678370082841),(1355,12765709902292852490266),(1356,114363102093451),(1357,284757342233196325944452268046),(1358,287236849347507371761057022026),(1359,13872528061362396995609),(1360,117269494144196338226946082),(1361,1139539913106481325),(1362,1139539913509298381),(1363,9335137998014477091017),(1364,12986944727637142274073),(1365,66797874337091978355261472),(1366,97318457368710),(1367,228707009282110),(1368,316950432568012044583183843357),(1369,57128644842754463595454510),(1370,9335137994165515296968),(1371,309519769685578714351101476896),(1372,70730278001249820706291850),(1373,123616354697175889837621282),(1374,8634067138824843673804),(1375,284757342233196325944452268058),(1376,13577744960948678787176),(1377,9298244509318241714380),(1378,132506252337354),(1379,102266259095598),(1380,8302025741649311260872),(1381,13208386732862775025734),(1382,76171182131347190535807180),(1383,1612350795918622790),(1384,1058449279075721355),(1385,21270183513565901537836806884918157372),(1386,38689094494810157191872538),(1387,13960339531),(1388,129206576603341),(1389,8670996659067816632520),(1390,123709823844509),(1391,35062686128492424460894240),(1392,8080583734224185606283),(1393,8892357587952868163744),(1394,8707921672962785788108),(1395,986383986308161599),(1396,4612109392530448449568),(1397,103366642786331),(1398,11677671470),(1399,123709354016928),(1400,9335133493863080427692),(1401,106393183441624262893043744),(1402,1612380482799722594),(1403,35062095688549283613900825),(1404,2596428235151315392007591835336736),(1405,1085496717980852429),(1406,103366643826845),(1407,1085496717980573866),(1408,1012672734756945604285477224482),(1409,10738704523),(1410,15234949258),(1411,120960977633482),(1412,37783101309060161110409278),(1413,792320315380849830561017430048),(1414,1139543212648267957),(1415,1013430876397740232),(1416,34155954829744963448070176),(1417,13355960682703672369194),(1418,810743601982406702),(1419,981886983818403975),(1420,139104060408020),(1421,11806479192865622065184),(1422,1013427025824710702),(1423,120960977158227),(1424,1085491220020060320),(1425,13872528067961144795192),(1426,309519769796358258534916530202),(1427,1062978719844114637),(1428,124524082079557739037982752),(1429,70730204164734479723225288),(1430,13466573562360965169186),(1431,15680516168160702685264),(1432,76473450479742294387597524),(1433,1139531116543705242),(1434,309519769796259178792486150161),(1435,316947410474810426097557692478),(1436,139104060408025),(1437,96717644530288698296041497),(1438,76473450479738995181469900),(1439,136128400889713847613745612530153840263174),(1440,139104597278893),(1441,1310743),(1442,37783175023970063871311901),(1443,284758853980834210783664201807),(1444,132506990485703),(1445,2271899778577775247328590166507581),(1446,132506990485680),(1447,76473450488742895968469198),(1448,96217066455174),(1449,8412557564211637756058),(1450,990912329109102794),(1451,1058466873409741007),(1452,72846451628436077546176688),(1453,37781330205425513064038426),(1454,8670987639222433071242),(1455,13208386729564038815814),(1456,13208765036330985783399),(1457,1103511116020621519),(1458,129206576603275),(1459,284755831186615783449415794710),(1460,124825391327876395779637327),(1461,123616834470152191827386402),(1462,34458075464564892649193490),(1463,9298244509318241714379),(1464,9335137998015148269772),(1465,13624410251),(1466,623989789920938291659305222299),(1467,106390194929471083759927328),(1468,103370794952484059515338833),(1469,114363102470279),(1470,63171096878248090831142944),(1471,12618090910408166268950),(1472,12618090910408166268998),(1473,13577380161131853250608),(1474,13429788193594314203180),(1475,10738679955),(1476,10738704531),(1477,119310971953353),(1478,27808651550416138681237526),(1479,122105197422654854925770786),(1480,851283146058317978),(1481,1139540463198052540),(1482,240187873930756292923244126234),(1483,132502896590993),(1484,1058449279075868826),(1485,132502896615594),(1486,120960977551507),(1487,132502896558225),(1488,15100780698),(1489,15101026461),(1490,1013430877001777312),(1491,316941969755165787161733890065),(1492,27506309415048039130251290),(1493,16443449544),(1494,8670987648019868237962),(1495,139102986313901),(1496,1085497266528559277),(1497,16443400372),(1498,109963579097225),(1499,9335079442422691332250),(1500,1085481323207401670),(1501,1630433364417462314),(1502,139104597409853),(1503,132506990272685),(1504,1135011021960126620),(1505,842269348995481751),(1506,96718788228419618215272465),(1507,67707557569739948162424879),(1508,1612398074918617126),(1509,14698152075),(1510,1914088672081821738),(1511,76473561110659443088392348),(1512,13651113095330943262802),(1513,38689094494803559316799526),(1514,120409141239978),(1515,1630414672719790122),(1516,13872528072909081346104),(1517,14020102025498757791836),(1518,14698569875),(1519,139102919409821),(1520,10134569046),(1521,8080606252222322458763),(1522,10335895638),(1523,14832787602),(1524,1135039612953682121),(1525,842272647530389643),(1526,1026934525232554079),(1527,119856901996639),(1528,76472970819354333613261007),(1529,1026919682631073906),(1530,837768498281513018),(1531,8412526042313250930856),(1532,15637995654),(1533,114852675792886373922201660),(1534,284755528881373902945917337626),(1535,2596433184796295188168745448374298),(1536,8633913946059842347066),(1537,103366643761291),(1538,102816149790893),(1539,139104060145844),(1540,98967590600768),(1541,6899893027719043416128),(1542,38884097439371284972358231204972412960),(1543,35062427851554094177517600),(1544,6510288960),(1545,102814740168768),(1546,5302181952),(1547,120407731650694),(1548,1135026963334570077),(1549,19109822912278910582534009236425588762),(1550,837765749569536138),(1551,139104395583661),(1552,102816082665626),(1553,1008891537675518010),(1554,85768417255452),(1555,119853277724761),(1556,8892375604000980631728),(1557,34155954870293303012827153),(1558,8855446057364291518510),(1559,8264979100320718872634),(1560,100949253964441708053258310),(1561,9335133493863080468661),(1562,316950432567998533785643909146),(1563,810743601982406719),(1564,76166643691806572650446892),(1565,138548129734672),(1566,9335151511563211866284),(1567,1139513522210095274),(1568,6899847980176219652230),(1569,71032730812578761746538634),(1570,11208491143),(1571,1058448728514551943),(1572,1135028616763613340),(1573,9298172442926029996188),(1574,12618090910408098652182),(1575,96768768532615),(1576,13577312604388663500847),(1577,26599578134329822517215302),(1578,8892357587952868196564),(1579,104576031423286146071388186),(1580,990912328639144093),(1581,13355929156955920621615),(1582,129207314809039),(1583,123708951314577),(1584,34760011924705551143452694),(1585,102260554784826),(1586,9335133493863080427697),(1587,1794195),(1588,657601420891725911),(1589,108863396315271),(1590,1080981022584717456),(1591,120407731691654),(1592,113256207949902),(1593,111612175630475),(1594,626471413208890032881357258924),(1595,129204428857483),(1596,1053962173465305226),(1597,2292167330180429690711001501270038),(1598,102815545606278),(1599,9335156008563756302517),(1600,316941062212174279357734584349),(1601,1080994218401956011),(1602,1053963822531436699),(1603,2332717292293872877564855278870554),(1604,284758551638698843234070356047),(1605,316947410142769032770785624086),(1606,1013430876397707463),(1607,13208386729564038815782),(1608,981886983818363015),(1609,1058471271456170138),(1610,9298086833846011830353),(1611,7600761199081552486428),(1612,1368218),(1613,102266662445211),(1614,132505044336774),(1615,16175112368),(1616,132506990280872),(1617,1135020364117237831),(1618,8892393618396201476263),(1619,8634058125027646193798),(1620,1053962173464789126),(1621,96768768565387),(1622,113810930229382),(1623,138546787524713),(1624,14698070163),(1625,3936378274536089636861533962397485437844471837),(1626,1562817797892571196),(1627,72543851184605551442641040),(1628,1139513522210095258),(1629,11745288330),(1630,66196326490280453752537226),(1631,34759975017706604842237978),(1632,6863017556718577172626),(1633,14020088509200773636125),(1634,7651336297),(1635,103371422700243763445039126),(1636,12618581872587074895894),(1637,104576031423285595711594522),(1638,16912392278),(1639,13355924648408021327914),(1640,38689094571379048176926734),(1641,720660612036739096),(1642,10134568984),(1643,8412526040113959207050),(1644,8265123242997524987979),(1645,67707889381477186628796509),(1646,1008905284121591904),(1647,3579091737048506679328),(1648,98967590600806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27d60fa89f518a1 0x4f2671c1f505b9 0x8d626b8167046a 0x2142664c6771991) (w 0xe241c38303067e 0x28e443287e299cb 0x217426587e099cf 0x297e0a48a5e99d3)) (q (w 0x79a2f3c5e70891 0x6fc2cf415d82ba 0x33b6238863099d7 0x2c02677c2691675) (w 0x3140824b01854e 0x11d4238864c99e3 0x33d61ab851499e7 0x33b2447c437111d))) (q (q (w 0x106416f4ced88ea 0x76c00d815899ef 0x18fc67b401b83b2 0x32447c41598d8a) (w 0x1764302801a99f3 0x11041fc89268037 0x186e30d821c8883 0x141a493c18517ad)) (q (w 0x5840f34bd79422 0x1b9c35d8a8299f7 0x223c2ef8cf31132 0x22643448a7d05b6) (w 0x2a0a35dc8990c6a 0x249c22d4cfd9162 0x28c42854927852a 0x28c6451899304fa)))) (q (q (q (w 0x1b8a67fc3530725 0xd445624d018222 0x341601b88989a07 0xe52292c6010a49) (w 0x341e52a86019692 0xf2a684c3c50989 0x342e26284c1091a 0x343605a8ba114d9)) (q (w 0x28c687c0b50211 0x344e10089f09a23 0x794627804b11f1 0xeec5494d158112) (w 0x345e68287bc9527 0xaba68ccb4d127d 0x34540824d1b88ce 0x48c5d284c09a2b))) (q (q (w 0x345668a8106974b 0x1bc207dc40b01f5 0x79268ec29d006e 0x17145914d1f830a) (w 0x348e0fa8ae89a43 0xf4c5778b590989 0x7cc40d870d024a 0x2d6640a81eb03ea)) (q (w 0x15544c3837f05f1 0x2bbc57184c506ff 0x261e386812507a6 0x1682692c4370959) (w 0x63c3654d2788ca 0x14ac2aa46cb806e 0x4941e984c29a53 0x279c0918b209a57))))) (q (q (q (q (w 0xdfe203837e9643 0x2e3a696c9210981 0x82c2aa4d2f99da 0x9e403f8b6c9a63) (w 0x16aa5b6c03704fa 0x2a52699c2430482 0x18d439788b116fa 0x20442e788990daa)) (q (w 0x2df63de80370362 0x206a69ac4c90ad1 0x2a7a5bec7d516fa 0x226436a872f1162) (w 0x1ef401b881709de 0x1f5440885cf0362 0x29ec4604a9f96fa 0x106620c89f496fb))) (q (q (w 0x14a2596cb2d0a51 0x142c2ef83670d6a 0x13bc45c436798b6 0x2abc513850a8a53) (w 0x26d454f46b58992 0x33da45cc7d51022 0x2a7e3de89b5806e 0xdc44c86351465)) (q (w 0x1f543de829f0b86 0x2f846874cf7903e 0x14440c281a516b6 0x34de4f087d50f7a) (w 0x13b429282610b25 0x6fc4c1855302ca 0x145c1b78d3703d6 0x250c442862f0b3e)))) (q (q (q (w 0x205440986370c72 0x1ef414f85c30eee 0x150440e85010faa 0xa7c2e180371466) (w 0x1cba4c1c7d50f7a 0x167c44b859304d6 0x18dc31c8943110a 0x13bc3bb88130fd6)) (q (w 0x260c40d8a3304d7 0xa7c2e18037199a 0x205c3ea87bd103e 0x139418d85909307) (w 0xc9428e88df0882 0x167c1fc80830432 0x22145e883bf0c5e 0x21dc4c986f31286))) (q (q (w 0x132431a86370c72 0x207466680839466 0xdc3bb88130fd6 0x1ef440f829f0b86) (w 0x206440b8cf70faa 0x282220c7a31306 0x70c29740a18906 0x2c6a297c1a90a22)) (q (w 0x167c377863f16b2 0x170c45c852f0a2e 0x7443ea87bd053e 0x9ac58d498393c2) (w 0x205c4c1881b03ea 0x1ef440f829f0b86 0x9ae66684410faa 0x1ddc40987eb0105)))))) (q (q (q (q (q (w 0x205c14f85c3006e 0x2074666826b1032 0x1ef43ea881f19ee 0x9ae0928d148107) (w 0x341a220cd0d0f79 0x17244da49838786 0xf0c1e48358936b 0x14ac2aa850f18ee)) (q (w 0x804135870c96b3 0x2d645e8c81b04d7 0x226431a89b503d6 0x1f542e488b9006e) (w 0x2d6604189e10f7a 0x16bc26081230581 0x14ac60f8b0d16e2 0x26d40f58bd119ef))) (q (q (w 0x12041a688990c6a 0xdc40a89e116b2 0x20c3ea85c91172 0x48c68a4b598f7a) (w 0x9f25e8c29d0ea2 0x26d40f58bd11a3e 0x172401b8aaf0c5a 0x110468b8635136b)) (q (w 0x1ef43ea85c91172 0x189c05a89b497a3 0x18d45578a27137e 0x120440b88990992) (w 0x20745ac881917a2 0x20c45c87bd006e 0x34124dac7d50b92 0x2a7a5acc7bd0b92)))) (q (q (q (w 0x206a54fc7d50b92 0x7ac0fa81f3130e 0x20545ac8635153e 0x26d43d187d51172) (w 0x12041a68cf6930f 0x278440a898313ce 0x260c4f349b59172 0x10145464983902a)) (q (w 0x16a45268b19138a 0x26d44c184811672 0x27e427349839172 0x18d4451887704fa) (w 0x16ca4dac03705b6 0x124c0918ba51442 0x27e614b829d0ea2 0x9ec2c9855d1369))) (q (q (w 0x18d431c88a3110a 0x1cbc4fc826905b6 0x1f543de80370882 0x13bc40e85b51172) (w 0x261c4c1881b102e 0x286c16044418106 0x91c202845901da 0x16bc2d48b190982)) (q (w 0x22e422084811672 0x34344ce44418106 0x16d401b88fb0c6a 0x27842974983831e) (w 0x15540f589831032 0x279c22087a30786 0x22e4041898713f2 0x23924cec7bd0faa))))) (q (q (q (q (w 0x14440a481c50b02 0x260c40c89e10352 0x27e44ce881b03ea 0x20c45c87d50f7a) (w 0x160622087a3130e 0x2ecc4e2852f1519 0x91c59c8a4d13c2 0x91e24085af0b52)) (q (w 0x205c1cc81250cd5 0x262459c84bf0982 0x206c0fa88fb0c76 0x12042d78297048e) (w 0x1ef422087a30b02 0x16d404188b90faa 0x15dc1ae4247930e 0x14ac29a83c30726))) (q (q (w 0x223435f88748883 0x2fb2297c5b50402 0x206c297870d024a 0x145c40a88170882) (w 0x1cbc13489e7048e 0x1f5445c8083130e 0x24cc2ae86128883 0x29b4211829d1366)) (q (w 0xdc59089c50ea2 0x7ac4c1452f93ce 0x2434195829d0622 0x124c490848b0ea2) (w 0x20641ca818f0a5e 0x145c40a852b0786 0xc46397826913ce 0xc4440d89f5102d)))) (q (q (q (w 0x207413484410f46 0x1f543de80370e5e 0x261c2da80831172 0x2a52188c2470a2e) (w 0x1abc354863f110a 0xe4c19c872f0a0a 0x11061e189c50846 0x79c0b08259182d)) (q (w 0x2af420084bf0a9e 0x20642648441151a 0x1ef401b852b0a6a 0x120412385170faa) (w 0xc4440b881d1172 0x7ac135452f8106 0x9ac0ac887484d7 0xdc40b852f1036))) (q (q (w 0x16d445c87d50f7a 0x5661238517130e 0x9ae40b84c90881 0x29fc31f82971465) (w 0x2af462d84050d5e 0x205c13584c9151a 0x14ac29a8819103a 0x16d43ea87bd006e)) (q (w 0x12041238517130e 0x1e8c04188b90622 0x106440b408382b2 0x5643d180831036) (w 0x1ef401b82470a2e 0x20e4c385b50faa 0x1cbc061810f0ea1 0x42c083810517c2))))))) (q (q (q (q (q (q (w 0x20e3ea808302b3 0xa42123ca170fcd 0xf944e7426b9782 0x106621484ae8623) (w 0x110617182e70841 0x5440e981e7002d 0x7f416f41d383d6 0x15de156874e8a5f)) (q (w 0x1c622c0cc9716ed 0x184e468870b074a 0x1bc2357c3a70e29 0x10ac39446bf83d6) (w 0x23461d387fc9173 0x239625784b308ca 0x79247dc4650ce5 0x2bfa4c1c1970406))) (q (q (w 0xe9c387419f833e 0x1ca41638724930f 0x26ce0ad81e6933b 0x7d437849b5840e) (w 0x285e0078cd693f3 0x99c13082a90279 0x286e0fa88c105ba 0x2fca13fc27f0519)) (q (w 0xae41624a21909a 0x10642338580858b 0x16061ab85128833 0x28ce3e980630e11) (w 0x29b63ec82c70f4d 0x2a7e3b382c71229 0x1e843d9857f0f59 0x11944154aff8f4a)))) (q (q (q (w 0x11943874b1990c2 0x11cc3264b598e3a 0xab43744b7788ee 0x1ff405e874e974b) (w 0x83618c820c9767 0x2f4626b84d30b21 0x984133829b0279 0xec44cf86f10c62)) (q (w 0x2ddc55d82da8763 0x16841b58b4a9577 0xd8c2244b4b8b3a 0x118c557889d0cfa) (w 0x3360668cf897db 0x2fce007884f1971 0xee630e86650771 0x2fa30ec5cd13f1))) (q (q (w 0x20405fc5d70bee 0x131e26384ea8103 0x111a2fbc3a11a49 0x2a22332c44907c2) (w 0xc0c27549f987ca 0x2c0088648982f 0x45c6404cd7801e 0x11944144c818b9e)) (q (w 0x5442634cf790ba 0x2ef62b58bbc898f 0x1d2a67cc3df0c85 0x70c50b4d0788ce) (w 0x1f2a68ac17d1a1b 0x1f8a68bc7c71646 0x1df2692c73d023a 0x34de008800f0016))))) (q (q (q (q (w 0x335a69cc3b5113d 0xc0c4294cd79092 0x34f61d2889e9a77 0x1bfa69bc8251a6d) (w 0x12c463883a70872 0x13bc3ef4d3f895e 0x350e21c87409a83 0x3516254898d1505)) (q (w 0x20326a3c4390e4d 0x32526a4c74f08f2 0x352e25984af08ca 0x352c69f84651a85) (w 0x353e21587389a9b 0x20bc3bd8cb31055 0x1682659c7ed0ea6 0x16426a8c81f199a))) (q (q (w 0x1bdc44286f50a86 0x22141ff857a8a87 0x13bc45783af06d2 0x15ee66f8a830dee) (w 0x217a0d4c52b0351 0x23ee430882b11f6 0x31641478b330a45 0x2392291c0d10912)) (q (w 0x35345ac882f184e 0xe9c38d48e59a7e 0x2a0442f4c279016 0xe946a44d4d90c2) (w 0x21726a9c4af0966 0x225a6aac7cf031e 0x355e45387191876 0x35663fe84670e9d)))) (q (q (q (w 0x1f1c3e58c2b0e0d 0x89e11f82269ab7 0x12b2617cc2f0f7d 0x12b646288fd0a86) (w 0xe9425981d70d11 0x15b423284ac83af 0x1d0439e873f0e62 0x7dc45b89f0895b)) (q (w 0x22de27789ee8a87 0x21d24f7c35116b9 0x1c7438b87190a32 0x21442b68bfa93e3) (w 0x2fee429885710aa 0x35761a886bd16b9 0x189a0fbc1f70d21 0x63c50546918992))) (q (q (w 0x354c51b4a0b8672 0x325a51bc8990d12 0x184a6a9cc9508f2 0x21826afc399072a) (w 0x1cc269cc71d1a72 0x15b44574d618856 0x356e6ad87269ac7 0x192427780371159)) (q (w 0x2a026b2c6450ed6 0x191c3b58913006e 0x35a605581069acf 0x191c5f086730ef9) (w 0x32126b5c0ab0146 0x7446734c8586ea 0x8d6096823499cf 0x9f213dc03704f5)))))) (q (q (q (q (q (w 0xdc13c427d806e 0xb2e01b82ca84f3 0x198a469c03711a5 0x9046194663894e) (w 0x30c62528c309867 0x346a689c5cd1a25 0x4845814d1b893a 0x23062e688c09adb)) (q (w 0x6c2447c4a1111d 0x171443a4b219642 0x267e163899e90eb 0x22da2fbc5c70bed) (w 0x5242f148b78b8a 0x32de2008cb68bc7 0x28220cac12f0329 0x34c4ee4a09825e))) (q (q (w 0x179e01b85e69adf 0x2cb2292c4d50a49 0xdc1404b2d89aa 0x22562e388948503) (w 0x33924fac5cd13e9 0xdc56a4ce58946 0x127624e867295ab 0x157a291c2bb0a45)) (q (w 0xdc606455f806e 0x30362528cd08ce7 0x32ca50dc5cd1435 0x4340284cb39046) (w 0x230616388c080a3 0x17da447c5c7111d 0x170469344a18942 0x315e2528c568bef)))) (q (q (q (w 0x27d2251c4a316cd 0x16fc54349f5858e 0xdfe64f837e950f 0x199250dc2c71435) (w 0xdc51844a5894a 0x28c61d383868ccb 0x24b247dc8fb1035 0x2d9e084892d815a)) (q (w 0x2ae2668c3b51aad 0x26ac1f9840305e6 0x1fdc5c087ea8807 0x36c0824ab985c6) (w 0x209c43a882a9a4f 0x35c60e38a169aaf 0x336c47c8bff0c8d 0x35c05a84a912ae))) (q (q (w 0x16b45268c7e97ff 0x35ce27781f698ff 0x209c38788b71055 0x35de1b0841a9aeb) (w 0x140e33e89bf0a05 0x268c2c884e10ac5 0x111c4b1867f110a 0x15842854d7987ca)) (q (w 0x12fc5b18c6c8ac3 0x120453f89df0b06 0x35ee26484a296c7 0xa326bec2150515) (w 0x2bbc21e424b8496 0x270c1eb8aef898a 0x318e63187bc9aff 0x1d2237dc6fb1899))))) (q (q (q (q (w 0x35926c0c7bf08de 0x11f44954d8398d2 0x22b45408cae9b0b 0x123407d84c09b0f) (w 0x20f44c686e881f7 0xf6c62c448d9076 0x130c4378b069b13 0x2dfc181882690df)) (q (w 0x2e2c5774d8b883e 0x146443a4b8b898a 0x363e1d486629b1b 0x1cea220c4410fd5) (w 0x130a6c8c8190862 0x222444b4d938902 0x119424e4d9590ea 0x366614481089b2f))) (q (q (w 0x21526cdc2250271 0x224425a88570ada 0x331225acc0f1876 0x22142cb8caf0ada) (w 0x29e41da868d112a 0x12d45ac8b19195f 0x2c664968952896b 0x1b542328cd11055)) (q (w 0x22645418d39113e 0x1ef421487c099a3 0x16002861e8f7b 0x331230fc4310e79) (w 0x1ce269cc8ad1b0e 0x22aa6c3c8170862 0x367642e88571946 0x1c943a3856d1a01)))) (q (q (q (w 0x1ecc00b87b50f4e 0xdee1bd8ca09a03 0x36764318d9d103d 0x20f269ccd391a99) (w 0x88c3e04d4d9a86 0x10e02181948447 0x1d520cac3b516b1 0xed456f4b59984a)) (q (w 0x1c1c2b684ef0872 0x1f343e387270f82 0x1266290849895bf 0x330a290c61911a5) (w 0x5846374cc388de 0x25142148cdc9b3f 0x16bc28b8d949b43 0x15c446f4d958ad6))) (q (q (w 0x53e23c814e9b47 0x27c26d2c197142d 0x1f2a4f8c4ef1402 0x2f62500c7cf15be) (w 0x220436a873f09de 0x226421c887b1a86 0x4dc29f4adf9a72 0x35c6b6826a97b3)) (q (w 0x369e1348b1084d7 0x191448a86490e46 0x304c1348d389b53 0x22c46938105095a) (w 0x9a439144ad8952 0x35cc3844dab922a 0x35ce16387df0fc6 0x35cc3ce82691859)))))))) (q (q (q (q (q (q (q (w 0x1d2a616c99d0952 0x1f8c3f387e5029e 0x35ce3e887db0eda 0x35cc163897b1a01) (w 0x25ee2548c2d1ada 0x25ec680c10b0209 0x33424bdca9f01ae 0x184c69c8dab0d92)) (q (w 0x36b625488b119be 0x2a0c51b8be31831 0x1f9251bc0d71ada 0x36a25f1c7e71ac6) (w 0x25ec00b8dad146e 0x1c2251bc4a91162 0x42c2564dad8236 0x12a4458897b146e))) (q (q (w 0x50c09082c2895b 0x58c616828f028a 0x34c5c3825b0216 0x337a51bc2250156) (w 0x6b44dc8daf8c26 0x37414a828f038a 0x36c600689e119a2 0x58c14781451495)) (q (w 0x34c5c3825b0242 0x28dc6d882250156 0x12b425488b1044a 0x292e0698b86946f) (w 0x12b62568a370216 0x28de1a980d908b5 0x2f8e3ef8be30fc5 0x1d0439c8d630e7d)))) (q (q (q (w 0x34e45f182690e7a 0x4846164d63919a 0x2e1c120810b0586 0x297c4bd80d3135a) (w 0x23046a0859692f7 0x1a54346863f110a 0x25ec56f49ad8966 0x22c46b184ad04ba)) (q (w 0x95c14a44ad8952 0x35c52fc10912f7 0x12d46d58d418342 0x12d625684a91162) (w 0x26244a189f117f5 0x784347868b03d6 0xd5c14b82530f02 0x2f5414a810906a6))) (q (q (w 0x1a3e06d81a115c2 0x1a3c6d58caf0025 0x12d425684a91162 0x22541a986128d1f) (w 0x1cf4324826915c2 0x36c34787e31122 0x12d625488b1096a 0xb343a0862f0e7d)) (q (w 0x2dfc662468f84d2 0x1a3c2ca8597199a 0x32cc3378943110a 0x12bc344868b0d1a) (w 0x28c0908d73131a 0x12a44588109020a 0x1a3e0628bfe8d17 0x42434580a311f5))))) (q (q (q (q (w 0x1a2e25488b10d1e 0xa54129826b03c1 0x32ec135c1090342 0x12d434580db0212) (w 0x1c8a25acd6f095a 0x41406b8c13023a 0x1a2e0858a4b0216 0x264418983951b5d)) (q (w 0x3cc22c83f305de 0x4240948cd10116 0x12d425488b1020a 0xb0a25ac4ad0d16) (w 0x9ac045813f0282 0x41408484b50242 0x36c347426b895a 0x1a2c25488b104d6))) (q (q (w 0x15b444b426b9ade 0x1cf43a087390e7e 0x2e246b344ad8daa 0x9a43a48d6d0242) (w 0x1f343938a01029e 0x1f2c3e187b90ed2 0x22c401b87b70f9e 0x12b20a7c26b0952)) (q (w 0x22c456f889904d2 0x53c256cbe30952 0x1c9a0a7c4a91162 0x12b225ac7b7023a) (w 0x9ac0a784b5006e 0x360a0a7c4a91162 0x4845c3426b9b56 0xe4c0e6898e895b)))) (q (q (q (w 0x6941aa81e50a26 0x1cc413489e88f03 0x1922448c8270fae 0x1ec244acd6f12b2) (w 0x1bc247dc7e3058e 0x33cc6768b01171e 0xd942fb498f9506 0x35b4324436588ca)) (q (w 0x12746b68d068bef 0x28c05587d51b52 0x1f4a500c10913e3 0x2ac63d8da90d92) (w 0x4243ea87df0146 0x1e746168a010fae 0x304460987e51a02 0x35c58f87a49403))) (q (q (w 0x28c4418c4d083a 0x2b9c069868e9497 0x117c3d18a4b0212 0x1b7c33788fd1552) (w 0x47413485970daa 0x1eb427787b3133a 0x2672500ca01058e 0x2fca500ca010872)) (q (w 0x1272525c2910572 0x32e46054aa988ce 0x321c3a54adf852a 0x35046b78b5095cf) (w 0x3046174a019402 0x24b40d7810918ba 0x7a4101804f026e 0xbec450815103ce)))))) (q (q (q (q (q (w 0xe943dd83950726 0x356c11188930732 0x13bc254872704d2 0x1edc46680370f8e) (w 0x351a111c0371402 0x12d411148a1806e 0x88e01b8a011142 0x94c094820703c1)) (q (w 0xa540828a4b0576 0x19240d080d70116 0x1ec444a88490156 0x88c3f187cb058e) (w 0x81e0a784a9006e 0x2b841a98d3d0fa5 0x1f543f28aa90fae 0x2ac48a8d6d0e96))) (q (q (w 0x7dc38480a31826 0x1ca421c87df09de 0x304c0844223802e 0x304c08242238446) (w 0x2fca111c2230216 0x88a450ca4b033a 0x9a437f4223840e 0x13bc58881f71403)) (q (w 0x229c13489ac9497 0x16c2453ca4b0e72 0xa5c62885b18a2e 0x1bc435c856b08be) (w 0x7d444c88af1506 0x1ce41348b7c935b 0x81c00b89ad1497 0x12a44588223029e)))) (q (q (q (w 0x474678871e96fb 0x88c5be810b022e 0x1c34645870e8447 0x89409b4b7d8e36) (w 0x192a5c3c291051e 0x2cea5f1c0d3018a 0xa4444c82970c6a 0x1bec4158ae1009e)) (q (w 0x9a4006881b10be 0x81c39e81090146 0x16a237dc2230fc6 0x230c2b5845b0a1a) (w 0x9a41f6893308be 0x220414b82bb0e7a 0x8945c38669052a 0x81c25486fb0c92))) (q (q (w 0x1bee11187e3029e 0x24ce06b80d30c91 0x88c69282230df6 0x1f444f8857a8447) (w 0x13bc0fb87090fb6 0x25320fbc0170fbe 0x75c54187d308be 0x1f7c27781f70fae)) (q (w 0x75e04180170b32 0x18720fbc2690e7d 0x35b44d686fb92e6 0x12a445881d7114e) (w 0x88c1038017029e 0x98426a891a83af 0xeac434886d04ce 0x236c34e88c118a2))))) (q (q (q (q (w 0x1bdc30e86350d72 0x229e27781f51132 0x1ca20ebc1d70211 0x34040eb48db9b5a) (w 0x246e4ee891483af 0x15bc457494d83ae 0x229c26a84330af6 0x1a741d78c5110d2)) (q (w 0x226437b85290d72 0x1664453c4ef03ea 0x25340a78a4b002e 0x334a4d6c207002e) (w 0x25344d6810b023a 0x2d843f041d783ae 0xe643e98b650722 0x1f4466f857b1a7a))) (q (q (w 0x1bdc34e84ef0fb6 0x1f7c2cc8c11129b 0x3043a549ad809a 0x282c3f049f188ce) (w 0x27c43eb88b3173a 0x15ec69e845f0fa6 0x1f6c3e885991506 0x30445578a270122)) (q (w 0x1edc00b89ad122a 0x44439449ad8fbe 0x26b44f8c0c30e96 0x20c1f28d1a935b) (w 0x1edc060874b0fca 0x35446286830fae 0x23024d6c9ad122a 0x11841d7863102d2)))) (q (q (q (w 0x2fb431a829b0532 0x226430e8a8319be 0x1a7c061875a82d3 0x229c3e381f5104e) (w 0x81c00b81d7135a 0x1a7e111814f0b32 0x229c34f80cf0df5 0x5c11181d7135a)) (q (w 0x21ec0a78599040e 0x5c2cc84a9114e 0x81c11181d7135a 0x1e1c0b440cf829e) (w 0x229c3e3883f0fe2 0x20a0b4c599002e 0x32c37d469f8852 0x191434f8169104e))) (q (q (w 0x26b405a8599114e 0x5c0a7822303ae 0x1c8a067c0cf040e 0x30c38f41698112) (w 0x229e08e81170df7 0x81c11189ad019e 0x41a505c1d7029e 0x4740b48a4b8216)) (q (w 0x75c4d680cf1416 0x33e0a782070446 0x35b438c8a390761 0x2a0c1b488c308c2) (w 0x211c3fa878f19be 0x75e41588990c6a 0x424051841d0105 0x75c22f845907b6))))))) (q (q (q (q (q (q (w 0x1f8c00b887f1506 0x81c46286770f96 0x2e3a1d8c0cf0446 0x3a431882db0466) (w 0x10cc21b829d1902 0x30c0eb875f1186 0x18d442387f50f1e 0x20ac5f688990bf2)) (q (w 0x1f2c3f18017016a 0x33c10383b101b2 0x9a44cf41d78446 0x8ce25687190e7a) (w 0x1d7c14e8cef0e79 0x1f8c44c86350466 0x1cf2119c6490f96 0x230a1d8c29d07da))) (q (q (w 0x1a7c54180d50182 0x75c324823307db 0x33c1118207002e 0x1c645c485f683af) (w 0x42c08b811f0ebe 0x33e06787e303ae 0xe643e98cff0fad 0x337c69e867716fe)) (q (w 0x1f6c3e888c50af6 0x28c2cc87df0faa 0x1afc0f041d78212 0x22c14a829704a6) (w 0xe5440242238342 0x107c5bf82fb0af6 0x19dc1cc8bd10882 0x231466f8d3d0daa)))) (q (q (q (w 0x2c7c20e42339132 0x8cc33b845f1122 0x20c2cc88c51506 0x28c45881d70446) (w 0x81c0a784a90212 0x356454141d7819e 0x32043ad42239a7a 0x7940a881eb12fa)) (q (w 0xe5402782fb03d2 0x12a41118c2f0726 0xe6454186f70d3a 0x70443a422399be) (w 0x19345b585df0de2 0x22bc133826107fe 0x13bc434886d13d2 0x2f4437b869d0d72))) (q (q (w 0x33d2119c8990daa 0x25343ef45f7834a 0x30c06c869f0446 0x8ca111c04d01ae) (w 0x337c54183ab075e 0x53c2cc82228467 0x75e0eb80cf040e 0x304453c89b50e11)) (q (w 0x1a2448a822515be 0x235c11942239132 0xebc55d42238446 0x337c541863503f6) (w 0x21ec1d5c8990de2 0xae450b875b02ca 0xa5465c82970576 0x21043228225170e))))) (q (q (q (q (w 0x1e1c3f8883f0fbe 0x20a0b2c4a90446 0x2b3c2ad82238836 0xe643e9839505f6) (w 0x22bc2bd8cdf1a7a 0x1a7443488c50cee 0x30443ed84ef0dee 0x15ec34f82328af7)) (q (w 0xbec4ed841e8af7 0x19dc1cc8805072a 0x20c4628cdf1a7a 0x12a40b2857b10f6) (w 0x33c103814f0b32 0x89414a40cf83ae 0x1a2457941658346 0x112c17d8909072a))) (q (q (w 0x17e62e983391752 0x1914119842911f1 0x341c3eb4233922a 0x8ca43dca831083) (w 0x33c10381d701a6 0x20144b785f890ff 0x1a7c05a88271a7a 0x21fc2bd8817019e)) (q (w 0x17e60a78599040e 0x25cc64081ff0755 0x1a7c2fc80cb0eb6 0x1fc43c380cf0466) (w 0x15ec3e387df107e 0x53c2cc820703ae 0xaec5c340cb90fe 0x53e68080ca819f)))) (q (q (q (w 0x1f4a0ebc8a713e1 0x8ce3f087d71996 0x41a135c68b04d5 0x42c13583ab8112) (w 0x20c065814f03ae 0x2022065c0cb0d16 0xbec1818399072a 0x206c440841f19be)) (q (w 0x231408486770146 0x32c10388530952 0x1d7c46183b0829f 0x35c06180d90f96) (w 0x34c1f6426b8fc6 0x81c0a7826b0c92 0xa6c46f414f8196 0x9a4677825f115a))) (q (q (w 0x53a103c8990c6a 0x174a065c0cb1a4a 0x276c554414f86a2 0xa2a12fc7d70fca) (w 0x127410a846511e6 0x42402780a30946 0x314a135c26f0ba6 0x1f4c60a83a7067e)) (q (w 0xf943ef84c904d6 0x9ae6b687090faa 0x23cc19c84650bd5 0x2b4428a8517052e) (w 0xec613781a70a22 0x1d2c1d8826b0fc1 0x1f541f2842904be 0x97e4f087e50fae)))))) (q (q (q (q (q (w 0x1e8c39782c71529 0x19bc44282fb083e 0x1a2434683950c7e 0x4a425783c70d2a) (w 0x41408480a31162 0x250457f426b8952 0x12a44c587a3095e 0xec41638cfc8763)) (q (w 0x4a2135c4a904d6 0xec60d08105172e 0xe643a788cb1701 0x231466f8b370cee) (w 0x1d443b082c70852 0xfb623387470eb6 0x15ee1cc8a950e61 0x10a466f86350daa))) (q (q (w 0x1e9440782c71132 0x12a41d8826b07da 0x128c5598d7c84d7 0x1ebc3d184c9093a) (w 0x1cba1d8c7ad0f66 0x9a417d873f1702 0x24dc1cc899f072a 0x1bdc66f8b7d0c7e)) (q (w 0x22c41d882c70b76 0x174c084804f0146 0x2e9a1d8cd6d0952 0x1e843828303067e) (w 0x1eb44c587af0f46 0x3e22fcc4a9058e 0x8fc2c18047081e 0xaec2d68291051e)))) (q (q (q (w 0x1a245418d4b08be 0x13c5e140479132 0x174c1d880f98212 0x8fe065825f04d6) (w 0x1542023c5f9008d 0xbd426d84dd07aa 0x2874102800f05e2 0x11c0d0898117d6)) (q (w 0x9ac4588d6d047e 0x11e25480cb04be 0x297a11fc3031015 0x11e02383b1834e) (w 0xf561638a7b133d 0x28745f582051a6d 0x1e92207c1a11302 0x1c3c134840f07aa))) (q (q (w 0x9ac6b680470e62 0x1422023c0cb04be 0xdac298425f8a2e 0x140c37a856507d6) (w 0x35446a68ccd054e 0x1b9c37b89a3155e 0x207440987eb1132 0xa9e027839284d7)) (q (w 0x20bc3a9898d1749 0x2064264826a881f 0x10a42198437102e 0x12a44c68a83113a) (w 0x17e6214881c8a07 0x1a2e3f38c110d25 0x15a418c85710a61 0xf9420d80750c12))))) (q (q (q (q (w 0x218c42b89130992 0x11842318cf7103e 0x337c3498ab917a2 0x221446286771506) (w 0x2272298c6f71346 0x206423284c904d6 0x10dc6a68817103a 0x1a2c29884290866)) (q (w 0x14c61f28d3484d7 0x1a2e2328b4b1139 0x244a43fcd6b0211 0x235c43f846513ba) (w 0x21fc4ee8cda9123 0x11c44880cf0952 0x68c62040cf91ae 0x12a4135487f82ca))) (q (q (w 0x1f9454087e684d7 0xb7c0dd82da9123 0x118c43187f91872 0x1a4c456889b0c6a) (w 0x1fe644888991506 0x164413384f1131d 0x22142b68a8114fa 0x224644c86350dee)) (q (w 0x1bdc442857b19bd 0x1df22bdc8990c6a 0x11e067804713ba 0x1f2428b8a091625) (w 0x7e4501855105c2 0x13b427988df0732 0x1954383856b0ae2 0x35b43e785950b2e)))) (q (q (q (w 0x18fc50886890daa 0x30bc231846504d2 0x19d4337845f08c2 0x107433687270cf2) (w 0x1ef408483e50146 0x1f340e881050106 0x1f0c3dc87690f8e 0x12a401b88cd0f6e)) (q (w 0x8fc42a40cf8076 0x2b5211fcb7f083e 0x142c59681c10886 0x98413384c918b6) (w 0x33dc3f3879710ae 0x1f3c6aa88630ff2 0x118c3498aaf144e 0xc641ee44439506))) (q (q (w 0x107c20e87930612 0x276c5bf885516fe 0x19dc442846317a2 0x231437b8a8319be) (w 0x33c04184290076 0x14ba01dc0cb008e 0xa043b440cf84ce 0xbe21eec12f0262)) (q (w 0x19ec4754463956a 0x221422f83991406 0x14be37b8a8319be 0x1ad2336c2091365) (w 0x1f842e8818f068a 0x17c40548a950eda 0x2e0400f8319128e 0x2ae41cc8bd116fe))))))))) (q (q (q (q (q (q (q (q (w 0x24540958206803f 0x28c0558cd50882 0x328a054c8c50cee 0x218c5c082fb072a) (w 0x227c34986770732 0x178a103c429118a 0x6a60d489f3038a 0x7162b6829f06c9)) (q (w 0xd94166c2cd181d 0x1f343e7856d08ca 0x1daa1b2c0370f6e 0x1c8a220c03713ba) (w 0x1b5431a8915152a 0x10a444f83991132 0x19ee1bb8a548be3 0x110406589dd0be1))) (q (q (w 0xee023803b0106 0x1dac32381c51225 0x19b400841c5922a 0x118a008cb0d126a) (w 0x1a2a220c2f3077a 0x1ff2231c8990dce 0x2fe4272838f0606 0x145c413855109da)) (q (w 0x132435a85070672 0x1a745138399031e 0x1bdc557889f1052 0x1fb4448882f0a5e) (w 0xdc413877b1046 0xe3e214882d0f7e 0x1efc01b857b0fad 0x15ee06580830852)))) (q (q (q (w 0x17c6104815b03c5 0xee023803b0af5 0x2e3c4c786250419 0x2ba42388a7d03de) (w 0x18d4214889f1506 0xdc46286771132 0x83618c84e8808f 0x11c644c8635119d)) (q (w 0x2e1c027800d15c1 0xc0c491462597aa 0xf6c4818d77122a 0x1d2c22f8c5908b6) (w 0x189414b86e307a2 0x1f543f287e10992 0x1a5e34b8b868d17 0x17c436681851799))) (q (q (w 0xf6c60483390ac6 0x316415b82b308b6 0x1b8c1e8874b08be 0x13243458697052e) (w 0x362215bc7e50fc2 0x2a0c304874b08be 0x132415b868b9562 0x1f943ef80cb0fc2)) (q (w 0x18345ee8914856f 0xf443a5845f18b2 0x1fe631282970dc6 0x21fc453c35715c1) (w 0x138420d416582ca 0x19dc62c859107b6 0x1a2c3a5845f0daa 0x2ac45418899118a))))) (q (q (q (q (w 0x1f942b687d50ff2 0x15b43ef803b056e 0xade3f38c110fca 0x158c345c2691381) (w 0x117c62c83db133a 0x15b437183d10e8e 0x1ebc3da87ad0992 0x2b82371c2c70f66)) (q (w 0x42207cc00d01f2 0x1b8c07cc0f91976 0xadc01d8625052e 0x1fdc3c986ba8dc7) (w 0x263a35dc56d12aa 0x159c19087f70f26 0x268c44f86bb0b22 0x7b436a8bd10dee))) (q (q (w 0xb6c13086f103de 0x106a3fcc8990c6a 0x1fe440f88cb9946 0xa4414a8297042a) (w 0x231433b8353009e 0x191c44889128ff3 0x1fe4322812b0c66 0x116c5e883db1206)) (q (w 0x226422f86d508b2 0x7923fcc0171506 0x34570804f0d7e 0x16442ac859e8d7f) (w 0x14241128a3c8ab3 0x15b42cd885b0c8e 0x1b9c51381eb0ab2 0x2abc37883990daa)))) (q (q (q (w 0xce4541889f1132 0xa5c06582b708b6 0x233e555803b0d2e 0x132422f8a27124d) (w 0x21745418aaf044a 0x233c489885710c6 0x1fe434b82970d7e 0x1afe15b803b0dc6)) (q (w 0x183422c8bdd153d 0x15b414b83d108be 0xb1c3d987b50c4a 0x1b8e00688a68c1b) (w 0x4ac31988910c8d 0x154a319c6410c8a 0x96c0b18179155a 0x116422d808d0a1a))) (q (q (w 0x2adc1e8825d08be 0x58e11282950ada 0x116c2ac83510d75 0x1b9c0f581ed03de) (w 0x1bc422f83990daa 0x212c541889f1132 0x58e00b863302c6 0x116c1ed83511195)) (q (w 0x231422f867708b2 0x1b8c0b1881f1506 0x5943068625052e 0xadc01d80cb0d7e) (w 0x1214313416391ae 0x19c40198a11137e 0xe6410780710cea 0x30545228129083e)))))) (q (q (q (q (q (w 0x12408487d30146 0x345708353069e 0x1f943ef84c90952 0xce69385230faa) (w 0x59633482251229 0x1f840b280331141 0x69c58c40338fba 0x17d4059416593e6)) (q (w 0x83c03886790056 0x4a420f839904d2 0x28c1818a45133a 0xd4c02481090f42) (w 0x1e8c254800d15c2 0x2a7a015cd27058e 0xaa024c669044a 0xb1c3d588a10a46))) (q (q (w 0xcc16387ad0092 0x1f82015c9e102ca 0x117c4d18a270d22 0x2a0c37b8aaf0a5e) (w 0x1cba019c7df0fca 0x19dc08480a3083a 0x59609c86688093 0x11c413483db0091)) (q (w 0x2a0c462845f08b2 0xec0b1802b0066 0x34a440c402b8196 0x1f444e84c90732) (w 0x2a842ef866716ee 0x268c16d858b04c2 0x7ac0f681ef0c6a 0xa5c37888990dee)))) (q (q (q (w 0x1fac40e87511026 0x189429188170eee 0x10dc2198429087e 0x10e44ce80170e52) (w 0x32c0b1803b0056 0x327c2d38d188057 0xec07c802a8093 0x182427082228057)) (q (w 0x164422f845907b6 0x341436a856d1506 0x1f646286770f6e 0x1f7c3f287e71822) (w 0xbbc38140f9919a 0x4c4448416385ee 0x1ad442e4223939e 0x34ba15bc2231aaa))) (q (q (w 0x1f1c42b8b1b14fa 0x1e4c023434f8f0e 0xd3c15b87cd10c6 0x20c20d82e30632) (w 0x19dc31a889f1506 0x2f4437b89a3118a 0xf6c19c88990daa 0x2a0c22f845908b6)) (q (w 0x3e44668ac7087e 0x202a023c03b0056 0xc641a783030446 0xd4420d8ca305c6) (w 0x2f4422c845b07b6 0x1b5433b89a308be 0x1bdc541889f0c6a 0x2b1c0418899118a))))) (q (q (q (q (w 0xac07c8047119a 0x11e015869f0076 0x1edc01b807d0fbd 0x1f63f28c110fce) (w 0x3e62b682cd11e9 0xf6c2b1868b0e4d 0x132407c845f08b2 0x1f343e787c90ada)) (q (w 0x1bc2111c0370f8e 0x33cc58085df19d6 0xf6c304813305d2 0x16445e884590642) (w 0x1b9c22f826104ce 0x2a0c44f8a810daa 0x88c15bc56d1132 0x5441068cec859b))) (q (q (w 0x6140c581e3027a 0x166c2c483390a12 0xb6c2ac845b04ce 0x289c22f839914fa) (w 0x18d436a86e70d3a 0x2abc541889f03d6 0xa7c57488990dee 0x212c3fb879310b6)) (q (w 0x88c16687cd10aa 0xb6c1338b2c841b 0x14142b882710316 0xce430485690a16) (w 0xda422c845b07b6 0x18d44d18a2708be 0x2abc541889f0992 0x1f3c42e88990dee)))) (q (q (q (w 0x83442b879710c6 0x1c1a106c5410446 0x20c1818951074e 0xd443b587bb095a) (w 0x116c3a4833906ae 0x1f3c07c845f08f2 0x3e601b87c70f9a 0x226431a8cef0e7d)) (q (w 0x3e415b87cd053e 0x20a111c07d041a 0x116c1ed83511196 0x2a0c33b845f08b2) (w 0x83407c8223118a 0xec015804700fa 0x11e015869f0196 0x1ce439f86910e75))) (q (q (w 0x2a0c22f847104d2 0x1bdc4d1803b0066 0x27840d48aaf144e 0xac46680cb008e) (w 0xb82019c02b0d3e 0x18fc13485e1177a 0x1c9c34688850d2a 0x141428b8b4d03d6)) (q (w 0x264c19c87c90992 0xd5c5b3407d8d12 0x117c257807d13e6 0x10a422c845d176e) (w 0x31cc3b5407d8f8a 0x116c084808d04b2 0x1a245b487ba81f3 0x117c22684af193a))))))) (q (q (q (q (q (q (w 0x1f407c83db0f8e 0xdc3db87c70f9a 0x11c041842913c2 0xac01d80cb0066) (w 0xf6c4ed841c8067 0x2a0c33b845f08b2 0x20c2148033118a 0x1f4a015c02b0076)) (q (w 0x2a7c3494033982a 0xee069877d1226 0x203c40e82c70a05 0x10a44c580cd0faa) (w 0x9bc01584a90076 0x20ba01dc02b01ae 0x1fb4413882d1122 0x1b542218bd10fae))) (q (q (w 0x2b1c1ee869f1132 0x32c2a0803b119a 0xaa01dc02b016a 0x27c47c404781ae) (w 0x1f605a80d30efa 0x1f5c4168907081d 0x9bc254807d04d6 0x3672023c02b008e)) (q (w 0x15ec2e983650d26 0x7a40a8804d008e 0xee015804b0076 0x27e01b83650f7d) (w 0xee023869f0075 0x3512066c1c50ef9 0xec066809f0182 0x11c34f802b008e)))) (q (q (q (w 0x1f9c23c874a8077 0x33601b8a2a808f 0x31c4898ab10c95 0x36407cc0cd01aa) (w 0xec06d869f01b6 0xf9461a403b8056 0x1df4323891311f2 0x7140648d44838b)) (q (w 0x3264f089e5016a 0x33343f5881308c5 0x10a42198437101e 0x12a403e80c91a9a) (w 0x32c4f285010a82 0x1f601589e10076 0xab423c842911e9 0x191c489891511f2))) (q (q (w 0x1f406880dd0c96 0xec4f0802b13ca 0x20c103857a80fb 0x1f434f807d013e) (w 0x326452827c813f 0x1a7c4f089e501f1 0xac01d807d013e 0x34c347802a8077)) (q (w 0x35c47c407d8056 0x34c03e84290056 0x1f601580db0056 0x1a241cb88771791) (w 0x1324257867302a2 0x1f246178b9703d2 0xdc46687c70f9a 0x27e025804d0952))))) (q (q (q (q (w 0xfb45cb83930831 0x13406580830af6 0xac03e80e10096 0x2a0c44f86890732) (w 0x38404f887b1132 0x12e03e80cb0056 0xf943ba867716f1 0xdc59b88c5113e)) (q (w 0x1dac323864511f2 0xac02580c30efa 0x12e03e869f00fa 0x1f343df8c870e91) (w 0x329c1ca409f806e 0x1d8400f875a81f3 0x20c1c7846708c2 0xda42548c2f10f6))) (q (q (w 0x716468870e803f 0x307c0d78b970832 0xe6407c801f158e 0x18d434486d50cee) (w 0x22644628a83113e 0x32c0608083013e 0x1d4006803b016a 0x1f4015804b0d3e)) (q (w 0x34dc699825a803f 0x2424650844903be 0x117c25786890cda 0x23c04480110852) (w 0x2efc19c81370106 0x27cc0d489e50a1e 0xac05a801f0a56 0x1f4065803b13c2)))) (q (q (q (w 0x974637825a8023 0x2a431482db042a 0x11cc23b829d0c6a 0x19143258a831132) (w 0x31c066876b122a 0x4401580b501b2 0x4401580d500fa 0x1bfa008c07d0d3e)) (q (w 0x4200fc11f023a 0x5a4083402b9a02 0x75c0858915023a 0xac008810b0756) (w 0xae2648cce8023 0x33e201dc25d1399 0x11041ae404b87d2 0x16e42da89b080fb))) (q (q (w 0x2a609286ea813f 0x266c0d840f98362 0x5a60918106823f 0x1c0d881d781c2) (w 0x13dc39642078012 0x88e65b83f2841b 0x105c274426b88b2 0x4f427982670b2e)) (q (w 0x6340c385db02a6 0x228c43b888504fa 0x18d431c82190436 0x16d40f98bc5013e) (w 0x9f204fc113053a 0x6140c3cbc511ce 0x5840f381e903d6 0x1d3c14e809f14ce)))))) (q (q (q (q (q (w 0x1eec3b9880b100a 0x20c25388010fd2 0x298c00a85b509c6 0x42405a80c701f2) (w 0x9c60568953015a 0x214439d84f710b1 0xb3627b8726856f 0x84a18cc4f70f61)) (q (w 0x27c39f434f82f6 0x1c8439a86ff0e3e 0x217a1b2c4f70e56 0x211c3af8719013e) (w 0x27e1b2878f0fea 0x27e04f82cd0f95 0x1d6c4b9818f030d 0x16d404f87c70e2a))) (q (q (w 0x1eb418c8724813f 0x27e51a82b7013e 0xb0411e824104b5 0x58c51f8a7f039e) (w 0x12fc013843d0812 0x2b141e18c85072a 0x546ae809f121a 0x41c091810b01f2)) (q (w 0x36c04180b509c6 0x6c44f080ad0212 0xb045b1409f84e2 0x2b144dc8213028a) (w 0x79c60e89d106a2 0x36c4f0809f02c2 0x9c408381090246 0x1c0d880ad01f2)))) (q (q (q (w 0xd444f08b5c813f 0x8f66ca85ac830f 0x9c620984170d35 0x369215bc16113a1) (w 0xb360f381e902f6 0x2214272830b0b2d 0xecc31a863910ee 0x80457c888d075a)) (q (w 0x9a42dc85b509de 0xf0c33d835c8617 0x13241858a75158a 0x1c0d8881918f2) (w 0x204c492892f002a 0xc2e53789e7005a 0x164c2a4892113ed 0xe544428989061a))) (q (q (w 0xe6431c863b103e 0x80457c888d120a 0x6c42dc85b509de 0x244459a87a28633) (w 0x2954013852b1176 0x29d448683c3072a 0x2074537830b0632 0x81c271875104d2)) (q (w 0x2f94085812314e6 0x203c07c81070e1a 0x16e449789e717de 0x27c01680070362) (w 0x3e606c8108813f 0x12fa103c1a10529 0x19a2185c1b11242 0x37c5704319844a))))) (q (q (q (q (w 0x11f41f94365801a 0xe3e0d8845d08b6 0xcda1d5c26913e9 0x2b0201ac4fd006a) (w 0xce436e83931312 0x16d42118995112e 0x29fa19bc4ef0a32 0x2ce40a481cf13be)) (q (w 0x2d5c29d41cf8902 0x2a4c2408b39039e 0x18fc5e243ad8362 0x1b1438f87270dfe) (w 0x16d4432866b09ee 0x253c5a843d189c6 0x27c04186c907a2 0x47c09281230216))) (q (q (w 0xeb425f8399126a 0x59208fc1b10902 0x11641a98bdd16a2 0x6c424080db08b6) (w 0xf7606a83f087a3 0xf4408f86c90c89 0x12fc3b783dd013e 0x6c42408935075a)) (q (w 0xf74324809f029e 0x27c1d684bf0ede 0x6c42408a37126a 0xbcc1bb8b06823f) (w 0xe3c06c8a0e875b 0x253c50743d1973a 0xeb429d83ed86ae 0x47c1e88b39039e)))) (q (q (q (w 0x73e04f81b10902 0x2af21d6c4a70e59 0xdcc0928c6d07da 0xf440e784bf0982) (w 0x27c0d88481023e 0x191c2b68336823f 0x244c32486510c8a 0x47c4dc809f129e)) (q (w 0x265a0e7ca3713c2 0x19443228dab18d2 0x253c489864911f2 0x28dc0e784bf0732) (w 0x47c4dc809f0362 0x9c436b41cf93c2 0x14642ce84ef0992 0x194432286470ada))) (q (q (w 0x16d4489864911f2 0x3641a9838e84e3 0x26e404f8c6704e2 0x73c22f89e1023e) (w 0x6c453b826a839f 0x27c0e78a0f01b2 0x6c41768ac884d7 0x129c106880484e3)) (q (w 0x20c1618624841b 0xd410681450286 0x42c25c84bb0402 0xc5408f810509c6) (w 0x29dc531848314d2 0x11f423f82f901b2 0x319c50781b104d6 0xd60e78a07013e)))))))) (q (q (q (q (q (q (w 0x13c12b82950105 0x27c04a85d30212 0x20a04ac035005a 0x27c47c810901a6) (w 0xd404a802d17c2 0x2dba01ac03513ce 0x1d1204ac70309b6 0xe5208fcac309b6)) (q (w 0x12044e281cf8312 0xd40d883c3013e 0x2a4c5f4811e841b 0xd40d883c3041a) (w 0x174a08fc09f029e 0x264c282814f8672 0x145c0f582df0c6a 0x2fe45a484c91852))) (q (q (w 0x16e42da83951032 0x23dc085830b14de 0x138c13489c50916 0x6c41e1892f039e) (w 0x842106c02d14e6 0x113c0be826b8346 0x8346948b3113e6 0x2714092848b0106)) (q (w 0xf0c04f81cf11ee 0x207449780350362 0x73e08f89e1005a 0x2fe418982ed1585) (w 0x9a45a2420d872a 0x2c843a884e30617 0x126a18ac02d101e 0xc5425c84071712)))) (q (q (q (w 0x24440d8842314e6 0x1d441348998862b 0x48c539845f09c6 0xc5447b89c50216) (w 0x83456c8b651252 0xf0c04f85b9199a 0xb440e80350362 0xb608f81cf1222)) (q (w 0x47e26d84dd0aa1 0x2dc454684011579 0x6c401a8481149a 0x73e0168a0713ce) (w 0x73c1f681631579 0xd404f89e707a2 0xbcc1384163805a 0x279c04f83d102c6))) (q (q (w 0x2f2c5074163805a 0x58c25c81cf92b6 0xb40d889e7013e 0x1d3c2b689d882c7) (w 0x129c405880d0e5a 0x42c09184e30106 0x20a106c1b10b72 0x283a106c20d0862)) (q (w 0x27c10680db13ba 0x131425f84811276 0xb44f381b102c6 0xc560278a5e84e3) (w 0x36c138800d15c2 0x1314240893b041a 0x279c0d88163097e 0x12f40e74163805a))))) (q (q (q (q (w 0x73e0d889e7013e 0x836041820d0759 0x18d4264818f0cc9 0xb74402880b0f76) (w 0x299c04181f3094e 0x95c14b81e9052a 0x29740848b3304b2 0x283c1ab804f01b2)) (q (w 0x16e42da83dd07a2 0x138c08583d314c6 0x24ac23e81cf0982 0x279c04f8a0702c6) (w 0x9c601681b1006a 0x116c1ee8315141d 0x58c495847d01b6 0xd44f3809f140e))) (q (q (w 0x9c4106802d0362 0x24ac23e81cf0982 0xd44f38a0702c6 0xd92016c02d0362) (w 0x44c37f403586a6 0x58e0878736813f 0x1c020d8c4310e59 0x1c7a0e7c10f0232)) (q (w 0x46439e409f813e 0x4fc5ec420d8e32 0x9c610089c8827f 0x4fa18ac96b0f65) (w 0x72c02d413f8276 0x28ea039c06f00e6 0x344c38b41cb855a 0x5f40e1826a866f)))) (q (q (q (w 0x70e2aa85110aa2 0x412135c2ad04e1 0x2784566427193ca 0x27e0e7809e871f) (w 0x73e393810f0e91 0x21821d6c02d1131 0x315a1e8c5c50b7a 0xdc58543ed8f22)) (q (w 0xfce0168ae887e3 0x1d4a207c02d0f21 0x2402209c731021e 0x1cb220bc4910246) (w 0x464388441984d2 0x245a00fc01f0e66 0xfb441b4437823a 0x2b4a1f6c02d0ffe))) (q (q (w 0xb46824443805a 0x11de016889c88c7 0x11f63fe83a51055 0x1f4a23fc4ef1a25) (w 0x17243eb44858b92 0x17142e487e28937 0x12e613085d8894f 0x1f62270c1450581)) (q (w 0x13de00f84e391b6 0x1f9a281c8c90fc5 0x2032291c5bd0b92 0xb1c671452f8aee) (w 0xcfc031838a8a77 0xb43e987e10e12 0xf403080808aa7 0x24241c3844518ae)))))) (q (q (q (q (q (w 0xe9c25886890cae 0x1f02040c02d067e 0x8240ae44b5896a 0x15666b6872282bb) (w 0xa542bbc1a1026d 0x162601686f68af7 0xf3e1e781250989 0x33c20b1c1630eb1)) (q (w 0xeb434445938216 0x16e60168a848b6b 0x2524295837914a9 0x106e016841a86f3) (w 0x12ba259c02d0965 0xb422444af805a 0x111e01684468893 0x12c2222c02d0889))) (q (q (w 0xb420f44b1805a 0x10860168420883f 0x112a20ec02d0839 0xb41c3444b805a) (w 0xe260168388870f 0xe2a1c2c02d0709 0xb443e438b805a 0x177e01685ea8bb3)) (q (w 0x29e22f5c02d1505 0xb4540460d805a 0x18a601688928c4f 0x226a319c02d0dc1) (w 0xb42dd4639805a 0x18ee0168aae8b77 0x1be2332c02d1189 0xb454e4667805a)))) (q (q (q (w 0xbae01682ea8cd3 0x157a140c02d0501 0xb4155455f805a 0x5e01680168557) (w 0x227a339c02d0d81 0xb4157467b805a 0x1a2e0168b08855f 0x1822347c02d1155)) (q (w 0xb46154609805a 0x1a560168d1c8d23 0x1bd235dc02d115d 0xb437446bf805a) (w 0x179e01685e68d83 0x1b2a362c02d19bd 0xb454346cb805a 0x1b760168d228daf))) (q (q (w 0x1ad2370c02d0de1 0xb45e946b5805a 0x74e01681d28dc7 0x34fa374c02d15a9) (w 0xb430e46f1805a 0x1bd60168d388c3b 0x35e237bc02d13d1 0xb42a146f9805a)) (q (w 0x1236016848c8a87 0x28c2381c02d1b15 0xb46b24745805a 0x1e4601688e48ee7) (w 0x2ac23cbc02d1159 0xb400847e9805a 0xf5601683d48023 0x8fa119c02d0465))))) (q (q (q (q (w 0xb4065423f805a 0x1fb60168d3c8197 0x14a22a2c02d0a89 0xb42384529805a) (w 0xb6016890a88e3 0x2caa3fcc0b50895 0xf0c2aa839306ee 0x21760f280169003)) (q (w 0x19dc20f487b80c6 0x2236091874a90fb 0x179a448c3db0841 0x339440c45e7817a) (w 0x198c4074893867e 0xdfc2624897904e 0x218c15687609133 0x2276100871a9137))) (q (q (w 0x762068c0d116a5 0x14dc5d8489f82ce 0x31409081029143 0x6e44f801a9147) (w 0x35b438d811b0e7d 0x227c0568646913f 0x44439f489f8156 0x42c083889f0ec2)) (q (w 0x181e06b86068223 0x16ea44fc9430c75 0x2e8c3e648a58c7e 0x1ba2455c037114f) (w 0x191c01181e1030a 0x41404487cd016a 0x20ec08588dd1746 0x1d8408c871b0222)))) (q (q (w 0xb5c0f5873f021e 0x105a044c7e505aa 0x217c1e98d2b06fe 0x7ac04487b303ea) (w 0x1c6c088883b109a 0x1cfc08787610232 0x132c45340898fca 0x1d8445583ad0c6a)) (w 0x44441d873f021e 0x1cfc13487e50b86 0x2d58fca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425616528745694349412614150),(5,1026919682631073927),(7,1026919682631073931),(8,8993636449),(9,657604719695413264),(11,11677450286),(13,411078048925834403700286085957162316939298),(15,123154966519841),(21,109412029908202684592807978),(22,316941969902793790644325793824),(23,3122240455364105195389349438561857214248787978),(25,13825007680),(26,120410416308363),(27,516155),(29,97866601668647),(33,247610677356250354299502420008),(35,1134992874514653248),(36,9335137990317962666160),(37,19109680895795185690677187267669344262),(40,3166841946425577600608726120151796729356886022),(42,703177750965524787600633831443),(57,62871669612204502599942280),(62,5132046387553381315203106074067082),(64,1427393349677757698625255076527183845929484305),(65,1523798),(66,8117522243524672831628),(68,75873953128481),(69,6936818041062713122950),(73,986399381686542483),(74,9298244509316631060680),(79,85771571175457),(80,1013430326641533073),(84,15100682375),(95,163425615864559321056148537350),(100,1589803657770385434),(101,131950388969569),(102,8080511659036887793727),(103,96718788228421267012976657),(104,8412701688745696755869),(123,123708816728209),(124,14698070155),(125,8301994203254759858316),(128,87971467542675),(136,7651205153),(138,13892804747),(143,16175112400),(149,80273610948643),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,14905419600110310195234),(159,9298240006262598221958),(160,99515601338502),(167,13892632651),(169,2089335797133173826439968242941962),(170,123156108115985),(171,1324083581899038726),(172,5771894817),(174,132502896582791),(177,125904550895649),(178,626468388938715869480406302854),(180,15100780694),(187,101716571013289),(195,8670956116773820547210),(196,14564253830),(200,2170465435547780508135207559380998),(201,13355924648406880313355),(202,76170370064718250629636177),(207,1085496717980688557),(212,9335137998015013798062),(213,1053944579064430763),(214,1053937981860438154),(215,1053944578930204810),(216,113255671062606),(222,212523165492200682788326650029407069528578917757329434),(225,72846488553454369890590864),(226,8043708236831950323793),(229,114852565058373786924490781),(231,837755296960430113),(233,34088149114895),(235,68010120971493781351317642),(248,1657386792527454249),(251,7650943033),(259,842270998598467723),(262,1080943082922844193),(270,1378133375302656018),(271,34458075581659033186435112),(273,8855450581309045489808),(275,134702658117778),(277,1378133375638200343),(281,104580717454789893650120730),(282,1819518574713471015),(284,126034796609696959604080660),(285,102816753819818),(286,76472675504756586768433200),(287,12618500737974256984086),(290,282280554205720108030715330578),(291,76170369853035322033029152),(293,103366643884202),(295,833263249520951440),(303,1630433364417265706),(309,309519165923766788923356061713),(312,129207784177803),(314,1139534415481241717),(315,7505387856700126030729720984199195),(316,1414163272303001642),(317,1414163272303001626),(318,1414163272302936090),(319,8633923006042299809964),(320,576493191252230170),(339,114363102224523),(341,1504253408134668358),(343,12765561280206010277917),(344,783679667449479193),(347,1053944579131261063),(351,1139540462862180509),(354,1139543211641364653),(356,13624533143),(357,213859307085870),(358,8412557572458780418214),(362,68727127539745),(370,2028466290842674116885172300431366),(373,827043686533867342118183862342),(389,37783175023970063871090713),(392,13651153627726515724338),(394,138550143000622),(396,76473192009120589536190602),(402,1630361895557636173),(403,1026941125456511115),(406,14564319433),(411,911194596387658596399815712833),(419,264950301641537240492568870991),(422,1139539913509396685),(423,1080965627274166416),(432,1544798451580813394),(434,120410080764043),(435,33067857343278268256500813882572209388418291269666),(438,122105529621681316286636066),(440,126941195970631135958482956),(444,1139543212648104124),(445,9298244509314483323048),(450,1504246261309063238),(451,1504246261309063182),(452,1504246261309030414),(453,1504245711217672206),(455,9298240006267497734348),(469,34156139364739694350041113),(470,27717009470),(472,129205166882955),(475,2271877492634163252127011237855298),(476,2271877489007275099306782794203152),(479,13651113095330943262770),(485,1026944424327389329),(487,123709555286161),(488,16913399937),(490,4722659247634904252433),(492,594282251514012639668725186704),(494,120960977641619),(496,2332724719933924086383570313297926),(497,37783175028473663364497464),(499,132505110650929),(502,4746638506656493238599231621021722),(503,1062978718233125003),(504,96718788498638895130804256),(505,562985691509030944),(506,8892389113699277291697),(510,1058448728716075162),(513,8634062628074497917066),(518,1085496717980590253),(519,23287824446),(521,981870486714064929),(522,9335110972568891982024),(524,113254932684857),(525,1540279456911474758),(526,1540279456911474710),(527,1540279456911376406),(528,1540278906820018198),(538,1135006073687965813),(539,67705232969259177191153689),(541,12987016787981905813536),(544,9335137994165448188104),(545,2596457948433337581060219975884860),(546,1558296054712647754),(547,1558296054712647706),(548,1558296054712582170),(549,1558295504352788506),(551,139103993028781),(561,27717009467),(568,626464155521244059078708625440),(571,4722803382616404246560),(574,8855419053355559501905),(575,13577312601638273818641),(578,13825482830),(582,76170591758937147002306620),(584,1026944424931295389),(586,1139536064882999453),(587,1139540462862213293),(588,2329668603827925542803029412029136331589442111276283396130),(589,14630789210),(590,2596433184796295188168745448374294),(591,316941969755201819257287737366),(592,1585320401323024457),(593,34760233285634986286137366),(594,57491443542417847953778846112267059206),(595,1966209),(598,86321998749841),(599,12987084341976316444704),(600,12987084341976316379168),(601,12987084341976047943712),(602,123157785034785),(604,117269494144199086670413858),(611,1612413472376414278),(614,8670996655219122978954),(624,851282595698516124),(625,123154966511649),(635,15033565217),(636,2271889873848535090615370251567138),(637,16108036296),(638,16108036264),(639,15638003880),(641,1080949679992578107),(656,15975362285431414972430),(657,2064513),(658,277331515939561726010775109666),(659,2515288693821595256373964144181282),(660,4722875446257756127280),(663,9298086840439994327101),(664,111829881547431942942285874),(665,1139539913509036205),(668,1139531665762648237),(669,96718788444595699669393440),(670,76171219020335037466517712),(671,9298240006267967209642),(673,38689795660246588066226193),(674,316946805790526166453511979040),(681,827014676003788606186489118767),(684,707145415577878552),(687,7708172398800220013494626989596701),(688,109412029908191688335450154),(699,842269349062525062),(701,6899884020518647644294),(702,13651113095330339184727),(703,103367400792108542938767439),(704,1062978719373934731),(705,16443408564),(708,28186771518),(713,12550643745),(728,1139544860908814445),(730,23690477630),(732,4722780864068645797914),(733,28992077886),(744,14351864145614343323654),(745,13893189766),(746,14499438098204019736582),(747,14647012050793696149510),(748,4611978786491248934941),(749,14942159955973048975366),(750,15089733908562725388294),(751,316950432973831408656149200956),(752,13872528067959399579673),(753,139104395690157),(754,113643749973271193246433305),(755,27808651491857247890653213),(756,3547451),(757,4722803382616941117472),(759,3547409),(760,132502896591017),(761,129207784546474),(762,3547417),(763,1058470171944280203),(764,7651205209),(765,3514653),(766,3547421),(767,14499591230488700059682),(768,1085497266528706761),(769,14499591248083033849922),(770,3186983),(771,129205167079563),(772,4722888963654916128830),(774,12987016787981636993041),(775,59485042142221567771454224410639155206),(776,3219763),(777,1080977169931051089),(778,128650578780224),(779,3481903),(780,3547439),(781,247605539200151558541587791890),(782,4169256928723025125408),(783,131948912255063),(785,9335137992516986142927),(786,986391685037768838),(787,563013181245997112),(788,34155954870285606431490073),(789,124806650757288),(790,3416379),(791,1711436585595797564),(792,14942313105852063088706),(793,38690238436154151035953181),(796,576524529883922488),(797,27918336062),(799,3547457),(800,80273610948709),(801,2028448957264014187361744988487686),(802,80273610948710),(803,80273610948722),(804,1080944184179867760),(805,702641815480746012),(806,15052993570294320398402),(807,1878064824006098994),(808,1053922586415644778),(810,1585386926407163984),(811,3383631),(814,3481935),(815,3514703),(817,12322888959833724805134),(818,28723642430),(819,28455206974),(820,35063091961364546388115530),(821,13577587343757813801040),(822,16174669993),(823,3383639),(825,32342381650910976496189482),(827,3514711),(829,4722803380417380991008),(830,3416411),(833,3514715),(835,114363102462091),(837,4612194984016132833342),(839,38689869460746876463071270),(840,4169428084750050074641),(841,4612122917624927993888),(842,4722659249284238802973),(843,846779546028163206),(844,123151745294393),(845,35063091988392191936053318),(846,3449191),(847,12483043417),(848,2170475350252355925755882562535503),(849,8301953677456122576942),(850,35063092006408789468790858),(851,1062970470955974720),(853,2974043),(855,648574427944591439),(856,8633859902864313901102),(858,38689869460746876731506730),(859,14942313108601580388418),(861,522479686094880830),(862,15772278923),(863,4722929496601989447742),(864,563013181514432572),(865,68915413334124902462079110),(866,436897547735777312),(867,101166211055667),(868,14698537099),(869,4722848401019082522671),(872,1013430876330262673),(873,111229477380744087111344231),(875,4612194984014522073136),(876,120406858768467),(877,114363101438023),(878,4612194960923368480800),(880,4722659250934311682080),(881,4722645732437975711782),(882,100949254004974105169363023),(884,576493741612023834),(885,1310855),(888,106393072833234457305251872),(889,3383667),(890,9298239947434833199160),(891,4722875446258292998200),(892,2596435666116945780069997105307674),(893,85221479514136),(894,227808473316528056540720521230),(897,103371200875429273300230166),(913,80273610948632),(930,12322861933837510909966),(947,783706608773414958),(949,837749804301860922),(951,1026944424327389391),(952,128107064975561),(953,594267439294665452155839381560),(954,927821796849270862),(956,1630433364417462346),(958,981864992377716826),(960,9298240006266692165771),(962,62871779981883183280570394),(964,1026919683100868776),(966,792320313167227029267520159773),(968,871585958027251672001020698656),(970,38689574245281106435366974),(971,576517932814155832),(972,1135006073687965820),(990,123157785288762),(1012,38690238350584107506073629),(1014,38689795628726339617931296),(1020,1558330689328922698),(1024,72846414721437680665166000),(1056,981870487184056384),(1063,1026923531391565992),(1070,96768432259118),(1074,95667176218673),(1075,100949475365906288218857546),(1076,196819561537603),(1077,131948912058425),(1078,196819561537571),(1079,68917073743779361365590176),(1080,13893189713),(1081,13893189833),(1082,1657386792527913008),(1083,3383655),(1084,123152886472800),(1085,6494019569317285339151),(1086,1932092624492609558),(1087,8670811983991410868358),(1088,131956428636249),(1089,95667646185518),(1090,3449209),(1091,3088705),(1092,3088753),(1093,101167016566919),(1094,123705863176220),(1095,1585320400450560032),(1096,1540347076876484630),(1097,100953939423919584016162830),(1098,1080966724973543536),(1099,12323406875440139853838),(1100,8892344074954157195424),(1101,1134992875655274557),(1102,648581026087968817),(1103,25569525822),(1104,1139543210836074669),(1105,102814874517649),(1106,21542993982),(1108,3481959),(1109,123705595150399),(1112,1835097),(1113,1058466873409683663),(1114,129204361674891),(1115,13577312601639481630737),(1116,53332287348800),(1117,129205167055014),(1118,6845636665),(1119,15033114711),(1120,11806425149669892284448),(1121,8855419025868775497821),(1123,1067478470241165512),(1126,12483674175),(1129,11142315338119512449038),(1130,102266258858047),(1132,1139543212648243401),(1134,15100723345),(1135,259998541189180248672323338274),(1136,38689795678274732215959600),(1137,102816753729690),(1140,995363693812990016),(1141,1139543212648366288),(1142,7490080713748104462364),(1143,8412728727934975844506),(1144,1139543212648317130),(1147,1085491219751624864),(1148,80273610948694),(1149,131953073193023),(1150,3514721),(1151,1085497267132694729),(1152,1085491219751575712),(1153,1053958323832209555),(1156,3383643),(1158,132505044328583),(1159,3121499),(1161,1134987379708313724),(1162,80273610948672),(1163,1008886590141939808),(1164,837755852756664378),(1165,84671657459776),(1166,8412728729038447321295),(1167,9335079445721628926112),(1168,1139536065151606984),(1174,11476852874),(1176,1103507267595632840),(1177,1080966725309087856),(1178,16980418780),(1179,3449175),(1180,8264979065134266138656),(1182,2810191),(1183,1139536064883155144),(1184,2892119),(1185,3416445),(1186,98967590600790),(1187,14315123807345938333762),(1189,8892389110398862721088),(1192,316941969755170293510409076768),(1193,14698373270),(1195,102814740168794),(1196,12550586507),(1197,14698152083),(1198,2892111),(1199,240186966904296145429062623246),(1200,2842967),(1201,34760011924706101771681818),(1202,1835137),(1203,702614872478982169),(1204,8265069165717538734161),(1206,981870489063276637),(1207,119853613244499),(1208,1134992872366907451),(1209,837755299443515453),(1210,837755300248821821),(1211,102816082608267),(1212,119852606578752),(1213,102815746965655),(1214,1612350795918393382),(1215,8634085096041432768608),(1216,102816149790859),(1217,102816082665617),(1218,103366643851434),(1219,8043428987816060264527),(1220,3481969),(1222,1135030266030686301),(1224,1080987070167130256),(1225,3383659),(1230,11677458456),(1231,96718788228417968880746513),(1232,240187873930720264126225162266),(1233,3449203),(1234,1053962173465280650),(1235,279805581965369832403850690582),(1236,76171219020309195453202601),(1237,8634062630277010899082),(1239,102816753819802),(1241,11812593833),(1242,11745435793),(1243,8633918497494601515146),(1244,9298240006267967594703),(1245,7600959369563341914247),(1246,13872528067409711112248),(1247,3416435),(1249,15101173920),(1250,1085491220020134095),(1251,11745411121),(1253,114363102060679),(1255,1666400589322010674),(1256,1053944579131490442),(1257,80273610948654),(1258,2596309380213084992755351517659162),(1259,120960977617083),(1261,1261591),(1262,1261715),(1263,16443449524),(1264,227),(1265,9335151511563212128465),(1266,129207784136843),(1269,129207314800838),(1270,72846488503903778604712080),(1271,71032730817082911062605962),(1273,1139543212648317098),(1276,37783175050993312379519038),(1277,932356185352691847),(1278,129205167063215),(1279,10537353361),(1280,79169199742992),(1281,1139544862318485724),(1282,1008909131673985168),(1286,9335079442422691348680),(1288,3481963),(1289,123709823721632),(1290,139104060407989),(1291,1026919682631098536),(1292,12685009069),(1293,8194885795656261540338457639125021),(1294,11745444009),(1295,1053944579131490459),(1296,98967590600818),(1297,32644945066126123295170586),(1298,9335151511563212128460),(1299,3416427),(1300,1058466323049865370),(1302,1020139063865796266407922106416),(1303,16443400338),(1305,927820692370874383),(1306,1080959577744744497),(1309,14020088508102268911676),(1311,139104060383445),(1312,11208441991),(1313,120410684874902),(1315,1008926723860029584),(1316,13577366650333239574576),(1317,1228833),(1318,139104395952333),(1319,702630265642000443),(1320,1026942225639629000),(1321,1080963428250878096),(1322,1085497267870892232),(1323,851282596235452572),(1324,123709823778973),(1325,1026942225639669967),(1327,12550750362),(1328,1099008066215444544),(1330,837728358858350635),(1333,8264843975289668640829),(1334,123156980039743),(1336,102815075901590),(1339,15100756113),(1342,11806479192865823432736),(1343,1139544861244612796),(1348,4612122917624525439038),(1349,316941969902793790644325449754),(1350,8634067138824709456076),(1351,96718677547956825762299933),(1352,13356005721448725102666),(1354,7626978365443625596448678370082841),(1355,12765709902292852490266),(1356,114363102093451),(1357,284757342233196325944452268046),(1359,783706608773414975),(1361,1139539913106481325),(1362,1139539913509298381),(1363,9335137998014477091017),(1364,2596433184796258281169245700333590),(1369,57128644842754463595454510),(1374,8634067138824843673804),(1375,284757342233196325944452268058),(1378,132506252337354),(1381,13208386732862775025734),(1382,76171182131347190535807180),(1383,1612350795918622790),(1384,1058449279075721355),(1387,13960339531),(1389,8670996659067816632520),(1390,123709823844509),(1393,8892357587952868163744),(1394,8707921672962785788108),(1395,25922278635098153394501803082581803034),(1397,103366642786331),(1398,11677671470),(1399,123709018407072),(1400,9335133493863080427692),(1402,1612380482799722594),(1403,35062095688549283613900825),(1405,1085496717980852429),(1406,103366643826845),(1407,103371201285304118458114094),(1408,123617277192009961460531234),(1409,10738704523),(1410,15234949258),(1411,120960977633482),(1414,1139543212648267957),(1415,1013430876397740232),(1416,34155954829744963448070176),(1418,810743601982406702),(1419,981886983818403975),(1421,11806479192865622065184),(1422,1013427025824710702),(1425,13872528067961144795192),(1426,309519769796358258534916530202),(1427,1062978719844114637),(1428,124524082079557739037982752),(1429,70730204164734479723225288),(1430,307042983687456028022492430370),(1431,15680516168160702685264),(1435,316947410474810426097557692478),(1436,139104060408025),(1438,76473450479738995181469900),(1439,136128400889713847613745612530153840263174),(1440,139104597278893),(1441,1310743),(1442,37783175023970063871311901),(1443,284758853980834210783664201807),(1444,132506990485703),(1447,76473450488742895968469198),(1448,96217066455174),(1450,990912329109102794),(1452,123155772022812),(1453,37781330205425513064038426),(1454,8670987639222433071242),(1455,13208386729564038815814),(1458,129206576603275),(1459,11476877450),(1462,6368958896100940945220405467365416),(1464,9335137998015148269772),(1465,13624410251),(1466,623989789920938291659305222299),(1469,114363102470279),(1471,12618090910408166268950),(1472,12618090910408166268998),(1473,13577380161131853250608),(1474,13429788193594314203180),(1476,10738704531),(1477,123709018464416),(1478,27808651550416138681237526),(1479,122105197422654854925770786),(1480,851283146058317978),(1481,1139540463198052540),(1482,240187873930756292923244126234),(1483,132502896590993),(1484,1058449279075868826),(1485,132502896615594),(1487,132502896558225),(1488,15100780698),(1489,15101026461),(1492,27506309415048039130251290),(1493,16443449544),(1494,8670987648019868237962),(1495,139102986313901),(1497,8043708243427744768027),(1498,109963579097225),(1499,9335079442422691332250),(1500,1085481323207401670),(1501,1630433364417462314),(1504,1135011021960126620),(1507,67707557569739948162424879),(1509,14698152075),(1511,76473561110659443088392348),(1512,206716776783960),(1514,120409141239978),(1515,1914089222441812010),(1517,14020102025498757791836),(1518,14698569875),(1519,139102919409821),(1520,10134569046),(1521,842258351731556380),(1523,14832787602),(1524,1135039612953682121),(1528,76472970819354333613261007),(1530,837768498281513018),(1531,8412526042313250930856),(1534,284755528881373902945917337626),(1536,8633913946059842347066),(1537,103366643761291),(1538,102816149790893),(1539,139104060145844),(1540,98967590600768),(1542,38688983890914605919617038),(1544,6510288960),(1545,102814740168768),(1546,5302181952),(1547,13208332681419566997542),(1548,1135026963334570077),(1549,19109822912278910582534009236425588762),(1550,837765749569536138),(1551,139104395583661),(1552,102816082665626),(1553,1008891537675518010),(1554,85768417255452),(1555,927820695726727249),(1556,8892375604000980631728),(1559,8265123232005697019962),(1560,12322906976431257542726),(1561,1139542662825058485),(1563,810743601982406719),(1565,138548129734672),(1566,9335151511563211866284),(1567,1139513522210095274),(1569,71032730812578761746538634),(1570,11208491143),(1571,1058448728514551943),(1572,1135028616763613340),(1573,9298172442926029996188),(1574,12618090910408098652182),(1575,96768768532615),(1576,13577312604388663500847),(1577,26599578134329822517215302),(1578,8892357587952868196564),(1579,12765628834750780792858),(1581,13355929156955920621615),(1582,129207314809039),(1583,123708951314577),(1584,34760011924705551143452694),(1585,12482977850),(1586,9335133493863080427697),(1587,1794195),(1588,657601420891725911),(1589,108863396315271),(1591,120407731691654),(1592,113256207949902),(1594,626471413208890032881357258924),(1595,129204428857483),(1596,1053962173465305226),(1597,2292167330180429690711001501270038),(1598,102815545606278),(1599,76473450448210498046886069),(1601,1080994218401956011),(1602,128657693171867),(1603,2332717292293872877564855278870554),(1604,284758551638698843234070356047),(1606,1013430876397707463),(1607,13208386729564038815782),(1608,981886983818363015),(1609,1058471271456170138),(1610,9298086833846011830353),(1611,7600761199081552486428),(1612,1368218),(1613,102266662445211),(1614,132505044336774),(1616,132506990280872),(1617,1135020364117237831),(1618,8892393618396201476263),(1620,1053962173464789126),(1621,96768768565387),(1622,113810930229382),(1624,14698070163),(1625,7160314584412432151217942154641471),(1626,1562817797892571196),(1628,1139513522210095258),(1629,11745288330),(1630,66196326490280453752537226),(1631,34759975017706604842237978),(1632,6863017556718577172626),(1633,14020088509200706527261),(1634,7651336297),(1635,103371422700243763445039126),(1636,15828315341412536877078),(1639,13355924648408021327914),(1642,10134568984),(1643,1080962878159519856),(1644,8265123242997524987979),(1645,67707889381477186628796509),(1646,1008905284121591904),(1648,98967590600806),(1651,131951059410991),(1652,96723363782084074471358512),(1655,11806353092076257116185),(1657,123315045737123898500644930),(1661,11812593799),(1663,120410483581067),(1664,1261601),(1665,1085496717913841871),(1668,1013428677307007121),(1669,8412728726285708402833),(1670,1026919682966642856),(1671,1228827),(1672,221207),(1673,13577312602188029632529),(1674,1049464069583937707),(1675,113647882318670430227349560),(1679,11812593707),(1680,1693417239149862968),(1682,131948912320545),(1684,1139543212648169648),(1685,132506252443793),(1686,9335079445721628868768),(1688,1085497266528444561),(1689,139104060121269),(1693,1080925489059192903),(1697,138546787393625),(1699,102261091672122),(1700,9298086840441269624910),(1703,56081603305559),(1704,14020660473500275490876),(1705,76169927396920719559073873),(1707,13577884622014814830640),(1710,8670987648569691291822),(1711,1080972771884539985),(1712,981838051121242199),(1716,1310867),(1718,10537279627),(1719,1532051),(1720,1067478468093370536),(1722,111230030823565154772009007),(1725,284758551601751309691830812694),(1727,8855450578559863881872),(1728,8043618171438351753274),(1730,8892357587952935330001),(1731,835673),(1734,13577366650333239762992),(1735,100949475365900790123339790),(1736,15704342617),(1737,1139534415481405600),(1739,2596457949037431551480811812552726),(1740,102816351084694),(1741,102816350814342),(1743,120408268660891),(1744,1008905284121591897),(1745,2373326681574384249572409773228066),(1747,34155954829744962843967513),(1748,72540936247717695433596960),(1749,80273610948665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb642a582970b61 0xeb413486350d72 0xe641e584090b9a 0x34ac26184c110be) (w 0x213416a88630926 0x44441d88ab0216 0x43c3b081190e36 0x22604487e50e7e)) (q (w 0xcd4044805700dd 0x1d846858491096e 0x1cfc08c871b021e 0x42c088883b0fca) (w 0x30c07a42d5909a 0xf2c205808900ae 0x1d8468582d50986 0x1cfc08c810f0e36))) (q (q (w 0x42c088883b0fca 0xb1c30e4057909a 0x3d60c782808113 0xe94259895d0711) (w 0xa062e484708223 0x2b9a16ac2ad0a75 0x42408580b5018a 0x304400880ad020e)) (q (w 0xdc3db87d50b6e 0xce4562821285af 0xbec4458ba902f6 0x79c4d281970512) (w 0x304c0b088bb03d2 0x23744ac8109016a 0xdc3db87d50fae 0x32ec65681e886ff)))) (q (q (q (w 0x1ca2205c259015a 0x102c1bf84178862 0x1f541f282d70fb2 0x95c30342d78fae) (w 0x2784621895906ff 0x1d2c23387d888e3 0x132e45c87d8896f 0x4140928121096d)) (q (w 0x8cc05a833f171a 0xc0c21086710cfa 0x12de2808381087e 0x2e8c3a580b7167d) (w 0xe9c1d180610fb2 0x8cc01e84b70e12 0x19f4618838b0556 0x2e3433a86710cba))) (q (q (w 0x1f443b687db0842 0xcfc1c080370f6e 0x186181843f0a02 0x251c32e85530595) (w 0x8cc5d4842f0d02 0x1f6c08480b50e52 0xb2e051843f0fa2 0x19c1c0846d08d2)) (q (w 0x14ee0918a70896f 0xdc3db84b70e96 0x22e462944b78146 0xcfc25b87d9074e) (w 0x12de03083030a02 0x1d2c23388dd0fb1 0x1edc25b87091146 0x12de03080a3006e))))) (q (q (q (q (w 0x28c08381250995 0x19fc49b841b00c2 0xc0c19f84b7088a 0xb2c21387288997) (w 0x106c2658709073e 0x11141a3867f126e 0x140419f8061096e 0xe12030c3030702)) (q (w 0xb9407386fd00d2 0x24dc21080a5015e 0x1a0433f85fd0cba 0x10bc21384470d0a) (w 0x2be4f0851480d3 0x2452073c4170fa9 0xb2e05580ad06fe 0x1f543f28a4b17f9))) (q (q (w 0xdfe45c8c86868f 0xd1a213c1611175 0x1d2c05a82cb08ce 0xd1e06d87d7018a) (w 0x19fc49b80690afd 0x1f7c01983e5088e 0x1f543e9876d0fb6 0x1f9405a810b002a)) (q (w 0x1f62034c7290fae 0x1a4384812506fe 0x1f5405a810b0fca 0x2dfc3eb40698fae) (w 0x10be26487de86ff 0x23606e808d1355 0x1f8225bc3e500c1 0x10fc1f280611886)))) (q (q (q (w 0x1863e980370f6e 0xb0a265c56d0fcd 0x2f040f045538906 0x1f64237888c8b63) (w 0x2874007460788ca 0x1f5a30ec1a11842 0x2b448a84b706ca 0x1edc16587e10156)) (q (w 0x1112165c7e5006e 0x1f7a37ec6710cfa 0x2b42e987d30596 0x1edc609897a8597) (w 0x2454165804f006e 0x107a165c0ab015a 0x8bc30d488d9282 0x186e01b85690ac6))) (q (q (w 0x120453f8a2f13ad 0x229e16581089147 0x1f5c01b87b701b6 0x2b8c30380689157) (w 0xea420a87e30fce 0x19743a283870fb2 0x1d2c34082ed05e6 0x314225835906be)) (q (w 0x229c05a80d71826 0x10fc01b87b70fba 0xce41c088ab07ca 0x29c18e864280d3) (w 0x10c4626806b18a6 0x39405b846d08d2 0x48c3a587290176 0x40c08586550fb2)))))) (q (q (q (q (q (w 0x1a24222844b016a 0x195c2f7867d126e 0xe1c33086590cb6 0xb2c3e8876d0fb6) (w 0x1ae45583e5087e 0x12fc2118a9b0fbd 0x1ac1cc83a70fb2 0x181c5ed406b9156)) (q (w 0x16dc28b852b0fce 0x2ec4f0850e8177 0x2e0433889430177 0x1f6426184bf0846) (w 0xe0c1d483a70fc6 0x22ac19f87e10732 0x1ae4337857e81cb 0x145c432854b0fbe))) (q (q (w 0x16dc28a850f0346 0xc7601b87b71156 0xd7e331893d0afd 0x2ec3f189e10639) (w 0x250c45587290862 0x1f7c211835e8177 0x1f8403380bb0982 0x1ac07288ab067e)) (q (w 0xd1c08140bb80d2 0x1ca218ec0370f6e 0x1f6c23082e5014a 0x159a1a3c8ab0eda) (w 0x26f42b786210456 0x16dc01b82e50bb6 0xd1c223422b8682 0x22145bf822b00f2)))) (q (q (q (w 0x1a3417e83050cde 0x42c32a895f0d12 0x2ec3ec8429063a 0xb2c3e8876d0fb6) (w 0xcfc3f083e5087e 0x1a403580e51156 0xe2203cc9bf0cfa 0x39403c86590066)) (q (w 0x1a61c0806900d6 0x1edc08186eb1825 0x8aa035c2cb006e 0x1bcc4428b8105fa) (w 0x12bc344868d0cde 0x119c05b80a7005a 0x22fc3a58aa9190e 0x49409087d90e52))) (q (q (w 0x1f443b687db0216 0x1ac45583e50b6e 0x1f8463e88b480d7 0x278425b8061000e) (w 0xb2c01b87b70fbe 0x28cc3ce83811156 0xe04035870900d2 0x1a62148b9480c3)) (q (w 0x1ae455843f05ad 0x242428a83390895 0x152411e86b9050e 0x14ac3f18ce709de) (w 0xdc3db85b70a2e 0xa1c6034079816a 0x1edc03c8511142a 0x2cbc3664079806e))))) (q (q (q (q (w 0x12fc2b187e30732 0x16a459c856b138a 0x21dc57a825a816f 0x8f435c825d050a) (w 0x13bc432854911c2 0x1f8c03e8ac48177 0x132405b85170176 0x1f7403c87e118f2)) (q (w 0x22ac1f2843f0b6e 0x35c3ef89e10f3a 0x10c41658107024a 0x1edc03588a70e52) (w 0x18603087d3006e 0x1f9c2b686070df1 0x41c394843100c2 0x16dc3ef88a7016a))) (q (q (w 0x1d2a030c8ab0596 0x42c05a80c500d2 0xdc3db81070212 0x1843ec88ab0596) (w 0x31f2030c8ab07ca 0x1843f2406982c2 0x1f7c073857e80c3 0xf94223867f126e)) (q (w 0x117c45380b50fca 0x1f62035c8ab00c2 0x18422f88ab17fa 0x41c08587e5016a) (w 0x2e0203cc8a70596 0x1f61ca82fb0862 0x1e425d80b78e52 0x24dc03587d3020e)))) (q (q (q (w 0x1f941f284470cfe 0x18422f88a7016a 0xe52030c2cb1156 0x1843ea406b8976) (w 0x1e61f285b880c3 0x16b205dc3e50895 0x132435040e58482 0x3c00586c281cf)) (q (w 0x30242e78cdc801f 0x8ae0a681470296 0x47c4e286011241 0x148c25389650786) (w 0xb2e2e487b6847b 0xf9416bc5c90fc9 0x24dc20b841a85fb 0x17243a582af0cfe))) (q (q (w 0xbec24d849308be 0x148c4e28481072a 0x20c25389650786 0x9bc04182fd04de) (w 0x148c4e284810936 0xa42157c4a712ca 0xabc16585c91826 0x8f41ca830d0b4e)) (q (w 0x47c29189c51242 0xabe25389650786 0x14ac15782a718f1 0x47c2408921047a) (w 0x259425383c3138a 0xd741c9423d8a46 0x1c65642af854e 0xf0c11542fd835e))))))) (q (q (q (q (q (q (w 0x79451a422b823e 0xce405d430583d6 0xcb6196823c863b 0x30221a3c5c90fc1) (w 0xf0c1ca435f8b92 0x27421c4c9650707 0x288c0a08017004e 0xf744eb82cb0582)) (q (w 0x25941a384c301da 0x28fc28b84010b6e 0x148c20485ad052e 0x7a400b42cb816a) (w 0xe241c682ca87bb 0x28fc2008537176e 0x8f4115893f05f2 0xd2419c8523065a))) (q (q (w 0x8ae253835106a6 0xb2e2538ac512c9 0xf0c595422b8456 0xd264b284a70882) (w 0x148c1a58b71094d 0x1f741a482cb047a 0xb2c115832d0a46 0x17243a5422b8b92)) (q (w 0x1f5211ec0bd0246 0x1a0c62b42cb8b92 0x13c1b2432d8d5a 0x8ac2424349835a) (w 0xe262e487de86cb 0x108c59c8517168e 0xb2c16b834706ca 0xbdc5b88a8d0936)))) (q (q (q (w 0x8ac20382f30802 0x6e413e43658a46 0x120455e44078382 0x2ce422f8444882f) (w 0xf9433885170cfa 0x126c19f857f168e 0x148c1c482cb082e 0x8ac24289650846)) (q (w 0x52c1af44b7868e 0x29321afc14d028e 0x2dc425b45db891e 0xd94291835f0bb6) (w 0x2afa1b2c96505ae 0xf2c26144b79a1e 0xd9425345ef824a 0xd861b0841a86cb))) (q (q (w 0x180624981270981 0x181e09283cf1a59 0x2b72310c46d0c85 0xf9416546598926) (w 0x1a864808d2c8d1b 0x3282346c68d05ad 0x2e4c1608143175e 0xdcc546852b161a)) (q (w 0x11544eb8c55097e 0xd7c24d86590902 0xd94115852312ca 0x129c1ed868d0cb3) (w 0x1b0e19f86688d1b 0x154427680e70595 0x129c26485050a2e 0xcfc22286811422))))) (q (q (q (q (w 0x2a9c1a383890d1a 0x8ac22f89210976 0xd94253835f0d42 0x39e24d89650a46) (w 0xf411e8621017d 0x1fc171830705fe 0xe1c22584450262 0x197c3418569070a)) (q (w 0x1aa435684d71346 0xe2426485050d4a 0xfdc1a38517067e 0x315450185a90732) (w 0x1a8434680e7097e 0xd94253896506be 0xb2a073c49b0a46 0x12fc32e83990dca))) (q (q (w 0x1b0c2b1845f0d9a 0x278459e83470992 0x176c34683650456 0x126c29184a712ca) (w 0x39e1c480e70ad6 0xc0c34d858d06c1 0x7541ee41318992 0x13ac2838151030a)) (q (w 0x19744548a110cc6 0x106a0eac3030b6e 0x4c40ea86750b0a 0xe2434683030992) (w 0x16a416583470a2e 0x31541cc84051406 0x10fc2408659097e 0xd94253835f01ce)))) (q (q (q (w 0x39e16b89650a46 0x4c62408aa71241 0xafa0d5c3490355 0xe641c341d58a6e) (w 0x141c3558446847b 0x8ac0738484857f 0x8ae1d68b2881cf 0x1082165c3e5088d)) (q (w 0x1e343aa42d787ca 0xbfe07387d90f82 0x2b92183c8a505b5 0x16221a3c50f06e6) (w 0xd7e2b283499346 0x13921b0cb4f0b51 0x8042a543658602 0xf7633b84208713))) (q (q (w 0x14e2242c89f0b3d 0x7d4115449b8572 0x148e4498386894f 0x1b8229cc64f0c75) (w 0x1974333458581ce 0x5660ac87d48b1b 0x199a310c465095d 0x16fc242464f9422)) (q (w 0x7344fe44858a32 0x1a361d284b28cb3 0x19ea0b7c16f09f1 0x119423b44f98732) (w 0x8ce4bc82328d37 0xdd61c983751655 0x1b92352cacf0fbd 0x1b5454a46ab8b1a)))))) (q (q (q (q (q (w 0x172c08846c38c6a 0x12cc4a08b7e8223 0x36c65e46cd8856 0x1d164c88bce8de7) (w 0x11da3cec9090891 0x1ba2432c5c108f2 0x1b82449c0bd053a 0x994028489f8402)) (q (w 0x229623782ad05c2 0x229e089829d0b09 0x1992455c56d0c65 0xfca456c30310fa) (w 0x15b435f48af8402 0x7e40fe84b88d7f 0x182225cc2dd05b6 0x58444a48c58992))) (q (q (w 0x232612a8294912b 0x78c0bb81c919ad 0x90413641c98482 0x72644a81c89197) (w 0x42225bc33f096d 0x7a20e4c1c9050e 0x22540e4825b0506 0x233e44a81e88393)) (q (w 0x2182125c24b04b5 0x20ac1668b451866 0x31406d84310ebe 0x96c12e873d051e) (w 0x206c46781a31b32 0x225442f88490fc6 0x30cc57841c98392 0x19244998206912b)))) (q (q (q (w 0x233e0e480ab015a 0x724467825303d1 0x233c0d0892c919f 0xf9437e41c98392) (w 0x193c28546fd9702 0xdbe1b785248c9f 0x3282467c56d0ac9 0x762468c1430a6e)) (q (w 0x69428a41d983ea 0x240c4d548d786aa 0x23aa46dc00d01ba 0x284a470cd2902fa) (w 0xaec57e48e58246 0x23ce0d38c0291cf 0x127a314c3a50c51 0x1e2224fc39905f6))) (q (q (w 0x17c40f18789840a 0x13241af48f58442 0x201429887fa86bf 0x24063fe880b100e) (w 0x2082481c97f1069 0x128e41d88110946 0x24dc2f586d90839 0x7d4524441d8b12)) (q (w 0xb5e18182d68db3 0x2416240848f06b9 0x126a1bfc37f0fa9 0xefc414449b891e) (w 0x35ec3d243bf905a 0x1ecc3d187af0f5a 0x242e1638060920f 0xac2488c1f30bb1))))) (q (q (q (q (w 0xac64ce8a6d1216 0x128e41d89030945 0x248e073890b0cc9 0xf941df487d90fa) (w 0x1c0c3fe43bf8ace 0x474559849c8acf 0x5c07387a70562 0x1f62492c7250f46)) (q (w 0x25a441c492794d6 0xab438046138c26 0x24ae0d185109253 0xe52446c88d095d) (w 0x313c09a44f989f2 0x1d1a497c1e71302 0x1e6c05a80c5190e 0x24ce3d182b1006e))) (q (q (w 0x3143d28747022e 0x18401b879b01b6 0x21c4366493b8952 0x1894392804f0f4a) (w 0x28c05688830f46 0x414148810b0212 0xdc3cd85b71276 0x2492366c7a10f66)) (q (w 0x12a403087b313b6 0x422492c0370f36 0x1e6c01a893b9106 0x249649287a5006e) (w 0x249406d89330f49 0x1b3415d8747022e 0xdc3cd84a900c2 0x32fa366c7b30f42)))) (q (q (q (w 0xa41c982fb0672 0x57c12d843102fe 0xad415c8285162a 0x5fe05a80370f36) (w 0x24963b78b7b15b5 0x9fc24d8b7b0d45 0x2c743b780370f36 0x112a499c7ab0b6e)) (q (w 0x15a4367868315ae 0x1ebc2648933042a 0x1e8c1f2817f124a 0x34c3d288830ece) (w 0x1ecc05a80db01ae 0x16dc58e876f0e4a 0xdc3cd87ad0f56 0x1af4218890682ff))) (q (q (w 0x28c44187a31146 0xa3c10a82250212 0x5fc01b879b0e4a 0x1e6c1418a5e8ecf) (w 0xa9c44148a3806e 0x1d9c45182950212 0x1e9c58e876f02fe 0x1eac3d085b70d9a)) (q (w 0x1be20bfc0370f36 0x1eb457687a3062a 0x1ecc3da846f0b6e 0x36c3d280c50e8e) (w 0xc5601b879b016a 0x365a366c0271349 0x1be62db8a6d0562 0x19c433e8ad70889)))))))) (q (q (q (q (q (q (q (w 0x1dbc1f280a316fe 0x11bc3d585b7163a 0x1be4091874715da 0xdc3cd80350f4a) (w 0x220c3d180a30f6a 0x4243d981050216 0x242c3d0817f062a 0x12746888a8a806b)) (q (w 0x5fe2db842b07ca 0xa2e1458a190425 0x1a1c18acc491919 0x1be621f83951976) (w 0x2c5c3e581891389 0x10f44e24767806e 0x72c3b381c90f37 0xd7448482f30dce))) (q (q (w 0x2a64642844918f2 0x10fc37c8109016a 0xe5403080e30b32 0x1d9e28083930672) (w 0x222c0bd8a550425 0xddc0f381970512 0x31e41ae816103d2 0xe4c06d8957104a)) (q (w 0x1efa3d5c1091532 0x2a643d589d11b3e 0xc523d5c0370212 0x1eac65d868719fe) (w 0x38c2cc85010ece 0x33fc65d4315872a 0x255a3b3c7ab1052 0x1efc08488bb02c2)))) (q (q (q (w 0x1d9c5b28c5d1976 0x1a445d4767806e 0xc4c1778b749147 0x228c58b89078312) (w 0x2d941a58cbb0212 0xe4c1ca80e30b32 0x7f44524925887e 0x5431f85fd00a2)) (q (w 0x1cec2248b510d0a 0x256408480b501a6 0x210c3c587f30df2 0xdc08989250f92) (w 0xab407185990b6e 0x1d9c1c9833900c2 0x32ec4514113862a 0x44c38b870716ca))) (q (q (w 0x32ea089c037062a 0x243c22543158d7a 0x15ac1f283390b42 0x21c20880830ba6) (w 0x1efc0708b170122 0x1f343c089e1159a 0x12f425d87c50ede 0x42408388a3016a)) (q (w 0x16642db8037062a 0x32a225dc3c30776 0x32ec0848b5101aa 0x84c0bd888a8df3) (w 0x79c4e881970512 0x32ec084816103d2 0x9ac3e546f98df2 0xa2a135c7070f92))))) (q (q (q (q (w 0x6844bb8a1d04a6 0xa2e4ac892f01ae 0x12ec37c800d04d6 0xdc08983990786) (w 0x18415680e3006a 0x9ae006828a8227 0x19bc04182fb1121 0x1ae41cb84570146)) (q (w 0x292406c835301f2 0x1f243e58d810402 0xe641e1826b0e0e 0x117c0308035006e) (w 0x6244e2826a81f3 0x3e41ca8cff0f7e 0x117c01a8037000e 0x1be41e187aa81f3))) (q (q (w 0x3e601a80f91976 0xeec1e1838f1b01 0x140418a87671146 0xdc089846f01f2) (w 0x3e60718599006a 0x41458180d70e91 0x2fa43434113806e 0x48c3a4826b0786)) (q (w 0xdc65d83150226 0x44e01a80f90b32 0xf0c135c0951589 0x228c06d86f918f2) (w 0x41c091874912b2 0x166407c81130212 0x1e6a07cc035006e 0x2b141ae8c8505e6)))) (q (q (q (w 0x228c06d86f918f2 0x138453f41138212 0x11546818a2f0426 0x274460e86f30902) (w 0x240b08b1703ce 0xa2e08381230212 0x12f468b856b0821 0x1ac44283c30ede)) (q (w 0x112c17d867f072a 0xf9419c82691752 0x1efc04185d318c6 0x2d440668091010e) (w 0x1c9c3e787cd0516 0x16dc01b81130f8a 0x42405a810700c2 0x1ae2058109022a))) (q (q (w 0x21e06b81a112f5 0x1ae01a80f900d5 0x24601a80871975 0x16dc1cb849f0725) (w 0x1f040418d470592 0xdc051801f0122 0x246030806b006a 0x16bc348852b0f95)) (q (w 0x5fc23287cf04d2 0x5844e887c70f9a 0x3bc0768b510f7e 0x1c9c06180c1018e) (w 0x42403080830252 0x1c1c3e081070216 0x4240838a05006e 0x1ae03580350122)))))) (q (q (q (q (q (w 0x246655806d1531 0x1d243df8d471341 0x58463e8c6f1846 0x308a066c0b5006e) (w 0x3e62db80370196 0x12bc344879d1965 0x9044518c3d131a 0x22c413680e10486)) (q (w 0x2d42db888b0de6 0x41c0858339019a 0x382089c0090212 0x32fa0bfc2fd06a2) (w 0x2044410883b1162 0x5fc06d82890226 0x3e400481e9016a 0x41c0858339019a))) (q (q (w 0xe4c1ca82fb0212 0x26d4101806d0416 0x41c048812111ba 0x332048c40b0212) (w 0x2440f38161029e 0x2374083810b0242 0xd4035840b0212 0x117c28b82be80d7)) (q (w 0x2d1440685ad1a66 0x1cb412184c90862 0x9741668061100a 0xa1c405888b07ca) (w 0x5840f481850512 0x3143fe8b510e9e 0x200c05a80db01a6 0x1eec45188070ff6)))) (q (q (q (w 0x4240358035006e 0xdc03587bb12b2 0xdc04387ba8123 0x24405680ab0eea) (w 0x2fda01ac06b006a 0xdcc1ca406b9366 0x2fc42614087872e 0x3362de88628123)) (q (w 0xf0c08f8091123d 0x3e61e1811e8123 0x1f543f285310fad 0x1ad2089c7e10fbe) (w 0xd7c3f2414f8672 0x5fe07387e10fbe 0x12ca101c429095d 0x2b408442418852))) (q (q (w 0x21ba145c0db04db 0x35c215fc4c10812 0x35c5f142c989ba 0xd7e2438a4c85fb) (w 0x33521b9c0c10959 0x170c1f8438f8df6 0x10262498a5887e3 0x18820ccc1991735)) (q (w 0xcbc3b8440b8b82 0x115e2e5868c8823 0xb52243c5c70021 0x16f42f242d58b9a) (w 0x236006808c893f 0x1e3218cc00d0631 0xb1c0ec44ad806e 0x33e2e480ce83b3))))) (q (q (q (q (w 0x22aa163c6591255 0x47c29e44bb8b7a 0x14f608f8a5489c3 0xd22e1c9a70069) (w 0x16fc22145c998f6 0x16fe01b88a68887 0xd20b7c4d302dd 0x17043f445e59836)) (q (w 0x14a62e285288c43 0x1872312c0d70c49 0xb9c025461d81ae 0x5fe030817e8097) (w 0x1bd22a2c5cf0a89 0x43c45243d187a2 0x196607382dc8b9f 0x1afa343c5c50ded))) (q (q (w 0x172c3f645bd8b7a 0x23040f5885c8b97 0xad4315468d85be 0x37c103462b8572) (w 0x21cc4638392840f 0x10045b88a8c8d23 0x364c49a8ae30792 0x1afe0e9897c8793)) (q (w 0x1c62291c523112d 0x219461246f380c6 0x363a37ac67b1a86 0x7cc38846f78b1a) (w 0x1bee33d87c08df3 0x1d9e33d8d530bd5 0x14e44df83bf12dd 0x155468a85508ee3)))) (q (q (q (w 0x14b62f9852d068e 0x2cf22f9c2690e4d 0x63c667452d8a5a 0x1d2415687ce8f1b) (w 0x237c0b7479b92e2 0x1e26104878882df 0x1baa3cec3030835 0x2f9c22e47ab8242)) (q (w 0xcac52a445d88b6 0x1f74475852b072a 0x143c16485148fd3 0x1ca403e87d48593) (w 0x39c2c489370fae 0xf0c153407d80c2 0x36406a8914854f 0x39c608867a8fdb))) (q (q (w 0x1fce1cc810b00c2 0x21761c989cb1485 0x21743f9c7f30fb1 0x1fca437cbdd122a) (w 0x272c4e889d7123a 0x4240828a291482 0x36c15b47f38fba 0x32425848918fe6)) (q (w 0x7a43ec82a3030a 0x9c22f891d0fce 0x22cc4398a0d0732 0x22441a88c5d13d6) (w 0x2d43ee80e70216 0x31c3a580db0f6e 0x27ac4e840c98fe6 0x41c011c023004a))))))) (q (q (q (q (q (q (w 0x3263f980db0192 0x32606487ed1235 0x1f8c51286d70fcd 0x21bc3b783c3080a) (w 0x27ac0f5844d0fc2 0x946278397010e 0xe643ee80610212 0x3245ee891510ba)) (q (w 0xb0453f8acc810f 0x84c202814513c2 0x1f74681876f0776 0x274460e806d0252) (w 0x21741cb802703ce 0x1fb406c80c908a6 0x21a064c0db018e 0x21e3ee80c9064e))) (q (q (w 0x36c3f680d90045 0x8e0438105020e 0x84a043c11b0cf5 0x32650e8513039a) (w 0x5140bd8c9b04b5 0x3240cd81df0426 0x326083810900da 0x218a08dc38d07e9)) (q (w 0x34ec404419b92da 0x1f8c1d287d283bf 0x115c4a0879c864f 0xeee51a86e0871b) (w 0x12bc25983a119e5 0x6f618f81bc8743 0x124c3008a131261 0x1f8c5c187de87eb)))) (q (q (q (w 0x1f4c1d4844d81ce 0xe2a229c7e30e12 0xe1a22bc6670cba 0xc0c5654387867e) (w 0x52c08f82128a27 0x1f744904213828e 0x124c3ac89208c03 0x1d3c14e87d28edf)) (q (w 0x1fce0c788068fdb 0x8ce073840f0465 0x1b0a207c1f30b7d 0x63c37445bf8862) (w 0x1cfc59b873890bb 0x160c512486f8e62 0xe222c1c2ed05de 0x71c5ea43898752))) (q (q (w 0x214a439c2b90b5e 0x217c41588590a62 0x7d42a548919036 0x268c4c48891112f) (w 0x5fc48585890cce 0x126c0738c050d46 0x8540e685170ad6 0x2a8c2c181c7051a)) (q (w 0xe6415c85af0a6e 0x5245a089df097e 0x21c42a5449b90e6 0x44c4488c5f060a) (w 0x162433389a31312 0x32141c0803501ce 0xae4148828d042a 0x126c2408517038e))))) (q (q (q (q (w 0x113c15c8149180e 0xae40a48c06860b 0xe2450088c08293 0x18fc4d189890226) (w 0x16ec2c48667002e 0x2d1c3d2454b81ce 0x1ecc3d687af0f46 0x42c2a5890b15da)) (q (w 0x1f4c1d587a08a97 0x4942a5872d100a 0x1e21d5c1070216 0x217c41587b11216) (w 0x9540f183ab1036 0x85422f80e704ae 0x71c14880b5051a 0xae40a48517039a))) (q (q (w 0xc14227849b0902 0x1e457585388293 0x178c0a441c787ca 0x61437141498572) (w 0x956134874a83c7 0x912072c24301c9 0xb740db8077045a 0x18fc07580e905b6)) (q (w 0x119c0e240778bfa 0x3a62f5867b192e 0x1112075c2550e3d 0xcfc38d83e5196a) (w 0x1c24156846f0e1a 0xd8c1b58504836f 0x5c40b384e6838b 0x1ccc08b872882cf)))) (q (q (q (w 0x43c3aa41718e3e 0x1f2426487c6845b 0x956214867a848b 0x42212bc49114b1) (w 0x197c1c542b99532 0x34a4470821086c7 0x39c60a84568757 0x1f8419f844f80c2)) (q (w 0x2c9c59e44578fae 0x804170449b8a56 0x30f438a82970232 0x1784051856b11ba) (w 0x1f7c0738269189a 0x139e2a086df0c7a 0x1f1c4ac8d6f0c89 0x97c2a8454b806e))) (q (q (w 0x7a401c8331030a 0xbec2768c6b02ba 0x139c65f859710a6 0x1f7c0738d8704d2) (w 0x1a0c42a88dd0e72 0x24dc44286811422 0x42405a844b0cfe 0xcfc40b816112de)) (q (w 0x214401a828b104e 0x242c3d6854b1146 0x97e01b87c70292 0xab42e781fd00a1) (w 0x97c42b405188de 0x1a1431f85fd00a2 0x214405a833f0896 0x228c084882712de)))))) (q (q (q (q (q (w 0x1d6c2a580150516 0x237408387150246 0x39c3c387f1107e 0x1ce440b80350fbe) (w 0xdc3e3890b0f5a 0x97e65281e680a3 0xe4a043c3a7010d 0x1f841cc818f029e)) (q (w 0x5c3db89ef0cf6 0xe0401a802301b6 0x258a0a7c7e501ce 0x27840a787d71082) (w 0x2d43f282fb0fbe 0x13e43ea87290856 0x49439487d90856 0x1bac3d581090216))) (q (q (w 0x39c1c08035015a 0x1baa0a7c7d5122a 0x22e433d43318216 0xd41e187d909c6) (w 0x139e1cc80e70702 0xe642738ce70899 0xd41d686b90726 0x5a27cc0e70702)) (q (w 0xd427c854b856e 0x10bc3f244f98702 0x39c3db818f0c9e 0x1f841c080350672) (w 0xe0401a84f90a96 0x2d4136442f922a 0x152e54b86a689f3 0x1f9c3f183990fd1)))) (q (q (q (w 0x1a24205860d0966 0x1f64215854b1212 0x3b409180ef0e52 0x1bac084810b01c2) (w 0xce438480e7015a 0x13e40b081e90a1a 0x10bc48a83510fae 0x117c232894a8a97)) (q (w 0x160c4b187e48b07 0x1ca43ec8d0d0856 0x38406481230412 0xe5c1c9810905f6) (w 0x7a43ee80ad0dd6 0x1f5c48a816103ce 0x13e4011854b085e 0xe6422640c9922a))) (q (q (w 0xf9422583390726 0x199435c86830fca 0xe0401a8ce7075a 0x152e3eb84f901ce) (w 0x112c19c84e70725 0xd407386650d06 0x1f941f284f90702 0xe0401a80170a96)) (q (w 0x10bc06481870fae 0xe6403e40c9922a 0x1ae43f28ce7089a 0xe0401a80e7075a) (w 0x11ac18f83b680fb 0x1f9c2228b811512 0xe543f4833905f6 0x1f443ed83990726))))) (q (q (q (q (w 0x1994341867707ca 0x15041c0803501ce 0x1f641e180b6830f 0x304425940b78fca) (w 0x61c05b84a909c6 0x243457d82f907ee 0x1994344867700fa 0x5c3f289e1075a)) (q (w 0x1f740738381006a 0x1f5c3ea814f122a 0xd4406d845c80fb 0x32448a842700fa) (w 0x245203ec7d5029e 0x1f540a780c90516 0x16a41798690816f 0x1f643f38ac5144a))) (q (q (w 0x117c420846f0672 0x31403c844b0e96 0x39c01a826d016a 0x1f943eb83e50fba) (w 0xf94304856b0702 0x1f7c26480b70fae 0x5c3f289230d06 0x24540738381006a)) (q (w 0x1f843ea814f0192 0x166c53040b780fa 0x1fc28b807908be 0xd1450880050a0e) (w 0x15743ef86b50cce 0x39c1c080350fca 0x543ea876d0fa2 0x15ac3eb87e104de)))) (q (q (q (w 0x5840f48185045e 0x1fc1a4811280ff 0x1fe0738381006a 0xd43f288c50fbd) (w 0x1fc3f080e70702 0x1f543eb87e507ca 0x32403e80b70046 0x1f63ea8915029e)) (q (w 0x1b1203fc2690d0d 0x1d6a05bc8391102 0x8ea064c857055a 0x67c0e1800b0a1a) (w 0xc341e08bb906ba 0xa2c27f800705da 0x13f40c084db13c2 0xcbc1ca41138302))) (q (q (w 0x204a0a7c4fb061a 0x1344411884b0afa 0x1ec002418189ae 0x15a20c3c22f00f7) (w 0x67e272885512de 0x70e41384291701 0xefc2ad84290835 0x80a0e1c9030386)) (q (w 0x20b441d876108ce 0x20620cfc19f0386 0x67c40b881d16be 0x42c06282fb042a) (w 0x1bac136802904b6 0x23f445489bf015a 0x1994333863b0cee 0x5f40bc81831002))))))))) (q (q (q (q (q (q (q (q (w 0x39c01a8c7909fe 0x1c0a784ed0702 0x1c720bec28b0226 0x67e38d870f0622) (w 0x13fc0bc81830051 0x5e60a780ad121a 0x1c343a88911103d 0x20bc2ec87528307)) (q (w 0x66c22441c38176 0x67c0f981c3105a 0x199431d8683137e 0x27cc28a83390306) (w 0x42c05a80c50512 0x1f407386eb04da 0x278414580070012 0xe0401a8427002e))) (q (q (w 0x67e12d819b842a 0x5f40bc8027004a 0x8aa089c113029e 0x39c01a8ce70662) (w 0xe04003800900fa 0x65c1a7414f84ba 0x5c0b081e903ce 0x53e1c08035029e)) (q (w 0x216a0bcc7710c75 0x5f642a88631b1a 0x9412d828904d9 0x5840f48427134a) (w 0xc360a7828b000e 0x60c0c88bbb0b55 0x9b4062856b07d6 0xa5c11885650ad2)))) (q (q (q (w 0xf5404484c902ce 0x5643f5880f1032 0x1f400a870d102e 0x22a400b80070012) (w 0x22440c086671422 0xd4186863b137e 0x60e1c0828b01ce 0x321418287450725)) (q (w 0x22414b85ad187a 0x1bac13680c50216 0xe4c1cc85288323 0x2240e180c90672) (w 0x9b4062810b016a 0x5e42b581910dd6 0x1f451a80170306 0x199434180070012))) (q (q (w 0xc3431d89bf1122 0xe0414580e7006a 0x286c28d86b68193 0x6442b58c510d76) (w 0x3143b082d510c6 0x15c40e885b04da 0x3243c987f710aa 0x2403e80171122)) (q (w 0x1ae42dd863f000e 0x18ec4df8181075a 0xe040738035061a 0x78c14640c98516) (w 0x60e073825b02a2 0x64600380251349 0x8540c886cd04b5 0x53c14580070192))))) (q (q (q (q (w 0xa5c19886e08193 0x39c51a80170306 0x9b20c8c381006a 0x2d405d41c3850a) (w 0x78e28a82910672 0xa4642a8c5110bd 0x78c40b8c511035 0x144428b8d570522)) (q (w 0x27840e1826d0512 0x2403e8a35002e 0x1ae43328683000e 0xd4073830d075a) (w 0x326064828b0702 0xc3406480ad0321 0x1c004807d029e 0x199433d8cc88193))) (q (q (w 0xe641e183311162 0xd40518025072a 0x3241c0828b01ce 0x205c1208834829f) (w 0x60c0cd835c8323 0x97417d8297072e 0x2f1c1ea8b810dc2 0x19ec38888211076)) (q (w 0x53c003800900fa 0x199433b83bd0732 0xd406483c30662 0x66e145838101ce) (w 0x14e414b82150305 0xf942c586e104ba 0x208441d8bc707aa 0x39c1c080350e22)))) (q (q (q (w 0x2403e819b0852 0xf0c198814f000e 0x1baa0c1c28b0192 0x23f40c188110caa) (w 0xe0407380350cca 0x3241e183990516 0xd740ba819e8307 0x7341bb824f0422)) (q (w 0x60c1c985570aa2 0xe0401a8017029e 0x324089828b000e 0x53e04a83928227) (w 0x8846d086c519b9 0x39c115825d04b6 0x60e1cc83c302eb 0x2403e8035029e))) (q (q (w 0x7a40cb890d0702 0x5840f3820903d6 0xa2c00389a5004a 0x32408984270662) (w 0xe0401a8182829f 0x7ac003800900fa 0x84c22082ae8307 0x65c486814f0306)) (q (w 0x5840f3820903d2 0xa2c00389a5004a 0x32408984270662 0x44e51a822a8193) (w 0x1cca0a7cb111071 0x19ec05b88351b4e 0xf1c1e283311162 0x2403e80e70732)))))) (q (q (q (q (q (w 0xd400b80c9000e 0x9a40a740b78702 0xffc6d1414f8e66 0x217c3fa878f0376) (w 0x369c677822b0b2a 0x16ec31f82690b2e 0x17ac1b483ad0daa 0x1c004807d0cf6)) (q (w 0x60e1c0803501ce 0x15141d7863106d9 0x1cf4230808918a2 0x60c39887210e56) (w 0x53c33d85eb06d2 0x1ae4003800900fa 0x18ec4df8181075a 0xa2c0738381006a))) (q (q (w 0x15120a7c8b10662 0x214c41a873904d2 0xd419888b1029e 0x1c004807d0702) (w 0xd400b80c90152 0x2a4064414f8702 0xda423083b88153 0x2e0433d85eb0602)) (q (w 0xcc405488b10e66 0x1cac39f89230cee 0x1cc439787350e72 0x19c0738381006a) (w 0x19e2a0828b0192 0xcc445883ad0d85 0x19c0738381006a 0x2a4003800900fa)))) (q (q (q (w 0xd400b80b7029e 0xbd442740678702 0xe6412e82af04b6 0xd419881750456) (w 0x2403e80e70702 0x79c0f5898303d2 0x1c4d28025136a 0x19c0b088bb0516)) (q (w 0xdd458740a98192 0x31e405483c5055e 0x58445d81e9000e 0x19e14580c900ce) (w 0xada054c3d50e21 0x22c457b40b7800e 0x53e1aa83ee8193 0x16720bac14514a5))) (q (q (w 0x19342ba863907f6 0x1b9c31a82d91602 0x1ae42a484f5075a 0x163c24c4183875a) (w 0x192a0cdc26104ce 0x1d6a0cfc0ab015a 0xeb436a80eb1646 0x1c7a0e1c56d0b8a)) (q (w 0x14fa0e6c0eb093e 0x2f405d41e3858e 0x6845c84211867e 0xe1a045c08b0c3a) (w 0x20d2109c3a900c6 0xc2c39242419a9e 0x242c3d9424f8e8e 0x29c1a080be8523))))) (q (q (q (q (w 0x12740168a8b014a 0x29b415880bf87ca 0x40c3d9810b0246 0x38c01a85b7006e) (w 0x31439287650f3e 0xac648587a3119a 0x242c4668ba30f4d 0x20c2bf87cc856f)) (q (w 0x1a24163c66f18c6 0x1f0423283a70962 0x41c383810b0246 0x2b401a85b70f56) (w 0x30401b80c30ed6 0x2774136876a85b3 0x2e22180c2d9006e 0xc043e343058246))) (q (q (w 0x21dc2634301806e 0xce445a81a50a2a 0x12bc4a887c90d12 0x1c1c6a383a70102) (w 0x1da4071810b0242 0x20604183030f72 0x28c25a8d471119 0x1f04232808101fe)) (q (w 0xc0404183031742 0x16dc01b87c705b2 0x442514081806a 0x85412988bb1162) (w 0x2e8c08482950146 0x3142db80070342 0x2fe21580be8023 0x3fe04080c50211)))) (q (q (q (w 0x31842328ba3122d 0xc0c3288647067e 0x2b45828be11886 0xe0407f80a30156) (w 0x10fc0408011006a 0x47405f88548023 0x16dc01b883508ca 0x1fc440b8061006a)) (q (w 0x4439c8ba30f0e 0xb82008c0e30102 0x15430d816703fa 0x17f445489a3036e) (w 0x1a0433f8b970c7e 0x7240c281b90d0a 0x110c33984450bbe 0x43c156846f0b6e))) (q (q (w 0xd419f84c900c2 0x2061818c6080ab 0x194432383e500a9 0x335409586411886) (w 0x10fc3228b0517c2 0x2b405580350702 0xa5412985b080ab 0x2b40d080d70d2e)) (q (w 0x2fc02a819e817f 0x111202ac0110b32 0x2c9432340bf8d06 0x42405a80d311f2) (w 0x38e03082ad00aa 0x111c6a883e510b5 0x18dc484894318ae 0x42c0f582e10c6a))))))) (q (q (q (q (q (q (w 0x96c12e810703ce 0x58403080350b6e 0x7a207fc0b51146 0xab423780ff0512) (w 0x154071816100c2 0x38e02a81090b32 0x15a401f857300f5 0xe2c66784210ac6)) (q (w 0x197450889371346 0x132422586810cfe 0x1d843ae83e5067e 0x2d417e80151146) (w 0x1d343a883030212 0x2564071875b0e86 0x4401a803700aa 0x1542b687cc80ab))) (q (q (w 0xb1c373407b806e 0xd42db807b0b42 0x10fc01b8d810f8e 0x442cc80550f36) (w 0x2bb4127401180c2 0xa44008890b00c2 0x242c3d140558022 0x4423282b680f7)) (q (w 0xa5c31740e380aa 0xcfc4a187af15a2 0x220c21080810ce2 0x242c3d683030146) (w 0xa4403d83e5006a 0x38c00888cd00aa 0x4402a80e30562 0x4cc667878a8023)))) (q (q (q (w 0x170434d4055825e 0x16463a407b8022 0x3dc1e583f501f6 0x1f9202cc4930986) (w 0x2a3a040c127113a 0x42c091876104d2 0x33443185bb0c7e 0x68c0f140e38e7e)) (q (w 0x3ee136869681ef 0x1cfc13484310b85 0x207442a81090146 0x31940f040ff8fca) (w 0x2b40b088631146 0x20b432382210022 0x242c06d80d70f66 0x1f340478289050a))) (q (q (w 0x23e07f8541006e 0x218c4518c330599 0x4405681611116 0x34c3d9882d0c8e) (w 0x213448580db01ae 0x3fc2a080370f9a 0x35bc201408f811e 0x218c008882d040e)) (q (w 0x1ecc1fe80350702 0x3fe01b87cd1216 0x32e414a861d16cd 0xdc3e6884d01fe) (w 0xcb207fc90b0f66 0x145c284813388be 0x90c699833f0b5a 0xb3442d8185050e))))) (q (q (q (q (w 0x222c43188a303d2 0x191c0088cbb02c2 0x36c06b80d3105a 0x242c3d980ff016a) (w 0xdc3e68035109a 0x1ecc0b088f481ff 0x34c14486471216 0xdc3e6884d01ae)) (q (w 0x59e07f808f10be 0x1e2407d828303c9 0xdc3e6884d0442 0x23c42f816701fe) (w 0x3ee2dd808f8522 0x171c02b85f90cf5 0x31c47740ff811e 0x1ecc04784a682cf))) (q (q (w 0x1f94134811d01ce 0x39c04785b4836f 0xffc190816e83c7 0x18e43cb82370376) (w 0x12cc1b483070456 0x1fdc3c981e3095e 0x9a408e80e7011e 0x1cfc0db84390fca)) (q (w 0x6de1688b6c82df 0x6ee0f782650455 0x130a0f1c2690fc9 0x5bc41d81fd9132) (w 0x78e0f1873e840f 0x7ac09283d3040d 0x129c115871b10be 0x1f9402b81e3133e)))) (q (q (q (w 0x39c3d980fb0c7e 0x3ee0b7883b011e 0x14ac69484970755 0xeac45085e282df) (w 0xc1c2fd81bc840f 0x11e4332862110ca 0x11dc1d68a2c837b 0x8041da85c7011e)) (q (w 0x93e02b8297046f 0xa5c6b688f312e9 0xa0e055864684cb 0x2792142c107015a) (w 0xa16142810513c2 0x1c6c09182371075 0x23cc3f2826512ea 0xa1402b885f052e))) (q (q (w 0x20ec127871a846f 0x93e4ba81230242 0x191a132c28510be 0x9945cc80d302c2) (w 0x8dc14b80fb03d2 0x217c07d824f0346 0x149a11bc7e5050a 0x48c41d424f86d6)) (q (w 0x3ec426808a84cb 0xa1616e87e48117 0x22e14180d70115 0x840128c6b01f5) (w 0x9a41f840218116 0x22e0f58284804b 0x4943f283890e35 0x146451d84791076)))))) (q (q (q (q (q (w 0x1f92141c0cd10c6 0x34c2071c08f01c6 0x168c1cc8c270a2e 0x38c41d847910ca) (w 0x1ae4373828310be 0x3ec047885b075a 0x202c06688630216 0x38e2288a14819b)) (q (w 0x2072045c08f0115 0x33142a642838dca 0x21340408058850b 0x8446e40818a82) (w 0x80438d808112ea 0x150404782370456 0x2692040c2970b9a 0x31e211bc397009e))) (q (q (w 0xa4618985d3009e 0x23c2e381f70455 0x155c42f42b180ae 0x17e42cb854509da) (w 0x171c2c4888500ae 0x7ac07f8399011e 0x121a07fc1f70562 0x3fc3f242b182c2)) (q (w 0x2484248889a81ff 0xade07f883b109a 0xcac62a83950261 0x14f417788eb11b2) (w 0x104429e41318a56 0x3fc41d83c30aa2 0x108c361873e858f 0xb663f28057011e)))) (q (q (q (w 0xabc510898512e9 0xcac61482090116 0x122c2d38493072a 0xb6425f86231242) (w 0x18d416385350a6e 0x21341e18131075a 0x1f940738057011e 0x4c607d80ff1076)) (q (w 0x317c0f2850d1905 0x21d40f582010e36 0x3fc41d87e5091e 0x217c1d686b901f6) (w 0x23c07388550262 0x1fc39f42af8a2e 0x108c3f28855011e 0x20ec157807f897e))) (q (q (w 0xabe098885f01fe 0x217c07f807f1075 0x1dc13d407f8262 0x1f344ba80bd1126) (w 0x17a43f280571096 0x1d8404780e70b76 0xb1e14881e880ef 0xa441638c851191)) (q (w 0x24ac0338393072a 0x124c240882d00ee 0x2784157807f08be 0x1fe07d80ff1076) (w 0xf1438d82010509 0xeb435c807f0732 0x20ec047813110be 0x1fe3f280e701fe))))) (q (q (q (q (w 0xa02040c081060d 0x1cfc098c2690862 0x20743f28057011e 0x20ec42683cd1242) (w 0x1afc331429181fe 0x1ae432f869d050a 0x217c1d686650b12 0xe6440e83030522)) (q (w 0x1fc40580e7011e 0x23c040428590aa 0x39c07f883b00ae 0x14f2040c1e30fca) (w 0x315a0f1c2ed0a6a 0x278424d885b1a1e 0x117c341807f1016 0x3fc41d8481105a))) (q (q (w 0x20442f40218042 0x120441680770042 0x20ec25f845f0926 0x39c332828501fe) (w 0xa1416c4021811e 0x8404780e7075a 0xf42010c08110be 0x108c01087e503ee)) (q (w 0xeb416c8077811e 0x1d8203fc0e7011e 0xfc454787cd14e2 0xeb413480a30c6a) (w 0x202c40e873f115a 0x1fc25e80770786 0x20ec02b808f0846 0x1f94073885501fe)))) (q (q (q (w 0x99203bc02110c6 0x27f4066407f81fe 0x1fc3b082ad0116 0x8443187e500ae) (w 0x39c1d6863501f6 0x3fc41d83c3011e 0x24ac141885a80ff 0xadc2d1882d0a2e)) (q (w 0x1fc260845f1b0a 0x1f944f08855109a 0x3ec03b802110c6 0x199432f83ad0dce) (w 0xf341cc808f01ce 0x3fc41d83c31016 0x21ec331881c80ff 0x5b40fc81b7030a))) (q (q (w 0xa7c1f983f10116 0x202c38d807f0f9a 0x212c1cc83c307a6 0x215407f883b00ae) (w 0x18d401088630fca 0x197c2dd85e9075a 0x1fe04780e70cca 0x1fc40e85bf0e7d)) (q (w 0x39c02b808f075a 0x3dc0be407f8fca 0x15c07d83f30f9a 0x8443187e513c2) (w 0x1fc42f83ad0d72 0x1d82040c08f01ce 0x131422f81270396 0x33143458399097e)))))))) (q (q (q (q (q (q (w 0x20ec07d80f710b6 0x8443189e101fe 0x39c1d686e700ee 0x204100871b011e) (w 0x1de3f2807f10be 0x1f341f88d1f036d 0x7ac0fd81ff00ee 0x15c07d884b0102)) (q (w 0x18d401088630fca 0x217c2dd85e9075a 0x8604780e700fe 0x1d2a02bc43110f9) (w 0xa8c3604077817a 0x2062b6848480ff 0x30c2045c1f30dfd 0x80437f408f8b1a))) (q (q (w 0x236451f843c819b 0x39c43740f78a56 0xd8421180370e5e 0x10f45d589210802) (w 0x87a07dc72d0e6e 0x112c05d826704c2 0x1a0c16d827b0366 0x224c370863f0bd2)) (q (w 0x1ca42dd8665053a 0x102438f80bd01ce 0x1cbc01b87350216 0x18ea07fc731067e) (w 0x5f633e816d81ce 0x1c7c05e81b398ae 0x3fc261845f0926 0x105c39d80370e62)))) (q (q (q (w 0x3dc07d82ed05de 0x4da05ec73d0e5a 0x156207dc0c30182 0x7c0b886eb1712) (w 0x171c25940ff8216 0x6de218873082e3 0x72e20f842107ca 0x24435084810791)) (q (w 0x7ee240845883ef 0x1ca20ffc0e70b75 0x443e740ff81fe 0x9960738664843f) (w 0x2022141c6a50fc5 0x39c16f42858de6 0xa8e07382e08523 0x1652157c0e7095d))) (q (q (w 0x39c2cb42b781ce 0xb660738590858f 0x152216ec0e70a8d 0x39c2cf42df81ce) (w 0xbf607384b085c3 0xb6a180c0e70b41 0x39c2a642db81ce 0xc3607389bc8617)) (q (w 0x2542188c0e70bd5 0x39c1d6431f81ce 0xcbe0738632865b 0x199a1a4c0e70b11) (w 0x39c3ca434f81ce 0xd86073855e86ab 0x2cda1b5c0e71639 0x39c231436d81ce))))) (q (q (q (q (w 0xdde073868e86eb 0x1a521c3c0e70c11 0x39c23b438981ce 0xeb60738c0c8757) (w 0x1ad21d7c0e70d95 0x39c37143b581ce 0xee60738bd0876f 0x1bc21dec0e70dd1)) (q (w 0x39c2a143bf81ce 0xf4607387728793 0xf521f5c0e70f21 0x39c06543d581ce) (w 0xb6073802c8197 0x1e21f7c0e70b71 0x39c115407981ce 0xfd607384ac8457))) (q (q (w 0x22b21fbc0e70971 0x39c35543fb81ce 0x80e07382028823 0x1bd220ec0e70839) (w 0x39c346442781ce 0x10f60738766885f 0x1bda221c0e70df5 0x39c074444d81ce)) (q (w 0xeee07383ba81d3 0xc1a228c0e7113d 0x39c07a430781ce 0xe8607383a081eb) (w 0x6ea0e3c0e7038d 0x39c42e41bb81ce 0x2a607380a888b3 0x6421f6c0e707d9)))) (q (q (q (w 0x39c253419181ce 0x44e073811288c3 0x225a0bcc0e702f1 0x39c0c1446381ce) (w 0x21e07380868307 0x27520dec0e70379 0x39c12a446b81ce 0x23e073808e84ab)) (q (w 0xc1a073c5030f95 0x4441e4477853a 0x6e446f44859042 0x1216242848c8373) (w 0x6ca0a1c1431351 0xeaa0d9c01108de 0x31fa246c7d3074e 0x13245eb4491829a))) (q (q (w 0x18640ff4497869e 0x5c00887a48933 0x87c3df449d8f6a 0x13bc647421f806e) (w 0x1b3c33b857e893f 0x9141c38563006a 0xc42251c3e50f8e 0xc7a253c7c1185e)) (q (w 0x128425244ad874a 0x1286132868311fa 0x212252cb5508a9 0xd22042c2f906fa) (w 0xdf65bf82f9926e 0x59a257c56b056d 0x8bc00241678246 0x1d3c23b87ba800b)))))) (q (q (q (q (w 0x1dc3eb422f8fa6 0x1f4c519845680ef 0xdfc08e8cc688af 0x111c05a89fe86ff) (w 0xf9400f82650d06 0xdc21588210fb2 0x117c244815901fe 0xbe41bf401f8926)) (q (w 0x122407f8037003e 0x42c25a8b430926 0x8b200fc5930926 0x259c3ec422d823a) (w 0x1f7a116c0ff045a 0x1f4a17cc06106da 0xca40ac82f9072a 0x1c241e783cb0846))) (q (q (w 0x1ca430088e9021a 0x12a42cc87dd0e96 0xbe600f822d0916 0x1cc03780450209) (w 0x181c19a83cb0216 0x248404f822d02c6 0x122c24782f902c6 0xe1a00fc01f045a)) (q (w 0xd92022c3df07fe 0x31c43ff406f8642 0x58e214871080e7 0x1dd217cc26907a9) (w 0xc8605d8651067e 0xd9605a80d312ae 0x1daa1bfc3dd04c9 0x1f9a1e5c0d501b2)))) (q (q (q (w 0xb2a1e7c79b149e 0x104442243dd88de 0xbd426c880315ca 0x24d21ffc82509ba) (w 0xab43ee44118902 0x117c36084830eb2 0x273c13987c488ef 0x20941f28079038e)) (q (w 0xd2414b89a308ee 0x51c3cc84350d82 0x8422f814d0296 0x66c69041c7902a) (w 0x250c4c48425085a 0x5b41a786bb110a 0x10d467089450692 0x1fbc3c184cf1812))) (w 0x5340a581470f32 0x337 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,289697918608854640531987316742),(5,1026919682631073927),(7,1026919682832433320),(8,8389353535),(9,657604719695413264),(11,11677450286),(13,411078048925834403700286085957162316939298),(15,139103052914721),(16,114),(17,120410416209984),(18,11806479192865621934105),(21,109412029908202684592807978),(22,29319845736440270149992480),(23,3122240455364105195389349438561857214248787978),(25,13825007680),(26,639039),(27,516155),(29,97866601668647),(33,247610677356250354299502420008),(34,4243192540849809039422),(35,1134992874514653248),(36,9335137990317962666160),(37,2332724718724998253256490438705158),(40,123705125290047),(42,1630431714076123171),(43,391851653642526742),(44,5132043911673302775957305420914833),(48,524351),(51,13893066887),(52,102816082616470),(53,1026919682899566764),(55,13208332681419567013961),(57,123159127466062),(59,981870484969185307),(60,4243165518152533000218),(61,563003285842821152),(62,113809252499520),(63,4612203982966231621661),(64,4612203994514123636796),(65,1523798),(66,564567156656573059495481286810),(67,3579064710501731868689),(68,508942496047685664),(69,648554083757973528),(70,8634062628076712550547),(71,3948013103325702045758),(72,1139543211977072800),(73,986399381686542483),(74,9298244509316631060680),(79,85771571175457),(80,1013430326641533073),(84,67705158993093764248363040),(87,15772237994),(91,128655344132231),(93,12765664862997775466522),(94,626465669962579531959686881304),(95,1932094823784398922),(100,67704125835812399065858073),(101,16107225185),(102,648580473110798360),(103,11806208975237504303121),(104,8412701688745696755869),(113,9335115471219240378523),(114,139102986379445),(115,1080966175620202557),(116,539804122564168675934457020448),(117,10469449756),(122,481917599077490714),(123,139104396075225),(124,132506520920271),(125,94018781536390),(127,15032655896),(128,87971467542675),(136,34155733468823776454246414),(137,72541969292369486036795424),(138,13892804747),(141,72846451619424479909306545),(143,16175112400),(149,80273610948643),(152,76472675049866633373024281),(153,13393331551860762992666),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,14905419600110310195234),(159,9298240006262598221958),(160,99515601338502),(161,9298244509315087335593),(164,139103321940141),(167,1062978718568669323),(169,2089335797133173826439968242941962),(170,123156108115985),(171,1324083581899038726),(172,704545),(174,132502896582791),(177,1008885487341592592),(178,626468388938715869480406302854),(179,125359426855069),(180,15100780694),(182,3407934),(183,76473450479735695975235728),(184,1585320401054597152),(186,131953543487632),(187,101716571013289),(188,70730203750352728617369650),(190,2842686),(191,128650645602354),(192,24832065637),(193,1393950400484618582775032934364298507003953186),(195,289697918608854640532322861062),(196,14564253830),(200,1585390220982485024),(201,13355924648406880313355),(202,76170370064718250629636177),(204,132502896615563),(205,138553833955390),(207,85772041535516),(212,9335137998015013798062),(213,1053962721006289067),(214,1053937981860438154),(215,1053944578930204810),(216,113255671062606),(217,4612167953620597448730),(219,119852807954519),(220,2211042645339221256458922713505826),(221,2398355978600413659161),(222,1393932703973160570608259382223582835719249946),(225,5755947164180303822876),(226,1630361895557537869),(227,1135033015280050238),(228,131953946124400),(229,12618554794363857715222),(230,13872654173698647580700),(231,837755296960430113),(233,34088149114895),(234,1139543211641249949),(235,68010120971493781351317642),(236,11142342363015744405542),(239,1080977167783485511),(241,139104395854029),(248,1657386792527454249),(251,9335137994166656262304),(253,1139534415481421978),(254,1085491219214500000),(255,3539006),(257,1585320401323089952),(259,9335137998013805740176),(262,1080943082922844193),(264,856689267750810177992959418397),(265,100949475383917387656323089),(270,1378133375302656018),(271,138553096355903),(273,8855450581309045489808),(275,134702658117778),(277,292768064398032928),(278,15033663521),(279,62266542601553249435058208),(281,70730204155661300374421530),(282,1819518574713471015),(283,1053962173465280683),(284,126034796609696959604080660),(285,102816753819818),(286,1504317179809054734),(287,12618500737974256984086),(288,123152148144215),(290,1053944575104409658),(291,76170369853035322033029152),(293,6936818042713054429334),(295,2515288693821595278891962281033762),(298,436896997979963424),(299,1026944424058880157),(303,1085497267870630063),(306,3506238),(309,76171219020331187833528520),(310,1261703),(312,129207784177803),(314,1139534415481241717),(315,7505387856700126030729720984199195),(316,1414163272303001642),(317,1414163272303001626),(318,1414163272302936090),(319,8633923006042299809964),(320,76472675054370233000591392),(321,1612420614571212864),(322,8855364976076176875535),(325,14698373255),(328,11806208975238511067168),(337,11806208974138999439392),(339,1085491219147350155),(341,1504253408134668358),(343,1585320401323098144),(344,11745419361),(347,206715971371064),(348,114363102052491),(351,9039931540542544634016),(354,1139543211641364653),(355,206715166064696),(356,1058470170803470504),(357,12765664863547799822362),(358,8412557572458780418214),(362,96718677764131256539545629),(363,103367400792108542871592982),(364,206715971502168),(365,11806208975238779568160),(366,1657386792527921232),(367,1657386792527921200),(368,1711436585663037500),(370,2028466290842674116885172300431366),(373,827043686533867342118183862342),(380,292759816450023441),(382,1585320401323032608),(383,792349331851433204911765389344),(384,1711436585662906428),(386,15100780691),(387,292768064666533920),(389,1657386792259289136),(390,1693416687716180024),(392,436899747295903776),(394,129206509232279),(396,9335106446425853214867),(398,12766061192959392145434),(399,29319698112943136233275424),(400,57493857411620293063866376159171895322),(402,1630361895557636173),(403,1080977166776803392),(406,3383358),(407,4612208486017445355549),(408,1105953),(411,911194596387658596399815712833),(419,8707921672962785812686),(420,3440702),(422,1139539913509396685),(423,3473470),(426,3948017612972844769342),(431,139104395944141),(432,940939013525403965817992208413),(433,1932087675817869326),(434,7018293141068443015225189143044183),(435,33067857343278268256500813882572209388418291269666),(437,123709353738286),(438,34760417753075723381891134),(439,277331515939638287204440408098),(440,126941195970631135958482956),(441,10537296017),(442,3383355),(443,4243233078742872473638),(444,1139543212648104124),(445,9298244509314483323048),(446,4243161012903638188054),(447,391858252256100374),(449,132506252337350),(450,1504246261309063238),(451,522480785270915134),(452,292766414593589277),(453,1504245711217672206),(454,279805582297415733729571758112),(455,85222284820504),(464,8276094665860160089353458796740640),(469,436899746759032864),(470,3357663246472329019406),(471,481918149437308975),(472,129205166882955),(474,4243233078743140909098),(475,279249568330498086),(476,25233760344),(477,72541969292369486036828192),(478,32989308600346),(479,12987435648586110173216),(484,4169432578454475628561),(485,986390583378493498),(487,1135009371148230715),(488,72542412023274591327289400),(490,292764765259038737),(492,594282251514012639668725186704),(494,104576695600647841765367834),(496,2332724719933924086383570313297926),(497,37783175028473663364497464),(499,132505110650929),(501,106394770266998495117058080),(502,579423645831947342402778808346),(503,414381199000584218),(504,11806479192865622130720),(505,562985691509030944),(506,11806208973589243494429),(507,7870367238067534614218945075609617),(509,3800425643785434152982),(510,1058448728716075162),(511,69219046881151811542712382),(513,8634062628074497917066),(515,1414190210337841178),(516,139103322112157),(517,12987070831177367224352),(518,1085496717980590253),(519,292766414526455825),(520,139103590686939),(521,981870486714064929),(522,9335110972568891982024),(523,76473192180282118280691916),(524,113254932684857),(525,1540279456911474758),(526,542264284430116438528821035030),(527,1540279456911376406),(528,1540278906820018198),(531,9297861628023166976032),(535,96720337971097891406020640),(539,67705232969259177191153689),(541,12987016787981905813536),(542,623984045235574534627597467680),(544,9335137994165448188104),(545,67706708483575405571686432),(546,1558296054712647754),(547,1558296054712647706),(548,1558296054712582170),(549,1558295504352788506),(550,34155954825249060804501518),(551,43435675877390),(552,4169256928723025002513),(553,13577884615420160770096),(555,8634058124474198786095),(556,481918149437284378),(558,120410080493714),(560,4169256928722756689952),(561,13577312604387119996975),(565,160950945671178490103353049114),(568,1058465773025452207),(574,8855419053355559501905),(575,13577312601638273818641),(578,9298167939323382202428),(579,1097825),(582,62263258792870056401567761),(584,9335137989766931775669),(586,1139536064882999453),(587,4243237584543737692202),(588,2482238),(589,76473450479738995382894798),(590,138553096257582),(591,13208386732862775025702),(592,19109680920556707112912770890949935110),(593,579412157716332638000862912570),(594,120960977674442),(595,554663030919910765789324984352),(598,34155733468823776722993184),(599,206724628414520),(603,371416772350995155627658633295),(605,4612203982417817985053),(613,138546317779008),(614,8670996655219122978954),(624,9298244509318241820880),(635,15033565217),(641,1080949679992578107),(649,108203104115611853010952271),(656,15975362285431414972430),(657,12323479003402921959438),(658,277331515939561726010775109666),(660,508963388110913584),(662,626470506330030860124707995828),(663,9298086840439994327101),(664,111829881547431942942285874),(665,1139539913509036205),(669,123707608768662),(670,132506990543048),(674,34155733468816079336177696),(681,76170628665970734161887404),(688,109412029908191688335450154),(691,846816880928945627130434871318),(699,842269349062525062),(701,6899884020518647644294),(703,103367400792108542938767439),(704,1062978719373934731),(706,292768064666468384),(734,563013182588420158),(735,1020135437826022511493698027545),(737,34155954829757058545811478),(740,279805582297415733728296304662),(741,4169401058206027333664),(744,14351864145614343323654),(745,13893189766),(746,14499438098204019736582),(747,14647012050793696149510),(748,4611978786491248934941),(749,139104395993293),(750,15089733908562725388294),(754,2332742054721546701964535277076506),(755,27808651491857247890653213),(756,3547451),(759,1026944424864284817),(760,132502896591017),(761,102258943934521),(762,3547417),(763,1058470171944280203),(767,14499591230488700059682),(769,14499591248083033849922),(770,3186983),(771,1139536065151565969),(775,59485042142221567771454224410639155206),(776,3219763),(777,1080987069696835665),(778,128650578780224),(779,3481903),(780,3547439),(783,131948912255063),(784,4612122915973915475997),(785,9335137992516986142927),(786,986391685037645958),(787,563013181245997112),(788,34155954870285056675676185),(789,1139535512979595432),(790,3416379),(791,1711436585595797564),(792,14942313105852063088706),(799,3547457),(801,2028448957264014187361744988487686),(802,80273610948710),(804,1080944184179867760),(806,15052993570294320398402),(808,1053922586415644778),(811,3383631),(812,11806208975238779502624),(814,3481935),(815,3514703),(820,35063091961364546388115530),(821,13577587343757813801040),(822,16174669993),(823,3383639),(827,3514711),(830,3416411),(833,3514715),(841,4612122917624927993888),(843,846779546028163206),(844,123151745294393),(846,3449191),(847,12483043417),(848,9335137994166656237728),(855,648574427944591439),(856,8633859902864313901102),(859,14942313108601580388418),(861,522479686094880830),(862,15772278923),(864,563013181514432572),(866,436897547735777312),(867,101166211055667),(868,14698537099),(872,1013430876330262673),(873,111229477380744087111344231),(875,4612194984014522073136),(876,111225787599529898595065903),(877,114363101438023),(878,4612194960923368480800),(885,1310855),(892,8264789916149141086255),(894,34760011924706101771714630),(897,103371200875429273300230166),(913,80273610948632),(949,837749804301860922),(951,1139534415615557660),(954,927821796849270862),(956,1630433364417462346),(958,981864992377716826),(960,9298240006266692165771),(962,62871779981883183280570394),(966,109411734719758510718410799),(972,1135006073687965820),(973,1135009371148263485),(974,12618036865563303231567),(981,10537279623),(990,123157785288762),(1014,927827290380279867),(1017,8634004010904221769771),(1020,1558330689328922698),(1056,981870487184056384),(1063,1026923531391565992),(1075,100949475365906288218857546),(1076,196819561537603),(1077,131948912058425),(1078,196819561537571),(1082,1657386792527913008),(1083,3383655),(1084,123152886472800),(1087,8670811983991410868358),(1088,131956428636249),(1089,95667646185518),(1090,3449209),(1091,3088705),(1092,3088753),(1093,101167016566919),(1095,1585320400450560032),(1098,9335133493863080468652),(1105,129205167054998),(1108,3481959),(1111,4612194960923368357905),(1112,1835097),(1114,129204361674891),(1115,13577312601639481630737),(1117,129205167055014),(1118,6845636665),(1119,15033114711),(1121,8855419025868775497821),(1124,102815747072154),(1125,12685090984),(1127,1666400589322141746),(1128,139104395591853),(1129,11142315338119512449038),(1130,102266258858047),(1131,1058470171138973835),(1132,1139543212648243401),(1133,8634062628076712738963),(1134,15100723345),(1135,259998541189180248672323338274),(1137,102816753729690),(1138,123709823721629),(1139,139100771729565),(1140,995363693812990016),(1141,1139543212648366288),(1142,7490080713748104462364),(1144,1139543212648317130),(1146,72846193189350567685996710),(1147,1085491219751624864),(1148,80273610948694),(1149,131953073193023),(1150,3514721),(1151,1085497267132694729),(1152,13651644576718465384498),(1153,1053965465825337440),(1154,9335106467319728660618),(1155,623989789920902258463635366022),(1157,516143),(1158,132505044328583),(1161,1134987379708313724),(1162,80273610948672),(1163,1008886590141939808),(1164,837755852756664378),(1168,1139536065151606984),(1169,3506223),(1171,1008892086827352125),(1172,5756032738067560767504),(1173,1062978719843836079),(1174,11476852874),(1178,16980418780),(1179,3449175),(1180,8264979065134266138656),(1181,95667847512110),(1185,3416445),(1186,98967590600790),(1187,14315123807345938333762),(1193,14698373270),(1195,102814740168794),(1196,12550586507),(1197,14698152083),(1200,2842967),(1201,34760011924706101771681818),(1209,837755299443515453),(1211,102816082608267),(1213,102815746965655),(1214,1612350795918393382),(1219,8043428987816060264527),(1220,3481969),(1222,1135030266030686301),(1225,3383659),(1230,11677458456),(1232,240187873930720264126225162266),(1233,3449203),(1239,102816753819802),(1242,11745435793),(1243,8633918497494601515146),(1244,9298240006267967594703),(1245,7600959369563341914247),(1247,3416435),(1249,15101173920),(1250,1085491220020134095),(1251,11745411121),(1253,114363102060679),(1256,1053944579131490442),(1257,80273610948654),(1261,1261591),(1262,1261715),(1263,16443449524),(1264,227),(1265,9335151511563212128465),(1270,72846488503903778604712080),(1273,1139543212648317098),(1276,37783175050993312379519038),(1277,932356185352691847),(1279,10537353361),(1286,9335079442422691348680),(1288,3481963),(1289,123709823721632),(1291,1026919682631098536),(1295,1053944579131490459),(1299,3416427),(1305,927820692370874383),(1315,1008926723860029584),(1317,1228833),(1318,139104395952333),(1320,1026942225639629000),(1323,851282596235452572),(1325,1026942225639669967),(1330,837728358858350635),(1339,15100756113),(1342,11806479192865823432736),(1350,8634067138824709456076),(1352,13356005721448725102666),(1359,783706608773414975),(1362,1139539913509298381),(1374,8634067138824843673804),(1375,284757342233196325944452268058),(1378,132506252337354),(1382,76171182131347190535807180),(1383,1612350795918622790),(1394,8707921672962785788108),(1398,11677671470),(1399,123709018407072),(1400,9335133493863080427692),(1407,103371201285304118458114094),(1409,10738704523),(1411,120960977633482),(1414,1139543212648267957),(1419,981886983818403975),(1421,11806479192865622065184),(1430,307042983687456028022492430370),(1436,139104060408025),(1441,1310743),(1443,284758853980834210783664201807),(1444,132506990485703),(1448,96217066455174),(1452,123155772022812),(1453,37781330205425513064038426),(1454,8670987639222433071242),(1458,129206576603275),(1464,9335137998015148269772),(1465,13624410251),(1466,623989789920938291659305222299),(1474,13429788193594314203180),(1476,10738704531),(1477,123709018464416),(1479,122105197422654854925770786),(1483,132502896590993),(1487,132502896558225),(1494,8670987648019868237962),(1497,8043708243427744768027),(1498,109963579097225),(1499,9335079442422691332250),(1507,67707557569739948162424879),(1509,14698152075),(1519,139102919409821),(1520,10134569046),(1524,1135039612953682121),(1530,837768498281513018),(1536,8633913946059842347066),(1540,98967590600768),(1544,6510288960),(1545,102814740168768),(1547,13208332681419566997542),(1548,1135026963334570077),(1550,837765749569536138),(1551,139104395583661),(1553,1008891537675518010),(1560,12322906976431257542726),(1563,810743601982406719),(1565,138548129734672),(1567,1139513522210095274),(1569,71032730812578761746538634),(1570,11208491143),(1571,1058448728514551943),(1572,1135028616763613340),(1573,9298172442926029996188),(1574,12618090910408098652182),(1575,96768768532615),(1578,8892357587952868196564),(1579,12765628834750780792858),(1581,13355929156955920621615),(1582,129207314809039),(1583,123708951314577),(1585,12482977850),(1587,1794195),(1588,657601420891725911),(1589,108863396315271),(1591,120407731691654),(1592,113256207949902),(1595,129204428857483),(1598,102815545606278),(1602,128657693171867),(1603,2332717292293872877564855278870554),(1604,284758551638698843234070356047),(1607,13208386729564038815782),(1608,981886983818363015),(1609,1058471271456170138),(1610,9298086833846011830353),(1612,1368218),(1614,132505044336774),(1617,1135020364117237831),(1618,8892393618396201476263),(1620,1053962173464789126),(1621,96768768565387),(1624,14698070163),(1629,11745288330),(1632,6863017556718577172626),(1633,14020088509200706527261),(1639,13355924648408021327914),(1642,10134568984),(1644,8265123242997524987979),(1645,67707889381477186628796509),(1648,98967590600806),(1651,131951059410991),(1652,96723363782084074471358512),(1655,11806353092076257116185),(1661,11812593799),(1664,1261601),(1665,1085496717913841871),(1668,1013428677307007121),(1670,1026919682966642856),(1673,13577312602188029632529),(1682,131948912320545),(1685,132506252443793),(1689,139104060121269),(1697,138546787393625),(1699,102261091672122),(1700,9298086840441269624910),(1710,8670987648569691291822),(1711,1080972771884539985),(1712,981838051121242199),(1716,1310867),(1718,10537279627),(1719,1532051),(1722,111230030823565154772009007),(1727,8855450578559863881872),(1728,8043618171438351753274),(1730,8892357587952935330001),(1731,835673),(1736,15704342617),(1737,1139534415481405600),(1741,102816350814342),(1744,1008905284121591897),(1748,72540936247717695433596960),(1749,80273610948665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197458383390709 0x33841a783ff0606 0xbdc0a58147029a 0x136c2a88399038e) (w 0x212407c880309ba 0x1a5a0cdc8150336 0x24ac1458abd0aa6 0xe0441280db186e)) (q (w 0xdc01a80110f8a 0x13640a687990336 0xbdc17a814b028e 0x161c334419b89ba) (w 0xf94264833f0dfa 0x251442283031912 0xe040108ae519c2 0x51c26c814d006a))) (q (q (w 0x117c26e82f50296 0x66c2088825126a 0xd541f28814838f 0x71c412893508be) (w 0x9ce422819b0822 0x1c4c00f82010cb1 0x111419c8c5f1812 0x18fc33e894507ca)) (q (w 0x3e442481ff02da 0x51c0a682731006 0x137c2d582970296 0x209449a845f09ba) (w 0x9ce0cd8411038e 0x302400b801f0111 0x179c42487c51256 0x2b9419c818501f2)))) (q (q (q (w 0x53413982c90a22 0xbd40a5814709b2 0x16ac14b82f10ede 0x24d422f84dd09be) (w 0x71c0cd8411104a 0x368418840f98042 0x3c407981048337 0x16ac0a5814d0582)) (q (w 0x3c649a84dd09be 0x45c49a845f0335 0x137c2d582bb0eb2 0x302407c883309ba) (w 0x52c0a6814701e2 0x2b344fc882481e3 0xb2419c88671006 0x3e441982f509b2))) (q (q (w 0x3c41a7865d0f32 0x21240a58147029a 0xe941c9880281e7 0x21142648a910672) (w 0x3e4419884901e6 0x289c4a28ce10f32 0x51c0a680f102da 0x1cda078c3990296)) (q (w 0x3e441986c50872 0xe6408f80f081e7 0x1cda078c0f30042 0x51c0a68c09023a) (w 0x3c407c88330296 0x20946d084b681e3 0x211424380ad0516 0x844958ce1128a))))) (q (q (q (q (w 0xdc01a87c5186e 0x53407c883301e2 0x13740a5814709b2 0x1f2c23087b681e3) (w 0x3e612a87d881e7 0x45e1e7879b0f6d 0x2a08ec0f11241 0x3c45b8400b81e2)) (q (w 0x51e0788414823f 0x28320a5c0f10929 0x3c45db414d81e2 0x71e0788c548337) (w 0x2942139c0f10999 0x3c442742bb81e2 0xbc60788ca48593 0x110217ac0f1142d))) (q (q (w 0x3c416642f781e2 0x3e078800e859b 0x17ba1e7c0f10c0d 0x3c435043ff81e2) (w 0x34607880d08823 0x361220ac0f11a19 0x3c4035443581e2 0x110607888f480d7)) (q (w 0x324a15fc0f1057d 0x3c4296447781e2 0x97e078825e8917 0x16212bc0f104ad) (w 0x3c40fb405981e2 0x123e0788a5a83ef 0x59a042c0f10109 0x50c1bd40f181e2)))) (q (q (q (w 0x59e5a4853c8287 0xbbc24088d9038d 0x106c2c38868892b 0xe1c1a486770d3a) (w 0x1fc4258c7eb04ca 0xba4171879f1216 0x12c2259c02105ce 0x8417382e905c6)) (q (w 0x182c308821c8963 0x15a40b581570ae2 0x26fc27588690ac6 0x106c33a86711152) (w 0xdc3f5872b0862 0xba417187f10962 0x74417380030002 0x4d2000c0210966))) (q (q (w 0x5842fb887f01ba 0x8762d284be8007 0xdcc3d58d6d1229 0x8ce11987d485c7) (w 0x1d02173c1c90f95 0x10e418842e984d2 0xc440ca88608873 0xcb434481710d26)) (q (w 0x7d40f78b2c832b 0x30408441bf837e 0x43c1fa44b18156 0x1b14233847c8967) (w 0x48408044b58622 0x139418d82d88203 0xb9c47d431b89e2 0x1bac1e542e7806e)))))) (q (q (q (q (q (w 0x2afa25cc037020a 0x104401080f71802 0x121c2e187c10f96 0x318c05180ad0f8e) (w 0x20c01a81070be6 0x2d425c821f0f7e 0x3de01b8061020a 0x6e225ec03718c5)) (q (w 0x2d1c2728ccf0ade 0x1da43e482450946 0x19d450888a90606 0x1f1c01a83e50f3a) (w 0x2c320dcc001006e 0xb3c1c6449b8936 0x1841d284ef0616 0xd43ce86751312))) (q (q (w 0x6e40e28c30859f 0x8a424d87c9048a 0x23541c08c1f17ea 0x87c18189e100c2) (w 0x19d4508865d087e 0xdc3e380350afe 0x1f0409287068373 0x13bc1c68d13043f)) (q (w 0x42c03081b905ce 0x19d44c483e501ee 0xdc3e380350afe 0x1c1c1588b9e8373) (w 0x19bc3448171074e 0x18446a8037006a 0x4240b083ca8947 0x18446a8037173e)))) (q (q (q (w 0x130452381088983 0x1f04251841f0146 0xdc3e383030216 0x45c1f144a3806a) (w 0xce415588f10f9e 0xd401b838505d6 0x9d408b42eb8a02 0x9d615182b7052e)) (q (w 0x198432d863f110a 0xe8c02542b780c2 0x177432982eb073e 0xdc3e18769006a) (w 0x117c1f142eb8002 0x23c422a87cf022e 0xbac02f838b0672 0xdc3df803507b6))) (q (q (w 0x18fc36a827480bf 0x9d603086790cde 0x9d420d83e900bd 0x287c0f585f3056e) (w 0xf2c00a816103ce 0x235401b87bf0212 0x13c22e405f80c2 0x13ac0a8827583d2)) (q (w 0x17dc33a82451152 0x2ac07e8cbb083e 0x2784085805f0146 0x235401a87c70606) (w 0x494383812300c2 0x17e01b87bf0946 0x13bc16388891a25 0x18401a80370be6))))) (q (q (q (q (w 0x1f1c092870701fb 0x3dc0dc805f05ce 0x55403242b7806e 0x175c08485ed018e) (w 0xfa405180190082 0xe3408885c9095a 0x17c17382b70f82 0xd418181b90f7e)) (q (w 0x3dc08587691216 0x12f400080370f8e 0x9d2020c0210106 0x1040ad800d01b2) (w 0x3302032c06111aa 0x1efc0328cbb1962 0x514010808307ca 0x18446a804102b6))) (q (q (w 0x3f410f4065806e 0x17c173862901fb 0xf943df84b90216 0x1c9c12e87c7006a) (w 0x194041803718c6 0xb3c07e405f8042 0x1f1c07b8083097a 0x19b402f803705ce)) (q (w 0x106020806111aa 0x2844667405f92a6 0x6ac032c6750f4a 0x25ec20f8185033a) (w 0x35c3d180350146 0x3de48587af0082 0x3dc02f84b70f49 0x1e8c18187af0992)))) (q (q (q (w 0x2bb41d880351216 0x843d6804101ae 0x242c49d80f79216 0x1b5425785ac81fb) (w 0x258c143866f08be 0x12743d2827315fe 0x9a407e80b501b6 0x1841c0899d15da)) (q (w 0x1eb43d183030082 0x3dc4858021006a 0x1e9457684b681fb 0x220c07e87af00be) (w 0x1e8c01a802101ee 0x96a07bc90b0f5a 0x3dc02081e90512 0x3dc02080690212))) (q (q (w 0x35bc2bb897a80d3 0x1a4056804101ee 0x2afc19f865081fb 0x2f843228c6908e2) (w 0x2d406b80db12ae 0x1a4056802101fa 0xd41c080f71ade 0x25841b240698082)) (q (w 0x255c45d802105ae 0xe0405180ad049a 0x10406b8069006a 0xfc052800481ef) (w 0x108429885630032 0x24dc4d1838b199e 0x1a0433f865d1422 0xd941f2833f0992))))))) (q (q (q (q (q (q (w 0x255c09587230ca2 0x34c06b8381006e 0x401a83030082 0x158c01f8186800b) (w 0x132466785310716 0xd41818037067e 0x28444d1800107ca 0x4b4340867f0cba)) (q (w 0xc0c19f85e50176 0x31aa00cc3e5006a 0xc5c46e830f176a 0x321c23482e5106e) (w 0x2940878963157e 0x1e2c39d875d1b22 0x2d403080191086 0x5407b8303018a))) (q (q (w 0x35c4f08c43000a 0xd41c0804101b6 0x237441b401980d2 0x364401784670e2e) (w 0xcfc1a0873b0eba 0x112c22381810676 0x284433e89bf00aa 0x19e433a86710bea)) (q (w 0x9741f2801905ae 0x310c07b80c5016a 0x10406d80d713c2 0x403480350702) (w 0x71428f83708033 0x17fc02983430556 0x55c30585d50c06 0x26c04e80970646)))) (q (q (q (w 0x2c427584e502e6 0x19744548a110166 0x19e433a89370bea 0xd4181890b0e06) (w 0x6da01bc0010992 0x271a029c04101b6 0xcf446f405582c2 0x197c163830d070a)) (q (w 0x141c35486ad110a 0x92c69981850a2e 0x97401a82c90016 0x104264877b00d2) (w 0x51416640978002 0xaa44178149012e 0xa8c14b82a5055a 0x1a412e806100aa))) (q (q (w 0x25e414804102c2 0x1a241a188770c1d 0x25c4108171063e 0x1dec00a890b006a) (w 0x25e00088290992 0xe9c23e8b9f0e1d 0x237a04dc0350702 0x1aa444282c7061a)) (q (w 0x34cc0c285170a0e 0xaa441782cd03d2 0xe7c15182a5055a 0x208446e870f00aa) (w 0x18401a80970136 0x1040b0806904ba 0x441484c90ef6 0xe2c01f850a80ab))))) (q (q (q (q (w 0x55c30585d50686 0x264c27584e502d6 0x15431a865710ee 0x13240298037014a) (w 0x1d4c39884131052 0x5400c877b1046 0xe044f08c43000a 0x1a412e80611216)) (q (w 0x10406280db01ae 0x407b80350606 0xc5c0a340058042 0x1c1401780a505ca) (w 0x19e41b585f507fe 0x11b423483410f4e 0x2afc643857f08be 0xd4181825d12c6))) (q (q (w 0x5448587650f52 0x184034899d021e 0x10c44ce40198002 0x2afc00c86b0805f) (w 0x1e943a38021005e 0xd40028a9f093a 0x36c06b80b51216 0x1602080c501a6)) (q (w 0x66002890b0f59 0xcfc08789a11069 0x1ce4413875b00a2 0xd405688a310a2) (w 0x31406d80b500c2 0x35c322402f8082 0x90201bc04101a6 0xdc056802f00a2)))) (q (q (q (w 0x333a002c0050032 0x90c0c285ad0266 0xd416681e9056a 0x206440b84c90082) (w 0x444518021103e 0x23e45f0880f02c2 0x36c06980050f46 0x10448580b501ae)) (q (w 0x46136800580d2 0x15ea00cc0050211 0x10400c80ab0492 0x242c3d18011000a) (w 0x26bc020401980d2 0x104166800500d2 0x1324032402f80d2 0xe04010805f15fe))) (q (q (w 0x242c3d68019006a 0x61400c843104a2 0x69c3d78069133a 0x24ec017890b0082) (w 0x6601780051216 0x10400c88e300d1 0x4463e4005800a 0x1040348005049a)) (q (w 0xf41558642800b 0xb941d684450896 0x41f2842d084a 0xe9c0b14011800a) (w 0x660028427087a 0x992017c42902e1 0x140ff4035800a 0xf600286c4806f)))))) (q (q (q (q (q (w 0x30fa01fc49b0915 0xc1a005c00b0592 0x10600287e301ce 0x234a028c0050659) (w 0x1400b88590932 0x20e4440808680a7 0x132442c40558e7a 0xce405d802080bf)) (q (w 0x244ee85d3016a 0x20ac13286831036 0x12ca030c00518ce 0x18d43af806584d2) (w 0x1a600287e3065a 0x48c38c800500a9 0x184404810306e6 0x1cf202ac0ab0182))) (q (q (w 0x230a02ac05500d2 0x1a4c188886111ce 0x319c41582251a4a 0x220441c80550f96) (w 0x9a41834061800a 0x34c39e828f052e 0x1f8c00280550f96 0x1f2c00680091b36)) (q (w 0x43c3f1406980aa 0x1a63af873d00d2 0x18403480ab0a75 0x77202ac0550f96) (w 0x140ed4061800a 0x25e002829080d3 0xb6a04dc0050cb1 0x142ec409d800a)))) (q (q (q (w 0x2c60028310814b 0x1a4a059c0050c4d 0x141a440f7800a 0x40e002816c81fb) (w 0xd52087c005069d 0x435b4111800a 0x4ce00085dc8257 0x251a0a3c0010c61)) (q (w 0x432641558002 0x5ae000860282c7 0x17520b6c0010ba1 0x141b641738002) (w 0x5e0028016830f 0x54a0cec00514f9 0x446f41538002 0x6e60028376836f))) (q (q (w 0xeaa0edc005070d 0x1435d41dd800a 0x87e00286c083ff 0x1b5a120c00519dd) (w 0x142c24243800a 0x93600283b48493 0x74a128c005076d 0x141e441d3800a)) (q (w 0x9ce002862084cb 0x151213ac0050b95 0x142944291800a 0xa0600282808547) (w 0xfba123c005048d 0x1403c42a5800a 0x6e002801a80f3 0xbfa115c0050455))))) (q (q (q (q (w 0x142de42a9800a 0x33e00280ce8557 0xfea15bc00507ed 0x1420e42cd800a) (w 0xb6e002842e859f 0x110a172c0050879 0x1422642e7800a 0x3a600280e885d7)) (q (w 0x114217fc0050775 0x14183430d800a 0xc3e00083a0860f 0x6ea188c0051271) (w 0x141f641bb800a 0xc8e0028460863f 0x5e2089c0050225 0x140e14179800a))) (q (q (w 0x400281828387 0x32600280c88307 0x6f2043c005010d 0x4c2000c001000a) (w 0x142354131800a 0x23e002808e837b 0x20212ac00504a9 0x142df4081800a)) (q (w 0x3e600280f8865b 0x1232117c005045d 0x1403f433b800a 0xd06002837e80ff) (w 0x129a1a4c00506f9 0x14250434f800a 0xd96002849686ab 0x3ca022c0050089)))) (q (q (q (w 0x140be40f3800a 0x8ce002823282fb 0x6521b5c0050871 0x1425a4195800a) (w 0xdb60288634800b 0x9221b8c25d012d 0x5b40aa437383d6 0x5b64e8801682ab)) (q (w 0x1a60f9806300d1 0x30e06b80c3022d 0x27413d825d0d8d 0x33040bd800e813b) (w 0x23740ba417b83ce 0x1c60e817b03ce 0xdde00481611176 0xd1e1e1854f068d))) (q (q (w 0xa619a83290051 0x422194c4c515de 0xbb4177802916ea 0xddc0f389e1068e) (w 0xe44dd402982c2 0x5ec0a2802905db 0xddc5cf8007183a 0xa60b088bb0012)) (q (w 0x2b14486850d0a79 0x27841a38029066b 0x5840f4837703ce 0x7a41a383350936) (w 0x1c60e817b03ce 0x22ec004837713c2 0x1204586402982c2 0x143447f853c866b)))))))) (q (q (q (q (q (q (q (w 0xbb21a3c4bf094a 0x5140f48347079a 0x5ec0148d03173e 0x22ec0048007183a) (w 0x1eda0a2c37702c2 0x42405a8249077a 0x120c08b83290216 0xa419a8145086a)) (q (w 0x3074004817b06ee 0x7a40c280071176 0x2b40b081e703d6 0x5161a181928053) (w 0x15e404c82170471 0x5ac2ff829904c2 0x2660ab860b02e6 0x2d420b5ca650fc1))) (q (q (w 0x28c16b4173988a 0x85e07b89128327 0x615680010491 0x8e618183630069) (w 0x6f2156c1a50b01 0x2c343e741bd852e 0x1242176c45f08ca 0xa020a5c2bd0296)) (q (w 0x1194155428188be 0x1d8c0e1875e8557 0x1f0429080368387 0x4343a542bd906e) (w 0x5a086c09f0e12 0x1fc3f34329972e 0x5a1a1c7b70e96 0xa7c3ec41e183c2)))) (q (q (q (w 0xaae2b682ab05c2 0x5a105c20b002d 0x65c00b4205840a 0xa0614080b0832f) (w 0x8aa1a3c3490acd 0x3dc3e7436383d6 0x261a07bc7bf0f7a 0xf941974377830e)) (q (w 0xdf61f284ba865f 0x102a1bfc29f08b1 0xb621c2c7c10f7a 0x7ac2768b1b110e) (w 0xe1e2b685550aa2 0x221458d83e705b1 0xb8437786ed0c7e 0x15b414f83870a2e))) (q (q (w 0x134c26a82de870f 0x6e0c7801a8717 0xbf61cd847505f9 0xe3610f836f05c1) (w 0x202463884190521 0x23a408b862e8523 0x10fc22f84830902 0x80c3e0439b8952)) (q (w 0x58c219830e8743 0x3d20b1c2fd111e 0x53405a83390ac2 0x5361ed818f0336) (w 0x4b609681d90f1d 0x20320cdc25f002d 0x278c6c9425f8dba 0xafe24081f7057e))))) (q (q (q (q (w 0xb4c1ce81f10305 0x7d404086d90a32 0x1eec3e487cb0f9e 0x60e02886b90f86) (w 0x2ea0f8c31f1041 0xdca17ec82119b2 0x52c2d6806b052e 0x75455e82ef080a)) (q (w 0xb20a5c489151a 0x1ef400783e505da 0x1034243815d0106 0xd443df83390352) (w 0xb63e089e111e2 0xe4c1cc82550105 0x1c48682f706ba 0x8de11b81e883ab))) (q (q (w 0x5a0a9c21b02a5 0x1e1c00d4237846e 0x20a00dc851107e 0xbb612d8151182e) (w 0x62e0c5851d0a0d 0x13cc1b280430a09 0x5441788c8f0a2e 0x7443e487c303ce)) (q (w 0xb32021c06b0452 0x13940ab858f003a 0x1ae26483030372 0x1d5c264818f06cd) (w 0x55e3ae875b0e86 0x21d418581c1049d 0x13bc130826705a2 0x1cd439087390453)))) (q (q (q (w 0x8a2127c2690e7a 0xb4607387430eae 0x7fa187c501049d 0x146c2d9812b0ad6) (w 0x20c09e84930a2e 0x1c8439c80eb10ea 0x4ae39d873d0e6a 0xb7202cc12700b1)) (q (w 0xb02093c1c50a36 0xcd41bc8a5711a2 0x51c359413d892a 0x7fe10d8132838b) (w 0xb0604482290645 0xbc48683990a79 0xcac29e42dd890e 0x7560ea8486863f))) (q (q (w 0xc7e295831f11d5 0x317205bc0b7002d 0x4ca017c02f0732 0x4ce2438163002a) (w 0x9aa195ccfb002d 0x8e2135c3c317d2 0xcc42434239867e 0xd344f643358fb2)) (q (w 0x284c1eb434d8a56 0xa841d743678986 0xccc27042a18432 0x35a40b98a1e8667) (w 0x10a40ca4173820a 0x65602886b91aea 0xdce3df83850f9d 0x11721c2c8b104e9)))))) (q (q (q (q (q (w 0x3600680d906ae 0xd5e1a883d90725 0x1cc21cec8b10165 0x1ca1d5c71f06c2) (w 0x9ca00cc2e50032 0x1ce3e787491a8e 0x1c1c3dd8d47010d 0x21c3a742738e4e)) (q (w 0x21e38f870116b2 0x21c6a18479077d 0xea4047408785ca 0x1c744068ca3105e) (w 0x56c00b408f90c2 0x6960d2801682b7 0x5a0d1c1a3002d 0x79c00b416182c2))) (q (q (w 0x826104801683cf 0x5a0d6c1d10359 0x68400b41e983d2 0xb960e8866a8343) (w 0x5a1d6ca1f002d 0x74436943af916a 0xed60e88b5c8763 0x5a1dbcc1f002d)) (q (w 0x31ac00b43bb983a 0xf2645d8016877f 0x5a0bbc177002d 0xbc400b43cb9976) (w 0xf36445801685e3 0x5a1ebcc4f002d 0x79400b43d993f6 0xf8e4da801683cb)))) (q (q (q (w 0x35720d4c1d10351 0x17c400b43e783a2 0xfb63c0801687d3 0x5a0b2c1d102c9) (w 0x7444db43ef98ee 0xfee238801687ef 0x5a0d5c1d10355 0x32ac00b400f801e)) (q (w 0xff61fe801687ff 0xc620ccc199002d 0x74413f431983a2 0x7260e4801684ff) (w 0x5a202c533002d 0x74446d440b91ae 0x5760ae8016881b 0x5a209c977002d))) (q (q (w 0xc5400b441d8882 0x8e0118016862b 0x5ba17fc1d105fd 0x53c00b416f83a2) (w 0x44e0e88112829f 0x5a103c1d1040d 0xac400b441f988e 0x10862bb80168563)) (q (w 0x14a001c003002d 0x5ec00b405383a2 0x746156801682f7 0x5a156cb9f002d) (w 0x10c00b40298052 0x52e0a580168087 0x1d0200bc173002d 0x22040b841738756))))) (q (q (q (q (w 0x41c01381211abe 0x25c0f583d703ce 0x14402086350d12 0xc7c1ca40419072) (w 0x5c614b8248812f 0x25a123cc11048d 0x1ec3eb43ab8786 0xf6203dc7e7064e)) (q (w 0x317464e850f0a9e 0x272c64843d786a2 0xf9405f803487b3 0xcec38440bf8f7e) (w 0x35423b433b808e 0x109e100822a884b 0x2be02681a5015d 0xf0c0488125040d))) (q (q (w 0x176c08f8410834b 0x81e0fa82de823f 0x1f6212fc25f1011 0x17c429407b80f6) (w 0x215c457871480bf 0x104668986fe85bf 0x2392216c12f0259 0x42c04f8d7f0926)) (q (w 0x1c7408c8740885f 0x5fe265817e8867 0x7f221ac1250dfd 0x1c2221cc3d30416) (w 0x1f4c06383a713fe 0x91c1018023008e 0x14434487d901f2 0x1c5c08c873a81f3)))) (q (q (q (w 0xf34072817a8233 0x16b44e9822702c2 0x41c07680ef0182 0x2c5c24340e58212) (w 0xcaa011c7d90046 0xd5c62e85d300da 0x1b618a810706a2 0x208419c817d0175)) (q (w 0x1b458b80cb0ba6 0x2a94202808301ca 0x42405a89e10816 0x5d40bd406d862a) (w 0x274c0b0832b0776 0x42408381210182 0x2c5c065848481db 0xc5408480ed022e))) (q (q (w 0x278403689b907da 0xe5c1a9823680db 0x13940a882fb02da 0x240c41b8879093e) (w 0x2dc0658839106a 0x8403680fd0d3a 0x1a0c13b80ba80db 0x289c07e89a3006a)) (q (w 0x274a076c3e50206 0x3be36483cb1962 0x4120b6c315020d 0x42c00b817b822a) (w 0x1c1c2f98426802f 0x89e3db817d8f96 0x1f5c041831d0ba5 0x2d4036802901de))))))) (q (q (q (q (q (q (w 0x1d4a11bc3150212 0x2ec398824780ca 0x8dc04185d30672 0xdc01a863f0d06) (w 0x2d40b4802901de 0xc5446e82270212 0x5b2036c02100da 0x1b603680bb8216)) (q (w 0x4240b6c25903d1 0x174c6548115009e 0x1b603680b701de 0xce4282851702cd) (w 0x4561e18ac5072a 0x7ac1bc81bd0045 0xf040728185016a 0x4240a7819b005a))) (q (q (w 0x14ac1d5809713e6 0x1b41db89e1062a 0x208407688368047 0xce424387c11206) (w 0x3bc05b80830ba6 0xae204bc0b7005b 0x78c1ae82a702da 0x3bc04b83c3158a)) (q (w 0x8e0368023016e 0x1f0204bc3d700d9 0xdf43aa40e581ee 0x304243883d1042) (w 0xc5408480af13a6 0x278404b80e50106 0xf943c240c18046 0x2d6c1df882f0236)))) (q (q (q (w 0x7ac0c288b10072 0xab40ae807d03d2 0x240b0832b121a 0x1b404180e50182) (w 0x27840118097016a 0xe618a8109015e 0x2b141ca834b120d 0x25c01c83c30052)) (q (w 0x278403683150212 0x9ac01640398046 0x1b40118039016e 0xf0c5c540238042) (w 0x8c05d8016805b 0x4243d58b16802f 0x32c3848023815a 0x1f8c3ef87d9116e))) (q (q (w 0x1b636e82c08073 0x1f0441c8831106a 0x186421680510d72 0x16641274097806e) (w 0x4840ca811305fe 0x4240708083020e 0x32c0048007015a 0x14435c8039012e)) (q (w 0x5c28089e107ce 0xce43fc89dc8073 0x1af42e983e5122a 0x27841f387d70106) (w 0x2403e4097802e 0x1a0c04b80af800e 0x8a404440bb806a 0x191432482db0dba))))) (q (q (q (q (w 0x1ae431a81370ed6 0xdc30c842d00a2 0xb5412740c1802e 0x5a4044832301d6) (w 0x18d406080ab00aa 0x60400b80510d72 0x268c4f083e70d7a 0x140405d803901fa)) (q (w 0x75c08440bb802e 0x2ec0038009015a 0xe400b89e107ce 0x1b24212813a8073) (w 0x8205dc01707ce 0x31343be40398072 0x28c05680ab19aa 0x5644f083e71496))) (q (q (w 0x1af400b80350cee 0x1b6a01cc0210072 0x63c12680c18732 0x20dc0fa82a3159e) (w 0x1f0441c88351206 0x3f434e80390fb2 0xe6417240e1802e 0xce417d8c5f0722)) (q (w 0x18540c7824d0506 0x1edc3f187e10fbe 0x1a7402886b90072 0x2142072c01701fa) (w 0x210c3e4885900da 0x186421680510d72 0xe24075406d806e 0x4941138ce70226)))) (q (q (q (w 0x36a207bc10702d2 0x17cc079411b98d2 0x9a4095874081e7 0xa5c14c829b04ce) (w 0x22419186dd0712 0x48602886b903ea 0x4844158c4d0e79 0x2ac08d86c901e6)) (q (w 0x19dc01c80f70146 0x3840728083006a 0x762072c0170196 0x2e1201dc3230076) (w 0xd94022806f038a 0x85401d885300be 0x9f407a829f0536 0xee41b480f3031e))) (q (q (w 0x384214820304aa 0xe403680f70106 0x14436a803511fa 0x1a7401b85e90c32) (w 0x42405a801701fa 0x8407280af015a 0x13462f810c8077 0x2ac39489151606)) (q (w 0xcd40838105015a 0x317a026c03b0216 0x464328805f96e6 0x20dc08581070156) (w 0x1be48c81ce80db 0x13dc48b8d6d0ea9 0x2c0c21883d0815f 0x27c02f819e81c3)))))) (q (q (q (q (q (w 0xa741c780af01c2 0x2d4037845905a6 0x42c08381050156 0x134065806d02b2) (w 0x1bac01c803b002e 0x8201cc03b0216 0xee01a8683012e 0x289c08a86150041)) (q (w 0x1f6401d87e10206 0x2fa01dc039090e 0x5a419c80831b02 0x1f3c1f380ab158a) (w 0x2d940d289e10ed6 0x121c3e083c30042 0xdba026c039002e 0xaac10f826703da))) (q (q (w 0xa7c1f88b1b033a 0x15044f081a9107a 0x8402fc77f0a02 0x1b9c31a80171042) (w 0xe405d848700a2 0x71a01dc03b009a 0xc4c0c482ef1892 0xb41ca8123034a)) (q (w 0x5c05d803b0786 0xcb4391403b8072 0x4541228020809b 0x1f04036c0390f92) (w 0xec0818a27090e 0xce4126802080df 0x20dc41a818f0ba6 0x72c05182b8812f)))) (q (q (q (w 0x6244e28623120a 0xe5401082fb0106 0x25c1e1826b158a 0x121c01a86770072) (w 0xee00b803b00de 0x1c02037c6f90579 0x18d4134806507aa 0x1eac0b7409780a2)) (q (w 0xd3c1cc845f06e6 0x1ef417383a1005e 0xec04180390f82 0xbe00b803511fa) (w 0xf0c12b8d03162d 0xe6412a40af921a 0x1c7417c87408177 0xf6404e87ab053e))) (q (q (w 0xe5462e831f004e 0x1c03e80b5002e 0x424057802f0012 0x18d401c803b015a) (w 0x2fe01b85e900a2 0xfcc14b83791079 0x2fc05d8bc70492 0x1f4041890d002e)) (q (w 0x2bc0178009000e 0xe401d80ad0212 0xb741228778805f 0x1f2401a88fd0042) (w 0x9541cc83930672 0x289c03687c10106 0x1b601c802f0206 0x10fc063814d11d9))))) (q (q (q (q (w 0x24341c081d50042 0xa741c98103144e 0xdc2f48027013a 0x14431a8109016a) (w 0xe5417d84290836 0x1c03e806d0176 0xe405680830012 0xbc01a86770076)) (q (w 0xe4c4868095002e 0xe401780830176 0x54c12840958076 0x3d402e82610536) (w 0x1bc0548249031e 0x64441b88310e22 0xe641e183c7178e 0x1f40568109016a))) (q (q (w 0xec00480070072 0x5c017803511fa 0x87202ec09500da 0x16b4248875513be) (w 0x31c04e8297053a 0x14f4642835d004e 0xbdc02e8393072a 0x42405a890d0042)) (q (w 0x1c01c807d015a 0x14431a803b0012 0x1b401780370bd2 0xdfc41b4027812a) (w 0x254013826b107a 0x2b408480b500da 0xe403e8017005e 0x5e01d8009000e)))) (q (q (q (w 0x1bac48b80ab1495 0x121c01680278216 0x42c01c86bd0dd6 0xccc15d402d802e) (w 0x23dc04884c30726 0x5ec24380270786 0x5c085802d0dd6 0x32439940178072)) (q (w 0x20f414f80278ada 0x1cc41be871e805b 0x10d40fe402f8e82 0x92419681eb03e6) (w 0x304413a403980a2 0xee00b87e30fa6 0xe1401d80170521 0x1b605b80ca80bb))) (q (q (w 0xebc324886b0081 0x1b402e80550562 0x9a4163403b8076 0x10643c88bf0e66) (w 0x20c02886d50fb2 0xee01d883900db 0x1be00b87f30f75 0x1eac28182410e79)) (q (w 0x95430980cb0fc6 0x1f2c1ba86350106 0xc8a02ec05d002e 0x1743ec88390d32) (w 0x8a4115403b8076 0x13a202ec3f30492 0x1ae4454830b03a6 0x43c27783a905d6))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c384803306ea 0x20c00b87b70fa6 0x1f6098872c8067 0x1f427781310821) (w 0x19406640918902 0x18d408b81c30492 0x4c439c409586ea 0x3c404a84810122)) (q (w 0xdd435c80830076 0x24600b803302fa 0x19143ba8c690599 0x28c05680ab01b2) (w 0x20c04888dd14ee 0x2372048c03b002e 0x1f7c01987d70326 0xd433b80170fa6))) (q (q (w 0x11fc38340958106 0x27600b87bb0f8e 0x13bc436898900b9 0x4a02ec10f1152) (w 0x54400883af00ea 0xb5c0c3897d003a 0x804385870f0606 0x1974280802900ba)) (q (w 0x21b401a86830cee 0x4608788a909de 0xecc1a283090131 0x3b456781270382) (w 0x127c43a82490616 0x1ff410080cf0992 0x40c00b870b100e 0xdc31f8a111312)))) (q (q (q (w 0x43c45484ef10da 0x742898336803b 0x262400b84ef0022 0x4646e810f1152) (w 0x1c5410088bd0455 0x262446e809d0022 0x6c411f4011821e 0x361c381401d8ffa)) (q (w 0x760e5801d0606 0x60404a80110146 0x3f433b89a30106 0x5c01d8091006a) (w 0x3401486488023 0x974660405d80aa 0x79c0f581750456 0x1543f1803b11ba))) (q (q (w 0x28c30f82cc80eb 0x21640dc815100ea 0xec04181df00ba 0x4442980171012) (w 0x20c30f818680bb 0x2024429805d1056 0xafa008c0170022 0x92440687ed0246)) (q (w 0x5c385820107e6 0x130c179808480bb 0x120c063836711ca 0x1fb418640758246) (w 0x82042c0170e16 0x1bac48a40118022 0x246092895b1796 0x13bc04882650e11))))) (q (q (q (q (w 0x5c3f187d30fbe 0x1bac08d8082812b 0x44092895b1796 0xc3c02e40998076) (w 0x339c11583f30076 0x4417f83750d72 0x144c168405d82fa 0x2be00b80750153)) (q (w 0x174057830f0035 0xdd435c83f30076 0x8c408788a90c2e 0xbfc14e80830536) (w 0x5f40088ce70456 0x17403a80e680bb 0x25400b809905fe 0x176010803b0022))) (q (q (w 0xf3c0418423030d 0x1f4c3db83610fce 0xb8c3a58021002e 0x1a0c31689430e12) (w 0x13bc01a810304ca 0x1f8c3e987df0fae 0xc3c02c4075802e 0x1eec12f87ed0dba)) (q (w 0xc8c00b810f1312 0x4403a8089052e 0x36aa02cc05d0076 0x49437584b11ada) (w 0x26405489728133 0x1642f986dd053a 0x1d404483230106 0x22a44c4803b0022)))) (q (q (q (w 0x41a02cc05d021e 0x214c41580830326 0xd433b80591012 0xec092805d002e) (w 0x23c11440598042 0x23e087898905be 0xc3c1b383b10035 0x8c404784930812)) (q (w 0x339c4c4838b0646 0x5c0878617085a 0x20c044829b0dba 0x6e01d81230022) (w 0xb4404282130ea5 0xa7400d870112e6 0x262432e809d0dba 0x4408780890646))) (q (q (w 0x14044c4824e8037 0xfcc087822b05fe 0x6c3e5828500a6 0xec03a805919ce) (w 0x4602e8011002e 0x35b43af80650e79 0x1bac065806c8037 0xeba01dc0110216)) (q (w 0x14e46e83cb04b2 0xf3c15f8423068d 0xeb202cc1590216 0x237453b805304b2) (w 0x25403a40538076 0x145c1cc846280bb 0xf3c00f8b390986 0x256c1ac406d8216)))))) (q (q (q (q (q (w 0x270c13883b5027e 0x1b4008810b002e 0x1bac4f0810f1312 0xec02e80110216) (w 0x162036c02100a6 0xd433b810b1686 0x33a202cc011002e 0x244a03ac73b04d2)) (q (w 0x2d422c829f0186 0x1d408380ab020a 0x18d421680590306 0x5c08780510c2e) (w 0x7d4008810b0dd6 0x1b4029803b00ba 0x2c0c09f40538042 0xcc217809f060a))) (q (q (w 0x1bac029803b002e 0x46202cc0110216 0x10bc219829f0102 0xcc0878989013a) (w 0x1640108011002e 0x6a019c0530076 0x42c375864906da 0x4402a87cb0fc6)) (q (w 0xcc00887e3041a 0x27c08687288023 0x45c1de83108037 0x2d406a803f131a) (w 0x24b409b81010212 0x6144f0801707de 0x82c0f381610652 0xffc64c40338022)))) (q (q (q (w 0x440f383b7035e 0x14e07d89fe8077 0x4241e5819906f5 0x79c0b083e318de) (w 0x44194820b0076 0x154243848480ab 0xcc01d8053022e 0xca410581e702c2)) (q (w 0x38c08440338022 0xd344968209001e 0xfc47889f303a2 0x4400b83b70a56) (w 0xee2438916801f 0x14e06389db059d 0xb63e0802d0fb1 0x22c401680530031))) (q (q (w 0x1cca00cc0170106 0x1f043ec883d004a 0x5c31a868907d6 0x3c00c8051004b) (w 0xbb2007c03313c2 0x1bac2434019842a 0x1d52016c0530252 0x1f64399814b00ca)) (q (w 0x20c458802d0f82 0x14431a801106be 0xb6019800f002e 0x1c0b081af03d1) (w 0x78428b82f080a7 0x8ac0c2850503d6 0x20dc134802b067e 0x20d448187331042))))) (q (q (q (q (w 0x14c24387d90ffe 0x284400883b7005a 0xae0078017021e 0x3e41cc83871929) (w 0x444588273007a 0x1392016c083002e 0x62c1928045036e 0xa7c0ce83030c5e)) (q (w 0x20d441e8903106e 0x1f043bf87d90ffe 0x1b9c31a8083005a 0x43c50888a900a2) (w 0xcc007802b002e 0xae13081be801f 0x11c09982410e81 0x4bc0c6821b1a92))) (q (q (w 0xef413d83b90162 0x45c03980b50d3e 0x121c05687ab0212 0x1b5431a892311fa) (w 0x6a401b85e900a2 0xb600b89e10022 0x6740f781ed0719 0x20f41f9829f0ada)) (q (w 0x15043e0877f0fb2 0x14437386350022 0xf613684868067 0xcc0168087018e) (w 0x14040d4892311fa 0x3c00b89e10022 0x11cc10d8154805b 0x223c1b58145064a)))) (q (q (q (w 0x18543a587e101ea 0x1db43ed87d30e52 0x284449188fd0f6e 0x1cea019c017021e) (w 0x1163e4875d00ca 0x11e2f98d470501 0xa7438f81bb02ad 0x3d422c82190536)) (q (w 0x2d40198045008e 0x5405687ab0212 0x18d40088541090e 0x16640878a1100a2) (w 0xcc22c8044808f 0x42408b8073016a 0x121c00a80ad0f56 0xce02380510c6a))) (q (q (w 0x1d54154802b0711 0x1dfc3e0859917be 0xfe40a3402b8fb2 0xc042b1831b171e) (w 0xa842b683f3053e 0xce419e802b107a 0x20dc62d818f0a16 0x1f643ff88351206)) (q (w 0x18d43e088310efe 0x22a402886e70daa 0x3f44d1810f1422 0x145c4f6402b802e) (w 0x1f84469836503d6 0x1edc3ef8a3302d6 0x1d72023c0170022 0x1d3a029c717081e))))))) (q (q (q (q (q (q (w 0x6202ac70b081e 0xa741fa827904ba 0x1a438a87010992 0x18d4029818f00aa) (w 0xdc2f4861900a2 0x6600b810f1152 0xd6c5ef804704e6 0x18642438007015a)) (q (w 0xac0198017006e 0x7fa023c01106be 0x5fc3f08163028a 0x1f6c3e987e70c2a) (w 0x284400b87b70eda 0x5c1394059821e 0x64063840280bb 0x54056805900ba))) (q (q (w 0x121c02380070012 0x248c47e802b0066 0x260078017005a 0x20da00cc023090d) (w 0x208402f89030f1a 0x443e087d90ffe 0x284402886e70c6a 0x92011c017021e)) (q (w 0x1444f080110352 0x115a012c0230032 0xbe4385402b802e 0xddc357402d8e5a) (w 0x10a412a802b005a 0x20c0118019004a 0x2600b800f0012 0x1bc5d987ed0779)))) (q (q (q (w 0xe4041400f802e 0x2440fb80a1022e 0x49400883d30872 0x1dc08f82328033) (w 0x5c3db82e30686 0x440928d2b08be 0x35b402680828047 0x1bac00883d30962)) (q (w 0xf940884025824a 0x49408f8083008a 0xb60088d2b08be 0xb408b862f0f9d) (w 0x117c00b87bb0f7e 0xce01180111a56 0x3c05e802d048d 0x10e42a08017023e))) (q (q (w 0x8c09283d3098a 0x14431a86e70066 0x18bc174400f8022 0x117c0078117060e) (w 0x8c02880250dce 0x240088d2b0032 0x4f41af8a8c801f 0x101a00cc011002e)) (q (w 0x13c40db804b0172 0xb64170847b04c6 0x45c2b6807f0166 0xf6c1ef80190fce) (w 0x10c4166879d014e 0x1f6c3b687df0106 0x1b5439480170fa6 0xd433b80370bd2))))) (q (q (q (q (w 0x1b9c1cd80f10e96 0x24011c7b706ea 0xfd42c784e4804b 0x1c7c18184c90f3a) (w 0x4c403e87270e72 0x64041804507b6 0x9400b8481027a 0x18d4004801101e2)) (q (w 0x19dc08788a900a2 0x1ac2924019806a 0x1fc30282e108f6 0x20c15b81f90ada) (w 0x1c8439686ff0e82 0x17cc07587350e72 0x924130826704d2 0x22a400c8117060e))) (q (q (w 0x14408786350dce 0x940078541002e 0xb6004801101e2 0x924019c2690115) (w 0x3c00c8117060e 0x2401680f1004a 0x191463481868033 0x2c0c041877d0eea)) (q (w 0x5c0918b890dd6 0x8ca004c0190012 0x1dc66187e7007e 0x5c3db87d70e96) (w 0x17ca012c9e10022 0x45c183826902e6 0xdc2f48017007e 0x1a0c004802513c2)))) (q (q (q (w 0x6402886e7006a 0x7e4021402d8022 0x1f1c122822b03d6 0x22a400887070be6) (w 0x8ba01cc10f1422 0x61a021c0170832 0x1c7c3a980478862 0x18d418383f512e6)) (q (w 0x1cc2025c04300a2 0x12c13480eb0422 0x1141db80390106 0x3c0218635005a) (w 0x1b9c01a8683004a 0x64004801100a2 0x17cc017872e805b 0xb408b830704d2))) (q (q (w 0x1443738009004a 0x11c394402d8032 0x5c3e987d70fbe 0x330c01f87e6805f) (w 0x1edc3eb874b0056 0xae4f08011002e 0x30ec380832f0e39 0x9240f987070e1e)) (q (w 0x18c11c4039822e 0x1c1c3df87c70f92 0x1bfa021c0170f76 0x14c04b818f00d2) (w 0xe40d4804300aa 0x278404180090056 0xb40078011002e 0xdc30c80510dce)))))) (q (q (q (q (q (w 0x2c0c4e940098032 0x3e08586eb1712 0x1f6437380230049 0x42c375848700a2) (w 0x8b200cc009001e 0x10e404f4023801e 0x4400780190046 0x13da007c0090216)) (q (w 0x56401782e301e2 0x35b421b40198012 0x42c27b80ff0dd6 0x6400484b10047) (w 0x7405181688033 0x5c0ac89230cee 0x3c004801901e2 0x3c1168008801f))) (q (q (w 0x256c5e58912802f 0x2bbc08b8c4b043e 0x34ac1e9845f003e 0x2400d80110216) (w 0x241988017001e 0x3e13780098042 0x22008c2210011 0xacc0044017856a)) (q (w 0x7e0d380088033 0x22012c1a30011 0x374004402b81be 0xbe06d8008805b) (w 0x2201cc0d70011 0x31400440438512 0x11e0698008808b 0x22025c28d0011)))) (q (q (q (w 0xa3c004404d8526 0x15614a800880a7 0x2202cc1970011 0x894004405d8342) (w 0x196143800880bf 0x308a035c9570011 0x304c004400f801e 0x1be1e4800880db)) (q (w 0x22039c23b0011 0x24c00440758592 0x1f60b2800880ef 0x2203fc9590011) (w 0xfdc00440819ade 0x2161fd80088107 0x22043c3fd0011 0x25ec004408b811a))) (q (q (w 0x23e0688008811b 0x22048c3190011 0x92c004409384fe 0x25e0e48008812b) (w 0x2204cc40d0011 0x18ac004409d9192 0x2861458008813f 0x22053c4130011)) (q (w 0x52400440a9883a 0x2ce1628008815f 0x22033c0670011 0x189400440b7883e) (w 0x2ee21080088173 0x22001c0030011 0x2c00440bd9b36 0x2184000875e8013))))) (q (q (q (q (w 0x1e3c42387e31072 0x2e44a825a8003 0xd6c104804908b5 0x9400b835f05ea) (w 0x92419d401780ba 0x9243ec81eb0416 0x27e04f89f28093 0xa05fc9271079)) (q (w 0x9404380a913c2 0x2dc0b0825a8007 0x27c16180730282 0x79410280750096) (w 0x23c001802b005a 0x100a001c02507d2 0x17400b835b00ee 0x2740f0402b86be))) (q (q (w 0xae00183b70056 0xdec0a1815b04b5 0x174201805f0116 0xb6015800300b2) (w 0x85448188cf1079 0xb402a81e10562 0xc07e89a30056 0x5c00c80488007)) (q (w 0x1540298415052e 0x7ac102820900ea 0x1d3a001c0210006 0x121a002c00504ea) (w 0x119c03c401780ce 0xae2338c568033 0x1f6440886d50081 0xc04b80cb00a2)))) (q (q (q (w 0xe050802f01de 0x42405188b10691 0x5c4108811001e 0x1d42007c0670042) (w 0x206440787fb0056 0x1ff400c874e802f 0x25c15681288033 0x5c12a8019074a)) (q (w 0x8403780350d06 0x11c01d81610dd6 0xf405a80450072 0x161c0ed4019801e) (w 0x22a41f2818709ca 0x20dc08780210992 0x204441a83031042 0x643ff80850057))) (q (q (w 0x8b2001c003001e 0x41403680ab0046 0x3e08586eb020e 0x336c16540038006) (w 0xe402280b500d6 0x1f9a00cc8f9008e 0x1f4c3eb874b0366 0x58409a40238fc2)) (q (w 0x1fec3bb83e0805b 0xb2c22482a5062e 0xd4341845f023a 0x96c0f583708083) (w 0x20405d404983ce 0x29a025c05504da 0x12c05e807f04a6 0xd8c011404b84da)))))))) (q (q (q (q (q (q (w 0x974085800b03ce 0x2ec1e6810700ce 0x1640218065125a 0x11401780b5004a) (w 0x12c01c8047005a 0xe401489d28017 0x19c6544025808e 0x232a014c039005e)) (q (w 0x2b41e6809502ee 0xb400581e880a7 0x2e0258039008e 0x24b4083810b0091) (w 0xe4023802d0086 0xdc31f80b50466 0x12c01780250052 0xc8447c40438006))) (q (q (w 0x2a4029804980d6 0xa401a86830086 0xe40238025005a 0x2c010804b016a) (w 0xf743eb40038006 0x249c242400b8fce 0x4b43b64025907a 0x31343a04029825e)) (q (w 0x8f425f402d905e 0x105c22e84010672 0x10e2ed81fb0902 0x134c26a8207108d) (w 0x1b2405e80828097 0xb0441c40538006 0x16602886b9106a 0x2bc049801115e1)))) (q (q (q (w 0x17624387d88023 0x224297843b017d 0x1ec01a800111fa 0x4e40264001931a) (w 0x1e447c404d826e 0x19622787d280bf 0x1a62037c0450459 0x17400183230196)) (q (w 0x1cc065883880e7 0x21040ee407384da 0x1203ac7d9064e 0xbf402c40059162) (w 0xa402580051022 0x1a0c30c86b90b32 0xd401b80510002 0x11403a80b50006))) (q (q (w 0xd52000c073005e 0x1e3c41c882b1186 0x2d40008809108e 0xec00a8045005e) (w 0x19c0398039008e 0x1cc01c80470076 0x277401d4001801e 0xfa002c00d04da)) (q (w 0x9a41ce400d93c2 0x14006883d0e66 0x16000803d0fb2 0x121c3998269060d) (w 0x1f405c829700ba 0x1413680030132 0x1f64013883c801f 0x100c05c8297090e))))) (q (q (q (q (w 0x1c20140278132 0xc04c800f004e 0xac3ff4007800a 0x14003826d090e) (w 0x24540f98170800b 0x1e0018013009a 0x42405586bd0075 0x1df42158216801f)) (q (w 0x2f8466a807d122e 0x232013c0ab0006 0x9c014c5d3009e 0x424002800f00a6) (w 0x22c4058400584da 0x4006898d004a 0x3e002802f008a 0xbc02380390031))) (q (q (w 0x5c03c8d608033 0x23f434181f1055e 0x83c0384025806a 0xe6425580e90062) (w 0xd4341801704aa 0x20dc17e8810802f 0x293402d8016804f 0x306405981ad0012)) (q (w 0x64012845f004e 0xc00780350d06 0x11401c80b50002 0x17a000c005005e) (w 0x4033806b19b6 0xe40178045008e 0x3404000c005016a 0x152000c00100de)))) (q (q (q (w 0x422002c0bd026e 0x1400f800f811a 0x24a438e400593ba 0x1f5a00bc3d5060e) (w 0x1c243f087e30426 0x7ec14b82ff0fa6 0xd432f82230022 0x28cc02184568023)) (q (w 0x6601a865f0fa6 0x3e05781ab001d 0x7e38682f90e5d 0x3c00f89db0039) (w 0xd433b80110032 0x3e0008a770006 0x19422b833908b9 0xcc05240119466))) (q (q (w 0x14436a81cd002e 0x1d0465180568033 0x3c408480190146 0x641744025803e) (w 0x28c0b48017802e 0x4400f8025003a 0x29dc00780350cee 0x27740018001000a)) (q (w 0xd040608444801f 0x11bc12180a30d06 0x1f8c084803507ca 0x1f543f087d70e96) (w 0xa408440118fce 0x3c001809100fa 0xb400f4019800a 0x339c0e18011014a)))))) (q (q (q (q (w 0x1f52008c0350cee 0xbec1c1401d803e 0x28c09181cb0022 0x14c003810902f6) (w 0x7400c80350cee 0x14000800f14ee 0x72002c9dd0006 0x9b40024007802e)) (q (w 0x4dc5d640059a02 0xbc02380390276 0x409286eb000a 0xbfc1278112801f) (w 0x339c02886b908a6 0xbc0018599001a 0x14022801b0a02 0x2c3a5400d801e))) (q (q (w 0x744918683002e 0xc007801b001a 0x140178045016a 0x1a0c37580488017) (w 0x11c01c80b51246 0x494001800b000a 0x2d4119400d8002 0x4a007c005005e)) (q (w 0xc036872305f2 0x11400d80470072 0x1040984011800a 0x405a86ff0e1e) (w 0xbc07e89a30302 0x15bc0a34013800a 0x6d411a83a3073e 0x18c03480610a46)))) (q (q (q (w 0x96c10a890102f2 0x7cc1ea809b04ba 0x3c00e81810026 0x197c31f86191346) (w 0x57c491803701fa 0x4400a80ad0012 0xe400080af035a 0x6c001800b005e)) (q (w 0x260028045001a 0x11400d80070045 0x3400480b5005e 0xe00280030016) (w 0x342436883c5091d 0x19c0084005824a 0x840008003000a 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h61 h71 h76 h79 h91 h95 h96 h97 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4106,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1202,(R u98 Z2145 98),Z3489⟩,⟨(R u1 Z424 1),(R Z1473 u61 61),Z2358,Z3738⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),Z1754,Z2700,Z3896⟩,⟨(R u82 Z1011 82),Z1958,(R (R Z3013 u121 121) u124 124),Z4000⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1262 91),(R Z2196 u59 59),Z3560⟩,⟨(R (R Z509 u66 66) u76 76),Z1507,(R u63 Z2390 63),Z3791⟩,⟨(R u79 Z805 79),(R u34 Z1811 34),Z2767,(R Z3920 u76 76)⟩,⟨Z1063,Z2016,(R Z3200 u61 61),Z4022⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4142 u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1325 82),Z2277,Z3620⟩,⟨(R u79 Z645 79),(R Z1547 u96 96),(R (R Z2484 u111 111) u128 128),Z3830⟩,⟨(R u82 Z903 82),Z1867,Z2859,(R Z3939 u76 76)⟩,⟨(R u18 Z1094 18),Z2043,(R u63 Z3267 63),Z4056⟩⟩,⟨⟨⟨Z307,Z4164,Z307,Z307⟩,(R u60 Z1407 60),Z2330,Z3688⟩,⟨Z669,Z1632,Z2597,Z3864⟩,⟨(R u91 Z960 91),Z1905,Z2932,(R Z3958 u121 121)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2070,Z3331,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1215,(R u98 Z2157 98),Z3498⟩,⟨(R u65 Z443 65),Z1490,Z2365,Z3758⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1766,(R (R Z2724 u55 55) u61 61),(R Z3903 u96 96)⟩,⟨Z1027,(R Z1983 u55 55),(R u60 Z3086 60),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4128,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1288,(R u60 Z2229 60),Z3591⟩,⟨(R (R Z533 u15 15) u27 27),Z1514,Z2435,Z3805⟩,⟨(R (R Z829 u76 76) u96 96),(R u98 Z1827 98),Z2779,(R (R Z3925 u76 76) u96 96)⟩,⟨Z1070,Z2021,(R (R Z3224 u125 125) u128 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u91 Z1370 91),(R Z2300 u61 61),Z3637⟩,⟨Z650,(R u63 Z1568 63),Z2499,Z3835⟩,⟨(R u82 Z910 82),Z1880,(R Z2881 u55 55),Z3945⟩,⟨(R u82 Z1113 82),Z2051,(R u63 (R u60 Z3271 60) 63),Z4060⟩⟩,⟨⟨Z357,(R u60 Z1413 60),Z2336,Z3703⟩,⟨Z694,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R u18 Z973 18),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2080,Z3339,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4115 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1229 u96 96),Z2166,Z3517⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),Z2370,Z3762⟩,⟨Z790,(R (R Z1795 u97 97) u115 115),(R (R Z2748 u119 119) u125 125),Z3909⟩,⟨Z1039,(R (R Z2006 u71 71) u111 111),(R u60 (R Z3092 u59 59) 60),Z4010⟩⟩,⟨⟨⟨Z173,Z4133,Z173,Z173⟩,(R u18 Z1299 18),(R u60 Z2233 60),Z3606⟩,⟨Z588,Z1520,Z2459,Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z2787,(R Z3930 u76 76)⟩,⟨Z1075,Z2029,(R Z3228 u125 125),Z4030⟩⟩,⟨⟨⟨Z249,(R Z4153 u115 115),Z249,Z249⟩,(R u123 (R u91 Z1377 91) 123),Z2311,Z3654⟩,⟨Z654,Z1617,(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨Z917,Z1892,(R (R Z2906 u119 119) u128 128),(R Z3950 u107 107)⟩,⟨Z1129,Z2056,Z3317,(R Z4065 u96 96)⟩⟩,⟨⟨(R Z402 u71 71),Z1452,Z2341,Z3718⟩,⟨Z707,(R u98 Z1737 98),(R u60 Z2655 60),Z3880⟩,⟨(R u18 Z985 18),Z1929,(R u60 Z2969 60),Z3991⟩,⟨Z1189,Z2097,Z3422,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4119 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1242,Z2181,Z3543⟩,⟨Z469,Z1501,Z2377,Z3784⟩,⟨Z794,(R u34 Z1800 34),Z2755,Z3914⟩,⟨Z1052,Z2011,Z3177,Z4016⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4137,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1311,(R u60 Z2242 60),Z3616⟩,⟨Z626,Z1535,Z2474,Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2799,(R (R Z3934 u76 76) u115 115)⟩,⟨(R u18 Z1083 18),Z2034,(R u63 Z3246 63),Z4051⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,(R u123 (R u91 Z1387 91) 123),(R (R Z2325 u111 111) u125 125),Z3682⟩,⟨(R u79 Z659 79),Z1628,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R Z941 u27 27),(R Z1900 u97 97),(R Z2911 u128 128),Z3954⟩,⟨(R Z1151 u55 55),Z2063,Z3323,(R Z4070 u96 96)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1469 u61 61),Z2345,Z3724⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z3884⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R u60 Z2981 60),(R Z3996 u107 107)⟩,⟨Z1196,(R u34 Z2122 34),Z3451,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4107,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1211,(R u98 Z2148 98),Z3491⟩,⟨(R u1 Z426 1),Z1478,Z2359,Z3739⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1763,Z2706,Z3899⟩,⟨(R u82 Z1012 82),Z1959,(R (R Z3015 u121 121) u124 124),Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z1264 91),Z2223,Z3561⟩,⟨Z512,Z1510,(R u63 Z2394 63),Z3794⟩,⟨(R u79 Z807 79),(R u34 Z1815 34),Z2768,(R Z3921 u76 76)⟩,⟨Z1064,Z2018,(R Z3201 u61 61),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4143,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1329 82),Z2285,Z3632⟩,⟨(R u79 Z646 79),(R Z1552 u96 96),(R (R Z2485 u111 111) u128 128),Z3831⟩,⟨(R u82 Z906 82),Z1868,Z2871,Z3941⟩,⟨(R u82 Z1103 82),Z2045,(R u63 Z3268 63),Z4057⟩⟩,⟨⟨⟨Z310,(R Z4166 u121 121),Z310,Z310⟩,(R u60 Z1410 60),Z2331,Z3690⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2598,Z3866⟩,⟨(R Z966 u115 115),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R (R Z1177 u95 95) u119 119),Z2074,Z3333,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4111 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1218,(R u98 Z2158 98),Z3500⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),Z2367,Z3759⟩,⟨Z777,Z1768,(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨Z1032,(R Z1984 u55 55),(R u60 Z3087 60),Z4007⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,(R u18 Z1290 18),Z2230,Z3594⟩,⟨(R u91 (R u79 Z550 79) 91),Z1515,Z2446,Z3806⟩,⟨Z830,(R u98 Z1828 98),Z2781,(R Z3926 u76 76)⟩,⟨Z1071,Z2025,(R (R Z3225 u125 125) u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4147 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u123 (R u91 Z1371 91) 123),(R Z2302 u61 61),Z3639⟩,⟨Z651,(R (R Z1574 u15 15) u27 27),Z2511,Z3837⟩,⟨(R u82 Z912 82),Z1881,(R Z2883 u55 55),(R Z3946 u96 96)⟩,⟨(R u82 Z1114 82),Z2052,(R u63 Z3272 63),Z4061⟩⟩,⟨⟨Z375,(R u60 Z1414 60),Z2337,Z3704⟩,⟨Z695,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z2965,Z3986⟩,⟨Z1182,Z2083,Z3341,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4116 u107 107),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1234 u96 96),Z2171,Z3536⟩,⟨(R u65 Z452 65),(R Z1498 u125 125),Z2371,Z3763⟩,⟨Z791,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R Z2750 u119 119) u125 125),Z3911⟩,⟨Z1043,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u60 (R Z3093 u59 59) 60),(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z186,Z4134,Z186,Z186⟩,(R u18 Z1302 18),(R u60 Z2235 60),Z3613⟩,⟨Z590,Z1532,Z2460,Z3816⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2788,(R Z3931 u76 76)⟩,⟨(R u18 Z1077 18),Z2030,(R Z3229 u128 128),(R Z4031 u121 121)⟩⟩,⟨⟨⟨Z255,(R Z4154 u115 115),Z255,Z255⟩,(R u91 Z1381 91),Z2320,Z3670⟩,⟨(R u79 Z656 79),Z1618,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z924,Z1893,(R (R Z2907 u119 119) u128 128),Z3951⟩,⟨Z1135,Z2057,Z3318,(R Z4067 u96 96)⟩⟩,⟨⟨(R Z404 u71 71),Z1453,Z2342,Z3719⟩,⟨Z713,(R u98 Z1739 98),(R u60 Z2656 60),Z3881⟩,⟨(R u18 Z986 18),(R u98 Z1932 98),Z2972,Z3993⟩,⟨Z1190,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3434,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4120 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1254,(R Z2191 u59 59),Z3553⟩,⟨Z471,Z1502,Z2380,Z3786⟩,⟨Z795,(R u34 Z1801 34),Z2756,(R Z3915 u121 121)⟩,⟨Z1053,Z2013,Z3194,Z4018⟩⟩,⟨⟨⟨Z194,(R Z4138 u121 121),Z194,Z194⟩,(R u82 Z1316 82),(R u60 Z2243 60),Z3617⟩,⟨Z627,Z1536,Z2476,Z3827⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,Z2802,(R Z3935 u76 76)⟩,⟨(R u18 Z1087 18),Z2039,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4053⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4159 u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R u91 Z1388 91) u95 95),(R (R Z2326 u111 111) u125 125),Z3683⟩,⟨(R u79 Z660 79),Z1629,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u91 Z948 91),(R Z1901 u97 97),Z2920,(R Z3955 u115 115)⟩,⟨(R Z1153 u55 55),Z2064,Z3325,(R Z4071 u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1470 u61 61),Z2349,Z3733⟩,⟨Z723,Z1746,(R (R Z2694 u115 115) u124 124),Z3885⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z2990,Z3997⟩,⟨Z1197,(R u34 Z2128 34),Z3456,(R Z4103 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4108 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1212,(R u98 Z2151 98),Z3495⟩,⟨(R u65 Z434 65),Z1479,Z2361,Z3741⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z1764,(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨Z1023,(R Z1979 u55 55),(R u60 Z3083 60),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1273 91),(R u60 Z2226 60),Z3564⟩,⟨Z516,Z1512,(R u63 Z2396 63),Z3801⟩,⟨(R u79 Z812 79),Z1824,Z2776,(R Z3922 u76 76)⟩,⟨Z1065,Z2019,Z3220,Z4024⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4144,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1331 82),(R Z2297 u61 61),Z3633⟩,⟨(R u79 Z647 79),(R u63 Z1557 63),(R (R Z2486 u111 111) u128 128),Z3832⟩,⟨(R u82 Z907 82),Z1872,Z2878,Z3942⟩,⟨(R u82 Z1107 82),Z2046,(R u63 (R u60 Z3269 60) 63),Z4058⟩⟩,⟨⟨(R Z321 u15 15),Z1411,Z2332,Z3691⟩,⟨Z680,(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z970,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2076,Z3335,(R (R Z4076 u96 96) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4113,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1224,(R u98 Z2160 98),Z3503⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),Z2368,Z3760⟩,⟨Z788,Z1779,Z2736,(R Z3907 u107 107)⟩,⟨Z1037,Z1985,(R u60 Z3088 60),Z4008⟩⟩,⟨⟨⟨Z146,(R Z4130 u121 121),Z146,Z146⟩,(R u18 Z1296 18),(R u60 Z2231 60),Z3595⟩,⟨(R u91 (R u79 Z555 79) 91),Z1516,Z2456,Z3808⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z2782,(R Z3928 u76 76)⟩,⟨Z1072,Z2027,(R (R Z3226 u125 125) u128 128),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4148 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z1375 91),Z2307,Z3641⟩,⟨Z652,Z1607,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3839⟩,⟨(R u82 Z914 82),Z1886,(R Z2884 u55 55),Z3947⟩,⟨(R u82 Z1115 82),Z2054,(R u63 Z3273 63),(R Z4062 u121 121)⟩⟩,⟨⟨Z399,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2338,Z3706⟩,⟨Z700,(R u98 Z1735 98),Z2647,Z3876⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),(R u60 Z2966 60),(R Z3987 u96 96)⟩,⟨Z1184,Z2086,Z3385,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4117 u107 107),Z88,Z88⟩,Z1235,Z2172,Z3538⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),Z2374,Z3764⟩,⟨Z792,(R (R (R Z1798 u97 97) u107 107) u115 115),(R (R Z2752 u119 119) u125 125),(R Z3912 u115 115)⟩,⟨Z1044,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u60 (R Z3094 u59 59) 60),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z4135 u115 115),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u18 Z1303 18),(R u60 Z2239 60),Z3614⟩,⟨Z618,Z1533,Z2461,Z3817⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2793,(R Z3932 u76 76)⟩,⟨(R u18 Z1081 18),Z2031,(R u63 Z3235 63),Z4033⟩⟩,⟨⟨⟨Z261,(R (R Z4155 u115 115) u121 121),Z261,Z261⟩,(R u123 (R u91 Z1382 91) 123),(R (R Z2323 u111 111) u125 125),Z3674⟩,⟨(R u79 Z657 79),Z1620,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z936,Z1894,(R (R Z2909 u119 119) u128 128),Z3952⟩,⟨Z1141,Z2059,Z3319,(R (R Z4068 u96 96) u107 107)⟩⟩,⟨⟨Z406,Z1455,Z2343,Z3721⟩,⟨Z719,(R u98 Z1740 98),(R u60 Z2664 60),Z3882⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R u60 Z2977 60),Z3994⟩,⟨Z1191,(R (R Z2115 u97 97) u121 121),Z3439,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4121 u107 107) u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1256 u27 27),(R Z2193 u59 59),Z3555⟩,⟨Z472,Z1503,(R u63 Z2385 63),Z3787⟩,⟨Z796,(R u34 Z1803 34),Z2762,Z3917⟩,⟨Z1057,Z2014,(R Z3198 u61 61),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1319 82),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3618⟩,⟨Z628,Z1545,Z2479,Z3828⟩,⟨(R u18 (R Z900 u2 2) 18),Z1855,Z2804,(R Z3936 u76 76)⟩,⟨(R u18 Z1088 18),Z2040,(R u63 (R u60 Z3265 60) 63),(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z303,Z4161,Z303,Z303⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨Z663,Z1630,(R u98 (R u82 Z2586 82) 98),Z3862⟩,⟨Z949,(R Z1903 u97 97),Z2921,Z3956⟩,⟨(R Z1154 u55 55),Z2065,Z3327,(R Z4072 u96 96)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1471 u61 61),Z2356,Z3735⟩,⟨(R u79 Z751 79),Z1751,(R (R Z2695 u115 115) u124 124),Z3886⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),Z3010,Z3998⟩,⟨Z1199,(R u34 Z2132 34),Z3458,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4109,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1214,(R u98 Z2154 98),Z3496⟩,⟨(R u65 Z437 65),Z1481,Z2363,Z3756⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z1765,(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨Z1025,(R Z1982 u55 55),(R u60 Z3085 60),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4127 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1286 u121 121),Z2227,Z3589⟩,⟨Z521,Z1513,(R u63 Z2399 63),Z3803⟩,⟨Z818,(R u98 Z1826 98),Z2778,(R Z3924 u76 76)⟩,⟨Z1069,Z2020,Z3223,Z4025⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4145,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1332 82),(R Z2299 u61 61),Z3635⟩,⟨(R u79 Z648 79),(R u63 Z1562 63),Z2488,Z3833⟩,⟨(R u82 Z909 82),Z1877,(R Z2880 u55 55),Z3943⟩,⟨(R u82 Z1109 82),Z2047,(R u63 (R u60 Z3270 60) 63),(R Z4059 u115 115)⟩⟩,⟨⟨Z353,(R u60 Z1412 60),Z2333,Z3697⟩,⟨Z693,(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3982⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2077,Z3337,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4114 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1227,(R u98 Z2163 98),Z3505⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),Z2369,Z3761⟩,⟨Z789,(R (R (R Z1793 u97 97) u107 107) u115 115),(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),(R u60 Z3091 60),Z4009⟩⟩,⟨⟨⟨Z159,Z4132,Z159,Z159⟩,(R u18 Z1297 18),Z2232,Z3596⟩,⟨Z569,Z1519,Z2458,Z3809⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z2783,(R (R Z3929 u76 76) u107 107)⟩,⟨Z1074,Z2028,(R (R Z3227 u125 125) u128 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u123 (R u91 Z1376 91) 123),Z2309,Z3644⟩,⟨Z653,Z1614,Z2541,Z3840⟩,⟨(R u82 (R Z916 u66 66) 82),Z1887,Z2901,Z3949⟩,⟨(R u82 Z1120 82),Z2055,(R u63 Z3274 63),Z4064⟩⟩,⟨⟨(R Z401 u71 71),Z1447,Z2339,Z3716⟩,⟨Z701,(R u98 Z1736 98),(R u60 Z2652 60),Z3879⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R u60 Z2968 60),(R Z3988 u96 96)⟩,⟨Z1187,Z2089,Z3399,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4118 u107 107) u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1241,Z2175,Z3540⟩,⟨Z460,Z1500,Z2375,Z3774⟩,⟨Z793,Z1799,Z2753,Z3913⟩,⟨Z1051,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u60 (R Z3096 u59 59) 60),Z4015⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4136,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1306 18),(R u60 Z2240 60),Z3615⟩,⟨Z625,Z1534,Z2472,Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z2794,(R Z3933 u76 76)⟩,⟨(R u18 Z1082 18),Z2032,(R u63 Z3236 63),(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z275,(R Z4157 u115 115),Z275,Z275⟩,(R u123 (R u91 Z1383 91) 123),(R Z2324 u111 111),Z3680⟩,⟨(R u79 Z658 79),Z1626,(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨(R Z938 u27 27),Z1898,(R (R Z2910 u119 119) u128 128),Z3953⟩,⟨Z1146,Z2060,Z3321,(R Z4069 u96 96)⟩⟩,⟨⟨(R u1 Z414 1),Z1464,Z2344,Z3722⟩,⟨Z721,(R u98 Z1742 98),(R u60 Z2665 60),Z3883⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R u60 Z2978 60),(R Z3995 u107 107)⟩,⟨Z1192,Z2117,Z3445,(R Z4097 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4123 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1259 u27 27),(R Z2195 u59 59),Z3559⟩,⟨Z491,Z1504,(R u63 Z2388 63),Z3789⟩,⟨Z797,(R u34 Z1810 34),Z2763,(R Z3918 u76 76)⟩,⟨Z1058,Z2015,(R Z3199 u61 61),Z4020⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4141 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1323 82),Z2276,Z3619⟩,⟨(R Z639 u15 15),Z1546,(R (R Z2482 u111 111) u128 128),Z3829⟩,⟨(R u82 Z902 82),Z1866,Z2805,(R (R Z3937 u76 76) u121 121)⟩,⟨(R u18 Z1089 18),Z2042,(R u63 Z3266 63),Z4055⟩⟩,⟨⟨⟨Z304,(R Z4162 u121 121),Z304,Z304⟩,Z1406,Z2329,Z3686⟩,⟨Z664,Z1631,(R u98 (R u82 Z2587 82) 98),Z3863⟩,⟨(R u91 Z951 91),(R Z1904 u97 97),Z2922,Z3957⟩,⟨Z1156,Z2067,Z3328,(R (R Z4073 u96 96) u115 115)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1472 u61 61),Z2357,Z3737⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1752,(R (R Z2697 u115 115) u124 124),(R Z3895 u76 76)⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),(R (R Z3012 u121 121) u124 124),Z3999⟩,⟨Z1200,(R u34 Z2134 34),Z3488,Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
