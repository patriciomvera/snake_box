import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12885770304) (lf 90119) (lf 90119)) (lf 11879686285) (lf 5436416017) (lf 3522841)) (node (lf 82209907429036952849055752) (lf 7852204085) (lf 66526426882121) (lf 3342675)) (node (lf 87421711769747) (lf 1548349) (lf 57731273482311) (lf 3441023)) (node (lf 1417379) (lf 963883583378350214) (lf 132506990739664) (lf 10603937822))) (node (node (node (lf 1368199) (lf 15369617486) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 63227757748243) (lf 3162411)) (node (lf 10403111059) (lf 31339772698647) (lf 12765570287955625000986) (lf 3490145)) (node (lf 1302559) (lf 35738221944865) (lf 66527500755017) (lf 15369109520)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 8121131093) (lf 14362001443))) (node (node (node (lf 11476885643) (lf 15435874394) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 7852499029) (lf 3359031)) (node (lf 30238247673863) (lf 66524279136309) (lf 778327) (lf 3244397)) (node (lf 35736342749209) (lf 581699) (lf 9150634525732254580904) (lf 737304)) (node (lf 7046766631) (lf 7315529805) (lf 136904835801273) (lf 100067235512366))) (node (node (node (lf 13892968593) (lf 131956831289446) (lf 13892968593) (lf 13892968593)) (lf 8855301943827363070096) (lf 12617996333166656798742) (lf 3227973)) (node (lf 963857191810515078) (lf 136902151184567) (lf 1585318751787155488) (lf 3408249)) (node (lf 106113677893777) (lf 56630687899719) (lf 7584194605) (lf 10469720092)) (node (lf 10994736873683535806474) (lf 12322848423588720623686) (lf 3162371) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 13825065027) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 132505178595529) (lf 3359007)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 8120901705) (lf 3490135)) (node (lf 10537361547) (lf 4362575917) (lf 1612345848116297766) (lf 9663873040)) (node (lf 1876137) (lf 5973286983) (lf 1085497268139327664) (lf 10604068894))) (node (node (node (lf 13356032135) (lf 13825359950) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 14363033811) (lf 3359023)) (node (lf 14161240211) (lf 1396146674501730326) (lf 6241869909) (lf 3342691)) (node (lf 1288081172622204950) (lf 1441187618913386528) (lf 108807456308923179341512744) (lf 9664610320)) (node (lf 127005875314855) (lf 58829979623499) (lf 136355885383892) (lf 1876003))) (node (node (node (lf 95118293082253) (lf 16643981402) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 14295916693) (lf 3211577)) (node (lf 30238650327047) (lf 66524279136297) (lf 6376087631) (lf 3408241)) (node (lf 4362346527) (lf 696397) (lf 59930564976683) (lf 868376)) (node (lf 11879653543) (lf 14832738507) (lf 1121530463204868280) (lf 117659421818926))) (node (node (node (lf 11745353863) (lf 933994) (lf 11745353863) (lf 11745353863)) (lf 11289650596080848748562) (lf 119311441649815) (lf 3211591)) (node (lf 7896026205551422750854) (lf 864792845495992488) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 1335331) (lf 56630687883271) (lf 131957302001836) (lf 10469851164)) (node (lf 783720904639398026) (lf 14027448519) (lf 3260675) (lf 126456051843126)))) (node (node (node (node (lf 89070240874630) (lf 15435874371) (lf 89070240874630) (lf 89070240874630)) (lf 166029477404714) (lf 941365585509941392) (lf 3490079)) (node (lf 3422740499) (lf 16443187381) (lf 136903762043093) (lf 3391835)) (node (lf 1286173) (lf 12953559213) (lf 127558852821190) (lf 95667175669776)) (node (lf 1026919682631073954) (lf 7047159881) (lf 1666395641519816754) (lf 11677319203))) (node (node (node (lf 2885787659) (lf 15369683030) (lf 2885787659) (lf 2885787659)) (lf 35737416605713) (lf 14363025554) (lf 3506479)) (node (lf 117110136283283) (lf 101717107859607) (lf 6241869909) (lf 3539303)) (node (lf 10671579287) (lf 106115557105825) (lf 132506789404873) (lf 286744)) (node (lf 127005875298439) (lf 58829979607051) (lf 66528305946681) (lf 868387))) (node (node (node (lf 10671497355) (lf 1876074) (lf 10671497355) (lf 10671497355)) (lf 106114751766673) (lf 16443482325) (lf 3408193)) (node (lf 100615985488019) (lf 35737953443865) (lf 6375989279) (lf 3539313)) (node (lf 4362346525) (lf 1876169) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 15637815465) (lf 15906513101) (lf 7852630077) (lf 126455514972206))) (node (node (node (lf 783713206245867654) (lf 16643981426) (lf 783713206245867654) (lf 783713206245867654)) (lf 12282388627) (lf 118761685827734) (lf 3359055)) (node (lf 1269787) (lf 1116998273120764072) (lf 860261) (lf 3391869)) (node (lf 811043) (lf 118211393167559) (lf 62129454063665) (lf 10603487262)) (node (lf 7315234859) (lf 5436465225) (lf 3449251) (lf 136351656640566)))) (node (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 11879702699) (lf 63227757764691) (lf 3227941)) (node (lf 5570453523) (lf 9002857885867424759956) (lf 51133398278171) (lf 3375457)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 1908841) (lf 113259361976336)) (node (lf 56628540153895) (lf 15638012103) (lf 8121131123) (lf 12885426211))) (node (node (node (lf 1155211) (lf 14362230870) (lf 1155211) (lf 1155211)) (lf 62126769446929) (lf 7852433491) (lf 3162419)) (node (lf 17044108140563) (lf 101167352037526) (lf 761933) (lf 3342697)) (node (lf 18144022470673) (lf 106115490054304) (lf 136905372803273) (lf 12885426200)) (node (lf 8486322024707295297670) (lf 1679437) (lf 1693419988130136120) (lf 933923))) (node (node (node (lf 11745239175) (lf 1876082) (lf 11745239175) (lf 11745239175)) (lf 132504104607913) (lf 48934106587159) (lf 3522881)) (node (lf 118208171532423) (lf 94300641405253634983526424) (lf 5973352481) (lf 3309941)) (node (lf 4362346513) (lf 125358554317000) (lf 62129722712141) (lf 105563585773596)) (node (lf 25841543503883) (lf 15906480269) (lf 208914994790460) (lf 136351119769646))) (node (node (lf 927837191354318982) (lf 4094074931) (lf 66526426882133) (lf 3539279)) (node (lf 50029859659795) (lf 1466539) (lf 1908965) (lf 3539325)) (node (lf 1859747) (lf 127008023109831) (lf 1657386792259289136) (lf 105563719991326)) (node (lf 7315365933) (lf 7583965261) (lf 3383707) (lf 12885639232))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131954281152576) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 62127843385361) (lf 3244315)) (node (lf 11879456909) (lf 7852236853) (lf 66526426882073) (lf 3359063)) (node (lf 87421711769739) (lf 35738221977629) (lf 57731273482279) (lf 3473791)) (node (lf 1482915) (lf 1035941177416278150) (lf 132506990739632) (lf 10604027934))) (node (node (node (lf 1630343) (lf 126457662455886) (lf 1630343) (lf 1630343)) (lf 35737416622125) (lf 63228026183699) (lf 3244331)) (node (lf 12013723795) (lf 30239992635415) (lf 12765570287955624935450) (lf 3514795)) (node (lf 18144022454295) (lf 35737953509409) (lf 66527500754985) (lf 126453501706256)) (node (lf 100617059377319) (lf 1663051) (lf 8121131061) (lf 14362632278))) (node (node (node (lf 86321394720907) (lf 868442) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 14564368595) (lf 3424567)) (node (lf 47832447000599) (lf 35737953558569) (lf 778319) (lf 3309933)) (node (lf 2214846489) (lf 614467) (lf 9150666052578913616040) (lf 827416)) (node (lf 3825606697) (lf 5436448781) (lf 136905574121688) (lf 105564793733166))) (node (node (node (lf 11745353867) (lf 15435972710) (lf 11745353867) (lf 11745353867)) (lf 1466419) (lf 12617996332616565440534) (lf 3293509)) (node (lf 963870386419851410) (lf 136901614297257) (lf 1859683) (lf 3424633)) (node (lf 88521290514576) (lf 56630687948871) (lf 110016382146554406048989228) (lf 10469810204)) (node (lf 11745468587) (lf 1504253957957607498) (lf 3187075) (lf 12214550582)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 132505178595473) (lf 3408159)) (node (lf 1204243) (lf 16443154611) (lf 5973286937) (lf 3539287)) (node (lf 10671579283) (lf 4362575901) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 1482925) (lf 7047028807) (lf 64329148555347) (lf 131951999451166))) (node (node (node (lf 22541666230281) (lf 136353267253326) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622097) (lf 117661972979858) (lf 3408175)) (node (lf 14161436819) (lf 1396146124410372118) (lf 6241869901) (lf 3408231)) (node (lf 1288081172555055126) (lf 1441187618644951072) (lf 108807751456828358694338600) (lf 136349106503696)) (node (lf 100617059360903) (lf 58829979639883) (lf 134705476960436) (lf 1335397))) (node (node (node (lf 112711552868493) (lf 15435874405) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783057) (lf 14832836821) (lf 3244349)) (node (lf 47830836371463) (lf 66524279136281) (lf 6376087583) (lf 3457393)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 58830516477995) (lf 16107044888)) (node (lf 12416524455) (lf 15906480331) (lf 136904768684216) (lf 11677679662))) (node (node (node (lf 13892837511) (lf 16643981418) (lf 13892837511) (lf 13892837511)) (lf 12282405043) (lf 118211661586583) (lf 3342663)) (node (lf 48932092846089) (lf 1116998273120780468) (lf 15302680738) (lf 3187075)) (node (lf 319523) (lf 98530627489893313900199942) (lf 130307430383788) (lf 131951865233436)) (node (lf 1417261) (lf 114363102478534) (lf 3293443) (lf 12214681654)))) (node (node (node (node (lf 1105927) (lf 868419) (lf 1105927) (lf 1105927)) (lf 166029477404710) (lf 1080978823225868432) (lf 3522847)) (node (lf 5570224147) (lf 12685058197) (lf 136903762043081) (lf 3473755)) (node (lf 85837127663781805736280084) (lf 12953559197) (lf 127558852821158) (lf 100065222246416)) (node (lf 1368103) (lf 5973286921) (lf 1666395641519685682) (lf 11678277678))) (node (node (node (lf 2885902347) (lf 126458199326806) (lf 2885902347) (lf 2885902347)) (lf 62126769446957) (lf 1744981) (lf 3522863)) (node (lf 117110136348821) (lf 100617327796375) (lf 6241869901) (lf 3178857)) (node (lf 87971601793174) (lf 106115288670369) (lf 132506789404841) (lf 1335320)) (node (lf 6715398561535624495238) (lf 99740291179273090748661770) (lf 66527500640313) (lf 1335402))) (node (node (node (lf 11745239179) (lf 16107044965) (lf 11745239179) (lf 11745239179)) (lf 132504104607917) (lf 14832803989) (lf 3440961)) (node (lf 118208171532435) (lf 66524816023593) (lf 6241853521) (lf 3359091)) (node (lf 35736342700049) (lf 1745101) (lf 1630361895557480490) (lf 10469269532)) (node (lf 15637881001) (lf 14027432077) (lf 7852499005) (lf 11677810734))) (node (node (lf 927828394321723526) (lf 819754100241744018) (lf 118211594469526) (lf 3440975)) (node (lf 17044376608787) (lf 1548467) (lf 893029) (lf 3416479)) (node (lf 1368227) (lf 127007486189767) (lf 1657386792527921232) (lf 10940039198)) (node (lf 4094042157) (lf 7583965263) (lf 3482023) (lf 12885450816)))) (node (node (node (node (lf 4765048839) (lf 117661569302606) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 63228026200147) (lf 3309861)) (node (lf 10134659219) (lf 1499191) (lf 51133398212635) (lf 3408225)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 66528037642343) (lf 117657408552976)) (node (lf 30239724199943) (lf 14564335817) (lf 66528306159669) (lf 12886237248))) (node (node (node (lf 1269899) (lf 136353804124246) (lf 1269899) (lf 1269899)) (lf 91882494582086001678942224) (lf 6241853525) (lf 3277107)) (node (lf 17044108140551) (lf 100617260679318) (lf 761885) (lf 3359083)) (node (lf 35736342749213) (lf 106115489988768) (lf 136905372803241) (lf 548888)) (node (lf 1384489) (lf 5436448843) (lf 1693419987324829752) (lf 1335410))) (node (node (node (lf 13892722823) (lf 16643981413) (lf 13892722823) (lf 13892722823)) (lf 132504104607889) (lf 48934106488855) (lf 3547567)) (node (lf 118209782210711) (lf 106115288719541) (lf 1585318752055656528) (lf 3342709)) (node (lf 88521357631633) (lf 1630279) (lf 7315742797) (lf 10469531676)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 208914994659388) (lf 105565330604086))) (node (node (lf 1187857) (lf 7852171315) (lf 5973401673) (lf 3162451)) (node (lf 50029859659787) (lf 1466523) (lf 1941733) (lf 3359103)) (node (lf 827445) (lf 118211393151111) (lf 132507057856721) (lf 10603749406)) (node (lf 11879686315) (lf 5436448785) (lf 3490065) (lf 12885729344))))) (node (node (node (node (node (lf 1138823) (lf 12885835840) (lf 1138823) (lf 1138823)) (lf 12684992653) (lf 7583965201) (lf 3293467)) (node (lf 11879587985) (lf 12416622771) (lf 8120901717) (lf 3408215)) (node (lf 10671595675) (lf 4362575925) (lf 57731273252903) (lf 3506559)) (node (lf 1417385) (lf 1035945575462789254) (lf 132506990543024) (lf 15369224222))) (node (node (node (lf 11208417415) (lf 13825294414) (lf 11208417415) (lf 11208417415)) (lf 26941189365777) (lf 102157552558725185994768402) (lf 3309867)) (node (lf 14161207443) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3539297)) (node (lf 10551960966121102983190) (lf 1441187618913452080) (lf 66528037642313) (lf 9664544784)) (node (lf 127005338443943) (lf 50033081294923) (lf 112434528969722038816768052) (lf 737315))) (node (node (node (lf 95118293049483) (lf 16107044954) (lf 95118293049483) (lf 95118293049483)) (lf 106114751783081) (lf 14832804051) (lf 3473719)) (node (lf 30238650327059) (lf 35737953558553) (lf 778271) (lf 3285391)) (node (lf 35736342749201) (lf 680003) (lf 59930565173323) (lf 1875992)) (node (lf 7046832169) (lf 7315628109) (lf 136905574121656) (lf 11677491246))) (node (node (node (lf 13892837515) (lf 136354877866086) (lf 13892837515) (lf 13892837515)) (lf 63225610018867) (lf 119311441748167) (lf 3342661)) (node (lf 963870385950048390) (lf 136902151184565) (lf 63229100089443) (lf 3449251)) (node (lf 105563922088080) (lf 47834057990151) (lf 132507057627309) (lf 15369207836)) (node (lf 11611234443) (lf 1504253957957607494) (lf 3195139) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 737347) (lf 1335435) (lf 1335435)) (lf 26941189349415) (lf 132505178579089) (lf 3440927)) (node (lf 3422724115) (lf 12685090997) (lf 8120901657) (lf 3211609)) (node (lf 10671579275) (lf 11658630518499183001628) (lf 1612345298024710182) (lf 86871082516496)) (node (lf 1876141) (lf 5973352521) (lf 64329148424243) (lf 10604134430))) (node (node (node (lf 109962438189190) (lf 14362034262) (lf 109962438189190) (lf 109962438189190)) (lf 62126769446959) (lf 117661972979858) (lf 3440943)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 761947) (lf 3424615)) (node (lf 10805829787) (lf 106115557171377) (lf 108807751488355205353373736) (lf 10469212184)) (node (lf 127005875364007) (lf 50033081278475) (lf 2039929) (lf 15435874339))) (node (node (node (lf 112711552966797) (lf 15436914790) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 16443449557) (lf 3350935)) (node (lf 47832447049751) (lf 35737953542169) (lf 6376054863) (lf 3482023)) (node (lf 35736342732817) (lf 1679561) (lf 1630362445917470794) (lf 933912)) (node (lf 15637749927) (lf 13758980237) (lf 1121530463204868280) (lf 11677769774))) (node (node (node (lf 13892968583) (lf 16107061360) (lf 13892968583) (lf 13892968583)) (lf 100617462112403) (lf 118761685926086) (lf 3162443)) (node (lf 84628054252200188107210772) (lf 1116994424628740264) (lf 1876069) (lf 3219847)) (node (lf 352291) (lf 98531217785703672605851654) (lf 1974385) (lf 10469916700)) (node (lf 3288703019) (lf 1712209) (lf 3326211) (lf 131953610063926)))) (node (node (node (node (lf 2617319431) (lf 16107044931) (lf 2617319431) (lf 2617319431)) (lf 166029410254886) (lf 1728595) (lf 3178789)) (node (lf 3422773267) (lf 16443220149) (lf 119311374647496) (lf 3490139)) (node (lf 85837127663781805736280076) (lf 12685058205) (lf 127558852591782) (lf 105562780467216)) (node (lf 30239724216359) (lf 14027399367) (lf 1666395090623021106) (lf 12214255651))) (node (node (node (lf 5033385995) (lf 14362165334) (lf 5033385995) (lf 5033385995)) (lf 35737416572945) (lf 5973385299) (lf 3178801)) (node (lf 116560313360530) (lf 101167352135846) (lf 6241869853) (lf 3211625)) (node (lf 1318945) (lf 869298094524989600) (lf 136904835915977) (lf 11677319192)) (node (lf 8486285992611741450374) (lf 13691871370) (lf 1693419988130267224) (lf 16107044899))) (node (node (node (lf 13892722827) (lf 16108003440) (lf 13892722827) (lf 13892722827)) (lf 132503030833297) (lf 16443416725) (lf 3473729)) (node (lf 118209782145171) (lf 66524816023577) (lf 6241853473) (lf 3391859)) (node (lf 2214797329) (lf 1876173) (lf 1941613) (lf 10940022812)) (node (lf 15637749897) (lf 15906611405) (lf 7315628093) (lf 131953073193006))) (node (node (lf 927837190414745734) (lf 1482805) (lf 1777753) (lf 3457359)) (node (lf 17044376608779) (lf 1548459) (lf 958565) (lf 3441021)) (node (lf 1400995) (lf 113812943986823) (lf 1657386792527921200) (lf 95668115193886)) (node (lf 3288702989) (lf 5436465169) (lf 3514795) (lf 113262583201856)))) (node (node (node (node (lf 1122439) (lf 13825163342) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 63228026216531) (lf 3326245)) (node (lf 12013707411) (lf 31339772796967) (lf 50033349713947) (lf 3440993)) (node (lf 8117414157133615939724) (lf 1581121) (lf 62129454243913) (lf 9664413712)) (node (lf 56628540203047) (lf 15638077641) (lf 7852679253) (lf 13825064995))) (node (node (node (lf 1400971) (lf 827482) (lf 1400971) (lf 1400971)) (lf 91882494649641645356941328) (lf 7852466261) (lf 3309875)) (node (lf 30238650343447) (lf 1515577) (lf 14832795852) (lf 3391851)) (node (lf 2214846493) (lf 106115221553312) (lf 136904835670185) (lf 13825064984)) (node (lf 3288670247) (lf 6241755211) (lf 136905641238745) (lf 16643981347))) (node (node (node (lf 11745353873) (lf 16644874360) (lf 11745353873) (lf 11745353873)) (lf 7084346957107568115856) (lf 12617996333166656897094) (lf 3178821)) (node (lf 118209782145159) (lf 136901614297269) (lf 1585318752055656480) (lf 3252619)) (node (lf 106113677910173) (lf 47834058006599) (lf 7315742765) (lf 113260167282716)) (node (lf 58827026554891) (lf 1695823) (lf 208914457788476) (lf 12214362166))) (node (node (lf 10035389090458612408332) (lf 4094107701) (lf 8120901719) (lf 3277139)) (node (lf 10404098780955983101962) (lf 1400987) (lf 2007269) (lf 3383707)) (node (lf 10773348927599370633250) (lf 127007486173319) (lf 132507057856689) (lf 113260301500446)) (node (lf 15906218155) (lf 62127843418129) (lf 3522833) (lf 15369502784))))) (node (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 132505178595533) (lf 3490077)) (node (lf 14027071633) (lf 12685058227) (lf 5973385241) (lf 3424599)) (node (lf 10537361555) (lf 35738221912093) (lf 1612345848116297798) (lf 3539327)) (node (lf 1482921) (lf 5436416071) (lf 132506722107568) (lf 126454441230366))) (node (node (node (lf 13355901063) (lf 131955220676686) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 118211795902611) (lf 3326251)) (node (lf 12013756563) (lf 1396146674501828630) (lf 1810525) (lf 3309923)) (node (lf 1288081172622204954) (lf 1441187618913452064) (lf 66528037642281) (lf 131951059927056)) (node (lf 100616656707719) (lf 58829174317131) (lf 136905641074869) (lf 1335386))) (node (node (node (lf 112710479093899) (lf 933978) (lf 112710479093899) (lf 112710479093899)) (lf 97318524493969) (lf 16443416787) (lf 3522871)) (node (lf 47830836371475) (lf 66524816023607) (lf 6376087639) (lf 3375473)) (node (lf 2214846481) (lf 811075) (lf 59930565173291) (lf 15435874328)) (node (lf 7046897705) (lf 6241755149) (lf 136905573990584) (lf 113261375242286))) (node (node (node (lf 13892968587) (lf 16107044970) (lf 13892968587) (lf 13892968587)) (lf 63225610002451) (lf 119311441748119) (lf 3162439)) (node (lf 963870386419851398) (lf 136902151184553) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 105563922071696) (lf 56630151012359) (lf 131957302001868) (lf 126454307012636)) (node (lf 11745452171) (lf 1504253957890457670) (lf 3227907) (lf 15369420854)))) (node (node (node (node (lf 1335443) (lf 1876035) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 132505178546321) (lf 3473695)) (node (lf 1812127763) (lf 12416622741) (lf 103972048106303450790821912) (lf 3359067)) (node (lf 711654513434574986) (lf 12953559221) (lf 128108608413863) (lf 10939924496)) (node (lf 1876149) (lf 7047094345) (lf 1666395641519816786) (lf 136350046027806))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 62125695688721) (lf 14228807826) (lf 3457327)) (node (lf 99516339626131) (lf 101717107957911) (lf 6241869853) (lf 3457383)) (node (lf 10805829783) (lf 106115557171361) (lf 136905372803303) (lf 10603446296)) (node (lf 127005338427527) (lf 58829174300683) (lf 66528306077785) (lf 15436374118))) (node (node (node (lf 918828891648401546) (lf 868453) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849681) (lf 14564368533) (lf 3375425)) (node (lf 47832446984199) (lf 66524816023605) (lf 6376054815) (lf 3506545)) (node (lf 2214830097) (lf 1745097) (lf 1630362445917470762) (lf 16643981336)) (node (lf 12416589993) (lf 14832771277) (lf 7852630109) (lf 15369355310))) (node (node (node (lf 13892968607) (lf 136355548954736) (lf 13892968607) (lf 13892968607)) (lf 12148170899) (lf 118761685926038) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 1116998273120780456) (lf 827491) (lf 3375485)) (node (lf 417827) (lf 98531217821732469624815622) (lf 62129722695761) (lf 136349911810076)) (node (lf 4094009387) (lf 5436465229) (lf 3350935) (lf 12214747190)))) (node (node (node (node (lf 2617434119) (lf 933955) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 50033618231379) (lf 3195173)) (node (lf 5570256915) (lf 16443154581) (lf 136354006204616) (lf 3318163)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 127008761233574) (lf 9664225296)) (node (lf 56628003282983) (lf 14564270279) (lf 2007157) (lf 12215148598))) (node (node (node (lf 5033517067) (lf 131955757547606) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 6241820755) (lf 3244337)) (node (lf 1237015) (lf 101167352135830) (lf 761941) (lf 3309929)) (node (lf 18144022470681) (lf 106115490054320) (lf 136904835915945) (lf 12214255640)) (node (lf 8486322021408760414342) (lf 13826089098) (lf 1693419988130267192) (lf 16107462768))) (node (node (node (lf 10671497351) (lf 933989) (lf 10671497351) (lf 10671497351)) (lf 106114751733905) (lf 1761367) (lf 3506497)) (node (lf 100615985488007) (lf 66524279021593) (lf 6241787937) (lf 3424627)) (node (lf 4362346521) (lf 1876181) (lf 7584194667) (lf 100066027552796)) (node (lf 1400875) (lf 14832738445) (lf 208914994790492) (lf 11677876270))) (node (node (lf 927837191354318986) (lf 3825639475) (lf 5973401685) (lf 3490127)) (node (lf 50029859676187) (lf 1548443) (lf 1876195) (lf 3473789)) (node (lf 1466531) (lf 127008023060679) (lf 1657386792527724592) (lf 100066161770526)) (node (lf 7315267629) (lf 62127843434513) (lf 3547567) (lf 117660629778496)))) (node (node (node (node (lf 1237127) (lf 13825253454) (lf 1237127) (lf 1237127)) (lf 96768768688294) (lf 50033618214931) (lf 3162407)) (node (lf 14161191059) (lf 31339772796951) (lf 12765570287955625001034) (lf 3473761)) (node (lf 8117414155484147122316) (lf 35738222010417) (lf 62129454243881) (lf 9664503824)) (node (lf 56628003266567) (lf 15638143177) (lf 7852679221) (lf 13825761358))) (node (node (node (lf 1663115) (lf 1876058) (lf 1663115) (lf 1663115)) (lf 106114751783085) (lf 5973385237) (lf 3326259)) (node (lf 47830836387863) (lf 35737953558581) (lf 778331) (lf 3457387)) (node (lf 18144022437905) (lf 869298094524989600) (lf 8855486620552901755048) (lf 14362001432)) (node (lf 3825541159) (lf 6241787981) (lf 136905641107641) (lf 16644333688))) (node (node (node (lf 13892837521) (lf 15435907174) (lf 13892837521) (lf 13892837521)) (lf 8855234388183685070992) (lf 12617996333166656897046) (lf 3195205)) (node (lf 819742003734659206) (lf 106115288719529) (lf 1585318752055590944) (lf 3375481)) (node (lf 106113677910161) (lf 56630151028807) (lf 7584194637) (lf 117658213859356)) (node (lf 10994466657705893576714) (lf 44535523139655) (lf 3129438) (lf 113261912113206))) (node (node (lf 10035389090458612408328) (lf 3825639445) (lf 5973401625) (lf 3293523)) (node (lf 10404368996933625331722) (lf 103366039781530) (lf 1892455) (lf 3408255)) (node (lf 1384611) (lf 127008023044231) (lf 132506789224625) (lf 117658348077086)) (node (lf 12685025453) (lf 7583965257) (lf 3424537) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ce11782390f85 0x21cc388822d0e29 0xd041a3850690e7 0x5ac0b8850890eb) (w 0x21e61cd835890ef 0x18b243dc6fd0c11 0x1d1a43ec6ad0dca 0x1bf4327487f891a)) (q (w 0x21bc246874a9103 0x221601e80709107 0x219232cc5f70cb1 0x17d432b487f90fe) (w 0x1b8a443c6110656 0x16dc32988898dca 0x1bf4314488b8656 0x1a76372869c8c53))) (q (q (w 0x146c2da46e38dc6 0x223e43d8698911b 0x1bec2ef48918252 0x1bf436f48938bf2) (w 0x225e16a85b8912b 0x1bea44cc6fd0d31 0x227634c889b8dfa 0x2286270889f8bbe)) (q (w 0x228e43084050e45 0x22963c584050e19 0x1434453c5f30d5d 0x226e44d86de9153) (w 0x22b644688ab8bbe 0x1902457c6df0b6d 0x123439f4895912a 0x22ce0e685429163)))) (q (q (q (w 0x1bec45ac6fd0d8d 0x22e62fa86e6916f 0x17ea309c5f70c25 0x22ee36785fb8d46) (w 0xcaa45ec19d041d 0x12bc3b548bf845a 0x1c142ef48c1908a 0x231630885f51187)) (q (w 0xaea463c0bf0e81 0x1382464c50d0326 0x20b2465c40502aa 0x1e02466c4bf0982) (w 0x22c2467c4bf098a 0x16cc2bc48d188fa 0x1b1c19584e111a7 0x210246ac64f0d32))) (q (q (w 0x18e246bc82d06f2 0xb1c15246398dd6 0x161c1e8858291b3 0x8a4293857491b7) (w 0xe541cd84708453 0xe0c203835891bb 0x2f409448df872a 0x14bc2c148e18286)) (q (w 0x23960d6851291c7 0x1f0c3ed87ff0a5e 0x1a6a473c8071006 0x206a474c6f10de6) (w 0x1e8c00848eb80de 0x1f0403787de91db 0x17e62fc86ee91df 0x195c478c6a30d41))))) (q (q (q (q (w 0x23ce36686748caf 0x19da47ac2590679 0x17c432146778d46 0x17e62fc86088be3) (w 0x182637886f30ca1 0x1bf434746438652 0x1a3e3d380108ca3 0x1bba3d3c1070212)) (q (w 0x1e6c00846518ca2 0xd2c2f7866491ef 0xde41f548f98c3a 0x1c0638085de91f7) (w 0x23f634780651039 0x84c47fc5f30c5d 0x12fc41f49018caa 0x190637e86409207))) (q (q (w 0x193a45cc8b90b71 0x1a1a320c2a90c82 0x241e30689058dca 0x1bf4341490988c2) (w 0x1832485c6df0d07 0x17dc368490d8be2 0x1e5c00846d18af2 0x18bc36687028f2f)) (q (w 0x243e109862f8bbe 0x84c2fbc5f70c65 0x22e645c86889223 0xcea339c9050ce5) (w 0xb1c41d4913847e 0xaea48ac7f70fc2 0x11f43f84917835a 0x1a0c34c49198fc2)))) (q (q (q (w 0x247637986f09237 0x6422fac5f50c21 0x1e8c3e4830f048a 0x642308c1ff1062) (w 0xd2a3d1c8310f46 0x17bc30e491f8cba 0x9fc33285ef82fa 0x195c194427f8696)) (q (w 0x248603288f68c3b 0x248e0b981770575 0x2496086810b0d1d 0x42493c9210fe9) (w 0xcda494c10d0216 0x1bf4338492b849a 0x1a42497c699125b 0x24ce34289318de6))) (q (q (w 0x23cc30749358942 0x20dc2978832926f 0x1e3420e87809273 0xfac01f80709277) (w 0x24264848128927b 0x24fe431841d1081 0x177c19488810df5 0x20124a0c30b1103)) (q (w 0x1da24a1c7f9083a 0x221c09449458616 0x1e4e3c98010928f 0x42491c9230021) (w 0x13943c4479f8f3e 0x161a4a5c78d1293 0x109c23748df91be 0x6d60b981b4929b)))))) (q (q (q (q (q (w 0x16142c1839d0a81 0x1c163518704929f 0x17124a8c8c50251 0xada4a9c4f909fa) (w 0xe7c2c3495584e2 0x17cc36549578736 0xd3c1a9841292b3 0x1aee37e86ba92b7)) (q (w 0xbae177818705d5 0xbbe0c2818b05d9 0xcaa4aec22b0655 0x1b5a480c22b1202) (w 0x1bf436946d78dca 0x160c1e8856a8da7 0x1bf60c481d30b0e 0xc9a4afc1cf04b9))) (q (q (w 0x2102304c5db0c12 0x16ea4b0c7e3033a 0x13ec2b549638dbe 0x1b8648e86e092cb) (w 0x17824b3c1570e7d 0xc30a89698dd6 0x76c0ee896b82fa 0x249402b871c92db)) (q (w 0x25c62cc878e92df 0x1b7a36ac6f30da9 0xc042ec46d38da6 0x21ac163880092e7) (w 0x25de162873e92eb 0x17862f185e10005 0x164a2f1c91d0d91 0x22542dd46c98b32)))) (q (q (q (w 0xb1c3a748958552 0x130c40e4979858a 0xb2c397497b897e 0x25fe204835892fb) (w 0x176a4c0c19d0429 0x67428649838b32 0x261e25d85d6930b 0xcaa322c5f30c89)) (q (w 0x1b8c2dd4989858e 0x258e28d89629317 0x2636202822f0af1 0x1952338c8b50ce1) (w 0x15e22f9c6cb0be6 0xb2c39f46cb880a 0x263e1638778916b 0x1aba35fc6cd0d7d))) (q (q (w 0x191628682a50c8a 0xcda357c6f30d79 0x12fc47e46bd85be 0x26464bd83dd00d6) (w 0x21024c9c5550b01 0x12fc4214995897e 0x19ee375867a932f 0x19b24ccc5190a0d)) (q (w 0x8ac393466d8dd6 0x82c116899b8faa 0x266e439899a933b 0x201a4cfc5570bb9) (w 0xe5c1c149a18596 0x2696239846f1347 0x1ab24d3c5570aed 0x21f428646ad8dca))))) (q (q (q (q (w 0x6d40e582b690fb 0x26ae25f87f89353 0x249e3fa806b124d 0x16042c281d10a81) (w 0x26be1bd8472935b 0xbc24d8c2630575 0xa442d549b3830a 0x16e24dac5c30b96)) (q (w 0x24a24dbc5990906 0x1394400479b8f36 0x14642e549298ffe 0x74c29f49b9857a) (w 0x172a4ddc5c30b8e 0x1afc2a849bd83a2 0x18ce36886328aa3 0xaea368c1cb0369))) (q (q (w 0x4cc05389a99352 0x1ccc00849bf81a2 0xcf4146833a8e67 0x61c0c5825f1383) (w 0xc4b4865c9387 0x5fc008465d8696 0x25a60e782ec82ff 0x26d24e2c33b0672)) (q (w 0x5f24e3c5c309fa 0x29407248f991f2 0x272e1cb83809393 0x138230ec61d09b9) (w 0x1a8c36749cd880a 0x170c0e985c68d9f 0x2746379860a939f 0x226e2ef889b0b71)))) (q (q (q (w 0x227c26e49d38b32 0x275e49886fe93ab 0x12b44ecc5df093e 0xb5c07749db897e) (w 0xeb432e42d78056 0x243409449dd874a 0xc2c193490d854e 0x15ae1ea856a93bf)) (q (w 0x15324f0c2590b05 0x14bc2c349e38aae 0x1a464e8869093cb 0x105e20f84170cb9) (w 0x16ec11085190b0d 0x128a4e8c2d50656 0x13824f3c3ab01ee 0x74016488f911e))) (q (q (w 0xde4239401d8112 0x27a625684a2805b 0x19ba4f5c0211279 0xc1d985ed0c9a) (w 0x1a8636786a08cdf 0x1b3e28e83ff0ae5 0x1a1e343869d09b9 0x15ca34ec88f0249)) (q (w 0x14cc289488f87e6 0xfc427049ed8352 0x2316462812493df 0x1a224f8c2570679) (w 0x177a382c5df0e0a 0x12ec4ea49f38dfe 0x27de25689d493eb 0x1bfa4fcc48d0e69))))))) (q (q (q (q (q (q (w 0x1bc62ef86f10de6 0x19941a546f38bae 0x1bec44c84da8ccb 0x1bfe23f87348df7) (w 0x1dd2344c6a30d11 0x196c32348998266 0x177c15387070c8f 0x11b4013846e93f7)) (q (w 0x27fe1f683ea93fb 0xfaa500c15713a9 0x74c19e4a038046 0x1c0e38185de940b) (w 0xe0c23646cd8d9a 0x11d42364a0793fa 0xfac50183849413 0xadc01281b49417))) (q (q (w 0x3340924a0d856a 0x22de45b85de941f 0xada508c51b0a0d 0x72c2e54a13814a) (w 0x144a50ac5370a26 0x19841a54a178352 0x15cc2f185d68cc3 0x144c01483809433)) (q (w 0xdf428b4a1b8a22 0x14444598516943b 0x287e29785c29167 0x14fa510c2e10571) (w 0x125c2374a23839a 0x198e331834a944b 0x14b2513c4cb0bbd 0x706283850d0382)))) (q (q (q (w 0x137a37dc6fb0bbd 0x1a52514c3e3125e 0x227426f46958d46 0x137a44ec4ad144e) (w 0x1b3433a4a27913e 0x177c4eb84a08ceb 0x275e1b183e08d9b 0x1602515c37908d9)) (q (w 0xd6c1f24a2d8a5e 0x28c617085c6945f 0x6e20d9c1730365 0x13f42d441b982e6) (w 0x16ae27e85aa8b53 0x9ca275c17909d5 0x5d40f4427382ee 0x6de0b981b683d3))) (q (q (w 0x150a29fc4f90a7d 0x13ec2b3454389f2 0x15a627d85688acf 0x266a2a0c4f90a81) (w 0x2644467499b863a 0x14a627885289323 0xeca1b7c34106dd 0x5b40f043b38686)) (q (w 0x14ae278852a83c3 0x1692296c4f10a59 0x5bc13445a589ea 0x158e279856284d3) (w 0x77a212c3450849 0x5ac0d041df82da 0xdb61a0836c8343 0x139a1b5c34106d5))))) (q (q (q (q (w 0x5c427444e782e2 0x238626288e089d3 0x20ea4f4c4bf13d1 0xd0c33748b5916a) (w 0x25b60b6896c8cdf 0x27da4eec34313b9 0xd1420b4a33897e 0x1a76262869c882f)) (q (w 0xa44ec4c51139 0x17b400145eb8bd6 0x17962f280028bdb 0xa2f3c5e70005) (w 0x18540be40038bd2 0x185630b817c8bd3 0x5f230bc61902f9 0x197c1a5417d8c36))) (q (q (w 0x177e38385de8697 0x181a2ffc6e50bfd 0x196c2fe46078d46 0x180632d86008bfb) (w 0x187a30cc6eb0ccd 0x1bac310461b8dd6 0x179637685e48c3f 0xd2a30ac6ed0c29)) (q (w 0x1b742f3434b8dda 0x185e36e86168bcf 0xa310c6dd0cc1 0x1a5c30240038d8a) (w 0x196e34b867e8c0b 0x198a2f5c6970bd5 0x1934313465f8d2e 0x18fe326863e8c4f)))) (q (q (q (w 0x422f6c64d0bd9 0x60c008417382e6 0x5e60bc80108307 0x420b4c1690021) (w 0x5dc008417582ea 0x6060c0801082ef 0x42326c7ab0021 0x1ebc00846618ee6)) (q (w 0x199e3dd80108cc7 0x4233fc7b70021 0x1efc00846978eaa 0x1b163d980108d47) (w 0x642008c70f0021 0x340c840098012 0x3e0078190801b 0x13a20c8c34709cd))) (q (q (w 0x13bc0c844e7868e 0x139e27784e68323 0x283a274c4f709d5 0x23cc1f344eb899e) (w 0x275a372c7030dbb 0x240bb46eb8756 0x24c44f946ed801a 0x1c3e1d589d88e0f)) (q (w 0x23e23aac3d50b09 0x148c47c4773871a 0x7c07247ab8a42 0x1ece449864e8f5f) (w 0x117a3dbc8b70aed 0x46a3ddc5b91216 0x13aa3dfc313020a 0x24dc093490b81ee)))))) (q (q (q (q (q (w 0xfc1da493787ce 0x25924ecc3eb13af 0x283e2c085870406 0x1f544f186bf0e05) (w 0x31c2f64a358fa6 0x17ba51bc1290196 0xd7432e4a398612 0xc6c19d4a3b86ca)) (q (w 0x22de45b8572947b 0xf8a51fc7b30655 0xf40f446758cea 0x3c00487929483) (w 0x155c3db4793801a 0x290e0e482b48f6f 0x2772522c37f08e5 0x19442504a478846))) (q (q (w 0x292637885da8ca3 0xc9a3ddc0c30f75 0x155c3e94a4b8f66 0x163c2a285d6949b) (w 0x176a2a2c91d093e 0x166425a830b0c86 0x293e05b84708c87 0x5ca528c0c308bd)) (q (w 0xb2c3dd4a538042 0x29561ae89dc8f77 0x197c3614a5786ca 0x14a252cc1f90ac6) (w 0x281252dc6150d6a 0x157c47c4a0583a2 0x7fc12f4a5d8ac2 0x164252fc33d0672)))) (q (q (q (w 0xc4419d4a6184c6 0x155c2b94a6384a6 0x299e2978a1a94cb 0x171a534c41508dd) (w 0x17cc2bc4a6b8b2e 0xb842e545f38656 0x3dc25a84a094db 0x1e4e3e7879294df)) (q (w 0x117424f83df09b5 0x230c482893111e2 0x1bea538c70113e6 0x71c29446fb87e6) (w 0x29c620e8a7094e7 0xc9a53ac2550f25 0x155c2eb4a7782ae 0x11b4052842e94f3))) (q (q (w 0x1b042b14a7b88e2 0x29f64fc87d88d83 0x5f24c9c5191325 0x176c13e81c70aba) (w 0x274c32f85b50bae 0x1f4c387841b0b32 0x29f426d83f107de 0x27cc4788889123a)) (q (w 0x1f143e688c30e02 0xcea53ec7d90f22 0x12b453e4a7f84b6 0x2a0612d858694fb) (w 0xf8253eca7d0fad 0x16e2541c3bf077a 0x9a2539c5b514e6 0x58419d4a85853e))))) (q (q (q (q (w 0x163c04c8424950f 0xc640064a898b22 0x58412d833c9517 0x291606e8a44951b) (w 0x1532547c35b08e1 0xcfa548c3c5077a 0x17bc35c433f84b6 0x29f653e87ca9527)) (q (w 0x144a54ac59914f1 0x11c254bc5170732 0xa1c1394a9986fe 0x2a76327832a9537) (w 0x118a053c0a7056d 0x15542c44a9f8196 0x2a8e1b1845c9543 0x15ca552c5b10bb5))) (q (q (w 0xddc53d4aa78abe 0x14c45074377869e 0x2dc5344aa9869a 0x2ab617083369557) (w 0x144c28880290365 0x2ac623a85c6955f 0x1042517ca2f08e1 0x160c2c081cf14ea)) (q (w 0x2ace29c835894eb 0x1246249849106b1 0x2a6255ac5350a21 0xe5c50d4a9981ba) (w 0xf3c43c4ab78a22 0x14e44da48798896 0x16ac2e34ab9869e 0x2af635b852a9577)))) (q (q (q (w 0x175a313c62703bd 0x189c33284b70b3a 0x1b3c2a7857703da 0xfcc2ab83af074e) (w 0x1f143e687d5146a 0x224c37786c709ca 0xe9e3e989f30d5e 0x2afe1a7839d1369)) (q (w 0x17a4560c61f03bd 0x1c0436b858e9587 0x2b1e28c8510958b 0x354564c2710575) (w 0x2b3628c850a9597 0x2312567c2950b55 0x61c2d54ad181e2 0x162c50c4ad38a7e))) (q (q (w 0x1f5451a83f30aae 0x1f2c256870f0756 0x19722c5c7d30fae 0xd9c1af80330ab6) (w 0x139428385530a9a 0x27a42c5852f0fa2 0x108c34a86ad0d5e 0x230c38089f30836)) (q (w 0x1e443e287cd0e1e 0x1f4c1d587d714fa 0xd7e28c87cb095a 0x15542ab8a750fa9) (w 0xd4c2cb85a70bae 0x26d42e185cb069e 0xf743e788930dde 0x1f2c25687d314fa)))))))) (q (q (q (q (q (q (q (w 0x106c523458b86be 0x1c442068a808f23 0x28cc0ab81550f86 0x1f2429784910e6a) (w 0x1f3c37d8a710faa 0x162c23a87d714fa 0x161a3e6c7cb095a 0x107455147cf87da)) (q (w 0x1c4412d8588946b 0x55c0aa83ed0f86 0x12b41d38a3309b6 0x11d439a88930d32) (w 0x15342aa835f0b16 0x1f5c4f986af09ca 0x1f4c1d587cd0fa2 0x1c1451a435f8f96))) (q (q (w 0x162e1f68584874f 0x1c162b282550b11 0x4923e6c39b1551 0xd4c24a4a35817a) (w 0xfcc5324a47869a 0x29c620a8a0694cb 0x226253ac311066d 0x128405b812301e2)) (q (w 0x4d4344869508be 0x22661bc85108247 0x5543ba805f0e21 0xe5c50547118286) (w 0x1c444ea477587d6 0x29f61af87c70e6a 0x48c4ea4aa388ea 0x1cd2091c41d1186)))) (q (q (q (w 0x139428347118e22 0x1f461ad87d10e6b 0x11b2554c3eb11f6 0x276c20a8a2b0fa2) (w 0x1f1c3e98aa90746 0x1c04356851906be 0x169c2e347d18fae 0xdec00f84708fa7)) (q (w 0x160452687d49553 0x224c37785d70aaa 0x1f463e885c30b2e 0x224c34c871109bd) (w 0x1f1c55187d107da 0x19b41d9435f86be 0x14bc0da43b3923e 0x1bfc091466d8a76))) (q (q (w 0x48e1af87c90fae 0x1f2a1afc47f14a1 0x1a842bb41238246 0x167c13285908dff) (w 0x117400c836c8e23 0xdc453d436d88be 0x1b8c26e47c7869e 0x1f4620a84728dc7)) (q (w 0x19a23eac9f914f9 0x8dc2f749f98696 0x6642844a4d8466 0x1f543ec45238a46) (w 0x33409441238246 0x294601081b28fab 0xcdc28c82210ae9 0xb8419c4a7d8b8a))))) (q (q (q (q (w 0x197c36c85a49547 0x2b5628c85148db3 0x175c141843d0db1 0xf2c2c046d98bba) (w 0x101c29788fb15af 0x25fe203897e95b3 0x23ea56dc1cf0b0d 0xdc44ec49d793ae)) (q (w 0x2b5e56b8a0e86e3 0x16ea56ec15d0675 0x18ec13448ab9156 0x15cc35084e095bf) (w 0x48c25687ca95c3 0x2b8e29788988247 0x2872572c38f0a0d 0x110c2174a1d8362))) (q (q (w 0x11c40528a2a95cf 0x2840164ae986f2 0xe7c4594aeb8152 0x1b7c2da4aed8a22) (w 0x2ad61b98ab495df 0xfaa578c1c90365 0x15c41954af38796 0x222432784e10b76)) (q (w 0x230c380889311e2 0x2bde350857895eb 0x117a57cc405139a 0x107422e4afb883a) (w 0x2bfe068813295fb 0x118a4b1c89312c5 0x1992499c49f1266 0x1442580c2690c7e)))) (q (q (q (w 0xb9c2e54b038a5e 0x2c1e22685aa960b 0x1bfc4e64b098b8a 0xa542e246ff880a) (w 0x168c2d08a5c9617 0x2c3622184968b47 0x5ca587c2f30569 0x11c2588c025014a)) (q (w 0x123439b4b1386f6 0x10fc13f4b158fe2 0x44c0e181f50786 0x12ec30e4113822a) (w 0xb543f841158616 0x9fe4968a2e83eb 0x29721e1c14b0e6d 0x275221fc5250a4e))) (q (q (w 0xc14193461d891a 0xa042ed42cf859e 0x17a252ec305064e 0x17aa58bc223044e) (w 0x5f258cc0f901f6 0x1e5a58dc223044e 0x2c763f3800f001a 0x1c4a58fc5990b1d)) (q (w 0x86c5784b2187ea 0x2458e4af18042 0x138e2718ac6963b 0x24d2563c0bf0e6d) (w 0x242249acafd083a 0x4d419d4909817e 0x2c960d285129647 0x1e5a593c5550b15)))))) (q (q (q (q (q (w 0xf8a594c10d0216 0x1f9c58e4b2b925e 0x28f61288a3c8fcf 0xce258ec1070235) (w 0xc643f34b2d8632 0x2bc58e4b2f8636 0x7541d0801c963b 0x7340db401d8112)) (q (w 0x7562d785d68113 0x87a1d0c15f0679 0x2c07245af834a 0x23bc02e8b209663) (w 0x81402747c18f82 0x49a590c1190236 0x1d42599c0f70996 0x64c1094b35829e))) (q (q (w 0x26d456989ba966f 0x2b4e20483ea936b 0x9ca59bc5f7166d 0x2c442384b398516) (w 0x64c44a4b1188da 0x225628885170a32 0x2cee051801f02ed 0x84a59ec5f70421)) (q (w 0x190419546338c66 0x2cfe57384708c83 0x5da5a0c37b135e 0x7bc4b54b438146) (w 0x2d1e19b89aa968b 0x19025a4c1ad0571 0x1bc4bd4641858a 0x34c3474b4b919e)))) (q (q (q (w 0x7340d94b4d81b2 0x4ca5a7c5110a2e 0x1944c88b4d0216 0x12fc466897b119e) (w 0x2d4e069813296a3 0x1cca5aac4050e35 0x145a5abc73f01a6 0xde45a74b5986f2)) (q (w 0x2d760ce866296b7 0x65e0cf819712d5 0xdaa5afc95310b9 0x1f8a4fcc34113f2) (w 0x1b542c94b61897e 0x2d962fb820e96c7 0x1d025b3c4bf0e39 0x12fc3e54b69897e))) (q (q (w 0x13e444c884c96d7 0x13a45a74b6d89ee 0x2dae5a58b6a96df 0x211a5b8c4bf1089) (w 0x12fc4244b73897e 0xd1c277896a96eb 0x2dde1298a7492d7 0x11c25bcc4e916b5)) (q (w 0xba25bdc39f0732 0x171c4e7828d065e 0x11bc01189a296fb 0x11d454749a388e6) (w 0x840118516951f 0x2e062cc85b696ff 0x21f60ce887d1301 0xdc61a688dd06e1))))) (q (q (q (q (w 0x84c110822b168d 0x191435882bd0bee 0x11cc0ce835b0a1a 0xbcc13880ab16c2) (w 0x2dac5a8812f04c6 0x233c4bd805f16ce 0x14ec2cc8b748c8b 0xc442aa800f0bb2)) (q (w 0x26ac2c38585061e 0x884117822b16e2 0x17dc48e83010426 0x75c35886ab05fe) (w 0xd6c1f4887d0a1a 0x2d9c4818b51025a 0x2dcc467897b00be 0x1aae5b5819d0c8a))) (q (q (w 0x2dc42038af30b09 0x1ac65b58221045e 0xaf41b580c10551 0x247c2e2861916d2) (w 0xd0428c838b16ea 0x13d42cb85990b3a 0x1ab42c7850d0a12 0x18ac31686d50be2)) (q (w 0xd641dc86b10426 0x11cc23884150886 0x26a45b0819d0d56 0xdc45b984e50c8a) (w 0x2dac5b38995132e 0x4bc22b8b4b1206 0x1ac02f83dd16a2 0x18ae4c888cf12f6)))) (q (q (q (w 0xde4316c4e90a2d 0x18ae4bd862b0c8b 0xde45a5829b16dd 0x1aae467897b00d6) (w 0x26ac1708371092d 0x2d8415b82bd1202 0x2ba422180ab0d56 0x5cc0c98135005a)) (q (w 0x4bc03580650c56 0x17c5b38b6b16a2 0x26a21b8c8cf12f6 0xdc40dc86ab84e2) (w 0x19431581731696 0x2d44467812f00d6 0x344476437192f6 0x14598462b81ae))) (q (q (w 0x21f624188968d63 0xae415a80d71685 0x1b8637085d8912f 0x144a1b8c3711199) (w 0x64c4d848cd8a5e 0x2376104800c919f 0xe12480c5570bb1 0x13942c84903872e)) (q (w 0x260629c858092f7 0x15e24c8c36307c9 0x18bc10a499587ee 0x265e1f98ae08c5f) (w 0x1fe2487c19d121d 0x2cac27049ab9466 0x33422f49b187e6 0x2bce0a3871495c3))))))) (q (q (q (q (q (q (w 0x25bc0994b2b8ef2 0x1d0446581430f02 0x136c27084ad026a 0x12ec26e496f87e6) (w 0x2d1e1f983e29663 0x18925a5c22d0fe9 0x199a5a8c1df0bd6 0x2d8642c800d0012)) (q (w 0x2d9e122823f0011 0x2da6122823f0dd9 0x240ba8173043d 0xec5294b6b801a) (w 0x9fc34c4a53843e 0x2dbe13982fe84ff 0x19825b5c00f16d5 0x3c3c28009001a))) (q (q (w 0x1b842db4b718f0a 0x2dce00788f68dc3 0x1ff40f181e70012 0x240068b7296eb) (w 0xab417f4b738ffa 0x2e1603488f69707 0x160c2c383d112c9 0x2e2617a821e970f)) (q (w 0x16e25c2c0631709 0x2a5c1c04b8b8dc6 0x1ffc1b187f6971b 0x73c0e5821e971f) (w 0x2e4e1ad85169723 0x2e561fa8405104d 0x1cb2522ca451345 0x1d025cbc76f091a)))) (q (q (q (w 0x15025ccc849091a 0x24b41f14b7b96f6 0x2e761d583e09737 0x2d4a5cfc3ab07c5) (w 0x42c5a94ba18202 0x174031801096a7 0x1b743494ba380d2 0x248a349c49f06b6)) (q (w 0x6ac15d46dd81b6 0xb941738008974b 0x2ba42e08898974f 0x14402b89229753) (w 0x2cfc5224bab81b6 0x434491806b0046 0x2eb617c82ba948b 0x8c59fcb3f08e5))) (q (q (w 0xd4c2178a24975f 0x12ec3b04a25869a 0x16644144bb1895a 0x2ed62cc87289767) (w 0x1f7a5dbc28505fd 0x28c5b74bb986c6 0x1a1c57d4bbb85fe 0x2ef627287e88d0f)) (q (w 0x105a5dfc30f0671 0xbfa1d2c3ad074a 0x914007830f04de 0x13a20bc219047e) (w 0x45c08d83d787ae 0xd4427c8a1a8237 0xcf25e1c4f71783 0x155c3c44bc585ce))))) (q (q (q (q (w 0x2f262748512978f 0x2f2e124824316e1 0x17142e3839f1445 0xd3c51185ca979b) (w 0x288e5e685ab089a 0x70c13e83bf0ee5 0x17642eb857303e6 0x123439747738aea)) (q (w 0x2f461a98410979f 0x19825e9c2170569 0x137a5eac05500b6 0x146c2ba4bd787e6) (w 0x117433983e097b3 0x9dc0488a848ce7 0x2a160b1833a84ef 0x19d626483ab0ce9))) (q (q (w 0x58a5edc1570e5d 0xeac3c04bdd8816 0x2f864a5878697bf 0xd625f1c3ab0945) (w 0x2f742c2440f881e 0x29ec003838297bb 0x155c45b4be5885e 0x74c1cf8542916f)) (q (w 0x12b43c04be78b82 0x1d440a5872e97d3 0x2fb629b851297d7 0xe061c080070855) (w 0x29d2215c4830f75 0xf244ec47bb85c2 0xad21e4ca0b070a 0xb1451f4bef85c2)))) (q (q (q (w 0x22a43814bf182ae 0x11fc3a748a989ca 0x22c441d4bf388fa 0x11fc40d48b197e6) (w 0x6ac0704bf38e7a 0x2fde23f874897eb 0x5ca5fcc47f0e99 0xf410f4bfb801a)) (q (w 0x2ffe23e877e97fb 0x300618d831916e1 0x300e12c825316e1 0x301617382e516e1) (w 0x2e1a603c0c30e5d 0x4dc51a4c098a76 0x3400786c4946b 0xb9c1728851174e))) (q (q (w 0x11b41cc85ca974f 0x255606889549817 0x303623a85cb1161 0xd5c27c84950b85) (w 0x1c32607c35109fa 0x1f9a608c14902b2 0x1f7a609c25904a6 0x1f9a60ac7ed07e6)) (q (w 0x1f8260bc25104ae 0x13ec2b54ac7958e 0x18ae06d862a8ad7 0x2f52595cc111655) (w 0x5743df4bd580be 0x1c1620687048f7f 0x1bb258ec3151639 0x10244c046ed801e)))))) (q (q (q (q (q (w 0x26062678ae08813 0x2e92570c4c715f5 0x13244f34afb81ba 0x1bae26486ea93cf) (w 0xdda537c4cb14dd 0xd4455c4ba58926 0x30661b881229573 0x230a3eac4cf0fa9)) (q (w 0x130c4cb4c1b898a 0x25ae0b8896a932f 0xeca605c4931815 0x13241d343b38686) (w 0x2d460b68b50874f 0x4525e6c9531799 0x614604411582a2 0x24ce26389329813))) (q (q (w 0x168a21fc4f1087d 0x5ac0cb45a389e6 0x1eae27887aa832f 0x19ca484c4cf1211) (w 0x133c51b4673899a 0x28de26886e4899f 0x1e24b7c4c312dd 0x39a03bc077000a)) (q (w 0xd7a03cc0e3000e 0x131c57e40e38982 0xd7e24987c681cf 0x2f5a57ec4c3168d) (w 0x130c4d84b478986 0x1bee26186fa9363 0x24d2387c4c90e1d 0xfd41f244c7898e)))) (q (q (q (w 0x13062608363126b 0x22e607385991171 0xc6405781010235 0x1394284411b8016) (w 0x3076177833697af 0x307e014850f0111 0x308638583f50eb9 0x2592611c2db066d)) (q (w 0x1aa42734c25869a 0x1aa628c8b8689cf 0x1e4a613c287056d 0x160a614c2df05b6) (w 0x145a615c4f909f6 0xe0c2384c2d87d2 0x30c600f82b8985f 0x2bfa612cc250a81))) (q (q (w 0x6b45e64c338202 0x30de0a58758986b 0x150e2898a970a85 0x2bfa54bcb3b0569) (w 0x14aa053c0d1014e 0x30a419c452b9526 0x30e60e48b0e9853 0x1712596c15d1659)) (q (w 0x6ac0b94c3b8a5e 0x2ec42634c3d912e 0x1b40338660898f 0x31060aa872e987f) (w 0x310e2e2828b056d 0x21c2622cc010671 0x21aa623c8630a36 0x198a624c85f0a36))))) (q (q (q (q (w 0x8fc5b3800d001e 0x3c3514b67848a 0x312e42e8009001a 0x73c11f82db05c2) (w 0x2e365c68516989b 0x129237fc5570dfd 0x166441c4c4f8756 0x314e1d5855298a3)) (q (w 0x43a371c6e30b75 0xc3c5b54c558142 0x94c3dd4c578622 0x17142268ace98b3) (w 0x96429d8aad14da 0x31765848a6c98b7 0x163a35ec2590d79 0x166442c4c5f883a))) (q (q (w 0x16645b04c6190ba 0x24006800f0d46 0x22ec03f4c6198c2 0x3400781789177) (w 0x150a631c4f70012 0x9ac3764c65835a 0x31a6007817298cf 0x8fc53a4c6b801a)) (q (w 0x31be22385aa98db 0x2122638c59910d9 0x211a639c76f096a 0xcda63ac76d096a) (w 0x7bc5614c77842e 0x31ee0b6803718f3 0xc3630b864b0619 0xcda325c5990fe1)))) (q (q (q (w 0x16da63ec2e7048a 0x3cc2f64c7f8a36 0x2ec2f640f381ea 0x267c2f189a681eb) (w 0xc5413582fe8bc7 0x94412b8c669903 0x2f1e5e3878a9907 0xc4c642c10705fd)) (q (w 0x69c63382b6990f 0x29343324c89804a 0x323601d86609917 0x16aa618c0211861) (w 0x4246404c8f84d6 0x32465878aac9903 0xada649c1cd03a2 0x325613882ff0142))) (q (q (w 0x2e1a646c01f1919 0x35415b4c25984a 0x32660d682b4992f 0xadc15c81a918cd) (w 0x327637889829937 0x327e4a5851b0a11 0x23a626e88e91305 0x1df2650c2450b5d)) (q (w 0x2c1c2e54ca386c6 0x14dc653c5c5194b 0x3645ab4ca985ce 0x35c3994b5788ae) (w 0x3c3994cab81a2 0x1d140048745001a 0x3400486c4995b 0x5d2657c851001e))))))))) (q (q (q (q (q (q (q (q (w 0x1e7a658c00f0012 0x2084007800d0012 0x208c0ce87de9967 0x32de2978aae996b) (w 0x2daa65cc4e51081 0x2f439f4cbb9856 0x18743a64cbd819a 0x12bc347461d86e2)) (q (w 0x53c0084cbf8d2e 0x3400780090d2e 0x53c0a587089983 0x2b1e65e8ac69987) (w 0x67465ec0bd0e8d 0x1fac5cf87de998b 0x331e1b88a26973f 0x136a664c00d0021))) (q (q (w 0x243314ccb891a 0x3336426800d001e 0x2ada5b0c00f16c1 0x2d942ef4ccf88d2) (w 0x1fc40ce886496cb 0x334e205858699a3 0x24da66ac891168d 0x334154493789a2)) (q (w 0x33660af833a99af 0xc9a66dc22d0651 0x2c1266ec2c50282 0x165c5584cdf8a6e) (w 0x13f427c85c29563 0xf401c88dc99c3 0x2674439880291bb 0x1d1c0a08786933b)))) (q (q (q (w 0x28fe1638a3e99c7 0x30f2672c24b0675 0xcea673c06312aa 0x62c4d94ce984a2) (w 0x33ae25b865e9367 0x2a9a51cc3051471 0x12dc3324aa787f2 0x12244f74ced8972)) (q (w 0x33ae25c8cea93df 0x136a677cac70efd 0x31442db41d583aa 0x33ce458889a99e3) (w 0x15d267ac10711d9 0x153a67bc5b70ba2 0x12b426f4cf98d7e 0x33f65bf8b8c99f7))) (q (q (w 0xdbe2f6866b06dd 0xc4c4cf84bb0ebd 0x22c44ea466b8602 0x340608588ec99ff) (w 0x1b025f6c1a517d9 0x7f45c346c18c2e 0x90c3d14d0391c6 0x5245254d058492)) (q (w 0x1b6c2d244c5898a 0x1b6e11c89948b4b 0x2cb267dc40519f5 0x3242f04b2d85ca) (w 0x34261258a869a0f 0x342e14382851255 0x343638d81550e7d 0x279a645c3f91915))))) (q (q (q (q (w 0x8404449e78d22 0x33ce1b88cf28113 0x14b2687c4050aed 0x3446284850d0716) (w 0x16144ab83d506b1 0x7600e858887ab 0x15d22c4c25b19a5 0x3146834cd38aae)) (q (w 0x344e24484da9a0f 0x176a68ac2e50671 0x336438d4d17895a 0x346e11082129a33) (w 0x1f821eac44b07a9 0x123a68ec7f712ee 0x2aca1a5c34b0d1a 0x123e2c285870aca))) (q (q (w 0x103e247840d081d 0x2cea346cceb0d6d 0x6b45a482b517fa 0x2f341458a229567) (w 0x347e27285949677 0x154a50bc1d3142d 0x348627289f30d5e 0x17bc691c6b91a21)) (q (w 0x349e2cc876c9a4b 0x1f8a694c41d0d91 0x12b44244d2b9466 0xc5418b87e69a5b) (w 0x34c644884e09a5f 0xeca699ca330f01 0x180c07f43b3806a 0x14ec3f64d358bce)))) (q (q (q (w 0xd142314d378fce 0x8d41954d398682 0x1d7269dc2c3046b 0x7fc4714d3d8616) (w 0xfcc3934d3f840e 0x14525cacb950e32 0x11446474d418a6e 0x35161fa881c9a87)) (q (w 0x351e26e84e1095a 0x1714225839f0929 0x12b45244d498b8e 0x25e40fa87369493) (w 0x25e44d0873883eb 0x26863d28d3492f3 0x301e22b8ac7180d 0x30ec2e5844d191d))) (q (q (w 0x8b44404d358a5e 0x32c60068cb09a97 0x353634a84590941 0x353e2ef86131665) (w 0x35344624d518ede 0x117a6a6c9d51186 0x275446286890932 0xfe432e4d539186)) (q (w 0x6741b188a89aab 0x2d8642c8b609aaf 0x8ac39582c70e25 0xad26acc329064e) (w 0x2bdc5a34d5b82e6 0x12b438e4af787e6 0x357e1e784109abb 0x21126b0c30b0ed5)))))) (q (q (q (q (q (w 0x22726b1c76b01ee 0x279c5994d6587ea 0x2cdc15c49e7895e 0x359e1698a38966f) (w 0x2cda6b4c30b1939 0x2cde4a885df016e 0x16d216cc64905b1 0x160a324c4f509e2)) (q (w 0xaf415c4d6b8392 0x35b6109832b0326 0x1e3c3bb82c71495 0x35be29785ca9497) (w 0x35c641680cd0fc5 0x29626b9c0f90cb9 0x29662eb85db0782 0x353451380f91aa9))) (q (q (w 0x128a6aac47708f6 0x27cc51389310776 0x319c5064d758956 0x33d60848cf49aef) (w 0x358619388bf1ac1 0x33226bcca3919d9 0x356a664c009001e 0xeec1d94d5b82ee)) (q (w 0x35ee1168a3e8767 0x171a6bec2810bb1 0xfcc3db4d7f991e 0x179c30180fc9b03) (w 0x5440ac870a81fb 0x360e26088648c07 0x344a6c2c19316c9 0x1e442504d1387e2)))) (q (q (q (w 0xd8c28647918946 0x26664cc85ca9b0f 0x362618b831516e1 0x362e4128557104d) (w 0x36363ef82c71055 0x363e3f382c71895 0x34004800f0d2d 0x24007867e9b23)) (q (w 0x205447c4d93801a 0x296a47cc7b510a6 0x12a43324d95832a 0x81c5c34d978956) (w 0x12b44214d998b06 0x35566aa89d49b37 0x1d6220cc4190cb9 0x12bc3ac4d9d827a))) (q (q (w 0x368610385829b3f 0x368e07d83b10949 0x2f5a6d2c1fb1961 0x12742ca4da7833a) (w 0x219c63f886a893b 0x51c3854da990be 0x62c12f4dab827a 0x2cd43864dad830e)) (q (w 0xc446744b359b56 0x36ae129833699d3 0x36be3a581571005 0x36c60a481430e71) (w 0x354a5edc14917b5 0x1a3a6a9c47f017e 0x36ce007800d0012 0x50c38482511959))))) (q (q (q (q (w 0x2fc3a74db5828e 0x50c09e872c9b6f 0x58a5f5cbeb1b73 0x36ee19c833704b6) (w 0x20aa6c9c8551b25 0x22826dec73d091a 0x20fc6d94dbf87e6 0x1cac24687089b67)) (q (w 0x137426f8dbd07ea 0x370e1288cd89b83 0x33224f8c15f13e1 0x5543854cc98e42) (w 0x3642661ccc30e5a 0x27526e2ccad0296 0x12ec3ae4dc79762 0x372e2568dc09b93))) (q (q (w 0x2f126e6c9d3108d 0x31726e7c25702c2 0x374616f818703a2 0x137c6de83f31105) (w 0x51c6204dd389ba 0x1c340a187089883 0xb7c47a4c419882 0x375623f874691eb)) (q (w 0x375e39e814b0eb9 0x5546ecc4ad0e81 0x274c5b04ddb9aba 0x1d2c0a5876a9bbb) (w 0x375e6eb86fb1bbf 0x3714656814b0ec9 0x1cac6c1883a9b8b 0x37866c585dc9b07)))) (q (q (q (w 0x378e41d8c510bb5 0x1a46093869117c5 0x45c08e84530169 0x114e5af86ec823b) (w 0x5846f2c2510669 0x1bcc2b785b49bcf 0x27aa6f4c7011112 0xad44bf849506e6)) (q (w 0x3174536828b0b4e 0xb8461d852f151a 0xe3c346852886e7 0x1a642da82d709c2) (w 0x183443d88890bfe 0x29fa16bc1430252 0x2e5469845ff82c2 0x211411786fe8d1b))) (q (q (w 0x1bfe2568d5d1b36 0x317414a83731b75 0xb844a98c3b0a5e 0x2fc0a1895086e7) (w 0x37b62568cd49bd7 0xc6c19b8201023d 0x351a6f8c1631bdf 0x37046e58d5d1732)) (q (w 0x379e18d8de69be7 0x13726fac2591811 0xf2c2c246ff8dfe 0x102c12d89d711f6) (w 0x2fee18c8bfa93af 0x37de6f381610672 0x47a6fccaed08e1 0x58451e4dfb81e2))))))) (q (q (q (q (q (q (w 0x19fa6fecdc7147b 0x37fe347879f1bda 0x97c0b183191845 0x29b2700c18b14be) (w 0x380e2978ad90922 0x14bc581846914d9 0x37766ee8c4a9c0b 0x2752545c31b1515)) (q (w 0x22c438d8c5105ae 0x50c405882f1076 0x2f7418d8bfa85af 0x15fc2bd8337067a) (w 0xde444c8b6d127a 0x37ac10582d701aa 0x13fc01284e9016e 0x2d6416b457b8ada))) (q (q (w 0x317216bc4e909fe 0x1ca25fdc2e11886 0x25fa703c82907ea 0x2db44f584710886) (w 0x382627f802d06f2 0x20ec45889d31071 0x312c2468ddc9c17 0x22c4519882c9c1b)) (q (w 0x38464e9886c9c1f 0x137427083f31b91 0x37247088c729b93 0x2db46fc4dc989ba) (w 0x12ec6934df986f2 0x349e26e8c731136 0x2db457683771165 0x1992576c4ff06f2)))) (q (q (q (w 0x384e1fc83ff090e 0x12526fcc4ff1bf1 0x29b422683971c0a 0x14bc61d8b03056e) (w 0x34d617083979a6a 0x371a702c35b0fa1 0x2dc4a84e15951a 0x244270cc1431c2f)) (q (w 0x37cc19b86a50442 0xae470a82f30326 0x386e2748d35056e 0x37f470ec89f1be5) (w 0x386c15e82db1c1a 0x13a469a81431c32 0xb5c158857a9bfb 0x13a469a856d1bd6))) (q (q (w 0xaf470542d7816e 0x1e8a2bdc9d71c2a 0x9ac1798e091b56 0x2d626d5c2b70572) (w 0x36ac15e8e0b1c12 0x82c6fe857b05ae 0x13a469a8deb0286 0x254c62c8d768af7)) (q (w 0x125c5884d7785c2 0xd441ab80050052 0x9ac63387a3036a 0x35dc5068b770572) (w 0x94c3e788a086af 0xb6c7058e0d16f6 0x50c70c8357057a 0x82c2bd8d771bd6))))) (q (q (q (q (w 0x206c1f98d3086af 0x320c3dd4497906e 0x184c094457b98ce 0x224644884dc9a63) (w 0x2fbc6d5cdf71762 0x125c06e80d50af6 0xb844a980b70d1a 0x1c6c57c8836892f)) (q (w 0x15ec3dd8b3f0442 0xae428c850f04e2 0x254c5fd82b71936 0x12b4448468d85c2) (w 0xf4c6fd4891905a 0xc4c34e80b5079e 0x58c1f6895b0826 0x36ac52f8e0113d6))) (q (q (w 0xde45ac80dd01aa 0x2dc24b8ab51122 0xb844a984e90d1a 0x320c53a44138416) (w 0x346c19b449798ce 0x58c35283130bee 0x82c5ca8a5f09c2 0x20846df88548d1b)) (q (w 0xae40c9868d092e 0x227c6e4468d856e 0xb6c7068e1d147a 0x104c70c868d057a) (w 0x1a361ab81431bd6 0x383a34ece1110dd 0x383a448c4e915da 0x1a3244fc4e91bf2)))) (q (q (q (w 0x37ac0a184131122 0xe7c55d441386ae 0x9ac62e853f069e 0x2132346c2e1141a) (w 0x312c6338c61111a 0x125a4f5c26b1b26 0x1a3450689eb031a 0x383451e8d26892f)) (q (w 0x23c424b82bd05b6 0x1a3444986df1186 0x82c46188f10dfe 0x3184456884c892f) (w 0x9ac6c98c4b18ce 0xd5c20984968dff 0x6a458743578286 0x104e16f8259066e))) (q (q (w 0x324224bc2df18b5 0x6240c38dd11446 0xbcc19b49eb85be 0xae415b81c9156b) (w 0x50c1ab82df1c2e 0x2aee5468e1c86af 0x1cac34c83f51735 0xb6c7068a3d1be6)) (q (w 0x279c5cb8abb057a 0x2e640a18dbd0756 0x11c24f3c48d10d6 0x279c1bc89d705ae) (w 0x11d42748d351162 0xd432e42d786ae 0xd6c1f383e50776 0x2e405d812708e2)))))) (q (q (q (q (q (w 0x50c6de8951016e 0x22c4245848708ea 0x123442d87bd1032 0x22146408c4a93af) (w 0x161c554825300e2 0x22742a083ed0b12 0x275c5cc87c71aa2 0x22c446185f50cee)) (q (w 0x50c10582d71aee 0x1c61ab848d08ea 0x2fcc4168ded106d 0x169c2878a7a85af) (w 0x254c633800d17de 0x162617085c714da 0x11540b18109023d 0x2a8c128820108a2))) (q (q (w 0x62c18887bb0b56 0x2a6406a8dff0b12 0x11d42e380b705ae 0x11546f842d785c2) (w 0xbec6a18c8f14be 0xb5c15b8c9b0af6 0x82c17089530b8e 0x12b45cc42d788ea)) (q (w 0x374a3e3ccd50b13 0xf9449686990b12 0x1f1c05b847106b6 0x22c44378dbd07e6) (w 0x123423a814305ae 0xb5e0388deb06ae 0x12b42eb8d310df1 0x20d441688370aae)))) (q (q (q (w 0x28ac2238a7a8b13 0x15ec49e488586f2 0xadc1f681b10a1e 0x12b405b8a190572) (w 0x20b441b85890aae 0x14642cb8885106a 0xb844a98a6d0b8e 0xde4238457b8416)) (q (w 0xb5c2bd88908b13 0x37ac1ab84750286 0x139443542d780e2 0x26a413185950af7) (w 0x11bc238841506f6 0x19dc36a89d71c2e 0x21c446189f30bea 0xb5c34688b110fe))) (q (q (w 0x11d40a1820b00e2 0x2f72038c357091a 0x31cc4eb85dd0aaa 0xc4c2fa86770dde) (w 0xcf446188930602 0x123424b8259066e 0xb5e03882df06ae 0x2dc3e386451055)) (q (w 0x337c64d88b110de 0x6240c284750352 0x22a4435437b85be 0x11c415c835b0326) (w 0x22c443f88711c2e 0xb7c16b837b13d6 0xd5c23a848d00e2 0x2463440718286))))) (q (q (q (q (w 0x380c1b942d7801a 0xdce2998b8686af 0x136a1bdc18504b2 0x1f1e46188f11bd2) (w 0x175a448c0711a65 0x1df249ec59717d2 0x1bdc4ac8a65110a 0x14bc3c58557127a)) (q (w 0x1e3c53685c70a32 0x11d423f848d0efe 0x221603887891122 0x2fac448c3130671) (w 0x2216442893d826a 0x2ab24ebc4971aed 0x7340e88bef05e6 0x1e3c53689d70d1a))) (q (q (w 0x34ca4f3c475091a 0x82c44289e7127a 0x274c3c6488580e2 0x1234170878f057a) (w 0x1c444282e10f1e 0x9c23489ca80e3 0x24f66c282b4910b 0xd5c5368ccf17f5)) (q (w 0x29b21abcb030a5e 0xa5455649cb8a5e 0x146c4c649e79b5a 0x27ae2ab8bd8931b) (w 0x25ea54cc7250e4e 0x2aa6436886718e2 0x1eda55dc405134d 0x5841108709080a)))) (q (q (q (w 0xb841898339066e 0x1d1427483570e96 0x2be603887490416 0x12ec4ea8ab10de5) (w 0x1d2c2ab8af90e5a 0x82c3a484e906ae 0xd5e17080710e8a 0x1cb425d899f0e91)) (q (w 0x2ab437783010626 0x1a343a58dd11126 0x82c3a7835713ae 0x155c379435780e2) (w 0x1d3c1898aa29563 0x1c41ab81351b72 0xcdc1108b3686af 0x36ec3a54af98626))) (q (q (w 0x166464e8ab10602 0x2be439684bb0e9a 0x2be603883570e92 0xd6c1bc89350e79) (w 0x11d433b80b708e2 0x274c67988c312a2 0x16b4384874d0b32 0x1c457c82bd06ae)) (q (w 0x1cb46a78740926b 0xb7c6568935147a 0x24d60388af905b6 0x10542c784e50e91) (w 0x1b544a880b708de 0x274c679847513e6 0x24d43a3874d0b32 0x2be415e83570b5a)))))))) (q (q (q (q (q (q (q (w 0x28f4656435780e2 0x1c2444882db05be 0xd5c09a81471b72 0x744289435780e2) (w 0x12ec54a48918352 0x19fc33386970d8a 0x1d963b28d90926b 0x379257cc8a3134d)) (q (w 0x343c4374b9b8622 0xd5c3974bfb8e56 0x11a424a407180e2 0x13a41cb4357889a) (w 0x113625d8c20872f 0x2e5a62dc9d51142 0x330c62d8dc10976 0x20da62dc8930d32))) (q (q (w 0x1daa634c74b08fe 0x2112648c70b080a 0x2fdc41a4ccf933e 0x22844fa8c9099bf) (w 0x1cb423f875e9923 0x343e23f874099e7 0x317662e89e70b89 0x225e6ad81b1112d)) (q (w 0x2752456c5991159 0x368419d4d1b9bae 0xe5c4eb4d2784a6 0x1a1c347439785c2) (w 0x34405b86670c56 0xe5c09a8cfe9a63 0x1c40ae8bb10416 0x11c41bc8c5a99ff)))) (q (q (q (w 0x33fc06d89d508ea 0xe5c0ae81351762 0x30fa699c20b00e2 0x82c4ce4c3f80de) (w 0x32360988c8c933b 0x2d9a603c29b180d 0x13344c8484d909a 0x2d9e2648b9c9323)) (q (w 0x310a265c4cb1b45 0x62c08d4b9d85ba 0x310e0c38ca88237 0x33ea4f7c4c313dd) (w 0x36d46d84ca9897e 0x253e615894e99f7 0x309a1a8c351157d 0x13c42954abf851a))) (q (q (w 0x2b0e0b68ac28a57 0x1b02613c16d18f1 0x20344d046c189e6 0x237e61588de9343) (w 0x123a63cc4c319a9 0x634207448f831a 0x13462688950881f 0x355a343c4bf0d0d)) (q (w 0x254c51144cd899a 0x1b9626486e49447 0x353a59dc9531675 0x2846464cd5897e) (w 0x46e0ae811a991b 0x2f8a261c4c31a25 0xe6c1a84be38992 0xe6e61583d486a3))))) (q (q (q (q (w 0x292212ac255081d 0x13243c843d5897e 0x12fe09e8cd4881f 0x1326038815f1a65) (w 0x36cc3d180b70d0d 0x4cc6618bb116c2 0x1e4617b8313061e 0x292615e82db1bb9)) (q (w 0xe5c4588a630826 0x96c3c84d138416 0x22c46898339067a 0x82c0388413072e) (w 0x248a209c4c914c6 0x2d4c0998b7f021a 0x13a4264841301b6 0x360c415441380e2))) (q (q (w 0x1e461fa83e28993 0x6d25e8c34f17a1 0xbcc19b8c3104b2 0x289a689c2b9056e) (w 0xb7c1998b7b0f9e 0x33fc06d8d131762 0xe5c209813502ba 0x3272209c20b00e2)) (q (w 0x2d8462587650976 0xc04189830f04b2 0x1f3e5318339067a 0x33fe3b28dc51661) (w 0xabc01c817505fd 0x30cc099811d003e 0x23c467f81050626 0x318445885b90dce)))) (q (q (q (w 0xaf416f82db1896 0x82c03883970f9e 0x4ca1cbc41314c6 0x36c373cb53148a) (w 0xe5e0388413072e 0x31843b28557130d 0x2182209ccaf1b26 0x32423e7c86f1552)) (q (w 0x324c3464cff9162 0x4d467f8c9398ba 0x1c41cb815f02ba 0xf946c54d138416) (w 0x15dc28c851106b6 0x4d467f4d338af2 0x1c269ac15d02be 0x24443524d4f825e))) (q (q (w 0x256c4ec491189ba 0x2bdc2d58bf306a6 0x244423a8c691462 0x64c2878a750442) (w 0xadc15c8c9b04d6 0x303c62e85191a9e 0xe5c0af81351a6a 0x1c40ae8bb10416)) (q (w 0xb8467f49119a26 0x4d40ae815f1222 0x297a488c39700e2 0x82c19c833d1872) (w 0x34c24adc911072e 0x15c09980511162 0x155c2cc86f294bf 0x1a8c362867f0cce)))))) (q (q (q (q (q (w 0x15c52f810d0216 0x32ac0a5869695ef 0x15c0998aff00a2 0x24d420e8650981f) (w 0x249435188ed0cce 0x303c078810d0216 0x297a328cbb115ee 0xbdc1898c0f1762)) (q (w 0x3444b49358672 0xcf41878dd10d1a 0x24d44a98aa3014e 0x1c4105895b1736) (w 0x3242053c911072e 0x97a49ac8b11986 0x30cc08e833b0402 0xb6c16f81050626))) (q (q (w 0xb841cb820b126a 0x24d60388911014e 0xcea328c0570ca1 0xc4c619811d0106) (w 0x1c449a8651020a 0xb8416d8911072e 0x34cc41340a7814e 0x8840e483e5036a)) (q (w 0xbcc59f833706b6 0x1a6434f892d12b2 0x5cc0328b9509d2 0xae415b82711862) (w 0x1946f9815f01b6 0x57c09a8c3102e6 0x36c15b82710572 0x288c2878b3e8ca3)))) (q (q (q (w 0x9ac138865118ba 0x57c06d82b70572 0x82470687448ca3 0x248c01c803d11ba) (w 0x289459f85670046 0x227c4d4420981b6 0x1c005827100ea 0x36c10484570416)) (q (w 0xb8416d82df057a 0xcbc199815f026a 0xe5c038820b0ca2 0x29c06d86e7014e) (w 0x12bc385407180e2 0x7f465840a78e3a 0x218426088268413 0x159e0fd81e8872f))) (q (q (w 0x1c74424898d1089 0x1b542a246519082 0x328c3c345459262 0x1b9e28c8cd28d3f) (w 0x321a44fc3111b85 0x4e459948dd84e2 0xc6418d8c4a8273 0xc441878c4a9223)) (q (w 0xc441878b60926b 0x3c0b98bee92b7 0x37442298009001a 0xb844a985ad061e) (w 0xd8c420498d83fe 0x2642512c46115c2 0x34e44054a5f87ee 0x30c409780e095ef))))) (q (q (q (q (w 0x68c15a82b904e2 0x4be16f80711832 0xbfc5cdc27102ed 0x78c031812d00d2) (w 0xad45fa82b6981f 0x22c437f8bd3192a 0x3732199c23f0666 0x28cc42446ff9466)) (q (w 0xcdc15e88b10dfe 0x4bc09a8d350666 0x13a463280711832 0xcce0388c19025e) (w 0x311a37fc00315bd 0x1f1a56fc8ab13a6 0x31846c984bb08fa 0xc3c18887650f46))) (q (q (w 0x1bc42ee47c78626 0x21ac2ab891118e6 0x4bc18087c710de 0x2234666412f8666) (w 0x120c2ec86f51112 0x31846c98cad0aae 0xc3c1888caf0f46 0xc443c943338602)) (q (w 0x4b417f46f1861e 0x2dac0fe821f055a 0x93416d894f1856 0x48c37ac6bd1256) (w 0x14645d886e28f27 0x93415e80870b0e 0x1e4c09181631b76 0x22c4097813500e2)))) (q (q (q (w 0x1b8c63989d48dc7 0xbfa371c1351162 0x1b8c15688dd14a6 0x30ac5b581fd043e) (w 0x24ac12682db129e 0x1c409786bd0246 0x1e4e0f18b6a8dc7 0x93416d821f1856)) (q (w 0x1af4091892b035a 0x1b8e09786e300e2 0x315c3e3c1a3161d 0x1c40918c2b1223) (w 0x1b8c198832f025e 0x4be612894e8247 0xce2371c4e916fd 0x292611f82451492))) (q (q (w 0x91452483331269 0xb7c6ee43339162 0xcec19e8311057a 0x306445883331382) (w 0x2f2450285428667 0x48c19981ad09d2 0x1a72199c0711832 0x1bc46144a0595be)) (q (w 0x9344e08cba8de3 0x1bc653188f50de2 0x48e03881230666 0x197a199c0a501c1) (w 0xc6c48944038806 0x142400d89f891eb 0x29260388c189227 0x2b7e430822f0e45))))))) (q (q (q (q (q (q (w 0xae413581a30825 0x104a5e9cc6d056e 0xb6c16f832f181e 0x1bbc06d815d17a6) (w 0x41462d44139126 0x2d4c0998bab00de 0x292409180db0826 0x1f1e3e389348827)) (q (w 0x1b410f82b11245 0x27ac6c94bd380ce 0x914110884d195e 0x1e2c64f8786909b) (w 0x3c409a88c493d7 0x27ac18782ff0672 0xad405b8193042e 0x1b1c426826b056e))) (q (q (w 0x31b438086ad1126 0x364c630890093d7 0xc3c58781a3195e 0x1bbc4f583370602) (w 0x2b42480cc6d1126 0xadc17f813f016e 0x92c63389350e56 0xcda4f5c85d048a)) (q (w 0x153c0eb89eb0f8e 0x21ac3c784e50aae 0x21c443788650e9e 0x104c5248c6d1202) (w 0x21323e3c9f30d5e 0x146c666484d847e 0x24066c98c610b6e 0x11bc17f80a914a5)))) (q (q (q (w 0x213410f82b1055a 0x281423a86c70246 0xb7c48081e30622 0x1b7c3e382bd05b6) (w 0x293a091ca491126 0x2ec2f3484d86b6 0x188c0938129011e 0x153c09a803703be)) (q (w 0x155c0f5833b13c6 0x1e3c625893509ca 0x21943a7886b189a 0x21c43de881910de) (w 0x1f1c16d82df0246 0x177c4f986130d5e 0x48e524820b0826 0x3572209cbb1133d))) (q (q (w 0xff420145e7880a 0x224455943fd82fa 0x13a45248c6505be 0x91455941238246) (w 0x4dc3a7440385be 0x1f1e23a8a68826f 0x2dac62b86f514c5 0x30ac67382db05be)) (q (w 0x2c9c51346f5849a 0x1e344b889018de6 0x211c2cc890093d7 0x2ccc5cb49019092) (w 0x24044618a330bea 0x1bd41268bb113d6 0x240609a81231492 0xbfa488c32f1221))))) (q (q (q (q (w 0xab45e980730212 0x58410f88dd0356 0x308c4a789010412 0x30ac48886bd1256) (w 0x48c52486f5049a 0x292410581230de2 0x2acc16d87928d7b 0x1af40d6821f0806)) (q (w 0x48c524824d1856 0x100e5218a0c8247 0x1af63d1847d1895 0x1bc6437847d106d) (w 0xd6c2ca88cf0a19 0x1bd62378471082a 0x2fea3c9c271192d 0x233e437886b0aae))) (q (q (w 0x1b2e28d86cb1531 0x23763658af910bd 0x2e02480c1430e9d 0x220c36f874d0a36) (w 0x2814449848d10fe 0x36c45ed87789223 0x27ae4568804929f 0x200a506c1550e29)) (q (w 0x1d324f5c7ff13d6 0xb543a58747115a 0x55c39948ad93d6 0x290e0ad8afe93d7) (w 0x26a2456c8ad1221 0x1dca524c27101aa 0x21dc3a187490aae 0x121443f888310ea)))) (q (q (q (w 0x1ab42d985b1091a 0x244445686c70dde 0x16c609188930e02 0x1ce23b9c30105fd) (w 0x12fc3a04875891a 0x1a5a25fc72f0e5a 0x1ce234bc10b020a 0x22b60288877941a)) (q (w 0x40c3ac814b0e71 0x28366ce87789223 0xbc2527c0a10e65 0xbc66ad817f0306) (w 0x1d42534cd9f0ff1 0x283650681510292 0x2a663fa81490ef9 0x1cb24f5c9eb11ed))) (q (q (w 0x2444081815102ae 0x1fe462787f49223 0x1544154ad19002 0x1b1c467886b1b02) (w 0x1f64437822d1126 0xaf40eb893c919f 0x193c18088bf05fe 0x1a8c13888931a96)) (q (w 0x21bc3ec822d119e 0x233e2d88123100e 0x2d1c41580610e55 0x1a6443784ad1952) (w 0x233c2d888491126 0x24f66be8326919f 0x128257ccd530e9d 0x230c34a89d50f8e)))))) (q (q (q (q (q (w 0x23140658d548f8f 0x216c40c87bd1076 0x231405b87c6964f 0x21242578b2717a7) (w 0x434084878f0ede 0xbc07885b110de 0x36c3c74b27919e 0x20ea3e3cbd30f8e)) (q (w 0x212425787c71a9a 0x42c083878f0ede 0x16c459386a301e2 0x43435147c7919e) (w 0x2be441d48cf8216 0x2c9e02886a295f3 0x1dbc395878f1866 0x4d40a881590292))) (q (q (w 0x48c2d888070f8e 0xfd41d586728f8f 0x107403287f5171e 0x200402887150fee) (w 0x20143fc87f708fa 0x27464e887408ce7 0x27da22ac455023d 0x1ecc4ae49f79162)) (q (w 0xb5403187cb17eb 0x1444fb87410e3a 0x2752339c1230ce6 0x19cc3bf847d17d2) (w 0xd3c2218c2e8ce7 0x1944fbc9a3085e 0x303e00580db17f7 0x2fa4612cbcf13a9)))) (q (q (q (w 0x365a339c673181e 0x39c26e85ed06c2 0x11f457080cb018e 0x1e643ff88050fee) (w 0x23c434487f30ff6 0x5bc0b885949853 0x108c1e08b00985f 0xc142a286f30b22)) (q (w 0x1b5c4f98de318a2 0x202c44986ef0e02 0x227461cc839105e 0x20e441a84e5095a) (w 0x11f424284891066 0xa6c4618c291466 0x22763398123005e 0x163c29080991601))) (q (q (w 0x12dc2cc85b50b22 0x1b5c3578a91059e 0x27cc4ea864f0dbe 0x210c44984e50e02) (w 0x210441e880d0536 0x1fe4423882d08fa 0x12fa44ec123113a 0x12fe5d889d5091a)) (q (w 0x8ac5fa82bd166d 0x139470b86f49523 0x11d438086d70d5a 0x289c2cc8a589603) (w 0x2c0442788131b36 0x121444986ef0ada 0x12343a6887f0912 0x227433987c71466))))) (q (q (q (q (w 0x1bd457389a49603 0x211c40e84d1016e 0x210c27280551082 0x1b5c35688470016) (w 0x1fe4548871d0e02 0x227458088410246 0x2ec46b446738ce6 0x12dc21249a58ec2)) (q (w 0xc0431e8c9d0cb6 0x98c04c82ff04d2 0x1c0436b8591158a 0x13944214b378b32) (w 0x224c32782cf166e 0x19cc3e581e70536 0x1fe444e8457108e 0x19ce58088410246))) (q (q (w 0x30e23e5c0d10d55 0x1224419883509ca 0x2754513847d090a 0x2924178489d9762) (w 0x2cde43a8a329603 0x12b42728c39144d 0x12244198839106a 0x2cdc519847d090a)) (q (w 0x2cde091829b144f 0x2cda614c41d1a3d 0x30e633981231602 0x1ffc40288a91001) (w 0xcac11088de988f 0x109c1ad8c470f66 0x28cc23a846f08e2 0xaf406a8ac90326)))) (q (q (q (w 0x2b240d18b7b0f26 0x30e459b82f101aa 0x19ce33987c70246 0x222445083ed13a1) (w 0x2e64449864f0e02 0x19cc09187f90f8e 0x8d616982348ce7 0xd341aa83cb1359)) (q (w 0x27fa1aac9d907d6 0x68c10f47b38746 0x2ac50948df8492 0x27464bf83ea935b) (w 0x371a4ffca330d1d 0x27fe4ff8a13820e 0x1fdc416889d1071 0x2c044ff847d19ea))) (q (q (w 0x227633981230536 0x12fa4ffc9a5108d 0x19cc44e810d0212 0x23c460d8c24897f) (w 0x4340848bb109ba 0x1e9c4d2489d8ce6 0x269651387f9108e 0x48c44e8a1305e1)) (q (w 0x190c39c489d8ce6 0x8843a0874d172e 0x2c020810914a6 0x123425f86730246) (w 0x293c2374041913a 0x48c14d8041134a 0x227424684750ce6 0x12fe5e987f88083)))))))))) (q (q (q (q (q (q (w 0x12fc5d88bd313fd 0x4340848bb1184a 0x10405484310e66 0x3c4091889d091a) (w 0x55c38440418ce6 0x22b402884bf82b2 0x1e245f1877c8c87 0x2bfc32189ea8ce7)) (q (w 0x104091894f026a 0x24444df82f0913b 0x22744a781350246 0x314a456c0410246) (w 0x53c38a49a589ca 0x40402e86030eb2 0x22744a7891113d6 0x10645680410246))) (q (q (w 0x23cc60780650991 0x14402086a30e06 0x53e3e580410d46 0x230c1d586770f21) (w 0x20ac395804110d6 0x21240a7806f00ba 0x108420c414f8082 0x27dc05b81288833)) (q (w 0x2a443958af900aa 0x17d43c781491092 0x201c0a786a31186 0x1043ec81230082) (w 0x19c6b2882a8843 0x201c0a480530e56 0x53c3c788490246 0x108602084210d46)))) (q (q (q (w 0x10844a880b70d55 0x201c0a7878f0292 0x2a7a264c1230082 0x9a431d800306d2) (w 0x1b5c265859504f6 0x1c0456286890d2a 0xa6c43584e51186 0x20ec20e88190f7a)) (q (w 0x22c0a7878f10ca 0x10442488710842 0xc0410e82fe8c77 0x1e4c56482bd098a) (w 0x354091880704e2 0x1e3c21084c90c76 0x11ba0a7c041029e 0x1c5a0442188ea))) (q (q (w 0x18ee0038bae8993 0x1aae1ad84151411 0x87a3e5c3990705 0x301c67747d98442) (w 0x25b2488c2a9113b 0x141da49bf8a3e 0x5cc0bf854293d7 0x178e11c85e293ff)) (q (w 0x63c0c482e912a5 0x1c4c36d87ec9413 0x14bc55b4a138fbe 0x293e0e48c08944f) (w 0x2a4665b852f0a26 0x2a7e085810d0cfd 0x224a2f1c30b0bc5 0x27041764af986e2))))) (q (q (q (q (w 0x25e64bc87da9603 0x292a59bcccf1085 0xdc40914a4b86e2 0x51409d870a8247) (w 0x1df438787888e17 0x5243fc4b418f02 0xc6468a4b7b8f02 0x1c940aa874897a7)) (q (w 0x1c1e1b88706980f 0x4ee3c0813b0ec1 0x303e40081570e91 0x12f61a6834f0979) (w 0x2a92612c2591789 0x27cc4ea84c5123a 0x67431744c586e2 0xf3c3aa462f86e2))) (q (q (w 0x2cbc2ff8712879f 0x2a965cc89d48eab 0x1b12480c9010f1d 0xd6c2714b9980a2) (w 0x25645b3854d14ca 0x1bbc37b892d0d76 0xeac4cf855707e6 0x1aee67089ba89c7)) (q (w 0x1bde17389bd1789 0x2f124ddcc331755 0xfcc42249bd848a 0xeac4f14c33903a) (w 0x2a961b88aa49873 0x1e2a623c3711ba5 0x21da626c77d07e6 0x33946204877897e)))) (q (q (q (w 0x95c5e24c4f826a 0x1fc407b8a3498b7 0xdc43a7876f0f1e 0x1d74537877c98bb) (w 0x178e1fb85e294df 0x1c4a639cd8b0bad 0x28a2648c723033a 0x6141b94a2987ea)) (q (w 0x28a61b88a2886e7 0x424083817514a5 0x224c34c8dca993f 0xdc4348489386e2) (w 0x10c02481e88d23 0x11c420a86928087 0x472349c37108de 0xfcc4334ca382ca))) (q (q (w 0x333e0d28d409977 0x334e1bf81af0a2d 0xf9c1f283ab1975 0x41c3cf4cbb86e2) (w 0x51c5144ce78212 0x33fe0f3817499df 0x25a2689c0bd0e95 0x25a619d83391386)) (q (w 0x270e222844b140d 0x33160ce8cc50f0d 0x347e430819d0fd9 0x34c6430862f0fd9) (w 0x9fa228c4510d75 0xfcc63c8b47016e 0xdc4380427f86e2 0x28fe1b88a3e8e03)))))) (q (q (q (q (q (w 0x5363a8814d0e19 0x1e3a699c1510ed5 0x2be434c4d358292 0x1b361b886cc9a83) (w 0x33ba5efcbdf0f11 0x1c2c0a64cef8756 0x281c4e18be4829b 0x35365d9882a9387)) (q (w 0x5d25c5c3711715 0x2bee15d8afb01aa 0x4a2092c3710249 0xdc422e412986e2) (w 0x13861b884e088bb 0x49a26ec37109b9 0xdc4095412786e2 0x232e1b888ca8257))) (q (q (w 0x1282251c3710945 0xdc424f44a186e2 0x137e1b884de893f 0x118226dc37109b5) (w 0xdc4231446186e2 0x117e1b8845e88c7 0x2352252c3710949 0xdc41f148d586e2)) (q (w 0xf961b883e487c7 0xf9a1f0c37107c1 0xdc44a843e786e2 0x251e1b8894692a3) (w 0x24324a0c3711281 0xdc44ea490d86e2 0x27361b889cc93ab 0x27ea4e9c37113a5)))) (q (q (q (w 0xdc444d49fb86e2 0x177e1b885de9137 0x230a4f9c37113e5 0xdc438148c386e2) (w 0x10ae1b8842a8e07 0x2a0a462c3711189 0xdc45174a8386e2 0xdb61b8836c945f)) (q (w 0x452450c3711141 0xdc445b411586e2 0x22a61b888a8916f 0x2802562c3711589) (w 0xdc45f84a0186e2 0x28d61b88a3497e3 0x1bca5cfc371173d 0xdc464e46f386e2))) (q (q (w 0x332e1b88cca993b 0x22023dbc3710f6d 0xdc40ea488186e2 0x34861b88d2083ab) (w 0x243a5b2c37116c9 0xdc46a3490f86e2 0x353e1b88d749a8f 0x354a69cc3711a71)) (q (w 0xdc46bd4d5186e2 0x352e1b88d4a9aa7 0x2812038c37100e1 0xdc44b14a0586e2) (w 0x1a761b8869c92c7 0x2892558c3711561 0xdc43c84a2586e2 0x2cc61b88b308f23))))) (q (w 0x22aa6aac3711be5 0xdc44fa48ab86e2 0x346e1b88d1a93eb 0x151257bc37115ed) (w 0x54586e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,72846488431829688939323532),(22,1040449725517127830),(32,9150620989088540336222),(33,783720353943920781),(56,12953509935),(59,113261375897744),(60,117659959279767),(68,128108541165735),(83,85771571404816),(113,1540278906819895321),(115,12618090910408166268998),(121,123615100178952994481725446),(122,1012654900665982928595003260938),(126,163418362162067680691423887366),(137,212523165492200682788326650029407069528578917757329434),(138,48382874091549),(141,7121258451406152687760),(142,56826155070416369027793036),(145,16644579511),(146,1288047087694594070),(147,157232310509594),(148,157232310509590),(149,157232243359766),(151,9150670554525783654568),(155,1116958680500396061),(156,1288079523287638033),(157,711654509071835169),(166,711654512695713825),(167,9150620989089882619998),(180,80273610948643),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,194620672491619),(203,2089335797133173826439968242941962),(208,10847144912192706764806),(217,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(220,1035927981531652230),(224,7302553858654636807934968194465862),(234,114860939916212598708338768),(239,1342097980676988938),(240,1342130966025822218),(244,95669055742090),(250,136351656190009),(260,1067478468093370536),(276,13577348635934796931113),(282,11806461178465904492561),(298,1121528812594897041),(308,1378131176279400466),(313,100067639189650),(315,168229104672791),(319,65289926868099011270934559),(359,1441218405574549536),(363,1026919682631073959),(364,118479157797546218477649944),(373,136352328261814),(375,136351858475181),(376,9150449852303505703046),(390,247607352920926877411749150748),(409,963886329338454150),(415,8892199941622528737425),(421,2434136767347830231678982132613144),(424,16711819465),(426,9150670554527931424966),(427,1103501219140788375),(431,136903627759817),(437,12027664488512367419398),(438,846849518089030855946956030024),(439,2069018727022511956627962493747206),(440,95),(441,132506654736553),(443,127008090284233),(445,132506654875817),(448,7896161342680993431751),(459,100954161410918088182521873),(461,1085489020795486384),(464,869295894964723857),(466,2028466291749516073564784185065478),(467,4243215057748501389391),(473,262473514573408822846990909467),(481,100059182276637),(484,69521389052606440527167622),(487,132505983885488),(490,7785373756),(491,995390085313699978),(496,1504246261309063238),(497,183623811194954),(498,183623811194950),(499,183623744045126),(510,18777373889420711654804180977653661713),(513,8486331036855090684078),(516,1121528814205788361),(519,57491443542417847953778846112267059206),(521,1711453627891933244),(523,8412584589658162413715),(524,19109680895795185690677187267669344262),(528,118211594076249),(530,12470404365078758055954),(533,4464634531228745654297),(543,299615645683329272013247643682),(550,927827294809727057),(552,75264487744115471537578184),(553,6789212565475876470904),(554,74054823978158554413744268),(558,1540279456911474758),(559,1540279456911474710),(560,1540279456911376406),(561,1540278906820018198),(583,9187564032779745624237),(584,1121521666105204940),(587,1121528811319910569),(590,111829881506892948152139803),(591,1558296054712647754),(592,1558296054712647706),(593,1558296054712582170),(594,1558295504352788506),(606,1810633),(607,9664208929),(608,1504258906229694481),(609,1585333595462557769),(610,4464526432741584273439),(611,47152350125983441451794458),(612,118211392749703),(613,12765628834200420605963),(614,34760565381070958293868591),(615,1012721393541574235948188950538),(616,43432857034774),(621,193520221225040),(622,193520221224992),(623,193520221159456),(624,193519952724000),(625,69819635528841236969021500),(627,224308023345251),(628,227),(629,10551929453568162258970),(657,13208413748962376736809),(660,13282160193960348811304),(661,297137347494716228791800496162),(662,13282196226605859799080),(671,1080992019110232232),(672,1117020816129196200),(673,9150666051479267508390),(674,126034796857422979273547858),(680,1914089222441615402),(689,13429734148749316948012),(691,97318457401482),(692,16108069036),(693,15906611372),(701,1116958686003912803),(708,1040450275608486038),(709,132506990280785),(721,299616854756740847033538379810),(722,15053083660431359901748),(724,16645005524),(725,16443408564),(727,1040428282691272873),(728,9150666050926625628254),(751,432),(752,14351864145614343323654),(753,34156102421719648819191825),(754,14499438098204019736582),(755,79172421263441),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,3449143),(761,34155991687204313848217632),(762,3514655),(763,3547439),(764,3121439),(765,3514641),(766,3547409),(767,1085473625686122641),(768,3547417),(769,85771571175457),(770,3318043),(771,3514653),(772,4280058992004488953888),(776,7896075762191498395694),(777,3547423),(778,14499591230488700059682),(779,14647165183078376472610),(780,3187015),(781,3186983),(782,66528104644640),(783,3186987),(784,14647165200672710262850),(787,1841997539315113994),(788,3383599),(789,824246153117778006),(790,15503769766),(791,56628540203050),(793,4169432579003291918374),(796,3186995),(797,14429634695),(799,3350835),(800,19647073926779507122053142),(801,105563787714593),(802,127008023109798),(803,3547447),(804,206716307021912),(805,1116992770998689846),(806,80273610948709),(808,111230326070596808081096751),(811,2892097),(812,3547457),(813,3318099),(814,2028448957264014187361744988487686),(815,14942313105852063088706),(816,711649014735487006),(817,1035908187906162790),(818,15052993570294320398402),(819,80273610948722),(821,114855848939151958800687190),(822,9187564044322335940742),(823,262466865186225991416331452422),(824,3023183),(825,104579684166843116713918490),(826,58829979648079),(827,3514703),(829,3187027),(831,1080944184179867760),(833,3383639),(835,34760011924706101771370518),(836,3514711),(838,75264487744100076159877288),(839,80273610948698),(840,32342160285471891928637466),(841,65289927034732198289334346),(842,3514715),(843,716157562165182492),(846,1117024656500129848),(847,8486430102296889712670),(848,3023201),(849,1116972981198831736),(852,132502963716201),(853,118203473354823),(854,3449191),(855,3416427),(856,117659959222411),(861,9187577558973267247304),(862,9150548929847785488473),(863,3481963),(864,277331515939561726010775109666),(866,80273610948714),(868,1666398390298755122),(869,111230030490286139036721200),(870,50583642456090),(871,1657386792527913033),(872,1035929630799093894),(873,3088755),(874,3416435),(875,3449203),(876,63140763971218915807341201539184787522),(877,13577312602188029632529),(878,7932924197847889428614),(880,4464634542775094181944),(881,1892487),(882,50033081270342),(883,1657452763561156656),(885,100949254004974105169363023),(886,1026919683100868776),(888,1117024663345430617),(889,7785513052),(890,7505377983709173572520184189345890),(891,1121515067424448672),(893,62128581705807),(894,1085469226834428073),(895,163424407602926079720237907974),(896,420),(897,424),(898,1085495067303846033),(899,347),(901,702640711069343775),(903,481935743771099215),(904,1666395090622799925),(921,80273610948632),(922,13208386729564038815814),(938,72844901894741361357668368),(946,810742502202245148),(953,97867944640573),(954,8486479672687237652682),(968,183623744045073),(969,118209849516179),(971,819735405792378934),(973,864778550032515136),(975,927821796849270862),(977,963869287847886934),(979,86322065752154),(981,2454431560583041301546289728946210),(983,117659959222418),(985,113812741693515),(987,62129588273200),(989,1121502422369697965),(991,990898031565185172),(992,819742548792098862),(995,9150666050926625734750),(997,1049465170840576134),(998,132506655072457),(999,13651707639209487368242),(1000,118210788769875),(1001,1121515068766748853),(1002,1288077325875019807),(1004,96218677297201),(1011,819754099772031030),(1062,118761684787223),(1081,864786795631353905),(1082,105561237168192),(1083,12886081569),(1084,125359158403281),(1085,3383583),(1086,13872496542762008059929),(1087,136354877718617),(1088,35738154827808),(1089,136355548889177),(1090,119310837670039),(1091,1292568830941724704),(1092,3449209),(1093,36574286156377732283760672),(1094,13872496542763753201752),(1095,1657386792527921231),(1096,1040455771018895529),(1097,1117005966949965856),(1098,571996609764109550677930729494),(1099,8523224525001234464906),(1100,1044962122311327951),(1101,66528238829624),(1102,963870386419064855),(1103,106114483216529),(1104,5906235424),(1105,1080990364070625361),(1106,1080950781651853342),(1107,3481959),(1108,517972787932479526),(1109,66527433523256),(1110,74961887142635313539522654),(1111,1855549574715605048),(1112,16644751449),(1113,74962256293719262832951494),(1114,1117010361103884343),(1115,62129588469840),(1116,36574249204355436173115448),(1117,13614057440758265421832),(1118,11142297321521979711530),(1119,11806425149669892284448),(1120,131951865233501),(1121,428),(1122,17594266632214),(1123,49483861975063),(1124,108205613165563492789141574),(1125,1585329197147168785),(1126,1121528813870399654),(1127,1116980129165262968),(1128,14362288217),(1129,111225640025567413313937456),(1130,124523824041323385426673696),(1131,932354531118497878),(1132,11437526296992653131814),(1133,132506722082992),(1134,111230030877608351911256112),(1135,1085468127255675049),(1136,157233854013465),(1137,1121528814205984944),(1138,1044962122311065775),(1139,559606930624056423382736355374),(1140,36574249217868434145509408),(1141,963866538195730510),(1142,963850593868234838),(1143,819742548590772270),(1144,3514721),(1145,3481935),(1146,869290946961080477),(1147,864771402066083904),(1148,594245071879327059109264850984),(1149,1040449725382910154),(1150,716152614094061646),(1151,3481903),(1152,136350046027809),(1153,1035947225669755014),(1154,3449175),(1155,2810143),(1156,3247018808625517027353),(1157,86441553801710807428620317),(1158,2066283061724913590294),(1159,56628540211247),(1160,93699647046339306086391846),(1161,487301631484064890391735115939970007236679),(1162,9150548936445525671993),(1163,1040432131183337622),(1164,1117010367546597430),(1165,2892119),(1166,3416445),(1167,14315123807345938333762),(1168,7637816825065182904384),(1169,824241204979908742),(1170,87421577379930),(1171,864778549428076608),(1172,1035933475129811008),(1173,1085473625686343855),(1174,3383631),(1175,2892111),(1176,3416411),(1177,27808651550416138681237526),(1178,1116998823144915064),(1179,2914918868503589281818),(1180,9187528005075795230806),(1181,86867257745438),(1182,114859759266021443621003296),(1183,126450683011155),(1184,35737349390365),(1185,105558955417664),(1186,85769021038653),(1187,2398328957551801262102),(1188,711631969956159518),(1189,86868331618334),(1190,972895731307430035),(1191,12886196257),(1192,2147737622),(1193,16711983288),(1194,101167351980179),(1195,132505715417264),(1196,3481969),(1197,106115557032050),(1198,11806208971939372072977),(1199,7084382987553988771984),(1200,1035927975893524519),(1201,544997684231733304),(1202,15906472108),(1203,117653516066849),(1204,614090802156015483349516943504),(1205,29922832695026112912244742),(1206,2170465435547780508135207559380998),(1207,1585349539790520399),(1208,1116979576859156510),(1209,208919893803116),(1210,1116998267818156087),(1211,963817603619823671),(1212,1116998272918487097),(1213,13651113095330943262770),(1214,711635265403674654),(1215,1085492868750647503),(1216,12617969311018801094687),(1217,1711434386572542012),(1218,13208332681418425950255),(1219,208914994790429),(1220,11806461178466844147744),(1221,1589837195895308344),(1222,1121502422772408497),(1223,7084261359569871495198),(1224,1504258906229702735),(1225,132505110683753),(1226,13577312602188029493265),(1227,4169450606598625550368),(1228,108208048306936699987705926),(1229,1080959577744744497),(1230,1080969473349263407),(1231,1711429987989159996),(1232,3320540048901900681222),(1233,1035946125889749142),(1234,109412029908202684592807978),(1235,1657386792460615728),(1236,8486326530506415587462),(1237,105559022370848),(1238,116010826260627),(1239,968389382498336903),(1240,508955141706694688),(1241,136352328261805),(1242,75264487744119319828267208),(1243,13872496542212252172313),(1244,136903694032953),(1245,7932924198398517813393),(1246,1121502421832769696),(1247,153825410402615862992344288626162146623494),(1248,106115020226720),(1249,8486497688185728516296),(1250,9150454358654328406176),(1251,136904768684244),(1252,963886330949066886),(1253,9187564043225643098295),(1254,1585329197147226129),(1255,136905573990569),(1256,8892357580805170086086),(1257,66528171720760),(1258,6174736416),(1259,9187564042674343698606),(1260,114363102494918),(1261,6107578442),(1262,2028466290842674116885172300431366),(1263,1441187618644819997),(1264,1085497268139204777),(1265,1630365194696540234),(1266,1121528813870252208),(1267,616568195125877223662843969680),(1268,190221619118106),(1269,13691871367),(1270,1085494518957400233),(1271,1585333594590093344),(1272,869295894494961809),(1273,416),(1274,5905842205),(1275,8486470661086043586694),(1276,247614002861602096447494873094),(1277,30790016974870),(1278,118761685926023),(1279,74962256293718157952106630),(1280,50583440990233),(1281,114363102478471),(1282,9150666050922464608312),(1283,8486475169637500305608),(1284,136904567161014),(1285,8486466158589753508040),(1286,105563720744993),(1287,132506722107596),(1288,13208413754460270772294),(1289,911196412064095052748571549750),(1290,1121523315976634537),(1291,1040455771153162409),(1292,4280153591239116816464),(1293,8560329705974331457736),(1294,1040455772629557383),(1295,1121530463808970968),(1296,1121502422369616022),(1297,9187559539074112323751),(1298,103371643597287042329468950),(1299,75264524642109967430238414),(1300,414374601393700881),(1301,1040450275608510671),(1302,1121528814205984976),(1303,12323397936965059477583),(1304,1121530462130938039),(1305,6107627552),(1306,10551785325185745502233),(1307,43435675926559),(1308,15089887047995372142626),(1309,16617114724944771795730637837180223498),(1310,106114483200145),(1311,544971292731113504),(1312,11678351531),(1313,6752224489640446550161),(1314,7932924197848493506706),(1315,14564376781),(1316,8486470648443270488198),(1317,74960116142554318387806238),(1318,123616834470152191827386402),(1319,136905372278951),(1320,100067236446375),(1321,792729753094414482),(1322,16617195862012337906097615151594356742),(1323,2028466291749552967052931537059858),(1324,63140682836628136580608174587552268354),(1325,2271889873848535090615370251567138),(1326,14020966698481915174944),(1327,12322934004626561294353),(1328,1666430276203339874),(1329,132504104575136),(1330,1657386792460812367),(1331,75264524642109967228846280),(1332,105563586011200),(1333,136903694680181),(1334,1121523865061171383),(1335,104579684166878301086433358),(1336,8486475169637231820883),(1337,931039717331005828323848421448),(1338,106115221553325),(1339,1441187618913452057),(1340,1711431637659377756),(1341,118761685942470),(1342,911199133549191299056666550380),(1343,1085473625686147217),(1344,1085495067505336465),(1345,1504253408134668358),(1346,7121289985949460299920),(1347,869298093987963025),(1348,916177787583101432530488442964),(1349,8412584596254762442891),(1350,1085473625417687185),(1351,118207567044679),(1352,9187564043226314096814),(1353,13318999609771288756258),(1354,14020070494803673833564),(1355,828762947891421322),(1356,927847086958428193),(1357,103916064104594),(1358,1855518784363036704),(1359,1080951332146298992),(1360,1085495067505197165),(1361,1121502422705299616),(1362,136345616597024),(1363,202317723664461),(1364,13651671544983607631922),(1365,118761684885527),(1366,1121502422705299632),(1367,8560329705972183711912),(1368,63779258589276),(1369,1040432681274704047),(1370,106115221577904),(1371,8560329705974532849870),(1372,136905372664009),(1373,1657386792460353553),(1374,14905509701243808317480),(1375,103916131229846),(1376,1751925546767704074),(1377,30225064158939170161885194),(1378,63779392733266),(1379,117659958239255),(1380,100616455241875),(1381,118209782268051),(1382,1612416766616059942),(1383,16443408573),(1384,104579684319966602952441882),(1385,1085481323207401670),(1386,127006881923177),(1387,132506722107595),(1388,9187564043225576104141),(1389,1085495067505270953),(1390,869298093987979421),(1391,8855473062466562695215),(1392,12618090910408166268950),(1393,9187564043226314367183),(1394,13208332681419164295238),(1395,14564352146),(1396,1040450275608486035),(1397,1040449725315375251),(1398,9150666051479267893455),(1399,1855549574715605080),(1400,12215263399),(1401,864770297587572767),(1402,36574175430889938740510752),(1403,188030850195478),(1404,413),(1405,64986515114354248252702858),(1406,183626025787466),(1407,824246703410593939),(1408,74960522092585459152912544),(1409,1121528813870399686),(1410,1121523865061171369),(1411,16443449524),(1412,1121523865128206516),(1413,1121523863249158325),(1414,136354006196424),(1415,103916198355110),(1416,972895730300936330),(1417,972895730904776839),(1418,136351656386614),(1419,117269494144196338226946082),(1420,122407096840658888262115334),(1421,122105197422654854925770786),(1422,990891434562527379),(1423,1666398390298886226),(1424,544755278406032920444406988938),(1425,106115489988641),(1426,1044962122311000233),(1427,9150301213174770221176),(1428,819742553758810166),(1429,105563720646689),(1430,1121502422235340957),(1431,7121294492848293650486),(1432,193519952330781),(1433,1288079523354763293),(1434,86871888756769),(1435,1711499805970874428),(1436,134702389682322),(1437,9187559539074112315559),(1438,238047489024042),(1439,118210788769938),(1440,927828390831603742),(1441,98416425255046),(1442,16616688737389691836617105506075492358),(1443,1585329197416046624),(1444,1040432681274695830),(1445,7600923311624432263215),(1446,968361341193633882),(1447,8523413684433464967302),(1448,19948973322278186973741062),(1449,118208238706835),(1450,963849492678492241),(1451,968361341193633816),(1452,1040455773166624934),(1453,69823804979453883109982342),(1454,69518621698681120282239015),(1455,15369437304),(1456,98967590600818),(1457,1878064824006098994),(1458,26391433527334),(1459,12322906976431257542726),(1460,68915892971992665942253714),(1461,8412526042313250930856),(1462,125908511481958),(1463,6936795525814429106322),(1464,810742502202261534),(1465,864790096045736000),(1466,7084360468456138932288),(1467,132504104665261),(1468,8523364149785366216838),(1469,105563720204321),(1470,9187577545776375972001),(1471,15503999111),(1472,1693419988063158328),(1473,6936809038262578765978),(1474,864787346394071104),(1475,132506721845420),(1476,103915661418662),(1477,4464634533977927385120),(1478,8523413693231168536710),(1479,8486466149785069477952),(1480,101716571013289),(1481,127008760971335),(1482,131955220938833),(1483,136349911556124),(1484,716152614832619626),(1485,100617327558790),(1486,1121523862846480534),(1487,12323352882822884491318),(1488,968361891486474387),(1489,96217938935824),(1490,136904701567177),(1491,1121502422503882858),(1492,75264155684704447117074579),(1493,968374535870103697),(1494,100616790917270),(1495,118207567511687),(1496,1278045),(1497,113257818792014),(1498,79172958330896),(1499,846778446919319706),(1500,7600878270131204579382),(1501,6936795525814429106327),(1502,8486321992267675230262),(1503,106115221594272),(1504,1040457423172321486),(1505,127008962691278),(1506,1121502421899878560),(1507,131951999426590),(1508,15571148966),(1509,8892141388779454971934),(1510,9187577558973266985127),(1511,86869539495966),(1512,117112015798416),(1513,1121502422235349149),(1514,113809252556830),(1515,13208386729564038815782),(1516,13577348635934797389872),(1517,10603733025),(1518,72846488427326089379168412),(1519,86866720808990),(1520,126454441205790),(1521,12765628834750780792858),(1522,69521204589671502350762184),(1523,131957033476281),(1524,10603962398),(1525,10604478497),(1526,1121523315976298665),(1527,1121502422369714342),(1528,35737819283481),(1529,117661569327182),(1530,3468280650622654742545),(1531,7114268759),(1532,7651139671),(1533,69521167443947686575825030),(1534,96768768655499),(1535,963857189796782110),(1536,7121294485151041167390),(1537,8892199937224012447774),(1538,9187347845151808798750),(1539,9664544801),(1540,136905372336297),(1541,1121514518809747640),(1542,127557711626329),(1543,12885770273),(1544,86871082803233),(1545,8892199938323725557814),(1546,1080977172481056822),(1547,7121262966551994310710),(1548,1425454),(1549,3506207),(1550,9150454358654328373421),(1551,128106460790951),(1552,927827294809628700),(1553,869298094457921712),(1554,1121528811319795872),(1555,30225396227355194209665034),(1556,111829881547431942942285874),(1557,16175112368),(1558,1040455772763971750),(1559,203417369329699),(1560,12349530247),(1561,131955220496465),(1562,75264635363083714307678375),(1563,864776894657339417),(1564,13355951674954057736271),(1565,1121530463808970936),(1566,6789226074074862731402),(1567,113811198722078),(1568,10604380193),(1569,136904701386921),(1570,58337459954917691727519774),(1571,12987624852554332733472),(1572,1117019159009247337),(1573,1116991675178483832),(1574,1080977170870444062),(1575,869298093920862241),(1576,117655865303126),(1577,13355924648408021327914),(1578,711654513434615946),(1579,8412584596255299461288),(1580,1121528811319910573),(1581,1121502421430042769),(1582,86447346507248549999083611),(1583,13651113095330339184727),(1584,1116991675178483829),(1585,124806650757288),(1586,74962256293718160435437736),(1587,1026921332368310440),(1588,131955757547609),(1589,8412526040113757872262),(1590,106115221545133),(1591,16443400372),(1592,131949516464240),(1593,14020606473187311190094),(1594,10469916765),(1595,7121289990348647784615),(1596,4169378535256933785622),(1597,30225912776724953459679272),(1598,1121502422705234089),(1599,13872496542763753201720),(1600,824258249020907659),(1601,8412584592956965920913),(1602,846774597890318483),(1603,869292596027170963),(1604,8412544060559849742471),(1605,18777373889420711876228171802628988962),(1606,10403110942),(1607,134704402981043),(1608,8486322008206566809616),(1609,616566683599667824452074586256),(1610,846777897297723539),(1611,968375087236792467),(1612,1040432681274720431),(1613,8523422683936205406358),(1614,66528171753532),(1615,792729752221999238),(1616,1040437628540108969),(1617,3894688163763383785316653089292428),(1618,1121531012960420020),(1619,136904768422068),(1620,1585329197348552721),(1621,824246153117777944),(1622,98967590600728),(1623,98967590600810),(1624,1026919682631098536),(1625,927840490828922958),(1626,8486430115490425069607),(1627,75264524642109965081100456),(1628,1035891143395270746),(1629,1504334223044632646),(1630,1035883993079472151),(1631,702641815480746077),(1632,68915413320611903751454753),(1633,10470162465),(1634,8486213872887242481687),(1635,6174670880),(1636,810742502202146832),(1637,1585333595462565913),(1638,1035926881885814886),(1639,1121523314097250473),(1640,9150620988537844391975),(1641,1040455773166362759),(1642,50029926801437),(1643,11437373169657520111647),(1644,869298093987979409),(1645,11806425149670160719904),(1646,11806208974138932191257),(1647,14362165337),(1648,16711983320),(1649,1035914782559445025),(1650,869298093920878737),(1651,927827845304074318),(1652,106114483224721),(1653,1824012830908153922),(1654,1837523629790265410),(1655,3948017612972643049489),(1656,13872915380277273608248),(1657,117658213883932),(1658,963856642323038294),(1659,931042135182631542382517485616),(1660,1914089222441812010),(1661,810745250980306975),(1662,1040455773099507878),(1663,96218744242310),(1664,7895922621109853274198),(1665,9187564043776405405867),(1666,8892294512816187367510),(1667,117570471175457090184601610),(1668,869298093920854161),(1669,1085473625216540847),(1670,117657408552993),(1671,6040526935),(1672,891425031574052344718489354278),(1673,1080925486911315991),(1674,1121502422705283232),(1675,208914994651196),(1676,64684652639368610373615632),(1677,1080977170736316504),(1678,963875885588070457),(1679,8855473083357954695207),(1680,517972787932512298),(1681,1010267275345448851108805279782),(1682,487304290122605574901487157182466651111458),(1683,1085495066498539680),(1684,13651135613328006242354),(1685,100061464150048),(1686,16643981405),(1687,851280396406726710),(1688,8855473083357954695210),(1689,1080949679992610849),(1690,1116979577060073505),(1691,75264229273503114548084790),(1692,188022327369750),(1693,11806208971389213605905),(1694,927827290380312637),(1695,1121528813870096557),(1696,353),(1697,134705006960819),(1698,113255738122257),(1699,1585380324437917713),(1700,1121530462466654392),(1701,508942496047685664),(1702,136353267228750),(1703,50032946708506),(1704,409875396994261017),(1705,4464621008333423632416),(1706,1585403422101864480),(1708,792356585258722879859044245536),(1710,9664438288),(1711,995410430440046736),(1712,96722920708922994317451296),(1713,1080949679992332315),(1715,123617129618057371784257570),(1717,1085497268139008167),(1718,792372905794208187097280798752),(1719,1121528813870317752),(1720,963870381855465495),(1721,136128068440738034159215693611858126782470),(1724,247616118039010515035940519970),(1727,9187451442787450806451),(1731,13208332681419566997542),(1732,851272699154243614),(1733,131955220652110),(1734,9150512902143969075257),(1735,74960116241692341310070841),(1737,1080962878159519856),(1738,152463948567078497995445275019153089290274),(1740,132506721951920),(1741,868445),(1743,864776896603971648),(1746,1026919682966642856),(1747,108203104088588605979025455),(1748,113648177709826064551591992),(1750,1080963428250927248),(1751,131954281152545),(1752,12885172255),(1753,98967590600794),(1755,1116958684124274711),(1759,508958440845598752),(1761,869298093786652817),(1762,810742502202245153),(1767,1121502421430018193),(1768,1121502422369706153),(1770,126450683027543),(1772,761880),(1773,9664438305),(1775,131951865233441),(1776,14020606473185700462652),(1779,869295894763380881),(1783,66498041350774506225090708),(1786,136905372475561),(1794,118207566995527),(1795,113259362271313),(1801,123314603015261730619539481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b2474c37111d1 0xdc402048ad86e2 0x2fd61b88bf48083 0x1f1a568c37115a1) (w 0xdc42d847c786e2 0x355e1b88dbe8b63 0x53a57ac37115e9 0x14bc652414f86e2)) (q (w 0x14ec58243719876 0x1f4e17287d2960b 0x1dda652c68908c1 0x242244ecac7113a) (w 0x4fc38a4909827e 0x356e1b18462958f 0x2daa6b2c021036d 0x87a6b4c2e705ca))) (q (q (w 0x107453740898112 0x3442537c81b103a 0x7c31d4d758326 0x213642683e48c77) (w 0x19926bbc4ad108d 0xba26bdc4870916 0x293c5e44d7d8522 0x195c2704a4f8a5e)) (q (w 0x6c41be862c8caf 0x9b61368c9686fb 0x15da4a6c0d51299 0x1a6436384df078a) (w 0x3745894c9787f2 0xfbc25584de9627 0x360e23485ca9b03 0x3826c2c2711909)))) (q (q (q (w 0x1d326c8c0050016 0x1a642704d9782ae 0x4a41f98d9d90f6 0x10dc04b865c9b43) (w 0x5c0df8b449b47 0x84c108808f0066 0x184c2fb8129024e 0x28e449e4b4584fa)) (q (w 0x17b249ecced0bde 0x84404780170066 0x18a409481270426 0x80c4f2462990f6) (w 0x195c4ae4203945a 0x4140ad81328caf 0x14ae0e3852a92bb 0x19641958b450651))) (q (q (w 0x19642fb8d6c945b 0x15c0288666968b 0x35066a084da9adb 0x11f46a04dab87da) (w 0x5546b687289a83 0x20c66c4db58e9a 0x2a842ee4db9822e 0x1bbc6d585191b77)) (q (w 0x2be443682cb1156 0x95c6e786fb10e2 0xc0418d831916c2 0x35dc02f88291b72) (w 0x28441c87ef17f2 0x36d4069809b01a2 0x4d43a681550e52 0x1d326cbcd97100a))))) (q (q (q (q (w 0x365e6cb876d0296 0x365c3c681430e99 0x4cc0808d6c9b2f 0x52c3c687290eda) (w 0x365c3a6814302aa 0x184c2ef4d97826a 0x27ca6dac12b1b57 0x191c66b4db9923a)) (q (w 0x36fe32c85de9b7b 0x211a6e0c1d705fd 0x8844404dc79466 0x138449783e49b93) (w 0x2fc43a6492f87e6 0x18342f88cd69b97 0xc9c0de8a389b9b 0x2b843fc4dd38656))) (q (q (w 0x1b403381769baf 0x378e05f87389bbb 0xada6f2c041100d 0x6b428b4de985c6) (w 0x37b620e86cc9bd7 0x12926f8c68901cd 0x229c39a4df3883a 0x37de1098c188e6b)) (q (w 0x1dd2483c90708bd 0x2764248890313d6 0x27ae34a8be28eeb 0x10a24bcc1f512f1) (w 0x14e42c34be597ca 0x2a7657c8a9c9bf3 0x118a250c41d0941 0xfb46634dfb883a)))) (q (q (q (w 0x36fe6df83269bfb 0x1c020a9c15317e9 0x38062c88dff8dae 0x190605e81410c81) (w 0x380e2bc8af90d8d 0xe5650d83950a21 0x1fd21b0c3610a0d 0x2fc22f4a1b9b1a)) (q (w 0x25644694e098906 0x2542469c703153a 0x1a242314e0b827e 0x383e6dc85d89c1b) (w 0x2a72708c0cd1189 0x2d8c4f94e15845a 0x12942658d7296c7 0xd7449884b30962))) (q (q (w 0x28dc4f9870f06ca 0x13bc562435d8756 0x5c42a94d7389ea 0xd041ae4e1782da) (w 0x385c20e8a371ae6 0xd761d589f30d5e 0x34226b9c0f71469 0x25043fb4d098626)) (q (w 0x386647987029c2f 0xbfa70dc40b0b09 0xa3c14281170086 0x50c3af877f020a) (w 0x92c19c873f0296 0x10e09a89c1061e 0xc4c3af814b0e7d 0x10c3d182570676)))))) (q (q (q (q (q (w 0x1c0a021c13519d2 0x259c3fb45518aa2 0xc4c5b740438086 0x10e0218d0c92cf) (w 0x1e42686c4ad09b9 0x7dc2ee4e1d8756 0x2c2e1468b0a9c3f 0x388618783110f45)) (q (w 0x170e2e18d7d0b95 0x1c0a6bec2e5066d 0x155c7074e238d7e 0x25de4bb8a9c9c1f) (w 0x1dfc712c89d12a1 0x25de02189769c4f 0x359410f4e298fc2 0x38ae45387029acb))) (q (q (w 0xce2716c0f71189 0x27c60af89f11c42 0x137a717c6470bbd 0x8b44bb4e139c26) (w 0x12b45a349778f92 0x1c6c654882c9c63 0x1a644bb87f713e2 0x25de3f0804315f2)) (q (w 0x25dc3bf80431c49 0x27c6055827292ef 0x3462719c40509bd 0x2aba68cc221045e) (w 0x38d65e484e90396 0x2d943238d191221 0xaf43e487e10bbe 0x3464713491192ee)))) (q (q (q (w 0x20d2713c7c90086 0x25644bb8e350dce 0x20cc71386e78e06 0x389e3e487e1033a) (w 0x3044df49119222 0xaa42ba826504ce 0x25642ab8833054a 0x20d441c86e70c8e)) (q (w 0x20bc48885df0e06 0xaf43e487e11016 0x306713873f12ee 0x2274373ce2f0551) (w 0x1f8471380c11a32 0x3064bb82bd0f92 0x20ec41c88d113a5 0xcb41978e21178a))) (q (q (w 0x3064bb82bd0182 0xaf40608e150fed 0x30602187c912ee 0x22a2197c3f309c1) (w 0x257444e48d186b6 0x1d7c38d82a9016e 0x177c4ef82390c8e 0x347457c864f153a)) (q (w 0x24463f080430fee 0x2274082815d0265 0x18438d4977816e 0x12ec5a38e331036) (w 0xaa44bb875f0086 0x17c448880c10fc2 0x25de46188f10e02 0x8841258b55134d))))) (q (q (q (q (w 0xaf441a866b066e 0x2be44ac86ef12ee 0x19ae48880c10e06 0x2a52488c1270efd) (w 0x20e441a883b095a 0x25de57c86ef105a 0x1e8c0f1823f043d 0x2ac42cb8a7d05ca)) (q (w 0x155c4bb8c7d095a 0x30457c882d0d8e 0x25de41a866b0326 0x184433581931711) (w 0x306060820b12ee 0x1382308ce131401 0x2aea4bbc3ff0916 0x25dc49e49bf8472))) (q (q (w 0x374c11b82330c22 0x155c39f82c517e2 0x10c40587a1105e 0x3043fb866b0fc2) (w 0x2be437786990c9e 0x42c48840c1906a 0x28fa119c04301e2 0x71452d46118086)) (q (w 0x1dfc0868d008cd7 0x88410b864105fe 0xb941428b870fee 0x19060c9818b1616) (w 0x144468283e913c9 0x1cfa488c83b0a5e 0x287c55b89110c82 0x144c28880290b8a)))) (q (q (q (w 0x299a320c83b0a5e 0x16fc1488ab91222 0x2bc45c345bf9076 0x16fc6b78b070316) (w 0x14bc28987e10c82 0x16fe06088371076 0x8841268a3f0fed 0x20dc3f080430c83)) (q (w 0x33d417f49118182 0xa943af830104c6 0x196432389df064e 0x1fdc48a85b70dd2) (w 0x24f62d687e10086 0x98c17f823314a5 0x191c10f8193054a 0xaf42db86e90c26))) (q (q (w 0x1f8449e8e211256 0x20dc10f81930042 0xfa41ca42338182 0x8cc28c85870a22) (w 0x190406088370b5e 0x30441b87e10086 0x22c42568b8a8467 0x16b4021892b057a)) (q (w 0x1ba657c88ae8c83 0x20b2457c5ad122a 0x146445782f50c82 0x8cc0f18911170e) (w 0x30441b85bf18a2 0x7345c483368467 0x78c0978b8703a6 0x2e1a2dfc24d0b5a))))))) (q (q (q (q (q (q (w 0x19066b28089030a 0x20dc2df8911849a 0x146445745bf8182 0x30441b81e3170e) (w 0x190606088370c82 0x1fdc32082210c21 0x16fe11987e10b7e 0x164435c829d1a21)) (q (w 0x229c36b82c31472 0x1c0c3808a9d1102 0x1e84417883509ca 0xa7611088330086) (w 0x30441b8c091ac9 0x1dfc1d788ea8c23 0x99c0be81290bd6 0x6c0cc855d0546))) (q (q (w 0x9d4284854f0b22 0x229c35f86d70a0e 0x1c0428c87a30c26 0x139469085df0e06) (w 0x78c41a8b871812 0x1fdc14e861103ae 0x10c40587a1105e 0x30441b88390fc2)) (q (w 0x16fc41d82331066 0x35a471083368333 0x93441881e31812 0x20ec0cc829d9222) (w 0x8cc06088370b7e 0x30414e88368333 0xebe6fe8584853b 0x1afc2a785550b9e)))) (q (q (q (w 0x75c41a84e50e06 0x30441b80430c22 0x16fe2cc883b1066 0x17442a68c7b0a9d) (w 0x2a7444086bf0586 0x88441a84e50e06 0x20ec14e87f70b7e 0x20cc0cc85990b3e)) (q (w 0x1f84021882f0466 0x666274820b1072 0x160411085191115 0xb2c44d42338b0a) (w 0x16fe1638dbe853b 0x20b2308c3ed1141 0xfb40218cc7095a 0x20c611082108c83))) (q (q (w 0xb94445ccf11075 0x1e8c7108337057a 0xcdc628897291d7 0x23ac29d81d31076) (w 0x314445748eb8a32 0x15542be88ea915f 0x1b24211882c91d7 0x25b465b82671076)) (q (w 0x243c0ca819b1066 0x20c43d182750426 0x20bc110825304b2 0x30441b87e11016) (w 0x177c2fb84e91072 0x6643e487010dae 0x139449c888a8337 0xaf441683ab0a9a))))) (q (q (q (q (w 0x14642aa88eb14ea 0x20dc0cd85870b0a 0x20d432088390182 0x1afc57c86ef0dbe) (w 0x20ea0cdc81b0e06 0x14644578da71272 0x1f2441c80c10fc2 0x1e8e0cc8703114e)) (q (w 0x1e8c2c382211c51 0x20dc41a819b0fee 0x2f220cdc6410182 0x2b5c1a68a0b15e2) (w 0x20dc2c3819b141e 0x16da0cdc6410182 0x20ec57c86df116a 0x20ec28c87e118a2))) (q (q (w 0x30441b819b0a5e 0x20d47158da68183 0x146406088331072 0x6643e487e10336) (w 0x6661d585508183 0x49c09480c901e5 0x66e6d5812681e7 0xcda2a8c4ad198d)) (q (w 0xc545b546418626 0x284c3ed47a3862e 0x1f864a18ad08f93 0x20c620e83ab0949) (w 0x222e3f187df0fd6 0x1e043c488310f19 0x36e42ee48af8efa 0x23ae50887fe916b)))) (q (q (q (w 0x244623b847b0cc9 0x3692375ce190dd5 0x73e19d8339039e 0x11fc270891b15c1) (w 0x246e25d8cc6922b 0x230a49cc2391101 0x348249ec363194a 0x166437949738756)) (q (w 0x364c14682b692ef 0x28060d1885518ce 0xadc1318b3b0f9d 0x1b5c32c8327057a) (w 0x34cc18087010bbe 0x280418883171006 0x1bd441b4a01835a 0x11d424186ad0dae))) (q (q (w 0x21bc34e874b0e02 0x364c15b82dd057a 0x1bd6436885518ce 0xab459d8dff0f9d) (w 0x1bd40f182ff04c6 0x68c436886709ca 0x1bd650081ad10c2 0x1b341ad87d1106d)) (q (w 0x19fa3e8c8a91bda 0x1f42500c1070212 0x64c4228867096a 0x28043b580f110c2) (w 0x6b443681ab0dea 0x1f4663b8c948deb 0x364a507c6f50571 0xa3410f8b9103fe)))))) (q (q (q (q (q (w 0x200c0a28a9c9427 0x14c1108b690e4e 0xaf40058855043e 0xaec13580630f16) (w 0x296e37a81e7141e 0x288637a8a210245 0x87c53ec2211539 0x1a43c58145057a)) (q (w 0x283c37a80590e4e 0x200c52d82710cfe 0x1b5c5544a219442 0x13a45bf870110c2) (w 0x296c138867f04c6 0x78c5104a5b90de 0x283c52d82e31b26 0x1bd637a82bb04d6))) (q (q (w 0x1e2c507c14112a1 0x1bd405b88031443 0x18c33f42df85be 0x296e37a80d101ae) (w 0xb7e6c9874b05be 0x9865fe805304c1 0x1d2c05b80d11441 0xbfa510c6f51006)) (q (w 0x28840c181e70076 0xa3437a82af003e 0x315216dc2df05b6 0xbfc0988a010076) (w 0xabc1588a13003e 0xb6e16d81e30dea 0x1e2c16fc14512a1 0x19fc02980630e4e)))) (q (q (q (w 0x7c16d80b7192a 0x102500c8030dea 0x280417982b5035a 0xb6c37a801f0246) (w 0x5043a54a0190de 0xb6c10e8a968283 0x280650086f503ce 0x2662509c35d1089)) (q (w 0x1c0449e86ad08ea 0x1bd24ccc36309ca 0x10744224a21803e 0x21842cb84e5158a) (w 0x2d0c15a81ad186a 0x280416d86f51442 0x19fa500c86710da 0x20da510c0d501ba))) (q (q (w 0x280637a8a211402 0x1c9c3c582df1005 0x215410f805316d2 0x1bd405b81e70016) (w 0xad41358a5b1402 0x1c2c4a842df85b6 0x86c02982ff0f46 0x79c05b88550076)) (q (w 0x1bd4159878b1402 0x296c40182df0346 0xc3c10d8c228deb 0x68c37a8c6d1b26) (w 0x1fe216dc2db05be 0x12d43b4413b8276 0x154e711855285bf 0x39c2308d710f01))))) (q (q (q (q (w 0x1c2e54e87788deb 0x83a500c2ed066d 0x263419e4a21845a 0x16ba4c6c2e11546) (w 0x15344094a5b8492 0x14fa54bc343068e 0x23843a64aa3873e 0x21e41cd4aa98f1a)) (q (w 0xabc0e88ab48737 0x28ac0704a6d94da 0x320c03b8c6f0d1a 0x1bb453a8c6d16ee) (w 0x9ac1388a3114da 0x1de1578953003e 0x384234862d0d19 0x9c43768c6d16ee))) (q (q (w 0x254c00f82b304d6 0x2ad203bc077055e 0x1de03b82af1ba2 0x9ac65381d117f9) (w 0x1c32346c2b3055e 0x1d443c4877d0bc6 0x2e542bc45e38ef2 0x178c094860f12b2)) (q (w 0x2f2408e85191762 0x8840ff82db02ca 0x2dc559837104c2 0x2cac03380390076) (w 0x35fa0b2c05300c6 0x329c29f834f073e 0xe7e157826184d6 0x87c12189530dd9)))) (q (q (q (w 0x9c43468165073e 0x79c15982af04d6 0x1bb203bc06300ee 0x237c10f81658486) (w 0x1394700439f84d6 0x183e1f987b68bc7 0x1dfc3c389990f11 0x237e268868d8f1a)) (q (w 0x20944118c291035 0xcf2518c81d1052 0x4d4620894f1906 0x2ad66a18d4894db) (w 0x1e243be8a650f15 0x1a36346877c9577 0x269a568c47f0e11 0xabc6184b55845a))) (q (q (w 0x1c460c4b699736 0x12d45e38a1880e3 0x28663c0878b0ea2 0x30d63c58bc70ae9) (w 0x1fda628c3631bf5 0x8b43bc4c559bae 0x108c0cb4c778f16 0x16442ca85090b3e)) (q (w 0x1e0c3bd894b0f02 0x1c0c36a88a70f1a 0x7941cf8c1913e6 0x14ec3c386ed03d6) (w 0x98c65383710a32 0x2da401782b304d6 0xe7a4a5c2af12a6 0x12440704c7b83ce)))))))) (q (q (q (q (q (q (q (w 0x211c4bd88429907 0x1db44bd8768994b 0x2102678cca501ee 0x1b54678876701ee) (w 0x2542678c9f3118a 0x275c4a580b7141a 0x2da44a98c7b06e2 0x252e13582b3055e)) (q (w 0x11566a18455191d 0x320c1a982551945 0x252c02284550b8e 0x275c37682fb161e) (w 0x9c465383710a76 0x254c63d800504d6 0x9561598b69055e 0x125455a844f023d))) (q (q (w 0x43406d8317008a 0x1bb429c8b6904aa 0xabc4a98ca70a76 0x330c4ea449584d6) (w 0x95429ccbb100a2 0x125624a847516d2 0x252e49e893f08bd 0x2ad60218e170ebd)) (q (w 0x2fe44cc893f0b25 0x1b5c5188ab517ee 0x98c11085390e02 0xacc63d89d7016e) (w 0x254c5b4825501b6 0x171c2cb826b06e2 0x1bca29cc2af092a 0x26662cb85850aaa)))) (q (q (q (w 0x12542e385391762 0x2da412a82af00ca 0x2da412a806517a2 0xabc24a85c7191e) (w 0xc5c02284548a73 0x275c028853893af 0x14ec37684950b8e 0xabc4a9826b194e)) (q (w 0x9565b48255021a 0x20da24ac06516d1 0x28c44a580431aae 0x230c38086890dae) (w 0x31a45328cde8a73 0x1b1c5188c0d0a32 0x14e43808af90dae 0x1405b84e9171a))) (q (q (w 0x2da412a849501b6 0x125613182af0566 0x14e62c9841d1949 0x1df22c9ca251039) (w 0x12bc663494b99e2 0x1de03b8b6893af 0x29b2217c447085d 0x28961578953092a)) (q (w 0x1e2c43386911089 0x29b623a89d48d23 0x129c6a18ab58b8e 0x2d2587c2af144a) (w 0x115408f85c7089e 0x1a3205ac26b04e2 0x171c223846d12a2 0x2d40238c8306b2))))) (q (q (q (q (w 0x254c05b82710212 0xe0c5878a25092a 0x2da4002853d0a6e 0x111e157826b194e) (w 0x2c1c4a5846d11bd 0x2ec455a859718de 0x14dc29e8383088e 0x2da400280b704c6)) (q (w 0xabc6538a25092a 0x9fc6b1444784d6 0x113e6268a1884ff 0x9fe13f8c790d21) (w 0x3dc63985f90249 0x113c13f881d0eba 0x22142e385971762 0x38428b8519016e))) (q (q (w 0x49600284e9194e 0x49408480450169 0x2c3c22386ed04c2 0x2da4159826b04e2) (w 0xabc4a9849504aa 0x2d2c4134045944a 0x2b9c21785c6816b 0x1161798044824b)) (q (w 0x38213fcbe9198d 0xcdc0e882610c8a 0x9540028ca705e6 0xacc5b48495008a) (w 0x986138826b055e 0x2be44a886c71869 0x2dc02a899d0567 0x329c28c8a2516d2)))) (q (q (q (w 0x98460c826b055e 0x95403b8045092a 0xb8c29d8ca6808b 0xae464d8b3a80ef) (w 0x9ac37682e300ee 0x16643744077808a 0x31a41f98bf284ab 0x1b5c46e87ce84c3)) (q (w 0x9ae381870112b2 0xf92157c4ad19dd 0xe3c295444787ee 0x11563ec8c18889f) (w 0x118224acb55134e 0x240a29ec47f0186 0x11415c446988d2 0x19161708bef0bf3))) (q (q (w 0x30ec58187cd06ad 0x24ac20184e91396 0x125c635830f1846 0x316403b8c89056e) (w 0xd5e17089530c8a 0x1fdc4028c290ff1 0x2012201c8010ffe 0x125e40087ff0bc6)) (q (w 0x13722f1c47d1119 0x17e415a468d88fa 0x1a4629d85868bf3 0x69e0d382e30bf1) (w 0x1d22104c4fb0411 0x43434b46e98296 0x1f360038a488d2f 0xe6a3ecc1011485)))))) (q (q (q (q (q (w 0x2ac237439b9856 0x19ae278866a911b 0x368a46ec1431aa1 0x115c37a48df868a) (w 0x10661a284188deb 0xca2481cce11369 0x21ee094887b0c9e 0x102234c02708d1)) (q (w 0x16b445640418b5a 0xdc60c58370915b 0x16c2446c0a31119 0x16b450245b18b5a) (w 0x138e25684e29297 0x2e2a135c5ad04d5 0x263c3bb495388fa 0x26d6111866a931f))) (q (q (w 0x2d6a4e5c0cd1ab5 0x18dc11e4a0596fe 0x81c00e423d8c2e 0xe408e401d840a) (w 0x185e0c985f8840b 0x2d7c22982d70569 0x114e09182e10b5a 0x48c3dd8aad061e)) (q (w 0x1eee0c38a228c6f 0x191250cc6450245 0x1712322c123035a 0x1f440b94a259546) (w 0xb845e68a23052a 0x28640d581230c8a 0x246c679464580e2 0x279c51147d19142)))) (q (q (q (w 0x48c1708c9293cf 0x114c64081629447 0x288c0f38c6d0346 0xb842fc898d0c8a) (w 0x18c32244538246 0x17e45e6845313ce 0x18da229c12305c2 0x17e403881a30496)) (q (w 0xb86229812305c2 0xb8450c81ad00e1 0x1c41ab812280e3 0x228422689d480e3) (w 0x1b5429c893e8247 0x11fc6ec42e196c6 0x34321abc4e109be 0x2f43f1444d9316))) (q (q (w 0x12408f44538e82 0x18de18989c48a73 0x7260d981c906e5 0x19162998d6b0a25) (w 0x24fe59281d10b5d 0x262e003800b00e5 0x331a4c6cb9f0fc5 0x25424f3c14707ea)) (q (w 0x34d44034a19817a 0x290e4c7878e9447 0x1fb440182c710dd 0x1e1c63f878e9493) (w 0x1e2c11c870c9547 0x49a55ac779155b 0x184c4704b0f9b3a 0x1d3c0a18d550d4a))))) (q (q (q (q (w 0x2cee256881c964b 0x5925a5c7ab0cd5 0xd8c22e41658492 0x2934168832a96bf) (w 0xd2c32f866502fa 0x15d41f98d8a96d3 0x5544504b9f8af2 0x1fa40668786979b)) (q (w 0x200c1f987f497a3 0x112e225845097df 0x2f42228c2490d21 0x117c22e89811772) (w 0x2202348c45d0d3e 0xfc4676469f9336 0x8ea4c0c4dd09c2 0xfc41f98ced1c3e))) (q (q (w 0x29740fb85e88477 0xca419381c30bba 0x2ee61c88cec83ef 0x2fde39782d50f1d) (w 0x44a606c0db0e5d 0xc4c5f54113871a 0x33944a74c23929e 0x2202611cc23026a)) (q (w 0x10742154c59955a 0x1fac4c4886a8857 0x23cc1f349899002 0xeac1f14c6b8e06) (w 0x1f8638387e098e7 0x31e63a082c50ff1 0x31ee3fc81450e39 0x1d0262ccc590ef1)))) (q (q (q (w 0x20b43fc884910fa 0xc9c66d8a4890fb 0x2ccc3ea87569903 0x323e11685769907) (w 0x1d62489c9130a0d 0xb2c16a875700e2 0x326e03c80ac9927 0x2efa649cc930e59)) (q (w 0xf042a64bbf85ca 0x6fc28443bb8776 0xf444f241bf838e 0x25fc6fc43c191c6) (w 0x22ec2bc48e386b2 0x1ce21c9c3910726 0x1faa45dc72d02a2 0x11f44504bbd977a))) (q (q (w 0x1fd44b98800994b 0x1ffc3178c1900de 0x336e35c852c92e7 0x17bc2568599133e) (w 0x163c17f82650602 0x11cc20a80ab0b2a 0x22a40e2838b06b6 0x1e643fd84e51b4e)) (q (w 0x18bc48781ed033a 0x27cc36a8af90dde 0x1f6c60c87010d5a 0x23da678c7ff1002) (w 0x2fee31d8cf117f6 0x230c1ad867707cd 0x33d61d58b3f19e3 0x340600589271002))))))) (q (q (q (q (q (q (w 0x200c24689e5100d 0x29a434c8b4713aa 0x21c0428af90e72 0x4d43fa807512ba) (w 0x2de65bc8d058266 0x2fee31d8bfb1a02 0x19dc24f8e0507cd 0x27cc46184ad1262)) (q (w 0x1bc3fa88010756 0x145a5fdcbfb1a03 0x13a41d5897319e2 0x1bc10e87f51002) (w 0x2de43ff497383ae 0xf44b98c190c5e 0x1f6c31d8bfb03ae 0x2de65d489b292e7))) (q (q (w 0x1b4427481e91a0a 0x5d43c98acb043a 0x1b464b9863b007a 0x201c69f84e31005) (w 0x26a45bc8c9d0fea 0x3404256830101b6 0xbfc1468b730ff2 0x20143c982710396)) (q (w 0x8406d84e91002 0x200467a87f88397 0x72c5bcc92701b6 0x72c5648b788397) (w 0x1b443fc41cb81b6 0x72e06d88050396 0x782368cb8f18d5 0xeac36846258c4a)))) (q (q (q (w 0x1972368c7f91002 0x106c629803306ce 0xf9c1dd83870846 0x31cc38784e517c6) (w 0x1c0c35f88f30756 0x369a32ec8c30d2a 0x5245794b798a36 0x2e3e1fa8bcc95e7)) (q (w 0x2f36401899d134d 0x4aa5fdcd9f1bd9 0x1bfc04a812b818e 0x9ec03587790996) (w 0x100c3fc841d158a 0x1b5450e87ff09ca 0x230c4f985f50d2a 0x1fcc14d880509d2))) (q (q (w 0x1fdc47b80130f32 0x1e3204ac0711002 0x28b250ec817145a 0x16642c84cf18456) (w 0x1c40358b2a99eb 0xdd41ce89d89a03 0x2b4a1cec53f069a 0x141a68375076a)) (q (w 0x16142b283b486eb 0x1c6a569c0051406 0x230c5fa88f106ae 0x1b460c4d0587da) (w 0x29f45698d051a33 0xdd42a082dd0012 0x13e40028007012a 0xdf468081d3057a))))) (q (q (q (q (w 0x261be81d3073a 0x20443d6884b19e1 0x317c41743758e46 0x13d4277883d10ae) (w 0x260048c30873b 0x20be38e8d290e55 0x2a8a569cc7b0f01 0x146c67b4aa392e2)) (q (w 0x2a8c0a2872b0e46 0x26746808a9c9863 0x14003809500e2 0x365a62fcd19057a) (w 0x196454e83251862 0x2be436f86c70bbe 0xb8617089f2864b 0x1e84678806b0efd))) (q (q (w 0x1c6c02187a19016 0x30640028007012a 0x27cc36a839d0bbe 0x30a43924c3180da) (w 0x5145f04c7b8e46 0x2b4c20e859518f6 0x1e04614878895a7 0x1ec45164be18f0e)) (q (w 0xdd61ba8c291026 0x1e944068cf10e39 0x1ac5698be106ea 0x2544cd8c191862) (w 0xe742ef8005000e 0x1c403689f30daa 0x1ac50e437586fa 0x30641ba87b91b2e)))) (q (q (q (w 0x1400380951336 0x27cc36a839d0bbe 0x9415a437580da 0x317c1ba8263056e) (w 0xad66808610804b 0x1ef4678806b0f1d 0xad423e88190e56 0x177c0028007012a)) (q (w 0x34044f986d5073a 0xad43d0871a856b 0x177c4f986d5073a 0x34040028007012a) (w 0x329c15e8d04856b 0x25468082b5173a 0x7c0048005000e 0x16041e583b4812b))) (q (q (w 0x1460c80951406 0x2603680250012 0xae415d81d318cd 0x266c54e402589f2) (w 0x2602d8008812b 0x26ba02dc68908bd 0x2458980dd15ce 0x37426442b5800e)) (q (w 0xdd64bf835481bb 0xdf611688d31141 0x1e8628981d30a85 0x1a6426d856f12ed) (w 0x274c3b7456f95f2 0xa9c049842491a7 0x1c413c87570d92 0x28e40f987590bde)))))) (q (q (q (q (q (w 0x2a240c88e0f0f6e 0x177c38086470dae 0x1b7c2db8c7f0a4e 0x247c353867b15f2) (w 0x12242698ced19d6 0x12e464988d308fa 0x1d4c3b184ad096e 0x6463b785990eb6)) (q (w 0x2e5c57c856f15dd 0x6463b785990322 0x15be64989b70e59 0x1a9e39282391001) (w 0x3645ab81550021 0x318c466472d81a6 0x2bc45ac475385ae 0x234e5288b588ec7))) (q (q (w 0x172a4cdc0bd0e9d 0x3a4d7c53b15b6 0x2eb218dc3190636 0x13a43168b8d004e) (w 0x170e44285c28c5b 0x264a50ec55d1585 0xcc462b499387da 0x29460ae8ba08663)) (q (w 0x1ec2338c6711329 0x2a260b6817118a6 0x1042569c1cd1711 0x13a41a88b0307d2) (w 0xbbc0c281e31aca 0xf445318c6d010e 0x1c42c18587170e 0x1e344b8854495b7)))) (q (q (q (w 0x294a577c7891276 0x1132578c10705fa 0x2c943f8444d891a 0x1cf2592c6a300da) (w 0x1c243998cef00da 0x12b4592844d0e92 0x30423a8ae8964b 0x1d342cc89531716)) (q (w 0x2d62574c4ad089a 0x22c43434b89843a 0x21c405e8b890182 0x224c574874f0fe2) (w 0x1a1e27484ad164a 0x1a1c3c7844d0e5d 0x342c57882ff03ce 0x74c17782ed025e))) (q (q (w 0x58c189892b057a 0x4d456d851900e2 0x1bc09a88928d0f 0x78c6b446878d0e) (w 0x14bc1988d651256 0x30ac03886871812 0x74c5b5468795b6 0x30ac19e89c114c6)) (q (w 0x113412a874c9127 0x1e3c05e8e2c889b 0x11343a787f10ede 0x146461580711ad2) (w 0x1a1c0af8d09026a 0x113656d8893057a 0x78c177852f0111 0x113656d8071089a))))) (q (q (q (q (w 0x21c2c285551169 0x2ec4226892b0602 0x2b6c44986871a12 0x1a1e03386a2889b) (w 0x2cc245ac61d10e1 0x28643f74adb88fa 0x178250cc74d00e2 0x23400a817d03b2)) (q (w 0xaa432f891f0422 0x9ec29380ed01de 0x11041ff83f90ae2 0x22ac2fb86010c8e) (w 0x275445089fb053a 0x21c424682cb0bbe 0x1fbc42b88170f72 0x2363eb874d00e2))) (q (q (w 0x38cc414805f0e51 0x3b646188f1168e 0x20a2077cb531ad9 0x20e45fc8d5700be) (w 0x2af20ecc15f01de 0x243c2bc865f0056 0x122c21d8c9700fe 0xae465822f080a)) (q (w 0x3b401581d90e51 0x2be42fe88f112b2 0x205c2ef88c30e06 0x1d3403887ef10ae) (w 0xae2d68a190f1a 0x2363eb886d011a 0x434333806b0245 0x3bc0998b53020a)))) (q (q (q (w 0x1ca420288a081db 0x21c424680ed02be 0x2dc06188390056 0x1fbc50c878d011a) (w 0x1f5c436874d00e2 0x23668a81ce8057 0x2a1a015cd970055 0x1fbc6b9876d0626)) (q (w 0x177c309884700e2 0x3be18985fe81db 0x96c02f80ed0f19 0x151c48940ed8e9a) (w 0x1604110851916ca 0x218c2aa819d0b0a 0x13a44348ae30db2 0xfec5fc84871072))) (q (q (w 0x1ab448e88710802 0x27cc30e8cc713aa 0x1fbc42b88170e02 0x37f41ee874d00e2) (w 0xac3eb80ed0e52 0x3b66cb8847095a 0x137a0ecc0bd09a1 0x22d2108ce07095a)) (q (w 0xe8463a895b05ce 0x84412d80ef19b2 0x23c46cb81d90f1a 0x211c07688291186) (w 0xac3a680710fde 0xe3c1f78b4a8057 0x228414181f30882 0x187454e889b1156))))))))) (q (q (q (q (q (q (q (q (w 0x55c40b87b91b7e 0x1d34246880505aa 0x4a20ecc82901db 0x9e41524211817a) (w 0x199443185ef033a 0x884111822713ca 0x122c2f883ed07de 0x2fc46df8871090e)) (q (w 0x3b44ea8701198e 0x21b442b88170f72 0x55c3eb82c51c2a 0x110601588050e9a) (w 0x28e437983050b49 0x8841138e1b0aaa 0x27545f88dbf090e 0x21b442b87b90c3a))) (q (q (w 0x55c3eb82c51c2a 0x1104414802b100a 0x11063a68847095a 0xac40281571465) (w 0x185c51045a5908e 0x193c64b8b6903de 0x2be415e82cd11fe 0x8b470a8d4b0e06)) (q (w 0x1f5c42b88170f72 0x121c015880502ae 0x17f624688710916 0x17fe6b781b50bf1) (w 0x80c3e680550301 0x26bc2ff82dd16c2 0x2c4c2fe886d0816 0x2fe4246883910e2)))) (q (q (q (w 0x1fbc3a685a508ea 0x28e46bd45a58882 0x29dc11381571a1a 0x205c3dc82bd0656) (w 0x20140ab87d710ae 0x2be432788c311e2 0x185c10745ff8056 0x1992107c7d703de)) (q (w 0x275445084a907e2 0x230c4788d811af6 0x88c10788808c03 0x1c0c47f88050fae) (w 0x28e453b420f8056 0x193c3dc85ef059a 0x205c42b860115f2 0x23c46c085ff041e))) (q (q (w 0x3b443888471186 0x1fbc2d288290ada 0x20143a681570882 0xb4454e40ed8056) (w 0x2fe42fe45ff844e 0x17fc076886d1aae 0x11043f785a51052 0x20143a681570fae)) (q (w 0xf1c04040ed8056 0x331c45080eb1af6 0x2752040c8c30bf6 0x10046bd865f096e) (w 0x17bc0be808107f6 0xb343f78871041e 0x2fd45f882bd05aa 0x55c42b88170f72))))) (q (q (q (q (w 0xac40287290456 0x123432b40818fae 0x1d32107c15705aa 0x1ca2040c0ed0102) (w 0x204168815717ea 0x20143eb874d01da 0x24c252402b8056 0x230c34a80f9118a)) (q (w 0x36fc30381128103 0x12ec46189f51236 0x44e034802a81db 0x1ca216ac06f0055) (w 0xb544148b8f00ba 0x199c069883917f2 0x44e015874d0226 0x44e08980630055))) (q (q (w 0x254216acd77198d 0x44c3c680b71b2e 0xf1e126844c8227 0x1e32220c217170d) (w 0x1136015806f12a2 0xf922d2c3f31235 0x17f66ab83f308b6 0x181e101852f0729)) (q (w 0x36fa30bc15113ad 0x293451c8e0f0502 0x18762978d028503 0xd8c22d844d1051) (w 0x365c16a46579b2e 0x1d3651c85be85ab 0x2d2415c80290081 0x372c3f7402988e2)))) (q (q (q (w 0x2d842e3828b056e 0xaf401582430492 0x11d46cb8113153a 0x1b642ab88688573) (w 0x215c40b886d192e 0xe346cb8af90dde 0x171a3b6c2d509a6 0xaf41f682b91332)) (q (w 0x134c23a8d97153a 0xae62d6876d05aa 0x28fc41c80290fdd 0x11d415c887108fa) (w 0x44c54e82bd0056 0xa66cb8dc71b2e 0x5f467586d913a9 0x1ca4118840107f6))) (q (q (w 0x87c104806104ea 0x205c3dc8193037a 0x2be43778d9710ae 0x16142aa84510b5a) (w 0xfb401482210056 0x195c6e3411385aa 0x1ca421983fb13f2 0x113403088e30032)) (q (w 0xd6c1c383eb0796 0x215c1ee81130a16 0x1c043568d9710b2 0x14644f288630b0a) (w 0xb541f6802b0b0e 0x371a089c0290442 0x254405b847108ea 0x365c015805d0f1a)))))) (q (q (q (q (q (w 0x218c1ad83631072 0xfb4014822113ca 0xb540898e071052 0x7cc31a823a8573) (w 0x5c4b585e10bda 0x22c0938951006a 0x17413a86670f1a 0x2ff41f3820900b2)) (q (w 0x141c0c981bd043e 0x381c1fa82b90a16 0x218c28c81131052 0x11444f285850b0e) (w 0x82c42b88170f72 0x1bbc38086ad1b2e 0x17d438188f315f2 0x88416a83ed1186))) (q (q (w 0x2b22089c02b0052 0x1840ec41bd835a 0x21c42b6831d0056 0x12144ea41d98226) (w 0xfec0be8ceb0cbe 0xb3c11a82310802 0x1ca211dcaf90c9e 0x44c438823b03b2)) (q (w 0x215c6cb82d50052 0x1ca2014c7b9102e 0xfcc202882900c2 0xb54015802910da) (w 0x381c02e8aa88053 0x1fbc46185f50056 0xb54014880500e2 0x44c0378aa88227)))) (q (q (q (w 0xa440280710fde 0xa601588c30bea 0x279429783e90a21 0x44e0378b8c8057) (w 0x72e038879b0395 0x1ce424188b90ff1 0x2bec16e87f7100e 0xaf403881e716ea)) (q (w 0x25440308ac683b3 0x326450b81d88573 0xd6c01481ad05f2 0x1c43e184e91bd6) (w 0x1de4579895083b3 0x150c12780b700c6 0x76410f84e9127e 0xb5603887c3035a))) (q (q (w 0x1ce43bc84831211 0x60c06a80d10fee 0x90c38a8b7305aa 0xd6c4038543049e) (w 0x24fc0d6821f1bd6 0x1f0c0ec84e916fe 0xae43bc42d580e2 0x3540688b8d0e72)) (q (w 0x35605b81ad00e2 0x1c5415cc671088d 0x23dc03380530fea 0xb542d688e701aa) (w 0x239428c84ff0536 0x13a45bf8deb06b6 0x6b40ec821f0442 0x382a06ac0710f86))))) (q (q (q (q (w 0x2d643bc87f7017e 0x1ce415c87f500de 0x59412088030e2a 0x2d2448b828516e6) (w 0x87c49f822101aa 0x37ac28c835b03b2 0x6b43fe84e911ca 0x276a06ac0710f86)) (q (w 0x250c3fc81d98756 0x1c440087f70fea 0xb562cc8e0e8573 0x9346cc8c1d170d) (w 0x2344014444d80e2 0x38645b344d388e2 0x18d62728c388a17 0xf9232bc84d0251))) (q (q (w 0x135424f89dd06ca 0x199e23d84d908ee 0x12ae25484ab123d 0x14402b8ba10e65) (w 0x2f6c18e88bb0ce3 0xa236cc135097e 0x1b6636c873f083a 0x1a2434a866708bd)) (q (w 0x1ccc461808b0cee 0x4cc39f80b700ae 0x4d43a187310ce2 0x199e5ed805117b6) (w 0x40c08080570e65 0x22ec36c8bdb0cce 0x1cf2333c4bf063a 0x12fc5ed866700be)))) (q (q (q (w 0x32b2333c741097f 0x10fc0ea46d99b9e 0x16dc26c84d5090a 0x1b7c34c859913a6) (w 0x1cca0eacaf90dde 0x2fac5a9805700a2 0x19e41f2443f826a 0x19e6038896889b3)) (q (w 0x1ca63a580c30fd9 0x1cfe3a084831091 0x11862308463083a 0x29e4e680a709b9) (w 0x2a42231c1931791 0x27123b6c07109d2 0xe641ba478d80e2 0xcda1bac541069e))) (q (q (w 0x24142304399850a 0x4d419f8c408a83 0xcec4498d98867f 0x1f5e0f18c188f73) (w 0x66a3f7c5f5024d 0x1ff6085878f01e2 0x1e3c3fe81370edd 0x1e3a09bc1070216)) (q (w 0x1a1a3fec06f12a2 0x2b0c2a7468780da 0x9f42ab830909ca 0x212443580fb0d7e) (w 0xc940cd87031102 0xa40dd820b10b6 0x105c40381450442 0x1b4351885d026e))))))) (q (q (q (q (q (q (w 0x1cac037878f00ce 0x924437886500c2 0x87c0e88bc9043e 0x4fe09f874e8377) (w 0x1edc11c8641100d 0x1dbc1d183eb07da 0x17d435f813913c6 0x22a4461870306b6)) (q (w 0x2124435886f09ca 0x86c0e68865170e 0xa40dd8193034a 0x1bc030878f0e56) (w 0x12520ddc1851722 0x7ac0a28d3b07fa 0x21bc395859d0b3e 0x1842c88c4b100e))) (q (q (w 0x98c137841702ca 0xbfc3f88d65036e 0x1ef442d8819192a 0x13fc00381bb10ba) (w 0x196409b802909ca 0x1b1c38086d70bbe 0x1e8a0dbc86b15f2 0x5143b788810442)) (q (w 0x2174030872b0272 0xc042ef86131092 0x6dc0e6c935100e 0x266c3fe41b78376) (w 0x1fc4030872b028a 0x24d417988071932 0x5160db88650376 0x3344038d350ff9)))) (q (q (q (w 0xb4625883b18da 0x1fc45a180ab04de 0x21940a28c9505fe 0x2c00381bb036e) (w 0xbb20a2c121026e 0xbfa0dbc27104de 0x6ec0a281b7039a 0x1bc3c74137826e)) (q (w 0x212209bc687026e 0x2b120a2c86b0cea 0x1afc2a6870f0b9e 0x142a0dbc3ab0e06) (w 0x188c1b3862115ca 0xeac2a981df16a2 0x27a20ddc7010d5a 0x108c20d81bb0066))) (q (q (w 0x15342ad855d036e 0x1c0c2a986950d7e 0x139442483ab1186 0x2064432802910d6) (w 0x4dc415820b10b6 0x20ac1fa8144839b 0x174395806f03bf 0x16402986a2864b)) (q (w 0x1c46848c5c87fb 0xc9446185f51446 0x12560ef872b1092 0x247c387843513a9) (w 0x6407d85e10956 0x23cc2fa83e7024e 0x230c4a883f107de 0x216c40c81450e06))))) (q (q (q (q (w 0xeac192878f0f7a 0x22c415886b1092 0x12540ef872b07fa 0x2b2c4cd87f0828b) (w 0xc943c78db71076 0x1b43518137043a 0x1e3a036c14500ce 0x1e3c4a8872b027e)) (q (w 0xc940a2806100da 0x45c1eb8b1c80db 0x62c0838315015e 0x77e09a8b35027f) (w 0xf5e40082d51005 0xff63bc8aad0e15 0x2faa24acde30fed 0x48409a8db111ea))) (q (q (w 0x188633387388a17 0x1cca311cc231881 0x349c5c3464182aa 0x1e2c50988668ccf) (w 0x1c2e62488668d0f 0x12ce259855f0de5 0x200a095c0f90255 0x295c1f1455f91d6)) (q (w 0x201656685ca8ffb 0x37da40bcbcf0f1d 0x29a45f1482990e6 0x1ee612687b89073) (w 0x30ac62b8ad31b31 0x61437e4847849a 0xd4403784108dfb 0x161c2c1844d07a2)))) (q (q (q (w 0xf4612687b902be 0x14bc6b481e30111 0x2261268c2b00e2 0x2245d883c71549) (w 0x574423892b07a2 0x331a044c7b9026a 0x11365ca83d19762 0x1cb45ca85511699)) (q (w 0x224031813300ba 0x57409a83d0908f 0x224423815f172a 0x27ac461408980de) (w 0x1a5c0788847896a 0x1bc3cf86c5124a 0x21360858069021a 0x1e445d140898112))) (q (q (w 0x19dc034806f0f3e 0x1bc3cf83ab1186 0x1b14034868f00d2 0x59c5a9485780d2) (w 0x32ba42cc08900ba 0x24fc42c8315062e 0x219a42cc2f509d2 0x1a9c4358d651812)) (q (w 0x36fc44082c70442 0xa6c18082f510b2 0x215c02e8b53026a 0x25ba42cc0891002) (w 0x30244e7886708ea 0x1aa635485b690c7 0xc9416385991b52 0x61c637886290d3)))))) (q (q (q (q (q (w 0x2654280844690c7 0x29ea280c7250d4e 0x219c5c387cb0b7a 0x20942cb8ac50a02) (w 0x19dc57c86c710be 0x28e430045019186 0xa6415e87491b7e 0x21a44318cb10a02)) (q (w 0xbfc69d81e30432 0x2ac32786990dbe 0x2be420a8427013e 0x2d4c09a80691346) (w 0x1c9404488011086 0x204c427885100ba 0x34c03788250f62 0xb1c5c04501909a))) (q (q (w 0x1b6c43388cd064a 0x1743928bc90a32 0x1b7c363802909d2 0x2c1c2e2886a8db7) (w 0x11bc15e8c1f11b2 0x9bc05582a508e6 0x64c10e82ff04c6 0x2be438085f10db6)) (q (w 0x209404488010536 0x140442680d300de 0x140642b88590052 0x22dc4138c731089) (w 0xb146df46db972a 0x230c33b86da8f63 0x22841fa8d5c8db7 0x351c38c485993aa)))) (q (q (q (w 0x109c53d847510b2 0x1b6c29789a30f96 0x2d4c09a8af90d32 0x16da36dc51901a6) (w 0x1f2e3fa8d8d1a9a 0x216601489730ff1 0x952431caf90dbd 0x146436d8325058e)) (q (w 0xa402e806f00d2 0x213414d80d310b2 0x139433543258112 0x2b141188239060a) (w 0x11bc20a8a3f1b7e 0x1f2c2dc84750722 0x1e7438c8d4d10c6 0x1745a9813500de))) (q (q (w 0xa6c06988590052 0x8c62d68089109a 0xf9c2c383ab1089 0x28bc1ad83ed0ae2) (w 0x274a36dc22108e2 0x28fc33b86db08ea 0x4d411882551186 0x34c42c802916a6)) (q (w 0xc94044884d0536 0x236c5ca88a08463 0xa6c23a8a090922 0x11bc21389c684ab) (w 0x2a7411082548db7 0x1bc11881450db6 0x216402e8b53026a 0x224426829b01a6))))) (q (q (q (q (w 0x28cc63c4231864a 0xb1c0a286db08ea 0xa6c42c83250462 0x2134069806f0112) (w 0x22aa044cb53026a 0x224280423188ea 0x1b743cb408990ae 0x23bc3e0867484ab)) (q (w 0xc963f587e30416 0x87417f83011b7d 0x72c1388ac9057a 0x2d4c09a83250f26) (w 0x1a4044825501a6 0x137a044c063109a 0x7d454e432587da 0x14060d6862c83eb))) (q (q (w 0x18b638184e519f1 0x153a33ac823104a 0x1c0c35f81991972 0x19d40eb85550a9f) (w 0x281a36dc55503ae 0x12b44bb47c197ca 0x303a426c8430f97 0x11d45198135011a)) (q (w 0x13ec426886b0f82 0x1b6c42182f50aaa 0x7f44b28353069a 0x20d466f83a6909b) (w 0x75c33a8843109a 0x1b6e36d885f0aaa 0x14060d68afb0a01 0x2514057c0af023d)))) (q (q (q (w 0xf1c40082c70dc2 0x2dfc2cc81750dc3 0x1464299886b0412 0x13a42aa8513119a) (w 0x15ac17a82fd1086 0x1fac4b283d90ad2 0x7f40f482f90a02 0x1b82426c6db007a)) (q (w 0x82443585190b32 0x6bc0b9861d170e 0x1fac4268217034a 0x25942b483d90a02) (w 0xbf417a82f90ad6 0x1554421803d03d2 0x1872370c6db03fa 0x144a30ec8cd042e))) (q (q (w 0x2cc08f44418882 0x2e3421085ba8167 0x27c04d821d028a 0xbe417589790532) (w 0x2e32175c2f516fe 0x22241754421843a 0x18741a985a90e02 0x5d428c82f90a02)) (q (w 0x1104299820916fe 0x15a436d84e903d2 0xbae0fe803d12ca 0x2e0441581991091) (w 0xcdc15e87011112 0x1b840eb855505d6 0x11042be85190c3a 0x15a436d84e903d2)))))))) (q (q (q (q (q (q (w 0xa40fe803d05ea 0x235c39a870285d7 0x1e1a220c35b1086 0x1da2280c7671666) (w 0x141c272894919aa 0x1c0c30988a70a02 0x2bc0ef85018bbe 0xf642b584510412)) (q (w 0xbf40ba806106b6 0x115c220806f05ea 0x14641a68a03070a 0xa40f48219170e) (w 0xf2c4e88407007a 0x7f44b284fb06a6 0x25e4118453385d6 0x47c04f809b08de))) (q (q (w 0x74c19b8b2b0a02 0x1104299837500da 0x15ac1c2845715f6 0x27441ad83d9069a) (w 0x87403084fb06a6 0xa417e8a0302ea 0x146403782f905ea 0x7a41e58219170e)) (q (w 0xbac4b28407007a 0x245c641423183fa 0x2ccc094875f016e 0x110623e80e686eb) (w 0x1d7c2cc84b50bad 0x183448e89050882 0x2b6a1bac3750c16 0x1dfc25a8aef0d36)))) (q (q (q (w 0xdd601483750ea2 0x110605b89171ae1 0x110409485410c19 0x77c1ba88d70f02) (w 0xdcc0368209015e 0x8c427f8b890c3a 0xbd417c806f09d2 0x8640ba82fd0052)) (q (w 0x280c0f4835b00c2 0xf2c1ec803d13a2 0x15ac4b28353080e 0xbac0fe855509f6) (w 0x2f5a057c1fd0ad2 0x113c2ba41df8a36 0xffc64541fd8aee 0x2dcc0ab84be8413))) (q (q (w 0x20046d387da8463 0x130c20742eb8ffe 0xdd6461869511e2 0xf6657089050e01) (w 0x1784207c0fb024d 0x22844ea83870956 0x17d41ec80c70196 0x2cbc66c444f9186)) (q (w 0x55c3bb87db1b9e 0xf0c3ab44bf8286 0x14402b87968787 0x305c25f86368987) (w 0x1f6c09a81550e26 0x12fe1e1873702ae 0x274a280c1570e6d 0xaf417287f1091a))))) (q (q (q (q (w 0x14043ed83190672 0x12fc39b83c3026a 0xf6401443198052 0x146429787c88787) (w 0x14060e38d78897f 0x3492299c41d16c5 0x78c6b24541844e 0x11f44b14569830a)) (q (w 0x38e071872e8ad7 0x16a6028805711ed 0x55439046379742 0x55c61b469b8e8a) (w 0x14543ff46db8c42 0x146441484470a0a 0x230c70185f70cee 0x1f0c2b6899d0bbe))) (q (q (w 0x84011871507ee 0x111e4938057170a 0xae61ee81cb0571 0x17dc28c84631051) (w 0x15b44ce85df1c06 0x14438a83f70f86 0x249c5c2844711ee 0x118c48787fe88c7)) (q (w 0x1444ce82b90fb6 0x249c3e1844711ee 0x4a215cc56d170a 0x1adc5394447920e) (w 0xd861c7836088c7 0x118a1b6c41d06d9 0x1f743f28ceb0c96 0x11d451944638fe2)))) (q (q (q (w 0x14563f183190a0b 0x274a221c4430851 0xf6442486e18596 0xa7c5b147218186) (w 0x10741ec859913a6 0x1cd639b87410e9e 0x2d123b3c4450851 0xa443a947c3816e)) (q (w 0x9241218d6f143e 0x1b141d5879e8523 0x3c408589251be6 0xb1c19347078e0e) (w 0x213670688c28f93 0x2dac685842105fd 0xcec09684e906e6 0x934615806900de))) (q (q (w 0x10841bd8c568843 0x44a210c24d1856 0x1a40d2811389d2 0x2dac6318bc090af) (w 0x215e187806f10ae 0x364c1fb87b7195d 0x8841228cb31992 0x174037830f10ae)) (q (w 0xe6417f42458842 0x86c16b833b025a 0x2f0c5c681a5043a 0x1bc122806909d2) (w 0x44e0348112825b 0x1c1c17f826f02e5 0x30410e806300d2 0xf6463c4245835a)))))) (q (q (q (q (q (w 0x5cc05680b70552 0x171c25f84750886 0x1c0c2f889591616 0x3040c987070e02) (w 0xa3414a82870526 0xa4e25a8c9c850f 0x15ba1fbc7f90eb2 0x1c044448c9d096a)) (q (w 0x1c04444859910fa 0x1e8c14381450182 0x2f0c16b82450602 0x44c0d281ad0436) (w 0x1bc034806300ba 0xf5c4034113825a 0x299c5138ab8825b 0x44e0898c18828b))) (q (q (w 0x267a122c4b50941 0x155c31642879b72 0x10860ab874487af 0x8c42a8444396e6) (w 0x13ec27c858107da 0x20fc0c6818f0312 0x1c1e1048cc68adf 0x6340c781890885)) (q (w 0xa043678cec8887 0x203c3d484ed0aae 0x63c0c48b73046e 0x215e2b78855031a) (w 0x299411b82811771 0x13b43078d57168e 0x6245b9880f0f52 0x2be4363818d031e)))) (q (q (q (w 0x28e2140c56f10aa 0x220454e8575038e 0x1ea4276885719da 0x63c0c48b73101e) (w 0x2be436386cf031a 0x71e2b788550aae 0xc2421e83f916d1 0x2ac44ea84df14ba)) (q (w 0x2db436781c7050e 0x13b42ab82811042 0x110c22b880f0f52 0x2245b88c1b11e2) (w 0x6340c7818916e6 0x2be437786c70c9e 0x16b42b7885510a2 0xa40e38a94887b))) (q (q (w 0x2174140882116da 0x2be447886ef087a 0x2244288b711836 0x21540c6818f0312) (w 0x363a0e3c4430ade 0x172444c885d0b62 0x27545a384751042 0xaf427c84fd09ee)) (q (w 0x63c0c48b731c2a 0x2be434c8443031a 0x15bc42a81c71832 0x15d41ff85008503) (w 0x1ea427685d5191e 0x38546a5822d101e 0x6340c7818916e6 0x306457c86c70886))))) (q (q (q (w 0xa042b78855038e 0xa06256883e838f 0x10f620282390aed 0x63c23a8ce10d79) (w 0x27540e3818d0312 0x6245b984210502 0x15420e3c18d031e 0x30ac1f6825b0d36)) (q (w 0x71c27d84f90b02 0x17c3c241c7907e 0x1bec0a1869b1042 0x338423a87451466) (w 0x71c42a8ab118c2 0x62441f8851095a 0x243a0c4c18f031a 0xc4c19d418d845e))) (q (w 0x54c15e8124831f 0x303403887790e1a 0x30fc456878f1832 0x7c070801f014a) (w 0x153814a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,117661637206151),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,72845455328593169156931729),(18,1049439330035351702),(20,114),(21,9187564043226314301616),(22,1040449725517127830),(32,126456119214201),(33,14362001441),(34,136901480046743),(45,1932092624492707862),(54,16644431992),(56,1581239),(59,1121521663823208620),(60,117659959279767),(64,409868250168680467),(68,14429839519),(70,9187505475537887125664),(74,8855220860884946976800),(83,12987210468605815357472),(87,1941675),(89,66498779238556251163148428),(90,8855365002462174257199),(96,14362787926),(106,127005874454574),(110,118211393020039),(113,12618284562992717029406),(115,12618090910408166268998),(118,2028404388097611111312656634716186),(119,132504104444049),(121,1012721392766761445256486707229),(122,1012654900665982928595003260938),(126,163418362162067680691423887366),(137,8523359626942741372974),(138,48382874091549),(141,7121258451406152687760),(142,56826155070416369027793036),(145,927827294809686048),(146,136903359135890),(147,157232310509594),(148,157232310509590),(149,1288079527045750803),(150,9150666030031340830780),(151,9150670554525783654568),(155,1117006518786801784),(156,1288079523287638033),(157,864778000343449633),(159,6678442016944765927562),(160,1080925487582421023),(162,9187564043226314358990),(166,711654512695713825),(167,1117019163707261062),(169,569516196546035890261679276062),(178,8892357563211104788655),(180,80273610948643),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(196,229),(198,508963386433069073),(199,106114684551325),(200,1116978477213294620),(203,2089335797133173826439968242941962),(204,486447589735653418),(205,2147737626),(208,10847144912192706764806),(211,136901479964807),(217,819750800968704134),(218,1035923583082487942),(219,4243233075995502854223),(220,1035927981531652230),(221,9774940824157369249809953751065190910142424694794),(222,1040432130981806227),(223,1612345298024603689),(224,7302553858654636807934968194465862),(228,8892371075109162901638),(229,968374535870005312),(230,1117019163170521208),(231,8412584595705812050080),(234,299616250293637376137941499937),(236,58829979664463),(239,108203325485551235583762470),(240,1342130966025822218),(244,95669055742090),(250,1116992767508480032),(251,7870515857364460345852436593000480),(254,61146921975065661993044060364001869858),(257,1121528813870252205),(258,56826155070416369027793035),(260,2292159898610926715681485860773922),(263,4464472389545183354897),(264,1288059732145463321),(276,13577348635934796931113),(280,7084360466806669533217),(281,596758433233301089616807788576),(282,11806461178465904492561),(285,2454419174532892307527483774992401),(286,2271877482961575959455378239143952),(290,12765664862997775097882),(298,7932816104309470052406),(304,1080981572138246225),(308,1378131176279400466),(309,8855473062467837771824),(310,968375087236817043),(313,100067639189650),(315,168229104672791),(319,86866787565598),(323,62129588371516),(328,75264524642111066874454191),(329,544998782937825309),(334,544999332492271641),(343,481935193209561105),(345,8855148781299535446038),(346,13893034119),(348,864778549428363328),(359,1441218405574549536),(362,544998784414605372),(363,1026919682631073959),(364,118479157797546218477649944),(365,131953677688944),(367,85769021268059),(368,1035891693687857202),(373,886434588447329560670866243631),(375,136351858475181),(376,9150449852303505703046),(390,247607352920926877411749150748),(396,12214255649),(397,8412584596254762442899),(402,193528072994848),(407,1585329197147611168),(408,8412584596255232295073),(409,963886329338454150),(415,8892199941622528720929),(421,2434136767347830231678982132613144),(424,16711819465),(426,9150670554527931424966),(427,193519885615136),(430,4243233072146943696927),(431,136903627759817),(432,13208332681419567013961),(437,12027664488512367419398),(438,6937391256114866212516770131591240),(439,2069018727022511956627962493747206),(440,1121528813870055597),(441,132506654736553),(442,2454456318477427859907135211257862),(443,127008090284233),(445,132506654875817),(446,4464621016580431929376),(448,7896161342680993431751),(457,34155438284886500071178257),(458,8560329705974331482318),(459,100954161410918088182521873),(460,869298094323687600),(461,132505983983792),(462,24832032869),(463,72846193171336169176514726),(464,869295894964723857),(466,2028466291749516073564784185065478),(467,4243215057748501389391),(471,1085497264380280864),(473,262473514573408822846990909467),(477,1630361895557537869),(480,1121528813870227632),(481,50033685356566),(483,132504104591451),(484,69521389052606440527167622),(487,132505983885488),(488,10469638176),(490,7785373756),(491,517976086736068650),(492,517963990832963606),(496,1504246261309063238),(497,183623811194954),(498,183623811194950),(499,183623744045126),(507,7084252352374509142076),(510,72542633438249964670287902),(513,13651626560119993008178),(516,1121528814205788361),(519,1288079523354763275),(521,1711453627891933244),(523,8412584589658162413715),(524,2332724718724998253256490438705158),(530,12470404365078758055954),(533,36574286205931623916429337),(535,16443400338),(542,1657386792527601681),(543,968359691522678808),(544,69823362090945329506803735),(547,3247018815222586794006),(549,9187559539076595622088),(550,1080977170736742432),(551,19109680905700217568058613775313666079),(552,1121528812326477993),(553,100061598179351),(554,93469628833838),(558,1540279456911474758),(559,1540279456911474710),(560,12618689902352678830102),(561,62478746290117686690466502209677361206),(564,126458401448087),(583,9187564032779745624237),(584,1121521666105204940),(586,963875877668773911),(587,1035933475196633138),(590,111829881506892948152139803),(591,1558296054712647754),(592,12765664863547799822362),(593,1558296054712582170),(594,1558295504352788506),(597,14315123812294747291714),(601,63779258458189),(606,1810633),(607,7464543298711831151550780046180406),(608,1504258906229694481),(609,819742553154920502),(610,4464526432741584273439),(611,47152350125983441451794458),(612,118211392749703),(613,12765628834200420605963),(614,34760565381070958293868591),(615,1012721393541574235948188950538),(616,43432857034774),(617,7969961796232964530214),(620,237499880955974),(621,193520221225040),(622,193520221224992),(623,193520221159456),(624,193519952724000),(625,8522904727641685352508),(627,224308023345251),(628,227),(629,10551929453568162258970),(642,14563368992),(645,96218877534239),(650,14564114486),(657,13208413748962376736809),(660,13282160193960348811304),(661,297137347494716231541116469282),(662,13282196226605859799080),(665,522480784801194034),(668,66497856833785376934101137),(670,1540278906014588953),(671,1080992019110232232),(672,32702437332454480851705718958408879864043574444066),(673,9150666051479267508390),(674,126034796857422979273547858),(679,8486020247244350545962),(680,6107562016),(681,58830449360938),(687,886437612163876186140134916160),(689,13429734148749316948012),(691,97318457401482),(692,1035927981665935533),(693,544997684231725112),(701,1116958686003912803),(708,1040450275608486038),(709,132506990280785),(713,846820507706404471017958989846),(721,299616854756740847033538379810),(722,62127708831773),(724,864778549428625472),(725,16443408564),(727,1040428282691272873),(735,544971293066715168),(737,616564264862611905651410272407),(751,432),(752,14351864145614343323654),(753,13872496542763753201751),(754,14499438098204019736582),(755,79172421263441),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,3449143),(761,34155991687204313848217632),(762,3514655),(763,3547439),(764,136901547188390),(765,3514641),(766,12322933995829931016215),(767,292759817054060569),(768,123314123359377918959812633),(769,85771571175457),(770,3318043),(771,75264524642109967228846253),(772,4280058992004488953888),(775,62129588265008),(776,14026473504),(777,3547423),(778,14499591230488700059682),(779,50033148305437),(780,3187015),(781,3186983),(782,9187564043226314039467),(783,3186987),(784,12885172248),(785,11745345569),(786,1819512526527094794),(787,1841997539315113994),(788,1022662087549966119252370128927),(789,824246153117778006),(790,517973337956999210),(791,56628540203050),(793,4169432579003291918374),(794,109412029935226482185691215),(795,64986847074673984699244608),(796,3186995),(797,1761415),(799,3350835),(800,657601420891267089),(801,105563787714593),(802,1085497268072366249),(803,3547447),(804,206716307021912),(805,1116992770998689846),(806,80273610948709),(808,111230326070596808081096751),(811,827030392408698227366784401439),(812,3547457),(813,3318099),(814,2332742054721878788405404268773410),(815,14942313105852063088706),(816,711649014735487006),(817,1035908187906162790),(818,15052993570294320398402),(819,1085495066498564256),(821,277330306866150144393750085666),(822,9187564044322335940742),(823,262466865186225991416331452422),(824,7932820615057198161944),(825,104579684166843116713918490),(826,8486430078658799058986),(827,3514703),(828,74962256122560483270328464),(829,3187027),(831,1080944184179867760),(833,3383639),(835,8855148787351144816719),(836,3514711),(838,1585333595462623264),(839,80273610948698),(840,846820507706706249576388157522),(841,65289927034732198289334346),(842,3514715),(843,87421577379868),(846,1117024656500129848),(847,8855220860884947009568),(848,3023201),(849,1116972981198831736),(851,864770300876505137),(852,113647919167146770964578360),(853,118203473354823),(854,3449191),(855,3416427),(856,117659959222411),(861,9187577558973267247304),(863,3481963),(864,277331515939561726010775109666),(866,80273610948714),(868,1666398390298755122),(869,111230030490286139036721200),(870,50583642456090),(871,1657386792527913033),(872,1035945574924935232),(873,3088755),(874,3416435),(875,3449203),(876,75262753524965619476340760),(877,12886179873),(878,7932924197847889428614),(880,544998782736457753),(881,1892487),(882,50033081270342),(883,30790016876566),(884,7113809949),(885,3948067152569081397327),(886,1026919683100868776),(888,1117024663345430617),(889,7785513052),(890,103369872903525593663594566),(891,1121515067424448672),(893,62128581705807),(894,132503567728809),(895,163424407602926079720237907974),(896,420),(897,424),(898,1085495067303846033),(899,18777373909228658977793527541726986272),(901,1117024664419123305),(903,481935743771099215),(904,1666395090622799925),(912,9150103022901435752473),(916,1080963973643952151),(918,7932816107058651807777),(921,80273610948632),(922,9150404778919943921688),(927,136345482371159),(934,1012671525831125986356962279456),(937,75264524642111064458494120),(938,72844901894741361357668368),(945,8523413693780991590577),(946,810742502202245148),(947,14832812243),(950,1121528813870129326),(953,97867944640573),(954,75264118800224598531629260),(966,1116998823077904544),(968,183623744045073),(969,118209849516179),(971,819735405792378934),(973,864778550032515136),(975,927821796849270862),(976,9150666051479267647654),(977,8412566574709897232541),(979,86322065752154),(981,2454431560583041301546289728946210),(983,117659959222418),(984,292766964819165209),(985,113812741693515),(987,62129588273200),(988,132504104591520),(989,9187559539074112233639),(991,990898031565185172),(992,8486475169637634523336),(993,130872971774374953070362647),(995,1117024664419754118),(996,11806461178467179749408),(997,66528171884635),(998,1035946124077547667),(999,13651707639209487368242),(1000,117658213810208),(1001,1121515068766822581),(1002,1288077325875019807),(1003,11611234350),(1004,824246153520504977),(1008,927847082193584154),(1011,819754099772031030),(1015,235847391895578),(1022,55497297290311987246705503496892071954),(1026,108208048306936699987476518),(1035,136350045773854),(1044,11142698207316200529958),(1047,111834788547995332696752144),(1048,104576326629737570555781146),(1052,856712541380690738621169795098),(1059,481935193209544730),(1062,47834259308566),(1082,105561237168192),(1083,12886081569),(1084,125359158403281),(1085,2398346971950310744086),(1087,136354877718617),(1088,35738154827808),(1089,136355548889177),(1090,119310837670039),(1091,1292568830941724704),(1092,3449209),(1093,104579684274942151886290970),(1094,118761685672083),(1095,1657386792527921231),(1096,1040455771018895529),(1098,571996609764109550677930729494),(1099,8523224525001234464906),(1100,1044962122311327951),(1102,117659959279639),(1103,106114483216529),(1104,5906235424),(1105,1080990364070625361),(1106,1080950781651853342),(1107,3481959),(1108,517972787932479526),(1109,66527433523256),(1111,12766074727397505351706),(1112,16644751449),(1113,74962256293719262832951494),(1118,11142297321521979711530),(1119,11806425149669892284448),(1120,131951865233501),(1121,428),(1122,17594266632214),(1123,49483861975063),(1124,108205613165563492789141574),(1126,1121528813870399654),(1127,1116980129165262968),(1129,69823804979453883109982376),(1130,124523824041323385426673696),(1132,11437526296992653131814),(1134,50033617788953),(1135,2028471242300489109506482273075206),(1136,157233854013465),(1138,1044962122311065775),(1140,4464630030378300047392),(1142,963850593868234838),(1144,3514721),(1145,3481935),(1146,869290946961080477),(1147,864771402066083904),(1148,594245071879327059109264850984),(1149,1040449725382910154),(1150,716152614094061646),(1151,3481903),(1152,136350046027809),(1153,9187559539076260069576),(1154,3449175),(1157,86441553801710807428620317),(1158,2066283061724913590294),(1159,56628540211247),(1160,15052993573043837698114),(1161,59485062437019639940397353020015870024),(1162,34759975013199154105229334),(1163,1040432131183337622),(1164,1117010367546597430),(1165,5368971293),(1166,3416445),(1167,14315123807345938333762),(1168,7637816825065182904384),(1169,824241204979908742),(1170,87421577379930),(1172,1035933475129811008),(1173,1085473625686343855),(1174,3383631),(1175,508955141706661920),(1176,3416411),(1177,27808651550416138681237526),(1179,2914918868503589281818),(1180,508942496047562769),(1181,86867257745438),(1182,463919145969901590),(1183,1040455770481967273),(1184,35737349390365),(1185,105558955417664),(1186,85769021038653),(1187,2398328957551801262102),(1188,711631969956159518),(1189,1080990362527006776),(1190,972895731307700371),(1191,12886196257),(1192,2147737622),(1193,4464634533977860276256),(1194,101167351980179),(1195,132505715417264),(1196,3481969),(1198,87421711728785),(1199,7084382987553988771984),(1200,1035927975893524519),(1203,58337386221990089908764818),(1205,29922832695026112912244742),(1206,2170465435547780508135207559380998),(1208,1116979576859156510),(1210,1116998267818156087),(1211,66528171884636),(1212,136352328237113),(1213,13651113095330943262770),(1214,711635265403674654),(1215,1085492868750647503),(1216,123323420558928413895180320),(1217,1711434386572542012),(1218,13208332681418425950255),(1219,208914994790429),(1220,96723216019022085041291296),(1221,113260302065808),(1222,1504315537453875254),(1223,7084369466306188484638),(1224,1504258906229702735),(1225,132498466873425),(1227,4169450606598625550368),(1229,1116958681976791063),(1230,1080969473349263407),(1232,3320540048901900681222),(1233,1035946125889749142),(1234,109412029908202684592807978),(1235,1657386792460615728),(1236,8486326530506415587462),(1237,105559022370848),(1238,116010826260627),(1239,1121528812863619241),(1240,508955141706694688),(1241,136352328261805),(1242,2271889873847502041422045460684834),(1243,13872496542212252172313),(1244,136903694032953),(1245,7932924198398517813393),(1246,1121502421832769696),(1247,1657386792460492817),(1248,106115020226720),(1249,8486497688185728516296),(1251,136904768684244),(1252,963886330949066886),(1253,103366957998188231465033759),(1254,1585329197147226129),(1257,66528171720760),(1258,6174736416),(1260,114363102494918),(1261,6107578442),(1262,2028466290842674116885172300431366),(1263,1441187618644819997),(1264,1085497268139204777),(1265,1630365194696540234),(1266,1121528813870252208),(1267,50582836731921),(1270,1085494518957400233),(1271,1585333594590093344),(1272,116010692018355),(1273,416),(1274,5905842205),(1275,8486470661086043586694),(1276,247614002861602096447494873094),(1277,30790016974870),(1278,118761685926023),(1279,74962256293718157952106630),(1280,74960522106096258303525032),(1281,114363102478471),(1282,8523413693780991590574),(1283,8486475169637500305608),(1285,8486466158589753508040),(1286,105563720744993),(1287,35736208482326),(1288,13208413754460270772294),(1290,1121523315976634537),(1293,9150512907648506642489),(1294,269903271019470618472619507722),(1295,1121530463808970968),(1296,11142342363015744405542),(1297,1116998271308333089),(1298,75264635363109005356892328),(1299,75264524642109967430238414),(1300,414374601393700881),(1301,1040450275608510671),(1302,8782530966338704686193726175051807),(1304,13651626560120932646962),(1305,6107627552),(1306,10551785325185745502233),(1307,43435675926559),(1308,15089887047995372142626),(1309,16617114724944771795730637837180223498),(1310,106114483200145),(1311,544971292731113504),(1312,11678351531),(1313,9150449851754554531870),(1314,7932924197848493506706),(1315,14564376781),(1316,9150666030035837517881),(1317,74960116142554318387806238),(1319,136905372786857),(1320,968380033428332691),(1321,792729753094414482),(1322,16617195862012337906097615151594356742),(1324,63140682836628136580608174587552268354),(1325,1085494515534741673),(1326,14020966698481915174944),(1327,12322934004626561294353),(1328,1666430276203339874),(1329,132504104575136),(1331,75264524642109967228846280),(1332,105563586011200),(1333,136903694680181),(1334,14563377184),(1335,104579979530957366427017294),(1336,8486475169637231820883),(1338,106115221553325),(1340,1711431637659377756),(1341,118761685942470),(1342,97311141593120),(1343,1085473625686147217),(1344,1085495067505336465),(1345,1504253408134668358),(1346,7121289985949460299920),(1348,199017712181283),(1349,8412584596254762442891),(1350,1085473625417687185),(1351,118207567044679),(1352,9187564043226314096814),(1353,13318999609771288756258),(1354,14020070494803673833564),(1355,24294293571),(1356,927847086958428193),(1357,103916064104594),(1358,35737886392352),(1359,1080951332146298992),(1360,1085495067505197165),(1361,931005871429635979609993838622),(1363,202317723664461),(1365,118761684885527),(1367,8560329705972183711912),(1368,63779258589276),(1369,1040432681274704047),(1370,8855301933380122583070),(1371,8560329705974532849870),(1372,136905372664009),(1373,13577884615421100621854),(1375,103916131229846),(1376,1751925546767704074),(1377,30225064158939170161885194),(1378,63779392733266),(1381,118209782268051),(1383,16443408573),(1384,79170810601488),(1386,127006881923177),(1387,132506722107595),(1388,9187564043225576104141),(1390,869298093987979421),(1391,8855473062466562695215),(1392,12618090910408166268950),(1393,9187564043226314367183),(1395,14564352146),(1397,1040449725315375251),(1398,9150666051479267893455),(1401,105562780213279),(1402,4464621020978478514208),(1403,188030850195478),(1404,413),(1405,64986515114354248252702858),(1406,183626025787466),(1407,824246703410593939),(1408,74960522092585459152912544),(1409,1121528813870399686),(1410,1121528812863496361),(1412,1121523865128206516),(1413,136904768463029),(1414,136354006196424),(1415,396360749821452314),(1416,972895730300936330),(1417,972895730905047175),(1418,136351656386614),(1419,117269494144196338226946082),(1420,122407096840658888262115334),(1421,122105197422654854925770786),(1423,1666398390298886226),(1424,544755278406032920444406988938),(1425,106115489988641),(1427,9150301213174770221176),(1428,819742553758810166),(1429,105563720646689),(1430,1121502422235340957),(1432,193519952330781),(1434,86871888756769),(1435,1711499805970874428),(1436,134702389682322),(1437,13825187918),(1438,238047489024042),(1439,118210788769938),(1440,927828390831603742),(1441,98416425255046),(1442,130872972157190267312922656),(1443,1585329197416046624),(1446,968361341193633882),(1447,8523413684433464967302),(1448,19948973322278186973741062),(1449,118208238706835),(1450,13577312603837364183087),(1451,968361341193633816),(1452,1040455773166624934),(1453,69823804979453883109982342),(1454,69518621698681120282239015),(1455,12618036865563303231567),(1457,63779392602162),(1463,6936795525814429106322),(1464,810742502202261534),(1465,864790096045736000),(1467,132504104665261),(1468,886401642377635721902182293551),(1469,105563720204321),(1470,9187577545776375972001),(1471,15503999111),(1472,1693419988063158328),(1473,6936809038262578765978),(1475,132506721845420),(1477,4464634533977927385120),(1478,8523413693231168536710),(1479,48383813427217),(1481,127008760971335),(1482,131955220938833),(1483,136349911556124),(1484,716152614832619626),(1485,100617327558790),(1486,1121523862846480534),(1487,13577884615418080722992),(1488,968361891486474387),(1490,136904701567177),(1491,1121502422503882858),(1492,75264155684704447117074579),(1493,968374535870103697),(1495,118207567511687),(1496,1278045),(1497,113257818792014),(1498,79172958330896),(1499,846778446919319706),(1501,6936795525814429106327),(1502,1035927977571672118),(1503,136902151151776),(1506,1121502421899878560),(1507,131951999426590),(1508,15571148966),(1509,8892141388779454971934),(1510,911196411547415061556288290863),(1512,8486322015906839584791),(1513,1121502422235349149),(1514,113809252556830),(1515,13208386729564038815782),(1516,13577348635934797389872),(1518,72846488427326089379168412),(1519,86866720808990),(1520,111834124528259073936080926),(1521,12765628834750780792858),(1523,131957033476281),(1524,10603962398),(1525,10604478497),(1526,1121523315976298665),(1527,1080977173152145472),(1528,35737819283481),(1529,117661569327182),(1530,292764765259038737),(1531,1116979573369020446),(1533,58034195243617188531666970),(1534,96768768655499),(1535,963857189796782110),(1536,7121294485151041167390),(1537,8892199937224012447774),(1538,9187347845151808798750),(1539,9664544801),(1540,136905372336297),(1541,1121514518809747640),(1542,968374535332282392),(1543,12885770273),(1544,86871082803233),(1545,8892199938323725557814),(1546,1080977172481056822),(1548,1425454),(1549,3506207),(1551,128106460790951),(1552,927827294809628700),(1553,96217871818785),(1554,1121528811319795872),(1555,30225396227355194209665034),(1556,111829881547431942942285874),(1558,1040455772763971750),(1559,203417369329699),(1561,131955220496465),(1562,13577884589029197217822),(1564,13355951674954057736271),(1565,1121530463808970936),(1566,6789226074074862731402),(1567,113811198722078),(1568,10604380193),(1569,136904701386921),(1570,58337459954917691727519774),(1571,12987624852554332733472),(1574,1080977170870444062),(1575,869298093920862241),(1576,103367400792108542871592982),(1577,13355924648408021327914),(1578,103371053648268698405306390),(1579,8412584596255299461288),(1580,72542633438249964938723358),(1581,1121502421430042769),(1582,86447346507248549999083611),(1586,74962256293718160435437736),(1587,1026921332368310440),(1588,131955757547609),(1589,5302206534),(1590,106115221545133),(1591,16443400372),(1592,131949516464240),(1593,1504261105521393743),(1595,8855301933373747224606),(1596,105559156531255),(1598,1121502422705234089),(1600,6490985163970653630572395663581216),(1602,846774597890318483),(1603,869292596027170963),(1604,8412544060559849742471),(1606,10403110942),(1608,8486322008206566809616),(1611,1855545174051389472),(1612,1040432681274720431),(1613,529901812135089096124200550547),(1614,66528171753532),(1615,792729752221999238),(1616,1040437628540108969),(1617,3894688163763383785316653089292428),(1618,66526292607008),(1619,136904768422068),(1620,1585329197348552721),(1621,824246153117777944),(1622,98967590600728),(1623,98967590600810),(1624,1026919682631098536),(1626,8486430115490425069607),(1627,75264524642109965081100456),(1629,1504334223044632646),(1630,1035883993079472151),(1631,702641815480746077),(1632,68915413320611903751454753),(1633,10470162465),(1634,8486213872887242481687),(1635,6174670880),(1637,1585333595462565913),(1638,1035926881885814886),(1639,1121523314097250473),(1640,9150620988537844391975),(1641,1040455773166362759),(1642,50029926801437),(1643,11437373169657520111647),(1645,15053083657681976754216),(1646,11806208974138932191257),(1647,14362165337),(1649,1035914782559445025),(1650,869298093920878737),(1651,927827845304074318),(1652,106114483224721),(1653,1824012830908153922),(1654,1837523629790265410),(1657,117658213883932),(1658,1666398390298886194),(1661,810745250980306975),(1662,1040455773099507878),(1663,96218744242310),(1667,117570471175457090184601610),(1668,106114617417873),(1669,1085473625216540847),(1670,193520154116128),(1671,6040526935),(1672,891425031574052344718489354278),(1673,1080925486911315991),(1675,208914994651196),(1676,13892640814),(1677,1080977170736316504),(1679,8855473083357954695207),(1680,517972787932512298),(1681,1010267275345448851108805279782),(1682,487304290122605574901487157182466651111458),(1685,100061464150048),(1686,16643981405),(1687,851280396406726710),(1688,8855473083357954695210),(1691,75264229273503114548084790),(1692,188022327369750),(1694,927827290380312637),(1695,1121528813870096557),(1696,66526628208720),(1698,113255738122257),(1699,1585380324437917713),(1701,508942496047685664),(1702,136353267228750),(1703,50032946708506),(1705,4464621008333423632416),(1706,1585403422101864480),(1707,62128313196576),(1708,792356585258722879859044245536),(1710,9664438288),(1711,995410430440046736),(1712,96722920708922994317451296),(1713,1080949679992332315),(1714,8486322025807343861928),(1715,123617129618057371784257570),(1716,75264044855604722401665196),(1719,1121528813870317752),(1720,963870381855465495),(1722,891425033308082321392344514600),(1724,247616118039010515035940519970),(1725,15052993573043099418649),(1726,1121502422705283248),(1728,1585317101915709472),(1729,9187523502031762817175),(1730,846777346669387923),(1731,13208332681419566997542),(1732,851272699154243614),(1733,131955220652110),(1736,117658348609675),(1737,1080962878159519856),(1738,152463948567078497995445275019153089290274),(1740,132506721951920),(1741,868445),(1744,4169360520858424303638),(1747,108203104088588605979025455),(1750,1080963428250927248),(1751,131954281152545),(1753,98967590600794),(1754,2080587798),(1757,114856845238982774172123196),(1758,15975272211790069809183),(1759,35738154893344),(1760,103366039650347),(1761,869298093786652817),(1762,810742502202245153),(1764,97311141625888),(1766,10588822942266880737311),(1767,1121502421430018193),(1770,126450683027543),(1773,9664438305),(1774,113811467395218),(1775,131951865233441),(1776,14020606473185700462652),(1777,864738961506164759),(1778,9150620994039631102016),(1779,869295894763380881),(1780,1121496924475957398),(1781,1040455772025577647),(1782,517964540790104090),(1783,66498041350774506225090708),(1784,15827824379233628250182),(1785,12765664862997775466522),(1786,136905372475561),(1791,371),(1793,62129386946608),(1796,12618117929806504124441),(1800,391843406298734618),(1802,508942495779250208),(1804,335),(1806,1504261105521385489),(1809,363),(1810,963870386418876447),(1813,359),(1816,1585329197348937760),(1817,1585329197415661585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ca0e3c01f0665 0x22640c9878b0a32 0x1e3c2748b5915c6 0x23ec1f68c0d041e) (w 0x7c0e38661007e 0x1c43bc822b02a6 0x29461f8c190e1a 0x364415a8660807f)) (q (w 0x15401f4153814a 0x54c2338b130cc2 0x283c399403f814a 0x29405b805511ee) (w 0x1562338b1300e2 0x1c405b8b2b12a1 0x38201fc03f00aa 0xfe01f80a50012))) (q (q (w 0x2c8202acca5100d 0x137a070c353088a 0x2fa455841539aba 0x29400f80de838f) (w 0x290c70a403f807e 0x10c2107c78b0ef2 0xa0601f80db014a 0xcce14080a50f5d)) (q (w 0x10864d386a11951 0x38ca218c2c51539 0x1c4c3f18757095e 0x11ac53d44438fda) (w 0xed2199c33308ce 0xfc199835300ca 0x9c23589c88667 0xfb42a842818502)))) (q (q (q (w 0x29434783eb088b 0xfa140c3330502 0x1ac140433380ca 0x382140c03f0666) (w 0x1cb4660842d0892 0x4d401f805f0262 0x60c0bf81810502 0xfc0358189014a)) (q (w 0x1de201fc03f00ca 0x101421040a59496 0x1b140ce88a881c3 0x2a2a098c7970cc6) (w 0x1c45dd42818312 0x108659e85de8667 0x1cd439083191a55 0xd660c48358885b))) (q (q (w 0x3a233c1891165 0x624006400f8312 0x11ae0c48490801b 0x1bb2248c18910f1) (w 0x6244bf44ed8312 0x105e0c4841689ef 0x322227cc18918cd 0x62462b44fb8312)) (q (w 0x14060c48cb089fb 0x1dd22b7c1891ad1 0x6243d145b18312 0x73e0c481ce8b93) (w 0xb5a03bc18900ed 0x6241cf42d78312 0x5960c48164873f 0xcc2319c1890ea5))))) (q (q (q (q (w 0x62418d43318312 0x2360c4808c8637 0x4ba0c4c1890521 0x1ff41f2412f8dfa) (w 0x1dfc44e89148523 0x246a34dc8a50e5e 0x1d440b187b9114a 0xac34d46a18c46)) (q (w 0x78c6b287811752 0x31f419b8c0509d2 0x41c18984170052 0x30fc03886230d42) (w 0xf1c2a88c4d00c2 0x30420f1c6230f02 0x308c0a644179846 0xb7427d85f8829b))) (q (q (w 0xa8454e44fb8316 0x1a6e71189e28c47 0x2c7a350c3470686 0xa435ec345068e) (w 0x2b12376c7010dae 0x1bf61a283470b32 0x13a465b83c71019 0x1bb440c837b0536)) (q (w 0x1cb623f873a8ddb 0x1cd6515803f0b11 0x20241a1834118d5 0x2b6423587348e8b) (w 0x174c66e873a8ea7 0x1a1432c86d50b1e 0x33469c89330d16 0xd141a383430682)))) (q (q (q (w 0x174c037877a8ba7 0xa43a286ed0fe6 0x1b4c2dd45d3901a 0x146440c82c70d7a) (w 0x1cd444c8ae308ea 0x1bb43f985d31016 0x174e01484e90e8a 0x1cea322c64511a5)) (q (w 0x19144058af70186 0x1a243578a970aaa 0x13a42e988c313e6 0x21322e9c7450536) (w 0x1432322c3450682 0x1cea342c19d1c56 0x264c2a6468b858a 0x23cc35f850707c2))) (q (q (w 0xd0438087030d5a 0x174c40883470686 0x56419543e19026 0x8842ef86590d16) (w 0x160420587170b06 0x1c0435685070a32 0x1afc2a685550682 0x204440983470e06)) (q (w 0xf8440483430ba6 0x56412687f282b3 0x153428c85550b06 0x1c0c35686bf0a0e) (w 0xd1c1a183410e02 0x5662e988111026 0x20440ac86850f89 0x5661a383410ba6)))))) (q (q (q (q (q (w 0xd1c1a1869b1025 0x16520acc159102a 0x2fc39d43e19bfe 0x2414396845c817f) (w 0x12b4262440b8e02 0x28a4256880c88bb 0x4cc09a815b0e2e 0x5643ee80db0686)) (q (w 0x2d142ef4343820a 0x1bc3e2822b098b 0x1c43f983431012 0x4cc0ad8717026a) (w 0x5643ee80db020a 0xd141a0840a8687 0xd0e1a1880b0817 0xa41a2834707c1))) (q (q (w 0x36fa1f0c263068b 0x1f7403887f30616 0xf8415b82bd02b2 0x544205880b01b6) (w 0x1c43f983430eb6 0x25420a8c1590fba 0x1fcc0a8877b0292 0x2dc0ac87dd00e2)) (q (w 0x98c35688c88687 0x20441a183450e02 0x5643ee83470682 0x1cd424888fa82b3) (w 0x2b8c37e88188683 0x56440986a1102a 0x19120acc02909d2 0x1dec0ac880b017e)))) (q (q (q (w 0x140205fc74502a2 0xe020a8c4fb034e 0x2e407a415988ca 0x103c4a880f5817e) (w 0x1fec39c894f0c02 0x177c30987790f32 0x24a42a941a7817e 0xd163ec85a88687)) (q (w 0x641c5803506dd 0x36844978b0f011e 0xd1e05f83f31362 0x49a1b7c7e10fed) (w 0x166c3354381910e 0x17ba1f0c5bb0b72 0x2c9a205c223044e 0x26ea248ca5100ae))) (q (q (w 0x12344ea44fb82b6 0x31a42028ad08b03 0x2be434c8a3306ae 0x2fc19087068b07) (w 0x1c3ec80748643 0x9e42f7459b8016 0x27ec6df85ff0446 0x55c1628bf10c02)) (q (w 0x193c64045a9817e 0x286c70a45bb95f2 0x1f9451645d3904e 0x1344109816b0c46) (w 0x2fc38188ff0bbe 0xc744bc8e148c8b 0x12b45f189448cd7 0xbfc42280f1020a))))) (q (q (q (q (w 0xcc68346858602 0x1e2a345c0bf0336 0x8540eb868b0d0a 0x28fc1318279162e) (w 0x21bc52482a9054a 0x214c3da87ed1a3e 0x27cc49885d30cd6 0x1c0c47f87010be2)) (q (w 0x2542342c31d0b76 0x16d2345c7ed1a26 0x141e29085070712 0xf9a290c0891831) (w 0x1a6e38188f30756 0x120423c89dd0dc9 0x5c46c387ac88f3 0x3754419448182d6))) (q (q (w 0x48c1fa8ad08d43 0x126c3c846bd8fa2 0x1b4e461867713ce 0xf92372c0bf1475) (w 0x82c4d446ed9c32 0x1c1e51a874a8dfb 0x1a7235cc6b90a51 0x1394433469d9492)) (q (w 0x200c4ce84308e2f 0x23046ef84dc8863 0xc0c18388f88e5b 0x1ec4243848b07de) (w 0x200c68d8cc70bfe 0x25740af876b1182 0x2c003882700ea 0x22460c80d30e96)))) (q (q (q (w 0x219a181cb53026a 0x16244308d1f09a6 0x10c4528872d08ea 0x2be434c830300be) (w 0x3064069874b0536 0xc0e5a981350112 0x17dc1808dc10429 0x64c183c5df1b7e)) (q (w 0x1e4c56581cb057a 0x4d418187ed04e2 0x1c0448b531832 0x36bc51943038216) (w 0xc0c634884500e2 0x10c439483c28863 0x2114181883718d2 0x5060a0878a8607))) (q (q (w 0xa1e1c0bf12d9 0x2fc2f54003817e 0x134e05f85ec8863 0x197a267c0bf099d) (w 0x2fc48f4589817e 0x17b605f86648bd7 0x17922f0c0bf0bc1 0x2fc58c45e5817e)) (q (w 0x168e05f85a28bff 0x65a32fc0bf16a1 0x2fc3d54197817e 0x1ca605f8cea8ccb) (w 0x341a39dc0bf19d9 0x2fc52c4745817e 0x3f605f80fc8eb7 0x35ea3bac0bf1459))))))) (q (q (q (q (q (q (w 0x2fc314477b817e 0x3ce05f80f28c53 0x24421a5c0bf0695 0x2fc1044785817e) (w 0x1e4605f89808413 0x180232ec0bf0cb9 0x2fc37f4601817e 0x3b605f80ec8dff)) (q (w 0x6ea11dc0bf0475 0x2fc6bc41bb817e 0x12ae05f84aa8f47 0x113a0eac0bf03a9) (w 0xc2433240bf817e 0x1ea60388c12889f 0xd1209fc00b027d 0x1c43aa434580e2))) (q (q (w 0xbc603882f08eab 0x1b2a0dcc1c90371 0x2c10241c98ada 0x1cd4573802c840b) (w 0x2e7416e8d828d97 0x2ff460f8b868f57 0x1f46066884c8f8b 0x1f763f68e330e25)) (q (w 0x1c8a3f0c0cd12a1 0x1fce3928c911152 0x17aa3fec0b70251 0x2a3c1f248098bc2) (w 0x15340f8865e9017 0x2f5a406c3ab18a6 0x162435b480f9c56 0x230c2c6805a9023)))) (q (q (q (w 0xb2c061829d13f6 0x16e42c682a680b7 0x338c3ff42a7858e 0x204e6f189508b1b) (w 0x420a0c1411005 0xfb46dd46418c82 0x17740e98aa0902b 0xcec4e0830105da)) (q (w 0xfd4384825b067a 0x23c437784db07da 0x1bec3a588c315f2 0x1d042568621026a) (w 0x1c9c0a3878a83a7 0x206623b89dc828f 0x3b618580ed1101 0x14aa410c36318d5))) (q (q (w 0xcac197827d0722 0xcbe32786990652 0x14ae1e0846b143d 0xdc62978371170d) (w 0x1e543f284d30c01 0x134410880bb0172 0x84646185f5081e 0xfbc1f183bd198d)) (q (w 0xcba1dec8c30cee 0xcbe2bc857703f2 0x10c22bbcab31831 0xd9c1f340b98172) (w 0x32ec61983e48af3 0xf8e24d83e287cb 0x327224dc7750bbd 0x29fc626483f895a))))) (q (q (q (q (w 0x2be434c8be91996 0x50c4808c41026a 0x1df45f486fa909b 0x21460a1878b102e) (w 0x14645f488151995 0x22ac42886990dde 0xc04600825715f2 0x240440b82cb109a)) (q (w 0xc640a18c4117d6 0x2ec468d481580e2 0x2ed4246829c909b 0x1234370429d8e56) (w 0x1c418c829d0922 0xa76014881502aa 0xa745cb86e10edd 0x1c418c814b0052))) (q (q (w 0x2fac02f8cc2853b 0x1ac0084491853a 0x4d45d0806500be 0x274c014415582aa) (w 0x24041658143102e 0xc6414e849102aa 0x28f4602415580e2 0x373c622429d9882)) (q (w 0xa766208beb053a 0x316c44f8bbf1b89 0x4144b34491826a 0x2cb45d08a3d0a02) (w 0x55462d80710922 0x20c08e4491826a 0xc4c102408395ba 0x2cb431d86410076)))) (q (q (q (w 0x5542488cc31742 0x50c0aa829d026a 0x4d45e9411d826a 0x2fac62086d917d6) (w 0x2fac6208a3d023a 0x1c41778de682ab 0x95c1898b228923 0x2fac0aa8491195a)) (q (w 0xc32248cc41023a 0x32743e582c90ac2 0x1d0c18e84ad03aa 0xcfc3a581110e62) (w 0x1c418c8beb0626 0x3bc0ea874a861b 0x124413a830d057a 0x2fac0aa874f0052))) (q (q (w 0x4743a087311882 0x75621f8cc282ab 0x2be43778a950e91 0x243c6ca430d8e9e) (w 0x16dc60c84890426 0x884126827513a6 0xce419d878d057a 0xc040fc830d0e96)) (q (w 0x376c2cc8c9d0f96 0x1cc43a181350e9e 0x17dc57c86df0e82 0x7e603883190bbe) (w 0x376c37b847509b5 0x1cf410283f50502 0x18ec32080650076 0x2be434c81f9165a)))))) (q (q (q (q (q (w 0x4d433887091742 0xa40aa811d03aa 0x55614284ec823b 0x16b464e84b50321) (w 0x7e62cb85d883ab 0x1daa186c5e50cd1 0x4f45b841918322 0x4744a7413d8eca)) (q (w 0xcfe08e86da863b 0x17b2030c0611831 0x16642da443f8bde 0x14e0298c188923) (w 0x18da127c24f1831 0xcfc310887702ae 0x47609a811d063a 0x22460c85a90d1d))) (q (q (w 0x2dc5a981690c9a 0x1e7c27d87970ce2 0x3640ad8b5300be 0xce2044c05112ba) (w 0xc4c041831d976e 0x1440ba80890c6e 0x25745a9810501b2 0xb14373408382b6)) (q (w 0x22605b8b57033a 0x355a0adc2c50551 0x4743fa8bef1016 0x126a19fc8c30cee) (w 0x7cc2ee44db845a 0x15cc2ba817d09ae 0x168455385a30b12 0x35042e7857283e7)))) (q (q (q (w 0xb042da81f307fe 0x247436386df0592 0x11f44f98af91156 0x135e374876883e7) (w 0x3a600f8b9901d1 0x46427dc09b0265 0x2a3443386fb094e 0x209408e8cdf026a)) (q (w 0x1e24607810100be 0x219a2b0c7490286 0xcb425383730df6 0x26c08b81190636) (w 0x24f442f85610266 0x4d4080805f104a 0x50c3c480c319be 0x1c43f5811d0086))) (q (q (w 0x4ca080c749181e 0x1b12074c07101d2 0x404074810300ae 0x303c09a81430f12) (w 0x22aa074c749023a 0xaa4435819315aa 0x1fac06182bd174e 0x40603885df0c8e)) (q (w 0x2a344338d9b0df5 0x209449e885f0202 0xd6c074804900be 0x1e2446186890a7a) (w 0x1d2466f81430186 0x303c03887eb0086 0x12626b8c07023a 0x3a642184af198e))))) (q (q (q (q (w 0x4064628aab0d99 0x210a08bc3c71831 0xfcc663431b878e 0xdce4708788865b) (w 0xf1e42180491465 0x1c43f5806f06e5 0xfcc2a843738e92 0x210c024882509af)) (q (w 0xdca18dc31b10ce 0xc6e18d88c30bea 0xc6c03884e91409 0xaf41ad880486e7) (w 0x2dc01f82a908da 0x1b341d989da8a7b 0x122c29e846f082a 0x28cc2a88475090e))) (q (q (w 0x1c0432386ad1b36 0x12442788430bbe 0x217c0ce83dd0e92 0x1fac18d8c1906e6) (w 0x337c1e3437380e2 0x1db4433437386e6 0x30c49e8d5710be 0x1fac024883519be)) (q (w 0xdcc412874900e2 0x144392431b8636 0xa0408182048767 0xfd41d9410382ba) (w 0x614081876901d2 0x1c442182110f12 0x1241b988250e92 0x11d458288668207)))) (q (q (q (w 0x209402489d5168e 0x8161b98af90d32 0x40e0818caf1b36 0x11d42438a6b0eb5) (w 0x3a44ea8b47071a 0xb945968769095e 0x2be43778699109e 0x1c442182110f12)) (q (w 0x1241b988250e92 0x57c00e8dc28503 0x219c657872504a6 0x2d1c10283ed07ea) (w 0x2be434c84af01d2 0x1c442182110f12 0x1241b988250e92 0x364405401d8502))) (q (q (w 0x1c9436283f5171e 0x743b4808314a2 0x19dc3c482810206 0x210c18d88c30422) (w 0x1c40248373104a 0x16645c5401d8e92 0xb2c0248d9b0052 0x21ac24680710fd6)) (q (w 0x154a00ec749003a 0xaaa074c033006a 0x4543fc4103819a 0x90c60c41158ec2) (w 0x8466678c18840b 0x1fa2129cae11091 0xa063ef87e3074e 0x21ac3c7835d1055)))))))) (q (q (q (q (q (q (q (w 0x139c1b042cb9092 0x117a18dc3a509a6 0x22242f88905054e 0x306c05f8df0854f) (w 0xd860748126817f 0xe1c1b686190955 0x2754450868901ce 0xe9c3c0436d9186)) (q (w 0xdce3bf87870efa 0x24141c3c3d90b25 0x30e14087010186 0x2082140c4511831) (w 0x2d7c20c8127006a 0x24144798a8307e2 0x275445080cb0c26 0x24f42ef87010e06))) (q (q (w 0xa9c12943a586c6 0x94e4828c55120a 0x1e3c5218af50f15 0x32c26942a78ef2) (w 0x90e12185688767 0xf1e3c38bd112a1 0x1f8a20cc3ff1141 0x852228c7eb06ba)) (q (w 0x7ca22fc16d02d6 0xfcc37541f38a36 0x2124437886510d6 0x1c3c41544879056) (w 0x2d1c346882a8917 0x139e6e687d4891b 0x216a2a9c2630549 0x11d432b45618c92)))) (q (q (q (w 0x16260b98b588ad3 0x8e611c840511a9 0x164e27884f30ae9 0xfbe1f784b909bd) (w 0x17bc25cc77b0f21 0x15a22d0c3ef059a 0x230c45086130cee 0xcc10a45698bbe)) (q (w 0x21d46ab45a38342 0x17766f58c188b9f 0x1236346848d10dd 0x223a2b4c3f50ad1) (w 0x1e422f2c4f109e6 0xfbc4f785ed090a 0x118c1c785b48c33 0x118e0648128871f))) (q (q (w 0x5ae0b58a210f69 0x1d6a2a7c54f0ce9 0x154451984850912 0x18de57c86ef095a) (w 0x15661dd85590ae5 0x10205cc0bb0171 0x30622b9c5051626 0x11d4080405980b2)) (q (w 0x1762320c4ad1466 0x1ce2324c4f509e6 0x32c23c46699c12 0xe9c1b1812b18a2) (w 0x11e646186890bea 0x10a338c12119c5 0xeac36cc11d1042 0x32c18d89908dcf))))) (q (q (q (q (w 0x1204373893d075a 0x1c0435688c30cee 0x1b6408e8043083e 0x10c23e847916be) (w 0xc6e4618689023a 0x257a1d6c41d0cd1 0x289c4f28d6f0312 0xe5629783950c0e)) (q (w 0x107e2fb845f0ee9 0x8de16182370655 0x195a136c2dd04d9 0x1a6449686a50c26) (w 0x120646e873c88f3 0x11ba303c0af0b09 0xf04295846b18de 0x14ae28c880e8783))) (q (q (w 0xe92249c4931571 0x17f44a846578f0a 0x22022fec8c30cee 0xcbe57c86c7065e) (w 0xb6630a877b05b1 0x13862708d0d1865 0x16221e6c3cd023d 0x2c34016458982f2)) (q (w 0x3102334c73512ae 0x1b6609a833d0496 0x16542c884390849 0x1b9e32088408873) (w 0xb9c172850b1959 0x244a090c1210db2 0x31bc35d450b890a 0xd3e1a787d308de)))) (q (q (q (w 0x10a20cc4890831 0xdaa0f9c11d03e6 0x33406480c5061a 0x99c13283c2861b) (w 0x7b4218862486d7 0x324317890f0066 0xd457e4625818a 0x14f41a74035824e)) (q (w 0x1b664958c18869f 0x347a31bc5990c6d 0x1e2a374cc911952 0x1bae3c0870d1952) (w 0x9fa117c22f01c1 0x11f427046fb989a 0x25ea3adc48d1a5a 0x1db6411882b0b32))) (q (q (w 0x1f4e4158b3b0d19 0x1cb2402c5510fc5 0x1cd443f40a7814e 0x205c370480b88ea) (w 0x2fca370c72f0f1e 0x22c235ec1230d7a 0x120c02d48159016 0x120e0788dec80b7)) (q (w 0x27fa125c24b1831 0x68c60c481782f2 0x6ce10581b28347 0x30620d5c1ab1831) (w 0x1a460c41af835e 0x1d6105807480d3 0x306210fc21f1831 0x93460c42498492)))))) (q (q (q (q (q (w 0x7a610581e8849b 0x306212ec20b04b9 0x6b460c41e783ce 0x18e0318c18835b) (w 0x306202ec05d1831 0x86c60c421d843a 0x19e0338c188437 0x3062037c06f1831)) (q (w 0x69460c42198432 0x91e1238c18834b 0x3062120c2411831 0x8fc60c4217842e) (w 0x97e105825e847f 0x2aba0dac20b0369 0x82c5a748218416 0x21561058b5a90a3))) (q (q (w 0x30622d7c5af1831 0x294c60c48579796 0x21766368c1890b3 0x3062431cc3f1831) (w 0x82c3364869987a 0x13f627e8c188cdb 0x32da436c8e51831 0x342c60c48718416)) (q (w 0x21d61058dac90e7 0x306243ccc651831 0x82c3e6487d91ea 0x21fe1058a908f9b) (w 0x3062443cc4f1831 0x339460c488f993e 0x226e5f68c189127 0x3062452ccd31831)))) (q (q (q (w 0x82c52048ab95f6 0x15be2b78c18915b 0x30622e4c5c91831 0x245c60c48b39a12) (w 0xb6e16d8c18916b 0x159a45bcd651831 0x296c60c45678416 0x22ee64c8c189173)) (q (w 0x30621cfc39f1831 0x377460c48c99846 0x1a7e105869e9197 0x30620dcc20b0371) (w 0x24fc60c416582ca 0x256105809491a3 0x19e2198c3311831 0x6f460c46798416))) (q (q (w 0x7360e68c18837b 0x3062036c06d1831 0x82c4144137826e 0x234e67f8c189053) (w 0x3062220c4411831 0x90c60c41898312 0x187630e8c188487 0x30623dcc7b91831)) (q (w 0x105c60c41e383c6 0x5360a68c18882f 0x3062105c20b0b35 0x328460c459b8f8a) (w 0x4860908c188f8b 0x10a46bc9bd1831 0x74c39e4043823a 0x1c8623f872083a7))))) (q (q (q (q (w 0x47409a87af0265 0x10ae215872e8f5f 0x2202397c4b5050d 0x13bc2c848db8602) (w 0x15443fc48e389ea 0x17c43b48e597de 0x1e3c23e82a691cf 0xdb623e836c854f)) (q (w 0x1fd2475c8070ff2 0x173e40388030b9e 0x2852477c8f11aa9 0x15d229bc537156e) (w 0xc146134575845a 0x1c5e38b886091e7 0x1fd43fc86351001 0x5aa47ac7ff1006))) (q (q (w 0xc240fe48fb82da 0x10145e649018aae 0x15aa482c8030e2a 0x10c3c38a231486) (w 0x8ac0fa456b8f16 0x14b6549852c920f 0x22f60ed82231179 0x24264038599092d)) (q (w 0xd862ef861306c1 0x15542ea83250b09 0x302445b81d70c5a 0x193c1938a9d0442) (w 0x1502192caf90d32 0x193c1938a9d060a 0x244638086ad15f2 0x123a48ac2c31a49)))) (q (q (q (w 0x181c45b448f840a 0x28e435c46078502 0x1ce423f89aa8d73 0x5e40b988cc916f) (w 0x200449489e282f3 0x26fc38e49179006 0x25341ac491d9086 0x2d1248fc49308d6)) (q (w 0x13a443f49278456 0x240613e89009257 0x15541d184091415 0x3152204c62d1a42) (w 0xaf470a492f88fe 0x26aa44bc8970cfe 0xb2499c73508ea 0x157447c493581b6))) (q (q (w 0x8b406884c491f3 0x13a45d489ac927b 0xd1c4cb4935926a 0x38544dc8e02868f) (w 0x2d1426c493f845a 0xdf43de832e89b3 0x2d12197c3f3045a 0xdf606d8bab133a)) (q (w 0x25163478c510f3d 0x1f663ec805105e1 0x188436d81570689 0x1ca458d434590ee) (w 0x255e02c804090ef 0x32924adc3ef0971 0x2094392895d87ea 0x55c310495f90d6))))))) (q (q (q (q (q (q (w 0x1c24260874692c7 0x31443a344c18e7a 0xe1a4b2c73d0e82 0x1c721c3c8c30d12) (w 0x259e3918ad1074e 0x27d43ae4927924e 0x1f6602b87d892d3 0xfb402a850b1141)) (q (w 0xe8c1ad855907d6 0xd0c2af84190a36 0x1fec40187ff1252 0x2be43638801100e) (w 0xf7438186bf114e 0x7d611081f480ab 0x2e021a1c3d710c9 0x1fac435870b12ea))) (q (q (w 0x208a1f5caf90dbe 0x15661eb850b8b4a 0x209c3c580f30c31 0x15643f687b510a6) (w 0x177c3098af90d32 0xd0e1a1886e81e7 0x7222acc8c91669 0x64c10f80610442)) (q (w 0x3a432f41c983be 0x7b40938951011e 0x284455d8b9f0036 0x1b1c272851b03be) (w 0x229c2ef861315f2 0x6e079850b0e06 0x9944c3848511f1 0xfbc4f78b310a46)))) (q (q (q (w 0x218438b87cf18e2 0x1a6400d87ed104e 0x1c0c4538af90dde 0x48200dc7010dae) (w 0x175421e41218286 0x1a9c39288811c66 0x200457c86c70d32 0x1fb449c87128287)) (q (w 0x2ef42ca450b8fb6 0x146e06280910126 0x214c40180ed0ed5 0x355c4b4455f8f6a) (w 0x175630987d48b2b 0x78a353c1110ab1 0x49c1fe470b8242 0x1662ef861300b2))) (q (q (w 0x68e17181a30bf1 0x1e3c43289cb1055 0x304348891908fa 0x2ef4325858e87fb) (w 0x15ee2bd88648d23 0x1f9c47cc2c70701 0x934110885716e6 0x1ee44a742498492)) (q (w 0x24e63858b2a90af 0x2052351c0410d45 0x1f243f6481587ae 0x23643f4496985aa) (w 0x357454a496d83be 0x205640a888292df 0x75c1a182bd1296 0x25cc10c833692e7))))) (q (q (q (q (w 0x155c3e54973803a 0x1844b7497b9082 0x113a11cc6ef0472 0x9942db84850776) (w 0x1f3c34e87170aa2 0x21143f68c711492 0x2be436f87b510c2 0x1c0436b87030d7e)) (q (w 0x177c32c83eb12d2 0x1a761eb87e8889f 0xd0c11cc239089d 0xbd44b983eb00aa) (w 0xcd24b7c1d715f2 0x8640308b2b0626 0x64423e894b057a 0x10c02486a70686))) (q (q (w 0xcd60eb896f026a 0x35524a5c1611aa9 0x1a6407981911166 0xe1a079c34315f2) (w 0x11f420e83731ae2 0xe1e08e804307fa 0x1a2400e834301e6 0x155c22740f39186)) (q (w 0xd0c38186bf11ea 0x15aa1fec3eb0a9e 0x23d41fe81498292 0x1afc0eb833501e6) (w 0x7244bd40f38e06 0x345c13187728393 0x7244228c710f9e 0x8e219ac1cd003a)))) (q (q (q (w 0x8e61f581cd15f2 0x1fe448b85490f95 0x73435f823900aa 0x1c0436b833507d6) (w 0x1b1c3778703114e 0x16642f1405595f2 0x15402181410b1a 0x1b5c19a81cd0dbe)) (q (w 0x1bbc38188a70e02 0x9aa02acaf90d8e 0xcec44982630442 0x644189894b05fe) (w 0x73457c86990036 0x230c344801d070e 0x235200dc055039a 0x25b41f9819308aa))) (q (q (w 0xc0417f82630eda 0x196457c8969089e 0x1b5c45385df0c8e 0x1afc47a81cd0e02) (w 0x23d40a483eb0e06 0x15438186bf0036 0x179440f401b81e6 0x3ce60a880480ab)) (q (w 0x71a00dc01b0051 0x177c309812712e2 0x52617e801a8283 0x28cc064843513f1) (w 0x141c2c782a30a1a 0x1c5c4628d4f09d6 0x21143f68c710f9e 0x72442988610f16)))))) (q (q (q (q (q (w 0x184c1ee80f1003a 0x1b7c36381370bbe 0x1b5c38188a715f2 0x71e00d81490e02) (w 0xfac0a0844f1005 0x4dc00d80f1038e 0xf620a0c0290292 0x10c5bd856b019a)) (q (w 0x7240a341c78632 0xcec36388a70496 0x741898af90e06 0x1a9c09a81c70322) (w 0xa409b804308fa 0x1f7a0a0c1490282 0x51e3f487e3134a 0x218442289a5104d))) (q (q (w 0x1ddc51f87788293 0x184c09386fa838f 0x50400d80f10bbe 0x8e60668db48393) (w 0x7cc3c3426b8086 0x209a0f9c26b0ee2 0x21843c588450636 0x11f42b081f30f6a)) (q (w 0x3c457c86df090e 0x5040e483190086 0x334285401b8036 0xf8c5a3414192a2) (w 0x19dc57c869907e6 0x246c4d041c99186 0x1c7404780c9080a 0xdc030812712a2)))) (q (q (q (w 0x210c27283d713c6 0x184c3f188451082 0xde38186bf0bbe 0xf5c14381ef0cbd) (w 0x10544ed8c2f0cde 0x12b41fc847508de 0x2dc06485511466 0x1c0436b83dd12a2)) (q (w 0x7ce01b80fb01f2 0x1bcc23a85970d75 0x217c2ab8a33095a 0x32a4030871284d7) (w 0x2be434c826b03e6 0x7020f9c35f006e 0x25443a2830d0d66 0x1544519826b871a))) (q (q (w 0x214c43087ed0e2e 0x16b407d81f30f6a 0xdc38188a707ba 0x17aa0f9c0370c82) (w 0x9ec13483a90c72 0x278c2c7847b08ee 0x1fac5de8a331852 0x10743f080f90fda)) (q (w 0x3041ce819b078e 0x1c0c35f803703e6 0x1baa01bc7010dae 0xdc57c869900c2) (w 0x17aa01bc0290036 0x12dc36781ed1582 0xd41eb85570c1e 0x210442183ef168e))))) (q (q (q (q (w 0x184c40e883d108a 0x2be436386990bbe 0x19d201ac8c30cee 0x52443341f39b16) (w 0x244a0a4c1f307e6 0x1674561827b8a3e 0x1bcc27281ef0506 0x208c6c588251bc2)) (q (w 0x1b1c02a81c907f2 0x1c0c4538af90dde 0xa0e07d84ad0aa2 0x209c43384631019) (w 0x3e407d82830e2e 0x177c30984570c82 0x30218dc7030d7e 0xe340a4831b0faa))) (q (q (w 0x1afc27080350aa2 0x1c0c07986130d32 0xa437d85df15f2 0x4844a74037806e) (w 0x105c0f187788243 0x6c01b81210293 0xde07886408037 0xc4c0368bb11305)) (q (w 0x93409786d90602 0x331a090caf90dde 0x8ec51c85070e76 0x1f242728599046a) (w 0x210c3fc871d147e 0x21243d2883d1082 0x2be436f85df0cb2 0x10fa097c703114e)))) (q (q (q (w 0x1224242855d0ab6 0x26ac316852304ca 0x1ffc40089291212 0x1c0c45387fb0f32) (w 0x2e1c28c8b808477 0xc6e1638a3f0442 0x9943e583611439 0x24a4484823b0a46)) (q (w 0x229c3fd87ff1002 0x1b7c18d812f0e06 0x1b4121806115f2 0x1de2097c2430242) (w 0x12142f6823b8e9a 0x156c08b85230a0e 0x25c44a48d0d0bae 0x1e3c3c4878117d2))) (q (q (w 0x229c3b887830f0e 0x4bc34c86df0dde 0x4be00d8af90e06 0x196416782350bdd) (w 0x157424484850bda 0x15441fd85df0fb6 0x1c4c09087cb1466 0x1f943f587f10fc6)) (q (w 0x90c030812f0f2a 0x1b62097c0290036 0x934604856f09fa 0xd841358550846b) (w 0x1ffc40089291356 0x1de43fd87f90f32 0x1c0c45383dd0ada 0xcd663c832484d7))))))))) (q (q (q (q (q (q (q (q (w 0x8d413588411086 0x1bca1b0c2430b5a 0xd2a1c3c4f509e6 0xee41e3c41d0836) (w 0xe8e1d183b513b6 0x3ec4b58a6b0b21 0x49c28d80c9053e 0xc2415e82c312a2)) (q (w 0x181c1108881153a 0x154423a8a5d07da 0x184c32c8a33095a 0x1b5c57c86ef0bbe) (w 0xc0464242c38e02 0x220410c826f0ea2 0x88450181831282 0xa0430383a316e2))) (q (q (w 0x275420083ed058a 0x2fa4386827f064a 0xb0c3c187870f12 0x184033826b06c2) (w 0x90c09782350b5a 0x28e416c426b8036 0x181c11088810612 0xfec0df8a5d07da)) (q (w 0xc9451984ad0aa2 0x1f8c5de87130fb6 0x1e543f287e90fd6 0x196437788a704d6) (w 0x1842ef8af90e06 0x90c09782350b5a 0x2caa097c0290036 0x18409781350f72)))) (q (q (q (w 0x99c269412f8036 0x1864231840f04d7 0x1fec3fc87991212 0x184c40387db0fea) (w 0xa0657c86990bbe 0x139430c85231471 0x20f442088430f92 0x1f8c40e88490f4a)) (q (w 0x2be434c85df0cb2 0xc6a161c703114e 0xb6657c86df0486 0x103c18dc4231019) (w 0x21ac2bd870f08c6 0x184c16c8d2d1056 0xb0c38186bf0bbe 0xf540f7862685b3))) (q (q (w 0x192c0a3840f0c32 0x1f943f587f10fbe 0x48414082c305b2 0x1a642ef86130486) (w 0x48638186bf15f2 0x45c30c85230475 0x1e3c3c0877d1292 0x1ddc3b887830f0e)) (q (w 0x2be434c801b0242 0xa40978703114e 0x210c19a87f88243 0x8d401487e31082) (w 0xc6c0db423b8486 0x24a4400840f08c6 0x1afc2ef86130fea 0x10cc3e041b78e06))))) (q (q (q (q (w 0x16b4060834b0926 0xb143ea8475103e 0x1544192838d0776 0x208c41284e51466) (w 0x1c0c35f85df0c26 0x90c11a823b036e 0x1c3c2b142818052 0x167420d83090de6)) (q (w 0x178436185ed03ee 0x66c07c85ff09a6 0x12b42a8838707e2 0x2a242078d8108c6) (w 0x19642b681b70502 0x1bbc34c85df0c26 0xa438186bf15f2 0x3e611d8243046a))) (q (q (w 0x6fc2a68a5d1439 0xc941d5840f095a 0x2ef43ef87db028e 0x3e43f287e90fd6) (w 0x177c30986590476 0x1afc4538af90dde 0x90c11a80290e06 0xfc416283c681f3)) (q (w 0xc945a089d507de 0x2fa43be827f0ef2 0x1e0c3c387890f02 0x1a642d680f90eee) (w 0x90c11a802915f2 0x3e6097801b0242 0x3e4090c13510ad 0x104036401b8036)))) (q (q (q (w 0x2bf207cc01b1a32 0x366c5a3412f8756 0x257c41a41b7904a 0x1c744ae882c83ef) (w 0x11f405f423b903a 0x90e3ce881b017f 0x17b4255841b0e1d 0x27bc04084d30bc2)) (q (w 0xeac5448d81081e 0xe740fb823b0486 0x2be434c85df0c26 0x1c0436b87030d7e) (w 0x7dc5ff837283ef 0x1044ab80130c76 0x424083818283ef 0x26940eb81cc8477))) (q (q (w 0x2194424882b10d6 0x7da0e6c7030d7e 0x1c40e689571656 0x3e601480f90036) (w 0x7363fc80611239 0x1c416d80610285 0x23cc2ce827a83ef 0xec41d483ff0e2a)) (q (w 0x32a41eb828714f2 0x1a6425689e30aa2 0x1afc4538af90dde 0x1c7a121c4e50e06) (w 0x90c27987fb087a 0xf74038845700c2 0xbfa13dcaf90d8e 0x9fe0eb830101e2)))))) (q (q (q (q (q (w 0xf5c14382630d9a 0x90c614841d095a 0xf7413d839d00c2 0x1b1c0e687010dae) (w 0x7dc03882db15f2 0x8240fe8a9c8487 0x29e452e83090b3a 0x12b42a88557050e)) (q (w 0x90c3d6884b0ffe 0x1b1c37781cd03ee 0x1c42ef8af90cb2 0x2caa0e6c2db0b5a) (w 0x3a0fbc07100c2 0x68c136894d091e 0x19c3628cdf0413 0x331c4ea83ed08ea))) (q (q (w 0x101c2474243856a 0xb742fc427b86a6 0x68c3eb821d0a02 0x7346cd82428503) (w 0x90e00d80f903ee 0xa1e15a80670d1d 0x9b448f827b1b65 0x366213dc1a3050e)) (q (w 0xbfc104821b0b82 0x3c449182bb056e 0x184c4a88127016e 0xa1e5cd82810bbe) (w 0x218c4ea84750411 0xad4033828717d2 0x9ee0e6827b088a 0x1e0441688c712a1)))) (q (q (q (w 0x60446e8cac850f 0x68c33088ed0306 0x86c2958d9885b3 0x3c415d82ff0326) (w 0x184c4a88127016e 0x18fc134431b8bbe 0x275452e8c290f0a 0xc6c3bc8be90efe)) (q (w 0x19c5cd82d90116 0xfb41dd840903ae 0xa6c27282870aa2 0x19640e682b500e2) (w 0x1afc57c86ef0bbe 0x1c0436b839d0e06 0x132c26741cd84f6 0xfec20e82878f0a))) (q (q (w 0x1c8c4198a330aa2 0x7343c387ad1082 0x184c34a86d7073a 0x1842ef88c30e02) (w 0x3e40fb824304f6 0x54446941cd8036 0xfcc4c841518fae 0x19dc42f8825106a)) (q (w 0x1b3c14141f79186 0x115c6c581f30c82 0x139461c8af90d8e 0x6dc01a87030d7e) (w 0x1b9a0dbcaf90d32 0xd40db88230392 0x9fc25041b78df6 0x2cec0f982631bc2))))) (q (q (q (q (w 0x1b5c097881b1462 0xd437786770d2a 0x230c38081b703ee 0x73416d86fb15f2) (w 0xf3c1ed40358036 0x3c20685650096 0xedc347826d123e 0x15a438e824f00a6)) (q (w 0x12e31d81a3103a 0x11c40a880450635 0x28cc1f684750412 0xe0c41188250aa2) (w 0x4be025863b0926 0x11d402982090d89 0x1c9466389d507da 0x15e440641519b36))) (q (q (w 0x29c20dbc3ab09ca 0xeac51989db08ea 0x12c097856902a2 0x6ea025c63b0926) (w 0x7c404b80330836 0x36042a686730e1e 0x25245ef8be9134a 0x1e1c3c487810efa)) (q (w 0x1a5457c86990f06 0x25e38186bf1186 0x11dc23d88110381 0x13941f78363074a) (w 0x1e944208843105a 0x229c57c8699103a 0x1c0436b839d0e06 0x546240881a825f)))) (q (q (q (w 0x314409583b30cad 0x4ae207885f106a 0x2040db835d1065 0x103c6c0812b0756) (w 0xe7409781511512 0x1afc36b80970096 0x184c34c86770d12 0x2be446187030e02)) (q (w 0xd42b685ad0bbe 0xd60e6801b01f2 0x5241b183ab146d 0x1242c68b7b1532) (w 0x1c40e680350086 0x6e01480f90036 0x6a01ac4af1bd9 0x57c6aa404b80de))) (q (q (w 0xb0c3fc40818f72 0x76431b886a812f 0x20404b80f9883a 0x3043e9875b0ada) (w 0x1b5c1ce8af90d32 0x6c02585210e02 0xc6439081d28097 0x206290806f0182)) (q (w 0x11f426a841d0915 0x12406080810e7e 0x6c290804b00de 0x12bc5f140498052) (w 0x2ec445889d48097 0x2494423879e8103 0x42c08680f10d2e 0x4be034814e8257))))))) (q (q (q (q (q (q (w 0x20b440d804b0ebd 0xd43ae404b906a 0x1a43514149903a 0x6c097810d0216) (w 0x11fc06140498092 0x19dc02e84c08187 0x30403780c31186 0x1fd2097c01b0a42)) (q (w 0x251433141518da2 0x4be0978028836f 0x12820ddc0c312c9 0x4140788925197e) (w 0x21a20e0c10b021a 0x22dc3fb41cd92aa 0x73415e8dbf03a7 0x14845cd82ff0602))) (q (q (w 0x18c034828100e2 0x12600d8049025e 0x1a5403481c111d9 0x42c08685211186) (w 0xd1400d80490052 0x6e00d812f00e2 0x1263c383d70f11 0x211442083d71085)) (q (w 0x2a6c1cc827280c7 0x7060e3878e825f 0x1df43c08bc70331 0x1a743f641998f12) (w 0x1243c541c78fd6 0x51e0a387ea8093 0x1fc43f582d50fd9 0x76670880c0839b)))) (q (q (q (w 0x14020f8c2471655 0x7ce3eb8bbf11ae 0x1da20fbc31116dd 0x1c52104cd6314f2) (w 0x90e3ff87f514be 0x9ee69e87b10e79 0x37b46f983ab05bd 0x1d8463c89de84ff)) (q (w 0x230c34a827b04fe 0xdbc141c5df0cb2 0x1d62161c0c11116 0x20043fa87f9108e) (w 0x91c12084f885b3 0x87c0d58b9a8483 0x18aa0d5c24100a6 0x6de05b80d7036e))) (q (q (w 0x87410c87a1066d 0x1f42120c4e905ea 0x1bd439f8919083a 0xb7e46186890182) (w 0xb7c1ad821d0a2d 0x2bb40608241054e 0xc4c443424189d2 0x2caa153c6a70322)) (q (w 0x6c12082a71192 0xcec10b87a08483 0x85e09a82f50672 0x234a120c2410051) (w 0xa9e274801b16fe 0x252c459813f039d 0x4fc5d88c46827f 0x90446188f105ea))))) (q (q (q (q (w 0x13a400d8217054e 0x25d42718848827f 0x36fc3e48a1b1492 0x85e07985df0cb2) (w 0x14642db83e51765 0xc8218dc01b1792 0x236413a816f0f46 0xc6c0c981a505ae)) (q (w 0x12141bb846706b6 0x8dc20c8af508ea 0x19dc274801b00aa 0x177c32386591186) (w 0xb1c57c86df0d8e 0x134c30c4055947e 0x2114413840f08c6 0x17d402a87b510a6))) (q (q (w 0x212202ac8c311e2 0x154437882b09ae 0x1d6c07980c1042e 0x75c00d88e50332) (w 0x90446188f10fae 0x253c09f82a70116 0xc4416b4055827e 0xb1c036413f861e)) (q (w 0xc5416b41a59b7e 0x6940a68217862e 0x7342a1813f025a 0x13a4014830111a2) (w 0x15600d805505fe 0x179c422412d85f2 0x11f465289d51466 0x154097824b029b)))) (q (q (q (w 0x13a457680c1026e 0x21720d2c12d0036 0x8de137800f05de 0x4b400d87c5034a) (w 0x252c5d841a580aa 0x92c19c8b9509be 0x23c4139812f050a 0xbcc0d282371186)) (q (w 0x4b400d87c500aa 0xce411f8154825f 0xbcc09781350676 0x4b402a801b0f8a) (w 0x55607b87f8825f 0x2bb406080610299 0x13a4096801b026e 0x2e5446c898c829b))) (q (q (w 0x19dc472805300da 0x64c2ef86471186 0x696274801b0a86 0x205a11bc9790549) (w 0x6c5bf8263034a 0x8dc28a41a589d2 0x69405580a308de 0x64c2ef864704c6)) (q (w 0x2ae274801b0a86 0xa9415580cd1485 0x2ac3ad80c0834b 0x230c478812f00aa) (w 0x91c4c540ab829a 0x2ac0c385af04e6 0x4b402a801b029a 0x150c0c981a48157)))))) (q (q (q (q (q (w 0x6c27485df0c8e 0x10c097805504c6 0x16ba02ac0ab0632 0x4bc055805503e2) (w 0x326a02ac12d0036 0x13c05983410ece 0x2f7420384f7076a 0x79c3eb801b00c2)) (q (w 0x3bc1e8404f815e 0xf4c08f40ab87da 0x2ac0b184111abe 0x16145bf88d3009e) (w 0x21cc298828f015e 0x14041988b87066e 0x6c1bd87b9049a 0x13e27487d700aa))) (q (q (w 0x1d5c48c84bb11d1 0x8745ac40ab8fe2 0x161410e8c2c8167 0x13a4057821901df) (w 0x1f7a096c01b00aa 0x20fc3fc412f88a2 0x1f8a0d2c5bf029b 0x5360a681a508ba)) (q (w 0x7c63fc81a70fe9 0x2be40fa86df0d51 0x7c416385990fae 0x8de027812d00aa) (w 0x7d60fa858b0aa1 0x7d442442418fc6 0x13c0f88241046e 0x13e02a80af025a)))) (q (q (q (w 0x1de43ac815505b1 0x55607b8846825b 0x1fac3ef87e30eae 0x5543b741f18eee) (w 0x1e3c435882b1092 0x1fe41ae87f482ab 0x13a0fac7791002 0x1ee2027c0550242)) (q (w 0xc040a642378662 0x8dc18080a500da 0x2dca052c01b1172 0xc54066822110f6) (w 0x34bc18b85c91b12 0x12d4304414d8602 0x290c3c089710ea2 0x29417f42418ef2))) (q (q (w 0x2802052c04f00aa 0x22e4126823710e6 0x91e027801b00aa 0x1d8c0338b430cd1) (w 0x14e2125c01b114a 0x27423780730736 0x13b40b28bbb0016 0x6c45c827313e2)) (q (w 0x1fe415787f4854f 0x2432177c8010e2a 0x29f42cd8b3f016e 0xabc38942f9858e) (w 0xbe43f587df0fc6 0x1caa177c05305de 0x21ac424882b055e 0x1a6a029c05305de))))) (q (q (q (q (w 0x1df45b189d30d56 0x1e3c3c4878112e2 0x9bc0c180531486 0xbcc13182a70316) (w 0x13c123824b114a 0x15427480a50036 0xa940c9821e80a7 0x177c51f86470442)) (q (w 0x4b40f88155058e 0x98c274824b00a6 0x15402780a5048e 0x33423e844680a7) (w 0x139a096c7db1286 0x2fc3f14155858e 0x4b40aa87950fca 0x59410f81930182))) (q (q (w 0x250c364412d826e 0x1e5405f80c082ab 0x232a05fc7e30fca 0x10aa096c12d04de) (w 0x4b43bb878112e2 0x2432096c1370182 0x9020b2c0cd058e 0x9063bc87510616)) (q (w 0x14ca0b2c165025d 0x7d40b2878112e2 0x14c060812d0596 0x1540528263048e) (w 0xa402a8121009e 0x14e01a8780809f 0x13a02ac9310489 0xd43ab40a585fa)))) (q (q (q (w 0x30446280cd0882 0x24c4250873e806b 0x334305860d04a6 0x2fc3f8412189d6) (w 0x2fe0608bb10242 0x48605080a908e5 0x2bb43cb81d90cc1 0x41c08484e91a32)) (q (w 0x12d44bb412d81e2 0x1fb43f587e30aae 0x4b40c880531c22 0x6c09b8aed0182) (w 0x13a4052804f01e2 0x41c0848816825b 0x3c409341658036 0x230c2fa804f03b3))) (q (q (w 0x22940b28750848b 0x1df445780c1108e 0x1a5412287890f02 0x6c274812d1186) (w 0x1d5a096c04f01e2 0x139c30587e300aa 0x45c3c04055824e 0x15636c82bd00aa)) (q (w 0xbdc02a80bf0481 0x223c0c98aeb0182 0x3464078821f10b2 0x13c052812d0036) (w 0x25c4521895280ab 0x8ec06080bf1762 0x93410282490ec6 0x3c468c813700aa)))))))) (q (q (q (q (q (q (w 0x6c052812d009e 0x21c540405589d2 0xb1c4e940bf8f72 0x143c23a80bf05b2) (w 0x87c078812108de 0x216405481070142 0x22c444a40a98036 0x2fc15e850f113a)) (q (w 0x87c45c82370db2 0xa0c16c40bf80da 0x7c405480c1017e 0x216403681071316) (w 0x29402780f10036 0x2a602a84e9025a 0x212441588470edd 0x7c416c8a3f10d6))) (q (q (w 0x1b447c812e817f 0x1cc45280c106de 0x93c0e080bf0212 0x1540548221049a) (w 0x3c400d812d09d2 0x5942ac4055809e 0x1ce02780551a32 0x10c0788239115d)) (q (w 0x1cc46186950632 0x1b12039c04f00aa 0x4243d38ce71062 0x2162054c0f1020e) (w 0x2cac506824f020e 0x15409a80730f72 0x13e01480a5009e 0x21e43d088910aed)))) (q (q (q (w 0x6c02784e9035a 0x11845c0883a80ab 0x193c32986831112 0x2cac07782210656) (w 0x2e3415e8061015e 0x9c45d88ab016e 0x13e428c802506b6 0x13a44f685130bba)) (q (w 0x35403887d703ce 0x6c0278055035a 0x15fc2be8232804f 0x13a44a3851312e2) (w 0x22ec59580b7057a 0x1b4110824f116a 0x1c4013821f073e 0x13c02a81ad01aa))) (q (q (w 0x10a2013c0290036 0x9bc14c80ad0b4e 0x254455a82b2809f 0x1562898519113a) (w 0x35f4059821d00c2 0x13a444d850105ea 0x1ce01387d70036 0x11cc2de809f0531)) (q (w 0x171a04fc26f08e2 0x2c414b8359148e 0x144429a809f009e 0x1f5c274889b0a02) (w 0x13e00d802705ea 0xa5c55b84650159 0x13c28785c50b96 0x13a444d850104de))))) (q (q (q (q (w 0x13e3eb801b004e 0x14442de8a7b00f1 0x13a444d85010b4e 0x1e601387d70036) (w 0x1e428788850b95 0x9bc027809b0532 0x13a444d850105ea 0x1cc01387d70036)) (q (w 0x177c6de812e809f 0x2f9c23840798332 0x5644e3409b8a22 0x2b4213809b0a1e) (w 0x2f9c588409b974a 0x143c2e1409f8a22 0x1e4060809b013e 0x64c02782bd051e))) (q (q (w 0x35f413781e703ae 0x13a444d850105ea 0x1cc01387d70036 0x114c65d873c809f) (w 0x17d433b80f311c2 0x75c0cc88c312a2 0x1cc027851706b6 0x86400d84e911a6)) (q (w 0x13a45bf801a809f 0x4d40f9894e80e7 0x13e0138073009e 0x14e060803500a5) (w 0x1b2a027c2fd009d 0xc4c0a6407381be 0x26e033818080f3 0x32bc6d9872f0ec9)))) (q (q (q (w 0xc0403c809b1b26 0x1cc06088d116de 0x1e600d804f09d2 0x19e03c80670305) (w 0xbfc5dd89f10059 0xde4108800f062e 0x1e671281e2805b 0x1fac3ed89bf0e25)) (q (w 0x2be42ea86c70fda 0x384386409b8bbe 0x1e2c55a87890f02 0x18403c809b8136) (w 0x6c013802d0182 0x29b2016c067009e 0x6c39a80799762 0x4fc0a08c58813f))) (q (q (w 0x2a1404d40a58602 0x15204dc21f014a 0x18404d823f0436 0x2344007809f0182) (w 0xb400d804f09d2 0x1e42e3402d80ce 0xc54146829500ab 0x19c016826f05fe)) (q (w 0x23da016c04f004e 0xc4c2e4800d1b92 0x19e5b78301062e 0x1e608f84a713a9) (w 0x11bc2358475009a 0x4ba026c317004e 0x33c07e409b8206 0x66445782ab0066)))))) (q (q (q (q (q (w 0x191c04d87710eee 0x64c46185df0d2a 0x27402680c1171a 0xbfc5dd826313e2) (w 0x19c045800f062e 0x6c08884e911a2 0x358a026c02d009e 0x37840938b370392)) (q (w 0x1bbc46185f50602 0x19e37d8bb115f2 0x27c4237847509b9 0x2ec403382ff1776) (w 0x230c478804f009a 0x19c17f409f805a 0x19e027802d009a 0x66445780330cbd))) (q (q (w 0xaac04d808b019e 0x7ac033826304e6 0x3045c6819305ae 0x177c04f86950c8e) (w 0x13a446881f11186 0xb4027801b009a 0x11ac0238078809b 0x171c23a82ff02ee)) (q (w 0x22741554047804e 0x191c0238b8d0326 0xa142e385150bbe 0x98c13782890516) (w 0x6c013831505fe 0xb4027804d09d2 0x171c23a884c808f 0x152033c28d052a)))) (q (q (q (w 0x19c17f828b050a 0x9c016804d008e 0x1f84060402d809e 0x1cc3cb8661008f) (w 0xb400d81070212 0x1565758072809b 0xbec02980350ea1 0x3c400d804d00aa)) (q (w 0x2e4c49b4035805a 0x5cc33086c50756 0x41c08487a719ce 0x19ca026c0f10036) (w 0x66c3c08751096a 0x13a402688c30d2a 0xb6016803501e2 0xd601380611271))) (q (q (w 0x1de455a82bf03f9 0x1dc43c588c9178e 0x98c04d82a510fa 0xc6409a821705fe) (w 0x1b1c2ef86470326 0x1360f5804315f2 0x2cd2029c70b1419 0x14a02ac13519d2)) (q (w 0xd45c682d7009a 0x16b427f84e911a2 0x13c371802d023a 0x4ea026c01b004e) (w 0x2a4537827f00aa 0x2e3446182d70d2a 0x3c4274803511a2 0xb4021811d009a))))) (q (q (q (q (w 0xd600d804f0dc6 0x9c09a8bbf129d 0x6c371802d006a 0x28442c402d8052) (w 0xac53383c11776 0x80c69f820506a2 0x13a430e8a4f0c66 0xa1461d40358036)) (q (w 0x131c08a404d8516 0x48a027c7530182 0x3c411d804f1882 0x93c23a804d05fe) (w 0x2e1c11a82210312 0x6bc01a818b1616 0x2c0c5e4861d06b6 0xb4014852f09d2))) (q (q (w 0x328a016c01b004e 0x940d582f30402 0x21b403881bd0576 0xb74140821f09d2) (w 0x6c01381ad0bf2 0x8c443d4025805a 0xc0418b8d891b66 0x9405b804505fe)) (q (w 0x87c11080d500e2 0x17e416e82810346 0xb400d8027035a 0x232c5ca85f2804b) (w 0x2dc0de82bb0356 0x19544ac8c35128e 0x14640128a0d0656 0x35403884e910da)))) (q (q (w 0xa0410f8221057a 0x6c0d680270bf2 0x1982012c02d05b6 0x41c4a7838100b2) (w 0x88415e80d500e2 0xec0788281043e 0x6b401385f9004a 0x43a026c01b005a)) (q (w 0x28341c08c8d037a 0x94078803b009a 0x88415e80d500e2 0x9c2fc8281043e) (w 0x9600d802d035a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,117661637206151),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,1884206),(14,1581162),(18,16107421742),(19,16644292654),(20,114),(21,9187564043226314301616),(22,12215107630),(26,1121528810581688366),(27,968359138142978079),(31,14161666199),(32,126456119214201),(33,704545),(34,136901480046743),(35,963870379506663455),(36,8855473070164016447518),(37,12766110782587434352666),(45,544998782669348889),(46,10671497262),(49,1080990362124369962),(52,10671415342),(54,16643981358),(55,13892837422),(56,1581239),(58,927820697337643055),(59,136901480046764),(64,136353804419104),(65,118208171581585),(68,532362277265581463354391060527),(70,1121502422705201312),(74,8855085709464812511264),(75,614087780321099807087578005536),(83,12987588777573664620576),(85,614082943732215466608904552480),(87,1941675),(90,8855365002462174257199),(92,14942015839136175546378),(96,14362787926),(97,8486430115492908425241),(110,118211393020039),(113,12618284562992717029406),(115,12618090910408166268998),(116,58830448975883),(118,3689641567411534798874),(121,1080977172480835616),(122,15089589791725851959306),(124,614053020235383619446033211424),(128,65289926773522866186215450),(137,8523359626942741372974),(141,7121258451406152687760),(142,1761313),(146,136903359135890),(147,157232310509594),(148,157232310509590),(149,927828944815702123),(151,7600878276728274206751),(152,569507429583138232027809628207),(156,1288079523287638033),(158,6641602578040927518753),(161,864770300876505120),(162,9187564043226314358990),(163,109416273105239433219063850),(164,7600761183137962770458),(167,1117019163707261062),(168,1035945575865385024),(169,1585346239040585744),(170,111832722409076285797564466),(173,11437274089914821189654),(180,80273610948643),(181,11142914320168420458531),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,9187564043220945027206),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(198,508963386433069073),(199,106114684551325),(200,1117024659453141020),(203,255045873156951779398740230154),(205,2147737626),(208,10847144912192706764806),(209,136901479964718),(210,7084094723085325230112),(211,864777995981283392),(214,127005875298350),(217,819747502366441519),(218,1035920284480225327),(219,6937153599133374494556157409050739),(220,1085467576962695215),(221,103371644007166287345803286),(223,1612345298024603689),(224,74960485185573310121115678),(227,8855473083358156079146),(228,508956790973792283),(229,968374535870005312),(230,9150666024533782659126),(231,869298094256513184),(233,117660629598240),(234,5755929149781794578492),(236,157240564908063),(239,108203325485551235583762470),(240,1342130966025822218),(244,94569476735023),(248,927841589400928310),(250,7600923336365927227456),(251,58337386221991740048621714),(252,208923651833916),(257,1121528813870252205),(258,132503030833198),(260,940906971161972505807587344411),(261,7600882804521855770671),(263,614090802119094960401670209566),(267,103915124482205),(271,96768433111086),(276,13577348635934796931113),(279,4169446095849420750865),(284,47832447049754),(286,2271877482961575959455378239143952),(289,827013467078185193479372202048),(297,8539508526081454214167449569779734),(298,7932816104309470052406),(302,7084346956007787855919),(303,8855234387083904811055),(304,1080981572138246225),(308,1378131176279400466),(309,123616908054458805644247046),(310,1121514516997644435),(315,168229104672791),(317,7600761162795521073184),(320,136901479981102),(323,3858418220154008267003485288378323949154730015),(328,6774572423133787505701355407032338),(329,544998782937825309),(334,9187347831406972903454),(346,13893034119),(348,864778549428363328),(353,7018243623467056189062014541496346),(359,1441218405574549536),(362,544998784414605372),(363,98967590600871),(367,74961296842312557837991967),(368,1035891693687857202),(373,886434588447329560670866243631),(376,1116993322700849286),(385,131952066846832),(387,53802880862790466075410464),(390,193140409412957761349448032266),(396,12214255649),(398,7121289988699044708506),(406,62128581632032),(407,74957570239678264253997088),(409,7121289988149288845463),(415,72543482204676532011409472),(417,74962256289156282127835178),(419,2292179711091979814528435387367455),(421,297135835857889432578000748568),(423,32704556089745844000011707178544847674259743891494),(426,9150670554527931424966),(427,193519885615136),(431,136903627759817),(437,2332742053813524032056022133964806),(438,299616249887962148147464618016),(440,1121528813870055600),(442,2454456318477427859907135211257862),(445,132506654875817),(446,71949333582535700106099808472150695968),(451,827484),(455,4192877687674134084470198527603607687471439926),(457,34155438284886500071178257),(458,616566985868164851538708660368),(459,100954161410918088182521873),(462,24832032869),(464,869295894964723857),(467,4243215057748501389391),(470,846809019775171640059864023071),(471,1085497264380280864),(477,1630361895557537869),(478,5302231072),(480,75264524642103917632946326),(481,264949393471234821048244518918),(484,69521389052606440527167622),(486,66498484158208914511577236),(491,517976086736068650),(496,511804786755282129721090455014657052999714),(498,1504334230762152006),(499,183623744045126),(501,74962256289195869042794602),(503,193519348719648),(507,7084252352374509142076),(513,13651626560119993008178),(517,123616354697173141394153506),(521,1711453627891933244),(524,66528037380128),(527,130869909614858717284794399),(528,3221610538),(530,12470404365078758055954),(534,1116992770864250967),(535,16443400338),(536,1823976541990764550),(540,916177787546131378791088799762),(545,106394327382983651711434784),(549,9187559539076595622088),(550,1080977170736742432),(559,20267261987),(564,126458401448087),(572,106695673542748772845748255),(577,698121170335785047),(582,106394622792125093753053216),(584,1693419988063158360),(585,136905372655817),(586,963875877668773911),(587,1035933475196633138),(589,30225543783293934528364575),(590,111829881506892948152139803),(591,1558296054712647754),(593,1558296054712582170),(594,1558295504352788506),(601,63779258458189),(604,123323420558923465891250201),(606,1810633),(607,7464543298711831151550780046180406),(609,819742553154920502),(610,6752183906659150979104),(612,118211392749703),(614,34760565381070958293868591),(616,43432857034774),(617,1841990940500246534),(620,3712052363661472594808757591334944),(621,34155844045687832680071199),(622,193520221224992),(623,193520221159456),(624,1585399024054894624),(628,227),(630,98968060395688),(637,720663361889673363),(640,98967590625448),(642,14563368992),(643,113652235457531251960594505),(650,14564114486),(653,111834124636345461234655251),(656,14429708334),(657,13208413748962376736809),(660,13282160193960348811304),(662,2434166482744992814041768730624034),(665,522480784801194034),(667,9187519004480456212649),(670,59489240974911546821687636308655530022),(671,1080992019110232232),(672,32702437332454480851705718958408879864043574444066),(674,126034796857422979273547858),(679,8486430078658799296554),(680,6107562016),(681,1396214294534086694),(687,8855301932278463332378),(691,97318255804463),(697,69521167660138608953352224),(698,13577312604388730609711),(701,1117019159479083107),(704,66526627758105),(705,8855401004871786881056),(708,8523364149782950002822),(710,1035933478015516705),(713,202317723639856),(714,927827292729311264),(720,58488060251110836929595731314622070809),(721,6126015639875505131857889691000838),(722,62127708831773),(724,2028466289331000243447085521903638),(725,16443408564),(728,9187514495932623872204),(733,614090802119094909275252056096),(743,9150666037733089607712),(745,5030631855191235327246594361122848),(751,432),(756,14315123789751604543522),(758,1837523629186318408),(759,15089887040847405711394),(760,3449143),(762,3514655),(763,3547439),(764,136901547188390),(765,3514641),(766,508954591950536735),(767,14942272545964605792262),(768,15052993574142812094489),(769,85771571175457),(770,3318043),(775,62129588265008),(776,14026473504),(777,3547423),(778,14499591230488700059682),(779,50033148305437),(780,15054128497742993547296),(781,3186983),(783,3186987),(784,12885172248),(785,2398324453952643661847),(786,262474420197709230964178378775),(788,124836680528061379620634655),(789,824246153117778006),(790,517973337956999210),(791,56628540203050),(793,9187564043223227007144),(794,109412029935226482185691215),(796,3186995),(801,105563787714593),(802,55009039670789640770813983),(803,3547447),(804,25502195772),(805,1116992770998689846),(806,80273610948709),(808,111230326070596808081096751),(811,67792960517181003908560911346530779167),(812,3547457),(813,3318099),(814,284758551601791844287769075746),(817,1035908187906162790),(818,299613227610234533879222730786),(819,1085495066498564256),(821,9150404777818888462368),(822,9187564044321865908271),(824,1035883993750577183),(827,3514703),(828,74962256122560482330673199),(829,3187027),(831,1080944184179867760),(834,614090803521155609590000640032),(835,8855148787351144816719),(836,3514711),(837,1080963973643501599),(838,1585333595462623264),(839,80273610948698),(840,111834788935341736169455670),(841,65289927034732198289334346),(842,3514715),(843,87421577379868),(847,8855085709465080946720),(848,126458199326809),(854,3449191),(855,3416427),(856,117659959222411),(860,2271889873848535090622518217998370),(861,9187577558973267247304),(862,7896134290842497769504),(863,3481963),(864,277331515939561726010775109666),(868,1666398390298755122),(870,50583642456090),(873,409870998880608273),(874,3416435),(875,3449203),(877,12886179873),(878,7932924197847889428614),(880,1116979576724447262),(882,2028456387322359838346022978994186),(884,7140002461224194863013769129549856),(886,5369356358),(888,1117024663345430617),(891,1121515067424448672),(894,8486326530504804843567),(895,16322417255883433553510406),(896,420),(897,424),(898,1085495067303846033),(899,86447051044034763492139034),(904,1666395090622799925),(907,1080990362124550243),(916,222657816272968),(918,1585399020699648088),(921,80273610948632),(922,127008090284239),(930,14351814606019314769930),(937,1121528813870309583),(938,8892199930625599651856),(954,1072086299564922611997169942559),(957,1837523629521862681),(966,1116998823077904544),(968,15054128486197316149280),(969,118209849516179),(971,819735405792378934),(973,864778550032515136),(975,927821796849270862),(977,30226576909058350736801826),(980,1085473625149415478),(981,9187523502031762809013),(983,819742553691799585),(985,113812741693515),(987,62129588273200),(989,9187559539074112233639),(991,990898031565185172),(992,8486475169637634523336),(993,130872971774374953070362647),(995,1117024664419754118),(996,11806461178467179749408),(997,66528171884635),(998,1035946124077326383),(999,13651707639209487368242),(1001,12987624833854648991776),(1002,1288077325875019807),(1003,11611234350),(1004,1116993323573420177),(1006,106394327382977051152007200),(1011,819754099772031030),(1015,235847391895578),(1017,69519949891265580780347408),(1022,157240296472607),(1028,247613398103517339262421909510),(1029,1117010918980239449),(1031,517972787999858726),(1033,864738961506172959),(1034,74962256185570741382225962),(1036,16617195866965004757603847772827697158),(1040,8560329705972183662639),(1044,11142698190821445197862),(1047,111834788547995332696752144),(1052,856712541380690738621169795098),(1064,8523413684433464639535),(1066,69823804979453883109654575),(1080,75264524642109965081051183),(1082,1080963428250681391),(1083,247616118039006004288682319906),(1087,9187564043226314096687),(1088,35738154827808),(1089,136355548889177),(1090,119310837670039),(1094,118761685672083),(1099,39881525563300034289831845689639165984),(1100,1044962122311327951),(1103,106114483216529),(1104,5906235424),(1105,1080990364070625361),(1107,3481959),(1108,517972787932479526),(1110,11544125487),(1112,16644751449),(1118,91277847448042775972798509),(1119,11806425149669892284448),(1120,131951865233501),(1121,428),(1126,1121528813870399654),(1127,1116980129165262968),(1132,11437526296992653131814),(1133,103908211294240),(1135,2028471242300489109506482273075206),(1137,203417369485362),(1138,1080977173152006176),(1139,113812339679265),(1141,5030512985441080751283901831839776),(1142,963850593868234838),(1143,1932180593409392672),(1144,3514721),(1147,864771402066083904),(1149,1360219033223684131),(1150,716152614094061646),(1151,3481903),(1152,61146921975065359761625190452133494818),(1153,9187559539076260069576),(1154,111230030706471565131251759),(1155,9150404751429401313297),(1157,86441553801710807428620317),(1159,56628540211247),(1160,1338197175528056898270826529612242982835339296),(1162,32702437332454480851705718958593374329127213252642),(1163,109416642148212796025290816),(1164,1117010367546597430),(1167,9187564034428744687763),(1168,7637816825065182904384),(1170,87421577379930),(1171,589407278523996618055524755309828464042016),(1172,1035933475129811008),(1173,1121528813870039087),(1174,3383631),(1175,846815671486617176786514157590),(1177,8523364149786036404256),(1178,75264155635160451558662291),(1181,86867257745438),(1182,55314222974075996373114912),(1183,75263601773401251372195872),(1188,711631969956159518),(1191,12886196257),(1192,2147737622),(1197,15054128486196711784473),(1200,1035927975893524519),(1201,12885434401),(1203,8486150855480492810256),(1208,1116979576859156510),(1211,66528171884636),(1212,136352328237113),(1214,711635265403674654),(1218,13208332681418425950255),(1220,96723216019022085041291296),(1223,7084369466306188484638),(1229,1116958681976791063),(1230,1080969473349263407),(1233,1035946125889749142),(1234,109412029908202684592807978),(1237,105559022370848),(1239,1121528812863619241),(1241,136352328261805),(1242,2271889873847502041422045460684834),(1243,13872496542212252172313),(1248,106115020226720),(1249,8486497688185728516296),(1254,1585329197147226129),(1257,66528171720760),(1258,6174736416),(1260,114363102494918),(1263,1441187618644819997),(1264,1085497268139204777),(1266,1121528813870252208),(1270,1085494518957400233),(1271,1585333594590093344),(1272,116010692018355),(1273,416),(1275,8486470661086043586694),(1277,30790016974870),(1278,118761685926023),(1283,8486475169637500305608),(1285,8486466158589753508040),(1290,1121523315976634537),(1295,1121530463808970968),(1296,11142342363015744405542),(1297,1116998271308333089),(1298,75264635363109005356892328),(1304,13651626560120932646962),(1305,6107627552),(1308,15089887047995372142626),(1310,106114483200145),(1313,9150449851754554531870),(1314,7932924197848493506706),(1316,9150666030035837517881),(1320,968380033428332691),(1322,16617195862012337906097615151594356742),(1326,14020966698481915174944),(1328,1666430276203339874),(1329,132504104575136),(1332,105563586011200),(1334,14563377184),(1338,106115221553325),(1351,118207567044679),(1354,14020070494803673833564),(1358,35737886392352),(1359,1080951332146298992),(1361,931005871429635979609993838622),(1368,63779258589276),(1372,136905372664009),(1375,103916131229846),(1378,63779392733266),(1381,118209782268051),(1383,16443408573),(1384,79170810601488),(1387,132506722107595),(1391,8855473062466562695215),(1392,12618090910408166268950),(1401,105562780213279),(1404,413),(1406,183626025787466),(1407,824246703410593939),(1408,74960522092585459152912544),(1409,1121528813870399686),(1412,1121523865128206516),(1413,136904768463029),(1418,136351656386614),(1419,117269494144196338226946082),(1421,122105197422654854925770786),(1428,819742553758810166),(1432,193519952330781),(1434,86871888756769),(1436,134702389682322),(1437,13825187918),(1439,118210788769938),(1441,98416425255046),(1442,130872972157190267312922656),(1443,1585329197416046624),(1446,968361341193633882),(1449,118208238706835),(1450,13577312603837364183087),(1454,69518621698681120282239015),(1457,63779392602162),(1463,6936795525814429106322),(1464,810742502202261534),(1467,132504104665261),(1468,886401642377635721902182293551),(1470,9187577545776375972001),(1471,15503999111),(1473,6936809038262578765978),(1475,132506721845420),(1478,8523413693231168536710),(1482,131955220938833),(1483,136349911556124),(1485,100617327558790),(1486,1121523862846480534),(1487,13577884615418080722992),(1493,968374535870103697),(1495,118207567511687),(1496,1278045),(1499,846778446919319706),(1501,6936795525814429106327),(1502,1035927977571672118),(1503,136902151151776),(1506,1121502421899878560),(1514,113809252556830),(1515,13208386729564038815782),(1516,13577348635934797389872),(1519,86866720808990),(1520,111834124528259073936080926),(1524,10603962398),(1527,1080977173152145472),(1528,35737819283481),(1530,292764765259038737),(1531,1116979573369020446),(1533,58034195243617188531666970),(1537,8892199937224012447774),(1540,136905372336297),(1541,1121514518809747640),(1546,1080977172481056822),(1552,927827294809628700),(1554,1121528811319795872),(1559,203417369329699),(1562,13577884589029197217822),(1568,10604380193),(1569,136904701386921),(1581,1121502421430042769),(1582,86447346507248549999083611),(1588,131955757547609),(1593,1504261105521393743),(1595,8855301933373747224606),(1596,105559156531255),(1603,869292596027170963),(1608,8486322008206566809616),(1611,1855545174051389472),(1614,66528171753532),(1618,66526292607008),(1619,136904768422068),(1621,824246153117777944),(1623,98967590600810),(1626,8486430115490425069607),(1630,1035883993079472151),(1631,702641815480746077),(1633,10470162465),(1634,8486213872887242481687),(1635,6174670880),(1638,1035926881885814886),(1640,9150620988537844391975),(1642,50029926801437),(1643,11437373169657520111647),(1645,15053083657681976754216),(1652,106114483224721),(1657,117658213883932),(1658,1666398390298886194),(1661,810745250980306975),(1662,1040455773099507878),(1670,193520154116128),(1671,6040526935),(1672,891425031574052344718489354278),(1675,208914994651196),(1679,8855473083357954695207),(1681,1010267275345448851108805279782),(1682,487304290122605574901487157182466651111458),(1686,16643981405),(1688,8855473083357954695210),(1691,75264229273503114548084790),(1694,927827290380312637),(1695,1121528813870096557),(1698,113255738122257),(1699,1585380324437917713),(1701,508942496047685664),(1702,136353267228750),(1703,50032946708506),(1705,4464621008333423632416),(1706,1585403422101864480),(1707,62128313196576),(1708,792356585258722879859044245536),(1710,9664438288),(1712,96722920708922994317451296),(1713,1080949679992332315),(1715,123617129618057371784257570),(1722,891425033308082321392344514600),(1726,1121502422705283248),(1730,846777346669387923),(1740,132506721951920),(1741,868445),(1747,108203104088588605979025455),(1759,35738154893344),(1767,1121502421430018193),(1778,9150620994039631102016),(1780,1121496924475957398),(1782,517964540790104090),(1783,66498041350774506225090708),(1786,136905372475561),(1802,508942495779250208),(1806,1504261105521385489),(1816,1585329197348937760),(1817,1585329197415661585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c01282050c65 0x68c2fc82dd0502 0x6c013802d035a 0x4340348180804b) (w 0xd5a013c0250216 0x230c478805d172a 0x9403785210182 0x2eec18b8cc2805b)) (q (w 0x17401681350266 0x44c0c587d7004e 0xa401285210036 0x6141768b76805b) (w 0xee016818b006a 0xc0418b81a50155 0x14cc46c87e2809b 0x13417f826302aa))) (q (q (w 0x1b5c2ef86470b32 0x64c03680c10e02 0x44c3eb8205043e 0x180c1fb404d8a42) (w 0x4cc5dd8301062e 0x1b401d804d026a 0x1f5c013805d006a 0x148400d81130316)) (q (w 0x9e014802d004a 0x148403784e919f9 0x6c01381ad004a 0x9662e88488037) (w 0x2ec400e881513a9 0xbd40e7813502c2 0x1ba410a402783ae 0x1c0c47f88c311e2)))) (q (q (q (w 0xbd40e7813500c6 0x9e0eb801b004e 0x153a016c6e912c1 0x34c4317885f0aae) (w 0x75c00d81c7006b 0x165c1044027804e 0xd7c08086bb01ee 0x33ca01dcaf90dde)) (q (w 0x11d401d80c11216 0x71c0b08bb113aa 0x4d403188c30bea 0x23c401682148077) (w 0xec38188ff1186 0x12417a808d026a 0xd4013801b03ae 0x9e00d81d7038e))) (q (q (w 0x210a01ac4130039 0x1caa01dc2d503aa 0x92026c865031a 0xa4c422404f8626) (w 0xc4c0c8804f0076 0x13e46185f50602 0x2a52029c1610f19 0x14c012801d1762)) (q (w 0x13c17f82630f9e 0x2be437788c30bea 0x132012c7010dae 0x4e4393403b8076) (w 0xec3c58845009f 0xc0418981cd0322 0x194201dc8c30bea 0x30423784751466))))) (q (q (q (q (w 0x2be436382e10086 0x13432540538036 0x27c43e780530b32 0xec17f8bbb04c6) (w 0x1c0436b8027004a 0xc0401a40258036 0x1c1c3b5403b8626 0xec3c587ed1ac6)) (q (w 0x28f4276403b8626 0x95c19b404d9b9e 0x33144fd405385ce 0x15638085f1054a) (w 0x1ddc3f18cd50ead 0x33a415e813500aa 0x14c276825114ea 0xec17f8263009a))) (q (q (w 0x2be437788c30bea 0x2be437780348077 0x1daa01ac3130602 0xd43c58845009e) (w 0xd646185f50626 0xb9c19b81d1194d 0x14fc2d585c4809b 0x13e6f784bd0896)) (q (w 0x1c4c3f5822f0fd9 0xaf402a83190fc6 0xaf402a404f809e 0x2ec40b187dd0672) (w 0x13c59a88c311e2 0x98c04e804d09da 0xec01a82ff16de 0x9600d8027004a)))) (q (q (q (w 0x1e2c68f8a4919ad 0x354c1eb87fe804f 0xd0c02481c70d16 0x1894093403587d6) (w 0x2de4400403b92a2 0x1363ff88070fb6 0x6c027c703114e 0x23ec2c9877480a7)) (q (w 0x23fc0298055845a 0x1c0c2ef820f0d8e 0x1a2c012801b15f2 0x14e00d8025041e) (w 0x1c042f8804f004d 0x1665218aa2809f 0x8b43388bd91445 0x2be4363801b0aae))) (q (q (w 0x9c027805907d6 0x17c402980430632 0x6c57c87010dbe 0x1a0421c4027804a) (w 0xf0c269863504ca 0x146c06480cd061a 0x147428f81dd12a2 0x24a40ce83d71152)) (q (w 0x1e643fd880105d6 0x13e38188a70ffe 0x13a029c90110bd 0x2be436385df00aa) (w 0x1f6a02ac70311fe 0x1e543f2805989b6 0x27cc36a86af00aa 0x176116821280ab)))))) (q (q (q (q (q (w 0x1e1c3bb8779033a 0x15638188ff00aa 0x18613282bf0549 0x219c45e89151221) (w 0x17c403080678e2e 0x1c0c38088ff114e 0x1fb44308d1f1006 0x6c02a87b510a6)) (q (w 0x9e01385ad004a 0x147c155836906d5 0xbac0ce83d71152 0x1563ff87fb1002) (w 0x96012894f004d 0xf0a013ccbd12a1 0x324113880f09e2 0x2544487803b0a36))) (q (q (w 0x18436b88c30bea 0x1a60b687010be2 0x230c2fa845f0075 0x1ae201dc70311fe) (w 0x1f242db85b90722 0x1b6163864f0dbe 0x1be13282c10549 0x10c429184f102f9)) (q (w 0x7740ed84e51b4e 0x18bc01d851b0192 0x229c47f895108be 0x67403786d70e06) (w 0x6c039c7010be2 0x7742698d2280f3 0x18bc28d80c9038a 0x1c0436b8951121e)))) (q (q (q (w 0x1c0c453819d0a12 0x1ef42bd886b011b 0x1e600d856d00f2 0x1adc33d85ff0849) (w 0x10d41c885290d66 0xa8c4e985b716c6 0x2be436f81950542 0x16da04dc0c90b32)) (q (w 0x8541e182c9038a 0x27e04d806f0426 0x1f54093851b0192 0x1b7c46185f512a2) (w 0x17c438188ff15f2 0x212c3d687010dae 0x1e4432859910be 0x16da03cc56d0036))) (q (q (w 0x366417f40a189e2 0x16cc3088586814b 0x6448782a90442 0x1464133862f0786) (w 0x148c4c2859100de 0x1e244a4819d1b4e 0x1e0c3c389710f1e 0x17c438188a700f2)) (q (w 0x1e600d87010dae 0x32742ec83c511bd 0x26604c86ff04f2 0x2640cf80191151) (w 0x17d44a8812701d2 0x1b5c2c886ef1186 0x1c0c45385070e02 0x1fac04ccaf90dbe))))) (q (q (q (q (w 0x1a445de87f10c96 0x1e543f287e90eee 0x6c38086d700f2 0x139404640a9804a) (w 0x1c0c47f845f0076 0x6c2d6803b8ada 0x76c296408d804e 0x2ae487862f038a)) (q (w 0x369c4c2838b0e22 0x1e0c3c387891292 0x229c36b808d0ee2 0x15b400d87030e02) (w 0x23601280a90b5a 0x17342aa830103f1 0x1ea417389e1066e 0x176c24c87e2815b))) (q (q (w 0x167c2c88ac504f2 0x1bbc3f281eb032e 0x2c638086d715f2 0x2b411087750fb5) (w 0x15b43f38d371812 0x336a056c7e50f2a 0x641c581c509a6 0x2ce454880f0426)) (q (w 0x3a405980b10159 0x15b44a881270a36 0x177c28a87950b5a 0x2be437788c30bea) (w 0x1c0436b870311fe 0x1ddc3f58bbd0fd2 0x9400d80a9011a 0x7b43fd823c811b)))) (q (q (q (w 0x243c31783230386 0x2b633887fe8153 0xcf4579807b0151 0x4d42b6890f0442) (w 0x5bc132807b857a 0x3340ce82a90556 0x1c042f880430632 0xaf44db40a98036)) (q (w 0x309419e874710ca 0x2b45318ccd04b2 0x9457c86df0152 0x2a60468043026a) (w 0x274a058cc030ccd 0x17c44c782a908b6 0x2fe0ce88a90e02 0x1de405f80610155))) (q (q (w 0x22a428c838b0162 0x229c2f887891b4e 0x1e1c0ce87030e02 0xc6405487710f06) (w 0x6c04681350086 0x72012c0250ada 0x77c3a7406187ae 0x98c15580bd003a)) (q (w 0x229c03081d705fe 0xc3c38085f10e06 0x1cc4374061833a 0x1f2c031406180c2) (w 0x18e430885f0aae 0x7742f487450251 0x155c114806303b6 0x212c430885f10ca))))))) (q (q (q (q (q (q (w 0x17d413a80610f5a 0x18657c86c71186 0x2efc6be808510e9 0x186187806100c7) (w 0x1b5c35f84db009d 0x369c278816d0e02 0xd43458703114e 0x1a4510403587d6)) (q (w 0x1c0c35f88ff009e 0x13e0ce87010dae 0x1ed442980671005 0x67401a85ad009e) (w 0x1c0c45388ff04ea 0x22fc1638052806b 0x21843ff822d1a96 0x193c03080350f5a))) (q (q (w 0x18a01acaf90d8e 0x8b4487404f861e 0x1e3c027877900a7 0x1e2c3c4819d03be) (w 0x1c0c45380350f0e 0x16442e3864a806b 0xbfc131828b050a 0x1b5c18781c703ae)) (q (w 0x1645de85150e02 0x1e543f287770fda 0xd6012801b006a 0x1e1a027c30f1af9) (w 0x6c4878027804e 0x89c1118d2480b3 0x1dc43c189490ef2 0x164110804f0076)))) (q (q (q (w 0x9413a80790b5a 0x1c0c45380350ada 0x9e00d8027033a 0x7740ed851b032d) (w 0x23fc210821312a2 0xee38086d70e06 0x2cc3ed8223032d 0x15b413a85ad009e)) (q (w 0x16611087e50f2a 0x1fc4348864b0131 0xec28d80e900b2 0x17d413a8951024e) (w 0x1b5c38188ff1186 0x1fa43f287950e02 0x9c3f58bbd0eee 0x9e012801b006a))) (q (q (w 0x4d44e0825b1881 0x6c48780ac806b 0x1e3c58582fe8077 0x2fc45682630a32) (w 0x1e1c3c48be11b4e 0x229c36b80350076 0x62c00d87030e02 0x9c18c8043004a)) (q (w 0xaac0b7807a8077 0x334056819d19ae 0x6c38085f10086 0x22f405f854080b3) (w 0x1e244a48779033a 0x1643b887830f0e 0x1c0c47f88a7006a 0x9413a801b0076))))) (q (q (q (q (w 0x15b401383190086 0x22b4187831c806b 0x4d42c6803b8316 0x16600d8025004e) (w 0x6c013890f0631 0x154401406180b2 0x10c0668cd70646 0x17c438188a70632)) (q (w 0x6740308c770e02 0x4d4012803b00b2 0x6c01a80270632 0x9e2cc806c804b) (w 0x230c2fa81d90049 0x164413383c2806b 0x18bc05585990a46 0xe2c38086d70e22))) (q (q (w 0x229c6d3819d1152 0xaf45bb403b8e06 0x88400c8b870552 0x1c042f8890f0076) (w 0x369c28c819d1152 0x1562b68703114e 0x1e244a487830ee2 0x15c439484de80b3)) (q (w 0xe2c46188f1121e 0x76c0be819d1152 0x252438887830092 0x147c3b887010dae) (w 0x229c3c48da70f16 0x6c01a87870e06 0x6c01a878700b2 0x263c00c82a88093)))) (q (q (q (w 0x1dc42f880ab0076 0x1c0436b87110f06 0x369c0ce88a90716 0x25242b68703114e) (w 0x1e2a01dc7870f12 0x1243bc803b00a6 0xd600d80350f0e 0xee0b6816b0f31)) (q (w 0x184c01a81270eed 0xd601280f10bbe 0x6c024cb7f10a9 0x166311821280a7) (w 0xb1c2cc80a1004d 0x704113802680c3 0x2be43c187710ef2 0x7243a040278f1e))) (q (q (w 0x230c2fa81270e96 0x2f439e8951017a 0x166404f406392a2 0x191c40388010ff6) (w 0x17dc22f8af90dbe 0x19e06480c50bbe 0x2542034c3c30429 0x16411380611336)) (q (w 0x254457c86df09fe 0x177c2fb801b08be 0x18623a869280b3 0x212469683ab13aa) (w 0xa7c47183c280db 0x16dc10a806f0592 0x7403685990136 0x19c1bd88210a32)))))) (q (q (q (q (q (w 0x1b7c32384ff00b2 0x15b438086d715f2 0x6c22f812710fe 0x31405b85df0bee) (w 0x1f5406089510192 0x16627488c30bea 0x20946a6809f1055 0x3140648059103e)) (q (w 0x25443ea812708be 0x17dc46185f509fe 0x2be436f85df0c8e 0x6c274887f0ada) (w 0x2bf202cc03500c6 0x1e2c461867717be 0x16da031c0590efa 0xdec410851912fa))) (q (q (w 0x21fc01389710f1e 0xd427f80630ada 0x6c57c86df09d2 0x14c023402780b2) (w 0x11e01a802709d2 0x1074461868901c5 0x13a4024877f0f02 0x6c0238035004e)) (q (w 0x305423c8e30804f 0x1fb43f1812f0182 0x102a023c7df0a2a 0x177c32c8645059e) (w 0x7c4369875480a7 0x14c3ed837b0fc6 0x1fc43f287950c32 0x230c47887770336)))) (q (q (q (w 0x11c3ef84e910fe 0x9c3bb80350036 0x149c3d1868c808f 0x352c2ba83ff1202) (w 0x23c41168b55117e 0x1b1c2ef86591186 0xa1a029c55715f2 0x1544519841d07f2)) (q (w 0x1f943ca87770fc6 0x1fb446186950bea 0x1fac28a87350182 0x1660138035008e) (w 0x2464652838f0d19 0x1b7c32587f10182 0x15b44958af90d32 0x1454023873500b2))) (q (q (w 0x6c01a84ff004e 0x1bb405b8a8e804f 0xd61f984d11aae 0x11e17181a90bf1) (w 0x1662ef87c309a1 0xd43fa4063845a 0x28e425c40679006 0xb3c205861880db)) (q (w 0x1fd42fe87f680df 0x1fd401a80739006 0x11e471887f8806b 0x2fbc2ab834708ea) (w 0x13fc03887991002 0x1ca03cc06308ae 0x1e6038807900c6 0x38546a586c71201))))) (q (q (q (q (w 0x2d4412807b95f2 0x13fc03c879d0fea 0x16b400d802700e2 0x19e033807280f3) (w 0x28e4558859d0bd9 0x1ab41ff81bf0f46 0x352c3db84e5192e 0x209457c87011c2a)) (q (w 0x18c411881f0f3a 0x1c403c8067045a 0x1e8a033c01b004e 0x352c20c8ab105a6) (w 0x20ac6a688251c2a 0xd4031881f0f3a 0x6c013806700e2 0x1e443bd874a806b))) (q (q (w 0x2112031c3ef10a6 0x28e42f7859f1a2e 0x214c35286f900c6 0x200c11382230f6a) (w 0x17fa033c01b00e2 0x24b442283e50032 0x28e458d80630d32 0xc9c0948127060a)) (q (w 0x214c03386590c26 0x200c11388270f6a 0x4a2033c01b00e2 0x2c6c35286130172) (w 0xbc3a582cd0b42 0x17e43c981b10cfe 0x88c1138067057a 0x209c3da88530036)))) (q (q (q (w 0x1d2a033c0711006 0xca41958a3905a2 0x1a9403186290c9e 0x214c00d8067083e) (w 0x1c440188270f6a 0x209c343883680c7 0x3a407a84b880cf 0x25440cd874b11e2)) (q (w 0x18c38b88c3077a 0x219c41387b510a6 0x1964478806e80c7 0x21bc2ef88c30936) (w 0x209c401806700c6 0x1c401a88530f6a 0x1fda01ac01b004e 0x1ff45a240639026))) (q (q (w 0x26456240678c26 0x1dc42d6807a80df 0x1de4116860e80e7 0x1e2c3c4801b00e2) (w 0xd601380350efa 0x84c07887ef0c61 0xf0411081fb05fe 0x329c69f82b1055a)) (q (w 0x5140c987ab0c66 0x14bc46680471606 0x6c01a802709d2 0x195c0d3843880f3) (w 0xc26982630cfa 0x2cc0c9819f0576 0x1b5c05b808f01d2 0x13440cd83bd0bee)))))))) (q (q (q (q (q (q (q (w 0x1ffc49485df0e02 0x1fd43cc87fb1002 0x36fa001c5ad00e2 0x23c41f785a100da) (w 0x212c3a3806d9186 0x117c02c82270446 0x1d2203dc5df0bee 0x3a40cb406d80da)) (q (w 0x1b427283051222 0x117c1138223011e 0x2366df85df0bee 0x1d0c07480bb0dfd) (w 0x13bc0bd884f11c6 0x26604787010dae 0x3a42fc81930165 0x1b404684e5057a))) (q (q (w 0x23c2d6829b0132 0x89c111819b09a2 0x177c2fb845f00b2 0xc9a036c56d00f6) (w 0x88c11385a11472 0x1ee327869912b6 0x2c5c30d81a100d1 0x167c5304069844e)) (q (w 0x2cc0c981970576 0x49c05b808f01d2 0x17d4272822312a2 0x1b5c2ef85f71186) (w 0x1ad46ba408d8e02 0xaf40df86150bf2 0x220454e8309060a 0x26638086ad0b5a)))) (q (q (q (w 0x1e7441284e5011a 0xc0368823103e 0x6c03c85ad0ada 0x1d3a001c035004e) (w 0x186c2d1406d80f6 0x89c58d8b170862 0x12b4030407988be 0x2dc3fc89ab0756)) (q (w 0x186038880109a2 0x1c403081f50fed 0x2be442d806c80c3 0x6c2ef85f708be) (w 0x3274324887680db 0x27bc4da85b7063e 0x1bbc36f88c311e2 0x177c32c82cf15f2))) (q (q (w 0x152c2c8407b8b32 0x5c13483e7042a 0x2c5c03486390032 0x15b403d806c8033) (w 0x177c2fb845f09fe 0xc030801b00b2 0x85202cc027006a 0x12ec07f406183c2)) (q (w 0x19dc00c406d895a 0x117c38086d71186 0x25da00cc5df0bee 0x164403682150a8e) (w 0x1a41348001002e 0x181438086d7011e 0x658b86391636 0x5e048809316c5))))) (q (q (q (q (w 0x126c4a88001024d 0x17dc30982cf0003 0x6c41285df0cb2 0x1e7440f84ff0536) (w 0x20ac2cc80710fea 0x16601380590006 0x1664400892900dd 0x1e643fd87ff100e)) (q (w 0x6c01380710536 0x25da036c00300b2 0x10941a484370d82 0x196c31c82690d92) (w 0x88c1138b1b162e 0xb3c2fb845f0eea 0x187c03040918cb2 0x1dd41118b17032e))) (q (q (w 0x16d2030c5f708be 0x1b242c884590a06 0x18e4048821504d2 0x18458b80fb0066) (w 0x230c2fa81270eea 0x1b5c57c86df0bee 0x177c32c82cf0e02 0x36fa00bc951002e)) (q (w 0xc1431e859104ee 0x67c0cb84310b3e 0x1dd407482230166 0x216c43588650af6) (w 0x17dc22f87010dae 0x13440cd808f0bbe 0x217c00c87748067 0x177c2fb845f1096)))) (q (q (q (w 0x66268819b011e 0x117c00b84e500dd 0x5e2cc85df0bee 0x2f5c074819f0dfd) (w 0x13c4277884f11c6 0x16641678019002e 0x66c22f808f0066 0x177c2fb865909a2)) (q (w 0x6638086d70d5a 0x208c40f80171055 0xc02c806d0032 0x15b4013829b0036) (w 0x88426c4003806a 0xac410183c107da 0xd6c3d58ca716e2 0x13a45818513028a))) (q (q (w 0x1c43bc852f008e 0xd400d80030efa 0x359c54e4017804e 0x23c430c807b1102) (w 0x5c3c780199186 0x1dc401a856d09fe 0x9c03887790f06 0x5e00d80030efa)) (q (w 0x1e243c08be90cb9 0x5c3c387830ee2 0x36fa001c0030efa 0x17e431682bd0ba2) (w 0x1ad46888193041a 0x1ab42d6859f0c2a 0x26411382230e02 0x13cc2ba8852802f)))))) (q (q (q (q (q (w 0x24cc24a403389e2 0x1fe201ac07112a2 0x2dc37e8263093a 0x17d40388951024e) (w 0x24a438086d71186 0xad400d8035122e 0xd603889f30d5e 0x166038875300c5)) (q (w 0x125c0f5859f032d 0x1bf4059826300ee 0x49c05b808f01f6 0x230c2fa85ad12a2) (w 0x1fec3cc85df0bee 0x16403887ff1002 0x6c01a856d0ff2 0x9c00182b500e2))) (q (q (w 0x1cd40658836806b 0x28cc52e847500d2 0x177c2fb8659095a 0xcc26d84ff0dde) (w 0x49c0478af90d8e 0x21144a888c30bea 0xa6c03384db10ce 0x1c42ef85f70076)) (q (w 0x6c57c86c70066 0xdc415680a480b3 0x854078822103ae 0x14bc2fb812700ce) (w 0x16427488cd0326 0x230c2fa85df0036 0x16601a80270006 0x1c5c37e801714c1)))) (q (q (q (w 0x136c05b886710c2 0xec38086d712a2 0xcc03885df0bee 0x6d2030caf90d8e) (w 0x385415e85f90f76 0x18400d40638036 0x2343a44061856a 0x2c6c21880bb0e8e)) (q (w 0x17e415e8dbf060a 0x2e6c0da88e3005e 0x88437e8c0904c6 0x117c03380b7011e) (w 0x16b400d8951024e 0x177c2fb88c30bea 0x1842b687010dae 0xc15a803500b2))) (q (q (w 0x61c6534035804e 0x1662fc866d036a 0x1fe2030c8eb0fed 0x1c440387f7075a) (w 0x2122033c8c30d12 0x1e424d406d9a1a 0x254406380cb024e 0xb3c2fb88c30bea)) (q (w 0x1242037c5df0cb2 0x1cd423a8af90dbe 0x11d428c806d00ef 0x23c427487351132) (w 0x19e03380799186 0x31c06580690935 0x1964696895114ba 0x2be437785df0bee))))) (q (q (q (q (w 0x6c435883b0f7a 0x1c0436b839d09fe 0x1bc000883480d3 0xb3c2fb88c30bea) (w 0x62cc85df0cb2 0x1be0b7817119e9 0x1b5c037839d0001 0x1e403380690e02)) (q (w 0x9c27f829b0036 0x3792000c003006a 0xdc0a7406780e2 0x406e80411092) (w 0xde0138003006a 0x34b44248483029d 0xdc00480411076 0xd400180270002))) (q (q (w 0x1de411680728003 0x12c42f6403580e2 0x2a5451c84b30a4a 0x1e3c1698971186a) (w 0x1b1c3778781006a 0x8b457c8e151a96 0x1de43c187710f16 0x6c000878900e2)) (q (w 0x1da01ac02709fe 0x1d4c44c878f0a32 0xd400084e90006 0x165c5f48544806f) (w 0xd6c0738475143e 0x13a4581893b0f02 0x1a244f9877f006a 0x43c480371186)))) (q (q (q (w 0x1e3c1b68780806b 0x13fc01b877f006a 0x43c1800307ba 0x64c2fc8bf6806b) (w 0xaf4038877900ba 0x1c43bc878b1c2a 0x6c00085df0bee 0x2f543864037804e)) (q (w 0x1e0c3b880990456 0x15b43c380710ef2 0x15cc3c0405d8f9a 0x1e1c4a4805d0f1e) (w 0x1e0c3b8801680bb 0x1e3a00bc0710ef2 0x10742c780170082 0x1743bf80090f02))) (q (q (w 0x1c0436b80370ada 0x1e2401a87871292 0x6c01380030002 0xe02d87388003) (w 0x4d459a8ce90279 0x2467d818e8013 0x266218135177e 0x295414883bf093d)) (q (w 0xc6200bc3650dca 0x253c00040278472 0x13a45bf8850806b 0x2403882df06b6) (w 0xd400d8001023a 0x10c03880268013 0xd4038802501e2 0xa72004c0010012))))))) (q (q (q (q (q (q (w 0x1b8418c4025826a 0x4004802500e2 0x7c03a4001806a 0x29a45a340098266) (w 0xdfc59f40258fea 0x355c23a893e804f 0x1e6c30b8696806b 0xd43fb4037924a)) (q (w 0x6a01ac81b106e 0x94401404180ea 0x16e5a38d3c804b 0x9ec16283f30e95) (w 0x2ec46b080f3198e 0x6c2ef865911ca 0x17606080010106 0x6ca034c5a50fe9))) (q (q (w 0x13a400d8b8d0a6e 0x402b805d08ae 0x1be4ce842080bb 0x171c0eb8b3905fd) (w 0x351a037c88500de 0x494037846f08ea 0x2a740a98301057a 0x230c47288f10d3e)) (q (w 0x2c4288b95133a 0x13a402e801b0082 0xdfc06c8b3e80df 0x1be000806f000e) (w 0x12fc1628b9f0e95 0x14dc4108a9d0a32 0x1bc57c86c711ca 0x6c02e899d09d2)))) (q (q (q (w 0x16e02d8d4a80bb 0x1be46188f10606 0x281c23a85950e59 0xaf403781251816) (w 0x23c40418bb11ac2 0x1be2ef86591186 0x1a3c3cf8e310cfd 0xd5c13084e080e7)) (q (w 0x1bc03bc0c111e2 0x174461800111ca 0x28942e3406f8036 0x1e65b78b39030e) (w 0xaf417f80410016 0x1a7c04a81d70602 0x267402e88e50842 0xbfa03dc01b00de))) (q (q (w 0x75c18082bd00f2 0x2394210869f012a 0x1bc4ce807b000e 0x16a02ec01b00ba) (w 0x2394461855f11e2 0x3c4082805b9762 0x176000801b00ba 0x2d141be822d0605)) (q (w 0xcfc401406f81b6 0x1e62ef80db00de 0x1ee00d889711ed 0x84a046c0510001) (w 0x2e340c9808d133a 0x177c2fb807b09d2 0x6c000805d00f2 0x3584034875880f7))))) (q (q (q (q (w 0x34410582b7057a 0x200a034c2710606 0x26745a2808d8572 0x1a403d80d700ae) (w 0x400d85df0cb2 0x18c1cb407b80ba 0x1445ca8153006a 0x19dc03c88e500e6)) (q (w 0x196403488c311e2 0x402e807b0bbe 0x90c40140358036 0x15c4ce8b450fee) (w 0x1e433b803501ae 0x6c03d88c30bbe 0x162201ac05d0002 0x14c657405d80ca))) (q (q (w 0x60c0bf818102d2 0x6c326867f11ee 0x13fc02e80c100ca 0x2152029c001006a) (w 0x50a02ec01b09d2 0x18e57c86c7120a 0x1f8a034c30300be 0x17c060858318f2)) (q (w 0x174034822d153a 0xd400d80530606 0xd4000806b0002 0x5d40bb82fe80a7) (w 0x23dc028806280bb 0x19402e40639006 0x17c34f80698602 0xd4000801b00c6)))) (q (q (q (w 0x54018880880c7 0x1fc03e83930876 0x325c2028e33139a 0x5b441485931922) (w 0x17ec47885f70d8e 0x230c2ef8af90842 0xc0c045805f133a 0x18c02980350036)) (q (w 0xd4000806b0002 0x106c5f8834a802b 0x8b41ff8ded13aa 0x193465f86cd1a9e) (w 0x24943cd8a9f006e 0x41408680f11652 0x36426440318216 0x14e5fd87f8806f))) (q (q (w 0x37b46a5830b0ec1 0x3045d8855f00a6 0x4140788035006e 0x42d680150062) (w 0x24d43e640158036 0xad400d80650dba 0x352c49e80688063 0x1a615a80638036)) (q (w 0x1a44228c691a19 0xc446188f103a6 0xc600a80350002 0x32fc36e8ded11d9) (w 0x434082810b124a 0x5415a803101e2 0x24ba00ac001006a 0x18840ab8043023a)))))) (q (q (q (q (q (w 0x4cc05b88c30d12 0xc600a8001026a 0xc401ac1050db5 0x174a00ac0150002) (w 0xc634284ff065e 0x2a74111888307c1 0xc4524886f13de 0x173c34285d309fe)) (q (w 0x2be436f88c311e2 0x542ef85f70076 0x215402640698036 0x6c38086ad09d2) (w 0x1364018069002a 0x13406080030fb5 0xc0a001c015100e 0xc04032805d0cd6))) (q (q (w 0x54000801b0b76 0x1a4035800300d2 0x4c1ba40038002 0x21bc33f88451182) (w 0x9401885d30066 0x2be436388c311e2 0x4e2ef85f70076 0x2ca454f8d530f35)) (q (w 0xdc0604025919e 0x220c4ea403180a6 0x94018866b1182 0x434082810b0026) (w 0x400d800301e2 0x355c4754003802a 0x201c3fb84ff08fa 0x72c3fd880300ce)))) (q (q (q (w 0x4e00180150002 0x20ac40e836d1035 0xcc3e384ff065e 0x6c03c8af90d8e) (w 0x4c00180150002 0x12940478016804b 0x2b8407384a907be 0x1bc42468ca5083a)) (q (w 0x1a544788079106e 0x230c01786770d12 0x1ed4437867f108a 0x94181882710a6) (w 0xc00a80010036 0xc0098063002f 0x13fc1b640258002 0x21bc42288370f8e))) (q (q (w 0x177c012806f10a6 0x6c009801707ba 0x4e00180150002 0x23402b899d0989) (w 0x6c009800701ae 0x6a009c0030002 0x4c08280f100b6 0x42c17882b50002)) (q (w 0x40018013021a 0x22c41294003802a 0x5408e80430e02 0xc6409a8133016e) (w 0x4e0018001006a 0x4d457f89630119 0xc00080350026 0x198c04489f68007))))) (q (q (q (q (w 0x4e0bc825511ee 0x180200ac87f0035 0x1ce4155836704d6 0x1ffc494819d130a) (w 0x177c38086470d5a 0x1fec3ed87f50ff2 0x16a43a340178f32 0x9642587ad1082)) (q (w 0xc665a815b0e79 0x31e416289a50e91 0xc4012819d0552 0x1abc2ef8647028e) (w 0x2edc174402593e6 0x26bc217812516fa 0x331c23a83ed140e 0x1d02018c49313aa))) (q (q (w 0x1fc4508c7301d6 0x357411583f517ea 0x17ec59d8d9b00a2 0x3082019c8c30cee) (w 0x112408c82bd13be 0x1f040288039024a 0xc423a89c3140e 0x124c01989d5198e)) (q (w 0xbc00b802503ae 0x27dc05b85df0cb2 0x6c00984e9002a 0x32ba009c0030002) (w 0x1e7c3cb8663099a 0x5e40c1817f0302 0xfd41ab40178036 0x30c012c73d0e12)))) (q (q (q (w 0x30446188f1005f 0x5c02884e9072a 0xc00080130182 0x2ec453687c08027) (w 0x27944d184270926 0x1d40428083010e 0x5e00580d316a6 0x10742568819093d)) (q (w 0x1d0406783f1074e 0x1cc439b873d0e8e 0x1a2406181bb06ae 0xc646188f10d2a) (w 0x1cdc3a384cd0e91 0xc600a80308067 0x1c0436b839d09d2 0x4c04580170182))) (q (q (w 0x4e00180010036 0x277c40385810e71 0x20c5d889d5172e 0x230c47889791aaa) (w 0x4c00085df0cb2 0xe60dc8b8c802f 0x23c404b80f90fa5 0x3041ce80391186)) (q (w 0x1c0436b84e9002e 0x4c001856d0036 0x304458842c8027 0x1c06c8bae802f) (w 0x30c02b80248077 0xc00a88c311e2 0x4c01d80c109d2 0x401d80170002))))))))) (q (q (q (q (q (q (q (w 0x51400b40138026 0x85c5c18ca6804b 0x14bc01e8167173a 0x9545d58047119a) (w 0x36c099829b13ee 0x14bc3828632808f 0x9b448f80751bd2 0x11c00582710f9a)) (q (w 0x406d80030036 0x1cac00c8718808f 0x2d1422f822b0e3e 0x2eac27f85df0bee) (w 0x660e580db13ee 0x7a416b8abf05fd 0x2b2c3c989b313da 0x6400582710f9a))) (q (q (w 0x400d80db008e 0xc00984e90ada 0x81c5d883ae8033 0x79417f831703fe) (w 0x34402281b7001a 0x1c6a022c8c30d12 0x100c518892717ea 0x1bf41318b9b00a2)) (q (w 0x177c38086d7008a 0x16415e82dd05c6 0x13a4000801b028a 0x11600c80030026) (w 0x202023c8ef1185 0x6402280470fb2 0x1c6a00cc0130002 0x2a74115871912ce)))) (q (q (q (w 0x5142fc8151057a 0x8459f804709d2 0x1c06b80570046 0x400d80130032) (w 0x17c00040078006 0x2ce401e82fe8027 0x220415e83010b8e 0x4c43f9822b17ea)) (q (w 0x13a442a835b08d2 0x6600080d30036 0x11b423a8a3311f9 0x4c1ee89210032) (w 0x1c01f800101a6 0x1c246ae85808033 0x25e44908bf50e56 0x400980d30032))) (q (q (w 0x2cfa00cc0070036 0x2aa010c13106b6 0xbac4d587110722 0x1f6c3ff88011252) (w 0x1c0436b86ad0ff6 0x8e2ef85f708be 0x258417f85051119 0x1084109830103ae)) (q (w 0xfe2ef85f71102 0x28cc6d383890155 0x1c8c6ae87f314ba 0x1c7c39287130e3a) (w 0x1bbc32c803f0456 0x117c38086ad15f2 0x8401185df0bee 0x19427488550b5a))))) (q (q (q (q (w 0x121411286648047 0x331c48787110776 0xbac4d58715095a 0x1fe43ff88011252) (w 0x1b5c35687db100e 0x117c4f986af0e02 0xc1a022c5df0bee 0xc7c3898c910aa6)) (q (w 0x1362ef86470456 0x840228d59007e 0x4c00c80650046 0x6c42a85df0cb2) (w 0xc003856d0002 0x7fc17f401989d2 0x14ec2c2856704ba 0x27645058ad70796))) (q (q (w 0x16c455c4023870a 0xfb4011803f869a 0x39400580a306ae 0x23c4274801b002a) (w 0x6400980c11186 0x1b2009c0070006 0x4c458897913a6 0x4e00c88c311e2)) (q (w 0x17447b822b11b5 0xf32029c01b0022 0x8c4ec82f3013a 0xfc1c28a0b0792) (w 0x6c0b3835707da 0xc27480150182 0x14c09988c311e2 0x64009806500be)))) (q (q (q (w 0x1612009c001000e 0x20ba011c0af0ace 0x8c17f8263120e 0x3564180885107d2) (w 0x13a41ee84ff11d6 0x1c0436b85df0cb2 0xdb201fc05f00ca 0x7744b08cd1032e)) (q (w 0x1084109827d03de 0x35640268989153a 0x22c009803f008a 0x19402f839d00a6) (w 0x1c0432c85f70dae 0x6c00c80c10bbe 0x1c1ee80030002 0x4e003800100d6))) (q (q (w 0x32ac347847f1465 0x19400080d10c56 0x6600980070002 0x64c00d83070395) (w 0x2e6c15b82bd0576 0x85c6c2403f80ca 0x27b401581670ace 0xc1c3fd80608057)) (q (w 0x5cc15e803f0056 0xaec15b84ff0326 0x4cc5cd805f0dfa 0x6c274801900ca) (w 0x4c1ee80030002 0x4003806b000e 0x19340b480ec800f 0x43407886970f36)))))) (q (q (q (q (q (w 0x42c01340138216 0x9e07687608033 0xb0c00cc0d90031 0x41407888c30d2a) (w 0xae00080070026 0x1fd43fc88391001 0x30bc3668026807f 0x9e1c387010dae)) (q (w 0x11d4013841513f9 0xfc0098bb113aa 0x3c408288c30d2a 0x5240618032804f) (w 0x6c01580270182 0x4003810501e2 0x36c0858a44804f 0x9e01380070002))) (q (q (w 0x13740258ded1a1d 0x2ec446188f10d2a 0x41407880270057 0x1a013c001000e) (w 0x403580010026 0x5400b4007804e 0x1c08e84e90006 0x51432182f08027)) (q (w 0x474001801315fe 0x1c09a8133003e 0x542001c4e90002 0x1c08e800312c6) (w 0x239c0038001006a 0x1402001c001000e 0x1e621825f009e 0x14433f832d0f3d)))) (q (q (q (w 0x1a009c0831762 0xc44006400783ca 0x9e0998bbf0666 0xce038818b03ed) (w 0xcc12f804f0019 0x1040238c43000e 0xc000801b0026 0x96c58083a0800f)) (q (w 0x23c46aa807102be 0x1c00a837b1186 0xc00084e900e2 0x4e0098000800f) (w 0x1bdc17381d11611 0x2efc01e8027178a 0x5741898679002b 0x6c0098041089a))) (q (q (w 0xaa2009c0030002 0x2dc261805116ba 0x96c1d08133057a 0x2d32013c07102be) (w 0x463cf80111c3a 0x14042108221009d 0x281a01ac1d703ca 0x34172812514da)) (q (w 0x5745d880350066 0x37d44fb8011002a 0x230c33b801d0926 0x177c3238013004e) (w 0x6c0008003000e 0x191c00980271aaa 0x1c46185df11e2 0x1e00180010036))))) (q (q (q (q (w 0x2c5a9815f00e9 0xc000801b000e 0x1c403b88c2800f 0x401c8026801b) (w 0x1c42ef864709d2 0x1c401240118036 0x44017800309d2 0x30457c8699001a)) (q (w 0x360018071000e 0x5c1ce803100ed 0x1c0436b800d0116 0x13a400380c11186) (w 0x2003c00300e2 0x1af2006c0070076 0x30402b800902ba 0x6c0038005001a))) (q (q (w 0x1600180710002 0x14001812b0039 0x1b346a240078002 0x11bc1ad84150fe6) (w 0x27546638475167e 0x6406c80571762 0x3c400180710036 0x4002810b020a)) (q (w 0x3c4082802b000e 0x240a002c001000a 0x331c23a88a3069e 0x191c46188f1014e) (w 0xd7c38086ad0bbe 0x23c4221802d1762 0x1caa003c0711186 0x202c4418e3303be)))) (q (q (q (w 0x2ec40168007014e 0x1c0435688c311e2 0x172003c071003a 0x1a006c0650626) (w 0x1c400d84e910aa 0x14035800d00be 0x14f2003c0010006 0x191c0108663033a)) (q (w 0x215438086ad0bbe 0x1943cb806b09d2 0x1ac00d89d508ea 0x345d880710002) (w 0xc000800500d6 0xd6c03281308023 0x215466383ed06aa 0x2ec4003801109d2))) (q (q (w 0x1ac038801b001a 0x1e0008003000a 0x2b7c66385711b4d 0xc0c221802d0426) (w 0x177c2fb88c311e2 0x465d887010d5a 0x109c17f8acf16f9 0x1c4237888d0046)) (q (w 0x261458a400b8016 0x202c1aa84e506b6 0x331c23a83ed0016 0x7438086ad13aa) (w 0x2d4c5d8801100e2 0x17c0038a5101a6 0x1ac274801d10aa 0xc03880010036))))))) (q (q (q (q (w 0xd6c3d94007800a 0x32fc09884a3198e 0x41408680f1124a 0x12446186950216) (w 0x6c003803709d2 0x1400180710002 0x275423f8732800f 0x1c4060800d1762)) (q (w 0xc002800700ca 0x154181400b8002 0x1a8439b8e3309ca 0x1a644ea847f15a2) (w 0x177c2fb845f15f2 0x3603880c1003a 0x1d0450a88710b05 0x275423f84751162))) (q (q (w 0x57427d40118182 0x4e2538bb10f7e 0x13a4002805f0022 0x2c03880070036) (w 0x32008c0010006 0x4c38086d7073a 0x6c02f800b0022 0x40018005000e)) (q (w 0x16002800100d6 0x1d843a0847f1661 0x2ec457c8ded0d32 0x30400280f1020a) (w 0xc0388001000e 0x316c44f800e800b 0x1ac400b8009177e 0x4cc08e80710f5e)))) (q (q (w 0xc000801b026a 0x73c6434007800a 0x1ebc66183130236 0x17c5a1813500e2) (w 0x4cc00f800700ca 0x1409a80030002 0x1d840a587408007 0x2ec407880431bda)) (w 0x40028003020a 0x52 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h29 h31 h48 h55 h59 h61 h62 h71 h76 h93 h95 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4074 u117 117),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1114 82),(R u48 Z2029 48),Z3439⟩,⟨Z379,(R u18 Z1303 18),Z2231,Z3706⟩,⟨Z645,Z1500,Z2597,Z3883⟩,⟨(R u82 Z902 82),(R Z1794 u97 97),(R (R Z2906 u119 119) u128 128),(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4107,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2080,Z3517⟩,⟨(R u65 Z443 65),Z1349,(R Z2299 u61 61),Z3762⟩,⟨Z724,Z1620,Z2655,Z3911⟩,⟨Z941,(R u98 Z1841 98),(R u62 Z2977 62),Z3995⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4127 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,(R u34 Z2134 34),Z3572⟩,⟨Z520,Z1398,(R u63 (R u48 Z2388 48) 63),Z3813⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),Z2697,(R (R Z3930 u76 76) u109 109)⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z3117,Z4017⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4154,(R u71 Z336 71),(R u71 Z336 71)⟩,Z1234,(R Z2195 u59 59),Z3635⟩,⟨(R Z560 u76 76),Z1427,(R (R u48 Z2460 48) u64 64),Z3859⟩,⟨Z817,Z1754,(R u62 Z2768 62),(R Z3951 u109 109)⟩,⟨(R Z1048 u29 29),(R Z1979 u55 55),Z3317,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,Z2043,Z3460⟩,⟨Z405,(R u82 Z1322 82),(R u48 Z2240 48),Z3722⟩,⟨(R u93 Z652 93),(R u62 Z1515 62),(R (R Z2616 u55 55) u59 59),(R Z3895 u76 76)⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R Z2911 u128 128),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4111 u121 121),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3536⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),(R u48 Z2330 48),Z3774⟩,⟨(R (R Z749 u7 7) u31 31),(R (R Z1630 u31 31) u64 64),Z2670,(R Z3915 u121 121)⟩,⟨Z952,Z1860,(R (R Z3012 u121 121) u126 126),Z4002⟩⟩,⟨⟨⟨Z287,(R Z4131 u109 109),Z287,Z287⟩,Z1215,(R u98 Z2152 98),Z3582⟩,⟨Z529,Z1403,(R u63 Z2396 63),Z3827⟩,⟨(R u48 Z787 48),(R u34 Z1723 34),Z2710,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R Z3121 u123 123),Z4023⟩⟩,⟨⟨⟨(R u71 Z343 71),(R (R Z4159 u117 117) u121 121),(R u71 Z343 71),(R u71 Z343 71)⟩,(R Z1256 u29 29),Z2205,Z3644⟩,⟨Z564,(R Z1441 u76 76),Z2513,Z3864⟩,⟨Z830,Z1766,(R (R Z2801 u117 117) u126 126),(R Z3956 u117 117)⟩,⟨(R Z1072 u117 117),(R u71 Z1991 71),Z3323,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4091,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2059 u112 112),Z3465⟩,⟨(R u1 Z420 1),(R u82 Z1329 82),Z2252,Z3735⟩,⟨Z671,(R u93 Z1528 93),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),(R (R Z2934 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4117,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1196,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3542⟩,⟨Z495,Z1375,(R u62 Z2335 62),Z3792⟩,⟨(R u71 Z761 71),Z1646,Z2679,(R Z3920 u76 76)⟩,⟨Z963,Z1872,Z3087,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4144 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1222,(R u98 Z2160 98),Z3615⟩,⟨Z550,Z1411,(R u63 Z2402 63),Z3832⟩,⟨(R u48 Z793 48),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R u62 Z3195 62),Z4028⟩⟩,⟨⟨⟨(R u71 Z347 71),(R Z4165 u121 121),(R u71 Z347 71),(R u71 Z347 71)⟩,(R u93 Z1273 93),(R (R Z2221 u111 111) u123 123),Z3680⟩,⟨Z618,(R Z1446 u76 76),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),Z1777,Z2878,Z3961⟩,⟨(R u18 Z1083 18),(R u48 Z2016 48),Z3333,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u71 Z1158 71),Z2067,Z3491⟩,⟨(R u1 Z426 1),Z1337,Z2283,Z3758⟩,⟨Z719,Z1538,Z2647,Z3906⟩,⟨Z926,(R u98 Z1828 98),(R u62 Z2966 62),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4121 u121 121),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1202,(R u34 Z2125 34),Z3553⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),(R u62 (R u48 Z2343 48) 62),Z3800⟩,⟨Z779,(R (R Z1655 u95 95) u128 128),Z2690,(R Z3925 u76 76)⟩,⟨Z969,Z1905,(R (R Z3094 u59 59) u64 64),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4148 u121 121),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1226,Z2174,Z3619⟩,⟨Z556,Z1418,(R u48 Z2453 48),Z3848⟩,⟨(R u48 Z797 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756,Z3946⟩,⟨Z1026,(R u98 Z1950 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4032⟩⟩,⟨⟨(R u71 Z351 71),(R u18 Z1293 18),Z2226,Z3688⟩,⟨Z631,(R u125 (R u93 Z1491 93) 125),(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R (R Z2884 u55 55) u64 64),Z3966⟩,⟨(R u18 Z1094 18),(R u48 Z2025 48),Z3341,(R Z4069 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4075,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),Z2030,Z3445⟩,⟨(R u71 Z382 71),(R u18 Z1306 18),Z2233,Z3716⟩,⟨Z646,Z1512,Z2598,Z3884⟩,⟨(R u82 Z903 82),(R Z1795 u97 97),(R (R Z2907 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4108,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1184,Z2083,Z3521⟩,⟨(R u65 Z446 65),Z1355,(R Z2300 u61 61),Z3763⟩,⟨Z725,Z1623,Z2656,Z3912⟩,⟨Z948,Z1852,(R u62 Z2978 62),Z3996⟩⟩,⟨⟨⟨Z275,(R (R Z4128 u109 109) u117 117),Z275,Z275⟩,Z1212,(R u98 Z2145 98),Z3575⟩,⟨Z522,Z1399,(R u63 (R u48 Z2390 48) 63),Z3816⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1666 1) 34),Z2699,(R Z3932 u76 76)⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),(R (R Z3118 u123 123) u128 128),Z4019⟩⟩,⟨⟨⟨(R u71 Z340 71),(R Z4155 u121 121),(R u71 Z340 71),(R u71 Z340 71)⟩,Z1235,(R Z2196 u59 59),Z3639⟩,⟨(R Z561 u76 76),Z1429,Z2488,Z3860⟩,⟨(R (R Z825 u76 76) u112 112),Z1763,Z2776,Z3953⟩,⟨(R u93 Z1051 93),(R (R Z1982 u7 7) u55 55),Z3318,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4081,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2047,Z3462⟩,⟨Z406,(R u82 Z1323 82),(R u48 Z2241 48),Z3724⟩,⟨(R u93 Z656 93),(R u62 Z1516 62),(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2920,Z3977⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,Z1190,(R (R Z2112 u97 97) u109 109),Z3538⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R u48 Z2331 48),Z3786⟩,⟨(R (R Z750 u7 7) u31 31),(R (R Z1631 u31 31) u64 64),Z2671,Z3916⟩,⟨Z960,Z1866,(R (R Z3016 u121 121) u126 126),Z4003⟩⟩,⟨⟨⟨Z289,Z4141,Z289,Z289⟩,Z1216,(R u98 Z2154 98),Z3601⟩,⟨Z530,Z1404,(R u63 Z2398 63),Z3829⟩,⟨(R u48 Z790 48),(R u34 (R Z1729 u2 2) 34),Z2719,(R Z3936 u76 76)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u71 Z344 71),(R Z4160 u117 117),(R u71 Z344 71),(R u71 Z344 71)⟩,(R u93 Z1262 93),Z2211,Z3651⟩,⟨Z585,(R Z1443 u76 76),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),Z1768,(R (R Z2804 u117 117) u126 126),Z3957⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),Z3325,(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4093 u117 117),Z88,Z88⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2063 u112 112),Z3467⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),Z2257,Z3738⟩,⟨Z694,(R u93 Z1529 93),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z917,(R u34 Z1814 34),(R (R Z2935 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4118,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1197,Z2117,Z3543⟩,⟨Z504,Z1381,(R u62 Z2337 62),Z3793⟩,⟨(R (R Z773 u95 95) u111 111),Z1649,Z2680,(R Z3921 u76 76)⟩,⟨Z964,Z1875,Z3091,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4145,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1223,(R u98 Z2161 98),Z3616⟩,⟨Z551,Z1412,(R u48 Z2446 48),Z3833⟩,⟨Z794,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3941⟩,⟨(R u82 Z1011 82),(R u98 Z1944 98),(R u62 Z3196 62),(R Z4029 u117 117)⟩⟩,⟨⟨(R u71 Z348 71),(R Z1285 u121 121),(R (R Z2222 u111 111) u123 123),Z3683⟩,⟨Z619,(R u125 (R u93 Z1480 93) 125),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),Z1778,(R (R Z2880 u55 55) u64 64),Z3962⟩,⟨(R u18 Z1087 18),(R u48 Z2019 48),Z3335,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u71 Z1161 71),Z2070,Z3495⟩,⟨(R u65 Z434 65),Z1341,Z2285,Z3759⟩,⟨Z720,Z1540,Z2652,Z3907⟩,⟨Z934,(R u98 Z1836 98),Z2969,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4122,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1205,(R u34 Z2128 34),Z3559⟩,⟨Z517,(R (R Z1393 u95 95) u123 123),(R u62 (R u48 Z2345 48) 62),Z3801⟩,⟨Z780,(R (R Z1656 u95 95) u128 128),Z2691,(R Z3926 u76 76)⟩,⟨Z970,(R u34 Z1906 34),(R (R Z3096 u59 59) u64 64),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4149,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1228,Z2179,Z3620⟩,⟨Z557,Z1421,(R (R u48 Z2456 48) u64 64),Z3849⟩,⟨Z805,Z1746,(R u62 Z2761 62),Z3947⟩,⟨Z1027,Z1955,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4035⟩⟩,⟨⟨Z353,(R u18 Z1297 18),(R u48 Z2228 48),Z3697⟩,⟨Z633,(R u125 (R u93 Z1492 93) 125),(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R u18 Z898 18),Z1790,Z2897,Z3967⟩,⟨(R u82 Z1103 82),(R u48 Z2026 48),Z3397,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4076 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1119 82),(R u48 Z2031 48),Z3447⟩,⟨(R u71 Z387 71),(R u82 Z1316 82),(R u48 Z2235 48),Z3718⟩,⟨(R u93 Z647 93),(R u62 Z1513 62),Z2604,Z3885⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),(R (R Z2909 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4109 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1185,Z2086,Z3524⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3764⟩,⟨(R Z747 u31 31),(R (R Z1628 u31 31) u64 64),Z2664,(R Z3913 u117 117)⟩,⟨Z950,Z1854,Z2989,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z281,(R Z4129 u109 109),Z281,Z281⟩,Z1213,(R u98 Z2148 98),Z3577⟩,⟨Z524,Z1400,(R u63 (R u48 Z2392 48) 63),Z3823⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),Z2706,(R Z3933 u76 76)⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨(R u71 Z341 71),Z4156,(R u71 Z341 71),(R u71 Z341 71)⟩,Z1239,Z2198,Z3641⟩,⟨(R Z562 u76 76),Z1433,Z2499,Z3861⟩,⟨(R (R Z828 u76 76) u112 112),Z1764,Z2795,Z3954⟩,⟨(R u93 Z1057 93),(R (R Z1983 u7 7) u55 55),Z3319,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4083 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1130,Z2053,Z3463⟩,⟨(R u1 Z414 1),(R u82 Z1325 82),(R u48 Z2242 48),Z3726⟩,⟨(R u93 Z658 93),(R Z1521 u29 29),(R (R Z2620 u55 55) u59 59),Z3897⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),Z2922,(R Z3978 u121 121)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4114 u109 109),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1191,(R (R Z2114 u97 97) u121 121),Z3539⟩,⟨Z455,Z1369,(R u62 (R u48 Z2332 48) 62),Z3787⟩,⟨(R u71 Z752 71),Z1643,Z2673,(R Z3918 u76 76)⟩,⟨Z961,Z1867,Z3071,Z4005⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,Z1217,(R u98 Z2157 98),Z3613⟩,⟨Z531,Z1406,(R u63 Z2399 63),Z3830⟩,⟨Z791,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),(R (R Z3937 u76 76) u121 121)⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R Z3123 u128 128),Z4026⟩⟩,⟨⟨⟨(R u71 Z345 71),(R Z4162 u121 121),(R u71 Z345 71),(R u71 Z345 71)⟩,Z1264,(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨Z588,(R Z1444 u76 76),Z2541,Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),Z1769,Z2859,(R Z3958 u121 121)⟩,⟨(R u18 Z1077 18),Z2011,Z3327,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4095,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2064,Z3488⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),(R (R Z2271 u76 76) u112 112),Z3739⟩,⟨Z695,(R u93 Z1532 93),(R (R Z2645 u119 119) u123 123),Z3903⟩,⟨Z922,(R u98 Z1826 98),(R (R Z2938 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4119 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1199,(R u34 Z2119 34),Z3545⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1389 u95 95) u123 123),(R u62 Z2339 62),Z3794⟩,⟨Z777,(R Z1653 u95 95),Z2681,(R Z3922 u76 76)⟩,⟨Z966,(R (R (R Z1903 u97 97) u109 109) u117 117),(R (R Z3092 u59 59) u64 64),Z4009⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1224,(R u98 Z2163 98),Z3617⟩,⟨Z554,Z1413,(R u48 Z2448 48),Z3835⟩,⟨(R u48 Z795 48),(R u98 Z1740 98),Z2753,Z3942⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R u62 Z3197 62),Z4030⟩⟩,⟨⟨(R u71 Z349 71),Z1288,Z2223,Z3684⟩,⟨Z620,(R u125 (R u93 Z1482 93) 125),(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,(R (R Z2881 u55 55) u64 64),Z3963⟩,⟨(R u18 Z1088 18),(R u48 Z2020 48),Z3337,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4104 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2076,Z3496⟩,⟨(R u65 Z440 65),Z1343,Z2294,Z3760⟩,⟨Z721,Z1606,Z2653,(R Z3908 u109 109)⟩,⟨Z935,(R u98 Z1837 98),(R u62 Z2971 62),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4125 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1208,(R u34 Z2131 34),Z3560⟩,⟨Z518,Z1394,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3803⟩,⟨(R u48 Z781 48),(R (R Z1657 u95 95) u128 128),Z2693,(R Z3928 u76 76)⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3111,Z4013⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4150,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1229,(R Z2191 u59 59),Z3632⟩,⟨Z558,Z1424,(R (R u48 Z2458 48) u64 64),Z3854⟩,⟨Z806,Z1751,(R u62 Z2762 62),Z3949⟩,⟨Z1039,Z1958,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4036⟩⟩,⟨⟨(R Z377 u7 7),(R u18 Z1299 18),(R u48 Z2229 48),Z3703⟩,⟨(R Z639 u29 29),(R u125 (R u93 Z1493 93) 125),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),Z1791,Z2898,Z3969⟩,⟨(R u82 Z1109 82),Z2027,Z3399,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),Z2040,Z3456⟩,⟨(R u71 Z388 71),(R u82 Z1319 82),(R u48 Z2236 48),Z3719⟩,⟨(R u93 Z650 93),Z1514,(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,Z2094,Z3525⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),Z2329,Z3773⟩,⟨(R (R Z748 u7 7) u31 31),(R (R Z1629 u31 31) u64 64),Z2665,Z3914⟩,⟨Z951,Z1855,Z3007,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z282,(R (R Z4130 u109 109) u121 121),Z282,Z282⟩,Z1214,(R u98 Z2151 98),Z3579⟩,⟨Z525,Z1401,(R u63 Z2394 63),Z3826⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1669 1) 34),Z2707,(R Z3934 u76 76)⟩,⟨(R u18 Z985 18),(R u34 Z1923 34),(R (R Z3120 u123 123) u128 128),Z4022⟩⟩,⟨⟨⟨(R u71 Z342 71),(R Z4158 u117 117),(R u71 Z342 71),(R u71 Z342 71)⟩,Z1251,Z2200,Z3642⟩,⟨(R Z563 u76 76),Z1438,Z2511,Z3863⟩,⟨(R (R Z829 u76 76) u112 112),Z1765,(R (R Z2800 u117 117) u126 126),Z3955⟩,⟨(R u93 Z1063 93),(R (R Z1984 u7 7) u55 55),Z3321,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),Z2056,Z3464⟩,⟨(R u1 Z417 1),(R u82 Z1328 82),Z2247,Z3733⟩,⟨(R Z666 u109 109),(R u93 Z1527 93),Z2630,Z3899⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,Z1192,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3540⟩,⟨Z491,Z1370,(R u48 Z2333 48),Z3789⟩,⟨(R u71 Z755 71),Z1644,Z2678,(R Z3919 u76 76)⟩,⟨Z962,Z1868,Z3085,Z4006⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4143 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1218,(R u98 Z2158 98),Z3614⟩,⟨Z532,Z1407,(R u63 Z2401 63),Z3831⟩,⟨(R u48 Z792 48),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),(R Z3938 u76 76)⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R u62 Z3194 62),Z4027⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4163,(R u71 Z346 71),(R u71 Z346 71)⟩,(R u93 Z1267 93),(R (R Z2219 u111 111) u123 123),Z3670⟩,⟨Z590,(R Z1445 u76 76),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),Z1770,Z2871,Z3959⟩,⟨(R u18 Z1081 18),(R u48 Z2013 48),Z3328,(R Z4047 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4097 u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,Z2065,Z3489⟩,⟨(R u1 Z424 1),(R u82 Z1334 82),(R (R Z2275 u76 76) u112 112),Z3756⟩,⟨Z718,(R u93 Z1534 93),(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨Z924,(R u98 Z1827 98),Z2965,Z3984⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4120,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,(R u34 Z2122 34),Z3547⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),(R u62 (R u48 Z2341 48) 62),Z3799⟩,⟨Z778,(R (R Z1654 u95 95) u128 128),Z2682,(R Z3923 u76 76)⟩,⟨Z967,(R (R (R Z1904 u97 97) u109 109) u117 117),(R (R Z3093 u59 59) u64 64),Z4010⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4147 u121 121),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1225,Z2170,Z3618⟩,⟨Z555,Z1414,(R u48 Z2450 48),Z3837⟩,⟨(R u48 Z796 48),(R u98 Z1742 98),(R u62 Z2755 62),Z3944⟩,⟨Z1023,(R u98 Z1949 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4031 u121 121)⟩⟩,⟨⟨(R u71 Z350 71),(R u18 Z1290 18),(R u48 Z2224 48),Z3686⟩,⟨Z622,(R u125 (R u93 Z1483 93) 125),(R u98 (R u82 Z2577 82) 98),Z3877⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,(R (R Z2883 u55 55) u64 64),Z3964⟩,⟨(R u18 Z1089 18),Z2021,Z3339,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4106,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1177 u95 95) u119 119),Z2077,Z3498⟩,⟨(R u65 Z441 65),Z1344,(R Z2297 u61 61),Z3761⟩,⟨Z722,Z1617,Z2654,Z3910⟩,⟨Z936,(R u98 Z1839 98),(R u62 Z2972 62),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4126 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1210,(R u34 Z2132 34),Z3561⟩,⟨Z519,Z1395,(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨Z782,(R Z1658 u128 128),Z2696,(R Z3929 u76 76)⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z3113,Z4014⟩⟩,⟨⟨⟨(R u71 Z335 71),(R Z4153 u117 117),(R u71 Z335 71),(R u71 Z335 71)⟩,Z1231,(R Z2193 u59 59),Z3633⟩,⟨(R Z559 u76 76),Z1425,(R (R u48 Z2459 48) u64 64),Z3858⟩,⟨Z811,Z1752,(R u62 Z2767 62),Z3950⟩,⟨(R Z1044 u29 29),Z1959,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4038⟩⟩,⟨⟨(R Z378 u7 7),(R u18 Z1302 18),(R u48 Z2230 48),Z3704⟩,⟨(R Z643 u29 29),(R (R u93 Z1494 93) u95 95),Z2594,Z3882⟩,⟨(R u82 Z901 82),Z1792,Z2904,Z3970⟩,⟨(R u82 Z1113 82),(R u48 Z2028 48),Z3434,Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
