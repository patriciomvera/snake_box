import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2457481 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362632278) (lf 90119) (lf 90119)) (lf 15637881001) (lf 102157552558725185994768402) (lf 139104664576181)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 53332287332377) (lf 3375389)) (node (lf 32437673631771) (lf 102816351084699) (lf 123709890928797) (lf 3211609)) (node (lf 53328528793617) (lf 14564270279) (lf 59930564976683) (lf 15369109520))) (node (node (node (lf 1006739467) (lf 102266795671606) (lf 1006739467) (lf 1006739467)) (lf 4094009357) (lf 1089990970954113170) (lf 16712114409)) (node (node (lf 954862087250813074) (lf 133055537627226) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058197) (lf 136903762026649) (lf 3162407)) (node (lf 102815008776339) (lf 68723839311901) (lf 15101305041) (lf 3539297)) (node (lf 123705863954585) (lf 1679437) (lf 68727060930637) (lf 123155503644696))) (node (node (node (lf 17043571204107) (lf 117660227125306) (lf 17043571204107) (lf 17043571204107)) (lf 11812552870) (lf 14564368533) (lf 16980549821)) (node (node (lf 100615582834835) (lf 1876080) (lf 100615582834835) (lf 100615582834835)) (lf 100617260679318) (lf 121510733373595) (lf 3440955)) (node (lf 103914386186381) (lf 1441187618913386528) (lf 1876195) (lf 3506547)) (node (lf 368681) (lf 14832738445) (lf 7584161873) (lf 123155772080156))) (node (node (node (lf 114910844690577) (lf 1876032) (lf 114910844690577) (lf 114910844690577)) (lf 63225610018867) (lf 972895731106496662) (lf 3350935)) (node (node (lf 84628054252200188107210772) (lf 16241279088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107875993) (lf 68725718605853) (lf 3293509)) (node (lf 1288046537603203086) (lf 1630279) (lf 1044962122311188646) (lf 3416479)) (node (lf 12282306727) (lf 62128917192721) (lf 134156727894226) (lf 123155906297886)))) (node (node (node (node (lf 1327250) (lf 15435874339) (lf 1327250) (lf 1327250)) (lf 12550774955) (lf 118211795902611) (lf 9298276040563618513108)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 103971162662587912732344344) (lf 3359007)) (node (lf 50029859659795) (lf 846779546229620890) (lf 139103053717661) (lf 3440987)) (node (lf 53328528777241) (lf 15638077641) (lf 130307900334251) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 119858981978166) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 7852433491) (lf 16712016057)) (node (node (lf 17044108140551) (lf 15369764960) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 9150593986187843240136) (lf 3309867)) (node (lf 837756402579759250) (lf 103916399599773) (lf 1013430876934635680) (lf 3342691)) (node (lf 123705863938193) (lf 7315529805) (lf 139104127639757) (lf 10201464856))) (node (node (node (lf 10671497359) (lf 15369453626) (lf 10671497359) (lf 10671497359)) (lf 1450033) (lf 9003002018649834406036) (lf 1139544861982818492)) (node (node (lf 118209782161559) (lf 16644874360) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558569) (lf 120960977617050) (lf 3350935)) (node (lf 121506572181645) (lf 614467) (lf 1892455) (lf 3342709)) (node (lf 1417379) (lf 14027415695) (lf 62129722499121) (lf 10469900316))) (node (node (node (lf 7674638256168252850312) (lf 16241279040) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031301390908245950482) (lf 118211594469526) (lf 3547567)) (node (node (lf 119307817394327) (lf 138554706460786) (lf 119307817394327) (lf 119307817394327)) (lf 136901614182553) (lf 105180088500219139439820828) (lf 3162443)) (node (lf 87971601793166) (lf 15503794375) (lf 1908841) (lf 3383707)) (node (lf 1035927981128999074) (lf 14027432081) (lf 2007157) (lf 128653464518686)))) (node (node (node (node (lf 4764917767) (lf 917539) (lf 4764917767) (lf 4764917767)) (lf 1053944578930204834) (lf 133605361377491) (lf 2039929)) (node (node (lf 10182981059645284720658) (lf 136353804124246) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852236853) (lf 119311441764505) (lf 3490079)) (node (lf 50031738707987) (lf 35738222026797) (lf 9298167940976408625308) (lf 3277149)) (node (lf 35736342700049) (lf 15638012041) (lf 129758144512170) (lf 86871619387416))) (node (node (node (lf 5033517067) (lf 126456051843126) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 7852499029) (lf 2072701)) (node (node (lf 30238650327059) (lf 133055940280416) (lf 30238650327059) (lf 30238650327059)) (lf 1396146124410372118) (lf 1794139) (lf 3277107)) (node (lf 981886983952621714) (lf 139100905906333) (lf 133606435250403) (lf 3342701)) (node (lf 319523) (lf 14027432139) (lf 1135037413527748780) (lf 86871887822876))) (node (node (node (lf 44533509398537) (lf 133053390143546) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446953) (lf 1540279456911474710) (lf 16913465568)) (node (node (lf 118209782210711) (lf 15435956326) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136281) (lf 1810525) (lf 3473729)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 6912794663) (lf 3424633)) (node (lf 1876137) (lf 13960298638) (lf 64329148424243) (lf 10603487262))) (node (node (node (lf 5570207763) (lf 14630469699) (lf 5570207763) (lf 5570207763)) (lf 102816485367955) (lf 48934106603545) (lf 3457297)) (node (lf 119309428007049) (lf 33539064487963) (lf 139103322218715) (lf 3244369)) (node (lf 18144022470681) (lf 1646665) (lf 66528037642313) (lf 10939924496)) (node (lf 11879653543) (lf 123709085556881) (lf 68727597867061) (lf 138549069316126)))) (node (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 3020251149) (lf 1089990970954121427) (lf 1693419988130267192)) (node (node (lf 117108257235091) (lf 15369715802) (lf 117108257235091) (lf 117108257235091)) (lf 16443154611) (lf 136903762043081) (lf 3227941)) (node (lf 120407194837147) (lf 68723570860077) (lf 1585320401323098144) (lf 3440993)) (node (lf 88521357631641) (lf 15772262603) (lf 1941613) (lf 10201071640))) (node (node (node (lf 112710479126669) (lf 136351656640566) (lf 112710479126669) (lf 112710479126669)) (lf 11879669927) (lf 16443416787) (lf 1711436585662906428)) (node (node (lf 47832447049751) (lf 15436914790) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 1558296054712647706) (lf 3506487)) (node (lf 51131384569877) (lf 1135011022027194524) (lf 827491) (lf 3482023)) (node (lf 1368227) (lf 14832771277) (lf 201218144944230) (lf 10469507100))) (node (node (node (lf 114908697059465) (lf 14362001472) (lf 114908697059465) (lf 114908697059465)) (lf 11879653521) (lf 119311441748119) (lf 3227907)) (node (node (lf 963870386419851410) (lf 15704391786) (lf 963870386419851410) (lf 963870386419851410)) (lf 66524816023593) (lf 53332555816989) (lf 3178821)) (node (lf 1302559) (lf 1745101) (lf 128108608413863) (lf 3187075)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 1666395641519685682) (lf 10603724830))) (node (node (node (lf 5570453523) (lf 917571) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 66526426882121) (lf 3293461)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 139103053766861) (lf 3408215)) (node (lf 18144022437905) (lf 7047094345) (lf 1117020815994978472) (lf 9664225296)) (node (lf 12416589993) (lf 50033618231379) (lf 139104933028083) (lf 524323))))) (node (node (node (node (node (lf 155659) (lf 14630469667) (lf 155659) (lf 155659)) (lf 15637749897) (lf 102158438002440724053245970) (lf 134706483601589)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 66526963769417) (lf 3391773)) (node (lf 50029859676187) (lf 103366643826858) (lf 139103322218701) (lf 3342681)) (node (lf 53330676293663) (lf 15638012103) (lf 7181459531) (lf 126453501706256))) (node (node (node (lf 2885787659) (lf 12214337590) (lf 2885787659) (lf 2885787659)) (lf 7315365933) (lf 1744981) (lf 16712114393)) (node (node (lf 954862087519248530) (lf 136354072559706) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443220149) (lf 123709622395033) (lf 3309863)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 15101304993) (lf 3162467)) (node (lf 123705863954577) (lf 5436448843) (lf 68727060930605) (lf 15369175064))) (node (node (node (lf 17043571204103) (lf 119859250413626) (lf 17043571204103) (lf 17043571204103)) (lf 11812552846) (lf 16443482325) (lf 16980484285)) (node (node (lf 118207768879251) (lf 16241279077) (lf 118207768879251) (lf 118207768879251)) (lf 1515577) (lf 120410684874907) (lf 3506491)) (node (lf 121506572230797) (lf 1441187618644951072) (lf 1908965) (lf 3539315)) (node (lf 434221) (lf 15906480269) (lf 7584161841) (lf 15369207836))) (node (node (node (lf 7674566190327676371080) (lf 15435874368) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878454323) (lf 118761685926038) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 16643981424) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297257) (lf 68725987057749) (lf 3342661)) (node (lf 87421577519247) (lf 56630687899719) (lf 1044962122311188646) (lf 3441021)) (node (lf 15503532199) (lf 12396716473473078755400) (lf 134156727894194) (lf 10604027934)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 15772000427) (lf 133605361361107) (lf 9298276040563618513076)) (node (node (lf 14161240211) (lf 128657222615126) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 103972048106303450790821912) (lf 3408159)) (node (lf 32437673615371) (lf 102816283967642) (lf 139103053652125) (lf 3490139)) (node (lf 35736342732817) (lf 14027399305) (lf 130307900137643) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 123157516910646) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 6241853525) (lf 16711884985)) (node (node (lf 30238650343447) (lf 126458870415456) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828646) (lf 8265118743802991411352) (lf 3326251)) (node (lf 981871590655615122) (lf 139100906021037) (lf 1859683) (lf 3359079)) (node (lf 123705863905425) (lf 5436448781) (lf 139104127639725) (lf 133051108442136))) (node (node (node (lf 1187983) (lf 126456320278586) (lf 1187983) (lf 1187983)) (lf 35737416605713) (lf 1761367) (lf 2072825)) (node (node (lf 100615985488019) (lf 16912449637) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558553) (lf 120960977551514) (lf 3375425)) (node (lf 121508719730829) (lf 680003) (lf 7047274567) (lf 3252619)) (node (lf 1482915) (lf 14027382927) (lf 13577312604388730732592) (lf 133051376877596))) (node (node (node (lf 7674638256168252833928) (lf 16643981376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 1777753) (lf 3383707)) (node (node (lf 101715094462601) (lf 138555109113976) (lf 101715094462601) (lf 101715094462601)) (lf 1116994424628740264) (lf 105181121531399715324264476) (lf 3260747)) (node (lf 87971601760398) (lf 127008023060679) (lf 66528037642343) (lf 83572547584016)) (node (lf 1384489) (lf 15101206729) (lf 68727597867123) (lf 10604118046)))) (node (node (node (node (lf 4765048839) (lf 1335408) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 120410953375891) (lf 66528306077785)) (node (node (lf 10182981059645553156114) (lf 138552827412566) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622771) (lf 123709622509769) (lf 3522847)) (node (lf 50031738707979) (lf 35738222026781) (lf 1843297) (lf 3318163)) (node (lf 53328528744465) (lf 1663051) (lf 1062978719843958954) (lf 10939990040))) (node (node (node (lf 1155085) (lf 128655075131446) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 7852433429) (lf 68727329366109)) (node (node (lf 47830836371475) (lf 136354475212896) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957927) (lf 51133398278171) (lf 3359031)) (node (lf 1286173) (lf 1135011022429913260) (lf 1053968771944571042) (lf 3244399)) (node (lf 352291) (lf 14832738507) (lf 925803) (lf 10940022812))) (node (node (node (lf 82208726765350394861289480) (lf 136351925076026) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62126769446929) (lf 1540279456911376406) (lf 3162371)) (node (node (lf 819742003801809042) (lf 133056342933606) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737953542169) (lf 53332555817045) (lf 3506497)) (node (lf 8117414157133615939724) (lf 1679561) (lf 13208337187768711561254) (lf 3449251)) (node (lf 1482925) (lf 13960265870) (lf 63228563054643) (lf 10940039198))) (node (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 53332287348809) (lf 3522833)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 123709890977949) (lf 3162451)) (node (lf 18144022470673) (lf 5436416071) (lf 66528037642281) (lf 100065222246416)) (node (lf 12416524455) (lf 123709085524113) (lf 112434528969722038816768052) (lf 12214255651)))) (node (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 981902380739747986) (lf 1693419988130136120)) (node (node (lf 99516339626131) (lf 126458467762266) (lf 99516339626131) (lf 99516339626131)) (lf 12685090997) (lf 119311441666201) (lf 3260709)) (node (lf 102814874558611) (lf 68723570860061) (lf 1585320401323032608) (lf 3473761)) (node (lf 88521357631633) (lf 129207314784459) (lf 68727060930667) (lf 10201096216))) (node (node (node (lf 112161729937549) (lf 138550679928886) (lf 112161729937549) (lf 112161729937549)) (lf 11879669903) (lf 14295916693) (lf 1711436585126035516)) (node (node (lf 47832446984199) (lf 15704342629) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135846) (lf 1558296054712582170) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 860261) (lf 3359091)) (node (lf 1400995) (lf 15906513101) (lf 7584194665) (lf 10469531676))) (node (node (node (lf 114908697043081) (lf 14630469696) (lf 114908697043081) (lf 114908697043081)) (lf 97318323159184) (lf 119311441649815) (lf 3293443)) (node (node (lf 1253401) (lf 133056611369066) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 68725718605909) (lf 3195205)) (node (lf 1288047087694594070) (lf 1876173) (lf 127008828350631) (lf 3219847)) (node (lf 1368103) (lf 53331750395921) (lf 1666395090623021106) (lf 10603749406))) (node (node (node (lf 10134659219) (lf 16241279043) (lf 10134659219) (lf 10134659219)) (lf 133602945163411) (lf 48934106505241) (lf 3326231)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 121510733389981) (lf 3424599)) (node (lf 35736342749209) (lf 5436416009) (lf 1925227) (lf 117657408552976)) (node (lf 11879653513) (lf 63228026200147) (lf 136905641320661) (lf 1335360))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631067738) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 120410953392339) (lf 136905641074869)) (node (node (lf 12013723795) (lf 14362124374) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 53332287234073) (lf 3490077)) (node (lf 50031738724379) (lf 103366643826842) (lf 123709890863261) (lf 3359067)) (node (lf 18143888220177) (lf 13490512009) (lf 7181262891) (lf 128652524994576))) (node (node (node (lf 5033271307) (lf 12214362166) (lf 5033271307) (lf 5033271307)) (lf 11879686315) (lf 5973385299) (lf 16712114361)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 136904298930329) (lf 3326247)) (node (lf 120409073901723) (lf 103916399665309) (lf 15101272273) (lf 3260771)) (node (lf 88521223381137) (lf 6241755211) (lf 110016382146554406048989228) (lf 126454038577176))) (node (node (node (lf 1215980696489771014) (lf 123157785346106) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 11812520078) (lf 14832803989) (lf 16980353213)) (node (node (lf 100615985504407) (lf 16242221170) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 120960977617098) (lf 3522875)) (node (lf 121508719730843) (lf 11806208974138999439392) (lf 1941733) (lf 3277173)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 7583965233) (lf 126454307012636))) (node (node (node (lf 7674638247921714299016) (lf 15704342592) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878470707) (lf 972895731106496662) (lf 3482023)) (node (node (lf 84628054252200188107194376) (lf 16912449648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614297241) (lf 68725987057741) (lf 3211591)) (node (lf 720663361889681550) (lf 12027736542807803314182) (lf 127558852591782) (lf 3506557)) (node (lf 127005875314855) (lf 12396716465226405969936) (lf 134156727763122) (lf 15369224222)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 120410819158163) (lf 9298262528114529304756)) (node (node (lf 14161436819) (lf 14362214486) (lf 14161436819) (lf 14161436819)) (lf 3825639445) (lf 123709622509781) (lf 3440927)) (node (lf 50029859659787) (lf 1548349) (lf 9298167940976811344076) (lf 3539291)) (node (lf 53328528777233) (lf 15638143177) (lf 129207851638955) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 12214640694) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 7852466261) (lf 136904835801273)) (node (node (lf 47830836387863) (lf 128657893703776) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501828630) (lf 9150593986187843141784) (lf 3211569)) (node (lf 981886983952629915) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 1008894837821505680) (lf 7315628109) (lf 130307900154029) (lf 136349643374616))) (node (node (node (lf 1302671) (lf 128655343566906) (lf 1302671) (lf 1302671)) (lf 62126769446957) (lf 48934106587159) (lf 2072801)) (node (node (lf 118208171532435) (lf 16913309820) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023607) (lf 990912328639266970) (lf 3408193)) (node (lf 6936696433977169445004) (lf 811075) (lf 7047274535) (lf 3375481)) (node (lf 1417385) (lf 13624729743) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 1204243) (lf 16912449600) (lf 1204243) (lf 1204243)) (lf 100617462112403) (lf 53332287348821) (lf 3211529)) (node (lf 119307280507017) (lf 1116994424494424216) (lf 123709890978005) (lf 3342667)) (node (lf 87421510402190) (lf 15503909063) (lf 66527500755017) (lf 85771570872336)) (node (lf 3825606697) (lf 14027399313) (lf 66528306159701) (lf 133051511095326)))) (node (node (node (node (lf 9740205152083120300038) (lf 16241279011) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288703019) (lf 133605092909203) (lf 66528305946681)) (node (node (lf 86321931657363) (lf 123159932829786) (lf 86321931657363) (lf 86321931657363)) (lf 12685058227) (lf 136904298930391) (lf 3178789)) (node (lf 87421711769747) (lf 68723839311931) (lf 53332555800657) (lf 3375457)) (node (lf 53330676293657) (lf 12175328511995280900106) (lf 129758144315562) (lf 100065759117336))) (node (node (node (lf 42333143965709) (lf 12214730806) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 14564368595) (lf 1711436585663037532)) (node (node (lf 30238650327047) (lf 138553498501216) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957911) (lf 1558296054712647754) (lf 3408183)) (node (lf 51129505521691) (lf 1135011022429913244) (lf 1089997568963535010) (lf 3285391)) (node (lf 417827) (lf 15906480331) (lf 925799) (lf 100066027552796))) (node (node (node (lf 82209907429036952849072140) (lf 138550948364346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11216124826914660876304) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 963857191877664914) (lf 136354877866086) (lf 963857191877664914) (lf 963857191877664914)) (lf 66524816023605) (lf 53332555817037) (lf 3522881)) (node (lf 8117414155484147122316) (lf 1745097) (lf 128108608643271) (lf 3506553)) (node (lf 1876141) (lf 13557612686) (lf 1666395641519816786) (lf 100066161770526))) (node (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 133602810945683) (lf 66526963769431) (lf 3178773)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 139103053766869) (lf 3342675)) (node (lf 35736342749213) (lf 7047028807) (lf 136904835915977) (lf 102264245534736)) (node (lf 11342766217) (lf 1008921229187940496) (lf 112434676543674628493180980) (lf 12215148598)))) (node (node (node (node (lf 109962438246537) (lf 16912449571) (lf 109962438246537) (lf 109962438246537)) (lf 3288702989) (lf 1089988771796639890) (lf 1693419987324829752)) (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 136903762043033) (lf 3309861)) (node (lf 120407060603027) (lf 68723839311925) (lf 1585320401054597152) (lf 3490145)) (node (lf 123705863954589) (lf 15772377291) (lf 68726792478797) (lf 117657945423896))) (node (node (node (lf 112161730035853) (lf 12482773050) (lf 112161730035853) (lf 112161730035853)) (lf 11879637135) (lf 14832836821) (lf 16980549869)) (node (node (lf 84023517438318590189256710) (lf 15705350250) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167352135830) (lf 1558295504352788506) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 893029) (lf 3391859)) (node (lf 1466531) (lf 14027432077) (lf 7584194641) (lf 117658213859356))) (node (node (node (lf 114910844559501) (lf 15033172032) (lf 114910844559501) (lf 114910844559501)) (lf 1466419) (lf 118211661586583) (lf 3318163)) (node (node (lf 48930482233367) (lf 136355146301546) (lf 48930482233367) (lf 48930482233367)) (lf 101717107974297) (lf 68725718605901) (lf 3227973)) (node (lf 1288047087694594062) (lf 1876181) (lf 127558852821190) (lf 3375485)) (node (lf 56628540153895) (lf 62128917192777) (lf 134706483716307) (lf 117658348077086))) (node (node (node (lf 10403094675) (lf 16643981379) (lf 10403094675) (lf 10403094675)) (lf 133603213598867) (lf 66526426882073) (lf 3490073)) (node (lf 7969822190145161560200) (lf 103916399648923) (lf 139103053766813) (lf 3490135)) (node (lf 53328528793625) (lf 7047159881) (lf 7315742795) (lf 119856431841296)) (node (lf 15637815465) (lf 63228026216531) (lf 136905641320629) (lf 1335363))))) (node (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 10994736873683535806474) (lf 133605092925651) (lf 139104664330421)) (node (node (lf 14161207443) (lf 15369683030) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 66526963769369) (lf 3522845)) (node (lf 32437673615379) (lf 103366643761306) (lf 139103322218653) (lf 3391835)) (node (lf 35736342732825) (lf 14564335817) (lf 130307900334283) (lf 9664593936))) (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 6241820755) (lf 16712016089)) (node (node (lf 17044108140563) (lf 15033213024) (lf 17044108140563) (lf 17044108140563)) (lf 9002857885867424759956) (lf 136903761928345) (lf 3244331)) (node (lf 120409073868947) (lf 139100906021045) (lf 15101272225) (lf 3309923)) (node (lf 123705863938201) (lf 5167996941) (lf 110016824868412175078228012) (lf 128653061865496))) (node (node (node (lf 10671497359) (lf 12483076154) (lf 10671497359) (lf 10671497359)) (lf 11409866894) (lf 16443416725) (lf 139104664395965)) (node (node (lf 118208171548823) (lf 16643981413) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136309) (lf 990912328639266970) (lf 3326269)) (node (lf 121508719763613) (lf 581699) (lf 2007269) (lf 3309941)) (node (lf 1384611) (lf 14027415751) (lf 62129722695729) (lf 128653330300956))) (node (node (node (lf 7674638256168252850316) (lf 917568) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878437907) (lf 118761685827734) (lf 3514795)) (node (node (lf 101715094462613) (lf 136355683172466) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280857) (lf 68725987057693) (lf 3342663)) (node (lf 87971601793174) (lf 14430052551) (lf 127008761233574) (lf 3539325)) (node (lf 15503646887) (lf 15101206733) (lf 133605831098546) (lf 126454441230366)))) (node (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 15772115115) (lf 133604958691475) (lf 9298276040562678857908)) (node (node (lf 7748434236364146507923) (lf 133055269191766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 136903762043093) (lf 3473695)) (node (lf 50031738740763) (lf 35738222026805) (lf 9298154428528259072156) (lf 3244381)) (node (lf 53330676293661) (lf 14564270217) (lf 129758144512202) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 15369420854) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 5973385237) (lf 1121530463204868280)) (node (node (lf 47832447000599) (lf 15033303136) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3162419)) (node (lf 981886983818403986) (lf 139100905971869) (lf 106994141370980030466244642) (lf 3309933)) (node (lf 1008894837687255184) (lf 7315496973) (lf 1135037413930598572) (lf 138548666662936))) (node (node (node (lf 1187857) (lf 12483166266) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 1540279456911474758) (lf 2040033)) (node (node (lf 118209782145171) (lf 128658296356966) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136297) (lf 120410617757850) (lf 3440961)) (node (lf 8117288054694580748428) (lf 630857) (lf 6913024071) (lf 3408249)) (node (lf 1482921) (lf 13960298694) (lf 64329148555315) (lf 138548935098396))) (node (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 133602945179827) (lf 66526426882133) (lf 3244303)) (node (lf 119307280490633) (lf 1531963) (lf 123709890977997) (lf 3211601)) (node (lf 1318945) (lf 126458200129735) (lf 66527500754985) (lf 86871082516496)) (node (lf 7046897705) (lf 15101206673) (lf 66528306159669) (lf 136350046027806)))) (node (node (node (node (lf 9740205152083657170950) (lf 16241680498) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 133605361344659) (lf 1693419988130267224)) (node (node (lf 99516071190675) (lf 14630559834) (lf 99516071190675) (lf 99516071190675)) (lf 12148170901) (lf 123709622509721) (lf 3195173)) (node (lf 102815008792731) (lf 68723570860085) (lf 1585320401323098192) (lf 3408225)) (node (lf 53330676293649) (lf 14698520779) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 14832804051) (lf 1711436585663037500)) (node (node (lf 47830836371463) (lf 15435874405) (lf 47830836371463) (lf 47830836371463)) (lf 101717107859607) (lf 12765561280206010400794) (lf 3424567)) (node (lf 51129237069845) (lf 1135011022429847708) (lf 1089999767986790562) (lf 3457393)) (node (lf 811043) (lf 13758980237) (lf 876647) (lf 102265050841116))) (node (node (node (lf 114908697059469) (lf 548928) (lf 114908697059469) (lf 114908697059469)) (lf 11879686289) (lf 119311441748167) (lf 3195139)) (node (node (lf 963870386017198226) (lf 138553901154406) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953443865) (lf 68725987057755) (lf 3547567)) (node (lf 8117414157133615890572) (lf 1876169) (lf 128108608643239) (lf 3539321)) (node (lf 1876149) (lf 1712209) (lf 1666395641519816754) (lf 102265185058846))) (node (node (node (lf 5570224147) (lf 15704342595) (lf 5570224147) (lf 5570224147)) (lf 102816619585683) (lf 53332287348761) (lf 3277077)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 121510733455517) (lf 3359063)) (node (lf 53328528793629) (lf 5973352521) (lf 136904835915945) (lf 9664200720)) (node (lf 15637749927) (lf 1728595) (lf 112434676557187076642734132) (lf 12482723875)))) (node (node (node (node (lf 109962438312073) (lf 16912769148) (lf 109962438312073) (lf 109962438312073)) (lf 7315267629) (lf 1089990970819895442) (lf 13872496542763149099064)) (node (node (lf 117108525703317) (lf 14630649946) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 123709622493337) (lf 3326245)) (node (lf 120409073885339) (lf 68723839311917) (lf 15101305049) (lf 3514795)) (node (lf 88521357598865) (lf 128657491853515) (lf 68726792478765) (lf 119856968712216))) (node (node (node (lf 1171471) (lf 12482797626) (lf 1171471) (lf 1171471)) (lf 11476983951) (lf 16443449557) (lf 16980549853)) (node (node (lf 87421443301523) (lf 917605) (lf 87421443301523) (lf 87421443301523)) (lf 101167352037526) (lf 121510733439179) (lf 3391803)) (node (lf 103914386186389) (lf 1441187618913452064) (lf 958565) (lf 3424627)) (node (lf 1859747) (lf 15906611405) (lf 7584194609) (lf 119857237147676))) (node (node (node (lf 114910844559497) (lf 827456) (lf 114910844559497) (lf 114910844559497)) (lf 32439284441139) (lf 118761685926086) (lf 3326211)) (node (node (lf 48932092846101) (lf 138554169589866) (lf 48932092846101) (lf 48932092846101)) (lf 136901614297269) (lf 51133398229021) (lf 3260741)) (node (lf 1288047087694561294) (lf 125358554317000) (lf 127558852821158) (lf 3391869)) (node (lf 10847144904496058220550) (lf 53331750363153) (lf 134706483716275) (lf 119857371365406))) (node (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 66526963769429) (lf 3522841)) (node (lf 1269787) (lf 103916399583387) (lf 139103322218709) (lf 3539287)) (node (lf 35736342749201) (lf 14027399367) (lf 7315742763) (lf 123154966773776)) (node (lf 12416524425) (lf 63227757748243) (lf 139104664576213) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x169a476c41108bd 0x12c3c145a78a7a 0xd7a478c5b511df 0xf4c1cc88f3870e) (w 0xdfc1e848f587aa 0x105400448f787aa 0xd9c47dc45f11f3 0x1caa47ec39906be)) (q (w 0x1da4344472b8ed2 0x56c480c6cb11ff 0x241606180089207 0xe642c785dd08c6) (w 0x151c2ff836706be 0x22ca483c46b0c7a 0x1e92484c8ab0ad6 0x1da4365490b890e))) (q (q (w 0x22bc24387a8921b 0x43c0ad490f91c6 0x244e1f483d09223 0x19a436a49158096) (w 0x22aa48bc3430dab 0x1b4a485c8d51216 0x246634883430cce 0x246e48785b51215)) (q (w 0x1934325836d120e 0x24763a98750920f 0x241c47d491f8d9e 0x43c422490788d6) (w 0xc140bd815b1243 0x2406680830fc2 0x248e052839d112a 0x177422f8387095d)))) (q (q (q (w 0x1934325858f079e 0x1572492c5ff0c7a 0x15a448489278a62 0x242632688af0c96) (w 0x22aa47dc38d11f5 0x22bc2ae89298b6a 0xe641af88fb0c9a 0x23ee49285470bfe)) (q (w 0x17742ef892308d1 0x1d34335868911f6 0x1e8416d89250c3e 0x22cc48386410bd2) (w 0x187e484864b0c9a 0xd7a47dc90508d1 0xe6447e89058936 0x151c47d85dd0b1e))) (q (q (w 0x1d3247dc5ff0c7a 0x23f630d815f11fe 0x1d44484c7530e31 0x186c492c51d1247) (w 0x1472496c1831257 0x16d43f3492f8306 0x24ce2b586169263 0x24d644d810f1095)) (q (w 0x179c49bc0850011 0x1c5247cc8f908d2 0x24bc0af893991fe 0x20d4166861a9277) (w 0x19ac3a685b511c6 0x24f60c1815f0d12 0x24f649e85b50fd5 0x1f9c0ca82db11f9))))) (q (q (q (q (w 0x33c49e88d50f4a 0x29401f8009019a 0x177422f846911ea 0x23ec30f88f90a62) (w 0x17fc32585e90a8e 0xb6c30d461f920e 0x23e63b4871491eb 0x1af247dc5b511c5)) (q (w 0x24f638a88fd8ed2 0x24fe46883e10f05 0x25063f583e10edd 0x71437087130d39) (w 0xc3c4a2c3511287 0xcfc1ef84d30496 0x65c28e85190686 0x24540ec878703d6))) (q (q (w 0x198c36787190416 0x213c166861b0ea2 0x22fc471889f106a 0x151c2da881110f2) (w 0x251e1cc83a10bd2 0x1e0c49f81970a39 0x1d443318719122a 0x235441882cd0c36)) (q (w 0xdb432585e9128e 0x18fc262863d0b2a 0x151c1b3835f0732 0xd7c1cc8595041e) (w 0x251e31e854706ce 0x7cc4a4c20b03b1 0x224a5c2c1057a 0x16544a3894b019e)))) (q (q (q (w 0xd9c1af83990c7a 0x24a445749478a8e 0x17742ef89471253 0xd9c1af83990b1e) (w 0x151c483861f06da 0x18042ff863d0c9a 0x6ec0df85908c3f 0x15740fb8948920f)) (q (w 0x151c4a3c3690ace 0x25362da88889293 0x164444686011292 0x151c2ff839906be) (w 0x18f4483861f0b1e 0x253e1ce84c49293 0x22344a485311299 0x187e31e89070c3e))) (q (q (w 0x15e24a4c2c30579 0x16d4467495183ee 0x25561d888f292a7 0x24dc234495787a6) (w 0x24dc1b68952926f 0x222c46c880f0bce 0x203c00449378c3e 0x222c49b841512a7)) (q (w 0xd4c1cf49378c3e 0x30c04184af0992 0x2566234845f0012 0x1e143f481971275) (w 0xd7c25783e9018e 0xf3c01f83d7070e 0x11ac052895907aa 0x17741b6845f08d2)))))) (q (q (q (q (q (w 0x22b444589370a66 0x192c2a3861f101e 0x24de2ff863f0c9a 0x20cc49dc1e70ac9) (w 0x185c46782cd0ad2 0x198c3a889330c36 0x25660cb851d0e32 0x256e1f483ed06bd)) (q (w 0xf3c1eb89590f0a 0x7124aec5e90a8e 0x79434e81d90426 0x20cc37082bf0cba) (w 0xb3416a857106a2 0x29446781ef0586 0x24cc30d861707f2 0x1bdc3a8844f08a6))) (q (q (w 0x1c5438c866b0cc6 0xfa43c281970a3a 0xf5c1bf835f0742 0x203c40685e90a8e) (w 0xd8423a88bb10ee 0xda41e2835e83df 0x24cc02a88cf0066 0x198c33287510ce2)) (q (w 0x94c28e87190e36 0xce2f48547032e 0xcc32ec04b0f09 0xaf2019c03f08ea) (w 0x257e060871b84f6 0xcc4b0c3e10cb9 0x22744ae81ef07a2 0x17fc31f863d098a)))) (q (q (q (w 0x237423a88d90c02 0x24dc32688ad0c96 0x2404a81568067 0x1e9c0d2835f076e) (w 0xb6c3c287c706d2 0x186c1f084d9119e 0x1d3428e85191266 0x203c2f485470e2a)) (q (w 0xb3438d883283df 0x156c160471b8586 0x259613d85e712c7 0x198c36785c50685) (w 0x2438d861b0ea2 0x224b3c80f0bd2 0x198c3a8861b0e36 0x2944b3851d0e32))) (q (q (w 0x7bc33586f708a6 0x17fc320863f0bd2 0x237423a88d9101e 0x24dc32688ad0c96) (w 0x179a0f7c3610066 0xda429980090112 0x259e264839706be 0x1f1c0b481150011)) (q (w 0x5bc0c1818f0fd2 0xf344b3889d03de 0x203c2ff863f0a8e 0x7be019864d115a) (w 0x20c3f4871b1259 0xec41cf84c90246 0x29438d492d87ae 0x1a243a8815f0c36))))) (q (q (q (q (w 0x1c5438c866b0cc6 0x1243f48183125e 0x256601f89590f0a 0x1c6c3d380c11065) (w 0x256238dc2db059a 0x2449683d312c2 0x18fc2f4803303de 0x237423a88d9101e)) (q (w 0x24dc32688ad0c96 0x78c1a985788067 0x233c1cf855d0ace 0x113c1b085b512ba) (w 0x186c3a6866b0dee 0x17a42a384170e36 0x237423a88d90bfe 0x24dc32688ad0c96))) (q (q (w 0xce01985dd07ee 0x220f7c6670ea9 0xdba019c80f0066 0x235238dc3d511ee) (w 0x24b6471880f8b6a 0x574349c6690d25 0x83c1234959821e 0x13142ee858e92bb)) (q (w 0x177631f863d073a 0xcc31e89070011 0x227c26c87c892c3 0xe644a3835e92cf) (w 0x17fc2a385310b1e 0x25a631e89070c02 0x1f9c3e2811502d1 0x25ae0b78183031e)))) (q (q (q (w 0x25b61a185c50a39 0x25b40cb88f112d5 0x1d4433186cf0e32 0x9ec4a5496b8c36) (w 0x1e94418896d8182 0x11d44b582db059a 0x151c46888d51156 0x1804326864b0bd2)) (q (w 0x25a64b4863d120e 0x16d441a896d0f51 0x18042a382db059a 0x23ec4b4863d120e) (w 0x23ea4b6c9690c96 0x2e4488496f8c96 0x1f224b9c18312e3 0x45417b89758626))) (q (q (w 0x1544229497781fe 0x25dc0b680a5055e 0x15464b987eb009a 0x1ea43f581951221) (w 0x252c05280c10196 0x213c2a8883504f6 0x5a22a8c205113e 0x15424a5c16b0106)) (q (w 0x1af437b820f0b6a 0x1d3433586890d66 0x25b44b784750c36 0x241c30085e90a8e) (w 0x15464b485dd0c7a 0x154435ec5b5115d 0x1f5a2a8c9690c9a 0x16d44274969841e))))))) (q (q (q (q (q (q (w 0x2fc15e496d9096 0xb6c16687a51062 0x11d42da896b0586 0x91c0f881e892df) (w 0x25e602689778486 0x25be2f4896f101d 0x5bc4bdc6cf0685 0x1d444a582490cc6)) (q (w 0xb0c30d804d0486 0x11d44bc80cb057a 0x24a42f4896f11c6 0x18f4483864d0c96) (w 0x25be06082bc920f 0xb6c16687a51062 0x24ce499861b0586 0xb0c4bcc0a50579))) (q (q (w 0x25cc4b5815b1062 0x226c3f38183021e 0x24cc3a6866b0d12 0x24ce40785b508ea) (w 0x90c331824912f5 0xaf4161861b0ea2 0x57441a80a5007e 0x60c23a897302b6)) (q (w 0x25bc41a4751821e 0xb0c16d82cd0f52 0x1a24335874d0c36 0x227c3f584750ea2) (w 0x192c494893311c6 0xc0c483896d0c9a 0x15442c885310bbe 0x24dc32085e912c2)))) (q (q (q (w 0xce01985dd0c7a 0x219c2a8c5b510c5 0x18044a380330bbb 0xe641af85910ff6) (w 0xcc432863d0b1e 0x14722efc5470bfe 0x15423a8c3e10326 0x219443385df0a62)) (q (w 0x16dc46840338066 0x48c26445518b66 0x241e087815c8bbf 0x255c1ea49338306) (w 0x251e10082ba926f 0x255e0c1817f0efd 0x224b0c5b3109d 0xf4a4b5c1bd04fa))) (q (q (w 0x68c0b5496f87de 0x1a543ac86ae92f7 0xaaa357c1c504d2 0xc5419e497d859a) (w 0x260614f860e92ff 0x260e2f883170c6d 0x26161bf838708cd 0x261e0be80ab02bd)) (q (w 0x1b2a4c4c29304fd 0x2636179898b91fa 0x263e0c18315067e 0x1f1a4c8c1a710b9) (w 0x25524c9c7bf073a 0x79c2af4995886a 0x17e62fc85e4932f 0x26661a0890102bd))))) (q (q (q (q (w 0x5aa4cdc32d0609 0x1340b4499d818e 0x26860d387e0933f 0x1d724d1c8010011) (w 0x1c7c38e49a58cd6 0x146c4d4c6d3134f 0x198e33186b69357 0x146a344c9a50d11)) (q (w 0x1d8436646b79272 0x26be1a089ad8ebe 0x1c544d8c7690e09 0x26d633386c29367) (w 0x1a2c4dbc7610d7d 0x26d64da870a9373 0x1d72402c8050011 0x13f445a49bb9362))) (q (q (w 0x26fe4d58340937b 0x224e0c81f0011 0x201c00447fb8ff6 0x19dc39a869a900f) (w 0xd7a34dc091038a 0xdb41e749c387d6 0x270e27789c2938b 0x13fe28184ff06bd)) (q (w 0xd02281c4911209 0xf9c1af49059352 0x27263b486b2938f 0x268a0f7c1ef0c35) (w 0x247c30d49cb818e 0x273e36a8340939b 0xabc4e8c9c90d95 0x275612e82f493a7)))) (q (q (q (w 0xabc4ebc6670d71 0x1d4c37d49d98d22 0x114c4eec68d13b7 0x1bde3b486f693bf) (w 0x198c34649e18e9a 0x1a444eb82b093c7 0x279e04180d893cb 0x1bf23fac7f50011)) (q (w 0xb3444841ef83de 0xb024f4c859104e 0x13e41af49eb83ce 0x209c23a883889f3) (w 0x1bdc38a49ed9056 0x1d7e3b0875e93df 0x22ca333c6670d21 0x1a46415885d059a))) (q (q (w 0x90a4f8c64d1075 0x20040ec49f3809a 0x1b641a84801910e 0x233440f81d893eb) (w 0x714330869e903f 0xd4414689428cc3 0x250e05f81668d3f 0x151c2f149f78242)) (q (w 0x118a4fdc54113f3 0x6f416049fd8826 0x83c12049ff8372 0x280e10785949403) (w 0x1ad2502c04d02d9 0xac417a8a07936e 0x282e29885909413 0x1c1a506c12302cd)))))) (q (q (q (q (q (w 0x284637c8a0f8ec2 0x14c42f34a138972 0x285e1fe84b8942b 0x1fa250cc9df02bd) (w 0x28763f58a1b8b66 0x226a50fc1e7048d 0x1f3a510c8d307fa 0x1f12511c3150626)) (q (w 0x2142512c84b0626 0x237a513c7cb0626 0x57a514c7c70642 0x27fc0044a2b9232) (w 0x1f04081889493ff 0x15042a385e0945b 0x82c2d68592945f 0x102423145938732))) (q (q (w 0x16d446c4a318922 0x4043e24a338b6e 0xaf251ac84b0fce 0x1cda51bc0c104ee) (w 0x138444a46658cca 0x165239bc7c1116a 0x16c251cc227046a 0x1cfa51dc5450776)) (q (w 0x1d4e360873f8ea6 0x1cea51ec3b1073d 0x28fe36587698ed2 0x31c520c19902cd) (w 0x7340e982ea9487 0x291e4d6833e948b 0x26b431c4a498c72 0x1cf43b086b49497)))) (q (q (q (w 0x1cee4d2873a949b 0xf4a4d2c11502cd 0xa6c1824a4f87ae 0x1d7c3a74a518526) (w 0xcfc4c582f48e9f 0x29563ac865294a7 0x295e0e280050d2a 0x1fba52cc5690c31)) (q (w 0x1d8439e4a5b8bd6 0x297609187fa8e7b 0x1fc21c7c38f0039 0x194c0024a5b94b6) (w 0x1acc15646538caa 0x17ac2ec46558cd6 0xbcc50382b094bf 0x298e091880694c3))) (q (q (w 0x91c12282250421 0x6e40dd824694cb 0x1eb2532ca6514cf 0xbda534c2cb059a) (w 0x29b619f8a6b9316 0x18e2334c6690d89 0x2940b646c58bd6 0x150429a4a6f855e)) (q (w 0x23f43ae4535837e 0x29ce190885c94e3 0x91a53ac39d07a9 0x90a53bc1db040a) (w 0x281c1554a79841e 0x29f616687d894f7 0x13e253fc2650bb5 0x2a0626284f989ea))))) (q (q (q (q (w 0x2a0e19f89d10559 0x118628180c308c1 0x90a542c1270991 0x90a543c227045a) (w 0x99417a4a8983e2 0x1b643ac86f29517 0x1ba63ac86e88de7 0xaba4e1c4ed1385)) (q (w 0x166c31d4a8d83b6 0x2a46168886a951f 0x118c1b3848d06bd 0xd9c2334a9388d2) (w 0xbb254bc493152b 0x10442674a99853e 0x2a761b683d49537 0x1ee254fc4ef06bd))) (q (q (w 0x10f41af4aa18636 0x2a9602683d09547 0x119a553c1d304b5 0x124c1af4995932a) (w 0x22c0974aa9891a 0x2ab60e682ec9557 0x2a7a557c43706bd 0x1d8437c4ab189da)) (q (w 0x11f430d46bf8d7e 0x148e29181689567 0xf521f5c3eb138d 0x1e4c00449c7809a) (w 0x2ad63ae863a8f27 0x295436c466b8cd6 0x183a36cc351000a 0x2252ac6470546)))) (q (q (q (w 0x9e418541c7838e 0x14ce2a08532956f 0x1472482c9050a31 0x10442314ab987c2) (w 0x2af622185e09577 0xf3a55fc40b0992 0xe042314ac1873a 0x27742284ac388d2)) (q (w 0x2b1e49c8518958b 0xecc2644ac982b6 0x2b40ad4acb899e 0x2b3e13c85e6959b) (w 0xaf2568c55b0a69 0x1d843454ad384da 0x2b5e4dc815c95ab 0xbda56cc5310bc1))) (q (q (w 0x12542314adb9372 0xab44f1815e95bb 0x2b86190833e95bf 0xc124e6c9cd067d) (w 0x19ac3824ae3824a 0xe1400f466b896a 0x114c4f7851c95cb 0x1c1e56a870695cf)) (q (w 0x2b5608784bb1222 0x2ba6251849f06bd 0x2bae14c82a30605 0x574576c9390a39) (w 0x2bc6080815a95df 0x15ac24389250c39 0x24960cd894a8ad7 0x2b34056847713bd)))))))) (q (q (q (q (q (q (q (w 0x2bd61b6846895e7 0x179257bc4d70975 0x2a241234af98066 0x2bee32683389513) (w 0x2bf625c89b30a31 0x2bfe07b81ff0039 0xe5432f86c90dd9 0x16a42c74b01800a)) (q (w 0x5aa582c3991607 0x244a583c049033e 0x9e42f14b09872e 0x275e4eb86fc9617) (w 0x56c586c9e30559 0x1bec4848518961f 0x11444ee815e8df7 0x2bb6576815a9213))) (q (q (w 0x2e44efc9df02b5 0x1b8e37183509623 0x18ea359c8f90d65 0x1c7c37e48f9935a) (w 0x2c4e49e851a8dfb 0x2c5639086d515c1 0xf3a35dc6d70d75 0x18ea58bc36107ae)) (q (w 0x1c7638e871f0eca 0x114a58cc31b05e9 0xdb422f4b1b8df6 0x2c7e49c815c963b) (w 0x56a590c9b30a35 0x1c4c3a34b238172 0x2c961a885f50dc2 0x1142593c1f9057d)))) (q (q (q (w 0xaf2594c71913b6 0x7942af4b2b810e 0x17f413785e2965b 0x1b7636e8350965f) (w 0x25462ae89510acd 0x1312598c0ff0975 0x18e2599c39b09de 0x43c25d4b358bd2)) (q (w 0x1b863708350966f 0x17842f382990c1d 0x2cee1cd8a809673 0x1c2a379c6f306a1) (w 0x2434382470b8e3e 0x243605c82ac8e0b 0xbd259ec09f0891 0x2c5428c4b3f927a))) (q (q (w 0x2d0618a82f2962b 0x253a5a1c91f067d 0x16341ea4b4589da 0x2d261cc835e968f) (w 0x18e25a5c3d70a39 0x6fc2994b4d94e2 0xa0e0de82828a67 0x1832304c5470c11)) (q (w 0x6fc29b460d8a8e 0xa060de82808a6f 0x7a2108c1bb0421 0x151c30541e98372) (w 0x9fe0de827e8c17 0x183a4c0c5471301 0x150c2bc460f8a8e 0x16c62a285b08af3))))) (q (q (q (q (w 0x26222d7c5450b5d 0x110c52a4989837a 0x81e0d9820694ab 0xe522fac53f0be9) (w 0x14fc2fb43958692 0x17ce29f85f28bef 0x1692134c1b504d1 0xd2c20045a58a7a)) (q (w 0x100e1a584028803 0xd920efc1b103bd 0x6dc2964365868e 0x14be0db852e8a5b) (w 0x25da518c0c31461 0x6d4357497794ce 0x299e1a48b008d5f 0x1232dc65b0009))) (q (q (w 0x195c002465f8cbe 0x1632c80048caf 0x71232cc6950389 0x1a640e246958d2e) (w 0x71634e81c48d2f 0xd4234cc6db06a1 0x1ccc2dc43518dbe 0x1a0e3b086828b73)) (q (w 0x19f2338c7390ce1 0x1c7c342467d8e3e 0x19ce36b86728d0b 0x1a1a33fc6d70cfd) (w 0x1d6439146878dae 0x1a863ac86a08d3b 0x1a5232bc75b0cad 0x1d6c34c46958eb6)))) (q (q (q (w 0x163a580048d33 0x1b7234bc74b0d2d 0x1cd439246d78e96 0x1b7639a86ea8db7) (w 0x19e21a8c73506a1 0x1c4c32d46798e26 0x1b7e38986e08cb7 0x1a9233dc6c90cf5)) (q (w 0x1b2435546a58d92 0x1b1e36486c68d57 0x2232fc6c90cbd 0x72c00441b98372) (w 0x6fe0df80088397 0x220ddc1bb0011 0x72400441bd837a 0x1b263fe80088393))) (q (q (w 0x22370c7d30011 0x205c00446eb9016 0x1c7e40980088e27 0x22391c7b30011) (w 0x1dc400447259036 0x1e00381d88013 0x14ba0ecc34d0a59 0x14e40ec452d869a)) (q (w 0x14b629c852c83b3 0x2952297c5410a6d 0x5f457945378a8e 0x1cd60828b188e67) (w 0xcfa39cc2b51311 0x15bc4a2474b8626 0x89c19c47598ada 0x1d86383815c8eb7)))))) (q (q (q (q (q (w 0x1dc630d89e108a1 0xab23d9c91d0c39 0x40c59147d38d76 0x202e21b8abc8ffb) (w 0x204e2f184390bcd 0xf3a40bca110979 0x1c1c25e481b873e 0x278618f86609313)) (q (w 0x41431d89bb0975 0xcfa52ac31b09c2 0x106a55ec31505b6 0x1a240ae4af3811a) (w 0x247c30e46898c76 0xfdc2f2491f8686 0x15a40ed85649603 0x3fc25e4b1986c2))) (q (q (w 0x2d4612489ce969f 0x2d4e13d80cb0579 0x12e24a4c25d1291 0x28442284b559376) (w 0xff423e80ad0972 0x2d662dd861896af 0x12e23b8c0af0ee1 0x2d5431c4b5b8e0e)) (q (w 0x12e25aac31b020a 0x2d7631c87350ba2 0xf545afc36108a9 0x2d8e1328b0e96c3) (w 0xc844d7c9af0c71 0x62c5b2c5eb09c2 0x2da611585b096cf 0x2db62c78b6b8b2e)))) (q (q (q (w 0x25e25b7c0af08a1 0xb443b8497984ba 0x2b40bc89088ee3 0x2b42284b7188fa) (w 0x169436f872e96e7 0x292a5bbc22316eb 0x132a525cae109c2 0x5e45664b79873a)) (q (w 0x2df60d0899c96f7 0x25125aac4e116a9 0x2db22d0c5a30b42 0xfdc2314945873a) (w 0x13840828b5c96db 0x40c27084b896bb 0x2e0639f870896ff 0x2e0e39384db0dbd))) (q (q (w 0x100a5c2c18f1209 0x31c23146f38de6 0x1424285835e970f 0x142e0ca833e8a13) (w 0x119c22f8087083d 0x1cb639685a49713 0x15725c5c1d90bad 0x31c2334b8d8a5e)) (q (w 0x2e462988b38971f 0x17825c9c5310b1d 0x178a5cac5ff080e 0x1c9c0ec4b978c02) (w 0x2e6e4d485189733 0x1a8c0ef4b9d867e 0x159c1c1855e973f 0x179432383049743))))) (q (q (q (q (w 0x2ca659485189747 0x183a5c2c3131709 0xa541404ba58546 0x56a5d3c30b060e) (w 0x2540474ba98d6e 0x132c045841c9757 0x2eb604482bc883b 0x2ebe12882d912fd)) (q (w 0x18e25d8c5c70c31 0x9e415d4bb3861a 0x3f403d80a2976b 0xb0c19f40a381f6) (w 0x13ec27b835e976f 0x165c1df8b689773 0x1a9c1034b698b1e 0x1c7428d4bbb8d2e))) (q (q (w 0x2ef6273831b0e3b 0xb0415f82930505 0x1264247835e977f 0x2f0e2ba855c9783) (w 0x129e25384a106bd 0x23ce21e83b911e5 0xd7a20ec41d0989 0xc5419f4bc58b52)) (q (w 0x2f2608e84c8978f 0x2c0a5e5c3150681 0x2241404b038736 0x2b9a5e6c303060e) (w 0xb025e7c17d015a 0xa8c3064bd184ee 0x2f562ab82be97a7 0x2f525ebc3110cb1)))) (q (q (q (w 0x105c2f3462d8c5a 0xefc1da84c497ab 0x2f6e1dc835e97b3 0x17925eec2790609) (w 0x178a5efc5fd04e6 0x1962579c5e115e6 0x2d725f0c52d0d3a 0x66c0b44b5d8636)) (q (w 0xd6420e4be38092 0x10725f2c94516d2 0x15725f3c94f086a 0x10d44a74be986da) (w 0x2fb61cb841c97d7 0x299c373834f06c9 0x4401780730cbe 0x114422784b50972))) (q (q (w 0x95434a86ac8023 0x956374839480e7 0x10e44a7434f93ea 0x11dc5b744398886) (w 0x2dbe1ac8bec8d5b 0x2f92017c02f069d 0x2ee42654be5873a 0x185c2dd863497df)) (q (w 0xff40084bf18bd6 0xd541b38b888023 0x2fae21e8bea9713 0x2fc25f9c369079d) (w 0x1c5c38c875f123a 0x170c1a14bf58a2e 0x2640474bf78c3a 0x2fee1c6895097f3))))))) (q (q (q (q (q (q (w 0x1982491c9230a31 0xd0c5fec24d04a2 0x18d43a7861697ff 0x17ac5fa85bd0b82) (w 0x30062e882ac97eb 0x1aba601c0b902bd 0xe4c1e84c05850e 0x3026207835e980f)) (q (w 0x302e36f87470be5 0xf42606c3b31545 0x10b46054c0f807e 0x33c2314c118522) (w 0x17ec2f04c13882a 0x18ec6088634982b 0x105c09384ce9823 0x244e1cc8912982f))) (q (q (w 0xf3a5d9c5e91765 0x10542314c198732 0x245e48b87209837 0x206a60ec39f1389) (w 0xc5431c481b86ce 0x308613e830a983f 0x2aba611c9810579 0x26c40084aaf8766)) (q (w 0x4628c87150dee 0x17923b0c7610971 0x178a5d9c3051766 0x11d428e4c2584ba) (w 0x131e1e684c6984f 0x2a0a614c361149d 0x2f22541c31504ca 0x10d420f4c2b882e)))) (q (q (q (w 0x119c0438b1c985b 0x20c57a4c2f86da 0x2fec2ae4c318116 0x30ce37e874097f7) (w 0xd7a5e1c3691785 0xff42284c358776 0x2e3e2818b8e986f 0x113a61cc11502c9)) (q (w 0x17ac4e64c3b87fa 0xf3c1b08c3a987b 0xd9c20a845e987f 0x310e4b583049883) (w 0x311605683fd1211 0x1152623c0cb02cd 0x14ba624c4b51422 0xd4c4a883cf0732))) (q (q (w 0x7642b88b829897 0x17542d9861717e2 0x1bdc39e875f0e9a 0x312c1b08c3b0df2) (w 0x15242f585cd0742 0x26d417b4b8387fa 0x2fb62778bec97e3 0x117a625c3690a69)) (q (w 0x3112626c41106ce 0x2ac56f4c4f82f2 0xe340fe857898a3 0x315608284b898a7) (w 0x16c24a8c53112a1 0x18f631e860f03a6 0x18ea62bc0870371 0x1fd262cc51b0b7a))))) (q (q (q (q (w 0x1f543ca8c5b817e 0x20d262ec183032a 0x31864198c5f8b66 0x318e41885b51069) (w 0x245e16d89170a39 0x10bc14680710d35 0x12e40f6821d01be 0xcfc1a0813d0276)) (q (w 0x1c5436a86871362 0x292206fc3130e42 0x9a441d82870512 0x27b435883fd0c96) (w 0x10945c38351104e 0x12e403c83a307ee 0x23f44d882f50976 0xddc235882d104a))) (q (q (w 0xeac217869e80f3 0x4f409d81ed043a 0x1a0419f8341043b 0x209408280790d96) (w 0x1e61bb882d0fe6 0x1f543fa8c5d1349 0x5bc0c781830f6a 0x109608a87f484d3)) (q (w 0x2c52217c49708cd 0x179441b468189ce 0x241234fc5e90d37 0x2082358c32109ce) (w 0x26961868315060a 0x208a58ac2db1071 0x1a7c5244c5d84d2 0x319606387948d3f)))) (q (q (q (w 0x20ea633c20f0615 0x2f2a634c8390c96 0x3192635c4d71356 0x144c41c89ed090e) (w 0x31b6298859698cb 0x20aa637c0830fe9 0x31c626c84e113e2 0x19a417b82050485)) (q (w 0xc4c12480ff18e7 0x208c0cd87b51042 0x1dcc0268c6f02d6 0x121c2738c6898eb) (w 0x18ea634c51d0a36 0x20d441d85c909ce 0xc4c4bd882b0c96 0x208c0cd87b51042))) (q (q (w 0x1dcc0268c6f02d6 0x1fd22e4cc750ece 0x121c41c4c778246 0x1c8463485190b92) (w 0x31c43fa812118ea 0x20ac0b78c771052 0x1ed40cf879512f6 0x134637816b0336)) (q (w 0x118c41345c98ee6 0x31c45c2846b08ee 0x48404588291042 0x208c4bd882b0246) (w 0x66c3da819f0f2a 0x1dcc0268c6f02d6 0x31ca2e4c7f50b92 0x2e14634c7210492)))))) (q (q (q (q (q (w 0x146a63ac3130a32 0xc4c63a807901be 0x6bc414882118e2 0x45409181210f6a) (w 0x3fc026882d0fe6 0x1fd428985c9009e 0x1e44a587f480f3 0x15cc2d04079809a)) (q (w 0x1e44114c758ae2 0x23e647c8bca80f3 0x1e545b382db0d3d 0x252c044808b0342) (w 0x1ed463883210fea 0x193c41c804d084a 0x20d4129864d1076 0x1e441588230b92))) (q (q (w 0x208a03ccc771052 0x62c411469f8322 0x172403c84250f6a 0x17a42f5869a80f3) (w 0x11f404380850c36 0x24740b6882701ae 0x20e416d83450d9e 0x94c0d087950c9e)) (q (w 0x5bc0d18773106a 0x208c326883b0642 0x1e40b4819d0f6a 0x3343fa40d7809a) (w 0x13403c816d01ae 0x135c2ef882881af 0x21c06b882b09a2 0xd16026807902da)))) (q (q (q (w 0x66c3da45c99636 0xf84624877309b2 0x20d441b8ae707fa 0x5a40b780a515f2) (w 0x21c1c983d306c2 0xf441ce8829010a 0x20ac066882708ee 0x1fd405f879501ae)) (q (w 0x1e40b68c5f1066 0x172441d469b809a 0x1e5441384770d36 0xd843fa80bf019a) (w 0x5bc0b680a507a6 0x20ac026807902d2 0x307c41045c981ae 0x1e42f28bb30bd2))) (q (q (w 0x1e44d2469b9046 0x166c41a49a59046 0xe7441989a50c76 0xd841fe83d51052) (w 0x1a6c41b8ae708a2 0x1c5c41386f70ebe 0x21406683450e2a 0x2943fa851d010e)) (q (w 0x1e40b4816f02da 0xf5c06b882b009a 0x11dc41343458b92 0x1fd405f80cd0f2a) (w 0x13403c816d068a 0x20a21a2c0d71056 0x20dc29783fd073a 0x20c41ea85e50aba))))) (q (q (q (q (w 0x15ac1b085690bd2 0x2b9c228861d0c36 0x209c37b891d05b6 0x33438a87190f2a) (w 0x147405f8087010a 0x20e463288350fea 0xf5c1a2883b0c96 0x5bc0b680a50b92)) (q (w 0x208c026807902d2 0x2e7203cc0d71056 0x197a06bc48705b6 0xcfa1a2c1070216) (w 0x18e22b5c2d5063a 0x172618e833f051e 0x1a6e18a8a6b1795 0x1dcc4d2c04b0485))) (q (q (w 0xc341a0824904a6 0x1c8436a820f060e 0x20845988823106a 0x20a438a89b1166e) (w 0x1e43ea8393073a 0x2cc60258a789637 0x2d9e084810d0cb5 0x12de28d89b3096d)) (q (w 0x2ece282850106bd 0xcfa60fc4d91709 0x245262fc30f05a6 0xa541854c658732) (w 0x16dc4184c77860e 0x1c3fa4c799066 0x17ac2ea4c7b905e 0x1fd46158b8c98fb)))) (q (q (q (w 0xe7441985b71062 0x139c41487b5079e 0xe1c1c0838d09ae 0x8841914b8d89a2) (w 0xd0449980550516 0x1a4c33986c70686 0x136439086e30daa 0xf8412984d309aa)) (q (w 0x9a43b988291572 0x208c01f804b073a 0x1e449b83cf0faa 0x2e3441a85b31066) (w 0x11ac4168825105e 0xe1c1c0837106aa 0x60458d85168443 0x1f54025877307c2))) (q (q (w 0xf4c41a83cf009a 0xe04110838708d6 0x313c3b9422198c2 0x1f54493804b106e) (w 0x20d42da804d1062 0xfc1e7839d1052 0x1e54413893718c2 0x88441584a30926)) (q (w 0xd541c68381070e 0x2bf2110c46b105e 0x3fc17b428b89b2 0x10fc21a85e08647) (w 0x19ce60c835e8947 0x2c6a363c5310946 0x1e525c6cab909ae 0x2aa45748827188a))))))))) (q (q (q (q (q (q (q (q (w 0xc1a622c46b105e 0x208407f858d065a 0x241c0ae87b517f6 0x20ec3498c710c96) (w 0x2ae45c687211636 0x1b1c41b8c451056 0x11ac41785b51062 0xf3c03c87d50442)) (q (w 0xfc6308ac11052 0x20aa363c83507a6 0x1a7c0c0879515d2 0x1e43ea882f0d8e) (w 0x1a7c02587728d3f 0x3184339835907a6 0xc1a339c221105e 0x1494339469f841e))) (q (q (w 0x2e3629884a28d8f 0x31161fe8a670979 0x2084483803f126d 0x2ae43908a030d26) (w 0xfa441a87730302 0x20bc1af89550776 0x1f54339822108d6 0x2564410495580f2)) (q (w 0xf5402583f492b3 0x5f42508794989f 0x145c5fa8b1b1072 0x2e3441b846b09ae) (w 0x2d4228bc5b51062 0x19241218721061a 0x161c2c68269125e 0x20ec3258bfb1046)))) (q (q (q (w 0x20d42da88310a2e 0xd6421f8c4f0792 0x11ac363882b12aa 0x19cc47983d70442) (w 0x145e03c87d5105e 0x253c265808b0fe9 0x20bc33988f3073a 0xff456289108b0f)) (q (w 0x161c28b88288ce7 0xff440b451798c2 0x1e5455e88228b0f 0xff450946c79072) (w 0x60c27548179876 0x1b7405b87111222 0xe94018839514ce 0x43c40b84bd05ee))) (q (q (w 0x4cc19688211046 0x19a434983fd0fe6 0x30ec37c8a0f0dfe 0x2b42275c30d1076) (w 0x188c57946dd8b9a 0x1c465c685310952 0xf440a88393169d 0x12b402581a50882)) (q (w 0x13ac3b983d70952 0x1ed455c851d0c96 0x135c63884d31076 0x1fcc412801109a2) (w 0x1b403c87d50af6 0x1be450783fd0fea 0x20dc61d86f70e2a 0x88428984b10e22))))) (q (q (q (q (w 0x20c41b6882708d6 0x145c1b088350b6a 0x94c3b9444198ba 0x9a41908905122a) (w 0x20d441d88230f6a 0x107432584d109f6 0xe74289846b0952 0x11044148beb06be)) (q (w 0x2da2134c82f0442 0x115c29a894f1676 0xe7428b826906da 0x11044148beb06be) (w 0x2f62134c82f0442 0x20c45c987f5082e 0xd7c13488350b6a 0x1104414839d17d6))) (q (q (w 0x1bfa134c221105e 0x20a401f817f12b2 0xf443b9844f18ce 0xfdc046808b082e) (w 0xd7c5c88399122a 0x884235882f171a 0x149403c87d506c2 0x209c411864f0c9a)) (q (w 0x16d441887f506da 0x145c134882b106a 0x1d3447a87948443 0x30ec5c186f715d2) (w 0x11ac4168825105e 0x209c411852506c2 0x20d42da883106da 0x88441b85eb0a2e)))) (q (q (q (w 0x193c41c864d1076 0x2f9a220c2691056 0x8842208829073a 0x20d42da883106da) (w 0x145c134882b0a3e 0x9a62bf86368443 0x10f454f444185ee 0x132c04584c4887b)) (q (w 0x12b60568a188953 0x157a110c22118c1 0xc5461e44eb83c6 0x1c4602683d28a2f) (w 0x205e28c89b30969 0x12f447aca11089d 0x255613e8304922b 0x2566196811b02a1))) (q (q (w 0x18c03381fb15c9 0x286602582449367 0x2a7e0a9807d02ad 0x2daa55ec1f703d1) (w 0x178a562cb930a62 0x2cee1398b1b8bfa 0xc0a5a7c1e30481 0xea5a8c3070112)) (q (w 0x2dae0a781510466 0xd7a5c1c10302b9 0x6343d84bd986d2 0x313e27c84c897cf) (w 0x317622f8c5708cd 0xce2638c0850379 0x32061168c7f852a 0x2f6a4e9c9d30685)))))) (q (q (q (q (q (w 0x2f6e26784cb086e 0x179c2f0829904fd 0x28f651e83d29907 0x26541e94c85938e) (w 0x19603281ae932b 0x179a506c0cd1419 0xa642f34c878822 0x179a644c4110bc2)) (q (w 0x32262088c8904fe 0x91a645c1e7057d 0x274a646c1bb0372 0x15bc52b49d38596) (w 0xc4c0c58340991f 0x324e04a80f69923 0x59a53dca7b05e9 0x3343c94c95819a))) (q (q (w 0x32661b68566992f 0xf541e8837f17b5 0x326e1b5835e86ff 0x176264ec39d0b2d) (w 0x9941554c9f84ca 0x150c5f488b89943 0x265457a4ca38a82 0x24da4cac36d153a)) (q (w 0x159222bc43508ae 0x27241554ca586da 0x191c5e94ca78d96 0x32ae12e8a5e9953) (w 0x206a1b5c36b08cd 0x5b240dc353130a 0x301a4c2c123010e 0x31c415d4c0787ae)))) (q (q (q (w 0x18da657c2bf195b 0x21c2f2474f8e9e 0x97c18b82f29963 0x32ce165885a862f) (w 0xf8e34c86ef07c5 0x1bbe2c883b50b2d 0x1dda65ac0b908a1 0x32de42e87d90302)) (q (w 0x32e646085b51171 0x45c0b34cbb86be 0x1fac08087c8997b 0x2e456f4cbf909e) (w 0x330e092830a9983 0x902662c1231285 0x33260dd8cc78372 0x3322665cb51198d))) (q (q (w 0x8246654ccd800e 0x1f9400386e0999f 0x1d3e3a7861899a3 0x334e43080070ff5) (w 0x33562f188131301 0x335e05f812102d9 0x1fea491c9230c35 0xacc1754cd98242)) (q (w 0x159a159c1f30526 0x14c42af4cdb8a62 0x337e14d830299bb 0x33860fc81f30481) (w 0x2f32671c3610acd 0x2241604ce58656 0x91c1058a6499cf 0x33ae2d5859099d3))))) (q (q (q (q (w 0x2a1c1834ced8416 0xa4c66f4cef8412 0x135c26c87ce99bf 0x33ce0d0816a99e3) (w 0x325267ac1151929 0x11c0044c958242 0x33e606889fe99ef 0x229267dc40906bd)) (q (w 0x33c667887bf09ce 0x30da67ecc710609 0x7cc12246fb8df6 0x3406107859699ff) (w 0x143a580c5e91601 0x1cda681c35306aa 0x22c2f2473799e2 0x329c19e4d0592aa))) (q (q (w 0xfc41f9835e994f 0x7341088ce087e3 0x341e00d80f487e7 0x1322684c5b70fd1) (w 0x135c3ef4d0b823e 0x16d457a87e69a1b 0xe044934d0f8fd6 0x78c6684d11871a)) (q (w 0x344e29885e10bfa 0x334468ac57709d5 0x1b8268bc5310bfa 0x345c68cc5e3011a) (w 0xe646044d178a62 0x345c1158b930dc2 0x1b82604c3690fca 0x1bbc1af8d17881e)))) (q (q (q (w 0xda429887e51812 0x33442bb855e9813 0xe645c985ad1a26 0x17842fd85fd06be) (w 0xda429887e51812 0x11bc23c802e9813 0x26c422784b50972 0x138431a875d0dee)) (q (w 0x22c3ef81550f62 0x1f743f187db082e 0x17a430782a307ee 0x1b8420b808115e6) (w 0xf0c2d487f11672 0xe645c98599077e 0x15ec3f283590742 0x1ec2017c7ef0a62))) (q (q (w 0x295411b823502aa 0x5563f885990b62 0x78c2af81fd0489 0x554505820b19a2) (w 0x1b844b580890fae 0x1f7c5628393079a 0x253c30184470bfe 0x202c4098d170bc2)) (q (w 0xda4604802f06be 0xd8429887e506da 0x55620b86e0805f 0xafa237c47d0ee1) (w 0xd4c56247718c52 0x17823f1c6010af2 0x30262fe880b9a32 0x334460487e31015))))))) (q (q (q (q (q (q (w 0x159c0fb822b0b16 0x1f8e01789270a62 0x135c3d889a102a1 0x12f425a810509a2) (w 0x247453e86189343 0x11bc3c889a10e12 0x105404587df0fba 0x1f544b486e102aa)) (q (w 0x1fc41fb8c57057a 0xa7c15286011672 0x17a430182990546 0x1f94604880b0fde) (w 0x249c2b485310ace 0x1f8c5c98393005e 0x5541058cd082ab 0x249c298856703ee))) (q (q (w 0x17ec4a84155805e 0x15d41af429986aa 0x33442d582991672 0x1f9404682750bc2) (w 0xbc493856703ee 0x14c40aa86ef0b22 0x16ac30742998dc2 0x18042d842a599a2)) (q (w 0xd7c2ba82a503a6 0x1bbc14c85e31026 0x159c0fb81550b22 0x1f94298802f124e) (w 0x5561ce83d0805f 0xa661f7804b07a1 0xa9619a81d3066d 0x15e219ac3fd1891)))) (q (q (q (w 0x11f43d043378712 0x11dc459457588ea 0x1e722d5c5750f5a 0x311a3f1c883090e) (w 0x6e2405c0cb19ce 0x1f8c44849518246 0x11dc3d345ab8b56 0x11dc45847e3915a)) (q (w 0x21414149698f56 0x724d0c2bf0576 0xbc3f64c098716 0x30dc61985da99cf) (w 0x7dc1224c3387fa 0xe7c47b4d1383fa 0x132439b4d1786a6 0x1aac3764d1989a2))) (q (q (w 0x27dc4e581669a37 0x1dbc0cb87e09397 0xeec2ca495792ae 0x27407e4d1d8762) (w 0xc4c0c789be9a3f 0x10f6249843c9a43 0x12ae1a983590955 0x32da654c4431951)) (q (w 0x31462d495792ae 0x32de00381bc98b7 0x1bca59cca2f1671 0x14fc60546f38696) (w 0x2f3e23b8bce9817 0x1ac21a7c349069d 0x14f42d046b1831e 0x31d629d8c748b43))))) (q (q (q (q (w 0x2e223acc53b0eb1 0x9f46824d238932 0x35e0ca80d69a0b 0x37a642c04d1909) (w 0x19bc02240df820a 0x13041cf4d25800a 0x204c30785e29a4f 0x34ae1ce82989a53)) (q (w 0x7ba696c3211491 0x13220f7cc3b0bd6 0xe741bf4d2f89a2 0x2af62ac8abc9a63) (w 0x8462c5822b0421 0x1ef44418bbd1125 0x34ce08a8c46977b 0x34d6065827b0581))) (q (q (w 0x9bc13d81c919a5 0x321468b836e84df 0xd841c989149a2f 0x6243dc4d3787a2) (w 0x157c5d085789a73 0x34f64dd86c49a77 0x32ba69fc02b0cb5 0x32c6464d418372)) (q (w 0x25ee023897a9a87 0x16c26a2c31b0d89 0x32326a3c5910dde 0x1c3924d49800e) (w 0x193c42e4d4b9192 0x28140658bac9a9b 0x2eb60268d411a86 0x353e44a8c371105)))) (q (q (q (w 0x354644785eb1125 0x4aa6a9c20f1995 0x26ec31c4d558106 0x20c18249bb96fe) (w 0x356613c8cd49aaf 0x2aa26adc3fd0ba9 0x1c0df4d5d8a0a 0x79c69d4d5f8a82)) (q (w 0x9ae1358cb69ac3 0x23826b1c0070371 0x22826b2c8e50bd6 0x20e26b3c7cb09c2) (w 0x4ac1834d698bd6 0x2a432f4d6b96a2 0x35b61f0851a8153 0xc2c183832904d5))) (q (q (w 0x35c613c83029adf 0x118c23483811545 0x351c11885909547 0x35d606782bc9ae7) (w 0x34ba6bbc1e70575 0x1cec3624d7987ee 0x12e458086388e77 0x1fb401787e89603)) (q (w 0x35f613282ac9af7 0x35fe66f8ce11abd 0x254a6c0c3270609 0x2d426c1c8bd000e) (w 0x1c0dd4d858412 0x362613682ba9b0f 0x362e08781010f7d 0x36360ed82050481)))))) (q (q (q (q (q (w 0x363e05c80ab0f39 0x1ec26c8c007100d 0x21026c9c105021e 0x36563cb87d7015a) (w 0x363c3ca80ad104d 0x5e40be877e9b2f 0x36464548d909b33 0x13226cdc0070e25)) (q (w 0x36762088acb1546 0xe0e1c1838d11d9 0xd7c2218c710bc9 0x13245658d9d0706) (w 0x193c30443838822 0x2e4157438d8c9a 0x367e05c89e48c13 0x2e5a6d0cc7108c5))) (q (q (w 0x8346754da384e6 0x35643128b0a99d7 0x356621f89809617 0x36966bf822d0481) (w 0x369e165817b067d 0x17a433085a30c6d 0x14ac29685e30e52 0xbd401682068a5b)) (q (w 0x32c415e4da985e6 0x31c46584dab84f6 0xf0e1e185b09963 0x22ba6d6c0c30375) (w 0x36c64568daf8b66 0x5440a680390a19 0x327e1fe8c9e8a1b 0xbd42ec84b30c71)))) (q (q (q (w 0x36ce4db873d0ebe 0x93431b8a711b51 0x36d618a85b30b7e 0x36de1c580590039) (w 0x36e63d2817b0fcd 0x26ee19084e11375 0x118a6ddc2790bc9 0x2ab26dec08d010a)) (q (w 0x2fc425d4aad83a6 0x24e04980e497e3 0x2232072c03f0489 0x16ac48b4dbf8b66) (w 0x245e3ce88831122 0x17c62f585f117c1 0x2202285c2db0a15 0xc744f04be1873a))) (q (q (w 0x83c6b98cca93c3 0x18c418683151082 0x11c4a589a29b83 0x60c0cb87dd0ef6) (w 0x16d44464dc382de 0x371e67e81669b8b 0x351c6b982351995 0x272a6e4c20f0b22)) (q (w 0x1b8a4e5c7bd022e 0x18626e5c4e509c6 0x16ec2d1866105b2 0x36cc48e863704c6) (w 0xc5436686cf0ebe 0x73c69d42638bd6 0xb0c4f481e71342 0x2f94440826312fe))))) (q (q (q (q (w 0x14ac3ff88850b9a 0x1ca444586311112 0x193c4488dc503b2 0x3092131c88d1082) (w 0x168c30c8da90bd2 0x247436588fd0b76 0x8146a345a38d9e 0x30966d482f30426)) (q (w 0x18dc29682d90b45 0x178c69485e9050a 0x23f43af8c2504ba 0x18c429586cb0d9a) (w 0x32b4645452d862a 0x27a46d9c1e70b47 0x3714444897f0586 0x14b44474dcd8c9e))) (q (q (w 0x222c3ff888504c6 0x37140ec87290d56 0x37343278891111a 0x18c42958dc91082) (w 0x135c44042639116 0x17342e78be50c72 0x2002296c6310a56 0xd7c2af859303c6)) (q (w 0x178c40986210bfa 0x2f0c12e852d111e 0x22242958887184a 0x1ca4355888b0c62) (w 0x1d7c3288dc503b2 0x18c436586cd11fa 0x2f2a296c3151106 0x98c441852d1b86)))) (q (q (q (w 0x8140e98d4684c7 0x97404682f304fe 0x21022e7c5e30bc2 0x14ac6e4426384c6) (w 0x98e131888b0c62 0x63c3ce89cb0fb9 0x18860b781950306 0x17c416a8bb11305)) (q (w 0x2244126825117fa 0x2214296864f111a 0x37140ec87290ffe 0x2474366875f04c6) (w 0x3724420452d8d9e 0x18c4295852d0f3b 0xa1c6da452d9116 0x2ff46e1833f051e))) (q (q (w 0x22143278883111a 0xa3e18a86ab0ffe 0x157c12e8947104d 0x19a40f18c25062e) (w 0x81410587571002 0x16642e385910c32 0x222c31888890a56 0x37140ec87290d56)) (q (w 0x209a4a3c285111a 0x19a44cb8c2504be 0x260c3a787670ad2 0x2ff42f882d5128e) (w 0x22144468baf049a 0x18c4444852b0ffe 0x224418a86ab1116 0x1ca4131852d051e)))))))) (q (q (q (q (q (q (q (w 0x14ac3ce8dc503b2 0x2682131c88b0c62 0x36fc131428f8b9a 0x37606e848884c7) (w 0x46c244c2710609 0x322c04282ba8a5b 0x79c69d82011346 0x3714444852b132e)) (q (w 0xeb436f45f18c96 0x147428d847f0906 0x7040ef479d8b7a 0x994650800f1b52) (w 0x70647e89c91afa 0x178c2f0808d1345 0x704447861f128f 0x17c44f488270a56))) (q (q (w 0x222c13188930c96 0x76439486ab0d4a 0x27a41a186cb1b8a 0x220c6e1864b0be2) (w 0x187e13188930c9a 0x76c23f8ca10be9 0x15cc69d861d0c32 0xc44187866103d6)) (q (w 0x1b3c4e4891d0c3e 0x1ffc44283430d96 0x224444688890a56 0x209c32688831b86) (w 0x224c32585f113d2 0x1b6c3a2872904c6 0x77a30fcdc503b2 0x27244be82ad001e)))) (q (q (q (w 0xc3c12f833f0d96 0x1a9430f825117fa 0x1ffc44281d90e52 0x370c448888d1b8a) (w 0x27a4413864d1106 0x98c449864b0be2 0x17c6420888d0b66 0x16443218b511345)) (q (w 0x224c295861f841e 0x16cc44585f104c6 0x344c69d4263911a 0xb1c33045f18abe) (w 0x98c42c42c7859e 0xb3e08b8be284c7 0x79c3b886291959 0x1b6e2da8889132e))) (q (q (w 0x168a3a2c5b31115 0x265c0f38d3b0402 0x1b6e36d894d0ee3 0x16f42c78c6b17c1) (w 0x2f94440494d8b32 0x18ec2f484d70b9e 0x224c420894d0c6e 0x1b343af86cb11fa)) (q (w 0x224c6e48dc10682 0x193c4418dc30c96 0x173c6a8494d8e8a 0xc5a2e7c8410bd2) (w 0x10ac2d08591040a 0x186c2b885730b32 0x173c30c86370c72 0x1b3c47e875f123a))))) (q (q (q (q (w 0x210419e86cb0d9a 0x1ffc4378dc91b82 0x18c44a68891104e 0x7042fa45cf8e8a) (w 0x19242d3830d0386 0x17a421884d1075a 0x1a8c354872f0e8e 0x16f43ce86190a36)) (q (w 0x10c62cc85b50b76 0x16642c8820f1082 0x2474365888510de 0xd0c36989a70d9e) (w 0x224c32688831b86 0x70444746a99116 0x1b8c4a386a50d56 0xf641ee85e908fe))) (q (q (w 0x21bc2e586190c3a 0x97440946a5910a 0x329c3a2c35f111e 0x15740ed83691942) (w 0x221c35285690abe 0x2cda352c8891392 0xf443ee88810726 0x268c025892502aa)) (q (w 0xf5c1f085150ef6 0xaaa4c1c5cb0c3a 0x76c1b48ca10e8a 0x260c2b4855f0aba) (w 0x221c35283130f7a 0x247436589b11392 0xd0c36886650d9e 0x16d4444888b1b86)))) (q (q (q (w 0x1a9430f88408d4b 0x222c3268883160a 0x173c2d988930d52 0x209c4a6889113d2) (w 0x2de22e7c8590db6 0x4544a1461f823e 0x253c1fb85d48d4b 0x146c44084d10c66)) (q (w 0x269c13185bd18d6 0x56a319cbcb0da6 0x4645df87dd014a 0xe7426584a901fe) (w 0x135c27388810f7a 0x1d7c319863b09a2 0x210418a8bcb0d9a 0x1aa6447876911fe))) (q (q (w 0x2f4436dc08318cd 0x1aa23a2c1bf04ee 0x16d444481e71b86 0x24745ac86368d53) (w 0x1b3436789438ebe 0xaec161894d867a 0x22446a885d704ba 0xc5435488830c9e)) (q (w 0x79c3b482631126 0x210444785b51112 0xb741708d5e8d53 0x86c179825d0576) (w 0x169a109c2130622 0x1e7428d872f075a 0xb0c2d145a78b7a 0x1c8436a85a38686)))))) (q (q (q (q (q (w 0x16f448b82130b4e 0x1d14420888510de 0x79c4418dc31122 0x84e44585b51112) (w 0x9740df80c10581 0x245c28e86130bae 0x22440f382630b96 0x1b4433288831b86)) (q (w 0xf422d3c6d3134e 0x1dec0258a1f0b1a 0x168a3cec3d707c2 0x370c109879d0b4e) (w 0x18c4326864b1106 0x79c44787450d52 0x23f42da88890a62 0x31d2109c88b0ed2))) (q (q (w 0x109e31b8619084e 0x134426b894f1101 0x2f2c366875f0c76 0x193c4418dc30c66) (w 0x175c1fb8d511122 0x98c18a82650bb6 0x24ba2d1c893111e 0x1fc4d380f908d6)) (q (w 0x96c63386d303f6 0x365c07f83411afe 0xf84186822d014a 0x1dec5a8815f02ba) (w 0x13402581bf0fba 0x173c4ae8241007e 0x169e42c8dc3041e 0x139c440861f0f79)))) (q (q (q (w 0x1dea30fc4d109ae 0xf5c1f083d30096 0x1aa65a881be8c67 0x1b543cec341061a) (w 0x187c319851b0e42 0x21646e185a715a2 0x173c2da88890a62 0xc344a6461f841e)) (q (w 0x35442eb825d0606 0x220c327889113d2 0x168c420820f0c3e 0x23fc42c82631126) (w 0x14c444788270ed2 0x168e2e785b51112 0x172e28e86130b95 0x91c309c20505f1))) (q (q (w 0x12c24380bd0216 0x1dec30e867b0cbe 0xf741f085c10dc6 0x1dc2f685cb07b2) (w 0x176c2eb81db001e 0x9946be8ca10862 0x98c3ff888510de 0x18c43b488fd1392)) (q (w 0x192c448864d1106 0xcac1938800801f 0x78c4be825d0606 0x210410785a703b6) (w 0x247433289a7001e 0xd0c36786d10da6 0x220c44889e91b86 0x223c2d1864d0c96))))) (q (q (q (q (w 0x23fc2da88890a62 0x84c413888b1392 0x18e2007c8590b9e 0x1b3c3af891d084e) (w 0xc0c186833d0d9a 0x17542eb825d04c2 0x1ffc437888f1aa2 0x2a1203bc89304c6)) (q (w 0x16cc00740bd882e 0x16d46d98888801f 0xb0c327821393d2 0x3c365885912fe) (w 0x370c44142619126 0x1b2c42c8bcb04c2 0x1e72130c893001e 0x1d12213c20f0c42))) (q (q (w 0x374156443183ce 0x18d412e87030856 0x15c435d83030cc2 0xc7418f85730b76) (w 0x186430d8743061a 0x27a403b833d0686 0x22446a88431104e 0x83c21388830c9e)) (q (w 0x22142da88890a62 0x1b2c2e788590ffe 0x224c007875d0e9a 0x1de44582611082) (w 0x370c1a182c30425 0x220c00786cb10b2 0x16cc03b864b0c9a 0x135c0878bf0801f)))) (q (q (q (w 0x25142c788810726 0x192c449864f1106 0x3762ad8b4680ef 0x2ef449287dd00ee) (w 0x21044d185b1062a 0x90c102820f0416 0x22240258c65048a 0x9242df85b50b8a)) (q (w 0x192c44982530ef6 0x3c32788831b86 0x178a03bc88b10b2 0x16342f48d5104ea) (w 0x194418a82990e9e 0x210444888591126 0xcc4a34213841e 0xcfc36581c1111e))) (q (q (w 0x70632688831b86 0x176c23f810f0801 0x26dc39e892f05f2 0x99435c86b5134e) (w 0x9d45cb42619942 0x24943ee8261111e 0x98c0e083130f7a 0x1934441806d0096)) (q (w 0x1a9c350821301ba 0x2ff434b86590dea 0x268c4208801050a 0x83c105882713d2) (w 0x76c0f381e3040a 0x222402582450486 0x16fc2da85c50b86 0x93412487ff110a))))))) (q (q (q (q (q (q (w 0x3c129877b04a2 0x1dc448888b10b2 0x1de0238168801f 0x146a007c5b3001d) (w 0xe7425440dd89ae 0x3e007888c8383 0x3452109c10b0ca5 0x1a5c39642618a62)) (q (w 0xc761cc859484c7 0x2a92200c0ff1409 0x2fc61c442787ae 0x179c409841a8863) (w 0x18ec2c084ba8837 0x1d7c5078b008ae7 0x168e1ac8bec8b03 0x91410281db14c1))) (q (q (w 0xf8406e45a78486 0x76c0528a0881bb 0x173e05a86528b97 0x28122f6c01b1765) (w 0xddc36c461f8112 0x84219806f0016 0x146428d86390756 0x4f409d815d02b6)) (q (w 0x1a1433389a70eba 0x139c17a86c311fa 0x2ea2010c31b0202 0x35b2037c10f09ae) (w 0x26ac1a143ab89a2 0x17a452c443387c2 0x18ce26c8c548c43 0x762214c4290bed)))) (q (q (q (w 0x3fc30945f78e52 0x1b2c47e8a8a8c27 0x84e08382128ccb 0x762058c0b10b9d) (w 0x263419e45cf8d3a 0x175c21485da8cf7 0x1a743a481d90853 0x9fa350c6590cc2)) (q (w 0x365c3ee427f811a 0x135c08785808d4f 0x1b6666a82bc8da3 0x1b4608789d50da1) (w 0x122a2b9c57305ed 0x1652245c6990e02 0x2442380c2250462 0x25e417a4703814a))) (q (q (w 0x1b2c47f88fd1222 0x268a396c10f0682 0x80459647458182 0x187421685f48e9f) (w 0xa6c15d442d8c32 0x7844d045f5852a 0x1e7616e8d1e8ef7 0x1f3a1c5c38b01e9)) (q (w 0x233a3ffc7cb0bd6 0xcfa413c5511466 0xb343da4883859a 0x245e1fe8a5e919f) (w 0x251e192832918f5 0x254a2ecc3fd0bb1 0x26624a6c6eb0b6e 0x278c3044979807e))))) (q (q (q (q (w 0x1f1c2d987c89307 0xc143ad830a931b 0x26ae2da87c88eb7 0x16dc46e49cb8f8a) (w 0x1541bd801693ab 0x24040ae401780a6 0xd1c1a5845480a7 0xfc0ed824480ab)) (q (w 0x16cc44f437b8492 0xb24127834293c7 0x1fac017893093d3 0x2c34591402f943a) (w 0x2e432a4a598172 0x135c31c46558d96 0x16b62d6859494c3 0x2572580c5c50a35))) (q (q (w 0x2b1c6014b0d83b6 0x21942d98866965b 0x2d1e2d988ac966f 0x2e0a5acc03f1805) (w 0xe4400e4b799272 0x2b260818ac89707 0x14641f0847511c5 0x15dc2b24bb18a36)) (q (w 0x11ac5968220977b 0x2f8626b86fa965b 0x8245f6c2570485 0x29a458a8794984b) (w 0x29a45488798962b 0x365c05787909523 0x7841224c758896 0x16a418e4ca784b2)))) (q (q (q (w 0x1ff426c8ac6863b 0x6417480f88ffb 0x3546003812a958f 0x2d265e28b490b1d) (w 0x2f1619583271b21 0xd926d4c2cd11c5 0x13645644db58dca 0x28be51788c49593)) (q (w 0x1dca6cdc8c51b35 0x1df26dfc78b059a 0x1fc26e0c78d09ae 0xc844724d0d9a1a) (w 0x40c44f4dc38f92 0x35441854dc58f92 0x1d4c64f4dcd9b0e 0xb345ce47539516))) (q (q (w 0x7944d04b9d88ea 0x14fc29d861683cb 0x185e55c88668a77 0x220644080b91051) (w 0x18d431c83a916ed 0x2dde01b81528c6b 0x226e6ccb71b99 0xe40a74dcf800e)) (q (w 0xcc61988b769ba3 0x2dde04e832f02a1 0x374e0c781970ed9 0x3756194832519a1) (w 0x352a467c8cf0f99 0x1c8a6ebcc7b059a 0x1c38f4dd9800e 0x9941fe85da9bb7)))))) (q (q (q (q (q (w 0x237c26b889c9bbb 0xccc119814e9bbf 0x378e4e787429bc3 0x37960ed80a5055d) (w 0x44608881130cb5 0x1ee26f3c69302c1 0x13643dc4de982ee 0x8961128d869bd7)) (q (w 0x37b665b80070835 0x37be0bb81810ed9 0x1dba6f8ccb70835 0x2bc25f3cdef17ce) (w 0x5cc3e04def82ee 0x1ff60bb87fc9be7 0x37d63d4819510cd 0x37de0c1817d0f31))) (q (q (w 0x37e60c181950f21 0x37c60038d5f1be1 0x1e3a6fdc0071009 0x1ec26fec17d02ee) (w 0x37f66fe87910312 0x37ea6edc8c11bb5 0x1e046e74dfb9132 0x239427387c89b9f)) (q (w 0x6040c987909bff 0x1dbc0be876a9c03 0x6243e44e019c02 0x43c45241898f52) (w 0x2fec2334e0390aa 0x381e06781be9c0b 0x38161b68ca31c09 0x328c5fd8c571639)))) (q (q (q (w 0x382669d854906da 0x792702c5491c09 0x150c2ae41e5839e 0x38361b684669c17) (w 0x118c2348381095d 0x2b4e0608ad2895f 0x383e57889110f7d 0x165a708c1fd0abd)) (q (w 0x1f0c6ec4e138376 0x1ea423b888c9bb3 0x1db41f087c89c2b 0x1f8e3f1888a9c2f) (w 0x38663cb84771081 0x386e3c784770f79 0x349a70ec123188d 0x8dc1e14d278766))) (q (q (w 0xf0e02686e0846f 0x325a0b1c1630dc1 0x150c1c14c97818e 0x14b6192852c8707) (w 0x31d270fc1990d49 0x6642184c758552 0x355e0428d568863 0x98a5bac53d16e9)) (q (w 0x5dc01042638a7a 0x58e04181628043 0x1a02564c1771591 0x32c0dd4681831e) (w 0x388e0de830a9c43 0xa2a712c22b1b0d 0x4143e7428b820a 0x210c27087b69c4f))))) (q (q (q (q (w 0x15602a886e9c53 0x1e9a715c2351a8d 0x226a445c88b08fa 0x2802716c7c5020a) (w 0x9dc0de4a0183c2 0x210423a88449c5f 0x237c2db88d69083 0x38ce25487129c63)) (q (w 0x2f9c3bf8df30fc1 0x22d423a889297cf 0x21342db884a9127 0x38d60b887c09be7) (w 0x38223bdc1cf0ef5 0x2fa464c8e0503ee 0x131620884c49c0b 0xc6c704c10105e9))) (q (q (w 0x2db62358b6c9c6f 0x226a6a2c4e11a89 0x11d46c84e398516 0x29d271dc8011a96) (w 0x1a4c44d815f007e 0x2f3c390810f06c2 0x24fc056875115da 0x1e943f388ab0f06)) (q (w 0x38e249fc5b51112 0x23dc1fa4bcf9442 0x2c0c1ce81551c73 0x1a4c0ae803f179e) (w 0x28d43c18ab90e42 0x22243f388ab0f8a 0x28d64b685350b6a 0x238c4468475115d)))) (q (q (q (w 0x21064208852979f 0x1f7a71ec1db14c9 0x35d271fcd931b16 0x60455c4e4184ee) (w 0x390e6ab80d48303 0x241a722c2091b0d 0x35d2723c0dd1272 0x152c3d94e4984f6)) (q (w 0x6ec6a3454b8d1a 0x179421f84ae8f67 0x1054609827b019e 0x37dc6fc87d89c97) (w 0x64e0c987769c9b 0x33de3fd819719ed 0x1942727c19b188d 0x16d43754e518a26))) (q (q (w 0x33dc0b54e538e3e 0x168272ac16f018a 0x39522d0c80d10ee 0x2da42544e559a66) (w 0x2345df4e57873a 0x136437d4e598582 0x397602381ae9cb7 0x1fea72fc04902d9)) (q (w 0x1f640bb87b90236 0x9dc0dd4cd999b2 0x1d12730c307060a 0x45c39147458192) (w 0x13445944e638242 0x2ca626784cb07ee 0x134427e8a251209 0x64e0c987989ccb)))))))))) (q (q (q (w 0x399e04a81a501e5 0xcc40a8832f000d 0x25400c801b0a12 0x37a66f487d88663) (w 0x11ac23a8463001d 0x48c08a89669cd3 0x1b8c62f8bfe9cd7 0x2bb447f83dd0d96)) (q (w 0x101c2f24bff82b6 0x39be0678bd09cdb 0xc2a738c1a50299 0x2ffa739c20f04ee) (w 0x43c56a84d509a6 0x1c6c1c9839d1136 0x24fc3f382db0096 0x29406080cb0f4a))) (w 0x21d440488270a26 0x49fc5b5116e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(3,1026919682631073939),(4,9799073808),(7,1753174),(8,156547503123621811077211596800598703620128),(11,45199106531676837930013731261190864902),(16,2535548817783202240660741470543901),(23,16308748318),(25,139104664576106),(41,1445673074652561422),(42,188030850195478),(50,4543774787472993510439074770550920),(55,309514329630138465305336471574),(57,277328793864097631546246447120),(59,87971601793169),(60,12215115830),(73,381162111102365694651421762979758390525960),(81,534854176828936409132123234440),(84,1012654900665982928595003260938),(88,117570471175457090184601610),(94,1094495670428459155),(107,4464548965583463874585),(110,106390084321065885076029457),(111,58654213782778251633642296189116481565),(114,11812519951),(136,122407096840672632358789126),(170,129207314808974),(177,85222285762590),(192,12987016787981636984849),(196,702645112270495777),(201,684626314707599393),(220,1368210),(221,1400978),(222,1466514),(223,1859730),(224,129207382007955),(226,14905419600110310195234),(227,1384594),(228,1417362),(229,1482898),(236,194620672491619),(239,1324114368224616454),(242,8929264565456276480169),(244,126456052383911),(247,309521584070549424160954171448),(259,1342130966025822218),(264,130305752514731),(265,117570471193471488694116358),(270,212523165492200682788326650029407069528578917757329434),(272,14564114486),(274,1026919682966642856),(283,16913375373),(298,1751958534264283146),(304,1121529913650503849),(305,277331515939561726010775109666),(308,14020088509751536091179),(309,8412557571359201657000),(311,1094475326778835008),(319,950361788171845811),(320,1089971177462849682),(321,1089973376486105234),(325,29319808829438023770046493),(327,6863017558368784269427),(332,15101149329),(338,138551150198940),(345,136351858450599),(355,123617129618052973334986786),(359,102815008792721),(395,11585118260682304167978),(398,139103993176234),(401,1414215499172503594),(408,5132014178744612506526785484234889),(410,34760011924705551143452694),(411,136355079921832),(418,123615100291544634567647238),(423,32040223946946570214768650),(424,14794739153262386675778),(434,1468229558448218118),(437,1040450275608436886),(445,3288653839),(447,1026941125120966798),(449,1094502817254269082),(453,65289705903524282327285908),(454,134706416591060),(455,119308287082633),(458,1486246156249423882),(469,12987503185538090008593),(481,9799065630),(497,277328795487568756363026300994),(501,125359426797777),(504,1026944424327389329),(505,128655344214185),(512,10671538203),(513,12470512451469814947858),(525,8966135553199758000274),(526,8929215044004330766538),(530,819742553893199926),(531,13557293137),(532,921139219441970303187357696050),(534,931043344219167655751412285492),(535,1013428126947156118),(536,716158662683549838),(537,279803768724115271212572344337),(540,134705946779861),(542,8412728729038447386839),(544,940929335145937252125610827802),(555,1026940026482221198),(560,68916704763853643288092819),(567,4464634531228745654297),(580,846779546430816403),(581,2434136767347830231678982132613144),(593,133605831155925),(595,1121521666105114777),(596,120960977551507),(597,1008925627905581208),(598,26599578080260235488075790),(599,74961665925842512922214550),(603,240188176272891670371462545434),(610,1094495670428688586),(611,8117553796212673691791),(629,127558852821161),(636,1139536064883155144),(639,1139536065151606984),(641,1026940026482163865),(644,1139536064882999453),(645,11806461196059701379097),(646,41875225666782005104206695762565955729),(651,309521584070535900715809177632),(657,1013431422864801934),(662,102816485187731),(663,16242262243),(665,15705358563),(666,16242229475),(667,136355885326525),(669,206716307021912),(677,10588976090494949449784),(680,1884267),(693,11806479223652350337056),(697,63145348290970494991996903881989120026),(698,1008889887535603799),(700,136355079848104),(704,1032515441575152628765896966170),(707,12654984398555518156826),(713,129207784546477),(720,4746393366420488496021469271588904),(721,1089994819580379341),(722,13429734148749316948012),(723,53197975208609034126376982),(725,1117015867252736089),(726,1058458625931321514),(727,138554371817644),(728,138554371571884),(732,217710819360870),(740,114859759342597481028821024),(741,50478224155869445255217178),(743,213862125977699),(748,13651113095329869389874),(750,1884224),(751,990912328638914707),(758,68917073748248871836983433),(760,1117019716348854414),(761,13724918087124272185396),(762,103916131229862),(763,224307486441571),(764,1139547611231568050),(772,11437373169657520111647),(773,1135043461982863540),(774,1135041812513849524),(775,1135043461982617780),(777,1414224301640867890),(779,12986944725438186127377),(783,98416962224275),(784,1693488165703065656),(790,75264229494205337832972438),(793,12765583798204147130397),(794,517249969260297448407461202620828797698114),(798,1117027413668823244),(809,14351864145614343323654),(810,11843201539279130345503),(811,14499438098204019736582),(812,14315123789751604543522),(813,14942159955973048975366),(814,128652457885712),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,11843327642267988451354),(819,3514655),(820,3547451),(821,37782916774058281973399612),(824,3481873),(825,284753715345052498618726211606),(828,3318037),(829,19647258443769736931442730),(830,3514649),(831,3547417),(832,4612122915974116999197),(833,3416349),(834,3514653),(835,3547421),(836,309517654212945806846964482062),(840,1117015865104793657),(841,3547423),(842,14499591230488700059682),(843,14647165183078376472610),(844,14499591248083033849922),(845,37781330205425513064038426),(846,3187043),(847,129205234262170),(848,4125806661722910743014263376384913609589063714),(850,720663362091032723),(851,7896026205551489368087),(852,124807187751082),(853,3350827),(854,12618009843415447429145),(855,282280554095039643588122443794),(856,4612122915974116933661),(857,2892087),(859,1292586425543950368),(861,3547447),(862,15033229408),(863,2810171),(866,14020088512500852293692),(867,792356585258758941641344991264),(868,1196099),(872,8458542304514273450104985848602655),(874,3547457),(875,14647165200672710262850),(876,76171477315281164491440278),(877,1058448728715878547),(878,124807925784691),(879,14942313105852063088706),(880,10604396574),(881,15052993570294320398402),(884,3187019),(885,15436234854),(887,129207784546474),(889,282280555275775397087943393298),(891,3383639),(893,284755528881373903497283764246),(894,3514711),(896,129206173704365),(897,10552217703737335218207),(898,2842945),(899,2842911),(901,3514715),(904,13960265887),(905,16241541234),(909,126458200146062),(910,37782916796576829731733536),(911,1196144),(913,10470178844),(914,16644194424),(917,3383655),(918,3732416480631746550397719739105311),(921,3579060201952221806617),(922,11585118278274758623261),(923,1135030266030686301),(924,837771247530205330),(925,13688047119174080364604),(926,3416435),(927,3449203),(930,100615582834774),(933,11806208973589243494429),(935,1040455771153162409),(936,12987016787981636935697),(937,287236849089221411937397956634),(940,2454431560583041301546289728946210),(941,9298001285247925452954),(943,3416445),(944,27808651527870649867649038),(948,3383667),(952,136354945843383),(957,1089973376754573481),(969,10201743384),(974,65288746582760457151651976),(985,1135036313881641106),(1001,1950089428668399638),(1009,8634085150470546735193),(1018,12215009334),(1021,1196096),(1022,29319808829440772280672285),(1023,9298248970029465772060),(1024,963869287847886934),(1026,14630928474),(1027,15033581664),(1029,824250002012627091),(1031,136354877866097),(1033,133605831123122),(1035,29319845736440270149992480),(1037,1053962174002176150),(1039,1135006073687965820),(1043,1917158),(1056,9150593984536695742522),(1088,8043744286519219970071),(1089,11806461178467179749408),(1093,8634040080387332194393),(1097,9298167937122211668057),(1127,9150404801458388541468),(1142,1094495120471548102),(1143,126453434597392),(1144,126453434687504),(1145,125359158403281),(1146,1562797455048327238),(1147,13557637262),(1148,309517654212968340240143351840),(1149,16643981415),(1150,3383611),(1151,3383583),(1152,2629919),(1153,1445673074652561430),(1154,29319845722916825407553568),(1155,10551947470165694996494),(1156,26599578134303431016497166),(1157,9150621011629736509529),(1158,11437373169657520209951),(1159,1117015863091658841),(1160,10551947470165694996502),(1161,129206374768782),(1162,27506309415048039130251290),(1163,111830250545370408986271794),(1164,1292568830941724704),(1165,1117019166458708057),(1166,3449209),(1167,36573843362462369216593952),(1168,8264979067335235330075),(1169,36574286124867380446691360),(1170,716158662280880270),(1171,1094503917638443206),(1172,15436873824),(1173,36574286124865180886564896),(1174,16644882552),(1175,12986944725439260139551),(1176,126454441320478),(1177,86441775180659589822799886),(1178,8486484160886587252763),(1179,1026940026280788110),(1180,2892063),(1181,127558852591799),(1182,2892091),(1183,2564877009946259396022379970273327263598993440),(1184,711647912471961630),(1185,1042471548207216034318083653688),(1186,1135036313882026188),(1187,6973711533059362496566),(1188,100615380738099),(1189,87971601735822),(1190,15705358482),(1191,129207382008018),(1192,120407731724443),(1193,15704670314),(1194,1094478076094660755),(1195,123155906691105),(1196,76472675500278829288685715),(1197,125358554357905),(1198,129205166981262),(1199,1094475876802961555),(1200,12483125306),(1201,8523418188582915293334),(1202,73450766883216111613165715),(1203,981870488190722141),(1204,8929233021562488823895),(1205,16308986035),(1206,15436562490),(1207,123708346867854),(1208,86441553801713007995387935),(1209,708131022280062442320593084447),(1210,702623118883528763),(1211,126456052400270),(1212,43221496398194943306489878),(1213,123705729663121),(1214,11437526296992653131814),(1215,11806479192865622130736),(1216,1135043461982617785),(1217,10588822942266880737311),(1218,986404327542382734),(1219,10551974489564368805902),(1220,1292583126337929242),(1221,2629947),(1222,15704752156),(1223,309514328670813196232205615135),(1224,725165861937872960),(1225,914316493377454108),(1226,1040456872677785742),(1227,127558852821175),(1228,19647258394216945615552526),(1229,1139513522008596634),(1230,968361891486441614),(1231,10738720922),(1232,8929061902373466046630),(1233,14362493014),(1234,11812552849),(1235,3514721),(1236,2892097),(1237,10469826588),(1238,3121473),(1239,37783211921949166198456352),(1240,3383643),(1241,62871485144761566481203340),(1242,2842939),(1243,3416379),(1244,2580767),(1245,37783211917454912755327005),(1246,8265136760946588352608),(1247,29319845686888028388589600),(1248,16912629884),(1249,1026944424931451089),(1250,127008023118026),(1251,13557612703),(1252,3383607),(1253,15436316700),(1254,36574286084320138514333728),(1255,1950094376806252576),(1256,2629943),(1257,19647073926779507122053142),(1258,136355146301543),(1259,2810167),(1260,1292563883072208918),(1261,3449175),(1262,2810143),(1263,26599578080260235488083990),(1264,123617277192009961460531234),(1265,14630608986),(1266,1292563332980850710),(1267,963870386419884183),(1268,11806208971389213605905),(1269,127005875388566),(1270,9150593984536427307062),(1271,2892119),(1272,123707272953910),(1273,11812552863),(1274,14315123807345938333762),(1275,842261101920067731),(1276,133606032556210),(1277,16309330098),(1278,986407080079573139),(1279,12282151058),(1280,1058448729051627689),(1281,129758144315579),(1282,10671571094),(1283,2580791),(1284,18136064257745605194104854),(1285,1094504467595583658),(1286,986406526632845459),(1287,3416411),(1288,2842967),(1289,1544785255830536218),(1290,1094503917571162290),(1291,12765664863547799822362),(1292,11812520081),(1293,128653464576030),(1294,15704768542),(1295,127005875323022),(1296,8929260079443331440723),(1297,1134992872366907451),(1298,8486340029205837258813),(1299,8929061886975671803965),(1300,9298212941231439749181),(1301,19647110820264355939139598),(1302,8265123215508995563547),(1303,15369650290),(1304,118211795427475),(1305,1917031),(1306,23112693350367569353846510001824134709001082044448),(1307,842274297670213779),(1308,129206173802669),(1309,138554371612844),(1310,1053962173196845198),(1311,3039553),(1312,716158662750707862),(1313,968361341596418201),(1314,136351858475181),(1315,1715907196183052320),(1316,37783211921949166198521888),(1317,309520072027714081350872203293),(1318,3039543),(1319,13288718417),(1320,102816753819802),(1321,19647258443769736931311642),(1322,4612172457219889520669),(1323,2028404384168011861222355525255174),(1324,26296202859679909463449626),(1325,9298275992726473170974),(1326,120407194820672),(1327,13651153631026661179442),(1328,14020088509750865256508),(1329,1008926723725811808),(1330,128655344058510),(1331,32039338462675541940060166),(1332,1116976274834137143),(1333,1445688469694529562),(1334,19647258443769736394440730),(1335,93697617778381612376317990),(1336,3121467),(1337,1008875042450677789),(1338,129207314727054),(1339,9529810983),(1340,129205167063182),(1341,18136064262251954405949466),(1342,711635265403674654),(1343,13651108582383788974135),(1344,9335079442422691348680),(1345,309519768837001462063827255318),(1346,990912328639144083),(1347,12684992654),(1348,11409891470),(1349,11585073225236054728730),(1350,1396207697464320022),(1351,14020088508102268911676),(1352,136349642858551),(1353,8412728725739308417174),(1354,118761685852310),(1355,123709488177302),(1356,1117027410178801816),(1357,1094495120404332698),(1358,127008023068814),(1359,8117414157133615882380),(1360,702630265642000443),(1361,8412710711340798935190),(1362,13960298655),(1363,99517681959056),(1364,1026944424662982860),(1365,981900729727025307),(1366,136351858401432),(1367,1026942225236975816),(1368,1026944424931451080),(1369,13872496542762007986201),(1370,1855551773201891388),(1371,1094477526070542490),(1372,12987016787981636993041),(1373,1094495120471548054),(1374,128106460790951),(1375,1094498968963555482),(1376,129207314809030),(1377,118211594494102),(1378,9298253517067185127626),(1379,75263602025642968384438417),(1380,3579078226246335963158),(1381,120410617782426),(1382,10551929440923711389721),(1383,1094498968359362743),(1384,133056142303399),(1385,828762948898070675),(1386,27808651491856696322809878),(1387,1418651476888338446),(1388,1099011915513651410),(1389,1292566082363932698),(1390,1121520016703504534),(1391,16926990841650492131688462),(1392,11806479192865420607517),(1393,986391685037965471),(1394,109412682498185),(1395,29319698144468883111936022),(1396,1026944424662892697),(1397,134702725243050),(1398,29319698112917294823981078),(1399,29319698112917294823981070),(1400,10551803340134145040406),(1401,9003105606939157643476),(1402,127008023134358),(1403,12765709902292852490266),(1404,1139544310481829994),(1405,1013413832088191132),(1406,29319845736440270149648410),(1407,534850549165912247018506551433),(1408,12987016787981905567776),(1409,1139539913509396685),(1410,139103993348301),(1411,87421443293329),(1412,120410281746574),(1413,9298253512116429856951),(1414,129205166784551),(1415,16926990841650492131721238),(1416,26599578080272879938953242),(1417,1418687215110324256),(1418,1116992773347090489),(1419,13556654151),(1420,127000640020519),(1421,1121529913046114482),(1422,127008090284242),(1423,1589788262728417294),(1424,1562802403186180128),(1425,10551929453568162258970),(1426,2515308503280075497729613917339700),(1427,824256049930616982),(1428,542278793642921171429886263318),(1429,950360688727310483),(1430,537320986753730234229943689230),(1431,1121529913046130869),(1432,129205167063185),(1433,1058469622188753101),(1434,1711502556964552764),(1435,1916992),(1436,9298276039463033012434),(1437,1121529913046163637),(1438,73752592536779443454320793),(1439,1589803657770450970),(1440,11585118263981107462186),(1441,1697892797673570336),(1442,1058469622188777682),(1443,128657893761120),(1444,9335110972568959090888),(1445,1585381974309797920),(1446,1418702609883824188),(1447,127005405561001),(1448,103366643761299),(1449,1094475876803010707),(1450,4612208486017445355549),(1451,299616249518986732073845473305),(1452,10552181672741024563231),(1453,1292583676697788442),(1454,940939013525403965817992208413),(1455,1540340479806816278),(1456,12618482751613226860566),(1457,284744042757759830836367278102),(1458,309521584070549411513952895005),(1459,122407096840658888262115334),(1460,1135036313882042570),(1461,66498447071048940483936400),(1462,118207567044691),(1463,1089992070801309901),(1464,36573216146123571549315086),(1465,12617969311018800898073),(1466,277331515939597768003812868140),(1467,76472675473257231524511897),(1468,13023811161199300812814),(1469,10551929440373620023313),(1470,1013428124329910414),(1471,12765709898993713274909),(1472,3039579),(1473,128104380104841),(1474,29319845722916825340444701),(1475,972895731106177177),(1476,1089990971088363721),(1477,111838699131638170830815282),(1478,1094503917571219669),(1479,8412683683694915084441),(1480,623996742166823858302160109778),(1481,1094504467595583690),(1482,1139544311555875029),(1483,1139544311555596466),(1484,222108463186019),(1485,1445708812874612768),(1486,299610809352780439751368302624),(1487,1819510327235371014),(1488,127008761258150),(1489,76473524203656097062863002),(1490,1135043461982617789),(1491,8929066404872709161106),(1492,29319845686869884500394006),(1493,63475173277808086433841299),(1494,12349530271),(1495,96718677800186443045756969),(1496,106394622148047674540294161),(1497,1026944424931295389),(1498,1094477526137757862),(1499,1441253589946695712),(1500,1026942225773822109),(1501,262473513392650549699564290058),(1502,1121523314097201318),(1503,8929061901822569136274),(1504,1121521666105204940),(1505,136904701657289),(1506,9335061411529963667552),(1507,11806479192865622130720),(1508,990912328638898323),(1509,11806479192865622065184),(1510,8929070911221921120426),(1511,1117015867252408409),(1512,842273746773524627),(1513,1135041812513849533),(1514,1094498968963268755),(1515,960671696029296940649682370594),(1516,1040456872476901575),(1517,8412701700842472407194),(1518,1094478076094898330),(1519,1121529911972421813),(1520,309519770017737215563647942678),(1521,87421711761553),(1522,9298249013467222335702),(1523,1008893188419747873),(1524,127558852821207),(1525,129207314882773),(1526,95119165497486),(1527,8412701696994047139994),(1528,27808651491857247890653210),(1529,127007553306825),(1530,37783396492999085485949016),(1531,931027628072796158036596424736),(1532,64383048328715367900954771),(1533,9150625517433354133702),(1534,123616834470152191827386402),(1536,93696068076206599713513494),(1537,10551929453568162258958),(1538,282280554205729115229634494482),(1539,9530122315),(1540,114910240571529),(1541,297140974714950986839901093940),(1542,1026942225639629000),(1543,13960298511),(1544,517249969341432039186687935647780430217282),(1545,1094493471136735379),(1546,1121529913046376658),(1547,1094495119531794579),(1548,129206576586950),(1549,1094493471136465043),(1550,8634116677871190278348),(1551,29319808829428677921341469),(1552,1094477525197996179),(1553,76171477324280667164786838),(1554,102815948218510),(1555,12987052816778589241376),(1556,9530122311),(1557,1094495670428213395),(1558,1089990971155439762),(1559,127008090284179),(1560,127008022683795),(1561,34760233285634986286137366),(1562,1067478470241165512),(1563,12618090910408166268950),(1564,5903674262249538740366),(1565,12618090910408166268998),(1566,309521584070535900715876286496),(1567,103370832332375810365915223),(1568,1094493471136882835),(1569,133603280773274),(1570,470969905621178990970151087914569603039238),(1571,824246703410593939),(1572,27808651550416138681237526),(1573,133056142319815),(1574,1094495120471548105),(1575,9335079442422691332250),(1576,16926990841650492131713038),(1577,136355079987377),(1578,12765561280206010277917),(1579,14161338519),(1580,940940819941210074808477777952),(1581,87421443301430),(1582,118761685827751),(1583,11806208973589042167833),(1584,15704965174),(1585,15436529718),(1586,15772262545),(1587,129205167079578),(1588,13024040860175338709018),(1589,309514329630138468605683433504),(1590,1094503917571096746),(1591,100065961238582),(1592,1466519),(1593,15975673079436241494042),(1594,711652309847171095),(1595,102816485294234),(1596,128658296979510),(1597,819754099772031030),(1598,13651153631026661310546),(1599,1135011021960085660),(1600,1135011021960126620),(1601,8966135548799832473746),(1602,128657491804319),(1603,1094498968963571890),(1604,73450582456316567458594962),(1605,127005942538390),(1606,1196174),(1607,164714113796514690470278985388312387207174),(1608,11806208973588706598929),(1609,65288783381671362860073107),(1610,968376734960574611),(1611,118208171532312),(1612,127008761372838),(1613,8523422700980582056135),(1614,129207784661162),(1615,111829918476942290041921591),(1616,11437499272096421175334),(1617,15369691238),(1618,127558852731046),(1619,100616656527502),(1620,134706416558269),(1621,13651396827605965365330),(1622,101167352037527),(1623,12349530278),(1624,134156727279763),(1625,981834200615673881),(1626,12617969311018801094687),(1627,1026919683100868776),(1628,1884389),(1629,126458065944776),(1630,842261101920100502),(1631,837756402579406875),(1632,26296202859679909463449614),(1633,986391134678106271),(1634,986376289995923603),(1635,11812552850),(1636,1441938),(1637,103366643810474),(1638,1026919682899542184),(1639,103366643810477),(1640,810742502202261534),(1641,98967590600768),(1642,9298276039463032791218),(1643,842260551761551502),(1644,842258348979519521),(1645,1094503917571063974),(1646,1094503917638443174),(1647,102816753819818),(1648,12416532649),(1649,127008760971335),(1650,76473487157030168680571050),(1651,1058472916629209118),(1652,102266192576654),(1653,1139539913509134509),(1654,139103993348269),(1655,102815948292238),(1656,1135026963334570077),(1657,1013397337601654926),(1658,968361891486474387),(1659,716152614698098721),(1660,118209782210706),(1661,8412683687543608770707),(1662,103366643630231),(1663,101716638113934),(1664,129207784521915),(1665,1135028616763613340),(1666,1099011912359174291),(1667,65289410570967669760229521),(1668,128653464494110),(1669,990912328639144093),(1670,9298140884736309698590),(1671,968389379210002462),(1672,1094503917571219657),(1673,15637749902),(1674,136904701657257),(1675,8634112174271495397518),(1676,9298167934925336166493),(1677,2711851),(1678,129206643695786),(1679,65288783476248604570755208),(1680,29319845686888028321480733),(1681,1121529362753708233),(1682,19948530483311984024567814),(1683,128657693171867),(1684,9298276039463032750258),(1685,129207717552273),(1686,37783211921949165929889821),(1687,120410617364573),(1688,1058471271455735950),(1689,824246703410618515),(1690,1094475325906346131),(1691,515043205641529215043431448602),(1692,702614872478982169),(1693,1117019716348870822),(1694,12802603403636021887036),(1695,122406506544848528683950086),(1696,12349530258),(1697,100615985488014),(1698,114852565094406981922807837),(1699,1135036313881641130),(1700,1026919682631073934),(1701,1116991675178483832),(1702,16710893632),(1703,846818694760842776950768074774),(1704,564566551012904980684949651611),(1705,129205234262192),(1706,981871590655615127),(1707,103366643605651),(1708,1135043461982658745),(1709,13651113095330339184727),(1710,8412728729038313152669),(1711,124806650757288),(1712,1117019716348993704),(1713,1026919682631073959),(1714,1135040155125457008),(1715,8929206002164486258781),(1716,9150404784419448447030),(1717,8043627195683057156252),(1718,12987016787981905428497),(1719,68915671624569631903293594),(1720,1094478076094898346),(1721,1135036313881682090),(1722,968375087236792467),(1723,127005942538418),(1724,120406858768467),(1725,1040418382992457758),(1726,11437499272096421175318),(1727,1022419932166848682),(1728,1139513522210095258),(1729,1053941280395296874),(1730,103366643785875),(1731,1026919682631098536),(1732,828762948898177171),(1733,981870484633411611),(1734,11811512359),(1735,963853886832238615),(1736,1008905284121591904),(1737,711654509138894875),(1738,7896044219949998620695),(1739,963870386016215063),(1740,1008885483583037465),(1741,1089970077414260850),(1742,8966144560948835467414),(1743,10588822941716789379103),(1744,118761685926067),(1745,1139544311555645621),(1746,8375673092610463187110),(1747,11806208974138932191257),(1748,1116954284601581623),(1749,1099011912090706067),(1750,118208976855191),(1751,15033262176),(1752,15705309280),(1753,15503655095),(1754,1765467133854670854),(1755,114910240563337),(1756,8486213926217247629345),(1757,1099011913835569335),(1758,118761685672083),(1759,9150404794861318774800),(1760,9298140877039728304144),(1761,1134992875521056829),(1762,981870488190181403),(1763,846779545021571226),(1764,138554237534395),(1765,123315045737123898500644930),(1766,564566551271195428713596698780),(1767,810742502202146832),(1768,66498483964537087903039633),(1769,702640713217089569),(1770,6973711525362110013470),(1771,74960116241692341310070841),(1772,810742502202245148),(1773,98967590600816),(1774,111829881506892948957519927),(1775,9298212975316300472413),(1776,5111711970866114490478215791067284),(1777,1670871199909281824),(1778,1396207703839670327),(1779,1950075682826665998),(1780,711654509541589025),(1781,702614874425614400),(1782,601707776203323071159241900200),(1783,10551974491763392094230),(1784,73450656238788712510881960),(1785,128658297012282),(1786,83570400698401),(1787,83569393541151),(1788,711652310518341665),(1789,981883686357368922),(1790,711654513232846881),(1791,1134992875521319005),(1792,711652313672720417),(1793,9298140900131283918875),(1794,136354945843415),(1795,124808999657623),(1796,11584825526706189361181),(1797,127008962789574),(1798,127008090284182),(1799,86446239585456102966550550),(1800,1040455770616176806),(1801,129207784521874),(1802,963853890657984601),(1803,702640713217220636),(1804,7896044216647773003834),(1805,7895909108658951888924),(1806,986388934446801043),(1807,87421711753363),(1808,100616790859927),(1809,102815746965650),(1810,1067478468093370536),(1811,9297861642867312123931),(1812,8043618171438351753274),(1813,9298226495469085237418),(1814,8486484144393913065499),(1815,12550856883),(1816,138554170458236),(1817,1089992070801211506),(1818,8264843959342521901081),(1819,11585118260681968443421),(1820,8265082709507742761102),(1821,74961665921321318558793817),(1822,128655343861799),(1823,981871590654828571),(1824,968376736571383955),(1825,7896053243092575387799),(1826,1026923531458666664),(1827,2535581004225145997741678519263246),(1828,1094492919300546707),(1829,74962366942651357987012755),(1830,86871619936289),(1831,6752224489640446550161),(1832,16913465441),(1833,1884306),(1834,55314259921631534482464801),(1835,1135036313882026131),(1836,8929174493463661822102),(1837,284755528844466903997535723542),(1838,8264866511983530410127),(1839,87421510402193),(1840,103366643867802),(1841,102815008776220),(1842,344403975111823337719321432195520941916192),(1843,55616380669045303061651592),(1844,945838393240854617),(1845,5866762754203501469789),(1846,1099011914171326642),(1847,968376736504135827),(1848,56825306493165181198278796),(1849,1058448729051447443)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457481,get4 s2457481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c41e987151695 0x2d2e48a84bd06c2 0x28845ffc27b15f1 0x2d2a510c55107ee) (w 0x6025a5c71b0726 0xfc47889331272 0x226c0878a211696 0x105c51a49398b6a)) (q (w 0xdfc26784fd0096 0x1f9c49c839d0952 0x144c007893f140a 0x25b42da88b910c6) (w 0x2fda49fc8271ce6 0x1c8438c86d5123a 0x17142e0891e946b 0x140a48fca350a3a))) (q (q (w 0x1e9429a8dbd160a 0xb0c16d8e49057a 0x209c49f80cf123e 0x24fe2da88b910c6) (w 0x104c29a8b891691 0x3242318c131462 0x11ac23a891b001e 0x16d472988b9127e)) (q (w 0x246e7288513104e 0x2bf249fcdeb10b5 0x226c44484751442 0xb0c235891e9443) (w 0x13645108e4108c6 0x16d4431889b0f8a 0x3fc72881270236 0x246c729808b0106)))) (q (q (q (w 0x45449c87e6946b 0x226c51084d90f8a 0x22c0418e6901fe 0x212c431891b1ca6) (w 0x394451a85b51112 0x399412988f09097 0x209c1ce894f0e36 0x22c0418e691096)) (q (w 0x16d4431891b1ca6 0x247a425ca351ca2 0x218c4258d750586 0x20c0458e690b6a) (w 0x212e48d8e530112 0x37a40c781830f61 0x246e27e84c89113 0x24e643181830fcd))) (q (q (w 0x24e2510c32d1cc1 0xe3c0794a358b6a 0x34cc3e2438f81ee 0x16d443186eb031e) (w 0x1b82375c84b02de 0x336408d8b498306 0x2d243fd4bf79112 0x212c3758a349693)) (q (w 0x212e0658a048dd7 0x31ca6bac6eb0e3e 0xc4c1248721009a 0x213c3e48b850a32) (w 0x48408a8e6b1cd2 0x219c38f80830116 0x2e163758d7501fe 0x18a3acc3110eb1))))) (q (q (q (q (w 0x39cc4134c738036 0x1cca6bac6eb0e3e 0x35a2a5cacd0a96 0x37a63e489670626) (w 0x1874005802b191d 0x247449989110976 0xc4418786931362 0x35c39087150e32)) (q (w 0x35e16d810f0a32 0xbe425e85d30aa5 0xf4c102839306c2 0xdec1eb824307a2) (w 0x269c1a1851d0492 0x1b5433489b10e56 0x18743ab874d0eaa 0x19fc0494553807e))) (q (q (w 0x147449587210bde 0x197c020801507ca 0x1b8c378866d0cee 0x15b436b869906a2) (w 0x244400585530ade 0x135416d810f1266 0x1d6200ac0d709a6 0x1b2c30e850b18be)) (q (w 0x5434688ff123a 0x4cc06b84d509a6 0x3c72588e11bd2 0x144c3d482db0a96) (w 0x22fc43c881110ce 0x213c44f810f00da 0xff45ff88e0802b 0x2c5a049c55107ee)))) (q (q (q (w 0x12f4227851d0726 0x23fc50789db0e2a 0xfc483868b0d1a 0x43c44680931696) (w 0xd7c6098b8881af 0x2be21a8ca310a06 0x2c1429a827b082a 0x227c00a80d706a2)) (q (w 0x2e143f588d11182 0x209c2a886eb109e 0x32fc58f40159ca2 0x134427e803f0a32) (w 0x541ce84cb06fe 0x35d4413871f1182 0x39443758b850fd6 0x2c14209835081af))) (q (q (w 0x304c3a285351cd2 0x11ac23a890f179e 0x144c38f882701ae 0x35e37588c11ca2) (w 0xd462358463179d 0x2d44720830d176d 0x1c84107888d0daa 0x2bf428c88270126)) (q (w 0x46c093889f12ce 0x22c1a8801501fe 0x35c38f85130106 0x563758e5110ce) (w 0x23dc28c803f163d 0xe744a78a8109a2 0x22c1a88015104e 0x3944289871f0106)))))) (q (q (q (q (q (w 0x1bac5c287eb1182 0x1faa00ac0d701fe 0x63c0c187c91caa 0x219c00a816f1bea) (w 0x9ec5ea40158dd6 0x5600a892c8127 0x176a06bc1210e49 0x388a0dac1b5036e)) (q (w 0x29220dbce73041e 0x26244834351862a 0x142e0468b2a87cb 0x1f9a2a5c1a501ed) (w 0x22c2f345539a12 0x6543b5456d8112 0x60c669456f832e 0x33640c78e628ba7))) (q (q (w 0x19de0c787228bdf 0x374c3dc818d0eed 0x1a660258068831b 0x1bae3f2818310c1) (w 0xbd2378c0cf1b39 0x1b4c361833f1292 0xe745ed8ac08e57 0x91c0fc8e448e8b)) (q (w 0x1346464755848a 0x24ae2ff8e6c8eb3 0xf9c1f584071525 0x2c1624689809293) (w 0x2c7e54b8cfb1525 0x10761ac83b50839 0x350416080c505d9 0x72c0e381b9037a)))) (q (q (q (w 0x2cae7058bfa818b 0x30bc62e81bf1931 0x104c5424b4b86da 0x7963a781e4970b) (w 0x1752523ca470c6d 0x3fc5454b89947e 0x2f5636a897e976f 0x1a9a5fdc3991551)) (q (w 0xecc60e46a798ea 0x364c3df4bff938a 0x166e2cd85a0983b 0x1db22d0c18b0ed5) (w 0x306a617c1870322 0x16843c74c1b819a 0x1e1c0c887a88b43 0x1ece0e487b298eb))) (q (q (w 0x6fc0dc81c71a75 0xc842f58a48991f 0x1ece0df87b299b3 0x18c034822f0079) (w 0x33ee0c88008845f 0x1c7a476cc9b11d9 0x278c44e4c9b8242 0x34262d98dda93c7)) (q (w 0x16826bac31517e1 0x2a4441145a1985e 0x30be71388a49523 0x374e3d385b30f51) (w 0x1db2536c2cb14d9 0x12e26f4c17f02ea 0x24443838deb821e 0x382e2d988bc8e0f))))) (q (q (q (q (w 0x38043d08d990fc1 0x22b40c188649b33 0x388e0c1885a9c03 0x1f7a713c1970f09) (w 0x38043f44e239c46 0x1f7c0ba87be9c03 0x1e640b887d89c83 0x5ec3c741718f72)) (q (w 0x369c05589029c8b 0x389e71388ac9c97 0x15bc3d081910efd 0x394671188948adf) (w 0x1ce272ac31510cd 0x94c3c14739810a 0x1b464db86d09cc3 0x5d47224e658d16))) (q (q (w 0x1f040ba87e09c8b 0x179a735c88910ba 0x39b62318c83010a 0x3d24ecc9d902b5) (w 0x10b273ac0950186 0x64c42e442d8e92 0x25d443341938ade 0x1c8c0c387928e93)) (q (w 0x1e440c387b092eb 0x25d664a89749cef 0x5c60b88e451ced 0x39de3e7817510d9) (w 0x32da4b0c9611099 0xc1c18282730412 0x290e08b8a42996f 0x2ef273cc11b037d)))) (q (q (q (w 0x6ec1814bbd83c6 0x310e621896b0236 0xcfc124830d1995 0x1ec40c5876e9cf7) (w 0x39ee73d83429cfb 0x39fe3e4818f115d 0x3a0645981830fdd 0x3a0e41581830fa9)) (q (w 0x39760b38e5d02d9 0x1cd26f4cde91cf9 0x1b126a2cd4514e2 0x6ea362c2f514e2) (w 0x294a538c2c1019e 0x322c16082c304ba 0x1a4c0ad4a5383ce 0x365c35387d49cfb))) (q (q (w 0x2bcc2fe8dec8d4f 0x37b60bc87769b2f 0x11525f8c10517e1 0x26d462a49dd93ba) (w 0x35ae1078d6a9d0b 0x2282743c3971389 0x24045e34e8989ae 0x1b2c5e54e8b920e)) (q (w 0x3a3e1618db29d1b 0x14c6484e91867e 0x69464940538202 0x3a4e12987889927) (w 0x238274ac10102b9 0x7e43bd4e9784a6 0x3a6e2098af49d33 0x59c74ec1150e25))))))) (q (q (q (q (q (q (w 0x60c3f6818f0f96 0x2fc3894e9f82de 0x1fb43d58e9f1d43 0x1aa74fc183032a) (w 0x21a2751c0f511e6 0x52c0354e9f9d3e 0x3a9e02e81569d4b 0x2282754cdb701e9)) (q (w 0x387c3894eab821e 0x62c3f687cb1d5b 0x21a4757c78902fe 0x5ac04187129d63) (w 0x3ac40b7804902d2 0xda42da88d29d67 0x22c44628bb307a6 0x1f2c290804b1d3e))) (q (q (w 0x21a475987ed02ea 0x238474f88b11d62 0x16cc1cc88da9d63 0xf144628ae911c2) (w 0x3ad67508b069d67 0xe43e581750fda 0x22c44628ae910d2 0x14a45748eb31d3e)) (q (w 0x22c44628eb102de 0x24044bf4eb39d3e 0x20dc05c82cd02c2 0x2144199829b057a) (w 0x8d407f811b0112 0x21a404a8a9f029e 0x20c0a74eb791d2 0xfc38980951d6e)))) (q (q (q (w 0x1f2c1e8823711ce 0x193c43487ed02ea 0xed43268497111e 0x3ac42948ae91d66) (w 0x3a7c45888c502de 0x3a7c45883ef1d6a 0x3a7c1f788b0846f 0x3ace0258066876b)) (q (w 0x1fb40ba87cb0072 0x2ba43898083160e 0x9240b783b50a52 0x3a7c45888c51d62) (w 0x1aa1dac869046e 0x2ba401c814f01de 0x15c67f4eb58a52 0xdc07e829b1b36))) (q (q (w 0x27c0a7815100b6 0x1f2c75a852507e2 0xed403b87ed02ea 0x5bc46282370492) (w 0x3ac44348e9f1162 0x323a02bc8691d5e 0x16d446980471296 0x1e240b788e10c9e)) (q (w 0x1eac0bd87ed0322 0x3a7c458886900ae 0x8de16e8d9a80af 0xf4a1dac69302bd) (w 0x12c123859115a2 0xe045604cff841e 0x24bc4344387870e 0x24be0ad88ff0e2a))))) (q (q (q (q (w 0x216a65ec19d1979 0x20c1854e9f986e 0x28f41ea4eaf84ee 0x3ae631285e49d6f) (w 0x3aee37c8a0f0969 0x11f423b8d4d10d5 0x3af60f385669a9b 0x296275fc0cd0ff5)) (q (w 0x99452c4ec18202 0x3b161fe84bc9d87 0x8ce116823300d5 0x3b1e17482e71b0d) (w 0x208a764c24913e5 0xbda765c799015e 0x2a4210dc2230436 0x99453d4223962a))) (q (q (w 0x2a4604187fa94f7 0x12e2766c2650561 0x43c1f24b819702 0x214419a884287cb) (w 0x22ac2db88ac9d9f 0x1e845168e4a9da3 0x2a1a769c85d1056 0x5ec7254ed5807e)) (q (w 0x39ee1078e7a9c97 0x361a76bc2530681 0x11f45b94ed98416 0xe5468d820696e7) (w 0x85c01883a51a37 0xbe417a8deb097a 0x1d0c3a086690e16 0x160210bc10f0bb6)))) (q (q (q (w 0x82c5f643a589c2 0x3b6e0bd8acc97db 0x374276ec39d099d 0x135c28c4dd18a0a) (w 0x246648c815c9dbf 0x3b865ef808b0395 0x2d3a771c8ff02b9 0x902708c1e31c22)) (q (w 0xe5c5ec4ee583d2 0x2f664ad83d107a6 0x3b9e1af83691581 0x12ea774c08d0501) (w 0x15f425d4eeb89b2 0xc946664eed8c76 0x185464f4eef8652 0x1aec05c8cb51afa))) (q (q (w 0x1c2439f89db0e1a 0x57c3ea470987fa 0x11b423986e29de3 0x3bd66388c669de7) (w 0x11dc28e89ef186d 0x3bae0828eea93df 0x53a5aac5eb16a9 0xf7c4fa43bd877a)) (q (w 0xe046064ef787b6 0x219a1c0c3d107a6 0x3bee4578ef98306 0x1c7a77ec1750e95) (w 0x83c4134eff96a2 0x376a77fc1e71dfe 0x78477f83270656 0x3c0e63388269e03)))))) (q (q (q (q (q (w 0x9ac6ed829b0579 0x209a782c1e11182 0x3b540ae4f078b22 0xb0c57086cb11fe) (w 0x326c3f58175057a 0x3c0447280ff05fa 0x3c1419487c910ce 0x1fac4bd87869dab)) (q (w 0x1f240ba8e7f0316 0x2adc29a8f069e03 0x3c1411a82271daa 0x46c38f4ed583ce) (w 0x3b5676a8efe9e0b 0x904670822d1bb5 0x9dc38f4eff8536 0x376a76aced50582))) (q (q (w 0x1c7a783c2dd05c2 0x12b2784ced50196 0x29c41b0888d08fa 0x1d546708565007e) (w 0x3c243f5817b104e 0x7e410088671402 0xad415b88c11bb6 0x238c78387a91daa)) (q (w 0x39bc0658e429403 0x3c1c76a82b70e3e 0x376a500ca010536 0x280650082df05c6) (w 0xc0a481c903067d 0xad450082091dfe 0x2b3a15aced5056e 0x2ed40f38c570a66)))) (q (q (q (w 0x3abc38f4a01841e 0x39be067871e9c87 0xad441381e71959 0x83c72142b59daa) (w 0x1a215ac2b51daa 0x213a2f6ceb50bda 0x25dc29682051aea 0xda444f879d191a)) (q (w 0x13445d984f30036 0x2746e88ae90a52 0x17b412c82571bb6 0x19341e9839311ca) (w 0x1f241f782990096 0x5ec0ba87870f52 0x17b6460816f02fe 0x347c0878a51109d))) (q (q (w 0x2ecc279801b113e 0x2746e88ae90a52 0x376c0ba85ed0f92 0x267c1f787eb10ce) (w 0x226e2da889a8bdb 0xa7c6588eb1066a 0x347c646800f014a 0x6c1b4836701ea)) (q (w 0x14a42688bb309e6 0x352404e8dd115d2 0xf4c1b082990726 0x18a656c3ef0096) (w 0x35d61d9801b007a 0x390e07b8293011d 0x390c0758c71054d 0xdbc56c8cff054a))))) (q (q (q (q (w 0xf4c1cf81cb1462 0x390442d40eb8096 0x3ae0758062854b 0x110c2228d49007a) (w 0x16c45588aaf06be 0x19341d983811aea 0x32b41f7804b0532 0xff475d4cff8bda)) (q (w 0x23d425a4e439876 0x15c13a808f07ee 0x16cc3e348f59c86 0x4d648a81351d63) (w 0xff4047827500ad 0x72c47a813507ee 0xa9403180ef01da 0x2c241cc83b71a92))) (q (q (w 0x11ac24b8ae9001e 0x17b46568cff0a52 0xd8414c8393133e 0x3b61f7804b07a6) (w 0x3da09acf0110cd 0x31941078ae919be 0x1f1c0ba88648bdb 0x4d42f685b3143a)) (q (w 0x4b46aa8d5100fa 0x72c6a441358256 0x14a247ac16b017e 0x13041cb891595d2) (w 0x114c44087de9613 0xb3441e4cad9876 0x2a2c3048cff90a6 0x1aec3348a1d0442)))) (q (q (q (w 0x179402b8cad0dfe 0x2b4c532808b03b6 0xa5415183250396 0x18c0ab80f1061a) (w 0x2ba400783990072 0xd84235851f092e 0x2c2407f804b07a6 0x2741f7864f0532)) (q (w 0x50c6398bb29aa3 0x35246a885290287 0x3b447a8b09026a 0x3b6025829907de) (w 0x4b46aa807d0bd9 0x349c6a481430256 0xfbc02582990a52 0x50e5888a1c826b))) (q (q (w 0x35240e58ad30442 0xedc031800f01e2 0x11ac24b8ae90732 0xd8414c80ff026a) (w 0x3b41f7804b07a6 0x227408187c6826b 0x50c50e8dc50b66 0x72c5698dd10442)) (q (w 0x3c07880ef1a92 0x2ba41cc83b700c6 0xd8414c846b092e 0x3b41f7804b07a6) (w 0x11140754143826a 0x143c01e8aaf0886 0x3ae1d9804b1aea 0x17b646985b511c1)))))))) (q (q (q (q (q (q (q (w 0xd0c36589c91afa 0x31ce19a885a9613 0x2c246314d5190d2 0x32c47678d510f3a) (w 0xb0c528829f014a 0x347c07a81cb001e 0x27400d836906ce 0x35242d880eb1766)) (q (w 0x50c29484d10766 0xa641c9864d026a 0xfbc02583d306c2 0x92412c825701da) (w 0x13cc6ba8ab081d7 0xfbc1cb8ae90a52 0x3b447a80ea81db 0xa64025825904ae))) (q (q (w 0x21ac0ba87cc81d7 0x1fb402b8c0281db 0x43c4274135906e 0x37dc42e4143913e) (w 0x1d7c13482f28f3b 0x29cc3e04269936e 0x29ce4dc8e3691eb 0x114c584c9d71af9)) (q (w 0x35461cd8bee9a3f 0xfc6bac995111d 0x16cc46d4df7814a 0x29405c8d749c6f) (w 0x6946834d75918a 0x3ad61ce88f69a0f 0x257275dc04d0269 0x3b3e107824303e2)))) (q (q (q (w 0x45e1968117060d 0x3146165817b18a1 0x3a9a76ac11b0299 0x9241224ea780c2) (w 0x2e44ee8c029dff 0x1e760bd879c9e03 0x3c1e72687a10fc2 0x26b61a089ad14c1)) (q (w 0x2162784c3b70079 0x22ba74fc8691d3e 0x370c1a04f0b9c2a 0x34343f04f0d90ce) (w 0x1bae37588a89a1b 0x1642787c36d001d 0x1bec44f4f11841e 0x7cc5288d869e27))) (q (q (w 0x3c5e05784529e2b 0x1344a54f1988ee 0x3c760268d429e37 0xec61ea83b107a5) (w 0x2982539ca7315e1 0xbd4530cdeb0ba2 0x1a2c4db8a0f0ebe 0x3c7e26b8907021e)) (q (w 0x11a2790c04b07a5 0x3c8e1b68415019e 0x32c46d58f150581 0x2f7455b822704f2) (w 0x21926ddcdbb0116 0x357c4fc4f258b66 0x2adc1138f1513f3 0x2ade14d81f304f2))))) (q (q (q (q (w 0x9e42f186411615 0xa7c5438d5e9617 0x6fc6dd82c103e6 0x3c5613c82bd0a82) (w 0x1f7c3d883a50fe1 0x1b2c36688ff02ba 0x5741d2868a9e4f 0x1f643dc885b10da)) (q (w 0x14a2793cf27067e 0xfc793816f1d52 0x19444c0843f1e2a 0x3fc093812100fa) (w 0x2adc32085370652 0x189417682c3061a 0x6fc6dd829f1abe 0xb0415e81f30a82))) (q (q (w 0xa7c6af8d8504f2 0x7cc2a081bf1b76 0x3aa613c82c1057a 0x2c2c5ee856d0371) (w 0x9e416082bd1d52 0x35c46ab81ba9d53 0x2c2c62b8bb49e2b 0x28047574acf959e)) (q (w 0x3aa478a8acf037e 0x21ac55987989403 0x23fc48e86cb067e 0x57c0174b0b8d1a) (w 0xfc5b5816f1616 0x183c1ac87550096 0xb0c15b86250a6e 0xa8c320875b1402)))) (q (q (q (w 0x20c065807b0bd2 0x6fc00780c11b76 0xc3456785411c0e 0x9e475480a51e2a) (w 0xb0455b8bdc856f 0x339213cc279057a 0x3b5c3c44a0183a6 0x2b3e23a8518956f)) (q (w 0x59a585ccd7038d 0x355c0b64bb5833e 0x33962a28e2497bb 0x39aa4fcc9f91b0d) (w 0x379c37f4dbb9236 0x1f640b987769bcf 0x22d20b9cde90f72 0x1e72712c86d0306))) (q (q (w 0xb74569479d81b6 0x393e08a8e4e95a7 0x10726e8c1a91ba1 0x6ac07543bf877e) (w 0x10760b7897481d7 0x14a0d9c1b31775 0x13468b405382ea 0x2eee2258cac92eb)) (q (w 0x32b61f7804907a1 0xf4a68bc6110029 0xb2c3404b5f96be 0x290608c8a408d03) (w 0x3f2754c4751245 0x29f43ea4eaf835a 0x3b5e32688a894fb 0x39278ac37b0c11)))))) (q (q (q (q (q (w 0x30d41e840e58492 0x4143e04c3591ee 0x3ca6056879e9e4f 0x1fba498c9310fd5) (w 0x1e82795c7df122e 0x22aa6fecdfd1c6a 0x1b443664e359272 0x24ca796c3151796)) (q (w 0x5c2499c3151cca 0x20a2732c16f02a2 0x542797c79f0156 0xcb46214de19bc2) (w 0x3abe00e8eae9e63 0x1f5c3f88c6b0fb1 0x7c45934f338fbe 0x2c9e740886a83e3))) (q (q (w 0x2082740ca7d0fdd 0x36a44334cff99fe 0x10fc3074da9906a 0x3cde1668bc69e6b) (w 0x1dba79cc3151c95 0x3cee3ec87eb04a6 0x30c7334f339e66 0x3cf62818e749ccf)) (q (w 0x215279fc0c3011d 0x3d0651187b70642 0x340247cc31511f1 0x33942cb4f438732) (w 0x3b7459b4ce58b1e 0x26143fd4f4594ba 0xbe27a2cf45009a 0xff413284bd136a)))) (q (q (q (w 0x3d262da88669e8f 0x11527a5cf1b0ff5 0x390a4ebc2b113ae 0xf441e9839306c2) (w 0x3d362da88d69c87 0x22c7294f4f91ca 0xc5413288e89ea3 0x267a7a9c2f705f2)) (q (w 0x23a2074ca0501d2 0x62c3bf4d679ace 0x6360c687c110ba 0x20f27aac49d08c5) (w 0x6fc2f34f579e82 0x118c2648c710106 0x95c4ab4f598822 0x22c04485f89eb7))) (q (q (w 0x172410f86589ebb 0xd0419f81ed0c76 0xb410a81b29ebf 0x6ca016c2f505e6) (w 0x872001c6af0006 0x964668421d86ee 0x19347834cd184ae 0xbec67080f29ec3)) (q (w 0x1a6217dc08500fe 0x355c4ac80f511e6 0x332419687e5012a 0x193400c8cd11cd6) (w 0x154a34cc16f1ec2 0x319c50d455383c6 0x73419c82fb0236 0xbee6688cc90032))))) (q (q (q (q (w 0x1fac17d8d531439 0xbee34c8cd102de 0xc946688b310aa5 0xc946688a191baa) (w 0x46c370455382e2 0x154c34cca1d0d3e 0x3c24033455382e2 0xfbc14c804b184a)) (q (w 0x28660b78e6b12b3 0xbee2a981cf05f5 0x1f9473580eb1431 0x375434c45538aa6) (w 0x3b5217dc55305f6 0xc6c2b94699812a 0x3c8c29985e68ae7 0x1fb250cc27b082a))) (q (q (w 0x26d4545402f805e 0x2cc61328d449437 0x39822a9c5531bd1 0x26ac5124cc98b6a) (w 0x5d443049ab8626 0x2b32512c7e50f86 0xa7407a4acd9202 0x5d41a1429d81f6)) (q (w 0x40c6c987b69a8b 0x141c3e184fe9cc3 0x362c730884289ff 0x2d6e5ad815a8a0f) (w 0x1dca659ccb30f3d 0x1df26c5c82302fe 0x1082730c85b02fe 0x27c07a8449010e)))) (q (q (q (w 0x3d862da87c48893 0x3d8e3f581750f91 0x14627b2c2db0f71 0xd0419f851b043a) (w 0x23fc34186cb0e2a 0x31527b3c3130d16 0x3da61fe8c371422 0x15b27b2cf650f1d)) (q (w 0x12442314f6b8a62 0x128c6d04f6d880e 0x1e62251c4071026 0x36863c787a1031e) (w 0x1f827b7c1870f81 0xd7a7b8c82b14b2 0x20f25f5cbeb070e 0xabc586c03f161a))) (q (q (w 0x1a4c35d89871222 0x14742e0861c9ee7 0x88c7b987210eae 0x219c3cc886b1046) (w 0x144c3ce886b090e 0x17063cc88230156 0x261c1578d7d1619 0x2c3605586930d76)) (q (w 0x1d440aa804b0eed 0x1c8428e83d710ce 0x121c2e0885b161a 0x1e74111882310d6) (w 0xbda2e0c7990a26 0x25ac6334b0d969a 0x105c7b58edc969b 0x3d267a488630ff6))))))) (q (q (q (q (q (q (w 0x2e0a7b9c4f302e1 0x5fc3f54b838406 0x1f527bac8670f0e 0x1c246f54d8b9b16) (w 0x17ac64f4deb87fa 0x15743138b2a9eef 0x2e34688835e9ef3 0x10345dc8bc8971b)) (q (w 0x3dee08784bc9a23 0x22127bec43501e9 0x14e444b88c31ab6 0x11d422748858a7e) (w 0x1e2c48b878c9ab7 0x39843ef49178efa 0x1fb449788b09cc3 0x3dfe16d891e925f))) (q (q (w 0x176030805d0299 0x1fac0a18edb0f51 0x3e0e32688e49f03 0x3e165e389011221) (w 0x185e42e86170eed 0x3b727bec43b1ef9 0x5ca7c3c0870106 0x209a7c4ce6b07de)) (q (w 0xb045688b6917fe 0x10dc217841f011a 0x3245588463155e 0x3e243268a250a52) (w 0x39ac0b78171092e 0x107c60989fe883f 0x39ac0b884970192 0x39ac064842f06ce)))) (q (q (q (w 0x12c117441f82e2 0x5c40b783530036 0x12c4b7422f82e6 0x2abe735817313ff) (w 0x9dc52f85071701 0xff44f58b8184ba 0x3c21b896500ae 0x3b4268864d1cee)) (q (w 0x14a455882a50c9e 0xdbc512816f1cd6 0x259620f822f155e 0xecc1e8804b02e5) (w 0x5bc294896506be 0x25965128e6b045e 0xf0403580f10579 0x5bc13d896515d2))) (q (q (w 0x5cc07580c107de 0x2abe51281711cd6 0x2e040478a370259 0x1ac1fe80ef01e2) (w 0xf0420c80ed054a 0x2ba424f84a51562 0x3c0b78965045e 0x3ac06083ef083e)) (q (w 0x2894735864d1cee 0x15c268817302e2 0x32ac15e412d955e 0x7bc37c82c30e7a) (w 0x2dbc15283fd1876 0x1b620f7c00f00ae 0xdbc0f7827b12c6 0x5c432680c106c2))))) (q (q (q (q (w 0x129407689ff1cd6 0x8bc096846b15d2 0x3043268e7712ca 0xfbc20f8a2502e2) (w 0x1c8a096c1731cd6 0x4b40f7c7fb02ea 0x1f1c56c87c4825b 0x110c21b85b30b6a)) (q (w 0x37ac4ac87b6845f 0x2f946258ac086df 0x1f1c1b78e411562 0x15c32780ed0b66) (w 0xfbc268844b02de 0x1f0c6f4864d01d6 0x39ac09687b51c8a 0x2914051436f8f62))) (q (q (w 0x6c035803d03a6 0x147c55884ed09de 0x193c3e180eb07de 0x2ba41cb84a88147) (w 0xfbc05185290e46 0xedc75940a38f86 0x3ac1f78ae90532 0xecc14c43c18f86)) (q (w 0x14a4681822f06be 0xfbc0b780a30782 0x39143e18de90c9a 0x28e3d88e6b025a) (w 0x28c1b783c10a51 0x37a47228e6b07de 0x1ed2051c7b102de 0x2b1c05c8dd915a6)))) (q (q (q (w 0x1f3458380990f62 0x11ac23a8e1b014a 0xd7c3de8e43066a 0xe4c1b0836906da) (w 0xf4c39187bf0e6e 0x31945f6815507a2 0x16d43e387c50096 0x2663e087c30b66)) (q (w 0x8be724862b1825 0xc347a08249199d 0x264a19ac33f0686 0x79c3e2436f8b66) (w 0x1f2415d83c18b6a 0x31c41e082be8577 0x12a215dc7c90576 0x12c420fc4d11326))) (q (q (w 0x1d7c18a8c59093f 0x2f2c36989a70d9a 0x1f243e787b90b66 0x2566325864f0f82) (w 0x141c7968a8b0f95 0x23f439189590f7e 0x193c3e08bcb0d96 0xc5417782bb0f6a)) (q (w 0x5643dc864b0f9e 0x23f42df8ab492b3 0x1c5c58049639516 0x141c4b187cb0da2) (w 0x193c3e087bf0e6e 0xbbc15d87b50f92 0x1ee432587cf062a 0x127455d450782b2)))))) (q (q (q (q (q (w 0x17145d449638186 0x25942d9849e92cb 0x1e3c4b187bd0172 0x1f2432787c11c96) (w 0x1f3c18a82bb0f6a 0x127e28387b90c96 0x127c07f836f099d 0x141c25887c9082e)) (q (w 0xc5402585a6893f 0x9943dc864b0f9e 0x169e15d87b50f96 0x1e3c007849d13f9) (w 0x169c05280ab0172 0x92415d87b5093e 0x1ee43e482530eda 0x127e4ac87230a0e))) (q (q (w 0xbdc283c0ff14dd 0xcfc36589c911fa 0x252c0cf878f0596 0x90c0ed82050e46) (w 0x94c3b68047048a 0xaec3da87c90492 0x1ee432587cf062a 0x1a6a2d3c49f0f62)) (q (w 0x90c0ed82050a0e 0x272415d87b5048a 0x192c3e78bcb0d96 0x9d458d45078f72) (w 0x1f1c3e287cb0a62 0x37642d985b50132 0x141c12b825900c2 0x252c0cf878f0596)))) (q (q (q (w 0x192c3e4864f008e 0x67e15d87b50f72 0x3746b6841f0f7d 0x1f040cf876d0b66) (w 0x1b4c4d387c90c9e 0x1ee432587cf1796 0x127c3d885a70e46 0x1c8c024894a833f)) (q (w 0x5bc735841f831a 0x67e327819f093f 0x5bc0ca89f71b41 0xcfc68c8b9a8a0f) (w 0xc3470d80870b4f 0x192c6e38c9502ce 0x1f043dc85071cc6 0xc342d349598c9e))) (q (q (w 0x386c72e8d57010e 0x1f042838e630c96 0xaec3da878f0596 0x39722d3c64f0f72) (w 0x193c73185a7019a 0x169c0268cd68b4f 0x1f1a2d3c19f0f6e 0xd042d9830d0d3e)) (q (w 0x1db412987210daa 0x386a3b6c7b90f92 0x2e14043808101ee 0x13446788d1908d6) (w 0x385c3b6851b0a3a 0x39ac3e0864b035a 0x31fc34f476d8c9e 0x2596758896398ce))))) (q (q (q (q (w 0x192c3e4804b19de 0x169c0cf87b70eda 0x25742ad8d468edb 0x12c4bb8c2507a6) (w 0x1f0432583d71c2e 0x3a4fec20f0c9e 0x16d405c87c515ea 0x3ac24ffc7b51752)) (q (w 0x193c3e089ff13fa 0x22c39b82bb0f92 0x1db407f81270106 0x193c2d387b11cd6) (w 0x1c8c0cf87b70c96 0x269c213851a833f 0x1f0432583350da6 0x67c16187b90c9e))) (q (q (w 0x141c67b8c248577 0x193c3e082bb031a 0x6bc4ac42bb8f72 0x7cc3aa80470e46) (w 0x193c3e18dd905d2 0x3ac2174c19f0586 0x169e66f8427841e 0x67c3e482bb05d2)) (q (w 0x67c2d387c88577 0x1d7c54787c68b4f 0x3614366830d1472 0x192c3e787c9066a) (w 0x39ac0cf82c30f72 0xaee391864f0576 0xaec19c842716a1 0x1f2432585a70e46)))) (q (q (q (w 0x1d7c4d38c588577 0xcfc213c6cd0da6 0x1f3c3e4864f0f82 0x1ee47a0819f0586) (w 0x193c24f864b0576 0x33c425487228577 0x193c3e082bb09a2 0x2c8457b42bb8c96)) (q (w 0x1c8c09387bf0e6e 0x192c3e7864f0f82 0x1f2a2d3c2bb0726 0x22404585e50132) (w 0x189432587c90c9e 0xf5c70b8723033e 0x26632787c10b4e 0x33bc365803f1dc5))) (q (q (w 0x192c3e48965066a 0x67c04c82c30f72 0x2bdc1b740998f62 0x193c3e086cb1362) (w 0xe4c32587cf0f92 0xcd4174436f8576 0xb0c3dc864b06de 0x2942174c099033e)) (q (w 0x67c04c82e91cc6 0x39ac28387228133 0xba63dc864f0f82 0x192c3ad80851409) (w 0xba404c80ff14a2 0x1c8a19ac723033e 0x2944325875b04ee 0x67c174809901fe))))))))) (q (q (q (q (q (q (q (q (w 0x3c6de872286df 0xb0c36589c9121a 0x192c3ad825d0c56 0xba404c80ff14a2) (w 0x1ed419a87b1033e 0x354c758409986de 0xd0c19f8249061a 0x1ee43e482e90132)) (q (w 0x316204cc19f0586 0x269c2d9899309ae 0xcfc36686d30ebe 0x1f3c3e4864f0f82) (w 0x3d0415d819f0586 0x127c04c864b0f72 0x73c55340998c9e 0xd8401f8f00833f))) (q (q (w 0x132431f8b388577 0x15b420b8abf0bc2 0xb0c28588ce85d3 0x5bc0b38e6a866b) (w 0xcd604c833486df 0x1ee40b781670145 0x6844b887b0893f 0x11ac36580f711fe)) (q (w 0x1e3c24f89cd178e 0xc1423787b71e82 0x1b645d287c90f6a 0x1f3432687cf19aa) (w 0xfdc17487bf0ada 0x1ef42078081010e 0x178c2f48099082a 0x141e3dc8335011a)))) (q (q (q (w 0x11d4285c91f0f91 0x1f3428387c106de 0x10543de80870ada 0xcd63dc83350132) (w 0x17843e485b30065 0x233c52c436f866a 0x1ed404c87b9093e 0x15b450287b11b26)) (q (w 0x1edc13d808504ba 0x1ef417487bf04fa 0x2641b7860f0946 0xcd42f382750bc2) (w 0x34ea19ac7230f92 0x15e21b7c55f0402 0x3ac2101c3910406 0x300a19ac3350a62))) (q (q (w 0x1a4c35d83431e2a 0xcd47b043918daa 0x13442548736866b 0xcd619a87c8893f) (w 0x1f242da8b4b0f89 0x11d42d3c00f0a0f 0x178623580990f9a 0x1b34367830d1285)) (q (w 0x18ae1078e7b16a2 0x1b2c226876914bd 0x1edc5e382651506 0x233c2d987c70c56) (w 0x1f243ff87b90f6a 0x1ef419a87cb0f9e 0x17843e0864d0a0e 0x18fe04c87cd08d6))))) (q (q (q (q (w 0x294c76e8a051839 0x1edc7a08e590112 0x1f1c3e28bd10582 0xcd42d985b50782) (w 0x1f243dc863f0182 0x141c3de847d0f1e 0x11ac2f087c10c9a 0xf0639180990f9a)) (q (w 0x1f240518f1b0e45 0x11ac2d383c102de 0x294407b43c18f72 0x141e04580810eb6) (w 0x141c04780970eb5 0xcf42e38636812f 0x169e0658722867b 0x27ac4e545c7940a))) (q (q (w 0x169c39185c70112 0x1f3c7a08c3c8b4f 0x5ac024818c8b8f 0x5bc20f45e182de) (w 0xf043e687c10a16 0x1ee404c85a7119e 0x30f43158f40883f 0x134391894b02de)) (q (w 0x1ffc3e485b30f8e 0x233c20f864d0f9e 0x1f3419a87cb0b4e 0x107e3dc83c10132) (w 0x247c3e0864d0b8d 0x2643e683350f96 0x18ac391450b8782 0x1f3c3ff85b30f8e)))) (q (q (q (w 0xcd448f87c10c9a 0x142c1e080990f9a 0x272a19ac7b90f92 0x233c39180c11916) (w 0x1f3419a82c31eca 0x25ba19ac7b90132 0x272c051804b1e1e 0xcd473581730f92)) (q (w 0x3b9a19ac7b9083e 0x17541fb8b4507d6 0x17342d18be50a56 0x107e71585908783) (w 0x142e2df85c50e39 0x2b622d1c9a9178d 0x94c43245a78c46 0xec41af45c78f0a))) (q (q (w 0x18fe05589108c57 0x18ae1b68ca30c55 0x1b5436ccbc710cd 0x68c03b471d8586) (w 0x1db638584b48eab 0x238a3c7c5b311b9 0x79c46a47bd8b66 0x84a3ffc5b70482)) (q (w 0x250e0af815b0086 0x25660d48e9310d1 0x20da354c20f0d51 0x48438949659aea) (w 0x272e02880e29327 0x22c24fec39d1c65 0x52407e49ff8c9e 0x121c7bf8868946f)))))) (q (q (q (q (q (w 0x3964734891e94bf 0x36cc0608bd10586 0x15c0f388690e26 0x16d4469864b11ce) (w 0x2d2c4474a6f91c2 0x2a9e2358475151f 0x2a9c43482cd123d 0x297c3d58a6f106e)) (q (w 0x234c32588e700ae 0x22c252fc8e10b6a 0x2382537ca5f0c9a 0x23a2557c8db0b66) (w 0xd044344ab59d12 0x1c4c63886da957f 0xb4415746db955e 0x2c6e57a888e9603))) (q (q (w 0x1b0c3338d7515e1 0x8140f382f7106e 0xc6c0b78243048a 0x214447485ed0202) (w 0x2bc2590c7ed0f96 0x81447f8a1f12ca 0xc6c1a0869b0d96 0x17b443482490202)) (q (w 0x1fb4474816f1642 0x1cc24b2c8510f96 0x15fc10385a50d56 0x18ec10c8023006a) (w 0x3a5c3c44207827a 0x1b2c43483410096 0x259401f8e9511fe 0x1f2c18d816f0fda)))) (q (q (q (w 0x81a355c8e910a2 0x2afa103c6830ebe 0x41425d870d0daa 0xe4c0aa88a11ace) (w 0x13418d816f07a2 0x1f2c2d988db0492 0x34c4450473191d2 0x231407f810512cb)) (q (w 0x8c01a8d1a9643 0x4f417b84bb0432 0xd634189b7141e 0x8660b786cd157d) (w 0x8146988951048d 0x26dc01a82f71142 0x2c840b788c50432 0x1c4a4a8c04d11b6))) (q (q (w 0x13446b3894f130a 0x1cc4030878912a2 0xc6c12485b311b6 0x1cc602688e90f96) (w 0x25462d98b2111b5 0x21a43c482530d36 0x2afe026816f0346 0xbdc28589b70431)) (q (w 0x22c4273895102de 0x1cc41218205157e 0x1f2c18d804d11c2 0x86635588e910a2) (w 0xa9a355c47d1e2d 0x83c57542a785ce 0x1340ae87ec8e63 0x2ba41114951807e))))) (q (q (q (q (w 0x1344748864f0a52 0x18ec46983ef18ca 0x16fc2da88db0f12 0xcfc46285b304a6) (w 0x295a55fc8e110d2 0x92c0058041014e 0x1e240ae815b18be 0x69c0d487ed0f56)) (q (w 0x21ec40a8219033a 0x7b455f82ef1186 0x199c365875d067e 0xc5417b86c311fa) (w 0x205631888690d36 0x134426b89fd1141 0x25446ba815a93fb 0x16cc4fe88da94af))) (q (q (w 0x1a6c18a88e10a16 0x1a6e40a88b110d2 0x36ca46dc09d054d 0x29bc4744abf85ba) (w 0xb9415e4b398d36 0x8de1708236968b 0x319c5a782951b35 0x8dc6454b81841e)) (q (w 0x2b405c87ab106e 0x20544284237814a 0x287a40ac205041e 0x8dc01f88370416) (w 0x5644978aef0172 0xa4c4f54b859162 0x2ffe1968d529737 0x121c60ec64b11cd)))) (q (q (q (w 0x2f1c42844878f56 0x312e16680571cf6 0xf5c1f08f210f11 0x2f460f38bd098b3) (w 0xf4a63fc1e71a2d 0x3aea55ec245157a 0x2b442cb4cab807e 0x289c1a04ccf938e)) (q (w 0x3bac38686d510d2 0x333c1c9839d1142 0x92402b804d048e 0x4ce557813305de) (w 0x1c165e5870515ed 0x23844738b15123d 0x17b42438a1f0c96 0x13402b870511d2))) (q (q (w 0xe4c1ce88a110d2 0x9240268247199e 0x4cc3e58ead155e 0x4ce02b8b39040a) (w 0x121e36d89931409 0x1b4c4d38ab911c1 0x1e2443482cb0686 0x13459087cb17c6)) (q (w 0x4cc07f824900ae 0x25a4557848710a2 0x33441b87ab111e 0x281428980cb017e) (w 0x121c428813301fe 0x14428e41338e26 0x1ae433e89a701c6 0xb2c44782af12d2))))))) (q (q (q (q (q (q (w 0x1c4c41b80cd13a6 0x144c02b80a51e3a 0x13412281db0f56 0x2f8c3c488690266) (w 0x2ce2028ce9d140a 0x214402887cb1642 0x27cc1028057041e 0x1465578133009a)) (q (w 0x1340b58a6f0431 0x14475084871d5a 0x38e1c886fe80a3 0x29e4428810f12c9) (w 0x23145918135007e 0x2abc02887ed00ae 0x4d65478133906e 0x83c5c08a010ca1))) (q (q (w 0x121e55785131aa6 0x43c3e58d511141 0x127424388510202 0x261c3d585030936) (w 0x1fb402b88c502ba 0x223c41b8aaf00a2 0x295a099c1350266 0x15c4628d311d56)) (q (w 0x4cc01f8a7910a2 0x20dc55780510fda 0x1a6c52f88e88267 0x15c1218205026b) (w 0x2a9c60e88e8890f 0x12c3c48ab901ba 0x1fb402b810f090e 0x1e22243c8e100a2)))) (q (q (q (w 0xe7402584cb0756 0xeae02b88c51a62 0xc340258ab710d1 0x121c4288d5314f2) (w 0x15c47083ab1142 0x23fc38a86cb155e 0x396458d41338266 0x94c51580a5046e)) (q (w 0x82c470804b0f12 0x904161803f041e 0x79c6d98869048a 0x1443f680570266) (w 0x2ad2099c5ed155e 0x1344473894f0c96 0x15c55c8d6d154e 0x81409a88508757))) (q (q (w 0x1e24025824314f2 0x1c5404588e10756 0x27ac41b8a5711fe 0x15c38980830112) (w 0x1fb42f6813301fe 0x37da099caaf00a2 0x2314577892f170a 0x1443f6851300ae)) (q (w 0x4d647085b511a6 0x223c12b823713bd 0xf841b0836d0f12 0x1fb402b813518b2) (w 0x16d4469813300a2 0x8dc73e413591c2 0x1e24447876704ae 0xf8428a8b4b1822))))) (q (q (q (q (w 0x21ec2de83d907ba 0x1443f680571186 0x192c474846b0266 0x234c09a8aa711ce) (w 0x2ea21d5c8e10b6a 0x1443f6805713fa 0x2a9c473864b11d2 0x23842da88d3026a)) (q (w 0xb946d943ab8756 0x223c4b480b9106e 0x239c1d580a51c1a 0x234c09a846b154e) (w 0x1fb428988e10b6a 0xe74380413580a2 0x214408788a10757 0x1443f6822d0d3e))) (q (q (w 0xf7609a80ff0266 0x8f42b2862718a5 0x223c4ca8e0d06da 0x23142da88d3046e) (w 0xf7409980510fda 0x21a211bc8e1014a 0xa546cd8ecf12f2 0x83c34f830b061a)) (q (w 0x92402887ed00ae 0xf7409a80ff0266 0x16c42ca4237846e 0x132c11d84fb09fa) (w 0x1f2c450839d1a62 0x8dc4288101021e 0x1443f688c507ba 0x14609a80ff0266)))) (q (q (q (w 0x1c542298c290a39 0x4ce34688ff13b6 0x269c2718ef70a39 0x2f2c18a86d3120a) (w 0x1460288aae826b 0x2aa411bc3e71831 0x22c4462836d1696 0x238471b888f00a2)) (q (w 0x43c47f8b7a847b 0x1e243d587ed0d96 0x6a40d3819d1796 0x22c402b821912b2) (w 0x866474885100a2 0x91a1eec05113fd 0x34c456880ff102a 0x22c402b88c514ea))) (q (q (w 0x3e1c72c448780a2 0x3fc38981e7099e 0x23fc24389511956 0x1e241298bcb0d96) (w 0x22c41ce8d2b17ca 0x214411e844b00a2 0x238402b886911d2 0x43c4cf87ec890f)) (q (w 0x254412344e381fe 0x79c74886cb11fe 0x37940b5456580ae 0x25c44a887ed048e) (w 0xb3436588ff1392 0x20542b288371896 0x121c450821909c6 0x15c4748869062a)))))) (q (q (q (q (q (w 0x214411e80511162 0x193447083dd11ce 0x1fb202bc0511162 0x76c12d860912f6) (w 0x29e44ae8ecf150e 0x1b2c47f89c91956 0x193c4738c4b059a 0x8f402888b1106e)) (q (w 0x29bc43488e90db6 0x8b46bf405180ae 0x79c6d28c8a8433 0x372410786db00a2) (w 0x3724354805714de 0x17b4557805714de 0x35dc10c830280a3 0x319a02bc1e70482))) (q (q (w 0x86671789eb1522 0x14442d83fd07c9 0x1ddc50581791f0e 0x1c0412b82310726) (w 0x379a118c7d9007e 0x8f642d8e9f021e 0x21ac2f2847d1dba 0x8c466982df053e)) (q (w 0x3043ec88590f32 0x1fec0658087019e 0x904670803f1522 0x86441e81e7143e) (w 0x32e4f580a51aee 0x8c64f58f870ff5 0x8f21eecd4d10b1 0x20f411883dd142a)))) (q (q (q (w 0x79c53880a50432 0x1e6471087d9010e 0x27ac06587fb0182 0x39944884231807e) (w 0x1bfc5ab869309a2 0x1f6442d8e9f021e 0x14442c879908fa 0x17d44358ad91a62)) (q (w 0x7e46c382df053e 0x30403d8231048a 0x1fec71080870106 0x2184065820b14e2) (w 0x29410c883d03ce 0x1e72065cd7713d6 0x216c25684cd1ee6 0x24ec619803f06c2))) (q (q (w 0x3384295858d048a 0xbb43a781f10402 0x22404680851342 0x97410c81e704da) (w 0x56406d80510196 0x184442c87fb015a 0x31c430f80c483e3 0x32c30881f10fb2)) (q (w 0x1f64056823c818b 0x33a401f804d1dba 0x2344d082e319a6 0x20f40f3826d0112) (w 0x21ac10c88590196 0x21646a687fb018a 0x7c61fe8216818b 0x13476e87d910b6))))) (q (q (q (q (w 0xb941b78a1f0a56 0x22404689a1044a 0x15ec0f3886104da 0x144065825d107a) (w 0xa0a118c2191d32 0x21640658231157e 0x8c610c80c50f32 0x90414982e11db1)) (q (w 0x3143cc82311b66 0x31606581e710c2 0x33746d9820104dd 0x2bd2118c0cb03ce) (w 0x3146d987391cb2 0x79c10c80cb0462 0x189454c40c5966e 0x3142ee40cb8bca))) (q (q (w 0x1e942da87a88433 0xfac6e98399138a 0x8c624687a31552 0x1e9211ec25d1aed) (w 0x1ea411885b51696 0x5ac041879284df 0x14203bc077008e 0x13544fa428399b6)) (q (w 0x1dc6fc42ed89a6 0x1de0b7856f0f42 0xfa41d880391365 0x121e643805087bb) (w 0x142256c0770f31 0x30dc3cf44cd8da2 0x1e2c5d888b289c7 0x1ea405788348acb)))) (q (q (q (w 0x1e7c23e88a28adf 0x17b6229845507fa 0x22bc2b789671e25 0x1a6e055826e8c3f) (w 0x2b72354c4f10991 0x179c02846d187ee 0x17e62fc80508bcf 0x235234dc69b1b1d)) (q (w 0xc9c66646db93aa 0x9244758a39169e 0x3b141a08b7f0726 0x2d44028830d07fa) (w 0x2372389c8c9142a 0x21ac38987398f7a 0x1a2c47f8a0f0d96 0x27ac44888391646))) (q (q (w 0x3b447d88d51862 0x49c3f787cd1146 0x20c04481210236 0x1fba389c0ff0116) (w 0x1d3e07f815b01ae 0xfc026815f0fdd 0x23fc3a7830a8f13 0x352c1a082950d96)) (q (w 0xc341218a870492 0x974185479390d6 0x92412081db0562 0x1a3438989990cc6) (w 0x1343c487250fde 0xc3441c8793007e 0x1ffc46e479390d6 0x1c4c4cc8e730492)))))))) (q (q (q (q (q (q (q (w 0xfc02687250fde 0x23fc3a78c668f3b 0xd042db86cb11ba 0x2a1c12488d504d6) (w 0x1e4c3ce8243143e 0xc1c464830d10d6 0x9ac389872484d7 0x26641868b5084d7)) (q (w 0x21ac0bf8249007e 0x1343f787250482 0x1d3e544804b0f16 0x2e40468af51121) (w 0x24b464588390616 0x1fbc670874f014a 0x2a243928713009a 0x140c7a189d48e9f))) (q (q (w 0x2ac44887ad01f2 0x1e4e03f88c90172 0x5bc0bc80f30f59 0xac435c86670f12) (w 0x974638807f0f26 0x1343f78ce10616 0x7d40ed804b0f16 0x30840f1853511aa)) (q (w 0x20e454487250e26 0x22423a7c74f03c2 0x3b457a826b0172 0x8b419487ef1dca) (w 0x2346a58839140a 0xc2c63b827718e2 0x1c943a7871316a2 0xc1c1958d4a81db)))) (q (q (q (w 0x83c076426b98ee 0x1d3e61080508e27 0x204c4aa86411749 0x1e2613e856d0bc6) (w 0x19c12182291e11 0x12c14c83ef01d6 0x5c40b78a2502e6 0x193c73542299cd6)) (q (w 0x15e410080fc8f27 0x1d7c77642018406 0x34246c1479d941e 0x1fec0cb80088f47) (w 0x9642e98cd08f57 0x5fc43145d384ae 0x25fc3eb47bd8f06 0x219a3e5c7d90fe2))) (q (q (w 0x5ec3b547ed9f02 0x5fc3c8476b8ede 0x1d823b5c76b0322 0xc5417a47618206) (w 0xc946af4791821e 0x2e443018ad88fff 0x994162802c8c07 0x281c17c402d83da)) (q (w 0x10462088050902b 0x142139c27300a1 0x17f4028427584ea 0x180630080508bfb) (w 0x1422f1c5e300a1 0x14c402845e58bca 0x18362e6860c8a63 0x14ba41bc96b00a1))))) (q (q (q (q (w 0x1734140452f8b9a 0x17fe2ff80508503 0x142019c03300a1 0x102c0284407880e) (w 0x103e20780508817 0x108220cc5cd0831 0x105c02844218b9a 0x105620a8050882f)) (q (w 0x142305c5cd0c15 0x9f402845fb8bf6 0x9ee13d805084fb 0x14d2428ca9b00a1) (w 0x2be402845358b9a 0x21a65c8805090b3 0x14243dcb9500a1 0x2d4c028488f924e))) (q (q (w 0x204e40980509123 0x142450cb9300a1 0x304c02848b195e6 0x231660b80509187) (w 0x142469cba300a1 0x313402848d59882 0x239e2e68d2291c3 0x142474c5cd17c9)) (q (w 0x322402848fb9856 0x24be2e68bbe924f 0x14249dcac500a1 0x17345e949519676) (w 0x25962e68ca892b3 0x1424aac95500a1 0x335402849699a0a 0x261e694805092d7)))) (q (q (q (w 0x1424c9c5cd1ac9 0x2e5c02849a19ae2 0xe362e6838c9367 0x1424eacdab00a1) (w 0x320c02849fd97be 0xe0e1c1805093ff 0x142503cd9d00a1 0x32c40284a0b9b46)) (q (w 0x289e5978050944b 0x14220dc41b00a1 0x31b402845818b02 0x2f605e805094af) (w 0x1424afc95f00a1 0x17345e6426184c2 0x29be56c805094bf 0x1423bdc5cd0ef5))) (q (q (w 0x24ac02840938126 0xefe2e683be9257 0x3962538ce4900a1 0x25240284a8f8b9a) (w 0x1bc637880509293 0x1420f2c5cd03c9 0x310c028456d8ada 0x2a6673680509523)) (q (w 0x142262c4c500a1 0x23b40284a9b996e 0x2a9e60d805091db 0x142557c5cd1d31) (w 0x3ae40284ab59be2 0x2afe6cb8050956f 0x142562cee100a1 0x17345b74ad199ba)))))) (q (q (q (q (q (w 0xade15b805095b3 0x1421d2c3a500a1 0x9e402849f993f2 0x2b762e68ba684f3) (w 0x142579c5cd1859 0x3c8c02849fb93f6 0x28062e68a0095f3 0x14258dcc1500a1)) (q (w 0x3cc40284b219eba 0x2ce67ac8050965f 0x14259dc5cd1ea5 0x24cc0284a199432) (w 0x11262e684489267 0x1425a9cf6b00a1 0x3d240284b57971a 0x22162e6888496df))) (q (q (w 0x1425a6cb4d00a1 0x2aec02844a38946 0x2dee7b680509577 0x1422e6c5cd1dd1) (w 0xba4028422f845e 0x169e2d3805085d3 0x1425bfcd3500a1 0x285402840cb8196)) (q (w 0x1e263c48050942b 0x1dda028c60300a1 0x8541a046039b7e 0x1d263a4884e9703) (w 0x209c67283991975 0x2e365e08b4a970b 0x59c02481150319 0x26525c8c16f02d6)))) (q (q (q (w 0x6ec1834b93809a 0x4843ac4b9592aa 0x2e8e1668cd8972f 0x28125d3c46b0c5d) (w 0x2e5e5cb8759019a 0x15ce08284e10ae5 0x2e4a39ace850e69 0x1462430cebf10c2)) (q (w 0x35f2482c90518d2 0x228a5d8c6cb1392 0x146a5dfc89508ea 0x1f3426c828b01be) (w 0x231c40c88b310d6 0x4c40a94bcd90a6 0x27940b04131953e 0x279601f8a4e82a7))) (q (q (w 0x334c6c8819500ed 0x2f4e0d0822280ef 0x78c12c80470489 0x2f96326882a97bf) (w 0x592609c823031e 0x3a0c4114c1598b6 0x11c60a4c178c9a 0x30560b78c17084a)) (q (w 0x304e60a8c130f69 0x1e54411819517c9 0x5ec4114c139826 0x208c0cb8be4982b) (w 0x1f525f2cc130ee6 0x208c0ba8c1380f2 0x28dc2944c178f6a 0x316c7414a3795d2))))) (q (q (q (q (w 0x30766e88ae89837 0x30860b7822101f9 0x3084614c0950fe9 0xa6c63d4c21982e) (w 0x30a407a4c2b83f2 0x8840b78c5b1853 0xfc42944c2d982e 0x52604f81491867)) (q (w 0xc540878d3d0971 0x2894007882107fa 0x20a43fa80c31aae 0x14a4268814b09e6) (w 0x2f9441d83f11302 0x52407a88391046 0x52e0b7882f182e 0x14045f2c3ef0a51))) (q (q (w 0x1f54741864f0296 0x305c0b78823185a 0x53a0a5c2211842 0x305c0b7850118de) (w 0x3084073814b1836 0x2914615806a8a03 0x20c32783f11ce2 0x20bc62d87f51d06)) (q (w 0x14040738c1702de 0x30a4610814b1046 0x1ae60b822102de 0x39e41180491d05) (w 0x2ecc0a5c2210a51 0x5bc417805901ce 0x166035801b182e 0x3da073c29b05d5)))) (q (q (q (w 0x5bc033852518de 0xa6c02f814a8537 0x16400c813f01ce 0x6c5d9816f0c9e) (w 0x17e4178c1700d6 0x2ecc04f80ef1865 0x16c48a40e78036 0x16e00d8bb30072)) (q (w 0x16c0ab805f029d 0x5bc4178bb301ce 0x17e035801b182e 0x208c741842502d1) (w 0x17c02c8c1702de 0x16403c8d8a80b3 0xe40fc8a3680b3 0x17e00c806300d2))) (q (q (w 0xe4574814901e9 0x16460a879480d7 0x3be36380e79826 0x4fe0528e0d0d4d) (w 0x99c762800b1a7d 0x2084483810f1222 0x14ac0ec8dc90e4e 0x20a42ec83fd0baa)) (q (w 0x35a45a583c1001e 0x1da4326864f1076 0x20943f988ff1362 0x1e43ea80e7105e) (w 0x318463185490442 0x18da0a4c8350b66 0xc545e5814b8b7e 0x69c63880f682af))))))) (q (q (q (w 0xb0c1118c67012a 0x39ec6e48e7915ba 0x35a40ab8821041e 0x1934327883b1046) (w 0x20d4630822101ce 0x5260a4875d0d96 0x39c3ca8acd01dd 0x2ebc12686ae81df)) (q (w 0x1b2c3c88bcb0ad6 0x20b434588ff136e 0xacc4b5415781ce 0xfc05285f101ee) (w 0x2540ab89071222 0x20a408780ef034e 0x1fd4007806d05d2 0x318441885311696))) (q (q (w 0x20ec41182210b6a 0x1f5407388350c9a 0x20e4410814900f2 0x14c441840ef8c9e) (w 0x20d463085b51b92 0x99e2988dc882af 0x524077864d02ad 0x327c5268d7c81df)) (q (w 0xa6e0c5800882af 0x2252159c4ff0c91 0x41445143c19e4e 0xb345a18618884b) (w 0x109621287cc89ff 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312457168329756901889176383086632),(2,14647012050793696149510),(3,1026919682631073939),(4,9799073808),(7,1753174),(8,156547503123621811077211596800598703620128),(10,136354878382177),(11,45199106531676837930013731261190864902),(16,2535548817783202240660741470543901),(22,52174531574135881825911143057186021425),(23,10604134430),(25,139104663519338),(26,69288159443515199456957103638206169105),(40,623996741871657937073822146674),(41,19647221500728248306376718),(42,188030850195478),(43,8523418181985845526698),(44,100065826226209),(45,564568665895151981096003018889),(46,63173310847859545213141137),(47,4624946525520637617903571123183758),(50,4543774787472993510439074770550920),(53,4624946511013085029141205778276488),(55,309514329630138465305336471574),(57,277328793864097631546246447120),(59,8264952087524081336353),(60,12215115830),(73,1017933924591100018),(75,41875063330742616552647318617246056595),(76,16711385116),(81,47758325767883440792018972),(84,1012654900665982928595003260938),(88,117570471175457090184601610),(94,990912327095312498),(98,15503646784),(101,7748465774756885626994),(107,1116995522596659320),(110,106390084321065885076029457),(111,58654213782778251633642296189116481565),(113,103668599058188042988945439),(114,11140472847),(115,12214255649),(116,119307683184793),(117,1026944421978120337),(118,136351992594552),(119,123707273224246),(136,122407096840672632358789126),(139,1139513521471742109),(150,824245603696648223),(152,544759510679549847462653173900),(153,86745666869564125003120662),(154,528139004677211781937263213393462801203217),(159,8523368639639487447063),(161,981886980864598043),(164,1013409982253522998),(165,14020088509751938744369),(169,16624574865262352122691598),(170,129207314808974),(171,287236849089221411387440816150),(177,85222285762590),(184,86871888822305),(185,86871888756769),(192,12987016787981636984849),(196,702645112270495777),(198,123155772473377),(201,123155504037921),(207,12148154512),(217,32040223802813787805122570),(218,203417369329699),(219,129205167120538),(220,1368210),(221,1400978),(222,1466514),(223,1859730),(224,129207382007955),(226,14905419600110310195234),(227,1384594),(228,1417362),(229,1482898),(236,194620672491619),(239,1324114368224616454),(242,8523413677836462268531),(244,126456052383911),(247,85771705131039),(248,284758249185828964745806757919),(256,74961997971732838896312468),(257,16644907145),(259,69288544858815572641493215695201320977),(264,130305752514731),(265,117570471193471488694116358),(267,284758249185828961997027688479),(268,1499200),(269,1414190210337841178),(270,25942769225122153660669548427196984680334556897306),(272,14564114486),(273,136351656902713),(274,1026919682966642856),(276,10604478497),(279,1121514516997365874),(280,1013429227599626264),(281,7674696810111240904840),(283,129207717437638),(286,127005942538291),(298,1751958534264283146),(304,1121525515335049330),(305,277331515939561726010775109666),(307,1135036314217308274),(308,126035128903319903525101618),(309,76473708517952455319961720),(311,123709487775768),(313,102816485367922),(314,99517816004722),(316,842273745968218226),(317,100617327632498),(318,102816350888050),(319,950361788171845811),(320,819754100241612915),(321,1058472919313989746),(325,29319808829438023770046493),(327,6863017558368784269427),(332,15101149329),(333,657604714795638813),(334,7969808679346279465096),(338,981871590655082529),(339,75264635128894884081246356),(345,76473561164706486102229020),(346,12550856816),(347,12550856818),(349,60149335686491133622616095),(355,123617129618052973334986786),(359,102815008792721),(372,1117016967099867250),(374,117269494288334069109948482),(381,842260001467932702),(395,11585118260682304167978),(398,139103993176234),(401,1414215499172503594),(408,5132014178744612506526785484234889),(410,1277980),(411,136355079921832),(414,7708107968795989421022639869624376),(418,123615100291544634567647238),(423,32040223946946570214768650),(424,37783211921949166131413024),(434,1468229558448218118),(437,1040450275608436886),(439,1117019716349010086),(445,3288653839),(447,1026941125120966798),(448,1026942225639669902),(449,1049459124130234482),(451,129207314882761),(453,65289705903524282327285908),(454,134705275633779),(455,55616786528941771532173456),(456,130869429999517199419834399),(458,1486246156249423882),(466,1032495794575179479080858001434),(469,129207314555053),(472,13758939278),(474,1950076232918024206),(478,66498631741153310279942292),(479,1067473522573025395),(480,8265123215508995792923),(481,9799065630),(494,7563885732483159957646),(497,277328795487568756363026300994),(498,27506087995559712257204238),(501,125359426797777),(504,1026944424327389329),(505,128655344214185),(512,10671538203),(513,12470512451469814947858),(515,118211795902578),(517,120410819158130),(519,117112149532786),(520,120410953375858),(522,118211661160562),(523,120410684416114),(524,981902380739747955),(525,8338910223695174844530),(526,64986662602727998372716577),(527,1135036313881780394),(528,981902380672106611),(530,9150566931048664883227),(531,97020909219052509039394848),(532,921139219441970303187357696050),(534,1010272715659251607974130942004),(535,1013428126947156118),(536,716158662683549838),(537,279803768724115271212572344337),(540,134705946779861),(542,8412728729038447386839),(544,940929335145937252125610827802),(548,332152148306820173905184291267144112472179),(555,1026940026482221198),(560,68916704763853643288092819),(567,4464634531228745654297),(579,1017933926738837618),(580,846779546430816403),(581,2434136767347830231678982132613144),(591,9298167930527289598045),(593,124259244089458),(595,1121521666105114777),(596,120960977551507),(597,1008925627905581208),(598,123155503128600),(599,74961665925842512922214550),(603,240188176272891670371462545434),(610,990912328974811250),(611,8117553796212673691791),(614,1032479775902164654429017956383),(625,846816878936697266070224044054),(629,127558852821161),(636,1139536064883155144),(639,36574286156377732552253472),(641,1026940026482163865),(643,41875063390166459185540506879612076179),(644,1139536064882999453),(645,37783101264017565484982304),(646,41875225666782005104206695762565955729),(651,309521584070535900715809177632),(657,1013431422864801934),(662,102816485187731),(663,15705333875),(664,129208120270962),(665,15705358563),(666,15436898419),(667,136355885326525),(669,206716307021912),(677,65288783368158364753363089),(680,1884267),(681,6899793938074766155806),(690,871584749322513749882908106784),(693,11806479223652350337056),(694,124255217016946),(695,819738702582046743),(697,940939013525403961419945697309),(698,1008889887535603799),(700,136355079848104),(704,1032495794575179479632694444058),(707,12654984398555518156826),(713,129207784546477),(717,579393721486876025016562384936),(720,702645114417717281),(721,13023964301730452537376),(722,13429734148749316948012),(723,9187537021627946123378),(725,1117015867252736089),(726,1058458625931321514),(727,138554371817644),(728,138554371571884),(732,217710819360870),(736,614089290592750429016045387807),(739,1053921485226065969),(740,114859759342597481028821024),(741,50478224155869445255217178),(742,950359589014364275),(743,213862125977699),(745,6641625090540633333793),(750,1884224),(751,990912328638914707),(752,1008893738175610913),(753,134155586650226),(754,134154512908402),(755,124258908258418),(758,846825948315481241548315213846),(759,842260551895359521),(760,1117019716348854414),(761,13724918087124272185396),(762,103916131229862),(763,224307486441571),(764,1139547609016713330),(765,136905641074802),(766,136905640812658),(767,139104664330354),(768,139104664068210),(769,1116992772810154000),(772,11437373169657520111647),(773,1135043461982355571),(774,1135041810500321395),(775,1135043461982617780),(777,1414224301640867890),(779,12987516713378798632992),(783,37222805897928568520630582733133504544),(784,1693488165703065656),(789,8523364152535352983654),(790,75264229494205337832972438),(793,12765583798204147130397),(794,517249969260297448407461202620828797698114),(798,1117027413668823244),(799,86441553675610017862246425),(809,14351864145614343323654),(810,11843201539279130345503),(811,14499438098204019736582),(812,14315123789751604543522),(813,14942159955973048975366),(814,128652457885712),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,11843327642267988451354),(819,3514655),(820,3547451),(821,37782916774058281973399612),(824,3481873),(825,284753715345052498618726211606),(827,702641812728717345),(828,3318037),(829,19647258443769736931442730),(830,3514649),(831,3547417),(832,37782510927659966390312985),(833,3416349),(834,3514653),(835,3547421),(836,309517654212945806846964482062),(840,1117015865104793657),(841,3547423),(842,14499591230488700059682),(843,14647165183078376472610),(844,56826413324833400894414988),(845,1013393482733314071),(846,3187043),(847,129205234262170),(848,4125806661722910743014263376384913609589063714),(850,720663362091032723),(851,963870386419859479),(852,1139534415481421978),(853,12618117929805699014681),(854,12618009843415447429145),(855,282280554095039643588122443794),(856,4612122915974116933661),(857,2892087),(859,1292586425543950368),(861,3547447),(862,15033229408),(863,2810171),(866,309521584070553912365539541018),(868,1196099),(872,1121520016703012947),(874,3547457),(875,14647165200672710262850),(876,11806479218704145383456),(877,136355147202680),(878,124807925784691),(879,14942313105852063088706),(880,10604396574),(881,15052993570294320398402),(884,3187019),(885,125909115060257),(887,129207784546474),(888,68916852360312683276427378),(889,282280555275775397087943393298),(891,3383639),(893,284755528881373903497283764246),(894,3514711),(896,129206173704365),(897,10552217703737335218207),(898,2535541388329872973888874172645402),(899,27808651527885493341773846),(900,859166961513258265664530341919),(901,3514715),(904,13960265887),(905,136355213959288),(909,126458200146062),(910,15975713602490528653344),(911,1196144),(913,10470178844),(914,16644194424),(917,1059731987518848873676346228762),(918,3732416480631746550397719739105311),(920,134705946517685),(921,3579060201952221806617),(922,37782326473739374294351901),(923,1135030266030686301),(924,16644915320),(925,13688047119174080364604),(926,3416435),(927,3449203),(930,8670996655768476369050),(932,102265051283517),(933,11806208973589243494429),(935,842266599142613106),(936,12987016787981636935697),(937,287236849089221411937397956634),(938,123705729695889),(940,1302674),(941,9298001285247925452954),(943,3416445),(944,27808651527870649867673614),(948,3383667),(949,711652313672458273),(950,1932094823784398922),(952,136354945843383),(957,837770698042974323),(964,1117016964952383602),(967,136355146301553),(968,94905288935630121780789279),(969,136899802136609),(974,126035128862779262621941786),(977,128654941454504),(981,80274013298721),(985,16913358994),(990,1035907085977788447),(997,96723363565939879458504734),(1001,1950089428668399638),(1009,8634085150470546735193),(1014,86446239720618525666967639),(1018,12215009334),(1021,1196096),(1022,29319808829440772280672285),(1023,8375673092609590755485),(1024,963869287847886934),(1026,14630928474),(1027,15033581664),(1029,824250002012627091),(1031,136354877866097),(1033,124259109585010),(1034,1400651923061030938),(1035,29319845736440270149992480),(1037,1053962174002176150),(1039,1135006073687965820),(1043,1917158),(1051,12550824050),(1056,9150593984536695742522),(1061,100615985512595),(1064,986406529451376754),(1068,1139526166391963754),(1072,127008022716480),(1076,623996741871657937073956601970),(1085,1139534964968824946),(1088,8043744286519219970071),(1089,11806461178467179749408),(1090,1666451723256750181),(1092,86871888371745),(1093,8634040080387332194393),(1095,1058473471284658290),(1096,828762947421626482),(1097,9298167937122211668057),(1101,126458467852378),(1104,1062978720179503218),(1112,9003029041347177382002),(1121,972895729294139506),(1122,986399381619105906),(1127,9150404801458388541468),(1129,76472712497364612953620594),(1130,972895730502099058),(1133,75264635128894884081279129),(1136,986407080079990898),(1139,1121516168412733555),(1140,9298217483321558614131),(1142,571997215002210520882378014834),(1143,126453434597392),(1144,126453434687504),(1145,125359158403281),(1146,1008892086827352125),(1147,13557637262),(1148,37782916774043986778521632),(1149,990912325082046578),(1150,3383611),(1151,3383583),(1152,2629919),(1153,19647258430245742634549270),(1154,2880342351894699334834249099640858),(1155,10551947470165694996494),(1156,26599578134303431016497166),(1157,9150621011629736509529),(1158,11437373169657520209951),(1159,1117015863091658841),(1160,10551947470165694996502),(1161,129206374768782),(1163,7505115550092362133623752429551632),(1164,19647110820264355939172366),(1165,1139531116342124698),(1166,3449209),(1167,36574175444400737622622240),(1168,8264979067335235330075),(1169,36574286124867380446691360),(1170,716158662280880270),(1171,68312389450507019835555954),(1172,15436873824),(1173,1139528917520367730),(1174,16644882552),(1175,6863013045421294633075),(1176,15436333086),(1177,309519467786282299260091490318),(1178,8486484160886587252763),(1179,1026940026280788110),(1180,1035914782559707169),(1181,9298217486069330952306),(1182,2892091),(1183,981870487184056384),(1184,711647912471961630),(1185,7890565457472423925014783756255249),(1186,1135036313882026188),(1187,6973711533059362496566),(1188,8412728725739240865906),(1189,87971601735822),(1190,15705358482),(1191,129207382008018),(1192,1121520564580032626),(1193,15704670314),(1194,846779544618819698),(1195,123155906691105),(1196,1135041810500395123),(1197,125358554357905),(1198,129205166981262),(1199,828762947018973298),(1200,15704997946),(1201,9298217461877927280794),(1202,134705007009907),(1203,981870488190722141),(1204,1098981675721973874),(1206,15436562490),(1207,123708346867854),(1208,86441553801713007995387935),(1209,708131022280062442320593084447),(1210,1053968771273375903),(1211,126456052400270),(1212,43221496398194943306489878),(1213,123705729663121),(1214,11437526296992653131814),(1215,11806479192865622130736),(1216,1135043461982617785),(1217,10588822942266880737311),(1218,986404327542382734),(1219,9298276030114096889970),(1220,1292583126337929242),(1221,2629947),(1222,15704752156),(1223,309514328670813196232205615135),(1224,725165861937872960),(1225,1134973634403524720),(1226,1040456872677785742),(1227,127558852821175),(1228,19647258394216945615552526),(1229,1139513522008596634),(1230,968361891486441614),(1231,10738720922),(1232,846779546565165170),(1233,14362493014),(1234,11812552849),(1235,3514721),(1236,2892097),(1237,8486340029203354198075),(1238,309520072249192106574746091552),(1239,37783211921949166198456352),(1240,3383643),(1241,1139534962686836850),(1242,2842939),(1243,3416379),(1244,2580767),(1245,37783211917454912755327005),(1246,8265136760946588352608),(1247,29319845686888028388589600),(1248,16912629884),(1249,1026944424931451089),(1250,127008023118026),(1251,13557612703),(1252,3383607),(1253,5679292590952196048860084468629521),(1254,36574286084320138514333728),(1255,1950094376806252576),(1256,2629943),(1257,19647073926779507122053142),(1258,1098979476430282866),(1259,26297162157928486757777430),(1260,16926990787607296603275286),(1261,3449175),(1262,1292580927314640918),(1263,26599578080260235488083990),(1264,123617277192009961460531234),(1265,15705260122),(1266,13288218639),(1267,963870386419884183),(1268,11806208971389213605905),(1269,127005875388566),(1270,9150593984536427307062),(1271,284755528844462396549617623062),(1272,123707272953910),(1273,11812552863),(1274,14315123807345938333762),(1275,842261101920067731),(1276,6641629601838587510898),(1277,15369388146),(1278,1121511768487010418),(1279,8338874179505261527154),(1280,9334894774494520754291),(1281,129758144315579),(1282,10671571094),(1283,8412701704137785655410),(1284,18136064257745605194104854),(1285,1139534963089514610),(1286,986406526632845459),(1287,3416411),(1288,2842967),(1289,1544785255830536218),(1290,1058472920119394418),(1291,12765664863547799822362),(1292,1053960522586808434),(1293,12802558334100885135386),(1294,15704768542),(1295,127005875323022),(1296,1139513522344140954),(1297,1134992872366907451),(1298,134150553231474),(1299,1121520564311597170),(1300,9298212941231439749181),(1301,19647110820264355939139598),(1302,8265123215508995563547),(1303,15369650290),(1304,118211795427475),(1305,1917031),(1306,1035914783297904673),(1308,129206173802669),(1309,138554371612844),(1310,1053962173196845198),(1311,3039553),(1312,986375740105891990),(1313,968376734893449369),(1315,37783211994006760236449824),(1316,37783211921949166198521888),(1317,309520072027714081350872203293),(1318,3039543),(1319,13288718417),(1320,102816753819802),(1321,571983612040409045366091284506),(1322,4612172457219889520669),(1323,1058472919582457970),(1324,26296202859679909463449626),(1325,9298275992726473170974),(1326,120407194820672),(1327,6936818044912748806259),(1328,517286689366230118061172669833153459150879),(1329,1008926723725811808),(1330,128655344058510),(1331,32039338462675541940060166),(1332,1116976274834137143),(1333,1445688469694529562),(1334,160950341171357176943631089689),(1335,1099007517198532722),(1336,968375087236538482),(1337,37781108803955435071840278),(1338,129207314727054),(1339,9529810983),(1340,129205167063182),(1341,34758831188952601950732314),(1342,819742001720664094),(1343,13651108582383788974135),(1344,9335079442422691348680),(1345,309519768837001462063827255318),(1346,990912328639144083),(1347,12684992654),(1348,11409891470),(1349,11585073225236054728730),(1350,1396207697464320022),(1351,7785363769252576936051),(1352,103366643654770),(1353,8412728725739308417174),(1354,118761685852310),(1355,123709488177302),(1356,68312278770055771986509938),(1357,8412562077157113938034),(1358,127008023068814),(1359,8117414157133615882380),(1360,702630265642000443),(1361,8412710711340798935190),(1362,13960298655),(1363,972895727683526770),(1364,1026944424662982860),(1365,981900729727025307),(1366,136351858401432),(1367,837770147884507251),(1368,1026944424931451080),(1369,13872496542762007986201),(1370,68916815462319288170643570),(1371,1121511768352768114),(1372,12987016787981636993041),(1373,986407080079573106),(1374,1049453074601869454),(1375,5050884560279532621497785340199026),(1376,129207314809030),(1377,118211594494102),(1378,1121499123700424818),(1379,75263602025642968384438417),(1380,3579078226246335963158),(1381,120410617782426),(1383,12987052816778924843040),(1384,1058473471284396146),(1385,100617461899411),(1386,27808651491856696322809878),(1387,1418651476888338446),(1388,990912328907726963),(1389,1292566082363932698),(1390,6899902032168378056819),(1391,16926990841650492131688462),(1392,11806479192865420607517),(1393,986391685037965471),(1394,109412682498185),(1395,29319698144468883111936022),(1397,134702725243050),(1398,29319698112917294823981078),(1399,29319698112917294823981070),(1400,10551803340134145040406),(1401,981904029939548275),(1402,127008023134358),(1403,12765709902292852490266),(1404,1040449723704696946),(1405,1013413832088191132),(1406,29319845736440270149648410),(1407,534850549165912247018506551433),(1408,11437526291493953937430),(1409,1139539913509396685),(1410,76171477324287816272371897),(1411,87421443293329),(1412,12654984380961251581974),(1413,842266049722392718),(1414,37783211921946417352228890),(1415,16926990841650492131721238),(1416,26599578080272879938953242),(1417,1418687215110324256),(1418,1116992773347090489),(1419,13556654151),(1420,127000640020519),(1421,1121520566325100658),(1422,127008090284242),(1423,8412728725738905321619),(1424,1139547605325471858),(1425,10551929453568162258970),(1426,2515308503280075497729613917339700),(1427,1117015863494377505),(1428,542278793642921171429886263318),(1429,1117019716349272262),(1430,537320986753730234229943689230),(1431,139100771557490),(1432,37783396492986988307603485),(1433,1058469622188753101),(1434,1711502556964552764),(1435,1916992),(1436,990912329042026610),(1437,777502511240898437642916806682),(1438,73752592536779443454320793),(1439,1589803657770450970),(1440,11585118263981107462186),(1442,1121496924475826326),(1443,128657893761120),(1444,86871217283105),(1445,15503917271),(1446,129205166882930),(1447,127005405561001),(1448,103366643761299),(1449,1058472916428152946),(1450,37783396492986989851140125),(1451,8671010171516301705330),(1452,10552181672741024563231),(1453,27808651527870649867649046),(1454,940939013525403965817992208413),(1455,12618509773210991083542),(1456,12618482751613226860566),(1457,284744042757759830836367278102),(1458,309521584070549411513952895005),(1459,122407096840658888262115334),(1460,1135036313882042570),(1461,66498447071048940483936400),(1462,118207567044691),(1463,129207314038848),(1464,36573216146123571549315086),(1465,12618117929806504124441),(1466,277331515939597768003812868140),(1467,76472675473257231524511897),(1468,13023811161199300812814),(1469,968391028141899890),(1470,1013428124329910414),(1471,824250001945419890),(1472,11806208974138261200928),(1473,15637545097),(1474,8486520203983835267240),(1475,972895731106177177),(1476,1445719259778662482),(1477,111838699131638170830815282),(1478,1121523316110844108),(1479,8412683683694915084441),(1480,1008893737772933153),(1481,1040456872677859478),(1482,103366643630194),(1483,14429937823),(1484,222108463186019),(1485,1040433231030558870),(1486,299610809352780439751368302624),(1487,1819510327235371014),(1488,127008761258150),(1489,309521584070553915114050027549),(1490,1135043461982617789),(1491,1121530463204606041),(1492,29319845686869884500394006),(1493,63475173277808086433841299),(1494,12349530271),(1495,96718677800186443045756969),(1496,11843327641718031310870),(1497,1026944424931295389),(1498,716157013416132753),(1499,11585253399457786454071),(1500,1026942225773822109),(1501,846816880043695580120248672326),(1502,136904701427881),(1503,9150593986729276547159),(1504,1121521666105204940),(1505,136904701657289),(1506,9335061411529963667552),(1507,11806479192865622130720),(1508,990912328638898323),(1509,11806479192865622065184),(1510,5030592235064020652215315697631264),(1511,1117015867252408409),(1512,1040434330541932691),(1513,9150598470542459920441),(1514,15975443353523980795952),(1515,960671696029296940649682370594),(1516,8523422703179604828302),(1517,8412701700842472407194),(1518,6936818032266620067982),(1519,127004935708817),(1520,309519770017737215563647942678),(1521,87421711761553),(1522,1013430876934242449),(1523,1008893188419747873),(1524,127558852821207),(1525,1058471271456252108),(1526,129204227285134),(1527,8412701696994047139994),(1528,27808651491857247890653213),(1529,127007553306825),(1530,37783396492999085485949016),(1531,842260002139545633),(1532,64383048328715367900954771),(1533,8670996659068152242379),(1534,123616834470152191827386402),(1535,1139539910891798685),(1536,93696068076206599713513494),(1537,10551929453568162258958),(1538,282280554205729115229634494482),(1539,9530122315),(1540,114910240571529),(1541,297140974714950986839901093940),(1542,1026942225639629000),(1543,13960298511),(1544,517249969341432039186687935647780430217282),(1548,129206576586950),(1550,564568667998080806049184645265),(1551,29319808829428677921341469),(1553,76171477324280667164786838),(1554,102815948218510),(1555,12987052816778589241376),(1559,9298140883638609731611),(1560,127008022683795),(1562,1067478470241108110),(1563,12618090910408166268950),(1564,5903674262249538740366),(1565,12618090910408166268998),(1566,309521584070535900715876286496),(1567,103370832332375810365915223),(1570,470969905621178990970151087914569603039238),(1571,824246703410593939),(1572,27808651550416138681237526),(1575,9335079442422691332250),(1576,2398324455051618361358),(1578,12765561280206010277917),(1579,14161338519),(1582,118761685827751),(1583,11806208973589042167833),(1584,15704965174),(1585,15436529718),(1586,15772262545),(1587,129205167079578),(1589,309514329630138468605683433504),(1592,1466519),(1593,539776617140332483861558067222),(1594,684626315714240545),(1595,102816485294234),(1596,128658296979510),(1598,13651153631026661310546),(1599,100616522113121),(1600,1135011021960126620),(1602,128657491804319),(1605,127005942538390),(1606,1196174),(1607,16644890770),(1608,11806208973588706598929),(1609,65288783368158364753354897),(1610,968376734960574611),(1611,118208171532312),(1612,127008761372838),(1613,102815008776304),(1614,129207784661162),(1615,111829918476942290041921591),(1616,11437499272096421175334),(1617,15369691238),(1618,127558852731046),(1619,100616656527502),(1622,123708615418001),(1623,12349530278),(1625,981868287690743863),(1626,12617969311018801094687),(1628,1884389),(1630,1013412731167154326),(1631,837756402579406875),(1632,26296202859679909463449614),(1633,986391134678106271),(1634,986376289995923603),(1635,11812552850),(1636,1035907086716248113),(1637,103366643810474),(1638,1026919682899542184),(1641,98967590600768),(1643,842260551761551502),(1647,102816753819818),(1648,12416532649),(1649,127008760971335),(1650,1058470170803470504),(1651,1058472916629209118),(1652,102266192576654),(1653,1139539913509134509),(1654,139103993348269),(1655,102815948292238),(1657,1013397337601654926),(1658,968361891486474387),(1659,716152614698098721),(1660,118209782210706),(1661,657604714795638809),(1662,103366643630231),(1663,1116994974383554617),(1664,129207784521915),(1667,65289410557456870878118033),(1669,990912328639144093),(1670,9298167939323516395550),(1671,968389379210002462),(1672,8412701703041361092755),(1673,15637749902),(1674,136904701657257),(1675,126456119107681),(1676,9298167934925336166493),(1678,129206643695786),(1679,284752808613717738307371589654),(1680,29319845686888028321480733),(1682,19948530483311984024567814),(1683,128657693171867),(1685,129207717552273),(1686,37783211921949165929889821),(1687,120410617364573),(1688,1058471271455735950),(1689,824246703410618515),(1691,515043205641529215043431448602),(1692,702614872478982169),(1693,1117019716348870822),(1696,12349530258),(1697,100615985488014),(1698,11806208971939439173661),(1699,1135036313881641130),(1700,1026919682631073934),(1701,1116991675178483832),(1703,846818694760842776950768074774),(1706,981871590655615127),(1707,103366643605651),(1708,1135043461982658745),(1709,12618117935304398225478),(1710,8412728729038313152669),(1711,124806650757288),(1712,1117019716348993704),(1713,1026919682631073959),(1717,8670951602728899690652),(1718,12987016787981905428497),(1719,68915671624569631903293594),(1721,1135036313881682090),(1723,127005942538418),(1724,120406858768467),(1725,1040418382992457758),(1726,11437499272096421175318),(1727,1022419932166848682),(1728,1139513522210095258),(1730,103366643785875),(1731,1026919682631098536),(1732,828762948898177171),(1734,11811512359),(1738,7896044219949998620695),(1740,1008893188151312417),(1743,10588822941716789379103),(1747,11806208974138932191257),(1748,136351656575033),(1750,118208976855191),(1751,15033262176),(1752,15705309280),(1753,15503655095),(1754,1765467133854670854),(1755,114910240563337),(1756,8486213926217247629345),(1757,76472823218374094898806817),(1758,118761685672083),(1759,9150404794861318774800),(1760,9298140877039728304144),(1761,1134992875521056829),(1762,981870488190181403),(1764,138554237534395),(1765,123315045737123898500644930),(1766,564566551271195428713596698780),(1767,810742502202146832),(1768,8301958157414907936913),(1769,15704719384),(1770,6973711525362110013470),(1771,74960116241692341310070841),(1773,98967590600816),(1774,111829881506892948957519927),(1775,9298212975316300472413),(1776,623988277582909994478114914452),(1777,1670871199909281824),(1781,299616249518986732075724759071),(1782,648553532928286745),(1783,10551974491763392094230),(1785,128658297012282),(1786,83570400698401),(1789,981883686357368922),(1790,8264852999535111446559),(1791,1134992875521319005),(1792,1053965468711075873),(1793,9298140900131283918875),(1794,136354945843415),(1795,124808999657623),(1796,11584825526706189361181),(1797,15705350257),(1798,127008090284182),(1799,86446239585456102966550550),(1800,127008761004201),(1801,129207784521874),(1802,963853890657984601),(1804,7896044216647773003834),(1806,986388934446801043),(1807,87421711753363),(1808,100616790859927),(1809,981871586695659553),(1810,1135030259721445407),(1811,8634085111984552419361),(1812,8043618171438351753274),(1814,8486484144393913065499),(1815,12550856883),(1816,138554170458236),(1818,1035951070201561121),(1820,8265082709507742761102),(1821,74961665921321318558793817),(1822,128655343861799),(1823,981871590654828571),(1827,2535581004225145997741678519263246),(1829,2398346975798534291481),(1830,86871619936289),(1831,824246153520504977),(1832,1008926173902356513),(1833,1884306),(1834,68726993428539),(1835,1135036313882026131),(1837,284755528844466903997535723542),(1839,87421510402193),(1840,981871589849776161),(1843,64986551913254707258335368),(1844,945838393240854617),(1845,123155906789409),(1847,118209782145136),(1850,65289927079803932852248712),(1851,1134992876326101023),(1852,124807120396443),(1853,11806974655895244832800),(1855,1008892085954682913),(1856,1116992773749678110),(1859,1040451924875935949),(1861,309512515282083774287235506190),(1862,15200680102428179562528),(1863,15503646777),(1864,11806956639297712128032),(1866,10551803340134145040398),(1869,1040451924875460755),(1873,37887480728195765903539943364824760456),(1874,547232368480420023590592848008),(1875,66498631664601462463430801),(1876,36574286124867380379582496),(1879,37222765377683665702790216475523317904),(1882,129207314751630),(1883,128657491804302),(1886,127008761233591),(1887,118208171532352),(1888,215419400557778545337688121373),(1889,284752505349182113926925770778),(1890,12765664862997775466522),(1891,9187505471138766872729),(1892,11409809457),(1893,819738700904136727),(1894,11437499272096353927190),(1895,129205167005838),(1896,128658297323616),(1897,4543799548086983461980589080707103),(1898,56826413324833400558870668),(1899,16980418656),(1901,10551929459065653248025),(1902,129207314825370),(1903,12987070831177367224352),(1906,1035927981665894568),(1911,8412566580757278294173),(1912,86444911428887246354432014),(1913,123314123386405015691821122),(1914,129205166882967),(1916,61579160985631),(1917,123152818774047),(1918,11806208973589243486237),(1919,11141234737),(1920,26297162157928485549760526),(1921,126456388010138),(1922,102814874558576),(1923,123155906756641),(1925,1008923974476628057),(1926,11807051200049633951776),(1928,129758144512187),(1932,12618009843414642122777),(1933,10738720915),(1934,12282224791),(1935,2535585955985303143781221217329166),(1938,15704399936),(1940,8043465012764586795031),(1941,7505105637502890508614596360028190),(1943,8043600154838469697559),(1945,5111707018198229804413790208655390),(1946,1135043461982658740),(1947,96718677800160054364004384),(1948,37781330205429360616488985),(1949,86871082672158),(1950,564565645203929936007949082760),(1951,64987511238522682488291475),(1952,1135009371148263485),(1954,14698143808),(1955,284753715308100463677694885914),(1957,10738720832),(1958,138553901154417),(1959,16913318012),(1960,15436767387),(1962,1121514518809354390),(1963,1135009371148230714),(1965,1008903634921177121),(1967,64475265903537215234865257122017591328),(1969,711654510548230177),(1971,390660774542806199975480254115423709274138),(1972,284754017687192385712879280150),(1975,8264843959344669401113),(1976,4543710409148386094868209466605594),(1978,86871083188257),(1979,916113412467674390415538610231),(1980,127008761389254),(1981,12765556771658043711519),(1982,7859263322892843270280),(1985,15100510320),(1986,309512515282083774287235506198),(1987,129207314342035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c1ca85830851 0x24433a86790dd2 0x1c41fd82cd0596 0x1d2c1d38025051a) (w 0x4f409d8c550976 0x1a14385873f0d96 0xbd436186c111fa 0x9613281050626)) (q (w 0x353c61b87510ef9 0x1fea038c6fd134e 0x6547b7409199ea 0x4ec69c885c8277) (w 0x284c61b413b895a 0x1aa46dd428d87fa 0x15b40428a06874f 0x1fd2214c927090e))) (q (q (w 0x20bc214848704fa 0x20c1108aba84fb 0x140620884c90fea 0x6fc05280cd1de1) (w 0x1a4c13e84c1140e 0x10f441585190e42 0x134423580e7105e 0x1f52260c03f0a02)) (q (w 0x3fc0ae81bf0246 0xe0401f84c110a2 0x1c8434988f304fa 0x20bc21e882b0a32) (w 0x1404268846b01ce 0x14cc7c387f48983 0x2aec13e8411163a 0x344c6a4427d8982)))) (q (q (q (w 0xa5c03f82808983 0x106214bc30502a2 0x33dc4034419886a 0x14962f5846e8a03) (w 0x3772218c4311919 0x3dda2c1cca1149a 0x19dc3fd45d98e76 0x213c14587c88ceb)) (q (w 0x19e650d86328cef 0x213c3e488350e92 0x1b1e1fe86ac8d0b 0x6dc6bf81211a81) (w 0x192c3b8852f041e 0x1cee02685f08dd3 0x1cec297804d12b9 0x63c48f47518c96))) (q (q (w 0x38ec6698dd71bb6 0x31dc1358335178a 0x192c326811716a2 0x247c6a541178242) (w 0x2f140b78cd31bb6 0x5a42d58223064e 0x45c11f8cd717ba 0x6e4325864d0242)) (q (w 0x45e374875103c6 0x4845a8823f17b9 0x21b41fe852484d7 0x1b54441885b0f32) (w 0x32141b085ed0dfe 0x1f8c2d98f0a8a4b 0xd0436586f708a6 0x28a42d98dc28dd3))))) (q (q (q (q (w 0x1cdc63947518dd2 0x2a941c987511e8a 0x96c0d18be300c2 0x5b4052816f0492) (w 0xd840908cd71e36 0x157c2b38c8d03fa 0x1d46297804d048a 0x17b419f830d15c5)) (q (w 0x1ae44e486fd0d96 0x2940b78223055e 0x5b40b4827119ae 0x21ac06b8d4b0376) (w 0x35e026883901da 0xf41e3823900c9 0x330c5718523028e 0x3c6c2ef8acb099e))) (q (q (w 0x21c0f18cd715ca 0xf6026812102da 0x278c2d98e5b1159 0xa8c317846b0c3e) (w 0x193c3ad809914a2 0x1e041298dda80cb 0x1940cd83251dde 0x5bc186864f0dd2)) (q (w 0x4840f1823904d6 0x31c401e830b166e 0x335c78d816d014a 0x15641b0804d0242) (w 0x76c1b080d70eb2 0x22b201ec75103c6 0x1962d988df0a16 0x23943d48681115d)))) (q (q (q (w 0x274c3d340d79e16 0x29406b80650b66 0x134418686510132 0x34440b6816f00f2) (w 0x26145428ae309da 0x335c78d82711e8a 0xd7c6468eb70242 0xec42a184c10712)) (q (w 0x76c01e855d0e22 0xf6026852f0ea2 0x32346af812118ed 0x83c53c8ecf1ae6) (w 0x6ea01ec04d007a 0x13450f8e2117a2 0x35e297873a8133 0x149436588831e89))) (q (q (w 0x2f74157830d1392 0x88c06b81db00f2 0x3c6c0b7861119ae 0x4840b68ef5014a) (w 0x264007803d009a 0x26608b803d8eb2 0x21b206bc1150eb1 0x285a08bcf411542)) (q (w 0x144c76b414789c2 0xc4c15988cc82d3 0x151c1ab830d062a 0x150445842398a8a) (w 0x22e2135c35d0a8e 0x150c2a085b5132e 0x16d446042b39182 0x282413288b086af)))))) (q (q (q (q (q (w 0x3c444248239021e 0x15141ae85470a82 0x75440080b91132 0x23021aec1d103ae) (w 0x2fa41ae88bd0b66 0x7540eb81d119a6 0x157c0ed82b3105e 0x375a1aec5410a86)) (q (w 0x7540e881d70c9e 0xd5c1ae88b88a4b 0x151e1ab8ca286bb 0x15041ab855f1171) (w 0x125c5c345df8a86 0x3fc11c8a7a8bdb 0x9ac04c899f1092 0x334c292816f0a8e))) (q (q (w 0x1f9441781d503ae 0x22e42ef81db06ba 0x1a060e882b306ae 0x8e465089d11105) (w 0x20bc13580991092 0x7540eb8cd30a4a 0xd743f2864f1192 0xd5c45c85df03b6)) (q (w 0x328c34081d10566 0x13cc685423986ae 0x16cc4a288bc84d7 0xd5e1ad85411182) (w 0x28ba0b4c23902d2 0xacc0eb89fb04fe 0xb3423a891e8473 0xd6e2a3888684ff)))) (q (q (q (w 0x334c13f864b1191 0x22a40ea81d703a2 0x10c21aec8c102d2 0x1dc3e18dcf008e) (w 0xd740c781970dd6 0x74466982b3105e 0x5a445481d503ae 0x35c50242b386b6)) (q (w 0x2e43e187e506b7 0xff44eb8735014a 0x226426b8ca31002 0x265c417826506ae) (w 0x157c2ae81db06c2 0x5a445485430a82 0x744159881f1092 0x32e42a481d703aa))) (q (q (w 0x3c4470541698472 0x5a446085450a82 0x7465a4880682d3 0x28aa0eac0870dc1) (w 0x350412082c30492 0x8e6087898883af 0x255c3b58ded04dd 0x8e611c89108567)) (q (w 0x1fea1abc0871919 0xfc62b81bb03ae 0x21c05282b306ae 0xd5a0ebc0c903aa) (w 0x25320ebc1d70096 0x6fc0dd82b3993a 0x31c420d435d810e 0x21c1ae8421037e))))) (q (q (q (q (w 0x6fc2b341d783ae 0x75e62b808703ae 0xd761f781ab0a51 0x2ad2218c5b30f09) (w 0x72422e81c70842 0x5a404381d70396 0x242401f8a1e8843 0x6ec3928e3b1a2e)) (q (w 0x72c0e489a3038e 0x14963fd88070306 0xfdc29282e51a81 0x75c22e80d50c9e) (w 0x356052808703aa 0x108406a8d3b0565 0x315c0dd81c7037e 0x45c7ab40d5810e))) (q (q (w 0x7565b58be6822f 0x7520ebc89b113d 0x370428d41d582de 0x21c06c42b38efe) (w 0x394a06ac0d501b3 0x35422c8b4b010e 0x10862e087d881ab 0x11660dd81bf0b2d)) (q (w 0x1eca292c17f0ff5 0x1341ab45418c9a 0x16cc4a940d581aa 0x24da2a1c71f06af) (w 0x116e0b4845b0922 0xd7a2a2cba50bc9 0x5a4281435f82d2 0x151e0b48a928a07)))) (q (q (q (w 0x118227cc16909f1 0x5a41f5446182d2 0x17060b48aa887d7 0x21a22efc169126d) (w 0x5a4003468182d2 0x1ba60b48bc0800f 0x2ee2375c16911e5 0x5a4253475182d2)) (q (w 0x1e060b48b8e894f 0x2652284c1690a11 0x5a45ed479582d2 0xdfe0b4837e8f87) (w 0x313a3f2c1691501 0x5a422b480182d2 0xfc60b483f088af 0x303240fc1691385))) (q (q (w 0x5a4666482f82d2 0x21260b48d6e9063 0x281a434c1691545 0x5a46e6488782d2) (w 0x226e0b48d869133 0x2522454c16917dd 0x5a458f48b982d2 0x1bc60b486f0917b)) (q (w 0x2fea3a2c1690e89 0x5a454d48c182d2 0x23360b488ec9193 0x3572476c1691561) (w 0x5a45d948f382d2 0x249e0b48ec6922b 0x352249bc1691d45 0x5a455a494982d2))))))) (q (q (q (q (q (q (w 0x25ae0b48abe929b 0xe024c2c1691ddd 0x5a4075438182d2 0x8960b4822481d7) (w 0x358a4adc16912b5 0x5a461a498982d2 0x268e0b48bd8932b 0x2d5a4e1c1691a61)) (q (w 0x5a45f549d182d2 0x1460b4805093f7 0x2e4a503c1691719 0x5a41984a0982d2) (w 0x284e0b48c1c8663 0x17a02dc16900b5 0x5a4035405f82d2 0x28a60b48f3c80d7))) (q (q (w 0x10f2214c1690851 0x5a4260443d82d2 0x13060578b0082d3 0x1862517c5e90bc9) (w 0x1f6419ec74d067a 0x175434f8769061a 0x18c46e4852b1cf2 0x1b3c3f58a1d0bd6)) (q (w 0xc540a54a378ec6 0x1b3c31887d90f96 0x28dc0a5c7d70ec6 0x1d8e3f585eb07fa) (w 0x2d2c17d84970ed5 0x1f743ec814b1cf6 0x138468687b10ec6 0x28742f586310962)))) (q (q (q (w 0x1b3c3f585b50fce 0xe7425486e08297 0x2874268814b0fbe 0x1f6479d83408297) (w 0x21bc05c805485f7 0xd2c1a68c7c8963 0x3b6c178890c8ec7 0x542178c2cb1b4e)) (q (w 0x29fa3e5c751023a 0x3dea3eec34b069a 0x1f6a51bc34b0692 0x291651b84bd0802) (w 0xe743e186130b2d 0xd2c1a48a448c27 0x125624a8b4a8f87 0x29161a583471ab5))) (q (q (w 0xe743f2838711c1 0x192c6e447e58822 0x29fe2da887491c3 0x262469d4a8190f2) (w 0x192c5058ceb1c22 0x99e2988267041e 0x281406a8c711429 0x1f0c50884b09417)) (q (w 0x3b74042887115ea 0x2d4c50587db142a 0x21e42d988770d92 0x283c3e14a119502) (w 0x105c25888710df2 0x1f6c50880d5082a 0x2a043648b531416 0x1f7443c85b310ee))))) (q (q (q (q (w 0x161c25847c38e82 0x30c43ed887110de 0x3fc1a48121024e 0x99c2ed825d18ce) (w 0xd2c1a687411502 0x20fc43c85b310ee 0x21da2c3c6c90f86 0x12f443847c38b66)) (q (w 0x29450280ff0246 0xd2425880550fb6 0x161c38586fd0696 0x1f6c0be863e8963) (w 0x1e6c4388873107e 0x29d44608ef5019a 0x199c54e879508b6 0x30c41b68b4b0b0e))) (q (q (w 0x170231fca810962 0x6044398237846e 0x13402587db0ef2 0x161c4d388790c7e) (w 0x12c45a5846b06da 0x21e43e186c91502 0x161e2da88788963 0xe7452b80930375)) (q (w 0x20942d988770a62 0x18fe43c8a7f0962 0x1de625882b71049 0x21dc3e1c5310ee1) (w 0x20942da85b310ea 0x1f7630888790962 0x33944a683cd19d1 0x9840f38ebd144e)))) (q (q (q (w 0x16cc43a88770a62 0x18fc25888250b6a 0x1f7443e877910f2 0x209411786c88fbb) (w 0x21d2460c7dd0962 0x16d406484971c1a 0x60c0bd88730f36 0x215c1a5834907ca)) (q (w 0x18fc43884b1104a 0x1f743bc883f10f2 0x32402687da8193 0x381c59540c9807e) (w 0x21d45a5836d0f2a 0x1f7446080c90b6a 0x32643c84b1104a 0x12c441280d11411))) (q (q (w 0x1346a189ea81a3 0x161c43a84b1104a 0x1e6c1728c8a8b0f 0x2914052847710fa) (w 0xd1c4378055089e 0xd1e25888250696 0x184c41f40d181a2 0x21c40928eb502aa)) (q (w 0x13450280ff097a 0x14d42db88771e3a 0x1bf438580d110ea 0x176c3a187410cd2) (w 0xd341a4858704ba 0x32425888250696 0xc4c70440d190e6 0x56c07f8edc824b)))))) (q (q (q (q (q (w 0x27121a4c0a501aa 0x322a227cb4b0dd6 0x15a4703861d0586 0x32645a58ca508d6) (w 0x381c316456983ce 0x2d2c652856910fa 0x1bf43a683471932 0x9742ed87410ed2)) (q (w 0x21cc064834b069a 0x12c44128a8103ce 0xd0c072815e869b 0x1b22072c6d50d26) (w 0x39437f8347019e 0x27ac6bb80a50586 0x3443ed8183069a 0x20940f3887310ae))) (q (q (w 0x177a068ca810962 0xd1e1b68b4b091a 0x1eec364819d1015 0xd2c51b8b550fb6) (w 0x1c2c06884b1104a 0x21c406487630e82 0x234044883f1dba 0x29436489eb17a2)) (q (w 0x21d42b481e700aa 0x16d437e874d10ee 0x1d8c3a087690b66 0x193443c887d10fe) (w 0x32425888250c9e 0x3de462e405581a2 0xf4a064c5310506 0x22c431e8591047e)))) (q (q (q (w 0x15e419b835306aa 0xa0c44781f70c9e 0x90a064c0c90a62 0x32452b83cd1ae6) (w 0xd7a068c64d0a62 0x228406483690732 0x226c0b484ea83ef 0xf342a082750416)) (q (w 0x14c445081f71026 0x24ea0b4c0d10192 0x5a42c5864d06b2 0x8fc4ca41f781a2) (w 0x7dc06881690b16 0x73c2bb860e866f 0xd2c4b58d3a8697 0xdb419b88b10abe))) (q (q (w 0x19340b4822b03ee 0x32629880c901a2 0x29e02a80a70151 0x2322054c3250911) (w 0xad442740d18ffe 0x7de0c1886c82d3 0x21b2115c3f10a51 0x12a4094433782f6)) (q (w 0x3b3c0f441298996 0x31dc4a4434b92ba 0xd361078ecf19de 0x16a42c4887b06bd) (w 0x12c620a81ba8913 0x2daa2bcc4151585 0x14dc1ac852907de 0x111e3078f35088e))))) (q (q (q (q (w 0x2fe22c3c39d10a1 0x2b6c0ad45898812 0x1ddc0bc87d88b17 0x3cca2efc76b0f32) (w 0x43c2c5460f9282 0x10ce0cb84328c27 0x15426a84d31649 0x18f60678e9a89a7)) (q (w 0x170219bc3370fe1 0x18fe2088b391666 0x178a364c1870e95 0x27441b546218c42) (w 0x12c4231436b86be 0x16a41cc88a08963 0x16a6298887b06d6 0x14c420a84a30d01))) (q (q (w 0x238c79b884e8947 0x1a064728867106a 0x27441b5840708c5 0x1bbc25181ba86d7) (w 0x169a203c53106d6 0x101c0dd84b1082a 0x16a4298836b0dde 0x101e0cd8c3886d7)) (q (w 0x31d40bd82cf0fd5 0x17cc31a44a38f52 0x146c76f837708da 0x1a2c47f875f0e2a) (w 0x2392258c05509ae 0x180453745a78c96 0x843e2405180a2 0x235c45b88090fce)))) (q (q (q (w 0xa3a2d4c0551156 0x3fc1a6428f9b12 0x17ce6018b23007e 0x13442788acf115d) (w 0x18d651e8a9c8c03 0x1bae5a5849d1c09 0x69c73a81ff01ed 0x297a0ffc095092e)) (q (w 0x1a22106c329041a 0x23943f58f631b86 0x17241d782628d13 0x370c4088689027a) (w 0x7b4345875f0d06 0x3c343e488e515c2 0x1fac0ae88ff0d96 0x1b2c7868689043e))) (q (q (w 0x4f63f5815d11fe 0x5dc131c64d115d 0x209a0bbc7c90fd6 0x1d2472543af9d36) (w 0x36a22e4c7eb10ce 0x2c8c77e888d1eaa 0x1b0c47e86670d96 0x1ea44338f63024a)) (q (w 0x22c04180ff0b92 0x4743e481230fd6 0x20d4093884f04ca 0x1a26591888c8d07) (w 0x3a5401f83ab0485 0x3bf410586cb11fe 0xb0c14f81f31312 0x179443382bd0582)))))))) (q (q (q (q (q (q (q (w 0x22404180930a66 0x49c42787eb0116 0x48c4338f630f92 0x3d9c0ae43ab823a) (w 0x2654457803f0ddf 0x13d42c784d10c9a 0x209c72b839d129e 0x219c7b183ab0a6a)) (q (w 0x22c07f88bf1022 0x49c42781230fd6 0xeae02a811d0f92 0x265417c803f15ad) (w 0x13d42cb858f040a 0x395c1ce894f02ee 0x47404580ff104e 0x213c13281230fd6))) (q (q (w 0x14d41d58835024e 0x253c1dc815482ef 0x121c55d853313f6 0x13d604580890106) (w 0x2c8c2c582070d15 0x15e418d888d0172 0x34ac47688e50f0e 0x1fac04180ff09e2)) (q (w 0x20d43e48127109e 0x22c4a784d10756 0x4740bb8229104e 0x3d9c43342078246) (w 0x22bc45f88110af3 0x13d4446476380aa 0x1d8c74a8b23007e 0x209c4a784d1040e)))) (q (q (q (w 0xeac41a81770452 0x48c3f5808b01fe 0x4743e48127109e 0x219c3a4888282ef) (w 0x4740938b2111c6 0x20c0bb89eb106a 0xc6c22042078112 0x1d7c365820711ca)) (q (w 0x2c8c34588ff136e 0x27ac44685e9106a 0x2d4c46c83af0bca 0x22c044808301fe) (w 0x49c42781230fd6 0x81e0bb811d0f92 0x22404189eb0d05 0x219a0bbc20702ee))) (q (q (w 0x4740bb82079ec6 0x5f449141778246 0x10f447188af05a2 0xeae268846b0932) (w 0x238c457890f1245 0x126627988ae8883 0x110c1af83ab11a9 0x1fac3d485e50bd2)) (q (w 0x221c06680c3010a 0x105c0bb84c91596 0x239472a86388757 0x219a27ac0850bf2) (w 0x1aec34986d505e2 0x28bc27a42f18e42 0xbc43f58a05010a 0x385428c87170ebe))))) (q (q (q (q (w 0x5dc26484d10f52 0xeac446884f082e 0x2fc50242f1906a 0x5dc45782f109eb) (w 0xf4c1b488268d07 0x32fc01f87511dba 0xf5c3f58b231806 0x1f2465f85788ec7)) (q (w 0x213c26888bf1022 0x1b622bcc055115e 0x239400d80fd0586 0x246c3a88095034a) (w 0x132447f86cb0af2 0x5dc56584a7109e 0x1c7407e46d9882e 0x69439088e50036))) (q (q (w 0x146c48d8751012a 0x1b645918763197e 0x1fac253884f09a2 0x13241d5888d115e) (w 0x1b6620b81771596 0x239443383151ebd 0x1a4c3af891b1286 0x1c8438b8cbf0daa)) (q (w 0x22fc408851b1752 0x1543f5884f09a2 0xc5c4f481c48e3b 0x1b7c2bf859f10ce) (w 0x1464472846d1822 0x1d7c36587151236 0x1a2c47f8579136e 0x1c741ef876307b6)))) (q (q (q (w 0x1b643c38edd11b2 0xbc434187eb0172 0x134445f8811115e 0x213c20b81770992) (w 0x184441a83ab111a 0x2cd42f242f180aa 0x1a2c12e875f062f 0xc6c05c8af114e6)) (q (w 0xbc632782f08637 0x22bc0bb84f51be9 0x3bea2bcc2f10c9e 0x15e43f5820709e6) (w 0x105c0bb84c905e2 0x15e676e882685e3 0x1f24103831b11c9 0x213c26884f30d52))) (q (q (w 0x246c472431b8fd6 0x60c5ce8749062a 0x1fac18d88af10ce 0x105c0bb84c909a2) (w 0x238c1d5888d109e 0x1a0e48d87488637 0x20d44338681173a 0x238c56787210daa)) (q (w 0x5dc26484d10d03 0xeac457888d082e 0x13c473f82f1106a 0x105c0bb84c91236) (w 0x61c66287a88757 0x59236cc16f0f92 0x65c05f87870092 0x1b6427988af1bea)))))) (q (q (q (q (q (w 0x5dc20b84c902de 0x2142f2416590ce 0x59452485e9140a 0x36a41d588e5062a) (w 0x5dc26484d110ce 0xc6c154884f082e 0x9ec6bb857882cb 0x59218dc41702ee)) (q (w 0xd420b2c83505e2 0x213c472831b0586 0x9ec2f285e910ce 0xb0c6bb42f1882e) (w 0x238c45780151d52 0x134417885f909e2 0x5dc378888d0992 0x59413d85e50bd2))) (q (q (w 0x60c24c42f1882e 0x5bc70e87eb0452 0x13240b2886705e2 0x2d340b2c41702ee) (w 0x8244fc42f182ee 0xda44fe874f177a 0x13242f2844306be 0x179c17885331596)) (q (w 0x5dc0b28837082e 0xbc429b8a9085e3 0x20dc0bb85e50992 0x1442178c41702ca) (w 0x110c56582f111a6 0x13240b288370bca 0x34b2178c41702ee 0x193c3e488e51b52)))) (q (q (q (w 0x1344178826b0d52 0x13242f285e9056a 0x105c0b2883710ce 0x27dc3f542f182ee) (w 0x193c4578df50306 0x5bc1828647174a 0x1794221886705e2 0x5dc2648165106e)) (q (w 0x36a430d4165882e 0x1f241038a7285e3 0x3b7463883ae8637 0x15e21a8c08d02ee) (w 0xdba1d5c177011a 0x322c4cb81e70c52 0x1a0c72a88e4875f 0xc6e18d87ea8933))) (q (q (w 0x22bc43381830d01 0xc6c3a884f31786 0x2e426484d1109e 0x22341d788350fd6) (w 0x219c6d489028637 0x192c34183a7197e 0x2e418d88e51236 0xebc41a8a050fd6)) (q (w 0x14bc638825d0756 0x59404681771dba 0x131a18dc351111a 0x1c821a8ca650ea2) (w 0x36a444686010722 0xe9c3258ac311c6 0x1fac43388351002 0x11861b384608757))))) (q (q (q (q (w 0x22bc2208923179e 0x2e8c3e4826b0ea2 0x13440bb8acb02ca 0x11061668611150a) (w 0x81c0c1826b115d 0x264c22044c78fd6 0x209a220c8e502ca 0xeac22088e31a2a)) (q (w 0x9c441a8a851bb6 0x59413b8edd0a5e 0x31c40bb8a05098e 0xeae046831b10ce) (w 0x20bc00e862901f1 0x31445e187a90aba 0x12c1e68ee511c6 0x33bc1168441007e))) (q (q (w 0x7346c282091402 0x28143f584c70756 0x2a14638807f04ba 0xc6c13b8835099e) (w 0x2340bb8edd0a5e 0x219a13bc86702ca 0x3be43f543ab9cfe 0xfc4578c030883)) (q (w 0x1fac1e7837f07d6 0x395c2db88d88a23 0x14de0b288d10a6a 0x103422a83610a21) (w 0x199c0bb84cf07ee 0x14463f580b90dfa 0xfac1e9823f1741 0xd7c1b08bc3179e)))) (q (q (q (w 0xfdc2068cb508aa 0x18061cb888d0172 0x207c1038b5907a5 0x300a135c7eb04d6) (w 0x22bc220851b13ca 0x1fac4d3866704d6 0x1744158464789a2 0x27243af800d0c72)) (q (w 0x13c36586cd1a4a 0x2af4124825b0682 0x300c317802710ce 0x81c68a89271646) (w 0x20bc5e78f0b11ca 0x114c400875111da 0xda41e683c708aa 0x2a14268864706c2))) (q (q (w 0x1fac05c85110c02 0x14bc104830d0132 0x1b4633830b060a 0x22340b281771022) (w 0x9dc37e8667106a 0xd7c221802780aa 0x2f3a2e8ca85072e 0x17445e1836904d6)) (q (w 0x2e437e866708a6 0x14bc44688350fd6 0x9ae5428165073a 0x2a1413583610c8d) (w 0x9a135c835111a 0xd7c5e18bcf071a 0x9ac1fb840d196a 0x5941cb839d0a5e))))))) (q (q (q (q (q (q (w 0x223441a87eb0dfa 0x9ae41a888d0a22 0x33f21c6c0871409 0x5940138a0512ca) (w 0x5dc135838d150a 0x9ae0bb8578804f 0x3af40f383cd14c9 0x14bc26782b504d6)) (q (w 0x9ae0b281771dba 0x153c0ed856111a1 0x176c1588b830a56 0x11ac39e866301f2) (w 0x2424345868d06c2 0x3dd405c8c031e02 0x223404083f702ca 0x5dc50287eb0826))) (q (q (w 0x193c78540f9810e 0x5e45b8890911c6 0x33020bcc88d0f52 0x5e407c82c31eea) (w 0x1fac05c83f70f0e 0x22340438177140a 0x268c41340f98826 0x3e40bcc04b1386)) (q (w 0xdfa07cc177081a 0x76c2b1438d897e 0xd941e989d70712 0xe5c1af837106d2) (w 0x28cc372838d0996 0x270c32b852f104e 0x3e401f80430082 0x204403681790f0e)))) (q (q (q (w 0x2e420683f702ca 0x21c0bb8a050fd6 0x3e602a8413111a 0x20d40bcc3af104d) (w 0x270c297808701f2 0x5e21b8c16502ee 0x5dc4e1852f010e 0x14721c4c03f02ca)) (q (w 0x1c5445781d5179e 0xf4c37b83d707d6 0x268c5e183690c02 0x213c18585b711a2) (w 0xdc41c4883504ca 0x1034209839706be 0x28143f5808d0102 0x14bc46c838d010e))) (q (q (w 0x5940bb803f1386 0x5dc01f838d0996 0x1a4c0ea8c028713 0x18041e986ff07d6) (w 0x16dc46889a306d2 0x132c56c830b06be 0x2042068265109e 0x1fac209888d011a)) (q (w 0xe341c48087140a 0x5dc4e1852f11b2 0x209a0eac37102ca 0x270c0ea883513d6) (w 0x7560438177011a 0x1f2465f86ef115d 0x2da426884fd09e2 0x154446c81c1073a))))) (q (q (q (q (w 0x5a44338f750a6a 0x22fc40889eb056a 0x28143f5808d02ca 0x12c1c4808702ee) (w 0x3c0a1b8c05503aa 0x99407c438d82ee 0xdc441a8165109e 0x3dd46718f0081f3)) (q (w 0xe34185852f047e 0xdc441a80f918ce 0x1fac1c481d50096 0xfdc0b28177140a) (w 0x104c446808d010e 0x270c15d8ac081f3 0x9241a0886683ab 0x5bc17982050486))) (q (q (w 0x27244db86cb0932 0x29940ed82b10d6a 0x267c502804d014a 0x9940bb80f91dba) (w 0x159a15dc165109e 0x76c6d48bc306a2 0xd461588d7d104e 0x3b7429786c10cc6)) (q (w 0x994154817701f2 0xdc60528165109e 0x3b7429786b506a1 0x994154817701f2) (w 0xd460528165109e 0xc542bf8d2f0c75 0x236448d88e510ce 0xd443af884f1dba)))) (q (q (q (w 0x594132837105e6 0x246c4728867062a 0xd46427817701f2 0xb2c055817b1505) (w 0x23c04a87a906e3 0x213c0b2886706a2 0x239418d82bb0fd6 0xc6e0bb80f91236)) (q (w 0x1a221a8ccbf0b91 0x209c36186eb0cce 0xd443d48867024a 0xc6c3e48207197e) (w 0x14bc13282bb0fd6 0x5940bb80f91dba 0x3e413542bb909e 0x219a135c2bb106a))) (q (q (w 0x3e40b78f1b098e 0x1ba470242bb84d6 0x209c36980271696 0xad40b2852f067e) (w 0x5dc1358acb1dba 0xc6e43382bb01f2 0x3aba1a8c0c310d1 0x18ec10f8073009e)) (q (w 0x1b4c3b284451e1a 0xf4013875106be 0xd4429b8bc31a2a 0x193c32284a711ca) (w 0xb2416282cb0f52 0x89c18d82c31b52 0x2044182830b061a 0x2b2c0b2852f117e)))))) (q (q (q (q (q (w 0xad441a8a8509a2 0x9ac0bb80f91dba 0x9e13b88670576 0x49201ec05b00d5) (w 0x52027cdef1372 0x1d2a035c9eb168a 0x269c39540f99762 0x259c0c78e690a32)) (q (w 0x1d2443387c9109e 0x68478d412591c6 0x2d1409288af02cb 0x22c64d81150112) (w 0x2fc01384f501fe 0x259c13188e4824b 0x1f24013889f09c2 0x122a0bbc4f5022a))) (q (q (w 0xf7c1ed80251662 0x2a9c28d868507f6 0x22fc408846b01be 0x1f24013884f113e) (w 0x154433888d106a 0x87e0268904804b 0x87c0128b070f0d 0x3fc06d88670e92)) (q (w 0x22bc0bb8c9b109e 0x2fc08a81650756 0x1a12012c12509ea 0x814764421f87fa) (w 0xe4c5f88705044f 0x37c28d83d7154a 0x2c84472804d120a 0x1d245ce88e3043e)))) (q (q (q (w 0x227c45f881110ce 0x9c64d884f01fe 0xeac01288350f92 0x5dc0b288af022a) (w 0x2dfa012c4f5024a 0x3854573412583ce 0x16746054165911a 0x18ec144847b08e2)) (q (w 0x1d7c15684530d56 0x1b2c36689c90dee 0x370c1658ae11a5a 0x1f24472886709c2) (w 0x594457819d0c9a 0xdb40b7888d0ade 0x23646428f1b06c2 0x943d48027113e))) (q (q (w 0x59602a8125106a 0x5960b28b531415 0x238c5058e3d0981 0x259c597864b022a) (w 0x1c5476f851911ca 0x3c6437f86f70d76 0xd841b6888d1c2a 0x3c6c026871102de)) (q (w 0x943d48027113e 0x5941eb8125106a 0x1bdc23d845282ef 0x2b841fc86cb07c6) (w 0x15bc27082cb1892 0x22343e488670742 0x5bc0ce8393073e 0x3c6c552836106da))))) (q (q (q (q (w 0x193406488e5190a 0x5941eb8177115e 0x227c45f8125106a 0x15401287a9004e) (w 0x23941d286cc824b 0x19343a481050e96 0x227c15a816904f6 0x59643387c9004e)) (q (w 0x1d240828a6b0e95 0x25dc1a58205109e 0x219c47182db02ca 0x227c0ce864f0f92) (w 0x13401287a9004e 0x49478d816f104e 0x219c3a48a6c82ef 0x8144278105109e))) (q (q (w 0x1ea441a89770696 0x1f240b78827009a 0x189404585e4843f 0x224413d884b002a) (w 0x87e10f889e84c7 0x33438d858d0bcd 0x4545028087010a 0x22bc1318977043e)) (q (w 0x209c78d804d02ee 0x4960128027024a 0x5de4b381890a31 0x1b5433f89cb0685) (w 0x27bc43386ff0596 0x212c0528835186e 0x1ea4013889f140a 0x38543c38115004a)))) (q (q (q (w 0x940928df5111a 0x1bfc16587d2843f 0x213c356886704ca 0x393c16788350ade) (w 0xff401287a9043e 0x9c44f8125111a 0x98e4c9846e843f 0x238a135c19d1e35)) (q (w 0x98e327864d04c6 0x87e10f826b115d 0x9ae3aa808312f5 0x19dc05281211cbd) (w 0x3c2c4b381890df6 0xff4012826b115e 0x9c44f8125111a 0x6bc6234189843e))) (q (q (w 0x3c2c33b861f0242 0x227c44683fd115e 0x1ea43c38185004e 0x20d2135c7c9004a) (w 0x943d4884b04c6 0x9c44f888d07fa 0x49410f818904d6 0xd0411382f684ef)) (q (w 0x3e0a113c6d50cd2 0x1d24113870d028e 0x3fc64d884f10ce 0x1e1c0c2826b04ee) (w 0x223410f87c90312 0x943d48027113e 0xe644134189824a 0x13410fc3d10f2a))))))))) (q (q (q (q (q (q (q (q (w 0x89e06688bd07ce 0x118c0d78c650dd1 0x22c08a8827002a 0x1340b5816d0f2a) (w 0x3340128227115e 0x454502416d8312 0x62406686c90f92 0x1ea40b688350596)) (q (w 0x1d245454025804a 0x23f450280ff022a 0x33443380250d96 0x20d409282ef0312) (w 0x2e5c0c4402582da 0x494012884e824b 0x8bc42c8d58804b 0x9ec50c85e50af6))) (q (q (w 0x49620a8aa71122 0x30c20a849708c5 0x2404601416d911a 0x12c02f41899106) (w 0x17e4338f750946 0x62437f803f16bd 0x103c1f5805f0722 0x253422385e507ee)) (q (w 0x14b44aa8329061a 0x1934013811b106e 0x238c1548da910ce 0x1fac05c844b0c9e) (w 0x16c033405f804a 0x1a61f780eb00d2 0x1ea47ba82278096 0xc54725890304d7)))) (q (q (q (w 0x2e402f884f0286 0x219c01380250fd6 0x2394154864f1b52 0x111c2f2405f8c9a) (w 0x97408d852d12aa 0x227c7458adf109e 0x219c01287eb004e 0x2394154864f1b52)) (q (w 0xc5430942778c9a 0xd2c4bb884f040a 0x9dc01f8347104e 0x10543d4869b02f6) (w 0x239402f888d02da 0x1fac44f864d10ce 0x17e01382a9004a 0x10546ed829f0bc9))) (q (q (w 0xb0444681f3155a 0x1fac05280ad057a 0x9de3d4827b004a 0x230c5388b050bc9) (w 0x1934327827b082a 0x273418a8168855b 0x1a4c3f6416990ce 0x22c5b982790dfe)) (q (w 0x17a451285e507ee 0xab4446847d02d2 0x193447188e505b6 0x9c3d4817b0c9e) (w 0x219c13d80250fd6 0x1b320b4c05f106a 0xc545e384d10b02 0x9e442781431bc2))))) (q (q (q (q (w 0x227c2f28ad30116 0x9ec01287eb004e 0x2394060809510ce 0x9e60b4805f106a) (w 0x37445098d0706bd 0x3dd42f2808b081e 0x9e215dc095004a 0x30413d82bb0c9a)) (q (w 0x17c41a895f0586 0xfbc00e427982d2 0xd5422180f50a52 0x30404a89811e6a) (w 0x193413c82e105ba 0x5a402f883512be 0x20d40b4895f05ca 0x50c79c405f80be))) (q (q (w 0xab44464169909e 0x1fac18a8903015a 0x238c16d8f83004a 0x1fac0a1884f0f52) (w 0x5bc3278027004a 0xadc02f8867034e 0xabc51981de84f3 0x57c0218b670d46)) (q (w 0x1b2c0f588ff1392 0xca47258da71bb6 0x2e540548b4d061a 0x9c44f88110236) (w 0x219c3d482cb02de 0x20d434d81a90f0e 0x1fac02f81a704f2 0x3e0a0d4c055004a)))) (q (q (q (w 0x9e441a81a902d2 0x17c0d387a910ce 0x17e01287eb004e 0x22f40d4c3e7043d) (w 0x9c44f8907007e 0x1cac33380250fd6 0x1fac0a188671cde 0x77e4278027004a)) (q (w 0xd8c47184791875 0x194c04489f5168a 0x136c26e802b1bc2 0x2540d38ad309a2) (w 0x241c50b8ec5016e 0x1bf438589110fda 0x2044036872b0cce 0x294c4688631117e))) (q (q (w 0x227c01287eb0286 0x213c18a802700be 0x77c446805510ce 0x9e6433884f062a) (w 0xb4c3658b810365 0x23fc018858505ae 0x184c48182390f52 0x9e405280c102b6)) (q (w 0x22fc0ef888d07fa 0x1fac0a1831500be 0x227c433884f004a 0x28820efc2b5004e) (w 0x77c7c142398236 0xd74078823283bf 0x3c1419982bd07de 0x2540a78a9f0112)))))) (q (q (q (q (q (w 0x5bc060803d0c9a 0x1fac0bd87a915a6 0x940ef8f7510ce 0x245428f8d0681e3) (w 0x30404a8f7501e2 0x1fac0ef817b0f52 0x327a078c867004a 0x264c42781df8e7a)) (q (w 0x32d44718f050df2 0x1fac23584a51426 0x2540788835004a 0x227c02f83fd0c9a) (w 0x14847524233804e 0x14a422483f084f3 0x6407e81f904f2 0x9e60d383291bb6))) (q (q (w 0x2546ab803d1da9 0x30c0ff403d834e 0xf419482791bb6 0x9c08d80a90c16) (w 0x193c326809500be 0x1344518822a807b 0x9943a986c5111a 0xf44278143062a)) (q (w 0x943f58027113e 0x264c47280f1106a 0x19340d3864f11c6 0x223201ec86700be) (w 0xf601e84970466 0x1d34326899305e1 0x238c1fe8cb50dee 0x11ac24b84a5111a)))) (q (q (q (w 0x943f58027113e 0x2a602f80f1106a 0x8ce28283bd0a51 0xc346c2803b1da9) (w 0x36a47ba89931492 0x9432788e310ce 0x193447280f100be 0x2a41198b6b09a2)) (q (w 0x69c08d803d012a 0x3dd454188e48077 0x193c32688671b52 0x1fac05c803b109e) (w 0x3c441a805f004a 0xe14217403b807a 0x8ce73a81ff003a 0xec44682798186))) (q (q (w 0xee0d3803d0152 0x36f46338b4b104d 0x30f41868296807b 0x46c01e846b11e6) (w 0x98a054c8e502d2 0xa5e446826387fa 0x17c0138263113d 0xec3d480f1106a)) (q (w 0x238c0bd80a884c7 0x193c4338da90c9a 0x943f58263111a 0x17c0788835004e) (w 0xf2054c03b0f52 0x149c47281690236 0x219c3d480270c9a 0x2a407888350076))))) (q (q (q (q (w 0x2d8a01ec0250fd6 0xa5a054c84f0286 0x20d401d87a9007a 0x9c44f805f01e2) (w 0x15f450188d88077 0x219a01ec3930b32 0x213c01e863b1b86 0x23942708b5d0976)) (q (w 0x26dc3e4889f0c9a 0x56c345875f141e 0x1fac013803b1b8a 0x9401d8207004a) (w 0x1cd436888e2807b 0x17e27082651662 0x17c4278dc9104d 0x2234052889f11ca))) (q (q (w 0x1f2432685350172 0x125c5a580270076 0xf405c888d0d36 0x118a01ec0250fd6) (w 0x14bc0bc405f8a0e 0xe64607813c81e3 0x22f41f380f10af6 0x219c7b187eb1b8a)) (q (w 0x227c47284e1004a 0x20d473787c9004e 0x238a078c03b007a 0xff44dd89930c9e) (w 0x227c47280f1111a 0x219c01387eb0f92 0x3c632680250076 0x240a09ec79d0d15)))) (q (q (q (w 0x9dc41a41798172 0x36c16d8e4b1206 0x8a401387eb1b8a 0x193c471802501e2) (w 0x219c01d864d1b86 0x20d46d48178840f 0xb0c0b2417990ce 0x1ea40b6817912be)) (q (w 0x219c1148dc3040e 0x3714078864f0c9a 0x943f580270076 0x30413d8b448077) (w 0x22bc13d806a82cb 0x2b22035c0c10076 0x22bc4468f0b015a 0x8bc25740ad8f52))) (q (q (w 0x29c37a84030846 0x26c40ae84bb0056 0x2bf439087150d26 0x230c23581771592) (w 0x2b42258415019e 0x204403687c912ce 0x219c0c18027113e 0xec45780250fd6)) (q (w 0x52053c06b0f52 0x9ec067822f13d6 0x134a056c03b115e 0x2acc399861d06ea) (w 0x247445f88e305b6 0x1c5476f85190d1a 0x60c4468edb11fe 0x8e44278c5f0c96))))))) (q (q (q (q (q (q (w 0x1b2c38a8edf11ca 0x22347858edb11fe 0x1ac3d480a7015a 0x9c44f88670306) (w 0xec45780250fd6 0x227c26b85a680d7 0x16940e184b0814f 0x1b7c2be872f0e8e)) (q (w 0x239457b83a31822 0x2ea4239846d0c96 0x1d7c38a80a70a32 0x2c8c34588ff141e) (w 0x2e4457889f117e 0x29e02a8611111a 0xec45780271df2 0x943f5806b106a))) (q (q (w 0x3b7c14484d2815b 0x247438a861b0a32 0x296434688ff06e6 0x2e45918b1115da) (w 0x22fc4338da90306 0x2f3c0b6c8e3106a 0x227c44680ad02ef 0x22bc01287eb004e)) (q (w 0x134a056c06b0076 0x146476f828906f2 0x247438a861b0c3a 0x2bb4587868d11fe) (w 0xbd442741c382b6 0x134c12e88370522 0x14742f483790bca 0x247438a861b0c3a)))) (q (q (q (w 0x1a2c34688ff136e 0x238c0568415117e 0x227c01d88af09ae 0xf5c10f4207804e) (w 0x8e601f80a50a3a 0xaac2a6862b11a1 0x18742f485e504ba 0x1c6435d891d0c36)) (q (w 0x57401f82390e42 0x12442818ac3040e 0x1ea420a80a508c6 0x22bc47181c30156) (w 0x22fc013889f0076 0x1ac41a80250fd6 0xe841ca4207815a 0x197c28185510dda))) (q (q (w 0xac2318af50f52 0x12ec05280ab016a 0x1a4c4d8815b02ba 0x1b428c87210e2a) (w 0x943f5889f1022 0x154013803b115e 0xac6d482068057 0x1ac0568415106a)) (q (w 0x22bc01287eb1df2 0x30c231402b8076 0xac235890f040f 0xae05684150076) (w 0x1bcc50783a30975 0x56c5ad8ba90d16 0x5f4240848509ae 0x30c2fc87a911ca))))) (q (q (q (q (w 0x11ac23180a5010a 0x1fac44f88bf00da 0x112c01d88af004a 0xac01380ad082a) (w 0x1c5476f85a68473 0x5f4055815b11fe 0x1ea424e820682fb 0x1054015823902fa)) (q (w 0x227c0358835015a 0x22bc01287eb004e 0x154002402b8076 0x2b602a865a800b) (w 0x1b5a0bec0550cbd 0x1544fa423980aa 0x9de02a86e284c7 0x195a144c0550ca5))) (q (q (w 0x1545b3429180aa 0x4602a8010852f 0x2dd2155c0550689 0x1546e542ad80aa) (w 0x8602a8020856b 0x84a058c0550161 0x154088421380aa 0xaee02a8ef28223)) (q (w 0x3d9a10ec0550439 0x1544a142d380aa 0x4d602a813485af 0x131202ac05505d9) (w 0x1c7a170c5c1072e 0x37f2176caf5082a 0x56409642ef82b2 0xbc62f78bf6825b)))) (q (q (q (w 0x3b4a106c1d30419 0x2e5c04c42ef85de 0x2d2c5798af48637 0xd16557825a8667) (w 0xd4619f82531b7d 0xd5605c89dd1645 0x10d421d8aff1ef9 0x287405c8c6086bb)) (q (w 0xdd62d987e286c7 0x20d44158d6d0ee5 0x300c1eb86b686f3 0x70470941d583aa) (w 0x1fc21c2c4a9037e 0x13220fbc8b503ee 0x8ac3c643898822 0x21b473b817f122a))) (q (q (w 0x5bc19b87af092e 0x38941ac83530fe2 0x2044e0422b8fe2 0xd7c51889c0871b) (w 0x39dc231838d1a0e 0xcdc3d785030fe2 0x5fc436422b8456 0x8ae3f8822b0f1a)) (q (w 0xcde1668c010c35 0x7b60f682151809 0x13221c6c0a51331 0x25438f439589e6) (w 0xd021cfc1a501ee 0x2ac05443a18cca 0x1e5400743ab8596 0x2a452c83af814a)))))) (q (q (q (q (q (w 0x2a60a1884f04ca 0x25da1dec0290365 0xe7a1edc04b040a 0x56c00780a5093a) (w 0xbe436186671646 0x213c132874907b6 0xb0c1d587a90286 0x1c7a1efc2a91b52)) (q (w 0x3194231835f0812 0x3c052849d11ce 0x1b0c3338b2302b6 0x50c42783df1516) (w 0xaa46d483ab0f52 0x209a1efc8d11466 0xeac3d4852f0dd6 0x9940a18a59001e))) (q (q (w 0x1e541ef43e3909e 0x3c01f824b0f0e 0xcfc0ad80a51646 0x199c0ae88fd0d96) (w 0x213c1d08a8b0d86 0x10405843df8286 0xf7c32c807307cf 0x56c19f82c9058a)) (q (w 0x23f433386cb02ba 0x22fc54583a10d86 0x1ce0a1884f1022 0x1274020839f0f0d) (w 0x56c00780a50162 0x2c6408815d1646 0xa401180170f0d 0x15ec0d983db0002)))) (q (q (q (w 0x204445f86950cda 0x19c417c86a10a92 0x1a2c34789b70e7a 0xb3419d86590162) (w 0x22fc16182c91b52 0x50c13282a91022 0xc4418783ab0f52 0x15ec03983150e92)) (q (w 0x35e428c4001909e 0x1b4c37b89a708a2 0xe741c240178d96 0x2c60b78f4a8047) (w 0x36c2898f07032a 0xe7e78d875881b7 0xe7a05fc0bf160d 0xf6e5a483ab82de))) (q (q (w 0xf7e41e81830fad 0x11d407b82e7164d 0xfae289816f08d6 0x22242e9832f1d4d) (w 0xb0c0ab800e87f7 0x3d407e80a51b5a 0x181c711889b0032 0x17a42ff843f0872)) (q (w 0x2224726809f02de 0x20c4653805882af 0xf7c726860702ae 0x90c5f6888917fe) (w 0x78c51a40598096 0xbe20abc04b048a 0xfac1328c3b0d7e 0x20c5a98e23001e))))) (q (q (q (q (w 0x7a40dd8385153a 0x3fc10883d506c2 0x226c1978b770c92 0x2c9c63f80e702ae) (w 0x110410280590c96 0x12c5f68243048a 0x393404f851302de 0x1664448bff07be)) (q (w 0x55e17b89b5142d 0x5aa0f4c0a50561 0x2ac5874211833a 0x322a168c2d107d7) (w 0x29dc17c44099736 0x994168442392fa 0x2a2c4c5888285a3 0x25f46c682f8885f))) (q (q (w 0x328221ac6b90d86 0x20f221cc205102a 0xd7a21dc85b021e 0x47476e443f813e) (w 0x17f42f244438826 0xa4c2f2444584ea 0x33d44034293853e 0x111e64a8806853f)) (q (w 0x2fb2141c45d0505 0x116c5a544498096 0x6f44c3444b8f2a 0xf2c1e2445b837e) (w 0x6143dc43c5879a 0x21120c2c5a10eee 0x7e411243df87be 0x380222ec245048e)))) (q (q (q (w 0xe9c115446f8b66 0x3c1c0618413023a 0x28a2115c1d11cd6 0xe9e27d87510036) (w 0xe9c0a882951bc1 0x74404a84131e7e 0x255c7358f0702de 0x4740e841518c62)) (q (w 0x546735822b02a2 0x24137849717c9 0x1fec370817f02f6 0x8ae0a884f302de) (w 0x7be11581ef0dc1 0x104c0b88497040d 0x81c2798bc8840f 0x5460a881ef0826))) (q (q (w 0xe5419a81871d7d 0x5bc0b380c704de 0x61c2f6826e83df 0x7bc08c8a5d0e46) (w 0x373a0f7c16f141a 0x7240e3818b195a 0x130c52e87230396 0x7bc0b78a0d0232)) (q (w 0x61c64b81668317 0x1fec0b78a0d0e46 0x37820c3c16f141a 0x28627980a10c9a) (w 0x72c05080c71481 0x7bc202818b030e 0x2ed2050c16f141a 0x65400484ad192e)))))))) (q (q (q (q (q (w 0x283440387fb032e 0x61e0a880a102de 0x61c08c867514c5 0x5bc0a88a0d0142) (w 0x4ec06385e08143 0x61e4ad83d082a3 0x5420c5c46b1695 0x12b20cbc16f053e)) (q (w 0x36e0cb80c701b6 0x12406d84070eb1 0x7ec00f40db82a2 0x33e200fc06300ce) (w 0xd7a0a8c16f1a66 0x1e04231836706ba 0x65e28180c702de 0x31c5c887ab100d))) (q (q (w 0x9ba06dc0db0326 0x10dc2f681ef830a 0x33d467d42078a1e 0x65c137422b82de) (w 0x14a410380b10456 0x2c60b7864d0b82 0x125c1188cfb0ff5 0x5bc2828cf50a52)) (q (w 0x125c0c28230832f 0x17b45558166830b 0x81e0b781ef018e 0x2c610381970161) (w 0x36dc07d864f05d5 0x9bc64b849716fa 0x240e581c70322 0x5bc67a81510ff6)))) (q (q (q (w 0xf2c23240fb8162 0x2df40b3812f0116 0x3ec0c281ef018e 0x36c050816f0162) (w 0x3ee0638b068163 0x124c2e083b7003d 0x349c291401f82de 0x7c294894b0a82)) (q (w 0x3ec0b78049195a 0x7e05880db07de 0x302201ec03d0e3d 0x5bc0618e7503fe) (w 0x14940044049892e 0x5fc3c240b18dc2 0x16d422040db9af6 0x2d2c0a8ce35025f))) (q (q (w 0x140c5a58e350d7a 0x7c783895707d2 0x5cc02480b0830b 0x61400f83ef0bbe) (w 0x61606a845e8093 0x24540c8ca9706ce 0x5cc24b81978a52 0x7be0b785df12ae)) (q (w 0x14a40c889150451 0x7fe00f804902de 0x7446328a3106bd 0x1240f785b71c02) (w 0x81e00f81ff1c6a 0xd4c00d8a2903a1 0x5bc0ff8e6b040e 0x7fe00f804903de))))) (q (q (q (w 0x4c4003832f0ca1 0x19c1c080191eb6 0x5bc0e8804b00c6 0x12441af80390142) (w 0x39ac02481ef0936 0x18e00f81ff092e 0x65a033c04b07b9 0x3c1c0b880670b82)) (q (w 0x7c0b781ef00c6 0x193c0e840498092 0x2e12031c049003e 0x3dc20a82e70a6a) (w 0x28c456384631a0e 0x127403180c3012a 0x193c7838e6b12ae 0x12600f816f0092))) (q (q (w 0x28c41af83b3089d 0x126c68340638092 0xe4618814e8143 0x5bc050835f00c6) (w 0x2540248a310186 0x255c24b823280c7 0x30c00f816f00c6 0x122031c01f0452)) (q (w 0x18c0e840499696 0x18e00f8049092e 0x177c02480670b81 0x7c0318f0702e2) (w 0xc940a6401f82de 0xd9c1af4049813a 0xc7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,39050494402023955194540573574253772831),(1,2312457168329756901889176383086632),(2,1787947744971800582),(3,98967590600851),(4,9799073808),(7,1753174),(8,19109802627395240610011181250072821792),(10,136354878382177),(11,794823699591872109683300106262),(15,14429929505),(16,309515236545769524621889232925),(17,15772385499),(18,10671513712),(19,14698045552),(21,80821755969562),(22,52174531574135881825911143057186021425),(23,10604134430),(25,139104663519338),(26,69288159443515199456957103638206169105),(29,15100698736),(30,123702776561719),(36,56523960509000859153277068),(39,29318849468124207614500886),(40,9150643533480057020530),(41,19647221500728248306376718),(42,14315123814493904920648),(43,8523418181985845526698),(44,5132031528041115930488267608956961),(45,68007981018575742002372745),(46,63173310847859545213141137),(47,41875063400069979499823549078805069971),(49,118211728736455),(50,623992510224929416717212721184),(52,8301755495431609131150),(53,824239553564770330),(55,309514329630138465305336471574),(56,583961764442307556406043194347505435484182),(57,4422025842051427991242827786092575),(59,8264952087524081336353),(60,12215115830),(72,968361891486474304),(73,1017933924591100018),(75,41875063330742616552647318617246056595),(76,8523359635189951357043),(81,47758325767883440792018972),(83,41376765168363263384443223655139500058),(84,38385880404139657618263201866030776351),(86,1823976541990764550),(88,86871217668129),(94,990912327095312498),(95,87421443268753),(98,15503646784),(100,1058472921126355058),(101,7748465774756885626994),(104,68613440120125278458691698),(106,1728663),(107,10671595675),(108,963886330949124247),(109,579425759681460421805465935905),(110,106390084321065885076029457),(111,58654213782778251633642296189116481565),(113,103668599058188042988945439),(114,130872344585080843985477654),(115,12214255649),(116,119307683184793),(117,123706937647249),(118,136351992594552),(119,123707273224246),(120,123704924070000),(124,284745856257174233466464870422),(125,118208171548817),(136,14942272559708702466054),(139,138550948626493),(146,968374535870111858),(148,8117553791813754798236),(150,100615783194655),(151,86868331601953),(153,86745666869564125003120662),(154,64470093344386203849759068954793607185),(157,123155772538913),(158,86745039725303814443991066),(159,8523368639639487447063),(161,981886980864598043),(163,104576695600647841765367834),(164,1013409982253522998),(165,1039917390181825225978125156382),(168,1035951070201520161),(169,16624574865262352122691598),(170,129207314808974),(171,284754017687187867269845041178),(177,85222285762590),(178,1121496922798055538),(180,539798076791228337436114542617),(182,41209759550164439123129315812410908698),(184,86871888822305),(185,86871888756769),(187,337597330710339233214384632903416863252506),(188,614073269742803600643432112154),(190,1841990940500246534),(192,12987016787981636984849),(194,118761685827735),(195,116561789722766),(196,299607786041985620508739362830),(197,15503908953),(198,123155772473377),(200,123709555400905),(201,123155504037921),(203,8302007728900270194845),(207,12148154512),(212,1013428127416893582),(217,32040223802813787805122570),(218,203417369329699),(219,129205167120538),(220,1368210),(221,1400978),(222,1466514),(223,1859730),(224,129207382007955),(225,1349350269887736214376938461898709597021224982),(226,14905419600110310195234),(227,1384594),(228,1417362),(229,1482898),(232,123155906707489),(234,319901815645798034866075435696049063452686),(235,15436824666),(236,194620672491619),(239,126034796857414182844719159),(242,8523413677836462268531),(244,1396198901304148006),(246,282280554205729115229970063378),(248,284758249185828964745806757919),(251,1135030262003892257),(256,74961997971732838896312468),(257,16644907145),(262,8670811987840976789619),(264,1013397337870090382),(265,14351832620417824284678),(267,284758249185828961997027688479),(268,1499200),(269,1414190210337841178),(270,3166841946426044148029137236295895989476368410),(271,968388282852491406),(272,14564114486),(273,136351656902713),(274,98967926169768),(275,1013397887625928849),(276,10604478497),(279,1121514516997365874),(283,1058469622054576326),(284,1787984033285242952),(286,127005942538291),(298,1751958534264283146),(304,1121525515335049330),(305,1747451636638908488),(307,129208119943282),(308,126035128903319903525101618),(309,68007981023081538437521432),(311,123709487775768),(313,102816485367922),(314,99517816004722),(315,1837523629186318408),(316,557138307605500927637458149520),(317,100617327632498),(318,986406528108871734),(319,36574175444400187866800160),(320,819754100241612915),(321,71032915266511447329529970),(324,1751918947952836614),(325,29319808829438023770046493),(326,34760011924706101771321366),(327,6863017558367844589683),(328,1769933346462318598),(329,115461137539186),(331,14942272545964605792262),(332,15101149329),(333,657604714795638813),(334,7969808679346279465096),(335,8265109706913365598304),(338,981871590655082529),(339,75264635128894884081246356),(341,15089702383366206349318),(342,33853944816845430664527916),(345,871585958248666644077842006032),(346,15053106169082507141192),(347,12550856818),(349,15052993577442018517068),(355,123617129618052973334986786),(359,102815008792721),(360,299616248301339463385859964953),(361,47688082829932397421023843468236267546),(363,963203790936997240536834424849),(368,8302025745498407362674),(372,1117016967099867250),(374,1040449721489834096),(375,554663030772336848386302378015),(376,102814739865633),(381,11806627855084101566494),(395,114855701297610190408613948),(397,1040434329803808883),(398,139103993176234),(401,1414215499172503594),(408,626446022704158281875865084041),(409,8523377664980147126387),(410,1277980),(411,7626953570371634206016490975977494),(414,68462949890891963628448042178331508792),(418,6863013051470084964467),(419,127008694263950),(420,10552596076480952533023),(421,1058472368820109454),(422,129205166882958),(423,32040223946946570214768650),(424,6490985146439458047980822224838688),(426,26297162157928485549760538),(427,15704670321),(429,10671595670),(431,14228750536),(433,1053942378966736919),(434,1468229558448218118),(437,1058472920454709362),(439,1117019716349010086),(440,37783174906860529969782809),(442,8634085150470546792537),(444,106393737087166692446355488),(445,3288653839),(447,120410080493710),(448,121510599196814),(449,1049459124130234482),(450,129207382008010),(451,129207314882761),(452,990912328974418034),(453,65289705903524282327285908),(454,45639348037424201655902222),(455,55616786528941771532173456),(456,130869429999517199419834399),(463,1310879),(464,284745856294081232413839851546),(466,1032495794575179479080858001434),(469,1302561),(471,127003123171351),(472,13758939278),(474,1950076232918024206),(478,32040223802813787805122575),(479,1067473522573025395),(480,8265123215508995792923),(481,9799065630),(482,8707854107422227554444),(493,9798688801),(495,1008908581716049953),(497,38884340902550840710427597141962915871),(498,27506087995559712257204238),(499,117570065252510226595323919),(501,16926990841650492131721241),(504,123709286916241),(505,128655344214185),(509,5131994386514063118496192466264097),(512,10671538203),(513,12470512451469814947858),(516,127005875413142),(517,120410819158130),(519,117112149532786),(520,120410953375858),(522,118211661160562),(523,120410684416114),(524,981904030141407347),(525,8338910223695174844530),(526,64986662602727998372716577),(527,1135036313881780394),(528,614089290592777470955982954560),(529,6369444181292312450041462837887002),(530,9150566931048664883227),(531,97020909219052509039394848),(532,8338914727845095194738),(534,1010272715659251607974130942004),(535,299616248522722925113529073690),(536,128652525051920),(537,34155733486830477442940945),(538,1059729870828753391250112397338),(540,423410252229882007121058643994),(541,981886977643372571),(542,1013431426891849943),(543,918844285683703957),(544,86868935581729),(545,1058466323385000083),(546,1121511768084078706),(547,8265109721756839698528),(548,15772000401),(549,127008022667406),(551,127008425828554),(555,119311441748110),(556,15772237970),(557,1135043457620000882),(558,101716906524814),(560,7933045819780531167379),(567,1053965468711133217),(579,1017933926738837618),(580,76473302905780356982857842),(586,136904701649111),(591,9298167930527289598045),(597,1008925627905581208),(598,123155503128600),(603,240188176272891670371462545434),(608,11437526309087280939033),(610,990912328974811250),(614,1032479775902164654429017956383),(625,846816878936697266070224044054),(629,127558852821161),(636,139103053766856),(639,36574286156377732552253472),(640,1008893737504464929),(641,119311441690777),(644,139103053611165),(645,37783101264017565484982304),(646,41875225666782005104206695762565955729),(651,309521584070535900715809177632),(662,102816485187731),(663,15705333875),(664,129208120270962),(665,15705358563),(666,15436898419),(669,206716307021912),(672,15772426386),(673,1917074),(674,76171477175660780352585842),(675,1013428127752880278),(677,65288783368158364753363089),(680,1884267),(681,6899793938074766155806),(690,871584749322513749882908106784),(692,1693480467914219641),(693,11806479223652350337056),(694,124255217016946),(697,940939013525403961419945697309),(698,1008889887535603799),(704,1032495794575179479632694444058),(705,284755831075917288663650066470),(707,1058466323384975474),(708,64987621918987124745617555),(709,18136064199188913963876374),(713,129207784546477),(717,579393721486876025016562384936),(721,13023964301730452537376),(724,623991301299312499258460430386),(725,1117015867252736089),(726,1058458625931321514),(727,138554371817644),(728,138554371571884),(732,217710819360870),(736,123709622509772),(739,1053921485226065969),(741,50478224155869445255217178),(742,950359589014364275),(743,213862125977699),(745,6641625090540633333793),(748,2535600816705977789725482202652727),(750,1884224),(751,86871620321313),(753,134155586650226),(754,134154512908402),(755,124258908258418),(760,1117019716348854414),(761,86446866914381592246091807),(762,103916131229862),(763,224307486441571),(765,136905641074802),(766,136905640812658),(769,1116992772810154000),(772,11437373169657520111647),(774,1135041810500321395),(775,623987673119901099171604856862),(777,27505276271257128777539606),(779,12987516713378798632992),(784,113647624244424871515144248),(789,8523364152535352983654),(790,75264229494205337832972438),(793,12765583798204147130397),(794,8634116677871190196366),(798,1040451924875731091),(799,8670983145520625279090),(810,11843201539279130345503),(812,14315123789751604543522),(814,128652457885712),(816,15089887040847405711394),(817,3449143),(819,3514655),(820,3547451),(821,37782916774058281973399612),(825,284753715345052498618726211606),(827,460560846853634004508767567904),(828,2332717292293651395036583345496090),(829,19647258443769736931442730),(830,3514649),(835,3547421),(840,1117015865104793657),(841,3547423),(843,14647165183078376472610),(844,56826413324833400894414988),(845,1013393482733314071),(846,3187043),(847,129205234262170),(848,4125806661722910743014263376384913609589063714),(850,720663362091032723),(851,963870386419859479),(853,12618117929805699014681),(855,282280554095039643588122443794),(856,4612122915974116933661),(857,2892087),(861,3547447),(867,103367400765086945107173401),(874,3547457),(877,136355147202680),(878,124807925784691),(880,10604396574),(885,127008761372825),(891,3383639),(893,284755528881373903497283764246),(894,3514711),(896,129206173704365),(897,10552217703737335218207),(899,27808651527885493341773846),(900,859166961513258265664530341919),(901,3514715),(905,136355213959288),(909,126458200146062),(911,1196144),(913,10470178844),(914,16644194424),(917,1059731987518848873676346228762),(918,3732416480631746550397719739105311),(920,134705946517685),(922,37782326473739374294351901),(923,1135030266030686301),(924,16644915320),(925,1117019716348854431),(927,3449203),(930,1058466322378703002),(932,102265051283517),(935,842266599142613106),(936,121510733349021),(937,287236849089221411937397956634),(940,1302674),(941,9298001285247925452954),(943,3416445),(944,27808651527870649867673614),(948,3383667),(950,1932094823784398922),(952,136354945843383),(957,837770698042974323),(964,1117016964952383602),(967,136355146301553),(968,94905288935630121780789279),(969,136899802136609),(970,127008022642830),(974,126035128862779262621941786),(977,128654941454504),(985,16913358994),(990,1035907085977788447),(993,1117021915707793522),(997,66196068168295132548989075),(1001,1950089428668399638),(1009,8634085150470546735193),(1010,1139539913039601778),(1018,12215009334),(1021,1196096),(1022,29319808829440772280672285),(1024,1139531116342476954),(1026,14630928474),(1027,15033581664),(1031,136354877866097),(1033,124259109585010),(1035,29319845736440270149992480),(1037,1053962174002176150),(1039,123709890978001),(1043,1917158),(1048,98967859069096),(1051,12550824050),(1056,9150593984536695742522),(1060,6899906535768945041562),(1068,1139526166391963754),(1072,127008022716480),(1088,8043744286519219970071),(1089,11806461178467179749408),(1090,1666451723256750181),(1093,8634040080387332194393),(1097,9298167937122211668057),(1100,65893357062023359596052636),(1101,98967590625448),(1108,986399382491603098),(1116,1013428127685329010),(1122,986399381619105906),(1124,846779545558401138),(1126,69823546729544850863652978),(1127,9150404801458388541468),(1133,75264635128894884081279129),(1136,136904970092731),(1139,1121516168412733555),(1140,9298217483321558614131),(1142,123709890977992),(1143,126453434597392),(1144,126453434687504),(1146,1008892086827352125),(1147,13557637262),(1148,37782916774043986778521632),(1149,990912325082046578),(1150,3383611),(1151,3383583),(1152,2629919),(1153,19647258430245742634549270),(1154,2880342351894699334834249099640858),(1155,10551947470165694996494),(1157,9150621011629736509529),(1158,11437373169657520209951),(1160,10551947470165694996502),(1161,129206374768782),(1162,123709890822301),(1163,7505115550092362133623752429551632),(1164,19647110820264355939172366),(1166,3449209),(1167,36574175444400737622622240),(1168,8264979067335235330075),(1170,716158662280880270),(1172,15436873824),(1173,1139528917520367730),(1174,16644882552),(1175,6863013045421294633075),(1176,15436333086),(1177,309519467786282299260091490318),(1178,8486484160886587252763),(1179,4482848325663525781442146834940040),(1180,1035914782559707169),(1182,2892091),(1183,981870487184056384),(1184,711647912471961630),(1186,1135036313882026188),(1187,6973711533059362496566),(1188,98967590600846),(1189,87971601735822),(1190,8043744285425212391538),(1192,1121520564580032626),(1193,15704670314),(1195,123155906691105),(1196,1135041810500395123),(1197,14228791441),(1198,129205166981262),(1200,15704997946),(1201,9298217461877927280794),(1204,1098981675721973874),(1205,616562451916671906465533198450),(1206,15436562490),(1207,123708346867854),(1208,86441553801713007995387935),(1209,708131022280062442320593084447),(1210,1053968771273375903),(1211,126456052400270),(1212,43221496398194943306489878),(1213,123705729663121),(1214,11437526296992653131814),(1215,11806479192865622130736),(1217,10588822942266880737311),(1218,851283145722757277),(1220,98967590600871),(1222,15704752156),(1223,309514328670813196232205615135),(1224,725165861937872960),(1226,130306356625550),(1228,19647258394216945615552526),(1229,1139513522008596634),(1230,968361891486441614),(1231,10738720922),(1232,846779546565165170),(1233,1040451924674093198),(1234,11812552849),(1235,3514721),(1236,2892097),(1237,8486340029203354198075),(1238,309520072249192106574746091552),(1239,37783211921949166198456352),(1240,3383643),(1241,1139534962686836850),(1242,2842939),(1243,3416379),(1244,2580767),(1246,8265136760946588352608),(1247,29319845686888028388589600),(1248,16912629884),(1249,129207314366606),(1250,127008023118026),(1251,13557612703),(1252,3383607),(1255,1950094376806252576),(1256,1058472920589369458),(1257,19647073926779507122053142),(1258,1098979476430282866),(1260,16926990787607296603275286),(1261,3449175),(1263,26599578080260235488083990),(1264,123617277192009961460531234),(1265,15705260122),(1267,963870386419884183),(1269,127005875388566),(1270,9150593984536427307062),(1271,284755528844462396549617623062),(1272,123707272953910),(1273,11812552863),(1278,1121511768487010418),(1279,8338874179505261527154),(1280,9334894774494520754291),(1281,129758144315579),(1282,10671571094),(1283,136904701567180),(1284,127008022716566),(1287,3416411),(1291,12765664863547799822362),(1293,12802558334100885135386),(1294,15704768542),(1295,127005875323022),(1297,1134992872366907451),(1298,134150553231474),(1300,64987289796530653948436616),(1301,19647110820264355939139598),(1302,8265123215508995563547),(1304,118211795427475),(1308,129206173802669),(1309,138554371612844),(1311,3039553),(1313,968376734893449369),(1315,37783211994006760236449824),(1316,37783211921949166198521888),(1317,309520072027714081350872203293),(1318,3039543),(1319,13288718417),(1320,102816753819802),(1321,571983612040409045366091284506),(1322,4612172457219889520669),(1323,1058472919582457970),(1324,26296202859679909463449626),(1325,9298275992726473170974),(1327,6936818044912748806259),(1328,517286689366230118061172669833153459150879),(1330,128655344058510),(1331,32039338462675541940060166),(1332,1116976274834137143),(1340,129205167063182),(1341,34758831188952601950732314),(1342,819742001720664094),(1345,309519768837001462063827255318),(1347,12684992654),(1348,11409891470),(1349,11585073225236054728730),(1350,1396207697464320022),(1351,7785363769252576936051),(1352,103366643654770),(1354,118761685852310),(1356,68312278770055771986509938),(1362,13960298655),(1363,972895727683526770),(1366,136351858401432),(1371,1121511768352768114),(1372,12987016787981636993041),(1373,986407080079573106),(1376,129207314809030),(1378,1121499123700424818),(1380,3579078226246335963158),(1383,12987052816778924843040),(1384,1058473471284396146),(1385,100617461899411),(1386,27808651491856696322809878),(1390,6899902032168378056819),(1397,134702725243050),(1398,29319698112917294823981078),(1399,29319698112917294823981070),(1402,127008023134358),(1403,12765709902292852490266),(1404,1040449723704696946),(1405,1013413832088191132),(1409,1139539913509396685),(1412,12654984380961251581974),(1413,842266049722392718),(1414,37783211921946417352228890),(1415,16926990841650492131721238),(1416,26599578080272879938953242),(1417,1418687215110324256),(1418,1116992773347090489),(1419,13556654151),(1420,127000640020519),(1421,1121520566325100658),(1425,10551929453568162258970),(1427,1117015863494377505),(1428,542278793642921171429886263318),(1430,537320986753730234229943689230),(1431,139100771557490),(1435,1916992),(1437,777502511240898437642916806682),(1438,73752592536779443454320793),(1439,1589803657770450970),(1440,11585118263981107462186),(1443,128657893761120),(1445,15503917271),(1447,127005405561001),(1449,1058472916428152946),(1450,37783396492986989851140125),(1453,27808651527870649867649046),(1456,12618482751613226860566),(1457,284744042757759830836367278102),(1458,309521584070549411513952895005),(1460,1135036313882042570),(1462,118207567044691),(1463,129207314038848),(1467,76472675473257231524511897),(1468,13023811161199300812814),(1469,968391028141899890),(1471,824250001945419890),(1476,1445719259778662482),(1477,111838699131638170830815282),(1482,103366643630194),(1483,14429937823),(1484,222108463186019),(1487,1819510327235371014),(1488,127008761258150),(1489,309521584070553915114050027549),(1491,1121530463204606041),(1492,29319845686869884500394006),(1493,63475173277808086433841299),(1494,12349530271),(1495,96718677800186443045756969),(1499,11585253399457786454071),(1501,846816880043695580120248672326),(1502,136904701427881),(1503,9150593986729276547159),(1505,136904701657289),(1507,11806479192865622130720),(1509,11806479192865622065184),(1510,5030592235064020652215315697631264),(1511,1117015867252408409),(1512,1040434330541932691),(1513,9150598470542459920441),(1514,15975443353523980795952),(1515,960671696029296940649682370594),(1519,127004935708817),(1520,309519770017737215563647942678),(1521,87421711761553),(1526,129204227285134),(1529,127007553306825),(1530,37783396492999085485949016),(1534,123616834470152191827386402),(1537,10551929453568162258958),(1539,9530122315),(1548,129206576586950),(1551,29319808829428677921341469),(1553,76171477324280667164786838),(1554,102815948218510),(1555,12987052816778589241376),(1559,9298140883638609731611),(1560,127008022683795),(1563,12618090910408166268950),(1567,103370832332375810365915223),(1570,470969905621178990970151087914569603039238),(1576,2398324455051618361358),(1584,15704965174),(1585,15436529718),(1586,15772262545),(1587,129205167079578),(1589,309514329630138468605683433504),(1592,1466519),(1595,102816485294234),(1596,128658296979510),(1599,100616522113121),(1600,1135011021960126620),(1605,127005942538390),(1606,1196174),(1607,16644890770),(1608,11806208973588706598929),(1609,65288783368158364753354897),(1610,968376734960574611),(1611,118208171532312),(1612,127008761372838),(1614,129207784661162),(1615,111829918476942290041921591),(1616,11437499272096421175334),(1618,127558852731046),(1619,100616656527502),(1623,12349530278),(1625,981868287690743863),(1626,12617969311018801094687),(1630,1013412731167154326),(1632,26296202859679909463449614),(1633,986391134678106271),(1635,11812552850),(1636,1035907086716248113),(1637,103366643810474),(1641,98967590600768),(1647,102816753819818),(1648,12416532649),(1651,1058472916629209118),(1654,139103993348269),(1655,102815948292238),(1657,1013397337601654926),(1661,657604714795638809),(1662,103366643630231),(1663,1116994974383554617),(1664,129207784521915),(1667,65289410557456870878118033),(1670,9298167939323516395550),(1671,968389379210002462),(1674,136904701657257),(1675,126456119107681),(1676,9298167934925336166493),(1678,129206643695786),(1679,284752808613717738307371589654),(1680,29319845686888028321480733),(1685,129207717552273),(1686,37783211921949165929889821),(1691,515043205641529215043431448602),(1696,12349530258),(1697,100615985488014),(1698,11806208971939439173661),(1699,1135036313881641130),(1706,981871590655615127),(1712,1117019716348993704),(1717,8670951602728899690652),(1718,12987016787981905428497),(1723,127005942538418),(1725,1040418382992457758),(1726,11437499272096421175318),(1727,1022419932166848682),(1728,1139513522210095258),(1730,103366643785875),(1738,7896044219949998620695),(1740,1008893188151312417),(1743,10588822941716789379103),(1748,136351656575033),(1751,15033262176),(1752,15705309280),(1753,15503655095),(1754,1765467133854670854),(1756,8486213926217247629345),(1764,138554237534395),(1768,8301958157414907936913),(1769,15704719384),(1770,6973711525362110013470),(1774,111829881506892948957519927),(1775,9298212975316300472413),(1777,1670871199909281824),(1781,299616249518986732075724759071),(1785,128658297012282),(1786,83570400698401),(1789,981883686357368922),(1791,1134992875521319005),(1792,1053965468711075873),(1793,9298140900131283918875),(1794,136354945843415),(1795,124808999657623),(1799,86446239585456102966550550),(1800,127008761004201),(1804,7896044216647773003834),(1807,87421711753363),(1808,100616790859927),(1811,8634085111984552419361),(1812,8043618171438351753274),(1814,8486484144393913065499),(1815,12550856883),(1816,138554170458236),(1820,8265082709507742761102),(1823,981871590654828571),(1827,2535581004225145997741678519263246),(1832,1008926173902356513),(1833,1884306),(1835,1135036313882026131),(1840,981871589849776161),(1843,64986551913254707258335368),(1844,945838393240854617),(1845,123155906789409),(1852,124807120396443),(1853,11806974655895244832800),(1855,1008892085954682913),(1856,1116992773749678110),(1859,1040451924875935949),(1861,309512515282083774287235506190),(1862,15200680102428179562528),(1863,15503646777),(1864,11806956639297712128032),(1866,10551803340134145040398),(1882,129207314751630),(1883,128657491804302),(1886,127008761233591),(1888,215419400557778545337688121373),(1889,284752505349182113926925770778),(1890,12765664862997775466522),(1893,819738700904136727),(1894,11437499272096353927190),(1896,128658297323616),(1902,129207314825370),(1903,12987070831177367224352),(1919,11141234737),(1920,26297162157928485549760526),(1923,123155906756641),(1925,1008923974476628057),(1928,129758144512187),(1933,10738720915),(1934,12282224791),(1935,2535585955985303143781221217329166),(1938,15704399936),(1940,8043465012764586795031),(1941,7505105637502890508614596360028190),(1943,8043600154838469697559),(1947,96718677800160054364004384),(1949,86871082672158),(1952,1135009371148263485),(1954,14698143808),(1955,284753715308100463677694885914),(1957,10738720832),(1958,138553901154417),(1959,16913318012),(1960,15436767387),(1965,1008903634921177121),(1967,64475265903537215234865257122017591328),(1972,284754017687192385712879280150),(1976,4543710409148386094868209466605594),(1978,86871083188257),(1979,916113412467674390415538610231),(1986,309512515282083774287235506198),(1987,129207314342035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc194869903a1 0x39ac783801f02de 0x7e449b403792ae 0x53c00380191cce) (w 0x46c06180950092 0x3c1c00f816f03a2 0x12601b89571cd6 0xd7c00382710b11)) (q (w 0x30c04a8d070032 0x7442818a290236 0x255c01b80490072 0x7c0b78f071cd6) (w 0x16c51481ca8033 0xde00c816f0072 0xc9401b86990395 0x17a01bc01f02de))) (q (q (w 0x19340e580c304e2 0x125c00f816f006e 0x6c48a40378032 0x20429480f5012e) (w 0x118c1f8808b011a 0x7c0b780c31462 0x1e8a00dc4970c9a 0x6400d81c90a82)) (q (w 0x6c0e34037806e 0x2c200dc019006e 0x125c00d817304f2 0x65a00dc01902de) (w 0x6c0b8801902de 0x6400d85df07de 0x1b840bd87fa806f 0x1ec0bd8d0e8073)))) (q (q (q (w 0xdc2e08dd10102 0x9bc01c801f0236 0x6c2ef801902e2 0x12457a88628093) (w 0x3744040807b0b6a 0x46c01d80370b82 0x5c42ef826f0072 0x6600c801f0036)) (q (w 0x6e301817f1d01 0x325a01bc0fb0031 0x1fec65e82cf19f6 0x5bc00f8019192a) (w 0x1c8c01b829a8073 0x32543fd8039083a 0xde0b7801f0032 0x31c22382f102cd))) (q (q (w 0x7c00c816f0276 0x6540484039806e 0xe452184ad053e 0x5bc00f8019006e) (w 0x7e0e5845a8033 0xde233845708d1 0x1f1c5f1811512a5 0x21947008e27031e)) (q (w 0xd8468f40398a26 0x1261eb851507a6 0x16e01f80390265 0xaec22983730a39) (w 0xac202fc4e5056a 0x23fc4e48c03001a 0x4e454540678172 0x19f44db80e1026e))))) (q (q (q (q (w 0x1ee6be86b90d6a 0x219401c891f11b1 0x229435888948123 0x217204bc7bf10b6) (w 0x2c2461b409d8842 0x3862d18ede8143 0x1a340e1891d0a75 0xba07ac911021e)) (q (w 0xca446440fb82da 0xcdc22840d181a2 0x4c648e866313b6 0x4de4218be110a9) (w 0x4e61fe84d70e0d 0x211209dc2e30ef5 0x248444a4137826e 0xb619d802c829b))) (q (q (w 0x19c155414f9afa 0x2ff45e583a10d96 0x2d6a0b3c31504ca 0x11d43c7416d8206) (w 0x7946b0418f979e 0x2d6a0cbc52f032b 0xff408788c700aa 0x2efc23a84730172)) (q (w 0x227a0f2c00f13da 0x53c5e541ef84fe 0x53e36a86bb0cd2 0x183a0ffc91f0fd5) (w 0x2e476642078892 0x8c6013871e8457 0x8ce23a880f179d 0x1f643f78e8103fd)))) (q (q (q (w 0x9be05c867283ff 0x20cc43289731099 0x4bc49c4279913a 0xa461488db4825f) (w 0x1ed214ac9150a51 0xc545aa842f01de 0xc4463834e8537 0xddc1d183f908ea)) (q (w 0x2d6c5648ad50b16 0x322a018c4d91752 0x7bc451429f88ba 0x23942d988de83df) (w 0xb3e0d6838e8563 0x9ec060811d1755 0xd441a042e7882e 0xbc64c18c0285d7))) (q (q (w 0xa7e0f38409053d 0x2a2a197c313085d 0x21ac41c88eb062a 0xcee0528a52866f) (w 0xd460528a8f1cd1 0x3e143c882c30479 0x8f6488868b136e 0x8f21a9c315085d)) (q (w 0x8f608783150676 0x2a621aece291745 0x224c0ed836b0506 0x14c40e189d908d6) (w 0x3a0e1c8cb116a 0xa0e05280b906d6 0x43c1418f850385 0x36407b41c3859a)))))) (q (q (q (q (q (w 0x62e0c5800e81b3 0xe4c1eb89db187d 0x241c1f28aef0d1a 0x1eb21b9c3fd021e) (w 0x22cc57685030156 0xb347b8437788d6 0xe564f6847504ca 0x9ba1d3cd3707a5)) (q (w 0xfc1d743b388ea 0x241c4888971075f 0x20e419b86c30cce 0x6e464c4337821e) (w 0x9d613a89b2876f 0x20ea1e5c1bf1d79 0xf2a0e1c8eb0386 0xa7a1eec36d15f2))) (q (q (w 0x240474843e59c0e 0x11ac5a5884087d3 0xfc4747891e87e3 0xfe6429884f108a) (w 0x12c297858d143d 0x3a202c299032a 0x24742ea856907fa 0xd0c36586cf0ed2)) (q (w 0x215412985eb1d1e 0x1014326852b0eea 0x214c42783f9032a 0xfc57743f99086) (w 0x102602583e4880f 0xfc47f8703053d 0x43c1a189190d96 0x3bfc025878a883b)))) (q (q (q (w 0xa3c161841d04a6 0x238c0f38195037e 0xc3c19d86128843 0x93c1208697040a) (w 0xb0c20e82490496 0x15ec2dc81bf051e 0x15240f381950a5e 0x1e1c45f8811021e)) (q (w 0x2f3c09989108497 0xa7c1f280a5001e 0x92c45781950096 0x11d45a5800e8677) (w 0x10de48f83e588d6 0x3a3c20e82530efe 0x72c0608574888f 0x3c05289490ce6))) (q (q (w 0x10245f6829f194e 0x65429784470096 0xcee1fc84210676 0xb0c5158351123d) (w 0xd4601f8805051e 0x287c122820b0689 0x227c3be825306a2 0x3fc02e434583ce)) (q (w 0xf442fa81cb0136 0x37ec099815b1c1e 0x2fb45df80a50b1a 0xa7c50f8ca7048a) (w 0xd14204804b001e 0x22544f181e7032a 0xcee1fc833b1146 0x1072125c4050495))))) (q (q (q (q (w 0x19343c682531d1e 0xfe4125823d080a 0xb0c30c424b8676 0x18dc12e85bb1aee) (w 0x1da43af891d0bae 0x2f2c36586cd0d9e 0x229412983150bd6 0x1014326852b0efa)) (q (w 0x92c451889f032a 0x1a5a125c3f90676 0x1e1c48c85b9049e 0xc3c025803f0af6) (w 0x10bc05483e30622 0x22fc0a188e31b52 0x152441a884f1022 0x247c42240a98496))) (q (q (w 0x93e1f8885319fe 0x1a4c48383e71221 0x99432c86a10e86 0x2c3c1d789188677) (w 0xc3c19d82c914b2 0x152412983a10622 0x79219dc265021e 0xff413782170b9e)) (q (w 0x20e413288b3001e 0xdb4527837683cb 0x12c48981e51696 0x2374318833b0f16) (w 0x231c40c8839066e 0x93c08785b30a92 0x31120f2c24b0152 0x10405984d51362)))) (q (q (q (w 0x19cc00887150086 0x3c4f68c2706e6 0x1fcc11083e11696 0x152416686910c06) (w 0x247a1a2c24f021e 0x1dfc13f818b8316 0x60441543518ee6 0x1e5400783950172)) (q (w 0x23fc4d38911014a 0x246436586d3007e 0xd141a882530686 0x606127810f02b2) (w 0x256c3da809f0a95 0x19cc1d3828b014a 0x112c00789ed07fa 0xb3458a86910442))) (q (q (w 0x2d8a1a2c10f0586 0x2d2c3ca8221014a 0x9bc48f882a86a3 0xd141a8800f072a) (w 0x43c0f281810096 0x56405485b3049e 0xb340c541818496 0x227c44a882904fe)) (q (w 0x60612581811146 0xcda0c5c69b161d 0x8da0f2c8530c9a 0xa4211bcb4b06da) (w 0x42422a801308f2 0x2e43048cb5021a 0x8dc00783fd1646 0x1b2c47f89c90dee))))))) (q (q (q (q (q (q (w 0x1524129834312c2 0x38c22a40138fee 0xd8400783fd0172 0xfbc02583d3068e) (w 0x208467f80130eea 0x92c0c080a903ca 0x137c0598a668027 0x26c401a89111d8a)) (q (w 0x10436586cd11fe 0xc4c0298c910086 0x94c11b87b5001e 0x180c3f98c610292) (w 0x16cc08781e5059a 0x125c132818a81c7 0x299a084cb4b0442 0x26c401a8ec509be))) (q (q (w 0x10436586cd0166 0x14c6a289030086 0x1dcc3da82530626 0x3b0c08787f30292) (w 0x16cc0718109001e 0xa6c4f840b3821e 0x3c1b083fd06aa 0x2cc025834712de)) (q (w 0x2a40f28013021e 0x35f2009c1810496 0x1b2c11b89c91102 0x227c129834313c6) (w 0x193445240a99052 0x12c1a388811506 0x20a416680a90efa 0x60400988431146)))) (q (q (q (w 0xb7422e40138496 0x3c1c0f3804b1b66 0x2ce0ac80a992ae 0xe4c37e804b16c1) (w 0x1c246be84bd0d72 0x2cc07386910172 0x39444ab814d07fa 0x3c0ac83df164e)) (q (w 0x2ce00980190306 0x1dd2071c16f04d5 0x3040584109880a 0x177c10b825d13d6) (w 0x16cc0ca84050a56 0x56409680e30212 0xff4059817b02fe 0x2c60098019001e))) (q (q (w 0x3063ba82270f2d 0x19346be8a4d122d 0x99400c800f0036 0xda414a401b81ce) (w 0x12c1d383d308d6 0x304087801b07de 0x39c05c803d0146 0x5bc0ac83fd0162)) (q (w 0x5ec0ba817f001e 0x6e05980130032 0xa9473082270f3d 0x5bc0bd80b30036) (w 0x101a009c1590026 0x6e5a5844b08d6 0x6c28183d71831 0xecc0078b4b06da))))) (q (q (q (q (w 0xb443cc85b310ca 0x216c42e82191046 0x77a058c83d0876 0x25c452c868b0c2a) (w 0x219411b800f04de 0x86441182650b66 0x20f421d885b0162 0x2ce00982188163)) (q (w 0x16cc1fd805910c9 0xf440c381f7013e 0x255c42e804b09ae 0x1ca202cc4d11e0e) (w 0x1aec0ec890d058e 0x16cc3a18319042e 0x21b42f58f770ea6 0x3b141c980590c9a))) (q (q (w 0x39c13287091bd6 0x3c11483fd0166 0x21ac43380b10032 0x217c42d843b107a) (w 0x15240ac80130ff2 0x166015871e8027 0xd844ef409f8286 0x322c4ea80a50796)) (q (w 0xcc0c7891f0586 0x16cc158800f115a 0x43c11e878f07ba 0x4c04f87c312c2) (w 0x27c0648960813f 0x193415840b18026 0x27c06480b1047a 0x1f0c4f1409f8026)))) (q (q (q (w 0x18d204fc09f0026 0x93c42740b18096 0x4c064809f0167 0x3d41b58bce8183) (w 0x36a44ff828301aa 0x238c01588af106a 0x4c29880c9013e 0xdaa084c0c1021e)) (q (w 0x198415d40c38186 0x135455c83110293 0x231c2b2878b05d6 0x3f20c0c8b31032) (w 0x233c04a81a50662 0x2d4c18a83130386 0x179a0c5cb150586 0x97404a81a501b2))) (q (q (w 0x62c01882f5119e 0x3c0c08c6513a2 0xb241628b150186 0x43c2bd81590586) (w 0x1a2c4db80c91166 0x244447f87150d96 0x27c41c82830e4a 0x4c29881090182)) (q (w 0x1e2c632835e8063 0x9741298ba11026 0x2764587834303b6 0x244447f86cb0062) (w 0x27c29888390506 0x424060810f0026 0xf8402586028063 0x43c4888aed0266)))))) (q (q (q (q (q (w 0xa245eb82ea81b3 0x2bbc39080410daa 0x20b43b983e11572 0x1abc59f40418fe6) (w 0x4ce2e2824d184e 0x4cc60f8c930f69 0x29405b80410316 0x3c4f6822101b2)) (q (w 0x20b43fa80c300da 0x2c5434882d505b2 0x27c06482c3059a 0xc408480c1021e) (w 0x27b448f40418026 0x247431040b79056 0x76c346825d15a2 0xa0c4ec897114b2))) (q (q (w 0x3c0878531016e 0x4240188e050082 0x4c06485310182 0x1064b08031813e) (w 0x11ac07a80a505d9 0x20d445788e31696 0x3040bb800e8183 0x27c00988af1b52)) (q (w 0x3182060c041021e 0x247c5a340c3859a 0x4265a5846b0186 0x2dc099c27f168d) (w 0x1e3c084800f0186 0x2de018809f0182 0x104087801300b1 0x16cc05885c68183)))) (q (q (q (w 0xd1c061803f1232 0x237a058c10f06da 0x2e42d98f850c9a 0x2c400780c318c2) (w 0x10405b80c10f1e 0x3a018c09f0062 0x14c444a8e0504fe 0x278c451889f0192)) (q (w 0x4c04f80311052 0x3d2020c2190063 0x3814007847501b2 0x324298828310ba) (w 0x21ac41e885b0026 0xc4020882310ce 0xc601888671e4a 0x802020c1e714c9))) (q (q (w 0x14c45688ba1087e 0x4c3e1409f93a2 0x10602580408163 0x60c0ac846f115d) (w 0x3060588031016f 0x38c020817f0861 0x56411480b10182 0x2532058c03102f6)) (q (w 0x3062988ced04ea 0xbdc126825f0779 0xc545d7897f0f22 0x1b2c0b080c103ee) (w 0x1ad44e48667136e 0x76c0f186090d72 0x1a44632809f03a2 0x255c457814d114e))))) (q (q (q (q (w 0x3c1c1ef8b271ca2 0x8a40b7857b0192 0x2e40c1801302b2 0x6400780b101ce) (w 0x38c11440b18062 0x1e9a061c17b02b2 0x16cc06cc0db044e 0x5ec05880b70186)) (q (w 0x564018822902de 0x30432840b18026 0xf6c632809f03c6 0x324783895710ba) (w 0x4c0ac822902de 0x3c9401880190162 0xad2009c0b110ce 0x22476e403182fa))) (q (q (w 0x79c4f58a8f125e 0x2247c381be8113 0x4c04fc1950113 0xfc1fb81d48163) (w 0x1d4408e8eb5099e 0x3c05c804f0f9a 0x1c941c284d1089e 0x214c41c88b304ca)) (q (w 0x2e409840b7873a 0x13e401f8eb48183 0x20ec27e87b51d2a 0x304410883517ea) (w 0x2b3c39087190d26 0x1344227800f08ea 0x30e1ce8385073a 0x3b0454189bd0f81)))) (q (q (q (w 0xe14227800f0172 0x2114415869104ca 0xe7405880b70186 0x2d4c76e40b18026) (w 0x2c452b81bb082e 0x864058c013073a 0xf5c07f801a816f 0xdb44e2849b0e8a)) (q (w 0x2c4200dc39d1696 0x2ca407f8aed162e 0x6c00784750172 0x56405b8823013a) (w 0xe74058885d10d6 0x4c0588b6f0026 0x23b440f8bf28037 0x2de1ce83850163))) (q (q (w 0xf3a00dc0130036 0xe12061c36907da 0xe7406180f58ea2 0x6c4ab8e6b0026) (w 0x13cc011410982b2 0x4240ac82290263 0xc200dc0130036 0x6e2018c8bb101a)) (q (w 0x3502084cc990c7a 0x8aa0b0c1e7051e 0x272403380ad173e 0xd041d086cb0216) (w 0x167c0a4406784ca 0x1c8428d863b0752 0x11d404840ad8ece 0x16cc1184091915a)))))))) (q (q (q (q (q (q (q (w 0x3c39c82cd0122 0x14bc0cb8c611c0a 0x36ba048c0130036 0x2cda0a4ce010306) (w 0x2bd2048c01b0122 0x42620881091c0e 0x27520bbc01b0e71 0x247c0df80330586)) (q (w 0x8c432887710b66 0x244084800f08ea 0x6c6d881770026 0x39ac17381d08213) (w 0x2440ac81091e0e 0x30c40df41098026 0x146435982ae8303 0xe2465284d103b6))) (q (q (w 0x2bd405281810706 0x9f4208846b059a 0x31820c0c4291696 0x63e084818b8036) (w 0x3c0c7827f0461 0x2440bb81090302 0x52400d8db10026 0x2cda048c1590036)) (q (w 0x2332048c0910036 0x42627684ef087a 0x65a0a4c64d0121 0xfa474a41778036) (w 0xf4c01f8961131a 0x207c476811706d2 0x4c048801b09e6 0x171c1c641818292)))) (q (q (q (w 0x8c401f8a530b66 0x79c532804b0202 0x6c08b8961131a 0x7a0c7c1490026) (w 0x6040c7819791f6 0x2cdc0a4801302ee 0x10406d41818036 0x1fec0bd80e30b66)) (q (w 0x60409684f311f6 0x6c009815902ee 0x12c4d140418122 0x38e020818a81b7) (w 0x1e3a096c01b12c1 0xac20bbcda9059a 0x2e409681771506 0x14bc702800f01c6))) (q (q (w 0x4b600d81490082 0x4265a5810905c1 0x240c4b081011319 0x11e41b24181822e) (w 0xaac65a84550dce 0x13240d8800d07ee 0x272437b80ff0c12 0xc5436589030312)) (q (w 0x258439c82b11e6e 0x2e40bb818109e6 0x4b40718109001e 0x6c00985490292) (w 0x6c59b80410122 0x1d7c365833c81c7 0x1ad44e485eb062a 0x1e3c4b08d7d0562))))) (q (q (q (q (w 0x3c05c8177007a 0x193402080e70032 0x2cdc00d809101c6 0x19340cb403d8036) (w 0xf40ac822909e6 0x4e009809101c6 0x246433382490869 0x7741de403d920e)) (q (w 0x272447e897d05f2 0x246009896c8083 0xf608782cd0079 0x10e412140e384ca) (w 0x1b2c1a1824906f6 0x2344071803f0082 0xc44187857b117e 0x75c08782cd085e))) (q (q (w 0x23f4211404184ca 0x135413b40e39392 0xd0c2e28bfd0a36 0xfc07186cb0e2a) (w 0x202423f8483007a 0x1042da891f116e 0x994166842f061e 0x75c0878d1718c6)) (q (w 0x4c048892d1252 0x1061298432807b 0xe14209846109f1 0x9fc485800f1ca6) (w 0xb3411885b5123e 0x2c0c4968d1718c6 0xf4494839d0a6a 0xf600988270026)))) (q (q (q (w 0x1e42071c2130cb1 0x23f44d8875f14c2 0x42618a86cb0d9a 0x8542b582d90365) (w 0x424524882d0052 0x3c7c4d68353161a 0xc542f5810f09ae 0x5260098014825b)) (q (w 0x24b40a4812d03ad 0x395c729412d8026 0x14d44b68f4f025a 0x24a42bd803d0026) (w 0xf4718812d8026 0x4b436d403d8026 0x9a401841498026 0x42c083837d016a))) (q (q (w 0x145c5418a490d9a 0xb3479b835309fe 0x17ac68b8c7904ca 0x37cc01e83150292) (w 0x4b47688013025a 0x19347a740318026 0x1cb201ec0310026 0x295419a40b5862a)) (q (w 0xa64025839300d2 0x2d42df8cc90356 0x395c2da81d70f4a 0xb6c6318e5301e2) (w 0x18c429a82c3059a 0x13a205ac827125a 0x86c387810f0202 0x16ec1be82ad0472)))))) (q (q (q (q (q (w 0xeb447e891d0c32 0x10ac36586cf0a7a 0x145c5e38a49148e 0x25b418a8551016a) (w 0x144c01e892d0bd6 0x4c2ee80130062 0xf663f82be8063 0x2d65f68ca71299)) (q (w 0x8e56784d10045 0xa1c12682510005 0x26dc36587911796 0x24442c5868b11fe) (w 0xe08783151f0a 0x2f1c5e5807503d9 0x26dc365879105ee 0x43c18a868b11fe))) (q (q (w 0x18fc268863880eb 0x121c2f285330bd2 0x26dc3af82f504ba 0x2db476f41018822) (w 0x23fc50787150972 0x24a2096c4d70d16 0x18a0a4c64d1a2e 0x81401b892b063a)) (q (w 0xbd417b803f04ba 0x29447f88fd02ba 0x18e19f89030d96 0x23445fe85c30859) (w 0x1620c5c8b71012 0x1b2c1a1818b0b6a 0xb3434688ff123a 0x122428486488317)))) (q (q (q (w 0xfc01b897706ce 0x62c0ad815d014a 0xc3418789ab0066 0x43c413855100c6) (w 0x3ea019cc63059a 0xcc007823304fe 0xc449681591252 0x244087801318c6)) (q (w 0x24b40a481d70c9a 0xce0098f4f0026 0x318c16183490079 0x1a4c118827f123e) (w 0x24a401184750e42 0x209c3f2800f0c9a 0xc40198013125a 0x2622011c0131e9e))) (q (q (w 0x2a541af40338526 0x18c432840378a06 0x113430e403d8046 0x98c37a85710806) (w 0x299c144817d097a 0xbdc26e84db0052 0x1b3c47e8581123a 0x2c5e386cb0d9a)) (q (w 0xaf4483870b0586 0xc05280750e56 0x9ec2da88b71012 0xaa42a0806d0056) (w 0x209c0878551062a 0x2dec10f835e8007 0x3c24b88b90322 0xfc05280b90d36))))) (q (q (q (q (w 0x318c1668e8b1f0a 0x75c496803d0006 0x8c04880310026 0x165c04181be8007) (w 0x162c33382050e56 0x35476e80ff02b6 0x270a005c39d014a 0x18e07f8029807e)) (q (w 0x9ec2768c230bc9 0x2c3d98385082e 0x3fc080400b873a 0x18c59140758b0e) (w 0x23fc03a800f0312 0x318c79b86cb0d9a 0x209c496803d0016 0x8c31883150006))) (q (q (w 0xe01880130122 0x135c0378c0715a9 0xc00985dc8017 0x60c00989288007) (w 0x16d40a140238006 0x1a2018c013126a 0x1ef43e28db911de 0x5d40bf816f02b2)) (q (w 0x16d4078871e807b 0xc0098023007a 0x16d4018805880c7 0x4c0318023007a) (w 0x34ac7ba40238006 0x24a401e85b5104e 0x4c0ac81830046 0xe00985dd0006)))) (q (q (q (w 0x8e16482510685 0xc65f68ca71291 0x2aea01ec5b31019 0x6fc1db4059893a) (w 0x3cbc483879680c7 0x2d2c3ca849d007e 0x29405c80ab001e 0x2d2c247862a80d3)) (q (w 0x31c42f3406f8a92 0x3cbc1da407581aa 0x2bbc28e810f0e42 0x3ee27087348123) (w 0x2b046cc80810715 0xda41c380c31dba 0xe740b78751023a 0xe445640819f0e))) (q (q (w 0xad46b680448073 0x16002817d0cde 0x1161fb84d103a9 0xd9c2818185006d) (w 0x4445cc403786be 0x215406e884e8187 0x1fc2080c8430eea 0x1f7c3b787eb01ba)) (q (w 0xe5c1dc84c481bb 0xeec55241499d0e 0x5661ce858f128a 0x2c4a0bec8e700dd) (w 0x1b1c452418587ae 0x1aac3d3418b8f5e 0xe74094418f91ba 0x3a058c39d0162))))))) (q (q (q (q (q (q (w 0x296c64f40198032 0x6463ab861a8253 0x65e2958ddd0a61 0x24c20d2cb190981) (w 0x176400c41ab8006 0xc543ef8d0d1492 0x9472941b38fe2 0x10ba0e1c5b50373)) (q (w 0x28140cc80ff1356 0x3c48580c7133a 0x70c468827f123e 0x6ac4b68929009a) (w 0x6ac2ee83ab059a 0x6660cc839e818f 0x1002063c0c71259 0x2a9c3ac41d5814a))) (q (q (w 0x247c13f846b001e 0x31c49481b9059a 0x6ac1d581ab0bba 0x140464640c7925a) (w 0xde5bd803683bb 0x288c07c81d5085d 0x270a07cc2cd0f9e 0xc8a08cc04d0232)) (q (w 0x7564e18977040a 0x7520efc6a50319 0xe7a0aac155030a 0x19340634185833a) (w 0x38b4270803483cb 0x70c46b87830f8a 0x7540eb839f0346 0x220c36586cd11fa)))) (q (q (q (w 0x177402681851e82 0x7942bd82a912da 0x6aa01ac0c70356 0xd649680350756) (w 0x330407f80291269 0x192c01a402994b2 0x14fc29c85d6818f 0x340d880e28347)) (q (w 0x36601822b1646 0x75c07f839d1151 0x119c3c88a8b06ce 0x1b2c052849d11fa) (w 0x2f1c541800f0f4a 0x235c014831506e2 0x99406380350b52 0x3272014c9310bba))) (q (q (w 0xc544c78073040a 0x31c01485b511ca 0x24a44b682650a6a 0x3d2014c9310bba) (w 0x142c1d04073873a 0x16d40eb893509ae 0xe12071c5dd062a 0x3d3207ac39d16d2)) (q (w 0xa407a800101c6 0x31c49485dd1262 0x31aa000c96d0a6a 0x135c28588f90b7a) (w 0xa62da88d7062a 0x29447e8bb71409 0xc545e38a830d96 0x75c01481b881c7))))) (q (q (q (q (w 0x24a42ee81590363 0x14d4063896d0002 0x409789288003 0xd432780010756) (w 0x3c02c87a48003 0x16605280b90156 0x56c22182d30f89 0x131407f81bf09a2)) (q (w 0x22dc404839d0b0e 0x132c01f8044825f 0x1161ce89c31dba 0x2f2c2858bfd00bd) (w 0x276c3658715058a 0x56c34688ff1206 0x4bc007804501fe 0x16d440488b700b2))) (q (q (w 0x9c7294059862a 0xbc01a80f500b2 0x1660638f4f0002 0x3c1eb821f006d) (w 0x2c591851b014a 0xfc34587170f52 0x43c49984cd02d2 0x1640eb802909ae)) (q (w 0x24a40178f4f062a 0x4063896d0bba 0x432780348003 0x55427383348003) (w 0x38201bc04d0232 0x16678587a90596 0x3d3c18a80370361 0x31c494896d0bba)))) (q (q (q (w 0xd432780010552 0x60c1d589308003 0x193c00089290bba 0x3fc0224001806a) (w 0xb2c1f540359646 0x3fc4db8b3a806f 0x22d401a80450d16 0x216a063c86d0fe2)) (q (w 0x1e42070c85d0272 0x19aa08cc9711372 0x165c2c883930b32 0x1f6405c80e0825f) (w 0x3864057813681c3 0x4de422800f0f2e 0x1bfc16580af0fa5 0x19e209cc18b0f5e))) (q (q (w 0x66408b87cf185e 0x22d445283fd0272 0x1bea09cc26510da 0x6643cc8ecb08ee) (w 0xe8c12a41558f72 0x146c0d181b51ebe 0x1cfc365875d096a 0x23f4089870b134e)) (q (w 0xbcc0ab86c30d82 0x55418a812f040a 0xff407d857b09ae 0x4be09c88548227) (w 0x300c115837b1795 0x23f433386630d96 0xcfa09cc6c30d82 0x3fc00b41598caa)))))) (q (q (q (q (q (w 0x2ce059883c802f 0x7fa0c1cf450fb1 0x62e3f787e108ea 0x1343ac81231385) (w 0xe14227800f0316 0x7fc3f041a3873a 0x28240668c8c8363 0x2d2c23581b1009a)) (q (w 0x3b2c02489ee819b 0x24fc0cc82230f32 0x217442d84750022 0x13415487f910d6) (w 0x1bf403884e28093 0x28140528d7d0d72 0x1d640cd8025022a 0x66411185ab073e))) (q (q (w 0x2252038c2a9001e 0x17141d0411583de 0x1f342128bcd0626 0x4541fe83e5179e) (w 0x9fc3e641b1801e 0xff40d886770516 0xcba08ac00f022a 0x45445987c10782)) (q (w 0x3c0c5804900e2 0x2cc0d185490af6 0x33415480010036 0x126000801b0552) (w 0x1c602482370001 0x1fc40948a3f1e6d 0x3c09887df0c9a 0xcbc3d840b38fde)))) (q (q (q (w 0x1f6405980b11c7e 0x400d87ef0fae 0x122059c0710092 0xd7442a40cd8c9a) (w 0x6143db80b7019a 0x214c05980490002 0x1ec7b440cd907a 0x1ee405b847d10b6)) (q (w 0x6745e987991d96 0x3c4358f4b0342 0x193407c407b8552 0x193447540f981c6) (w 0x3e60c280e301f2 0x193446780fb11d5 0xb3445183fd0332 0x1ec05b80f914d2))) (q (q (w 0x405980cd04ca 0xaa4038800f0092 0x1c604081c08093 0x91410282490cf5) (w 0x30c53d407b848e 0x99403d81db0b06 0x1741c0829c80f7 0x17604a8b770662)) (q (w 0xe9c1f6850907f5 0x5bc2e9805d01fe 0x17604a804b0032 0x26dc393811105f1) (w 0x32842c186b503b2 0x91412181db040a 0x2ec03d830d00ba 0xff40258265014a))))) (q (q (q (q (w 0x296c0d9405d8032 0x1f7c050805d0fde 0x1f8423a83db00e2 0x15ec4ab8f071cd6) (w 0x29f402480190a92 0x1f643eb82a90fde 0x176000801b0fa2 0xc542ec873f0295)) (q (w 0x19343f787f10252 0x6409887df00f7 0x1f6415487ef14fa 0x2c403d82a48103) (w 0x1f5c3ec805d0102 0x6c15487ef14fa 0xe7c02480190002 0xb2024c04902de))) (q (q (w 0xb6690851b127a 0x1444d9808d0379 0x33b439d81e31312 0x400d8ce70a62) (w 0xba4064401b8092 0x1242988651191e 0x2d2a00dc01b0002 0x6c0008049893a)) (q (w 0x21740a680370f42 0x6a01bc84504ca 0x281c00d40518c96 0xf7c01a405d8002) (w 0xd0201ac8450fae 0x47428d81170b8a 0x23fc02286cb0e2a 0x20f401a87d707be)))) (q (q (q (w 0x48c5024035908a 0x8408e833480f7 0x1fe442f87d9008a 0x142c47e8e8c8103) (w 0x206040831505e6 0x1f8418a813905e5 0x994063808110ba 0x2040388e6a8103)) (q (w 0x3e1c268807b006a 0x8143d98385004e 0x4028839d0b2a 0x16c402e8071801e) (w 0x113c038405d80a2 0x402e839b070a 0xefc51d8e8680e3 0x174028800100e2))) (q (q (w 0x9dc4f0834080bb 0x11cc23683d90b8a 0x135c01180110a36 0x1c61d583de8047) (w 0x26c436a87150046 0x135c1fe84b50e1a 0x213c42288551086 0x15ec3fb8847107a)) (q (w 0x20602880010a92 0x3d1a050c0e110d9 0x2c63f888a51c06 0x1fac3ef87d10045) (w 0x50c126800c8047 0x8c3f0400d9646 0x2f1c5e582c9001a 0x198c39f86cb110a))))))))) (q (q (q (q (q (q (q (q (w 0x1b0447e8667134e 0x2c418a82f30d86 0x42a4857b0142 0x3c040826500a2) (w 0x2174089885a801b 0xacc49287368047 0x16fc2e282530c76 0x269c365875d1796)) (q (w 0xc5417986c311fa 0x4bc02680250046 0x226c3d98285001a 0x6c6a38d15040a) (w 0x204132800100a2 0x3602e82a9001e 0x8e3f881f11149 0x17c1ff850b00cd))) (q (q (w 0x1c843a181670bb6 0x53c16282c90dfe 0x1f7c401888102b2 0xaa4007889f112e) (w 0x378a058c31504ca 0x135c0cb87eb0a16 0x15242bd80b10232 0xc542958265001e)) (q (w 0x1f8408c88948167 0x15ec05080230166 0x2ce2958265001e 0x96c030855b07a5) (w 0x32344a582471512 0x1634059804d13e6 0x2040008051001a 0x3602e800f0726)))) (q (q (q (w 0xc5425a89b505e5 0x3d1c08787d91a1a 0x1db205dc3fd04ca 0x65c10b87411a1a) (w 0x2ec10285910a56 0x15ec72881f707fa 0x3c6c0ee40bb84ca 0x204006816f0176)) (q (w 0x402e80510726 0xd841ea400d801e 0x1bdc6018455007e 0x146c39087150d26) (w 0x2d6c086834f07b2 0x2fc71c40bb8172 0x2ec3eb804d154a 0x4dc008847308da))) (q (q (w 0x211c3fb85490af6 0x215442284d7109e 0x3c42183fd00a2 0x1c400d8001140e) (w 0x4503800f0102 0x18412240bf8036 0x3c6c47b855b07ea 0x1864e3804d154a)) (q (w 0x1d0c3ec86691681 0x39441fe8197042e 0x99403080230166 0x14ac10287b3017e) (w 0x3c006858f0b2a 0x400d857b140e 0x3602885b100ba 0x2ea40af8043052d))))) (q (q (q (q (w 0x6640e287d700d2 0x1e5c1a08117063e 0xb2c16486d50d26 0x1041298721058a) (w 0x1dd426b810107c2 0x213c42288551086 0xaa43fb8847107a 0x1f82020c01b0002)) (q (w 0xff478040618c1e 0xfc1eb809080d3 0x271401b846b093a 0x41548b4b02fa) (w 0x59c2fb40378036 0x229444a88030162 0x246007889f112e 0x232c472833b0f19))) (q (q (w 0xa140488119103a 0x28468a825b1062 0x18401b800f0166 0x184400085490af6) (w 0x10413283990036 0x14402e800d18ca 0x1cdc0ab80968163 0x3a40cc80ff022e)) (q (w 0x1834317846b0956 0x92412d819f03f2 0x8142aa855b048a 0x271c6328d1d0b1e) (w 0x1344ca817d154a 0x5f4007839906b2 0x6c02080b1009a 0x34632805d00a2)))) (q (q (q (w 0x6640c6405d8002 0x319402e89570326 0x4743dc400d801a 0x60c13280450042) (w 0x1fe442f885d10da 0x340e48051107a 0xd6028803480bb 0x2e408e804f0f9d)) (q (w 0x142a022c7f1008a 0x11602288f9062a 0x2e431d814f0ecd 0x229c45a87e1062a) (w 0x17401a8265008a 0xe14007802709a2 0x166450389f30392 0xe742ca85ad0e02))) (q (q (w 0x14400d80010af6 0x18201ac00d0416 0x31941cc8037806e 0x6c0008a0710c2) (w 0x11641e803500a2 0x2841fe80fb02a9 0x99426b8045001e 0x20f442e886d10b6)) (q (w 0x11601a80510552 0x11cc23683930175 0x3c1fe80110102 0x31944f98a070fae) (w 0x210c02084d704ae 0x211c427884510aa 0x42a4857b0fee 0x3410580510036)))))) (q (q (q (q (q (w 0xf2401b4011806a 0x281c60c804d0096 0x6c000836d02fa 0xde008803500a2) (w 0x1a745ad847300a9 0x764087826f0172 0x229401187f107fa 0x242011c2651196)) (q (w 0x99408c8159058a 0x81c020c315001e 0x3c00685490046 0xdc008857b008a) (w 0x8e0008051006a 0x8c45a80410fc1 0x14400085490af6 0xdc0088045006a))) (q (q (w 0x27240f48a048047 0x2f2c1d086cb01fe 0x91c18a824903b6 0x8c026812f13e6) (w 0x441328037001e 0x1441058035008a 0x3d6c4d24011801a 0x341d5820b12ae)) (q (w 0x3600d864f0022 0xd7a008c40f1635 0xdac008896b0b26 0x3d413087b300ea) (w 0x192c008c5311786 0x4006801b0047 0x360018a5a8003 0x6e3f8831505f5)))) (q (q (q (w 0x2cda01ac001104d 0x9438f40378002 0x287439c81330083 0x14bc702800f0026) (w 0xdc32680350002 0x28746288dd28027 0x1bac037803f009a 0x286a022c52f1786)) (q (w 0x26343a48633020a 0x4a027c00112c2 0x77c0c940138c96 0x11e023816f0a02) (w 0xe7c50e864b0005 0x4e000801302de 0x1c84033805f00c9 0x53c0b3806d0dfe))) (q (q (w 0x16cc45d88ad12a6 0x56416482c5007a 0x8c43278265062a 0x3c1b1811913c6) (w 0xaa450e8003008a 0x4c15880350a92 0x459b896104ca 0xb42de88f880a3)) (q (w 0x6644c684e70a16 0x16cc45d88ad0f4e 0xb607182cb062a 0x6644f183fd009d) (w 0xb445787a90462 0x5dc022800f0596 0x4c158805101c6 0xd44b08265166e))))) (q (q (q (q (w 0x5dc32782a90002 0x258459b805101c6 0x4c00082a90562 0x1163278002805b) (w 0x1102027c0710fae 0x22bc73f8df50332 0x14659b80390b66 0x15602880451439)) (q (w 0x5ac07f85cb14c9 0x99402a804d133e 0xac44b08b37062a 0x4009802d02de) (w 0xdb41d88a068027 0x299202ec04d005b 0x258202fc0a5151a 0x10dc45640678002))) (q (q (w 0xdc39c85b3059a 0x1faa036c0350002 0x1b400180418082 0xe62d9803880db) (w 0xc020800100da 0x2cf2036c64b0083 0x17ec27b84a10816 0x1b4158406f81b6)) (q (w 0x3e144f140718002 0x5243f482cb0156 0x124503805d0f4e 0x300c02180048103) (w 0x1bc47f89a70f0a 0x1b2c36981070216 0xc545e389030302 0x2e445d806d007a)))) (q (q (q (w 0x1c42d98081001e 0x19c0208037006a 0x82002c0010026 0x102c19a85e504ba) (w 0x12c4d1806f0bf6 0x23fc1558b228043 0x23e43658043056a 0x171c3c28bcb1332)) (q (w 0x14164859b0042 0xf418a847308da 0x20400780b91176 0xdc01a80710b66) (w 0x400980670082 0x2f1c00b89028087 0x16c16b4017862a 0x171c3c28999026a))) (q (q (w 0x8645d83150042 0x11cc02182c50009 0x3c05c803d0042 0xd403885b30102) (w 0x4c0338041006e 0x142c74640058002 0xaa413c8ddf11fe 0x862d983150002)) (q (w 0x1f8c3d382cb002d 0x1b405c8021000a 0x1c42d98081001e 0x19c0208037006a) (w 0x3482002c0010026 0x139c28588f90b7a 0x171c4e94017862a 0xe7c05781db0336))))))) (q (q (q (q (q (q (w 0x26340cc87a714ca 0x146bd804d002e 0x4c2d98081001e 0xd401b804100ce) (w 0x4f2002c00100e2 0x278c0a1897109ae 0x104024800f0462 0x19c0388315006a)) (q (w 0x400288d9006e 0x1ea411881688027 0x1403880370026 0x87434380ac8027) (w 0x2f1c5e582c50592 0x1e7406f86cd0a36 0x1f246ff8105120a 0x8645f8811062a))) (q (q (w 0x278c010819900b1 0x13402e800f0462 0x1446c80130fd6 0x4036806700e2) (w 0x36c401a80370082 0x1600080510002 0x17c67940138c9a 0x1872010c04d0002)) (q (w 0x222c3d3818f034a 0x8c44f1403d801e 0x8401e85b30ae6 0x1d7c48e8185131a) (w 0x272447e86f71362 0xd1c36586cd0d9e 0xac439c804d1e6e 0xc01a8177143a)))) (q (q (q (w 0xdc00280670552 0x1432780010026 0x60008055000b 0x600083ab0009) (w 0x24a2002c75111f5 0x6ac03c8013802a 0x463140158002 0x1f8474784368043)) (q (w 0x1f543f587ef0fb2 0xd600a80030002 0xa7a01bc00100f1 0x13401b80419e3a) (w 0x226a00ac015006a 0x90c15e820b04da 0x2c12482c3014a 0x42401f8bcb178e))) (q (q (w 0x394c18a84d71e3e 0x25b42ee8f4f03ae 0x14d407a813b1262 0x24a401080150c96) (w 0xb7c01881ae8017 0x5ac1ad8bad05ca 0x2c02680211e3a 0x3232005c827002a)) (q (w 0x1346a1803580f6 0xa4087806a8087 0x25b42ee892903ae 0x8bc38d839d1262) (w 0x54005864b0f66 0xaf2014c8270042 0x9ec7c38417156e 0xd5a02cc64b0f66))))) (q (q (q (q (w 0x8c402c85330126 0x3d3c49981d680b3 0xfc4b689290bba 0x84325805900c2) (w 0xa402580150016 0x201c72380088053 0xfc38f88051382 0xdc01440098096)) (q (w 0xb7c05a81ae80b3 0x2eb40928f1b06b6 0x1343d98f1d02ca 0x1d6202dc0430c96) (w 0x10c02d8975024a 0x54005802900b2 0x1ed400b883a8017 0xe1475a807309f2))) (q (q (w 0x2f2c41d4017873a 0x1c843da86d509fa 0x1dcc1bc825300a6 0x134400b803f0096) (w 0x20ac41a839d070a 0x192c00a401798c2 0x142c0848bca8053 0xa441d831509ae)) (q (w 0x20ac3ea80171052 0x44118821106a 0x89416f8160802f 0x79c09d8a1f048a) (w 0x36545478af480a7 0x1dd41298a2b014a 0x18b202cc84f0fae 0x32640318ca5019e)))) (q (q (q (w 0x23a202dc1e71696 0x1074794405d8112 0x82c12082491456 0x3140f38009000e) (w 0x3c02e8061007e 0xb9416f805900b6 0xfc02581610586 0x79c09d80c500a6)) (q (w 0xa400a800b002e 0x157c31481608053 0x5c0f380290a5e 0xdc00bc0150016) (w 0x2c00b804d00a6 0x8c6304017802a 0x400a800b002e 0x35dc1f980ca8047))) (q (q (w 0xa613d841702ca 0x6fc0de807513d5 0x4453240298052 0x2c011864b03ce) (w 0xac201bc015002e 0x57c47f86cb178e 0x35dc4f582c3014a 0x12c030800904f6)) (q (w 0x3144b08037007e 0x5c32580110052 0x260058023002a 0x24014c04d14c9) (w 0x8c0f3864b0022 0x2600a800b002e 0x7440258ad30061 0x5aa005c9571e0e)))))) (q (q (q (q (q (w 0x5602380119e3a 0x24073816f0016 0x2a2005c8270002 0x4073816f002a) (w 0x193c004c0090016 0x6a42a3400b8356 0x33244e7870c802b 0x1d641c980f11d8a)) (q (w 0x3d4400a800f0e36 0x25b42ee81d71356 0x25ec02682110086 0x3c7450280ff0012) (w 0xca00ac00b0042 0x2dfc0458aad03e6 0x1934327801f175a 0x3c745028cf3002a))) (q (q (w 0x24010800b009a 0x5632781aa8017 0x54008c04d0021 0x4005816f01ce) (w 0x1143ea400b8012 0x403c80010012 0x6c1fe8b88802b 0x1f5c202852b0fbe)) (q (w 0x1f0c0ca809f001a 0x3c32680c50006 0x2c00a8009046e 0x10200bc0090c9e) (w 0x540058017009a 0x5c0018a1c802f 0x5c01480090c9e 0x56005801503ce)))) (q (q (q (w 0x17541618bd50e85 0xff479d852b1b66 0x1fc42028195001a 0xc3e180b70fbe) (w 0x1934008804f0c9e 0x31400c816f0012 0x2c000801501ce 0xc02a80148007)) (q (w 0x39c0f380030052 0x6000800b002a 0x3402001c4150889 0x41ce88c5037e) (w 0x41ce8d010a6a 0x2e13880008013 0x2006c2730001 0xc940004011864e))) (q (q (w 0x5e1078000802b 0x200cc8370001 0x47c000401b824e 0x861808000803f) (w 0x2011c2fd0001 0x46c00040298242 0xce18180008063 0x201bc3070001)) (q (w 0xc1400040418612 0x11619680008087 0x2023c30b0001 0xcac000404f8412) (w 0x156194800080a7 0x202cc2ff0001 0x280c000405b95d6 0x17e3a7800080bb))))) (q (q (q (q (w 0x2030c9510001 0x25a400040679996 0x1b64ae800080d7 0x2037ccef0001) (w 0x337c000407194a2 0x1d667e800080e7 0x203cc8490001 0x27f4000407b9342)) (q (w 0x2266c080008103 0x2048cd850001 0x14b400040939afe 0x28605e8000813f) (w 0x2054cc250001 0x6dc00040ab9baa 0x2be5488000815b 0x2058ce790001))) (q (q (w 0x1d6c00040b39192 0x2de44c8000816b 0x205dca5f0001 0x1a7c00040bd9ad6) (w 0x30e6338000817f 0x2063cac50001 0x251c00040c9930a 0x33678880008197)) (q (w 0x2067ce7b0001 0x29e400040df856e 0x38e717800081c3 0x2073cadd0001) (w 0x280400040e99616 0x3d6398800081e3 0x207ccdc90001 0x2f4400040fb92c6)))) (q (q (q (w 0x41638980008203 0x2083c7890001 0x31dc000405780ae 0x3b607680008213) (w 0x2085ccc30001 0x2e54000410d965e 0x4465cb8000821f 0x2089c31b0001)) (q (w 0x154c00040998132 0x45e4708000822b 0x208cc2670001 0xd2c00040d181a2) (w 0x4761a680008237 0x208fc5f30001 0x266c0004121841a 0x48e54489488003))) (q (q (w 0x209a037c10900de 0x78465741258012 0x2c8c3ec412785c6 0x1b5434983411046) (w 0x1b6c68b8ed08253 0x2fc32180cc825f 0x209a098c8270a6a 0x14d4098813581f2)) (q (w 0x4de0868e6a8263 0x11a09cc017104d 0x4e409dc05f037a 0xfc08d41318262) (w 0x1b2c47f813d82ba 0x318c2ee82cd019e 0x209c07680ff1262 0xca067c1390262)))))))) (q (q (q (q (q (w 0x54406741398032 0x52632581439252 0x4d60a485350269 0x4f20a5c0b11aa9) (w 0x23c41e8412d825a 0x2bdc053839307c2 0x1a2c5d48a0f07ae 0x4b40078b230172)) (q (w 0x318c7a781d709ae 0x45c0a580ff1262 0x52409280170276 0xd7a092c143026a) (w 0x48c233881b078a 0x15431180d50b5e 0x106c40981450282 0x8c09585e30bce))) (q (q (w 0x18409d81390ada 0x54409288268257 0x345c07641259252 0x4bc0928929002e) (w 0xc40e5412d824a 0x2a602580a8825f 0x4d629a8117104d 0x8fc44d82df195d)) (q (w 0x4b209ec127009e 0x14c048412d826a 0x4b406f4053800e 0x13408d4125824a) (w 0x4b6092811b904e 0x4b209ac11112e9 0xa43ac40138026 0x4f471080348283)))) (q (q (q (w 0xd4071810a806b 0x1346a18a04806b 0x4d2085c125025a 0x331a09ac535022e) (w 0x4d403d894d045a 0xa45d681bb05be 0xd409381110216 0x4e0928013025a)) (q (w 0xd6276840b0991 0x1ee29a864d01f1 0x2d4186888301dd 0x1ec009410b8086) (w 0x7ec0fa824080f7 0x1ec00b813a824b 0x3e4058822880f7 0x1ec06780130c9a))) (q (q (w 0x46c009864f104e 0x78467082b88027 0x1140088d55016e 0x8d407c80170066) (w 0x33407180ad0066 0x4c00480df0a6a 0x15412d4009802e 0x2441340138192)) (q (w 0x240a081308013 0x1ce40998b368013 0x24702800f18c2 0x9c01c80c30a5e) (w 0x415840398186 0x1ff437d898d09ae 0x2cdc09988af179e 0x318439c836313c6))))) (q (q (q (q (w 0x14bc702800f0316 0x2401c80510186 0x16ec27f40398186 0xac416685eb148e) (w 0x19346308b370e72 0xec0618043061a 0x2b6081890280f7 0x4021898d061a)) (q (w 0x1ee03d80388003 0x28e08a81750145 0x78c0bf865d0be1 0x27c44d8a1d0b66) (w 0xec0278b370146 0x1ec00480c30a5e 0x24702800f0072 0xe60dd80c30a5e))) (q (q (w 0x278c59b82cd0001 0x62c630873906c6 0x17940508415001e 0x30c32886410c8a) (w 0x4dc32840018086 0x105c2a240018002 0x12342a24035806a 0x3f203dcb4b082a)) (q (w 0x114c04a81a708d6 0x27241b081fb007a 0x1d5c75b824508ba 0xe4401f86cb0dfe) (w 0x16cc16681890216 0xbc39c8363166e 0x3bc068809f03c6 0xec083830d0186)))) (q (q (q (w 0x10c326807b001e 0x2cdc16680ac807b 0xbc39c836313c6 0x30c01e833518c2) (w 0x193403d800f061a 0x5ec06c403d8086 0x8a40178b370b66 0xec01a803d02de)) (q (w 0x10c0dd80010c9a 0x606180090072 0xbe02a80151311 0x3182000c001008d) (w 0x200401ac9e300d2 0x2e840c5803f06c2 0x3c32685f10ace 0x23400b852f1c0a))) (q (w 0x6ec005889b03c6 0xe6004804f0002 0x17ac5e780e50321 0x2cdc1588133059a) (w 0x62c630873906c6 0x5c2978e05001e 0x7b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1116992775092682906),(1,1121514516863148146),(2,986398280094212210),(3,98967590600851),(4,230),(5,12148170899),(6,12148170866),(7,1753174),(8,16980091061),(9,103915124400272),(10,12685058205),(11,1925291),(12,1466482),(13,14698111123),(15,14698127515),(16,12013887643),(17,12685041819),(18,10671513712),(19,14698045552),(20,10671579283),(21,80821755969562),(22,136904701567118),(23,103915124482205),(24,10537361555),(25,12617924778),(26,4746623644121987240457746101035022),(27,12617859226),(28,626472619994603571346100084768),(29,15100698736),(30,41875712476802560321864217190955114528),(32,103366039781530),(33,12617924762),(34,16980091037),(35,11946770586),(36,136904701567129),(39,1417387),(40,15705309217),(41,139100301885587),(42,12684992669),(43,1040456320774717610),(44,12684976283),(45,16443154602),(46,15839617226),(47,93468824330354),(48,136904365744242),(49,15503909010),(50,623992510224929416717212721184),(51,12617908394),(53,134153036259442),(54,15771943054),(55,11409768590),(56,12416622746),(57,12416622762),(58,12617728151),(59,8264952087524081336353),(60,824252201572737178),(64,136903292002418),(68,139100369076378),(72,12617883795),(73,124806986301610),(75,76170591758937146599866416),(76,1040449173210783859),(78,614089292142412062839660240960),(79,12147990675),(83,41376765168363263384443223655139500058),(84,1417361),(85,851272699154243614),(87,12617752690),(88,15234998427),(89,103365368561778),(90,1135006074090520730),(91,8043591158639566766236),(93,846776797584769139),(94,1058465771817255068),(95,15772123290),(96,1042382087327481035551121268767),(97,15772041370),(98,15503646784),(99,136901345632370),(100,103915661361309),(101,851280396406726710),(104,1022409484927189106),(106,1728663),(107,10671595675),(109,127008291586193),(110,871585958027035499216826007582),(111,1499250),(112,15772024974),(113,1499315),(114,130872344585080843985477654),(115,819748601005752435),(116,92919404109966),(117,123706937647249),(118,16644391032),(119,123707273224246),(120,1139510772894089331),(122,16443596981),(125,1135036310257631386),(128,127005875159187),(130,16644923512),(132,12148097178),(134,16979828850),(135,12617728114),(136,1761439),(137,127005137035379),(139,16712032482),(140,15772475506),(142,15771844750),(143,10552596003906742648863),(144,1058445979601313907),(145,98967590617230),(146,11409891465),(147,16711606441),(148,1072111085975494757138460573722),(149,623997044066196829085317185650),(151,12147990683),(153,579423642696077408315296374816),(156,12617859186),(157,11409768562),(158,136901479981199),(159,8523368639639487447063),(163,104576695600647841765367834),(169,16624574865262352122691598),(172,215421214094086426220741001247),(177,85222285762590),(182,27808651527870649867673622),(184,86871888822305),(185,86871888756769),(188,614073269742803600643432112154),(194,15100797085),(195,116561789722766),(196,299607786041985620508739362830),(197,74961665777194030149664798),(201,123155504037921),(207,12148154512),(221,1400978),(222,1466514),(223,1859730),(227,1384594),(228,1417362),(229,1482898),(257,16644907145),(273,136351656902713),(276,10604478497),(320,819754100241612915),(326,34760011924706101771321366),(339,75264635128894884081246356),(344,16913350780),(359,4543715363933145492492729298616464),(375,554663030772336848386302378015),(376,26296202859673312393682958),(395,114855701297610190408613948),(409,8523377664980147126387),(410,1277980),(431,14228750536),(433,1053942378966736919),(439,1117019716349010086),(442,8634085150470546792537),(444,106393737087166692446355488),(447,120410080493710),(448,121510599196814),(455,55616786528941771532173456),(466,1032495794575179479080858001434),(472,13758939278),(481,9799065630),(519,117112149532786),(523,120410684416114),(524,981904030141407347),(527,1135036313881780394),(531,97020909219052509039394848),(556,15772237970),(558,101716906524814),(586,136904701649111),(591,9298167930527289598045),(603,240188176272891670371462545434),(629,127558852821161),(646,41875225666782005104206695762565955729),(663,15705333875),(673,1917074),(704,1032495794575179479632694444058),(728,138554371571884),(742,950359589014364275),(751,86871620321313),(753,134155586650226),(754,134154512908402),(760,1117019716348854414),(766,136905640812658),(779,12987516713378798632992),(819,3514655),(851,963870386419859479),(874,3547457),(878,124807925784691),(880,10604396574),(885,127008761372825),(891,3383639),(894,3514711),(923,1135030266030686301),(924,16644915320),(944,27808651527870649867673614),(952,136354945843383),(969,136899802136609),(985,16913358994),(997,66196068168295132548989075),(1035,29319845736440270149992480),(1068,1139526166391963754),(1089,11806461178467179749408),(1101,98967590625448),(1133,75264635128894884081279129),(1146,1008892086827352125),(1151,3383583),(1164,19647110820264355939172366),(1184,711647912471961630),(1195,123155906691105),(1196,1135041810500395123),(1207,123708346867854),(1212,43221496398194943306489878),(1222,15704752156),(1224,725165861937872960),(1228,19647258394216945615552526),(1231,10738720922),(1234,11812552849),(1236,2892097),(1238,309520072249192106574746091552),(1239,37783211921949166198456352),(1247,29319845686888028388589600),(1263,26599578080260235488083990),(1264,123617277192009961460531234),(1265,15705260122),(1267,963870386419884183),(1282,10671571094),(1287,3416411),(1291,12765664863547799822362),(1294,15704768542),(1298,134150553231474),(1301,19647110820264355939139598),(1302,8265123215508995563547),(1308,129206173802669),(1311,3039553),(1317,309520072027714081350872203293),(1325,9298275992726473170974),(1347,12684992654),(1371,1121511768352768114),(1402,127008023134358),(1405,1013413832088191132),(1416,26599578080272879938953242),(1425,10551929453568162258970),(1430,537320986753730234229943689230),(1435,1916992),(1445,15503917271),(1447,127005405561001),(1458,309521584070549411513952895005),(1468,13023811161199300812814),(1477,111838699131638170830815282),(1491,1121530463204606041),(1501,846816880043695580120248672326),(1502,136904701427881),(1505,136904701657289),(1511,1117015867252408409),(1519,127004935708817),(1537,10551929453568162258958),(1560,127008022683795),(1584,15704965174),(1592,1466519),(1600,1135011021960126620),(1606,1196174),(1607,16644890770),(1618,127558852731046),(1623,12349530278),(1625,981868287690743863),(1632,26296202859679909463449614),(1641,98967590600768),(1648,12416532649),(1674,136904701657257),(1676,9298167934925336166493),(1686,37783211921949165929889821),(1743,10588822941716789379103),(1775,9298212975316300472413),(1794,136354945843415),(1800,127008761004201),(1807,87421711753363),(1845,123155906789409),(1856,1116992773749678110),(1883,128657491804302),(1890,12765664862997775466522),(1902,129207314825370),(1920,26297162157928485549760526),(1923,123155906756641),(1941,7505105637502890508614596360028190),(1949,86871082672158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457481 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x27843a187291715 0x203445d815901ca 0xac42d982cd0bd6 0x1ce450e8363166e) (w 0xe401e803b18c2 0x2c44d81eb03c6 0x152470281bb001e 0x4027825d0012)) (q (w 0x177a01cc0170a5e 0x80c025803d81e6 0x78c27585f106de 0x1fc00580851136) (w 0x14bc02780090376 0x401c816f002e 0x266201cc0010032 0x6b4079809d0d4e))) (q (q (w 0x1934034c00f0316 0x494124825915ea 0x1140298b4f19c2 0xc3408e803f0012) (w 0x1fc08485cd017e 0x401c80e7010a 0x54c081885a80a7 0x2d9203dc1890172)) (q (w 0x20ec414877304a6 0x1384696408d9046 0x1f7c3f88a5b012b 0x23403d87d91d02) (w 0x8b419a824103b6 0x4e18680070026 0x624111899101e5 0x28fc795407b9982)))) (q (q (q (w 0x1ec3ec87f11106 0x338409280fb01de 0x144c01d8013039a 0x3b7457a800f0ca2) (w 0xfc082825d0096 0x173405f830d023a 0x39c042807f0212 0xe4000800900a6)) (q (w 0x31840c48b368027 0x1bc186803f143a 0x381400780ed006e 0x4c29780390012) (w 0x12c02a81728027 0x42403780e7000e 0xee01c8013006e 0x96403f80850079))) (q (q (w 0x2d3c67081250502 0x4c0b7803b039e 0x4e01c80010012 0x4c000805f0379) (w 0x156475b40018072 0x334a009c017048a 0x2e4124824712f2 0x32401780ab002a)) (q (w 0xbe18680cb00aa 0x1fc452d8a4b0f61 0xe63ec8e810fbe 0x2cdc0608133179d) (w 0x3c6308b230d1a 0x14bc702864d0077 0x400b80ff143a 0x283c0a3403d8012))))) (q (q (q (q (w 0x1a2c15889e300a7 0x2874630807b9646 0xf404ec33500ff 0x1ce40dd80310036) (w 0x14bc0048e05001e 0xf600080ff002e 0x1ce4326803b0315 0x5d459b403b801e)) (q (w 0x6ec0188335143a 0xf6000803d002e 0x2162050c01b0375 0xe9434540a38b66) (w 0xac44f18b230642 0x2b600b8c61166e 0x3a043ef80950fe1 0x17a405180ad0fb2))) (q (q (w 0xac0358335001e 0x2bc00d8c310116 0x8402c80ff0376 0x256004803d0002) (w 0x402c80af0451 0x116201ec03d012a 0x2ea04ac39d0036 0xc40e587b3008a)) (q (w 0x92403e8068808b 0x2d3c6708125038e 0x48c05b803f0096 0x11404a830d0022) (w 0x2400089e701e2 0x30c46474069807a 0x193403440a38012 0x78c5a781fd194a)))) (q (q (q (w 0x2f40788011016e 0x40048095008a 0x67c57d4069807a 0x91c120804b045a) (w 0x2a1c4b7825a815b 0x51c42d40b781c2 0x1a2c0c48a0f10da 0xfc025815d011a)) (q (w 0x2b40f186dd016e 0x3c328803902f2 0x1a420f83350146 0x25402280bd061a) (w 0x407f800901da 0x6c2a14039807a 0x150a034c0390002 0x381401d408d8062))) (q (q (w 0x407f80390a5e 0x3c046809d0012 0x407f80091c0a 0xe603480390a5e) (w 0xee0048031191d 0x20ec41480530f69 0x14e0ae82f10d16 0x5c40b980eb1349)) (q (w 0xf4000803b1cd6 0x25bc32840398072 0xcc2f180110ab6 0x91c091800d00b6) (w 0x1792008c0a90096 0x323c09c808b0c82 0x2401c803d0032 0x220c59b405b8002)))))) (q (q (q (q (q (w 0x57447f86cb18c2 0x90c033803f061a 0x407f8a1d01da 0x2401e80390232) (w 0x4e41168afa80cf 0x16c3288067033e 0xf4000803b0022 0x8a2008c0090072)) (q (w 0x600080110076 0x14bc00b80e300ad 0x37c00480010ee2 0xd450e40018002) (w 0x2cdc03289988023 0x1944df88ac806b 0x103468c8b370b66 0xec401383d706be))) (q (q (w 0x159c11f801307a6 0x27c32780890aba 0x226c0058043061a 0x45e1804f1a2a) (w 0xe600b852f0012 0xd7c1c0840d0991 0x15641e383970c5e 0xee004824506fe)) (q (w 0x189c07e813f0069 0x740d68a1d093e 0x8fc02583cd0abe 0x5c013803b007e) (w 0x1c404f864f0112 0x10c15182a1061a 0x345444d81bb0016 0x240008bc3009e)))) (q (q (q (w 0x287451689de803b 0x1bdc05287150a32 0x11ac20c8bbb011e 0xfc008403b801e) (w 0x1cdc01d862f0026 0xd841b6800f003a 0x1c432780890072 0x10c15182a1013e)) (q (w 0x345444d81bb0016 0x2400080170a5e 0x40c03d4011809e 0x278c4c68a1d0027) (w 0x109c1a0401d98c2 0xac42d98b37115a 0x9c06d840d1a32 0x2c021830d0112))) (q (q (w 0x5c2978d151136 0xe602780090002 0xe4630801313c5 0x27c0cf8a1d066a) (w 0x224016800f0c9e 0x345444d81bb0016 0x4411d8249009e 0x2400b852f0002)) (q (w 0x143430282a68023 0x255c04d80150f96 0x193c5e18e6b1e0e 0x2c00480010c96) (w 0x226c0dd801102de 0x400b852f1a2a 0x284005c04f0012 0x30c403f800e8023))))) (q (q (q (q (w 0x440dd812f066a 0x14bc68a889b0c96 0x2c07f804f002e 0x39aa008c0010012) (w 0x2c3278011025e 0x13c2978d151136 0x2e0008009002e 0x3b7450e83630069)) (q (w 0x173426484d1007e 0x17341868af5001e 0x1bc3278085004e 0x4240738047006e) (w 0x2c00480010c96 0xccc37580d28023 0x5e00580e68027 0x2ef40038055006d))) (q (q (w 0xd0430b400786da 0x1bfc37b86d50e2a 0x2564317846b1776 0x92402e85b106b2) (w 0x15dc5a78361079a 0xc340178093177a 0x2fc090864f0096 0x9e3258117023a)) (q (w 0x14bc708802f006d 0x4003800f004e 0x5c008800b0012 0x5e6cf811e800f) (w 0x5c41483fd0ec1 0xd044d480dc802f 0x5c79d87d90fc2 0x2bd4120800f03b6)))) (q (q (q (w 0x12c1868c810e6e 0x9742e68c71007e 0x47405f864f066a 0x24000864b0186) (w 0x5e00380110016 0x14644f18b791319 0x22d447a82ee804f 0x11ac01f8a1d004e)) (q (w 0x2d2c01680490e6e 0x24000864b092a 0x9c00e800e804f 0x1c00b80010c96) (w 0x1e00581090022 0x1c547628cb306f1 0x1a2c47f82cf141e 0x1cdc029815d0586))) (q (q (w 0xff44a084b68023 0x76c00887df0fc2 0x3c1c98241007e 0x28e4054822d150e) (w 0x20c03e8c31039a 0x193c3d983390e6e 0x192c02280bb012a 0x3fc00580090002)) (q (w 0x72419c4011800e 0x192c00f801b0176 0x1c008808c802f 0x4e6188012803b) (w 0x4e009809d001d 0x442978017003a 0x2c00480010c96 0x72a008c00701fe))))))) (q (q (q (q (q (q (w 0x2cb417740178036 0x12c2ab82cf0c5e 0x1cdc0708241007e 0x25a00ec64b0c9e) (w 0x1b450b8557174e 0x96c094804b0e1a 0x193c39b81170492 0x743ef40278c96)) (q (w 0x18bc353846b051a 0x9040258557059e 0x30c4007802701c2 0x1ecc15087370106) (w 0x2f4039864f061a 0x4325811701ea 0x73c07f800b0012 0x4400b812f03a6))) (q (q (w 0x14bc009401d800e 0x440978017003a 0x3fc00480010c96 0x12c0914007800e) (w 0x193c4ab40118152 0x2c00380010022 0x2e00581090027 0x4c005812f0f25)) (q (w 0x912003c001000e 0x26ba005c04b04b2 0x9142f282490bd2 0x115401f83f70966) (w 0x4e33386fd1806 0x3c041fb84b3062d 0xd041248245007e 0x4e00986d30eca)))) (q (q (q (w 0x1a2c4568ddf0b01 0x4c0538b230b66 0xac44f18363166e 0xc343278a1d18c2) (w 0xda41b68005001e 0x2ef41b081e30c96 0x2400381190002 0x6ec08780190672)) (q (w 0x13c44d80070c96 0x4e003813b0002 0x1c541bc83751621 0x3dc353815b11fe) (w 0x2adc3118a1d0e6e 0x1ac00d802b035a 0x3c4f3808b00fa 0xdb400581bb015e))) (q (q (w 0x16407f864f0c96 0x1c08c802103c6 0x240008bbd06c2 0x2e009804f1136) (w 0xce400f80b10255 0x432580190066 0x7602a80ae802f 0xd200fcc3100c5)) (q (w 0x1cdc50e82cf0d4e 0x1f400d802b156e 0x2a1c0e4803f0116 0x193c325830d0046) (w 0x740e680ff0232 0x400f89e7000e 0x2440e4401b8012 0x46400880170036))))) (q (q (q (q (w 0x2c0098009000e 0x4619c81388017 0x432780510015 0x2e00480070232) (w 0x1c343f08a2d0251 0x11ac04b84b5102e 0xe4c122862f0492 0x3adc0c3855b0aaa)) (q (w 0xfdc08c85fd0096 0x103c059830d00e2 0x105c39b8003001e 0x73c068864f0102) (w 0x192c003800b00c2 0x278a007c0090002 0xe3c50e86a702da 0x21c0078737035a))) (q (q (w 0x192c0df8003082e 0x2041fb81190c9e 0xcd405982a100e2 0x2c03081cf01a2) (w 0x31c00480070002 0xe00380010016 0x8a4783801511b5 0x2c00685fd0006)) (q (w 0xe00080070c9e 0x30c05f80791901 0x4040de82c0800f 0xc00481e70017) (w 0x193c03b8998801f 0x10418680550156 0x31400780a501c6 0x904124803f05ca)))) (q (q (q (w 0xb7c22e813d024e 0x2400081e7195e 0x294005400f8006 0x3c0b88a1d1456) (w 0x49c062864b000e 0x92401f82e50586 0xb7c22e813d0482 0x240f38001195e)) (q (w 0x24641e140078006 0x193c783400b807e 0xb0c06280310016 0x4f4120824905ca) (w 0xb7c22e800701fe 0xc0f38001195e 0x404370400b8012 0x2c0b8891902c6))) (q (q (w 0xb0c062800701fe 0x904124803f05ca 0x32bc16f845d027a 0x2400181e70002) (w 0x4340c286508003 0x4004804f0226 0x19045128a048007 0x640878003016a)) (q (w 0x2402781130376 0x2a1c01b40038002 0x44404c8007809a 0x2e00480010006) (w 0xc005805f191d 0x35450240038012 0x2cc15185e50017 0x73c0e98113001a)))))) (q (q (q (w 0xe00080090006 0x3600080290391 0x240018029191d 0x3400340038002) (w 0x40888099009e 0x26b445640078012 0xac459b85b313c6 0x94002830d0bd2)) (q (w 0x1d42f281af0492 0x3a41228c8d18e2 0x267c502800b06d2 0x78c0008bdf009a) (w 0xce470f81930012 0x2ef45ef81bb021e 0xc327864b1136 0x400480070232))) (q (q (w 0x2c0404005809e 0x40038003000a 0x6ea002c0070276 0x2600080050052) (w 0x3400481cb0021 0x1c00280d70052 0x80030c96 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h67 h69 h87 h95 h96 h97 h103 h111 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457481 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3996,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),Z2086,Z2998⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,Z2236,Z3451⟩,⟨Z621,Z1490,Z2368,Z3726⟩,⟨Z786,(R u98 Z1827 98),Z2710,Z3911⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4034,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1093 18),(R Z2116 u97 97),(R u128 Z3108 128)⟩,⟨⟨(R Z509 u66 66),Z4130,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1331 82),Z2265,Z3498⟩,⟨Z656,Z1516,(R u128 Z2475 128),Z3764⟩,⟨Z810,Z1905,Z2767,Z3931⟩⟩,⟨⟨⟨Z302,Z4054,Z302,Z302⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z2158 98),(R u128 Z3216 128)⟩,⟨⟨Z541,(R Z4146 u120 120),Z541,Z541⟩,(R (R Z1393 u95 95) u123 123),Z2311,Z3593⟩,⟨Z705,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3840⟩,⟨(R u18 Z890 18),(R u98 Z1949 98),(R u55 Z2865 55),Z3952⟩⟩,⟨⟨⟨Z399,(R Z4072 u96 96),Z399,Z399⟩,Z1239,(R Z2218 u111 111),Z3328⟩,⟨⟨Z588,(R Z4162 u120 120),Z588,Z588⟩,Z1428,Z2339,Z3639⟩,⟨(R (R Z750 u31 31) u47 47),Z1746,(R Z2643 u119 119),Z3875⟩,⟨(R u87 Z948 87),Z2031,(R (R Z2959 u123 123) u125 125),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4005,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u87 Z1051 87),Z2094,Z3012⟩,⟨⟨(R u65 Z449 65),Z4118,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),Z2245,Z3460⟩,⟨Z631,(R Z1498 u125 125),Z2374,Z3737⟩,⟨Z790,(R u98 Z1837 98),Z2733,Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),(R u34 Z2125 34),(R u128 Z3115 128)⟩,⟨⟨Z517,Z4134,Z517,Z517⟩,Z1341,Z2270,Z3524⟩,⟨(R Z665 u69 69),Z1534,(R Z2483 u111 111),Z3774⟩,⟨Z818,(R u34 Z1917 34),Z2787,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4058,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1182,Z2166,(R Z3228 u125 125)⟩,⟨⟨Z548,Z4150,Z548,Z548⟩,Z1399,(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),Z2594,Z3849⟩,⟨(R u82 Z902 82),(R u103 Z1988 103),Z2875,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z404,(R Z4076 u96 96),Z404,Z404⟩,Z1259,(R (R Z2222 u111 111) u123 123),Z3339⟩,⟨⟨Z598,Z4166,Z598,Z598⟩,Z1440,Z2351,Z3661⟩,⟨(R (R Z774 u95 95) u111 111),(R u103 Z1778 103),Z2647,Z3881⟩,⟨(R Z967 u67 67),(R u103 Z2041 103),Z2965,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4009 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1074 u69 69),Z2102,Z3071⟩,⟨⟨(R Z483 u2 2),Z4122,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1306 18),Z2253,Z3465⟩,⟨Z637,Z1502,Z2381,Z3746⟩,⟨Z794,(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),(R u34 Z2134 34),Z3177⟩,⟨⟨Z524,Z4138,Z524,Z524⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3559⟩,⟨(R Z670 u69 69),Z1546,Z2525,Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R Z2805 u120 120),Z3940⟩⟩,⟨⟨⟨Z372,Z4062,Z372,Z372⟩,Z1200,(R (R Z2193 u47 47) u59 59),(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩,⟨⟨Z557,(R Z4154 u120 120),Z557,Z557⟩,Z1404,Z2329,Z3617⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),(R u55 Z2613 55),Z3860⟩,⟨(R u82 Z909 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z2922,Z3961⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4083,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1267,Z2227,Z3395⟩,⟨Z611,Z1453,Z2358,Z3691⟩,⟨Z778,Z1799,Z2664,Z3899⟩,⟨(R u82 Z997 82),Z2052,Z2978,Z3980⟩⟩⟩,⟨⟨⟨⟨Z184,Z4013,Z184,Z184⟩,(R u18 Z1082 18),(R Z2111 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z489,Z4126,Z489,Z489⟩,(R u82 Z1323 82),Z2257,Z3491⟩,⟨Z648,Z1509,(R (R Z2458 u47 47) u64 64),Z3760⟩,⟨Z804,(R u103 Z1881 103),Z2753,(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z288,Z4048,Z288,Z288⟩,(R u87 Z1156 87),(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,(R Z1388 u95 95),(R (R Z2299 u47 47) u61 61),Z3578⟩,⟨Z690,(R Z1552 u96 96),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),(R u55 (R (R Z2829 u23 23) u39 39) 55),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z386,(R Z4068 u96 96),Z386,Z386⟩,(R u87 Z1214 87),Z2200,Z3321⟩,⟨⟨(R Z564 u67 67),(R Z4158 u120 120),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1412,Z2333,Z3632⟩,⟨Z724,(R u98 Z1739 98),Z2630,Z3866⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,(R (R Z2935 u59 59) u61 61),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z4095 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,Z2231,Z3418⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),Z2363,Z3718⟩,⟨Z782,(R u34 Z1811 34),(R Z2699 u120 120),Z3904⟩,⟨(R u82 Z1007 82),Z2065,Z2992,(R Z3987 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3997,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1012 82),Z2088,Z3001⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,Z2240,Z3452⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),Z2369,Z3732⟩,⟨Z787,(R u98 Z1828 98),(R u55 Z2712 55),Z3912⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4035 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1094 18),Z2117,(R u128 Z3109 128)⟩,⟨⟨(R Z510 u66 66),Z4131,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1332 82),Z2267,Z3505⟩,⟨Z657,Z1525,(R u128 Z2477 128),Z3765⟩,⟨Z812,(R u34 Z1906 34),Z2768,Z3933⟩⟩,⟨⟨⟨Z305,Z4055,Z305,Z305⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R u98 Z2160 98),(R u128 Z3218 128)⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,Z1394,Z2320,Z3595⟩,⟨Z706,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3841⟩,⟨(R u18 Z894 18),(R u98 Z1950 98),(R u55 Z2866 55),Z3954⟩⟩,⟨⟨⟨Z401,(R Z4073 u96 96),Z401,Z401⟩,Z1242,(R (R Z2219 u111 111) u123 123),Z3333⟩,⟨⟨Z590,(R Z4163 u120 120),Z590,Z590⟩,Z1429,Z2341,Z3641⟩,⟨Z761,Z1754,(R Z2644 u123 123),Z3876⟩,⟨(R u87 Z950 87),(R Z2032 u39 39),(R (R Z2960 u123 123) u125 125),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u87 Z1053 87),Z2096,Z3013⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),Z2247,Z3462⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),Z2375,Z3739⟩,⟨Z791,(R u98 Z1838 98),Z2736,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4041,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R u34 Z2128 34),(R u128 Z3116 128)⟩,⟨⟨Z518,Z4135,Z518,Z518⟩,(R (R Z1363 u31 31) u59 59),Z2271,Z3525⟩,⟨(R Z666 u69 69),Z1535,Z2488,Z3784⟩,⟨Z821,(R u34 Z1918 34),Z2788,Z3937⟩⟩,⟨⟨⟨(R u103 (R u87 Z336 87) 103),Z4059,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,Z1196,Z2170,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z550,Z4151,Z550,Z550⟩,Z1400,(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨Z717,(R u34 (R u1 Z1668 1) 34),(R u55 Z2600 55),Z3854⟩,⟨(R u82 Z903 82),(R u103 Z1991 103),(R Z2885 u64 64),Z3958⟩⟩,⟨⟨⟨Z405,(R Z4077 u96 96),Z405,Z405⟩,Z1262,Z2223,Z3341⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,(R Z1442 u96 96),Z2355,Z3666⟩,⟨(R (R Z775 u95 95) u111 111),Z1780,Z2652,Z3895⟩,⟨Z970,(R u103 Z2042 103),Z2966,(R Z3977 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4010 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z2103,Z3085⟩,⟨⟨(R Z484 u2 2),Z4123,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1316 82),Z2254,Z3467⟩,⟨Z638,Z1503,Z2435,Z3756⟩,⟨Z795,Z1852,(R Z2749 u119 119),Z3921⟩⟩,⟨⟨⟨Z247,Z4045,Z247,Z247⟩,(R u82 Z1119 82),(R u34 Z2137 34),Z3194⟩,⟨⟨Z525,Z4139,Z525,Z525⟩,Z1369,Z2283,Z3572⟩,⟨Z671,(R Z1548 u96 96),(R Z2537 u97 97),Z3821⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R u63 (R u55 Z2808 55) 63),Z3942⟩⟩,⟨⟨⟨Z374,Z4063,Z374,Z374⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3317⟩,⟨⟨(R Z559 u67 67),Z4155,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1406,Z2330,Z3618⟩,⟨Z721,(R u98 Z1735 98),(R Z2618 u59 59),Z3861⟩,⟨(R u82 Z910 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z2932,Z3962⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4085,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,Z2228,Z3399⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),Z2359,Z3697⟩,⟨Z779,(R u34 Z1800 34),Z2665,Z3901⟩,⟨(R u82 Z998 82),Z2055,Z2989,Z3983⟩⟩⟩,⟨⟨⟨⟨Z185,Z4014,Z185,Z185⟩,(R u18 Z1083 18),(R Z2112 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,(R u82 Z1325 82),Z2258,Z3493⟩,⟨Z650,Z1510,(R (R Z2459 u47 47) u64 64),Z3761⟩,⟨Z805,Z1886,Z2755,Z3926⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4049,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u87 Z1158 87),(R u98 Z2152 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z532,Z4143,Z532,Z532⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3579⟩,⟨Z694,Z1617,(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),(R u55 Z2860 55),Z3947⟩⟩,⟨⟨⟨Z392,(R Z4069 u96 96),Z392,Z392⟩,(R (R Z1234 u96 96) u120 120),Z2205,Z3325⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,Z1413,Z2335,Z3633⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1740 98),Z2636,Z3868⟩,⟨Z917,Z2026,(R (R Z2938 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4097,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1277,Z2232,Z3430⟩,⟨Z616,Z1478,Z2364,Z3719⟩,⟨Z783,(R u34 Z1812 34),Z2700,Z3907⟩,⟨(R u82 Z1008 82),Z2070,Z2994,(R Z3988 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3998,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z2091,Z3007⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2241,Z3456⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2370,Z3733⟩,⟨Z788,(R u98 Z1829 98),(R u55 Z2716 55),Z3913⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4036,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1103 82),(R u34 Z2119 34),(R u128 Z3110 128)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R u82 Z1334 82),Z2268,Z3506⟩,⟨Z660,Z1532,(R u128 Z2478 128),Z3771⟩,⟨Z814,(R u34 Z1910 34),Z2776,Z3934⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4056,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u98 Z2161 98),(R u128 Z3219 128)⟩,⟨⟨Z544,Z4148,Z544,Z544⟩,Z1395,(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z707,(R Z1632 u64 64),(R u98 (R u82 Z2586 82) 98),Z3847⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,(R u55 Z2869 55),Z3955⟩⟩,⟨⟨⟨Z402,(R Z4074 u96 96),Z402,Z402⟩,Z1248,(R Z2220 u123 123),Z3335⟩,⟨⟨Z591,(R Z4164 u120 120),Z591,Z591⟩,Z1430,Z2343,Z3644⟩,⟨(R Z772 u111 111),(R Z1769 u39 39),(R (R Z2645 u119 119) u123 123),Z3878⟩,⟨Z952,(R Z2034 u39 39),(R (R Z2961 u123 123) u125 125),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z2097,Z3016⟩,⟨⟨(R u65 Z452 65),(R Z4120 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1302 18),Z2250,Z3463⟩,⟨Z633,Z1500,Z2376,Z3741⟩,⟨Z792,(R u98 Z1839 98),Z2745,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4042,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R u34 Z2131 34),Z3117⟩,⟨⟨Z519,Z4136,Z519,Z519⟩,(R (R Z1364 u31 31) u59 59),Z2274,Z3546⟩,⟨(R Z668 u69 69),Z1536,Z2511,Z3813⟩,⟨(R Z827 u96 96),(R u34 Z1922 34),Z2789,Z3938⟩⟩,⟨⟨⟨(R u103 (R u87 Z346 87) 103),Z4060,(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,Z1197,Z2174,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1401,(R Z2327 u125 125),Z3615⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),(R u55 Z2601 55),Z3858⟩,⟨(R u82 Z906 82),(R u103 Z1997 103),Z2912,Z3959⟩⟩,⟨⟨⟨Z406,(R Z4078 u96 96),Z406,Z406⟩,Z1264,Z2224,Z3352⟩,⟨Z600,(R Z1446 u96 96),Z2356,Z3670⟩,⟨(R (R Z776 u95 95) u111 111),(R u103 Z1789 103),Z2655,Z3896⟩,⟨(R u18 Z981 18),(R u103 Z2044 103),Z2968,Z3978⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4011,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1077 18),Z2106,Z3087⟩,⟨⟨Z486,Z4124,Z486,Z486⟩,(R u82 Z1319 82),Z2255,Z3488⟩,⟨Z645,Z1504,Z2446,Z3758⟩,⟨Z796,(R Z1875 u39 39),(R (R Z2750 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z262,(R Z4046 u120 120),Z262,Z262⟩,(R u82 Z1120 82),(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,Z1370,(R (R Z2297 u47 47) u61 61),Z3574⟩,⟨Z675,(R Z1549 u96 96),(R Z2538 u97 97),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R u63 (R u55 Z2811 55) 63),Z3944⟩⟩,⟨⟨⟨Z377,Z4064,Z377,Z377⟩,(R Z1205 u23 23),(R (R Z2196 u47 47) u59 59),Z3318⟩,⟨⟨(R Z560 u67 67),Z4156,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1407,Z2331,Z3619⟩,⟨Z722,(R u98 Z1736 98),Z2623,Z3863⟩,⟨(R u82 Z912 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1271,Z2229,Z3412⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),Z2361,Z3706⟩,⟨Z780,(R u34 Z1802 34),Z2681,Z3902⟩,⟨(R u82 Z999 82),(R Z2063 u120 120),Z2990,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4015,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1088 18),(R Z2114 u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u82 Z1328 82),Z2259,Z3495⟩,⟨Z651,Z1513,(R (R Z2460 u47 47) u64 64),Z3762⟩,⟨Z807,(R u103 Z1892 103),Z2761,Z3929⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4050 u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u87 Z1161 87),(R u98 Z2154 98),(R u128 Z3214 128)⟩,⟨⟨Z534,Z4144,Z534,Z534⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3589⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R u55 Z2862 55),Z3950⟩⟩,⟨⟨⟨Z395,(R Z4070 u96 96),Z395,Z395⟩,Z1235,Z2211,Z3326⟩,⟨⟨Z572,Z4160,Z572,Z572⟩,Z1423,Z2337,Z3635⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨Z926,Z2028,Z2946,Z3970⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1280,Z2233,Z3437⟩,⟨Z617,Z1479,Z2365,Z3722⟩,⟨Z784,(R u34 Z1813 34),(R u55 Z2703 55),Z3908⟩,⟨(R u82 Z1009 82),Z2076,Z2995,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u23 23),Z2093,Z3010⟩,⟨⟨(R u65 Z447 65),Z4117,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),Z2242,Z3458⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),Z2371,Z3735⟩,⟨Z789,(R u98 Z1836 98),Z2732,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),(R u34 Z2122 34),(R u128 Z3114 128)⟩,⟨⟨Z513,Z4133,Z513,Z513⟩,Z1337,Z2269,Z3521⟩,⟨Z663,Z1533,(R u128 Z2480 128),Z3773⟩,⟨Z816,(R u34 Z1912 34),Z2778,Z3935⟩⟩,⟨⟨⟨(R u87 Z334 87),Z4057,(R u87 Z334 87),(R u87 Z334 87)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2163 98),Z3222⟩,⟨⟨Z545,Z4149,Z545,Z545⟩,Z1398,(R Z2324 u111 111),Z3604⟩,⟨Z713,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3848⟩,⟨(R u82 Z901 82),(R u103 Z1985 103),Z2872,Z3956⟩⟩,⟨⟨⟨Z403,(R (R Z4075 u96 96) u120 120),Z403,Z403⟩,Z1254,(R (R Z2221 u111 111) u123 123),Z3337⟩,⟨⟨Z594,Z4165,Z594,Z594⟩,Z1436,Z2345,Z3651⟩,⟨(R (R Z773 u95 95) u111 111),(R u103 Z1777 103),(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨(R u87 Z961 87),(R u103 Z2039 103),(R (R Z2964 u123 123) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1064 87),Z2100,Z3017⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,(R u18 Z1303 18),Z2252,Z3464⟩,⟨Z634,Z1501,Z2380,Z3745⟩,⟨Z793,(R u98 Z1840 98),(R (R Z2747 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4043,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),(R u34 Z2132 34),(R Z3121 u123 123)⟩,⟨⟨Z522,(R Z4137 u120 120),Z522,Z522⟩,(R (R Z1366 u31 31) u59 59),Z2275,Z3553⟩,⟨(R Z669 u69 69),Z1545,Z2513,Z3816⟩,⟨(R Z829 u96 96),(R u34 Z1924 34),(R Z2801 u120 120),Z3939⟩⟩,⟨⟨⟨Z353,(R Z4061 u120 120),Z353,Z353⟩,Z1199,(R (R Z2191 u47 47) u59 59),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,Z1403,(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z719,(R u34 Z1719 34),(R u55 Z2606 55),Z3859⟩,⟨(R u82 Z907 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z2921,Z3960⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4081,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1265,Z2226,Z3385⟩,⟨Z606,Z1447,Z2357,Z3690⟩,⟨Z777,(R (R Z1796 u67 67) u97 97),Z2656,Z3897⟩,⟨(R u18 Z985 18),(R u103 Z2046 103),Z2969,Z3979⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4012,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),Z2109,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z488,Z4125,Z488,Z488⟩,(R u82 Z1322 82),Z2256,Z3489⟩,⟨Z647,Z1507,(R (R Z2456 u47 47) u64 64),Z3759⟩,⟨Z797,(R u103 Z1880 103),(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,(R u82 Z1121 82),(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z530,Z4141,Z530,Z530⟩,Z1375,(R Z2298 u47 47),Z3575⟩,⟨Z678,(R Z1550 u96 96),(R Z2539 u97 97),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R u63 (R u55 Z2817 55) 63),Z3945⟩⟩,⟨⟨⟨Z383,(R Z4065 u96 96),Z383,Z383⟩,(R u87 Z1211 87),Z2198,Z3319⟩,⟨⟨(R Z562 u67 67),Z4157,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1411,Z2332,Z3620⟩,⟨Z723,(R u98 Z1737 98),Z2624,Z3864⟩,⟨(R u82 Z914 82),Z2011,(R (R Z2934 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4093,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1273,Z2230,Z3417⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),Z2362,Z3716⟩,⟨Z781,(R u34 Z1810 34),Z2682,(R Z3903 u96 96)⟩,⟨(R u82 Z1000 82),Z2064,Z2991,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4016,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1089 18),(R Z2115 u97 97),(R Z3097 u64 64)⟩,⟨⟨Z498,(R Z4129 u120 120),Z498,Z498⟩,(R u82 Z1329 82),Z2262,Z3496⟩,⟨Z654,Z1515,(R u128 Z2473 128),Z3763⟩,⟨Z808,(R (R Z1903 u69 69) u97 97),Z2762,Z3930⟩⟩,⟨⟨⟨Z300,Z4051,Z300,Z300⟩,(R u87 Z1167 87),(R u98 Z2157 98),(R u128 Z3215 128)⟩,⟨⟨Z539,(R Z4145 u120 120),Z539,Z539⟩,(R (R Z1392 u95 95) u123 123),Z2307,Z3591⟩,⟨Z703,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R u55 Z2863 55),Z3951⟩⟩,⟨⟨⟨Z398,(R Z4071 u96 96),Z398,Z398⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨⟨Z581,Z4161,Z581,Z581⟩,Z1424,Z2338,Z3637⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨(R Z940 u23 23),Z2029,Z2947,Z3971⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4101,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,Z2235,Z3439⟩,⟨Z618,Z1481,Z2367,Z3724⟩,⟨Z785,(R u98 Z1826 98),(R u55 Z2704 55),Z3909⟩,⟨(R u82 Z1010 82),Z2080,Z2997,Z3995⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
