import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2568070 : Store4 := (node (node (node (node (node (lf 548875) (lf 127008023044231) (lf 3318163) (lf 548875)) (node (lf 15100780697) (lf 136903762043093) (lf 105563585773596) (lf 15100780697)) (node (lf 12685025453) (lf 1933482) (lf 15369502784) (lf 12685025453)) (node (lf 136901614297257) (lf 8389501021) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13356032135) (lf 1704134) (lf 3211625) (lf 13356032135)) (node (lf 1400995) (lf 53332555767837) (lf 15435874334) (lf 1400995)) (node (lf 7583703057) (lf 1657386792527724592) (lf 131955757547606) (lf 7583703057)) (node (lf 1532075) (lf 3547567) (lf 1532075) (lf 1532075))) (node (node (lf 1187857) (lf 132506252353741) (lf 3219847) (lf 1187857)) (node (lf 6912532487) (lf 1908965) (lf 16107044899) (lf 6912532487)) (node (lf 92487031319405306755432466) (lf 112434676543674628493180980) (lf 138553901154406) (lf 92487031319405306755432466)) (node (lf 139100906021045) (lf 3408175) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 117659959222406) (lf 1761367) (lf 85772107743256) (lf 117659959222406)) (node (lf 1400875) (lf 108807456308923179341512744) (lf 136351656640566) (lf 1400875)) (node (lf 1396146674501828630) (lf 1693419988130267192) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1581245) (lf 3522875) (lf 1581245) (lf 1581245)))) (node (node (node (lf 1335435) (lf 7047159881) (lf 3490145) (lf 1335435)) (node (lf 12953264273) (lf 123709622509721) (lf 136349911810076) (lf 12953264273)) (node (lf 166029477363750) (lf 16175177933) (lf 136352327729216) (lf 166029477363750)) (node (lf 136901614182553) (lf 139104597409980) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 11476787339) (lf 1712209) (lf 3457393) (lf 11476787339)) (node (lf 10773348927599370633250) (lf 193520556802136) (lf 16912449566) (lf 10773348927599370633250)) (node (lf 62126769446953) (lf 132507057660081) (lf 126458870415456) (lf 62126769446953)) (node (lf 35738222026781) (lf 3440927) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1234013787166769171) (lf 8855446076609772716176) (lf 9663922192) (lf 1234013787166769171)) (node (lf 127005875298439) (lf 1612345848116297798) (lf 16912449571) (lf 127005875298439)) (node (lf 1482805) (lf 139104664576213) (lf 136355683172466) (lf 1482805)) (node (lf 139101174472885) (lf 3522863) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1286283) (lf 188022327394326) (lf 105563317338136) (lf 1286283)) (node (lf 12550774955) (lf 132506789404841) (lf 117660227125306) (lf 12550774955)) (node (lf 1515577) (lf 136905641238713) (lf 1515577) (lf 1515577)) (node (lf 11953940565911115726914) (lf 3473729) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 4764852231) (lf 14564335817) (lf 3260771) (lf 4764852231)) (node (lf 105563586494608) (lf 136904298930389) (lf 12214255646) (lf 105563586494608)) (node (lf 1450033) (lf 15906480301) (lf 15435874371) (lf 1450033)) (node (lf 3959840811) (lf 3162371) (lf 3959840811) (lf 3959840811))) (node (node (lf 1171471) (lf 16174948557) (lf 3277173) (lf 1171471)) (node (lf 1482921) (lf 1859683) (lf 12483584058) (lf 1482921)) (node (lf 132504104607913) (lf 132506722107568) (lf 138553498501216) (lf 132504104607913)) (node (lf 68723839311925) (lf 3178789) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 47830836387863) (lf 16242098388) (lf 105562780467216) (lf 47830836387863)) (node (lf 7046832169) (lf 128108608643271) (lf 12214362166) (lf 7046832169)) (node (lf 12416622771) (lf 139104933028021) (lf 12416622771) (lf 12416622771)) (node (lf 1581243) (lf 3326259) (lf 1581243) (lf 1581243))) (node (node (lf 1548445) (lf 66526963769431) (lf 126454038577176) (lf 1548445)) (node (lf 1417261) (lf 136905372803241) (lf 126456320278586) (lf 1417261)) (node (lf 35737953558553) (lf 136904768684216) (lf 35737953558553) (lf 35737953558553)) (node (lf 125358554317000) (lf 3260741) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 10134610055) (lf 7315628109) (lf 3424615) (lf 10134610055)) (node (lf 352291) (lf 123709622395033) (lf 14362001438) (lf 352291)) (node (lf 4362477609) (lf 9298240007367613317292) (lf 123159664394326) (lf 4362477609)) (node (lf 1548475) (lf 3350935) (lf 1548475) (lf 1548475))) (node (node (lf 2080497671) (lf 14027399313) (lf 3449251) (lf 2080497671)) (node (lf 1876149) (lf 827491) (lf 1335363) (lf 1876149)) (node (lf 1466419) (lf 16443662563) (lf 16913309820) (lf 1466419)) (node (lf 106115557187765) (lf 3162407) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 30238650327047) (lf 2007253) (lf 131951059927056) (lf 30238650327047)) (node (lf 15637749927) (lf 127008761233574) (lf 15369420854) (lf 15637749927)) (node (lf 16443154581) (lf 9298276040562678857908) (lf 16443154581) (lf 16443154581)) (node (lf 1581121) (lf 3473719) (lf 1581121) (lf 1581121))) (node (node (lf 19193389070) (lf 66526963769429) (lf 138548666662936) (lf 19193389070)) (node (lf 11879686315) (lf 9150634525732254580904) (lf 138550948364346) (lf 11879686315)) (node (lf 66524816023605) (lf 207816020082746) (lf 66524816023605) (lf 66524816023605)) (node (lf 13490512007) (lf 3424599) (lf 13490512007) (lf 13490512007))))) (node (node (node (node (lf 9518817198302440800262) (lf 1035945575462789254) (lf 3375457) (lf 9518817198302440800262)) (node (lf 12953297041) (lf 119311441764505) (lf 117658213859356) (lf 12953297041)) (node (lf 15906250925) (lf 1851562) (lf 126456722931776) (lf 15906250925)) (node (lf 136902151184565) (lf 8389500989) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 110511187370119) (lf 1704078) (lf 3342697) (lf 110511187370119)) (node (lf 1466531) (lf 53332555702301) (lf 16107044894) (lf 1466531)) (node (lf 35737416605713) (lf 1657386792259289136) (lf 133055269191766) (lf 35737416605713)) (node (lf 1548349) (lf 3391763) (lf 1548349) (lf 1548349))) (node (node (lf 7674638247921714299016) (lf 132505178579089) (lf 3342715) (lf 7674638247921714299016)) (node (lf 88859811120682653817520134) (lf 1941733) (lf 16241680498) (lf 88859811120682653817520134)) (node (lf 133602945179827) (lf 139104933028083) (lf 133057014022256) (lf 133602945179827)) (node (lf 103916399599773) (lf 3440943) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1253401) (lf 188022394642502) (lf 10200793112) (lf 1253401)) (node (lf 3959791659) (lf 108807751456828358694338600) (lf 138550679928886) (lf 3959791659)) (node (lf 1396146674501730326) (lf 1693419988130136120) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 106115557171377) (lf 3350935) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 10872766598) (lf 14027399367) (lf 3514795) (lf 10872766598)) (node (lf 15100747921) (lf 136903762043081) (lf 138548935098396) (lf 15100747921)) (node (lf 166029477363726) (lf 16175177901) (lf 138551351017536) (lf 166029477363726)) (node (lf 1531963) (lf 16980541628) (lf 1531963) (lf 1531963))) (node (node (lf 1400971) (lf 62128917192777) (lf 3482023) (lf 1400971)) (node (lf 1384611) (lf 193520556802128) (lf 12214255651) (lf 1384611)) (node (lf 62126769446929) (lf 132506990739664) (lf 131956428636256) (lf 62126769446929)) (node (lf 68723839311931) (lf 3473695) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 116560313417877) (lf 1761493) (lf 10939924496) (lf 116560313417877)) (node (lf 819747502366670982) (lf 1612345848116297766) (lf 16912769148) (lf 819747502366670982)) (node (lf 7852171315) (lf 139104664576181) (lf 138554706460786) (lf 7852171315)) (node (lf 139101174472877) (lf 3162419) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 1532061) (lf 14430036119) (lf 10201096216) (lf 1532061)) (node (lf 11611234443) (lf 136904835915977) (lf 123157785346106) (lf 11611234443)) (node (lf 35737953558581) (lf 136905574121688) (lf 35737953558581) (lf 35737953558581)) (node (lf 1679561) (lf 3506497) (lf 1679561) (lf 1679561)))) (node (node (node (lf 4764917767) (lf 15638077641) (lf 3309923) (lf 4764917767)) (node (lf 123158188490904) (lf 123709622493337) (lf 12482723870) (lf 123158188490904)) (node (lf 4362477613) (lf 139104396091597) (lf 16107044931) (lf 4362477613)) (node (lf 1414163272303001642) (lf 3187075) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 17043571204107) (lf 14027432081) (lf 3342709) (lf 17043571204107)) (node (lf 1876137) (lf 13060808269526108487714) (lf 12885426211) (lf 1876137)) (node (lf 132503030800529) (lf 1085497268139327664) (lf 16242221170) (lf 132503030800529)) (node (lf 35738221912093) (lf 3195173) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 47832447000599) (lf 6241853525) (lf 9664225296) (lf 47832447000599)) (node (lf 7046897705) (lf 127558852821190) (lf 117659958689846) (lf 7046897705)) (node (lf 12685090997) (lf 9298276040563618513076) (lf 12685090997) (lf 12685090997)) (node (lf 1581239) (lf 3359031) (lf 1581239) (lf 1581239))) (node (node (lf 157232243326990) (lf 53332287348761) (lf 131951596797976) (lf 157232243326990)) (node (lf 4094009387) (lf 132506789159081) (lf 131953878499386) (lf 4094009387)) (node (lf 66524816023607) (lf 1024115) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630279) (lf 3293509) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208351879) (lf 15906513101) (lf 3457383) (lf 11208351879)) (node (lf 417827) (lf 136904298930329) (lf 15033171998) (lf 417827)) (node (lf 7583703081) (lf 1974385) (lf 14362124374) (lf 7583703081)) (node (lf 12685107371) (lf 3449251) (lf 12685107371) (lf 12685107371))) (node (node (lf 9731956875) (lf 16175079633) (lf 3473785) (lf 9731956875)) (node (lf 1026919682631073954) (lf 860261) (lf 14362001443) (lf 1026919682631073954)) (node (lf 32439284441139) (lf 134156727894194) (lf 131956831289446) (lf 32439284441139)) (node (lf 106115557187757) (lf 3162411) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 47830836371463) (lf 1745045) (lf 133050571571216) (lf 47830836371463)) (node (lf 12416589993) (lf 1908841) (lf 126456051843126) (lf 12416589993)) (node (lf 1499191) (lf 2039929) (lf 1499191) (lf 1499191)) (node (lf 175926223011896) (lf 3506487) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 157232243326990) (lf 66526963769369) (lf 10469228572) (lf 157232243326990)) (node (lf 12684992683) (lf 9150666052578913616040) (lf 12885450816) (lf 12684992683)) (node (lf 66524816023593) (lf 2072701) (lf 66524816023593) (lf 66524816023593)) (node (lf 15503909063) (lf 3473751) (lf 15503909063) (lf 15503909063))))) (node (node (node (node (lf 1138823) (lf 1646665) (lf 3440993) (lf 1138823)) (node (lf 15100780689) (lf 123709622509769) (lf 131951865233436) (lf 15100780689)) (node (lf 15906349229) (lf 1941613) (lf 131954281152576) (lf 15906349229)) (node (lf 136901614280857) (lf 8389369917) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 2885804043) (lf 13960265870) (lf 3285391) (lf 2885804043)) (node (lf 1859747) (lf 68725987057693) (lf 16241279006) (lf 1859747)) (node (lf 62126769446957) (lf 132507057856721) (lf 136353804124246) (lf 62126769446957)) (node (lf 35738222026805) (lf 3522841) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 3422724115) (lf 132506252353737) (lf 3416479) (lf 3422724115)) (node (lf 127005875314855) (lf 2007269) (lf 16643981347) (lf 127005875314855)) (node (lf 133603213615283) (lf 136905641320661) (lf 136355548954736) (lf 133603213615283)) (node (lf 139100906021037) (lf 3457327) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 10330573028832560988180) (lf 188022394642454) (lf 100065759117336) (lf 10330573028832560988180)) (node (lf 3959775243) (lf 136905372803303) (lf 105565599039546) (lf 3959775243)) (node (lf 1396146124410372118) (lf 1693419987324829752) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 581699) (lf 3375425) (lf 581699) (lf 581699)))) (node (node (node (lf 1543626759) (lf 14564270279) (lf 3539297) (lf 1543626759)) (node (lf 15101075609) (lf 119311441666201) (lf 286750) (lf 15101075609)) (node (lf 166029477330958) (lf 16980484301) (lf 14362001475) (lf 166029477330958)) (node (lf 4094124083) (lf 16980476092) (lf 4094124083) (lf 4094124083))) (node (node (lf 112711552835723) (lf 62128917192721) (lf 3506545) (lf 112711552835723)) (node (lf 1482915) (lf 193520556769360) (lf 12215148598) (lf 1482915)) (node (lf 132504104607917) (lf 132506990739632) (lf 133055940280416) (lf 132504104607917)) (node (lf 68723570860061) (lf 3490079) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1237015) (lf 1990869) (lf 100065222246416) (lf 1237015)) (node (lf 1384489) (lf 1612345848116068390) (lf 102266795671606) (lf 1384489)) (node (lf 7852236853) (lf 134706483601589) (lf 138555109113976) (lf 7852236853)) (node (lf 139100905906333) (lf 3277107) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1532043) (lf 118761685827734) (lf 117657945423896) (lf 1532043)) (node (lf 12550758539) (lf 136904835915945) (lf 12483076154) (lf 12550758539)) (node (lf 66524279136309) (lf 136905574121656) (lf 66524279136309) (lf 66524279136309)) (node (lf 1745097) (lf 3522881) (lf 1745097) (lf 1745097)))) (node (node (node (lf 9597689991) (lf 15638143177) (lf 3342691) (lf 9597689991)) (node (lf 123158188490896) (lf 136903762026649) (lf 12885426206) (lf 123158188490896)) (node (lf 3288702993) (lf 139104396091565) (lf 16643981379) (lf 3288702993)) (node (lf 12685107379) (lf 3293443) (lf 12685107379) (lf 12685107379))) (node (node (lf 2080514063) (lf 15101206729) (lf 3375481) (lf 2080514063)) (node (lf 1482925) (lf 16309346531) (lf 12886237248) (lf 1482925)) (node (lf 132504104607889) (lf 1990771) (lf 16643981413) (lf 132504104607889)) (node (lf 68723839311917) (lf 3309861) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 30238650327059) (lf 7852433429) (lf 117657408552976) (lf 30238650327059)) (node (lf 11879653543) (lf 127558852821158) (lf 123157516910646) (lf 11879653543)) (node (lf 16443187381) (lf 9150688575524852891828) (lf 16443187381) (lf 16443187381)) (node (lf 1532087) (lf 3408183) (lf 1532087) (lf 1532087))) (node (node (lf 157232243326990) (lf 66526426882121) (lf 133051108442136) (lf 157232243326990)) (node (lf 4094042157) (lf 136904835670185) (lf 133053390143546) (lf 4094042157)) (node (lf 66524279136297) (lf 1024059) (lf 66524279136297) (lf 66524279136297)) (node (lf 12027664485213765386246) (lf 3342663) (lf 12027664485213765386246) (lf 12027664485213765386246)))) (node (node (node (lf 13355835527) (lf 14027432077) (lf 3506535) (lf 13355835527)) (node (lf 811043) (lf 136903761928345) (lf 827422) (lf 811043)) (node (lf 4362477585) (lf 62129454063665) (lf 15369683030) (lf 4362477585)) (node (lf 12550824107) (lf 3482023) (lf 12550824107) (lf 12550824107))) (node (node (lf 9731956871) (lf 15101206673) (lf 3539321) (lf 9731956871)) (node (lf 1368103) (lf 958565) (lf 14362632278) (lf 1368103)) (node (lf 63225610018867) (lf 2007157) (lf 133056342933606) (lf 63225610018867)) (node (lf 139101174472891) (lf 3309867) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 47832447049751) (lf 16443449557) (lf 136349106503696) (lf 47832447049751)) (node (lf 15637815465) (lf 66528037642343) (lf 131953610063926) (lf 15637815465)) (node (lf 31339772796951) (lf 66527500640313) (lf 31339772796951) (lf 31339772796951)) (node (lf 175926223011888) (lf 3522871) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 157232243326990) (lf 103972048106303450790821912) (lf 100066027552796) (lf 157232243326990)) (node (lf 11611234445) (lf 1933538) (lf 117660629778496) (lf 11611234445)) (node (lf 66524816023577) (lf 8389566557) (lf 66524816023577) (lf 66524816023577)) (node (lf 14430036103) (lf 3539287) (lf 14430036103) (lf 14430036103))))) (node (node (node (node (lf 1335431) (lf 7047094345) (lf 3473761) (lf 1335431)) (node (lf 15101075613) (lf 136904298930391) (lf 133051376877596) (lf 15101075613)) (node (lf 8707709976289488486540) (lf 16980517101) (lf 133053792796736) (lf 8707709976289488486540)) (node (lf 136902151184553) (lf 16980541676) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 1171595) (lf 1622158) (lf 3375473) (lf 1171595)) (node (lf 434221) (lf 1843297) (lf 16643981342) (lf 434221)) (node (lf 35737416572945) (lf 132507057856689) (lf 138552827412566) (lf 35737416572945)) (node (lf 35738222026797) (lf 3359007) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 3422740499) (lf 132506252353681) (lf 3383707) (lf 3422740499)) (node (lf 127004935774343) (lf 1892455) (lf 16644333688) (lf 127004935774343)) (node (lf 837769598330101922) (lf 136905641320629) (lf 138554572243056) (lf 837769598330101922)) (node (lf 139100906021021) (lf 3506479) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7969822186296669536392) (lf 1540279456911376406) (lf 102264782405656) (lf 7969822186296669536392)) (node (lf 10994520700901422022666) (lf 132506789404873) (lf 12482797626) (lf 10994520700901422022666)) (node (lf 12416639143) (lf 136905641238745) (lf 12416639143) (lf 12416639143)) (node (lf 811075) (lf 3440961) (lf 811075) (lf 811075)))) (node (node (node (lf 2617368583) (lf 15638012103) (lf 3162467) (lf 2617368583)) (node (lf 15101075601) (lf 136903762043033) (lf 1335326) (lf 15101075601)) (node (lf 166029074677774) (lf 16980484269) (lf 827459) (lf 166029074677774)) (node (lf 4094124075) (lf 139104597409980) (lf 4094124075) (lf 4094124075))) (node (node (lf 112711552966797) (lf 15101206733) (lf 3539313) (lf 112711552966797)) (node (lf 1417385) (lf 15101264080) (lf 12482723875) (lf 1417385)) (node (lf 132503030833297) (lf 132506990543024) (lf 136354475212896) (lf 132503030833297)) (node (lf 35738221977629) (lf 3522847) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 30238650343447) (lf 1990871) (lf 102264245534736) (lf 30238650343447)) (node (lf 3825541159) (lf 1612345298024710182) (lf 105565330604086) (lf 3825541159)) (node (lf 7852171285) (lf 139104933028053) (lf 7852171285) (lf 7852171285)) (node (lf 7084401006900703232156) (lf 3309875) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 12483526794) (lf 1777753) (lf 123155503644696) (lf 12483526794)) (node (lf 837764100167843978) (lf 136905372803273) (lf 15369453626) (lf 837764100167843978)) (node (lf 35737953558569) (lf 136905573990584) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745101) (lf 3547567) (lf 1745101) (lf 1745101)))) (node (node (node (lf 13355786375) (lf 15638012041) (lf 3359079) (lf 13355786375)) (node (lf 319523) (lf 136904298930377) (lf 548894) (lf 319523)) (node (lf 7583703085) (lf 132507057627309) (lf 16912449603) (lf 7583703085)) (node (lf 12685107371) (lf 3326211) (lf 12685107371) (lf 12685107371))) (node (node (lf 2080497675) (lf 16174948553) (lf 3424633) (lf 2080497675)) (node (lf 1876141) (lf 1089997568963535010) (lf 548899) (lf 1876141)) (node (lf 864788446778294416) (lf 7852679219) (lf 16644874360) (lf 864788446778294416)) (node (lf 68723839311901) (lf 3326245) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 47830836371475) (lf 1777877) (lf 123154966773776) (lf 47830836371475)) (node (lf 12416524455) (lf 127558852591782) (lf 12214640694) (lf 12416524455)) (node (lf 16443220149) (lf 9298262528114529304756) (lf 16443220149) (lf 16443220149)) (node (lf 12886425782) (lf 3424567) (lf 12886425782) (lf 12886425782))) (node (node (lf 19193389078) (lf 66526426882073) (lf 136349643374616) (lf 19193389078)) (node (lf 7315365933) (lf 8855486620552901755048) (lf 136351925076026) (lf 7315365933)) (node (lf 66524279136281) (lf 942139) (lf 66524279136281) (lf 66524279136281)) (node (lf 15503794375) (lf 3359063) (lf 15503794375) (lf 15503794375)))) (node (node (node (lf 13355901063) (lf 129756332400780) (lf 3539303) (lf 13355901063)) (node (lf 1368227) (lf 8265118743802991411352) (lf 1875998) (lf 1368227)) (node (lf 7583834161) (lf 1657386792527921200) (lf 126458199326806) (lf 7583834161)) (node (lf 1532083) (lf 3514795) (lf 1532083) (lf 1532083))) (node (node (lf 79174434898054) (lf 16174948497) (lf 3187075) (lf 79174434898054)) (node (lf 6912663591) (lf 1876195) (lf 15033720928) (lf 6912663591)) (node (lf 32439284424723) (lf 68727597867061) (lf 136354877866086) (lf 32439284424723)) (node (lf 103916399665309) (lf 3359023) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 118207768879239) (lf 16443416725) (lf 138548129792016) (lf 118207768879239)) (node (lf 15637881001) (lf 66528037642313) (lf 133053121708086) (lf 15637881001)) (node (lf 1396146674501828646) (lf 1693419988130267224) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 175926222979120) (lf 3391803) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 10537345169) (lf 123709622509781) (lf 102265050841116) (lf 10537345169)) (node (lf 15906218155) (lf 15839543466) (lf 123158187999296) (lf 15906218155)) (node (lf 136901614297269) (lf 8389566525) (lf 136901614297269) (lf 136901614297269)) (node (lf 15503777927) (lf 3277145) (lf 15503777927) (lf 15503777927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11422a7c12108ad 0x88a2a8c121023e 0x105a2a9c2270416 0x111c1d34417888e) (w 0x1dc2aac3e5074f 0x14a416e852e8aaf 0x156e22383e48ab3 0x88a2aec029007d)) (q (w 0xe7421d455f8466 0xfb221dc41b06c2 0xe7c1f543ed8742 0xbf22b0c3ad03be) (w 0x10e421b45638672 0xd842b3c3e70acb 0x15ae15a82d28ad3 0xefa146c28d03e1))) (q (q (w 0x10e420243bf888e 0x10de1568405886e 0xb741af456d86c6 0x15be1d3840286bf) (w 0xab22b8c4470869 0x8b422445738ade 0xe7420d45758946 0x15de2b980768837)) (q (w 0x7c22b8c57107a5 0xeba119c2330472 0x2fc08443af8742 0x15ee1df84268af3) (w 0xeaa2bec11f03bd 0xab2215c3c50856 0x17c136457f845a 0xab41ae83228b03)))) (q (q (q (w 0xf94201842703be 0x1616051800a8b07 0xf2a2c3c23d0449 0x10ac03c43cb887e) (w 0x162e0a881468b13 0x4322c6c3070655 0xeac2c7c39d078a 0xa3c1b8459180f6)) (q (w 0x165618382fc8b27 0x10222cbc4bd0015 0x166e1f585998816 0x2a1cdc39b07ad) (w 0x11141ef43d780d2 0x1ac25883d687bf 0x1676265800a87af 0x2a25ac4b50015))) (q (q (w 0x12c400544bf897e 0x167e04684948963 0xa322d0c1fb0441 0x166c0ee42838506) (w 0xf161ce83c4851b 0x7c22c7c58f07d1 0x169628085a3845e 0xd8a1e9c44707a5)) (q (w 0xf4c1f245a78ace 0xf6a2d5c1630b53 0xeb40b185ad873e 0xb0c16283868b5f) (w 0xfe621c83f88b63 0x16d613385b38752 0xea2223c44707ed 0x16b40b245b78736))))) (q (q (q (q (w 0x12b400545ad875a 0xf261d083c8895b 0x13f426981730a49 0x134c13884e08b73) (w 0xe7c1d645bb89aa 0xeb62ad83f6873f 0x135427f81730a5d 0x147425e80ba87ef)) (q (w 0x14e426580ba897b 0x2a41cc83b68997 0xede1a1836e8733 0xbfa29cc3430675) (w 0x163c0ee455b856a 0x1ce2db80728b7b 0x16fe29082e50a3d 0x6ae0d581a90915))) (q (q (w 0x122e24381a909e9 0xcc22b0c56100f5 0xbe22e0c0d501b2 0x170e197832d0426) (w 0x171616082c506d9 0xc022e3c39d0851 0x9222e4c0fb020a 0x77a2e5c1ed03de)) (q (w 0x7f411345cd823a 0x89611482248b9f 0xc1d8843f0721 0xb6c1b045d18152) (w 0xe4c1c880028ba7 0xe4e10582028723 0x15c60b1857106c9 0xe4e11383930445)))) (q (q (q (w 0x17560b8817308ed 0x175e014806b01dd 0xf822ecc23703e1 0x5dc1b143a18742) (w 0x176e05f82ce87c3 0xade05282bf056d 0x77a2eec02b0605 0xb741b245df82e6)) (q (w 0x178e18382fe8bc3 0xe76214839d07d1 0x68c1c5442983be 0x179e18383868bcb) (w 0x5822f4c1730929 0x5dc027807380e6 0xe340ab83868bd7 0x17be18283868bdb))) (q (q (w 0xe322f8c25904a1 0x15ec08545f3860a 0x17de11d82ae8beb 0x11622fcc34f0715) (w 0x109a2fdc11f023a 0x5dc28445fd888e 0x106621c84188bff 0x169221cc1fb044d)) (q (w 0x6b424045a5846a 0xcbc06e82f8835b 0x9740f842f98656 0x9fc14281f08903) (w 0x180e08081ce8c03 0x7c214bc29703e1 0x37c17b4605841a 0x168a303c36b06de)))))) (q (q (q (q (q (w 0x17d41904235846a 0x17d61cd81608b47 0x174609d813f0ba1 0x7c2055c0ab0015) (w 0x9741c34245848a 0x182e05f84708c13 0x1602205c40b0859 0x37c1b7442d8506)) (q (w 0xd422640df86d6 0x1dc2d982648b03 0x183e02880768c1b 0x1846109820b05ad) (w 0x4161c58105070d 0x76a309c1b703b5 0x4c419645a78b4e 0xa6414981f08c2b))) (q (q (w 0xa4614882968527 0x1e2122c2410489 0x10dc1b242978ae6 0x88a14cc2dd04f6) (w 0xc3417e4437804e 0x102620584088ae7 0x1da205c5b702c1 0xba416a45b58b6a)) (q (w 0x185e05d8319018e 0x1ea192c32506d5 0x3b42c2461980ba 0xf761f783dc8c37) (w 0x1876111801d0441 0xaaa30fc2210406 0x17f41314621845a 0x188e02e80768bfb)))) (q (q (q (w 0xb22312c24d03e1 0x35c1b8462785ba 0xdaa314c2ed05aa 0xd0c1c3462b85ca) (w 0xfce1f981e88c5b 0xe1a317c05d02c1 0x8a415646318692 0x18d6172832a8c67)) (q (w 0x32a31bc17103bd 0xb141aa40cb813e 0xd5e162835686ab 0xd4a077c0a101dd) (w 0x28c0a34353858a 0xd661628358828f 0xbea17bc2c105ed 0xb0c18c42fb8582))) (q (q (w 0x28e051858a8633 0xd02170c2bb05c1 0x26407342bd857a 0xb8e15d82e281cf) (w 0x30a04dc09b0281 0x7940fa40c3812e 0x7d604e82b28283 0x185a159c0a10bad)) (q (w 0xe540014341800e 0xe1cb8002872b 0x2a2024c3a30091 0xecc05443978762) (w 0x2a61da80a88747 0xde20f4c3f103d1 0x111402443798886 0xe961f783a48093))))) (q (q (q (q (w 0xee21d8c43f081d 0x10fc1dd43b3887e 0xe8e22083a2876b 0x7a21dcc4250821) (w 0x10041ca41e9884a 0xeee20083f2872b 0xa1e8c3e307a1 0x27c005400387c6)) (q (w 0x2b6056800a813f 0x2a052c0a50015 0x12e400540a18142 0xfbe247800a87c7) (w 0x2a1f8c4c30015 0x112c00543f3898e 0x1e00380ba8017 0x7d2004c0090175))) (q (q (w 0xc0205dc2b903ce 0xb0c1a041f58056 0xd0606481468573 0x100600480070b09) (w 0xe760ee839d0641 0xc82207c2590675 0xc20a44118b8e 0x77c2b38364884b)) (q (w 0xcac08882db087f 0x6f41c64441865e 0xcf40d185a68887 0x1443064445871a) (w 0xc0c07f83188897 0xb82247c2fd0633 0x89a170c3a30842 0xd3c1c343a383e6)))) (q (q (q (w 0x12e60ab838c8843 0xe1c1c6815706a9 0x131e080838c8987 0x159e107820b0655) (w 0x162e19782130659 0xcea2ebc2b505f9 0xc2417e460d8696 0x108e1cc84228c2f)) (q (w 0x166e0ed859b0551 0x76a31cc0fb01dd 0x83c16a463b86fe 0x6641c6463d85b2) (w 0x190615282a88c7f 0x9b2321c2290881 0x8542c646458402 0x51419d46478422))) (q (q (w 0x7bc12846498696 0x193618684c28c97 0x32a327c3130985 0x8616a82d30042) (w 0xb54314837102ce 0x19460b4836c82cf 0x7c2329c2ef03e1 0x3ba140c28b0502)) (q (w 0xc0c188828b8056 0xa540f8465585fa 0x17241c64657853a 0x7141c64659861e) (w 0x7041c5465b861e 0xc3431f465d86a2 0xdc232fc2810c7f 0xc1c178832d01b6))))))) (q (q (q (q (q (q (w 0x18a6314802081b7 0xe22330c04f00ed 0xad40b34663862a 0x2ec1d8839682cf) (w 0x199e07f80ee8ccb 0x19a210c42103e1 0x5e101801f002e 0x88a101c64d03e1)) (q (w 0xaa2014c3030052 0x4a41cc4405880a 0x8a42c64125824a 0x19a611885a08c9b) (w 0x59a118c2310bb1 0x7ac30f416785ca 0x191c30481f08bb3 0xd0c2f3461f860e))) (q (q (w 0x185617486148c8f 0x892335c2710559 0x7bc327422583e6 0xbb40c483708c9f) (w 0xbb610d81f08313 0xc8a336c14d06c1 0x8b42bf866f8812 0x19ce1a583888ce3)) (q (w 0xcea337c66f0559 0xed40734675856a 0x5f42704677872e 0x19ee20682aa8cf3) (w 0x133233ec2b50605 0x8fc111467f86ea 0x9ec0be859a8d03 0x44c08c83968d07)))) (q (q (q (w 0x1a160bd83988233 0x10fa343c2b70605 0xe3221fc11f05ba 0x12b2344c1010206) (w 0xc62345c03d0076 0x7c218cc5d7056a 0xd1c19d468d842a 0x16ac0ef468f828a)) (q (w 0x36406545ab82e2 0x115a065c2d305b2 0x4742958691847e 0x199c17e4693823e) (w 0x85416b46678606 0x1a5e0fd82d88d2b 0xc0234cc1fb0195 0x171429b469b860a))) (q (q (w 0xed61da83968a6f 0xb5a2e2c11f0c6d 0x9bc1af42d783f6 0x6c00e82d886bf) (w 0x1a76070869a8c6f 0xdb234fc0bf0a51 0x8431480d704ba 0x7dc34a40d785aa)) (q (w 0x1a56177832a84bb 0x67417f830f0801 0xdac05181510582 0xe2a350c36f01be) (w 0x6561a1833b032a 0x28c05c868d06d9 0x1a840ca868d828e 0xe1a0cac3430676))))) (q (q (q (q (w 0x7141c446a1861a 0x5441608401061e 0xdbc06f836b0146 0x1a8c12b81948d47) (w 0x6561a1833b0d42 0xcec346819d0605 0xdd42a3468d84ae 0xa407746a389e6)) (q (w 0x6740a380b50436 0xcec34682fd0606 0x51e34f84d48053 0x1a3608f80bf0b55) (w 0x1a7e27583750a61 0x1ca352c30b05fd 0x3a4181407380ba 0xdbc0a884010146))) (q (q (w 0xa41b582c101be 0x1c1f840298676 0x12c2051c5330012 0x5462778009000e) (w 0x127c003800907dd 0x101620283628963 0xb52353c2b505b1 0x105c16546a9856a)) (q (w 0x1ab618782fe8d57 0xa621a9c38d06a5 0xc1c1964299845a 0x1ac61a183888d5f) (w 0x1ace1ba80e90925 0x1ad608f82dd063d 0xb54169820b0b81 0x4cc25842d385e6)))) (q (q (q (w 0x103c0f845c1825e 0xc1c25c85e68d6f 0x1ae618a838c8973 0xc5435c81010b15) (w 0x1af61bb84a48d77 0x124c12283870692 0x127c18a838d038a 0xe340e581cd012a)) (q (w 0x9641c341cd862a 0x73412181f10d7f 0x73618a849f0d76 0xab20e3c1c70121) (w 0x19361f585990c9a 0x68c0ee81110659 0x9bc183864d071a 0x74424a464d85e2))) (q (q (w 0x17040e3464d8c9a 0xc4c199838d0886 0x126c148829b0482 0x36c178849f0c9a) (w 0x1af206dc65d0962 0x37c06d84930686 0xd440a9838a81b7 0x9061838388838f)) (q (w 0xd440e3c1c706dd 0x36e06d84b10667 0xd9e06d83670bcd 0x91424d828d0559) (w 0x127c1c686090346 0xca424a822904de 0xa362c681110262 0x10341f6865103b5)))))) (q (q (q (q (q (w 0x61c1b64329855a 0x68c19484950887 0x7c424d834f0716 0xa3419683130522) (w 0x844114826f093e 0xd9c06d84b10b1a 0x36c1a885e681b7 0x854106856a81b7)) (q (w 0x7fc01583ee851b 0xd9e07f85d68653 0xca615a83290605 0xc0a2e0c3750951) (w 0xb9c0f846098c36 0x7ac18c461b8612 0x186e1a5861b05f6 0x50c19d840f068e))) (q (q (w 0x3ac2eb80cb0962 0xb6406c849f000a 0x3ae194856b056a 0x3ba326c68f01dd) (w 0x186a328c33b028a 0x12c43268651069a 0xb6406c849f01fe 0x3ac194856b056a)) (q (w 0x127e0ea80ee869b 0x26c1e581190211 0xf740b1815f008e 0x5cc1b0843d0792) (w 0x127424681d1092a 0xb6c19a80ef0316 0x52407080bd0ad6 0x127c24884a7067a)))) (q (q (q (w 0x3ac05a864d0ca2 0x123615a832905b2 0xfba24ec59f0935 0x1acc25843418682) (w 0xad416c80d9091a 0xb6224fc3290ad6 0x73419743418682 0x8b424e8462839b)) (q (w 0xd84191817702e6 0xf0c1df8565084e 0x124422481210212 0xfbc31b80c90086) (w 0x128c17d8213042e 0x12a41a184a7039a 0xd0419d833d093e 0x12c407c80fd01d2))) (q (q (w 0x384075834d091a 0xb6406c80bd05b6 0xc0c194856b056a 0x17042494043856a) (w 0x13dc13b84668193 0x138413b846481b3 0x9c413b846e81d7 0x11dc139852e81fb)) (q (w 0x9ec23640fd81fa 0x3f607e85250a32 0xe32021c0430949 0x86c24041cd861a) (w 0x85e108838d0716 0xcea11bc2370d29 0x1ba16cc40f06b2 0xb0c1964329800a))))) (q (q (q (q (w 0xb742a643418582 0x78c1c4434d8a82 0xb8e21182e283c7 0xe4a1acc15706d9) (w 0xd4c3314423800a 0x240524353862a 0xd5a23bc2bf000e 0x3ac269435784b2)) (q (w 0x120616e836081d7 0xdc2246c22d0ad9 0x10a24ec2130422 0x14c2b8449f86e6) (w 0x11da258c17704ee 0x110e1b684430306 0xb9431480d70c09 0x15b600380a081af))) (q (q (w 0x85e1b882170661 0x15c6059813105e2 0x85e1ad8537042d 0xd3c0f883130719) (w 0x14dc10b82ef0716 0xc9c1b6421786b6 0x178a189c2170712 0x24003859f8142)) (q (w 0xb141a885c188ee 0x85c09685710626 0xc4e1bb8150842f 0x100429c80a3037a) (w 0x72c1ad853708ee 0xdb210bc2170392 0xbc435745378686 0x7c210bc2170262)))) (q (q (q (w 0x11dc2cf42438486 0x15c610b8183030e 0x11dc0c580ef0bc5 0x167e10b8183030e) (w 0x167c27781bd0711 0x60c2b88007058a 0x6f61838217030e 0xb1416081e30d5d)) (q (w 0x61c18381bd0012 0x198a0dec2170306 0x4b410b832d06d2 0x6f618381bd0396) (w 0x78e02e804f08d9 0x78c232805109a5 0x138405f853e80a3 0x85e11f833083c7))) (q (q (w 0x1ad21b4c05d02c5 0x10fa1c4c11f0852 0x47c0ee442982fa 0x167e1bb852c8ae3) (w 0x178e08e80350ac1 0xdaa1e8c3d10865 0x14121b5c2c50582 0x1e2219c5fb0aa2)) (q (w 0xd424c4551806a 0x186e1ba84e88c0b 0x1992314c3730a45 0x69c332464d867e) (w 0x204236465186ee 0x9601280e68cbb 0x432073c6290a4d 0x18f2012c109004a)))))))) (q (q (q (q (q (q (q (w 0x3c0614663817a 0x1a12007c1090216 0x7742be81a7034a 0x5b41cc40c3823e) (w 0x18f40f8439982ea 0xe5c1d9800e8ccb 0xf401d80a4801f 0x8a411684550446)) (q (w 0x186e30d85268767 0x88a342c3770a45 0x20424146958076 0x1aee18483008d67) (w 0x1762360c33f06c1 0x1641c846c3845e 0x171c2f9832080b3 0xd0c1c545f387d2))) (q (q (w 0x174e19e85d28d8b 0x147a363c3070719 0x6342fa46758cea 0xaba2fac0770752) (w 0x72c25e46c9846a 0x148c18786b08d97 0x35a366c4bd06ee 0x35e15a856b0c2e)) (q (w 0x16209ac135042d 0x2ec165405980aa 0x1b461a782308d9f 0x1b2a369c2b50329) (w 0xc7c29046cb8392 0x162c31882428dab 0x148422a8307065e 0x44428e8117022a)))) (q (q (q (w 0x45e01b8498822b 0x46c29083070b85 0x45408b85d1019a 0x43c084800d0222) (w 0x12ec28e851b0a1a 0x1aba08dc0bf058e 0xb6c16e85210262 0x2ec00984248487)) (q (w 0x19ca009c2cb059a 0x148436584bd060e 0xaf2121c2dd0486 0x2ec13c83b90862) (w 0x9e6165836106ca 0x90c290812d0d5d 0x9e2121c2db05ba 0x58a212c5650832))) (q (q (w 0x9e208dc0bf0236 0xf641e9841b086a 0xdec21283c30236 0x4ec05f85230a4a) (w 0x174401c84988237 0x43c0848117022a 0x5d425d851b0a1a 0x1f424c413b8a4a)) (q (w 0x1092008c011084b 0x104c0088395022e 0xe7c16582cd0176 0x4ec1e183c70832) (w 0x4fc05f84bb0a1a 0x90c0c8811b02ba 0x14640eb83770a46 0x134c29284e90c36))))) (q (q (q (q (w 0x4ee02a84988237 0x2fc25d850d0026 0x1241ca401389a6 0x64c07280130022) (w 0x9e405d814f0826 0x10d416582cd06c2 0xf4c20d839f07be 0x57c1ec83db07aa)) (q (w 0x14641bd84bb0a1a 0x148c12184d3017e 0x75c29284e906ee 0x64a008c11b0c36) (w 0x2ec165841f0742 0x42408a8399082a 0x2fc29184bb0a36 0xf041ef81928027))) (q (q (w 0x16424c40138026 0xb2c20f83dd02ca 0xe641cb84150176 0x5d400980e501c6) (w 0x90c08d801102da 0x12ec28d850d017e 0x14940eb861b09a6 0x4627483770a46)) (q (w 0xad433e802b0ccd 0x44024c51f0027 0x4627483770a46 0x16601c80370729) (w 0x60c0c386cb0d99 0xc3412b81f081cb 0xedc29b82150c5a 0x441bb852301ca)))) (q (q (q (w 0x75c30d84e90a3a 0x3d407181088023 0xcd412186ce81c7 0x109c36386d4822b) (w 0x3d407b80e3077e 0x19b413c40e38346 0xf641e9841b086a 0x341ca40f582be)) (q (w 0x43c0b281170276 0x45420f83c907ba 0x5d41cc80a9082a 0x90c07180f502da) (w 0x12ec28d850d017e 0x124291837b09a6 0x6340eb85190c36 0xddc2918011031e))) (q (q (w 0x1b14292400d89d2 0x68c1bb8523001a 0x3630d84e90022 0x91c008c307065d) (w 0x47c08e852108aa 0xd2433240498222 0x14424c40e3856a 0x44318824481eb)) (q (w 0x19cc25e40f7860e 0x3dc09681310d96 0x17aa07bc51d060e 0x23c2368455006a) (w 0x8ec1984115811a 0x1984215810a822f 0x115423680350242 0x134c0c8808f011a)))))) (q (q (q (q (q (w 0xddc29180f70a42 0x13a430d800d03ae 0x75c29284d3022a 0xa42047c499001a) (w 0x39431683b7061a 0xddc29181d7011e 0x13a428e861b001a 0x5fc0c084bc801b)) (q (w 0x39603f846c811f 0x3de07c81030601 0xcbc19883170ca5 0x4cc09784bc8207) (w 0x46e25c861a822b 0x186c28e86310461 0x12f406e858d025f 0xc1c263861b060e))) (q (q (w 0x4bc00841318c36 0x46c30d83070262 0x46c15b82fc8237 0x183208dc61b060e) (w 0xe32097c2b50286 0xc1c2eb413181f6 0x186c274811b0d0a 0xfb42f281dc8237)) (q (w 0x18341d98323085e 0x47c00681430696 0xc142b183868267 0x7741f485c70d6a) (w 0x13f408f861b0346 0x50e03f84828277 0x42416480c10281 0x7741fa818f0ca2)))) (q (q (q (w 0xfb41e484170186 0x10bc2138179040a 0xd2435a838903e2 0xe341c58305061a) (w 0x147425e813b019a 0x47c1bb85230266 0xb74274851b0976 0x196427e85190c36)) (q (w 0x148430d85250a3e 0xc142eb40c18236 0x30e1f485c7063e 0xe341c5830d01c5) (w 0xb6c06181dd0346 0x147425e80c505aa 0x3409782b5023e 0xc3c098855a8187))) (q (q (w 0x30434285210186 0x186c27e84e90236 0x30e08080108183 0x31627486470d09) (w 0xb6c18f83050c59 0xc3c31640e38a6e 0x148c071808f0237 0x171c290800d06ee)) (q (w 0x13a40d181dd07d2 0x3040628521023e 0x1a12062c61b09fa 0x30406284e90d8a) (w 0x154422a40c18c36 0x120a062c2af047a 0x77c0d4817d0cba 0x158c2f340e383ba))))) (q (q (q (q (w 0xd7c1574133860e 0xc8c1c38229067a 0x148435a82dd060a 0x124292851f0266) (w 0x148c00980c109fa 0xf9c2b284e906ee 0x4e30d83e90b8e 0x1494009804901c5)) (q (w 0x186c06084fd09d2 0x23c14883b68027 0xd0c3168105061a 0xa44062408f8a3a) (w 0x126428e808f0c96 0x186c06083a7001a 0x1274157408f8026 0x17e40e6829103e2))) (q (q (w 0x7740ef81a302d2 0x30427e80490a3a 0x4c04783e50c36 0x1260b981da8027) (w 0x177a047c37d0b4d 0x16dc1b440c1823a 0x38e215810e818b 0xd42c8410580f6)) (q (w 0x4ee2aa80788267 0x77a0a0c1e504d1 0x19e4232414f824e 0x17fc234415d8baa) (w 0x14c231416d8baa 0x11e20bac26100a2 0xb9406b417f86e6 0x60e004856c81af)))) (q (q (q (w 0x2a20c6c30d0601 0x7740bd81790366 0xeaa0c9c11f0afa 0x17cc2be41a98822) (w 0x12e12f804a840b 0x90e24281b70a8d 0x166a122c3050351 0xdc212fc27102e6)) (q (w 0x16a41b4427985ca 0xe1404742c983be 0x76c2be8242811f 0x6141a3836e8487) (w 0xc5e1d88118859b 0x7c20dfc1bf0979 0x3e40c143498ae6 0x13cc24084f681f3))) (q (q (w 0x72423b434b89e2 0xdd426541c98396 0xdd42a5415182a2 0x13d21afc3770397) (w 0xdf61af84f906e6 0xe2607083050b45 0x150a1ccc49f0951 0x124a1d0c4f306ee)) (q (w 0x9ec27b43b18d7a 0xd9e1b3867c8767 0x12221d9c3b308cd 0xdd422743c1854a) (w 0x119c1bb84748787 0xf061e0854c87ab 0xf7e22a85510931 0xa7a1fac4010a71))))))) (q (q (q (q (q (q (w 0x14dc1db825705ea 0x104e1d780768823 0x109627b83750a99 0x9b2213c3730a4d) (w 0x3b4181442b83f6 0x24003809e81db 0x2618980a2800f 0x11e2051c3770a91)) (q (w 0x19c2189c46706ea 0x28c27b44318242 0x119e05083028147 0x12a240c5890215) (w 0x56c0ba404b82b2 0xd061a085c282eb 0xd4a171c2bb05c5 0x2dc0814353816a))) (q (q (w 0x1216036837c8207 0x13aa07fc0ff0305 0xddc249418386ee 0x116c1bb844e8913) (w 0x5060a0850c8927 0x1276274827109d5 0x11c628f827708e1 0x153224fc3730a8d)) (q (w 0xd424044b986e6 0x132e2cf84ea898f 0x127229bc37709ed 0x132c05182710d0a) (w 0x127624e84f68a73 0x53a2a8c3770a0d 0x8c4110414f82f6 0xe4e013839282f7)))) (q (q (q (w 0xada2b6c23f0d29 0x14113866703fe 0x964038838a8b13 0xb04161832a8b37) (w 0x15f408f858e8583 0x68c182839c8657 0x21423d458f870e 0x3d60ba80f488f7)) (q (w 0x9fc2d8824f0405 0x80e052846682eb 0xbf213fc1ff044d 0xbf215fc2bf0586) (w 0x5b426744678436 0x7400c826c82db 0x167e1b5860684db 0xe5a2d1c5af00ed))) (q (q (w 0x5740ef417982f2 0x169e1588666872f 0x14ee29d80bf09b9 0x922d4c04f0b55) (w 0x11dc1fa45af876a 0x15562aa857087eb 0x1242192c325070d 0xcba028c05101ea)) (q (w 0x9a207ac30b01ee 0x181422a40f78b66 0x9e40aa83568b67 0x33c08442798c56) (w 0xd5e1d78078819f 0x3a069c0d305c5 0x86c180400f819e 0xaf41e8809a819f))))) (q (q (q (q (w 0xb8e0db8570857b 0x76a1e8c27b0551 0x83411043ad875a 0x3dc03e420d8422) (w 0x170e06d84a68b6f 0x8c40f886350bb1 0x5740b64237846e 0x5b612c85e682bb)) (q (w 0x163417882c10b81 0x1704344832e8b83 0x1b42197c333060e 0xb161978325058a) (w 0x4e00981d30019 0xab20dfc1c3037d 0x100c1b281df063a 0xea41d3856507ca))) (q (q (w 0xc760a983588387 0x12f2192c1ff0141 0x16a20dcc1b90376 0x29c04d41bb823e) (w 0xefc1e9802502be 0x29e08f857d07ca 0xf3c05383350d0d 0x38402a8059077a)) (q (w 0xefc1e9810902c6 0x143425d857d07ca 0x15608f80bf058e 0x154c119825b002d) (w 0x157c11182270cae 0x11b402a85b90a3a 0xb1c0c584fd0376 0x16cc01884d3017e)))) (q (q (q (w 0x340e8800d0932 0xe7c03c849880b3 0x13f408f810d078e 0x744053c4d3017e) (w 0xf7a02cc059001a 0x6ee08683c7073e 0x392197c1d10019 0x1712072c48302e2)) (q (w 0x134c23680510aae 0xcce19784fd0932 0x1e4018855f091d 0xb8c1f283a7056a) (w 0x18a4199807f0906 0x16428f831b06f6 0xc6e19784fd0932 0x16e40f886630655))) (q (q (w 0xad43698573049a 0x13f402c851f0a3a 0xe2a195c527065e 0x882199c2590332) (w 0xccc11981f103ee 0x1440b885608667 0xd6624c84d308da 0x147c28e863f0665)) (q (w 0x3418d852700b2 0x89c0ff85968637 0xe7e1d383de8667 0xcac35982e307ca) (w 0x47c18d85b306b2 0x130a195c32f09fa 0xe1c25e818904b2 0x8a419083050bda)))))) (q (q (q (q (q (w 0x196c3258293055e 0x1474006832b01ce 0x10bc1ac80590a3e 0x126418d85b306ae) (w 0x16619784fd023e 0xffc13e839f0b05 0x94c10c820903d2 0x8b431083210646)) (q (w 0x18c02c85190afe 0xd5c1ac840d085e 0x47c18d84550b66 0x146c24c832f09fa) (w 0x15405340598a1a 0x764006818b09a6 0x15f202ac05902d2 0xc419940638276))) (q (q (w 0x1640b4806d00c6 0x3424c80550a3e 0x1660e884fc80ab 0xd8202ac00d00aa) (w 0x106c21a82cb0c9a 0x8d2031c3d907a6 0x29e157838b069e 0xb820c4c5990c41)) (q (w 0x15a430940d181a2 0x7a61ad84fd0b72 0x15429083070601 0x15436385208413) (w 0x826104800d032e 0x7740ef81b701c9 0x82407340e589a6 0x8660e286b881cf)))) (q (q (q (w 0xac4129c6170c49 0x2fc1f284170596 0xbcc2dc851f03b6 0x147426982f105d2) (w 0xb6c02a852101ce 0xee41e6427d89fa 0xb2c023809b0176 0xb8605f815f02c6)) (q (w 0x105c1e983350cea 0xb9c15a825285e7 0x12f407d86a484a7 0xb8416581490562) (w 0x1474129851f017e 0x105c1e982db066a 0x149c0c5861307ca 0x94e0df848309fa))) (q (q (w 0x11b432b81970d75 0x5a42dc817106de 0x134c27e827d04a6 0x148410480e70a3a) (w 0x65e0d1800d00aa 0x10641b0833f05c1 0x65a129c5650736 0x190428c4197865e)) (q (w 0xdbc236826f0536 0x149c26985b902e2 0x120a13ec4fd0412 0x14940dc81bf03d2) (w 0x3428f85bf05d2 0x82429380550a42 0x6e60cb833d05b6 0x16e40ed825307cd))))) (q (q (q (q (w 0xcd40c584d309fa 0x34104852701ce 0xb6c19781bf8a4a 0x12f20dcc1b90346) (w 0x14840dc82f10b92 0x55e0cb815700aa 0x184c19f82f307c9 0x39c0c584d303d2)) (q (w 0xb6c00682090a4e 0x1594360419789fa 0x3041f283e705e6 0x65c241807f08aa) (w 0x149c073818b09a6 0x13f416d800d0412 0x1fc0608454832f 0x7a421e848307da))) (q (q (w 0x82429384d306c2 0x1a9203fc4fd05b6 0xf9c129851f056a 0x50c22a41b9866a) (w 0x12f40dc80c10c26 0xcf40cb819d028a 0x39c0c584d300fe 0x15429082090a4e)) (q (w 0x1fe00684fd05b6 0xd84060c4130879 0x1442ab81db06fe 0x824293849900fe) (w 0x16e427e852505b6 0x10ec170407f865e 0x6d40d8837f00c6 0x13f42dc80bf037e)))) (q (q (q (w 0x334174851f03a2 0x12ec28d852500fe 0x39c19a818b09a6 0x15429082090a4e) (w 0x77a031c2db001a 0x107c1e583ed0232 0x57c02382e10136 0x1aaa023c0bf02c6)) (q (w 0x3a435283e50562 0x5240d884bd03b6 0x77c18b80ba80ff 0xf4c20d83e50596) (w 0x146c03f804707b2 0x11e05f818b0976 0x3413e806b0905 0xac4165841d0b32))) (q (q (w 0x5a40ec80bf0052 0x18c17885bf008e 0xcd4104852705b6 0x134c02a852101ce) (w 0x8740834029801a 0x7c4074830b0206 0x14741a38345097a 0x1fc014805880ff)) (q (w 0xbc40ab800d01ce 0x154031852105de 0x42407083008053 0xac4165841f0792) (w 0xf242d740598d1e 0x11c20f816f02d6 0x12ec28d82b10596 0x13f435280bf0316))))))))) (q (q (q (q (q (q (q (q (w 0x12f407c80f1025a 0x134c2df80bf00b2 0x149c07383350a3a 0x44416d800d0412) (w 0x1484014832701ba 0x82014c06300aa 0x39c28f8047856a 0xc434040598052)) (q (w 0xefc02c80bf021a 0x2d409b80e507ca 0x82429384d30162 0x13f402a85210222) (w 0x16cc0dd4063865e 0x148408a8111017e 0xad406a82d480ff 0xa4073851f00b2))) (q (q (w 0x26e2d985bc80b3 0x16402a806300fd 0x85c22a405989a6 0x10408e809a80c7) (w 0x74427e8063017e 0xcc411482ab070a 0x14841048527081a 0x164014800d00aa)) (q (w 0x85c290404189a6 0x18e02c802900aa 0x115408e85b30219 0xf2426980bf00c6) (w 0x340e8804109fa 0x10408b85188083 0x16401480550a42 0x11e05880468083)))) (q (q (q (w 0x15ac15a820b0d6d 0xcc4196821b0a3a 0x1484185832c80c7 0x1fe02c802900aa) (w 0x1fc15a82b90c11 0xcb410d800d00c6 0x10428f80470662 0x39c104802900b2)) (q (w 0x136a006c0550a42 0x1332014c4e10bc2 0x49c0bc404186ee 0x11e0ee81db0246) (w 0x76a02ac28502e9 0x5cc27240598aae 0xc541a0406389ee 0x47c084407f815e))) (q (q (w 0x2d630f82c48137 0xbfa066c309046d 0x148a06ac38d01f6 0x69405440e58872) (w 0xb442c681ca8153 0x13d43338221056e 0x392073c56d047e 0x5b411840e580ba)) (q (w 0x88c30e855c81d3 0x14cc18080e701d2 0x772073c37d060e 0x6a403c40f18276) (w 0x2aa07cc035045a 0x8841118437003a 0x10dc00e83f08207 0x1842083c2210446))))) (q (q (q (q (w 0x162401e82490036 0x199c1f8818d056e 0x42627a835f01de 0x15dc2f884430a71) (w 0x394113843905a2 0x4242ee8027056e 0xa9c0e984df0762 0xd7c32c81070452)) (q (w 0xd42db410989ea 0x10e422d81f30a46 0x88c11e80e5044e 0x1bc2ee8027056e) (w 0xec4084852d010e 0x722084c1d309be 0x16541c682b70c2a 0x13d41af8109060e))) (q (q (w 0x4362ee86668213 0x155208ac15b03ad 0x47c2408079031e 0xc14245839c822f) (w 0x29411481f500d2 0x45c01885890446 0x141c1d884f5023e 0x43407385430212)) (q (w 0x39e0e8810880d3 0x1632084c02300cd 0x7c206ec01101ba 0xe2a08cc4ef039a) (w 0x1a41bb811904b2 0x1c41c6411980e2 0x14e402f80668247 0x84430e412784de)))) (q (q (q (w 0x4262bb804d0212 0x424096c2290c39 0xa9c1eb8023024e 0xddc04084cb0762) (w 0xd540ac815500d2 0x154a011c11903da 0x70c03c81098062 0xf541d980a302fa)) (q (w 0x5dc24641278762 0x74c04184cd0926 0x13cc1d9812709ca 0xcf40348377060e) (w 0xf5408c81230146 0x9bc21540838046 0xd8c1a584e9009a 0xe9c2b2860f00ee))) (q (q (w 0x5f40ef83e507ce 0x21c24984e50256 0xf5404184cb010a 0x13cc05183b10046) (w 0xcf40348377060e 0xa0413640238246 0x7ac128855307ae 0x464277802303da)) (q (w 0x1c41c5806906ee 0x5c402785608047 0x1c60708480809b 0x20e02e80f70c31) (w 0x2162a3811f0a15 0x99a043c20701a5 0x141c940a380a6 0x153c2c8849a81a7)))))) (q (q (q (q (q (w 0x112c27e41198a56 0xfc2091c49508d2 0xb0c07f412780da 0x4ee16082f881ff) (w 0x3e2068c2bb01a1 0xa1c02a40f98242 0xd408e80f080ab 0x95402282bc81e3)) (q (w 0xf8403281610296 0xe9413b805302ee 0x111c21a83fd07ba 0x2fc16e84b0808b) (w 0x196138840480a7 0x11da0a1c2770895 0x12420a2c1c50382 0x44c06841498bd2))) (q (q (w 0x44e19c838681a3 0x52e34c86370871 0x5562a982ed0445 0x55e24d83d1094d) (w 0x13320a4c149094d 0x5cc2a2406380c6 0xa620acc4dd0a0a 0x118c251844902ee)) (q (w 0x126c2508491094e 0xfac1c0818882bf 0x5b609581dd073a 0x13e2038c0710601) (w 0x5d60d5847f036e 0x8840bcc24d0469 0x65e12283008313 0x3fe17e80ff0605)))) (q (q (q (w 0x54c0048187039d 0x2cc05b8008833b 0x8c1be41a58172 0xc0418682808047) (w 0x6a612b802b04a2 0xc341c686390601 0x8340f881a90357 0x6a60d2837d04ae)) (q (w 0xc34180802b0355 0x6a40e341ab86fa 0xdba0d8c37d06a2 0xd3c2fc830f033a) (w 0x6941be81f10842 0x6d601181ab0352 0xadc1be86ad0011 0xbd4004830f0262))) (q (q (w 0x6c41be81b505d6 0x241878130836b 0xc3c180837d0362 0x261be81b10012) (w 0x40a098c55109c9 0xdf408f82050452 0x2bc0ce81690742 0x240c381310046)) (q (w 0x260d481b506e2 0x10842c586030719 0x6c400481bd060e 0xdf40d281ab0046) (w 0x67633f84e28013 0xc7417b812f0da5 0x8541db412f8162 0x6ae1e1845e8353))))) (q (q (q (q (w 0x2e405980b702a1 0x111c1d182628167 0xab401880b98806 0xb403741b1852e) (w 0x6c4114821f005e 0x9bc06483110d3e 0x195c14d828f0026 0x19f42ec402d8166)) (q (w 0x2aa017c00501de 0xbe004802f086e 0xbc10d828b0601 0x195c147802d02a2) (w 0xbdc1b6402d8166 0xd1c05880b30462 0x61410d80090bae 0x187421b80ac805f))) (q (q (w 0xa5432b802d005e 0x19f2016c0b3053a 0xa7c11785d90516 0xbe106825703e2) (w 0xa7c0f883670d85 0x9841068257005e 0xb600480b3005a 0xb4017c24f0025)) (q (w 0x84c110402d8012 0x195418c40b1841e 0x61615a856b05ca 0x3e4090830500e1) (w 0x1a7c35181ab0192 0x6240bd82330062 0x3e60598221044e 0x55417e83390b3d)))) (q (q (q (w 0x2cc10181f9003a 0xb412780d301f2 0x542016c009049a 0x3d430e8103015a) (w 0x2cc069802d0462 0xb6004824d049e 0x19f40c285dd0649 0xb6004802d056a)) (q (w 0x14413283ad0245 0x68c0b481870302 0x4c32b826f0d8a 0x18b418680df0502) (w 0xb42d880090686 0x195c14082910822 0xc341a185b101be 0x2ce004802d0c5a))) (q (q (w 0x54c18e81a9025d 0x16c418380b307ea 0xb408d862d0d8a 0x9c401740098012) (w 0xa60758028805b 0x142017c34301bd 0xbc1fa40b3811a 0x37e08f832081a7)) (q (w 0x40e253827708c5 0x33206ac30f01a9 0x93411840cd83de 0xdac0a983f48243) (w 0x48e36283b7005e 0x7c2097c64f0c3d 0x4da0a8c257041a 0x22008c01101ba))))))) (q (q (q (q (q (q (w 0x1ac04a40dd83aa 0xa5c13885090012 0x13fc114824f09fa 0xc40c4803d0442) (w 0x25600e84950a02 0x4de04a80270969 0x10ca091c11b0245 0xc0a0a9c23d0476)) (q (w 0x7c20c0c2fd0712 0x18720c2c257051a 0x9340e985010466 0x12d40e981d50262) (w 0x754098418783a6 0x10cc03841a983a6 0x1874126823102aa 0xd428081a9012a))) (q (q (w 0x61c0e9849508a2 0xd5a038c1d3096a 0x129422d8095806a 0x6a61ab84a2830f) (w 0x147c29f866b0a51 0x5b6116816c8363 0x12040c7c18f01e1 0x13dc0c784a6836b)) (q (w 0x6d4275418f88ba 0xdf20dac49b08ae 0x3a411881d5049a 0x19ba0dcc61d057e) (w 0x3bc18041bb823e 0x1412681f1061a 0x129c0c78480837b 0x154c11c80310bf6)))) (q (q (q (w 0x6e406e802d037a 0x37a016c00500e2 0x101c2e380ef0d36 0x14038802d055a) (w 0xc3408940dd8452 0x3be12681f10ae6 0x8e401885fb0369 0x6a2089c0ef0aa6)) (q (w 0x103407785530062 0x44c01680dd055a 0x6e400280710452 0xc3c2b1838e805b) (w 0xb60bc802d0b92 0x964095858f0715 0x8a411e82350926 0xb4011832881bb))) (q (q (w 0x3e2016c1d50c3a 0xf400e81890b96 0x32200ec61d06fa 0xc0409580e1098e) (w 0x1a8c11981550356 0x14038801d0c3a 0x93401681b903aa 0xafc01681d506fa)) (q (w 0xc0a00ec0a1000b 0x16002801d014a 0x37406f85390bf9 0xc141d0801303e6) (w 0x8a40748439044e 0xadc21b802703ea 0xdf40d281310bba 0x140ea800903a6))))) (q (q (q (q (w 0x9c33e8422803b 0x74002824f0056 0x10341f6863a800b 0x14ba00ec0650552) (w 0xb626a846f0962 0x13c33081770815 0x376319822080cb 0x17c113803b07e1)) (q (w 0x9c429181fb0856 0x41a01dc54904de 0xfac2cc82ad0452 0x39c283817d0afa) (w 0x18741f840ef84f6 0xc1c22285e681f3 0x152a083c08f0a96 0xcf40d1837f0482))) (q (q (w 0x150c08384050d06 0x11d40be827b01de 0x3e2077c0e70a0e 0x7540344107847e) (w 0x24036810680d3 0x1292077c0ef0a92 0x41e1f283a70cc2 0x137c07785430b8a)) (q (w 0x39c283847500d2 0x5c408385cc80d3 0x1426f80e70a0e 0x1a4077c45b08ea) (w 0xc402684a480d3 0x136002822309be 0x91c07cc56d01f1 0x41e034852d01de)))) (q (q (q (w 0x150c08f823d0099 0x11d4034852d020e 0x13607780e70a0e 0x1a614982890c95) (w 0x3be02685330bee 0x129424381b701e1 0x152c045845b0102 0x41e0738507009a)) (q (w 0x37c18286bf0469 0xabc0c38229085e 0x3bc2a181070116 0x13403480e70a0e) (w 0x39403b40698a66 0x5cc01d80310386 0x4342a482b7022e 0x14b402684f50012))) (q (q (w 0x137c073850700d2 0x5a4164403b800a 0x14f400b8523017e 0x49c0ff81fd04b6) (w 0x157c113815103e2 0x47c02685330aa6 0x1426f80e70a0e 0xf409340178076)) (q (w 0x150a00bc03b002e 0x150c11f801701f2 0x14cc0744017802e 0xaac1c280f08077) (w 0xec2a58095081a 0x1a407385070a5a 0xee114801708b6 0x7d41f8805f0855)))))) (q (q (q (q (q (w 0x37c137830504a2 0x103421782b70afe 0x150c2e580950302 0x1a429682290076) (w 0x39c283811d009a 0xee00b845b006a 0x88c30e8437007d 0xd4a00bc03b002e)) (q (w 0x1292008c0110186 0x9dc0514017802e 0x99c11282ac8077 0xea41d383f90806) (w 0x1361178220807f 0x5a02fc24f002d 0x65400b40698d4e 0x14ac16e802c8147))) (q (q (w 0xb629781470a52 0x115c02e80350231 0x88a061c4d5028e 0x156c00b40e58476) (w 0x3be19d801681cf 0x5a078c2b5002d 0x93400b40f98686 0x44e1a28016820f)) (q (w 0x5a08cc335056d 0x18c400b41278c5a 0x4c620780168257 0x192a0aac167002d) (w 0xcd43274167866a 0x5f616c801682f3 0x5a0c0c33506a5 0x183400b41878d62)))) (q (q (q (w 0x63e32480168313 0x5a06bc0d7002d 0xcd41be41958cfa 0x6a619a8484834b) (w 0x5a0d5c33504f1 0x46c00b41b58d52 0x34e06980168237 0x8a017c02f002d)) (q (w 0x48400b4023866a 0x6160c280168243 0x4209bc137002d 0x48c00b4011866a) (w 0x4be19a812e8247 0xc8200bc2cd002d 0x6de251849b0aea 0xc7a03ec5ad00f9))) (q (q (w 0x138a043c321010e 0x136432f41b986e6 0x3840c641bd8372 0x6cc1cb800f0506) (w 0x15c408f857d035e 0x4bc0e884dd099e 0xdcc1f683c909c6 0x12ac26b82a9081a)) (q (w 0x6f423e826f09b2 0x8ac337400f858e 0x166406e418d85be 0x6341dd819307d6) (w 0x13742678201023e 0x1b409781d1095a 0x136426884ab09ae 0xa8427184e104de))))) (q (q (q (q (w 0x11f400782a50546 0x18fc271400f837a 0x3c26a860106e6 0x187c26e400f89b2) (w 0x136414184650852 0x37626784e104de 0x3740f581ef0691 0x4640e8837309c6)) (q (w 0x13640de800f09b6 0x59c0a8400f8082 0x8a007c00f09b2 0x1242007c00f00d6) (w 0x3423284e10286 0x1ac020805e81bb 0x1ac004808101ba 0xe34080807e81bb))) (q (q (w 0xe3407d80e7062a 0x2203fc11b062a 0x9640f840e78432 0xc542f3858b02f2) (w 0x39c0c08101016e 0x6b4285407f80fe 0xdfc12f40b782ea 0x2dc0ba84e481cf)) (q (w 0x7e00f8226816f 0x18600280610032 0x641018027044d 0x186030826b044e) (w 0xa0a07dc2bf03e1 0xafc11a4101857e 0x4be15f842c8237 0xa420a1c2bf0c01)))) (q (q (q (w 0xafc1404175857e 0x60615f861e82f3 0x10020c6c2bf0cad 0xafc06b4193857e) (w 0x5ee15f817a81af 0x8ca053c2bf014d 0xafc07441ad857e 0x2d615f80b481d3)) (q (w 0x1a0d7c2bf0691 0xafc0694007857e 0x33615f80cc81a7 0x612090c2bf0241) (w 0xafc3644185857e 0x54615f81508367 0x6f6286805d0281 0x5e4030c0610855))) (q (q (w 0x1240d186c6837f 0x3c430b81848383 0x70e12b817a830b 0x3c41ba85950a2d) (w 0x7ec0e141c586ee 0x18741f141c380c2 0xdcc036851701d2 0x3ea0e3c1c509ce)) (q (w 0x4e405e81310c7a 0x14540b9862f06d2 0x3c406b84fb0c2e 0xff41ee81c703a2) (w 0x70c286805d0282 0x125c0ad81c509ce 0x184334818081af 0x56e1bb84e68283)))))))) (q (q (q (q (q (q (q (w 0x8fc2298035092d 0x125a0c0c0310446 0x46402f850d00ba 0x60408780e10606) (w 0x107c1e483dd02c6 0x2fc0f281e7059e 0x43a0e2c0d70a22 0xb3c20f83c90302)) (q (w 0x14440f381e5017e 0x44c07d418181ae 0xdc41b7837305de 0x11ac05a818d0a2e) (w 0x13ec0b981710a2a 0x38435d816903a2 0x4ea0c0c1c50302 0x4ac074817b0ace))) (q (q (w 0x241ba8517060e 0x35c0c084e706ee 0x79c0f285da81af 0x18fc0a880608257) (w 0xfa420d812b0a22 0x77c1f28447037a 0x60606b8513023e 0x71628a8173092e)) (q (w 0x144422380610379 0x145a0e3c4170256 0x145a0e2c373038a 0x6f41b981790c7e) (w 0x3ea0e3c447038e 0x145c31f85930162 0x42407d40b186e6 0x2c428681670106)))) (q (q (q (w 0x5a40d1846b0bf2 0x145c0c081dd0b8a 0x144c08f81e506e6 0x125c0e383e501ae) (w 0x20e27d81c509f6 0x20e04181a10329 0x5ac0b780f30ced 0xf242bc81df03ba)) (q (w 0x1444095841f07da 0x425b850f0106 0x144c27d811f0316 0x31c034400181ae) (w 0x60e8800080d3 0x3c4086408382b6 0x20c09585110163 0x61fd841b0002))) (q (q (w 0x6f206bc0f10295 0x125c041800100be 0x13602681428003 0x6000800509a1) (w 0x182041c18502a9 0x119c30e410984de 0x4642ce812b891e 0x5ea0a5c3730212)) (q (w 0xdcc2ce81fd0496 0x4640d280ed0296 0x50c04940ed8212 0x7540d24093825e) (w 0xcdc2b283e08213 0x154c07d412f8752 0x6a42ce826d0496 0x4bc032414386e6))))) (q (q (q (q (w 0x12e41b984a90cc2 0x50c080817902fe 0xdcc08484e301da 0x1b430e859c80cb) (w 0x1940d28373019e 0x1940d081a480cb 0x43421c811880cb 0x68418140ed8062)) (q (w 0x24c322410181da 0x18fc08081190402 0x3b4032806b03a2 0x7c10140938406) (w 0x3b200fc0310126 0x3ba00fc01f00da 0x2f407881b50ba6 0x15940b081630272))) (q (q (w 0x41ca40938736 0xe0008002817b 0x188a000c0010721 0x126a076c05d01ee) (w 0x46402f40c38186 0x3be01385dd0846 0xac0ca806d0911 0xac0ca40f781de)) (q (w 0x7cc076402b81de 0x3407b82270203 0x3bc01380050872 0x14036802b0082) (w 0x1874015c203004f 0x3be23b80fe80db 0x5f2010c0f10041 0x88a07bc0a50b0a)))) (q (q (q (w 0x2b407b40ff835a 0x426186812681ef 0x31430c4127831a 0x2ec0018414818b) (w 0x20604080d88007 0x11c0a781a70151 0x1a5a000c001017a 0xc414b4047813e)) (q (w 0x1840fd804c813f 0x10e4137809e809b 0x3a4036409f80c2 0x9c011806e8153) (w 0x27a05dc0b10047 0x1ba04fc5a10452 0x2f601381b30b36 0x25e04b809b0981))) (q (q (w 0x2f206cc1190b29 0x83c09d40bd82a2 0x60198000825f 0xce183812f0b19) (w 0x162060c0c106c9 0xcc110412f8bea 0xe8a019c0bb01d2 0x45c13480e98062)) (q (w 0x188c1d483f9022f 0x138402f801300ba 0x49209cc4f70a8a 0xd2c02481df029a) (w 0x133403184f306f2 0xea42b284ed095e 0x1372024c3a707ca 0x1dc1d483f9022e)))))) (q (q (q (q (q (w 0x45c0b9812e822f 0x8c05d80770092 0x19ac114806c8093 0x49636180bc822f) (w 0x113409dc1070359 0x1e401880010446 0x45c20683ed075e 0x135c255812509aa)) (q (w 0x16c02e8057099a 0x4e402f80130092 0xcc01180050176 0x17402f80128003) (w 0x138c0b9812f0067 0x1400084f90a9a 0x39c20240018046 0x13dc275849d011e))) (q (q (w 0x8c02f40498026 0xfe4040826480af 0x188c02c83a9016e 0x15c009804900ba) (w 0x41bd84cd00c6 0x60008375000a 0x4c03880ed099d 0x9c11381f300be)) (q (w 0x60008023026e 0x8840f985a70c4d 0x1261a780fa8047 0x15e0b7812903bd) (w 0x11a003c0c7000d 0x2bc1594047814a 0x54417d806f019e 0xb5c12e81c30442)))) (q (q (q (w 0x10e401380470036 0x174009806103f6 0x69402a8182808f 0x2f202ac09f00c2) (w 0x1660d2818302ce 0x16e08b856f00ed 0x15402c40638a6e 0x11c02a801300c6)) (q (w 0x2c40e980410012 0xb9c16980208083 0x3340a881aa8043 0x64407140478386) (w 0x8202ac07d00ea 0x17402d402181e2 0xe04e800280b3 0x17a031c3770065))) (q (q (w 0x3a402a406f86ee 0xac429f81e3059e 0x1bc009810d00b6 0x1dc1d484190012) (w 0xdc09f800280df 0x1540b282cb0072 0x14a429581470ab2 0xe6c20c806f06ee)) (q (w 0x74c03180770752 0x8a001c0090082 0x45c20184170276 0x10c42268023804e) (w 0x17c16e80130b76 0x136c26a84dd09c2 0x74c1bb80090006 0x2a40ce40038082))))) (q (q (q (q (w 0x109201bc01300ba 0x4c004805b0152 0x74c02f80368073 0x17c01c403786ee) (w 0xde0018377006e 0xdc00180a90d3d 0x10408c810c8007 0x74c01984cc806f)) (q (w 0xde0018033806e 0xb2c01cc413083d 0x15605f810d0562 0xb7401b806389e2) (w 0x133400484f709e6 0x10400184f103a6 0x58c1ae82ac80df 0xea4198839b0452))) (q (q (w 0xd4099807b0222 0xb6c2068135089e 0x2fc01b80630826 0x74c266804109e2) (w 0xc00484f709d6 0x154266400380de 0x2427b82dd03a6 0x104279803309e2)) (q (w 0x74c02f80b28067 0x5dc06040358006 0x2341898277033a 0x4943518425069a) (w 0x1040e9805f0026 0xddc01a83750012 0x1b2019c0030066 0xe01980030476)))) (q (q (q (w 0x9c421840338912 0x128416e805f0026 0x11242518043094e 0xd601980030112) (w 0x57c02f80230025 0x128c02184a70942 0xcc01a800303a6 0xc24d40138012)) (q (w 0x78436340138026 0x122402140138026 0xc00980c88047 0x122402f81248027) (w 0x322009c0130006 0xc01180130006 0xbac024836e8007 0x8e00181148027))) (q (q (w 0xce13880b9022d 0xd613886430cd5 0x176a01bc12b0055 0x10628181370746) (w 0x1340b381510bed 0x63400983708093 0x15618280868027 0x1242031c28f00c1)) (q (w 0x1400180010046 0x33405a40018012 0x2604581028007 0x2011c18b0001) (w 0x1ac000406d83a2 0x1be0cf800080d7 0x2038c1a10001 0x66c00040758332))))))) (q (q (q (q (q (q (w 0x1ee31f800080ef 0x2012c0230049 0x514000407d831e 0xec01180448003) (w 0xee089859e8047 0x312014c02909b9 0xed4012404582e6 0x384181402581e6)) (q (w 0x17405f81050103 0x9a40f982270062 0x17431183a907f2 0x109c2a084a909c6) (w 0x21e08c837300ca 0x177418185cf0141 0x17e405f81b08113 0xf407f810f0112))) (q (q (w 0x10cc0a983c50806 0x1e424083ab074e 0x8a403b80e10b2a 0x9c18180a10c3a) (w 0x89c080800c80f3 0x1b403c8031003e 0x15c203cc0870232 0x47c02b809b004a)) (q (w 0x15e42bd8320804b 0xbf40708229060a 0x128c08f83030c3a 0x1254013859507de) (w 0x46403c84a100da 0x2042404057810e 0x1e626e811f0232 0x17e426a803309c1)))) (q (q (q (w 0xc0c0d6823d00ee 0x7c2c08223001a 0x1b426780790062 0x21c02b849101b2) (w 0x25c25940338232 0x2422040578132 0xd424d823b0022 0x1b424a81410932)) (q (w 0x7041f58599060e 0x1fc06d85c30292 0x26019806d092a 0x171c085869d01bd) (w 0x47c1f283e9077e 0x18c0b380128023 0x173423181690292 0xf422480110b8a))) (q (q (w 0x7fc30e82270452 0xcc03684950056 0xaa004c0090946 0xd6018801384fe) (w 0x342004c0330012 0x15141b1836104ea 0x15842be8337027a 0xea42b2805d00e6)) (q (w 0x18e30c83a707ca 0x29a039c07b037d 0x544308824900ea 0x59c30e803d0036) (w 0x1cc001802b0026 0x27c27f40038066 0xcc026800900da 0x1a4c00881de8037))))) (q (q (q (q (w 0x27c114852b07ee 0x6c00f81fb0442 0xcc0368141009a 0x17ba008c0030012) (w 0x1694190801b84b2 0xf427f82290866 0xac009805b0c3a 0x17430c83ab0b8e)) (q (w 0x142401a806d0a0a 0xc01980a900da 0x7e0048011001a 0x19c2b8804b0bc9) (w 0x1ac00c801502a2 0x59c0b481590baa 0xb1c031802b0026 0xe9c1f2801f0006))) (q (q (w 0x18641d583c500ae 0x1b4008800d0012 0x2a401980350066 0x46c00d80de8013) (w 0x45c30e84d50452 0xd5c206842f0056 0x138403684cf0922 0xcc030800d0006)) (q (w 0x1372001c009001e 0xd400480030152 0x15418040038066 0x5cc0b580e101e6) (w 0x2142b8857d0216 0xf9403684c90a16 0xeac1d385c7078a 0x149c24f82c70c32)))) (q (q (q (w 0x1672004c06506e6 0x24018822703fe 0xcc00183730352 0x14c402c84b88013) (w 0x1940248047001a 0xcc001800906e6 0xfcc09682aa8013 0x3e013805b0782)) (q (w 0x88c0ff823f0015 0xe62005c027044e 0x6e400180330012 0x1182001c0050006) (w 0x5c423c847305c6 0x1a840ba40098486 0xf94309847a8023 0x58c08e83d30892))) (q (q (w 0x48a009c4a90b56 0x4600180f90022 0x188a00ac00300bd 0x13fc1398137007e) (w 0x3424a8469099e 0x66001800500a2 0xc091810902a1 0x18f400380ca8037)) (q (w 0x4c406a81af03ee 0xc00280f10312 0xf942238264800f 0x16c2a2401f801a) (w 0xb400f857d0946 0x7e07e8051001a 0x16140c981ff00d1 0x1c03e85dd01aa)))))) (q (q (q (q (w 0x7a003c00301e2 0x1400c801b02ba 0x142200cc015000e 0x133c282850300a6) (w 0x11c4132401b88d2 0xa40b181e3017e 0xf9c1e984470aca 0x6c028857d07ca)) (q (w 0x161a00fc00d02ba 0x11422c81f30062 0x151429d85e30046 0x7c25184dd08e6) (w 0x64008815d0036 0x1400a800d00a2 0x2a4003837b0006 0x6607880368023))) (q (q (w 0x20a00dc0030022 0x10200dc01b0006 0x1424a84cf0072 0x155c004401f8006) (w 0x9cc2bb400980d6 0x37404840238452 0x119401184d5047a 0x7c006861d0012)) (q (w 0x9c101805f00a2 0xdc1588003000a 0x1282011c01b0022 0x118c24884a30d1a) (w 0x17c028801f0046 0x4400280370562 0x3ba00dc01b0006 0x3d430e80ad0156)))) (q (w 0x7e00180270242 0xea4311401b8036 0xc00284cf0126 0x14240ae8015001a) (w 0x14267804f0036 0x11c49508d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139103456174248),(1,115),(2,183),(3,2072807),(4,76171181757459899770724374),(5,132506654457872),(6,14362787926),(7,871585959133831110600950013974),(8,16980115608),(9,5111724312785010219751263728508950),(10,215),(11,1121515066619011186),(12,138554573119602),(13,16711680152),(14,309521583406471141107037642808),(15,241),(16,1085494517279670386),(17,127006479155264),(18,6491118823108106951041391417147426),(19,139),(23,1139547609419292786),(27,16913400034),(29,75264487744112722557075570),(33,15503081502),(40,117659959230487),(45,544988887064502294),(47,1761394),(53,157),(54,193),(55,179),(56,171),(71,4612231005115496538168),(74,29058392081),(81,1139547610090487922),(82,15234842758),(84,2072817),(97,72544035688058038629695575),(98,3209985700643714883598),(105,9335174016363585175666),(107,127008022904946),(114,16175079566),(117,9150548930945954291766),(120,15504007282),(123,1135043454801330290),(125,14228750536),(126,1117015867252736089),(131,1745010),(139,193522167455831),(141,15101231313),(147,1139547609486270578),(150,1106001),(152,124259109585010),(153,216193674915266577),(163,1035951071812124711),(164,1116998272918429726),(171,12987624843750588792857),(174,1116998272919207993),(182,4612194978515957284881),(195,1139547610761625714),(198,136903761952921),(203,1292626559127650352),(214,14228791441),(219,111230030850586753274085406),(221,4169432588351825379393),(241,1117019163639873575),(257,1130630),(467,3383583),(482,3481903),(507,9150593972441799458873),(508,3449175),(516,3023201),(532,4464621029226359300121),(537,131954281414705),(543,4464621029226359300152),(598,100064820248630),(607,123154564431968),(669,1080990366620844071),(716,3514721),(721,252231818252902422),(730,396364600662286358),(733,9150593984536427307062),(753,292764764185214993),(773,1035911480870232088),(779,16175087821),(780,1288077325875011598),(782,1704071),(785,157236001693727),(795,127008760782983),(829,237501021913168),(837,100065290084406),(840,1085490669525139472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568070,get4 s2568070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x8c28180bf0b45 0x125423484cf009e 0x8e002801b02ba 0xa6001800501ad) (w 0x64005863701ed 0x178c013800301e2 0x574008802900a2 0x10c01180050036)) (q (w 0x9dc132400b8006 0x3141d481e307f2 0x3f42da40298c32 0x3411380e503e6) (w 0xa4305402b800a 0x240158031018a 0x26002800d02ba 0x1a2c26a80e509b9))) (q (q (w 0x3ac226805b0852 0x2423284db09c2 0x140ae85e3001a 0x54028800b0022) (w 0x2601180050036 0x9ec2cc808f02ad 0x4c0b1849b07b6 0x142009c4a9094e)) (q (w 0x128405f801300be 0x2c00484630922 0x1400d815d0046 0x2603680110006) (w 0x2e0f1805b028d 0x1ac1d38403001d 0x460378130801f 0x1e00180070031)))) (q (q (q (w 0x4430b802101f5 0x14003800301e2 0x41878186800f 0xc00b802f01a6) (w 0xc05181270012 0x7b401d40018012 0x188c03881968023 0xaac20481b68027)) (q (w 0x11240b683850706 0x30c00984950952 0x3400881ad0866 0x18741148007002a) (w 0x401b8027014a 0x1c418040138006 0x26004818d0436 0x14ec22c805d0265))) (q (q (w 0x5400680130946 0x2400881ad0866 0x9c052861d000e 0x4e0018001006e) (w 0x5b404a83850cf5 0x124426784e309ba 0x6b400980c3089a 0x187411480090022)) (q (w 0x3401b8027014a 0x1c0018001002a 0x92000c005003e 0x168c1e283e502d6) (w 0x13142a283ab074e 0x16c31185090a6a 0xfdc2d1400980ba 0x3402e800b0012))))) (q (q (q (w 0x9c421f4009802a 0x126c25084a3094e 0x6ea005c4950292 0x136c25682dd025a) (w 0x135427085bb09ba 0x340058009099e 0x40038027002a 0x26047801c800f)) (q (w 0x2e02e800f0c45 0x12fc2f186910c39 0x17400584ff07ee 0x5400680a9004e) (w 0x12a413880088017 0x12540a4849b094e 0x5400680a90016 0x1132004c001000e))) (q (w 0x1874206823f012a 0x135427084ad022e 0x5400680090922 0x140008007004e) (w 0x46c30e82028003 0x40018027020e 0xda 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h97 h103 h109 h110 h117 h123 h125
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u101 := (R u117 (R u109 (R u103 Z1892 103) 109) 117)
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u105 := (R (R (R (R u109 (R Z2323 u101 101) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2326 u101 101) 109) u110 110) u111 111) u125 125)
  have u73 := (R u105 (R u77 (R u65 Z450 65) 77) 105)
  have u13 := (R u77 Z618 77)
  have u79 := (R u95 (R u80 (R u77 Z753 77) 80) 95)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2568070 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1792,Z3756,(R u1 Z14 1)⟩,⟨(R u80 Z816 80),Z2252,Z3946,(R u80 Z816 80)⟩,⟨(R u82 Z1113 82),(R (R (R u117 (R Z2750 u101 101) 117) u119 119) u125 125),Z4072,(R u82 Z1113 82)⟩,⟨Z1429,(R u61 Z3185 61),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u103 (R Z2005 u101 101) 103) u111 111) u119 119),Z3794,(R u65 Z130 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2342,(R Z3975 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u23 Z1192 23),(R (R Z2883 u55 55) u64 64),Z4120,(R u23 Z1192 23)⟩,⟨(R u95 (R u77 Z1487 77) 95),Z3339,(R u95 (R u77 Z1487 77) 95),(R u95 (R u77 Z1487 77) 95)⟩⟩,⟨⟨Z353,Z2051,Z3868,Z353⟩,⟨(R u23 Z936 23),(R u98 (R u82 Z2583 82) 98),Z4009,(R u23 Z936 23)⟩,⟨Z1260,Z2990,Z4157,Z1260⟩,⟨Z1533,Z3538,Z1533,Z1533⟩⟩,⟨⟨(R (R Z564 u73 73) u79 79),Z2170,Z3918,(R (R Z564 u73 73) u79 79)⟩,⟨Z1023,Z2670,Z4048,Z1023⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3093 u59 59) u64 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u95 (R u80 Z1635 80) 95),Z3596,(R u95 (R u80 Z1635 80) 95),(R u95 (R u80 Z1635 80) 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1813 34),Z3762,(R u65 Z29 65)⟩,⟨(R u80 Z820 80),Z2256,Z3959,(R u80 Z820 80)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u117 Z2782 117),Z4077,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨Z1440,(R (R Z3225 u125 125) u128 128),Z1440,Z1440⟩⟩,⟨⟨(R u65 Z232 65),Z2011,Z3829,(R u65 Z232 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3980 u79 79),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1200,Z2901,Z4135,Z1200⟩,⟨Z1503,Z3463,Z1503,Z1503⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z2063,(R Z3897 u79 79),(R (R Z429 u13 13) u41 41)⟩,⟨Z963,(R (R Z2615 u55 55) u59 59),Z4015,Z963⟩,⟨Z1288,Z2997,Z4165,Z1288⟩,⟨Z1539,Z3543,Z1539,Z1539⟩⟩,⟨⟨(R u109 (R u77 Z653 77) 109),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3925,(R u109 (R u77 Z653 77) 109)⟩,⟨(R u117 Z1058 117),Z2680,Z4054,(R u117 Z1058 117)⟩,⟨Z1394,Z3112,Z1394,Z1394⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3617,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1836 98),Z3771,(R u1 Z101 1)⟩,⟨(R u80 (R Z824 u79 79) 80),Z2261,(R Z3964 u79 79),(R u80 (R Z824 u79 79) 80)⟩,⟨Z1182,(R u117 Z2789 117),Z4091,Z1182⟩,⟨(R u61 Z1465 61),Z3317,(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩,⟨⟨Z300,(R u103 Z2040 103),Z3847,Z300⟩,⟨(R u82 Z907 82),Z2488,Z3986,(R u82 Z907 82)⟩,⟨Z1226,(R (R Z2910 u119 119) u128 128),Z4140,Z1226⟩,⟨Z1513,Z3488,Z1513,Z1513⟩⟩,⟨⟨Z519,(R u105 (R (R Z2114 u73 73) u97 97) 105),Z3903,Z519⟩,⟨(R u18 Z983 18),Z2623,Z4036,(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),Z3004,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3561,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩,⟨⟨(R u80 (R u77 Z700 77) 80),Z2229,Z3934,(R u80 (R u77 Z700 77) 80)⟩,⟨Z1076,Z2691,Z4059,Z1076⟩,⟨Z1400,(R (R Z3122 u123 123) u128 128),Z1400,Z1400⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3637,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1922 34),Z3787,(R u65 Z125 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2267,(R Z3970 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u23 Z1187 23),Z2805,Z4115,(R u23 Z1187 23)⟩,⟨(R u95 (R u77 Z1476 77) 95),Z3328,(R u95 (R u77 Z1476 77) 95),(R u95 (R u77 Z1476 77) 95)⟩⟩,⟨⟨(R u23 Z317 23),(R u103 Z2044 103),Z3861,(R u23 Z317 23)⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2551 18) 34),Z3991,(R u82 Z914 82)⟩,⟨Z1235,(R u105 Z2946 105),Z4152,Z1235⟩,⟨Z1527,Z3498,Z1527,Z1527⟩⟩,⟨⟨Z529,(R u105 (R u98 Z2151 98) 105),Z3914,Z529⟩,⟨(R u82 Z1000 82),(R (R Z2646 u119 119) u123 123),Z4043,(R u82 Z1000 82)⟩,⟨(R u82 Z1334 82),Z3017,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z1606,Z3577,Z1606,Z1606⟩⟩,⟨⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),Z2235,Z3939,(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2697,Z4064,(R u82 Z1103 82)⟩,⟨Z1407,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z1407,Z1407⟩,⟨(R u103 Z1779 103),Z3719,(R u103 Z1779 103),(R u103 Z1779 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1796 u97 97),Z3758,(R (R u1 Z18 1) u2 2)⟩,⟨(R u80 Z817 80),Z2253,Z3950,(R u80 Z817 80)⟩,⟨(R u82 Z1115 82),(R (R (R u117 (R Z2752 u101 101) 117) u119 119) u125 125),Z4073,(R u82 Z1115 82)⟩,⟨Z1433,(R u61 Z3186 61),Z1433,Z1433⟩⟩,⟨⟨Z176,(R (R (R u103 (R Z2008 u101 101) 103) u111 111) u119 119),Z3800,Z176⟩,⟨(R u82 (R u65 Z864 65) 82),Z2344,(R Z3977 u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1196,(R (R Z2884 u55 55) u64 64),Z4121,Z1196⟩,⟨Z1500,Z3403,Z1500,Z1500⟩⟩,⟨⟨Z402,Z2053,Z3872,Z402⟩,⟨Z941,(R u98 (R u82 Z2586 82) 98),Z4012,Z941⟩,⟨Z1265,Z2992,Z4162,Z1265⟩,⟨Z1534,Z3539,Z1534,Z1534⟩⟩,⟨⟨Z565,(R (R (R Z2191 u41 41) u47 47) u59 59),(R Z3919 u79 79),Z565⟩,⟨(R u23 Z1025 23),Z2671,Z4049,(R u23 Z1025 23)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3094 u59 59) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1643,Z3613,Z1643,Z1643⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u98 Z1826 98),Z3763,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R u80 Z821 80),Z2257,Z3960,(R u80 Z821 80)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u117 Z2783 117),Z4078,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨Z1447,(R (R (R Z3226 u110 110) u125 125) u128 128),Z1447,Z1447⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z2028,Z3830,(R u77 (R u65 Z237 65) 77)⟩,⟨(R u82 Z901 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3983,(R u82 Z901 82)⟩,⟨Z1202,(R (R Z2906 u119 119) u128 128),Z4137,Z1202⟩,⟨Z1504,Z3464,Z1504,Z1504⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u109 (R u105 Z2091 105) 109),Z3899,(R (R Z510 u66 66) u73 73)⟩,⟨(R Z964 u87 87),(R (R Z2616 u55 55) u59 59),Z4016,(R Z964 u87 87)⟩,⟨(R u18 Z1297 18),Z2998,Z4166,(R u18 Z1297 18)⟩,⟨Z1541,Z3553,Z1541,Z1541⟩⟩,⟨⟨(R u109 (R u77 Z654 77) 109),(R u105 Z2211 105),Z3926,(R u109 (R u77 Z654 77) 109)⟩,⟨(R u117 Z1059 117),Z2681,Z4056,(R u117 Z1059 117)⟩,⟨Z1395,(R (R Z3118 u123 123) u128 128),Z1395,Z1395⟩,⟨(R u98 Z1735 98),Z3618,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1837 98),Z3773,(R u1 Z103 1)⟩,⟨(R u80 (R Z826 u79 79) 80),Z2262,(R Z3965 u79 79),(R u80 (R Z826 u79 79) 80)⟩,⟨(R u23 Z1184 23),Z2793,Z4095,(R u23 Z1184 23)⟩,⟨(R (R Z1468 u13 13) u31 31),Z3318,(R (R Z1468 u13 13) u31 31),(R (R Z1468 u13 13) u31 31)⟩⟩,⟨⟨Z302,(R u103 Z2041 103),Z3849,Z302⟩,⟨(R u82 Z909 82),(R Z2513 u53 53),Z3987,(R u82 Z909 82)⟩,⟨Z1227,(R Z2911 u128 128),Z4148,Z1227⟩,⟨Z1514,Z3489,Z1514,Z1514⟩⟩,⟨⟨Z522,(R u34 Z2128 34),Z3904,Z522⟩,⟨(R u18 Z985 18),(R (R Z2641 u119 119) u123 123),Z4039,(R u18 Z985 18)⟩,⟨(R u82 Z1325 82),Z3013,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3572,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z2230,Z3936,(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u18 Z1081 18),Z2692,Z4061,(R u18 Z1081 18)⟩,⟨Z1401,(R u63 (R u61 Z3125 61) 63),Z1401,Z1401⟩,⟨Z1746,Z3639,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1943 98),Z3789,(R u65 Z126 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2268,(R Z3972 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u23 Z1189 23),Z2859,Z4116,(R u23 Z1189 23)⟩,⟨(R u77 Z1481 77),Z3333,(R u77 Z1481 77),(R u77 Z1481 77)⟩⟩,⟨⟨(R u103 Z330 103),(R u103 Z2045 103),Z3862,(R u103 Z330 103)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u18 Z2557 18) 34),Z3995,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1236,(R (R Z2960 u123 123) u125 125),Z4154,Z1236⟩,⟨Z1528,Z3517,Z1528,Z1528⟩⟩,⟨⟨Z530,(R u105 (R u98 Z2152 98) 105),Z3915,Z530⟩,⟨(R u82 Z1007 82),Z2647,Z4044,(R u82 Z1007 82)⟩,⟨Z1341,Z3071,Z1341,Z1341⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3578,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2242,(R Z3940 u79 79),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),Z2699,Z4065,(R u82 Z1107 82)⟩,⟨Z1412,Z3177,Z1412,Z1412⟩,⟨(R u103 Z1789 103),Z3721,(R u103 Z1789 103),(R u103 Z1789 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1799,Z3760,(R u65 Z24 65)⟩,⟨(R u80 Z818 80),Z2254,Z3957,(R u80 Z818 80)⟩,⟨(R u82 Z1120 82),Z2753,Z4075,(R u82 Z1120 82)⟩,⟨Z1436,(R u61 Z3187 61),Z1436,Z1436⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3823,(R u1 Z206 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2345,(R Z3978 u79 79),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1197,Z2897,Z4122,Z1197⟩,⟨Z1501,Z3439,Z1501,Z1501⟩⟩,⟨⟨(R u1 Z414 1),Z2054,Z3875,(R u1 Z414 1)⟩,⟨Z952,(R u98 (R u82 Z2587 82) 98),Z4013,Z952⟩,⟨Z1268,Z2994,Z4163,Z1268⟩,⟨Z1535,Z3540,Z1535,Z1535⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z2193 u41 41) u47 47) u59 59),Z3923,(R Z588 u16 16)⟩,⟨(R u23 Z1037 23),Z2678,Z4050,(R u23 Z1037 23)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3096 u59 59) u64 64),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3614,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1827 98),Z3764,(R u1 Z99 1)⟩,⟨(R u80 Z822 80),Z2258,(R Z3961 u79 79),(R u80 Z822 80)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u117 Z2787 117),Z4081,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u61 Z1454 61),(R (R (R Z3227 u110 110) u125 125) u128 128),(R u61 Z1454 61),(R u61 Z1454 61)⟩⟩,⟨⟨Z283,Z2031,Z3831,Z283⟩,⟨(R u82 Z903 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3984,(R u82 Z903 82)⟩,⟨Z1223,(R (R Z2907 u119 119) u128 128),Z4138,Z1223⟩,⟨Z1510,Z3465,Z1510,Z1510⟩⟩,⟨⟨Z512,(R u109 (R u105 Z2096 105) 109),Z3901,Z512⟩,⟨Z970,(R (R Z2619 u55 55) u59 59),Z4034,Z970⟩,⟨(R u18 Z1306 18),Z3001,Z4167,(R u18 Z1306 18)⟩,⟨Z1546,Z3559,Z1546,Z1546⟩⟩,⟨⟨(R u109 (R u77 Z664 77) 109),(R (R Z2221 u111 111) u123 123),Z3929,(R u109 (R u77 Z664 77) 109)⟩,⟨(R u117 Z1069 117),Z2682,Z4057,(R u117 Z1069 117)⟩,⟨Z1398,(R (R Z3119 u123 123) u128 128),Z1398,Z1398⟩,⟨(R u98 Z1736 98),Z3619,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1839 98),Z3774,(R u65 Z115 65)⟩,⟨(R u80 (R Z827 u79 79) 80),Z2265,(R Z3966 u79 79),(R u80 (R Z827 u79 79) 80)⟩,⟨(R u23 Z1185 23),Z2794,Z4099,(R u23 Z1185 23)⟩,⟨(R u95 Z1474 95),Z3325,(R u95 Z1474 95),(R u95 Z1474 95)⟩⟩,⟨⟨(R u23 Z308 23),(R u103 Z2042 103),Z3858,(R u23 Z308 23)⟩,⟨(R u82 Z910 82),(R u117 Z2525 117),Z3988,(R u82 Z910 82)⟩,⟨Z1228,Z2912,Z4149,Z1228⟩,⟨Z1515,Z3495,Z1515,Z1515⟩⟩,⟨⟨Z524,(R u34 Z2137 34),Z3907,Z524⟩,⟨(R u82 Z997 82),(R (R Z2642 u119 119) u123 123),Z4041,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),Z3015,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3574,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z2231,Z3937,(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u18 Z1087 18),Z2693,Z4062,(R u18 Z1087 18)⟩,⟨Z1403,(R u63 (R u61 Z3128 61) 63),Z1403,Z1403⟩,⟨(R Z1768 u39 39),Z3651,(R Z1768 u39 39),(R Z1768 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1944 98),Z3791,(R u65 Z127 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2269,(R Z3973 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u23 Z1190 23),Z2878,Z4117,(R u23 Z1190 23)⟩,⟨(R u95 Z1484 95),Z3335,(R u95 Z1484 95),(R u95 Z1484 95)⟩⟩,⟨⟨(R u103 Z333 103),(R u103 Z2046 103),Z3864,(R u103 Z333 103)⟩,⟨Z917,(R u34 (R u18 Z2561 18) 34),Z3996,Z917⟩,⟨Z1239,Z2965,Z4155,Z1239⟩,⟨Z1530,Z3524,Z1530,Z1530⟩⟩,⟨⟨Z531,(R u98 Z2157 98),Z3916,Z531⟩,⟨(R u82 Z1009 82),Z2652,Z4046,(R u82 Z1009 82)⟩,⟨Z1344,Z3091,Z1344,Z1344⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z3579,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R (R (R Z750 u13 13) u31 31) u47 47),Z2247,Z3944,(R (R (R Z750 u13 13) u31 31) u47 47)⟩,⟨(R u82 Z1108 82),(R (R (R u117 (R Z2747 u101 101) 117) u119 119) u125 125),Z4068,(R u82 Z1108 82)⟩,⟨Z1413,(R u61 Z3183 61),Z1413,Z1413⟩,⟨(R u103 Z1790 103),Z3724,(R u103 Z1790 103),(R u103 Z1790 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 Z1811 34),Z3761,(R u65 Z26 65)⟩,⟨(R u80 Z819 80),Z2255,Z3958,(R u80 Z819 80)⟩,⟨Z1126,(R u117 Z2781 117),Z4076,Z1126⟩,⟨Z1438,(R (R (R Z3224 u110 110) u125 125) u128 128),Z1438,Z1438⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),(R (R (R u103 (R Z2010 u101 101) 103) u111 111) u119 119),Z3826,(R u77 (R u65 Z231 65) 77)⟩,⟨(R u18 Z894 18),Z2435,(R Z3979 u79 79),(R u18 Z894 18)⟩,⟨Z1199,Z2898,Z4123,Z1199⟩,⟨Z1502,Z3460,Z1502,Z1502⟩⟩,⟨⟨(R u1 Z420 1),Z2057,Z3881,(R u1 Z420 1)⟩,⟨Z953,Z2594,Z4014,Z953⟩,⟨(R Z1282 u73 73),Z2995,Z4164,(R Z1282 u73 73)⟩,⟨Z1536,Z3542,Z1536,Z1536⟩⟩,⟨⟨Z615,(R (R Z2195 u47 47) u59 59),Z3924,Z615⟩,⟨(R Z1048 u53 53),Z2679,Z4051,(R Z1048 u53 53)⟩,⟨(R u95 Z1372 95),Z3111,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3616,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1828 98),Z3765,(R u1 Z100 1)⟩,⟨(R u80 Z823 80),Z2259,(R Z3962 u79 79),(R u80 Z823 80)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u117 Z2788 117),Z4087,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u61 Z1456 61),(R (R Z3228 u110 110) u125 125),(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩,⟨⟨Z293,(R u103 Z2039 103),Z3832,Z293⟩,⟨(R u82 Z906 82),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3985,(R u82 Z906 82)⟩,⟨Z1224,(R (R Z2909 u119 119) u128 128),Z4139,Z1224⟩,⟨Z1512,Z3467,Z1512,Z1512⟩⟩,⟨⟨Z518,(R u109 (R u105 Z2102 105) 109),Z3902,Z518⟩,⟨(R u18 Z972 18),(R (R Z2620 u55 55) u59 59),Z4035,(R u18 Z972 18)⟩,⟨(R u18 Z1308 18),Z3003,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z1547,Z3560,Z1547,Z1547⟩⟩,⟨⟨(R (R u77 (R Z665 u73 73) 77) u79 79),Z2223,Z3931,(R (R u77 (R Z665 u73 73) 77) u79 79)⟩,⟨(R Z1070 u87 87),Z2690,Z4058,(R Z1070 u87 87)⟩,⟨Z1399,(R (R Z3120 u123 123) u128 128),Z1399,Z1399⟩,⟨(R u98 Z1739 98),Z3620,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1841 98),Z3784,(R u65 Z118 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2266,(R Z3967 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u23 Z1186 23),Z2795,Z4101,(R u23 Z1186 23)⟩,⟨(R u95 Z1475 95),Z3327,(R u95 Z1475 95),(R u95 Z1475 95)⟩⟩,⟨⟨(R u23 Z314 23),(R u103 Z2043 103),Z3860,(R u23 Z314 23)⟩,⟨(R u82 Z912 82),(R Z2538 u97 97),Z3989,(R u82 Z912 82)⟩,⟨(R Z1229 u87 87),(R u61 Z2919 61),Z4150,(R Z1229 u87 87)⟩,⟨Z1516,Z3496,Z1516,Z1516⟩⟩,⟨⟨Z525,(R u105 (R u98 Z2145 98) 105),Z3909,Z525⟩,⟨(R u82 Z998 82),(R (R Z2645 u119 119) u123 123),Z4042,(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),Z3016,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u95 (R (R Z1600 u79 79) u87 87) 95),Z3575,(R u95 (R (R Z1600 u79 79) u87 87) 95),(R u95 (R (R Z1600 u79 79) u87 87) 95)⟩⟩,⟨⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),Z2233,Z3938,(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),Z2696,Z4063,(R u18 Z1094 18)⟩,⟨Z1404,(R u63 (R u61 Z3137 61) 63),Z1404,Z1404⟩,⟨(R u103 Z1778 103),Z3716,(R u103 Z1778 103),(R u103 Z1778 103)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1955 u101 101) u110 110),Z3792,(R u65 Z129 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2271,(R Z3974 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u23 Z1191 23),(R (R Z2881 u55 55) u64 64),Z4118,(R u23 Z1191 23)⟩,⟨(R u95 (R u77 Z1485 77) 95),Z3337,(R u95 (R u77 Z1485 77) 95),(R u95 (R u77 Z1485 77) 95)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u103 Z2047 103),Z3866,(R (R Z347 u79 79) u87 87)⟩,⟨(R u23 Z935 23),(R u98 (R u82 Z2577 82) 98),Z4000,(R u23 Z935 23)⟩,⟨Z1247,Z2978,Z4156,Z1247⟩,⟨Z1532,Z3536,Z1532,Z1532⟩⟩,⟨⟨Z547,(R u98 Z2163 98),Z3917,Z547⟩,⟨(R u82 Z1011 82),Z2664,Z4047,(R u82 Z1011 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3092 u59 59) u64 64),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z3591,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u80 Z814 80),Z2250,Z3945,(R u80 Z814 80)⟩,⟨(R u82 Z1109 82),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4070,(R u82 Z1109 82)⟩,⟨Z1424,(R u61 Z3184 61),Z1424,Z1424⟩,⟨(R u103 Z1791 103),Z3729,(R u103 Z1791 103),(R u103 Z1791 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
