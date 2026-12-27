import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2545692 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 119859250413626) (lf 141838208024582) (lf 141838208024582)) (lf 11142112669538808283150) (lf 14832771277) (lf 139104664576181)) (node (lf 9731956871) (lf 1089973376620322962) (lf 14564368595) (lf 3449251)) (node (lf 50031738724379) (lf 11584834534455804051482) (lf 995415378645057692) (lf 3457359)) (node (lf 127005875298439) (lf 1745097) (lf 8389500973) (lf 3473785))) (node (node (node (lf 11208351879) (lf 117661569302606) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 12322848423038629232654) (lf 13872496542763149099064)) (node (lf 10035389090457605750792) (lf 9002857885867424759956) (lf 119311441649815) (lf 3522845)) (node (lf 120409073868947) (lf 35738222026781) (lf 56631493189671) (lf 3318163)) (node (lf 11342766217) (lf 127007486173319) (lf 1695919) (lf 95667175669776))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 106114751733905) (lf 132505178595473) (lf 14020102025498824900668)) (node (lf 7748434236364146507923) (lf 101167352135830) (lf 1794139) (lf 3326259)) (node (lf 1269911) (lf 103916399665309) (lf 62129454243881) (lf 3359083)) (node (lf 3959775243) (lf 15638012103) (lf 1085497268139327664) (lf 113260167282716))) (node (node (node (lf 95117487743115) (lf 138554706460786) (lf 95117487743115) (lf 95117487743115)) (lf 11289668611578937106450) (lf 133605092925651) (lf 210015311609918)) (node (lf 118209782145171) (lf 106115288719541) (lf 990912328639266970) (lf 3408193)) (node (lf 30239724216359) (lf 4228341807) (lf 1080992019110232232) (lf 3539313)) (node (lf 12684992683) (lf 120410282221707) (lf 1099011914909499570) (lf 126455514972206)))) (node (node (node (node (lf 9799024774) (lf 133053390143546) (lf 9799024774) (lf 9799024774)) (lf 96218744414351) (lf 14832738445) (lf 1117027414004367540)) (node (lf 13892722831) (lf 7852171315) (lf 16443449557) (lf 3383707)) (node (lf 10537361555) (lf 103916399648923) (lf 6376087639) (lf 3359063)) (node (lf 1035927981128999046) (lf 47834058006599) (lf 139104396091597) (lf 3375485))) (node (node (node (lf 13356032135) (lf 131955220676686) (lf 13356032135) (lf 13356032135)) (lf 35737416572945) (lf 13893165199) (lf 136905641107641)) (node (lf 3422740499) (lf 34638441930791) (lf 118761685926038) (lf 3326245)) (node (lf 33537051025429) (lf 33539064438813) (lf 1612345298024710182) (lf 3309923)) (node (lf 15637815465) (lf 1035941177416278150) (lf 62129722695729) (lf 113259361976336))) (node (node (node (lf 10403029131) (lf 1966192) (lf 10403029131) (lf 10403029131)) (lf 8855301943827497320616) (lf 1080978823360118928) (lf 139104664527069)) (node (lf 116558702747794) (lf 35737953558581) (lf 12765570287955625000986) (lf 3473719)) (node (lf 10335993998) (lf 139100906021021) (lf 66528037642281) (lf 3506539)) (node (lf 102815948431499) (lf 15638143177) (lf 64329148424243) (lf 126454307012636))) (node (node (lf 918828892453732493) (lf 100617462112403) (lf 133605092909203) (lf 8658034801)) (node (lf 118209782145159) (lf 136901614297257) (lf 68725718605901) (lf 3547567)) (node (lf 56628540203047) (lf 96718788228421268288241712) (lf 7315677227) (lf 3473779)) (node (lf 15906250925) (lf 119860459298954) (lf 66528306159701) (lf 105565330604086)))) (node (node (node (node (lf 4764852231) (lf 117660629778496) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 52232238784587) (lf 70926621122665)) (node (lf 13892706439) (lf 7852171285) (lf 1761367) (lf 3522833)) (node (lf 102814874558611) (lf 103366643826858) (lf 1859683) (lf 3490135)) (node (lf 3825541159) (lf 56630687883271) (lf 138554573168812) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 119861129461846) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783085) (lf 62127843434569) (lf 136905573990584)) (node (lf 5570453523) (lf 11437260579666835849238) (lf 1777753) (lf 3359023)) (node (lf 10478164998020038606868) (lf 68723839311917) (lf 15638257831) (lf 3424615)) (node (lf 8560118009301034123400) (lf 5973286983) (lf 13577380161132188794928) (lf 126453501706256))) (node (node (node (lf 11476787339) (lf 131956831289446) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 63227757764691) (lf 139104597410012)) (node (lf 3691175955) (lf 66524816023607) (lf 121510733439179) (lf 3391803)) (node (lf 12953297041) (lf 139100905906333) (lf 136904835915977) (lf 3342701)) (node (lf 102266125508746) (lf 1663051) (lf 1666395090623021106) (lf 138548935098396))) (node (node (lf 25839664226311) (lf 102816619585683) (lf 1089988771796639890) (lf 3187075)) (node (lf 1261056277933637652) (lf 1116998273120780468) (lf 139103053766869) (lf 3293509)) (node (lf 10847144912192706764806) (lf 11806492703664571351088) (lf 199018853187626) (lf 3277173)) (node (lf 8707709976289488486540) (lf 6241755211) (lf 68727597867061) (lf 126456051843126)))) (node (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 52232104501263) (lf 70926621024313)) (node (lf 9346855575561) (lf 12685090997) (lf 12617996333166656798742) (lf 3522841)) (node (lf 14698111123) (lf 102816283967642) (lf 1982691) (lf 3440987)) (node (lf 7046897705) (lf 127008023060679) (lf 1974479) (lf 3441023))) (node (node (node (lf 1138699) (lf 138552827412566) (lf 1138699) (lf 1138699)) (lf 132504104607919) (lf 132505178595533) (lf 2072701)) (node (lf 14161207443) (lf 101717107859607) (lf 136903762043093) (lf 3506479)) (node (lf 12684861595) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 3178857)) (node (lf 3959791659) (lf 7047159881) (lf 16175177905) (lf 138548129792016))) (node (node (node (lf 13624500363) (lf 133057014022256) (lf 13624500363) (lf 13624500363)) (lf 32439284424723) (lf 63227757748243) (lf 1139544861982818492)) (node (lf 5838921751) (lf 66524816023605) (lf 120960977617098) (lf 3522875)) (node (lf 1482921) (lf 4362592315) (lf 136905372803241) (lf 3441009)) (node (lf 7315234859) (lf 6107521035) (lf 134156727894226) (lf 113261375242286))) (node (node (lf 43433863536647) (lf 837769598330101906) (lf 6241820755) (lf 3293443)) (node (lf 32437539397651) (lf 1531963) (lf 139103053766813) (lf 3342667)) (node (lf 127005875314855) (lf 106115490054320) (lf 8389533805) (lf 3375481)) (node (lf 34637770743847) (lf 7315628109) (lf 139104933028083) (lf 138550679928886))))) (node (node (node (node (node (lf 1138823) (lf 1523770) (lf 1138823) (lf 1138823)) (lf 97318524510375) (lf 15906513101) (lf 139104933028053)) (node (lf 96216999387271) (lf 1482805) (lf 14832804051) (lf 3482023)) (node (lf 50031738707987) (lf 11584834534455803985946) (lf 1135028616763703452) (lf 3490127)) (node (lf 819750800968704134) (lf 1745101) (lf 68727060930637) (lf 3539321))) (node (node (node (lf 13355835527) (lf 119860592590926) (lf 13355835527) (lf 13355835527)) (lf 62125695688721) (lf 14027448523) (lf 13872528070709319761976)) (node (lf 7674638247921714299016) (lf 1499191) (lf 118211661586583) (lf 3178789)) (node (lf 120409073868939) (lf 68723839311931) (lf 1612345848116297798) (lf 3342687)) (node (lf 15637749927) (lf 127008023044231) (lf 131956832059566) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 132504104607913) (lf 132505178579089) (lf 14020102025498824769596)) (node (lf 1946329107) (lf 101167352037526) (lf 51133398278219) (lf 3359031)) (node (lf 1269903) (lf 139100906021045) (lf 66527500755017) (lf 3391851)) (node (lf 10994520702001000833034) (lf 14564335817) (lf 1990771) (lf 117658213859356))) (node (node (node (lf 95118293049483) (lf 138555109113976) (lf 95118293049483) (lf 95118293049483)) (lf 11289920813158069854226) (lf 133605361361107) (lf 8658067577)) (node (lf 12282159239) (lf 136901614297269) (lf 120410617757850) (lf 3440961)) (node (lf 56628003282983) (lf 4228309039) (lf 1117020816129196200) (lf 3359091)) (node (lf 11611234445) (lf 120410416439435) (lf 133605831098546) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 15906480269) (lf 1135041812513849524)) (node (lf 11745222795) (lf 4094107701) (lf 14564368533) (lf 3162383)) (node (lf 10537361547) (lf 103916399583387) (lf 6376087631) (lf 3408215)) (node (lf 1035927981531652230) (lf 56630151028807) (lf 139104396091565) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 133054732320846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446953) (lf 936862535504150670) (lf 136904835801273)) (node (lf 5570224147) (lf 30239992635415) (lf 972895731106496662) (lf 3162407)) (node (lf 33537051025421) (lf 68723570860077) (lf 15638257891) (lf 3342691)) (node (lf 12416524425) (lf 1035945575462789254) (lf 62129454063665) (lf 117657408552976))) (node (node (node (lf 11476770955) (lf 1982578) (lf 11476770955) (lf 11476770955)) (lf 8855234388183685070992) (lf 1080978823360086160) (lf 139104664527037)) (node (lf 116560313360530) (lf 3825655861) (lf 12765570287955624935450) (lf 3506487)) (node (lf 1286289) (lf 139101174472885) (lf 13282196222757367775272) (lf 3539307)) (node (lf 102816082649227) (lf 14564270217) (lf 1666395641519816786) (lf 131951865233436))) (node (node (lf 1171471) (lf 133602945179827) (lf 133605361344659) (lf 8658034753)) (node (lf 963870385950048390) (lf 136902151184565) (lf 68725718605853) (lf 3178821)) (node (lf 56628003266567) (lf 11806492703664705601592) (lf 7315480619) (lf 3506547)) (node (lf 12684992653) (lf 119860593516682) (lf 68727329415253) (lf 113261912113206)))) (node (node (node (node (lf 2617434119) (lf 119859653066816) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 52232104534087) (lf 70926621122649)) (node (lf 13892968591) (lf 12416622771) (lf 47834326425623) (lf 3424537)) (node (lf 102814874558603) (lf 103366643826842) (lf 7718363235) (lf 3539287)) (node (lf 7046766631) (lf 12027664488512367419398) (lf 131957301805228) (lf 3359103))) (node (node (node (lf 109960827576454) (lf 1753174) (lf 109960827576454) (lf 109960827576454)) (lf 97318524526737) (lf 62127843434513) (lf 1121530463204868280)) (node (lf 14161191059) (lf 11437260579116744491030) (lf 5973401673) (lf 3408175)) (node (lf 10478164998020038606860) (lf 68723839311901) (lf 15504007367) (lf 3457383)) (node (lf 1400875) (lf 7047028807) (lf 13577380161131920359472) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 63225610018867) (lf 63228026200147) (lf 139104597409980)) (node (lf 5838659603) (lf 3825655849) (lf 121510733439131) (lf 3440955)) (node (lf 12886179984) (lf 7084401006900703232156) (lf 136904835915945) (lf 3285391)) (node (lf 102266259726474) (lf 5302231115) (lf 134706483716275) (lf 100067235512366))) (node (node (lf 43431850270727) (lf 133603213631667) (lf 1089990970819895442) (lf 3195139)) (node (lf 1261056277933637640) (lf 1116994424628740264) (lf 121510733455517) (lf 3342661)) (node (lf 100617059377319) (lf 12953559225) (lf 199018852991018) (lf 3309941)) (node (lf 1433647) (lf 7315497035) (lf 13724918087124272185396) (lf 131953610063926)))) (node (node (node (node (lf 11208302727) (lf 133053792796736) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 12322848423588720623686) (lf 13872528070710125199448)) (node (lf 26939175854093) (lf 12416622741) (lf 12617996332616565440534) (lf 3277083)) (node (lf 12550627467) (lf 1548349) (lf 1892455) (lf 3473755)) (node (lf 7046766601) (lf 118210990497927) (lf 1974447) (lf 3473791))) (node (node (node (lf 1812062219) (lf 1785946) (lf 1812062219) (lf 1812062219)) (lf 106114751766673) (lf 114912858316945) (lf 70926889492541)) (node (lf 12013756563) (lf 100617327796375) (lf 136903762043081) (lf 3522863)) (node (lf 14832345243) (lf 106115557187765) (lf 1908841) (lf 3211625)) (node (lf 32438747488267) (lf 99135754527527676485877768) (lf 16175145169) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 136355548954736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878470707) (lf 63228026183699) (lf 1056863)) (node (lf 47832446984211) (lf 8120639541) (lf 990912328639266970) (lf 3277117)) (node (lf 1482925) (lf 4362592311) (lf 132506789159081) (lf 3457393)) (node (lf 7315267629) (lf 12175256455500821782538) (lf 134156727894194) (lf 117659421818926))) (node (node (lf 9961593089371192508422) (lf 1089973376620331187) (lf 7852433491) (lf 3326211)) (node (lf 50029725442067) (lf 33539064487979) (lf 139103053717661) (lf 3359055)) (node (lf 127004935774343) (lf 630857) (lf 7584194637) (lf 3408249)) (node (lf 11142112670088899674150) (lf 14027432139) (lf 136905641320661) (lf 105565599039546))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 11879702699) (lf 14027432077) (lf 139104933028021)) (node (lf 113809185431687) (lf 3825639475) (lf 16443416787) (lf 3514795)) (node (lf 50031738707979) (lf 11584834533905444192282) (lf 1135028616763637916) (lf 3539279)) (node (lf 1035927981531660455) (lf 14228750536) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1687630) (lf 11208417415) (lf 11208417415)) (lf 62126769446957) (lf 113813078204559) (lf 136905641238745)) (node (lf 1204243) (lf 34638441930803) (lf 118761685926086) (lf 3260709)) (node (lf 8043618171440365453450) (lf 33539064504349) (lf 1612345848116297766) (lf 3514795)) (node (lf 12416589993) (lf 1035945575865450695) (lf 1974385) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 132505178546321) (lf 14020102025498287898684)) (node (lf 3557007381) (lf 100617260679318) (lf 50033349713947) (lf 3408183)) (node (lf 1237135) (lf 103916399599773) (lf 66527500754985) (lf 3441003)) (node (lf 102816082665643) (lf 15638077641) (lf 64329148555347) (lf 119857237147676))) (node (node (lf 774704907479523466) (lf 11289920815357093109778) (lf 133605361377491) (lf 8658067569)) (node (lf 14429642887) (lf 106115288719529) (lf 1810525) (lf 3473729)) (node (lf 56628540153895) (lf 1581121) (lf 1117024664621220008) (lf 3391859)) (node (lf 15906218155) (lf 119860593524939) (lf 2007157) (lf 133052584837166)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 11745452175) (lf 8707854109071898132620) (lf 1135043461982617780)) (node (lf 13892706443) (lf 7852204085) (lf 16443482325) (lf 3211535)) (node (lf 12550643867) (lf 102816351084699) (lf 6376054863) (lf 3424599)) (node (lf 1384489) (lf 56630687948871) (lf 132507057627309) (lf 3416479))) (node (node (node (lf 1140924423) (lf 136353267253326) (lf 1140924423) (lf 1140924423)) (lf 62125695639569) (lf 1712209) (lf 136905574121688)) (node (lf 3422773267) (lf 11437260579666835947558) (lf 118761685827734) (lf 3162411)) (node (lf 51131384569869) (lf 68723570860061) (lf 128108608643271) (lf 3359079)) (node (lf 15637881001) (lf 1646665) (lf 13577380161132188991568) (lf 119856431841296))) (node (node (node (lf 13624254603) (lf 2031736) (lf 13624254603) (lf 13624254603)) (lf 8855301943827363070096) (lf 1080978823225868432) (lf 139104664395965)) (node (lf 116560313417877) (lf 35737953558569) (lf 12765561280206010400794) (lf 3522871)) (node (lf 1581213) (lf 139101174472877) (lf 13282196226605859799080) (lf 3178861)) (node (lf 102266259734699) (lf 15638012041) (lf 1666395641519816754) (lf 133051376877596))) (node (node (lf 25839664226315) (lf 102816485367955) (lf 1089990970954121427) (lf 8657969217)) (node (lf 3825393673) (lf 136902151184553) (lf 68725718556701) (lf 3195205)) (node (lf 56628540137479) (lf 11806492703664705601584) (lf 6644391979) (lf 3539315)) (node (lf 15906349229) (lf 1679437) (lf 68727329415221) (lf 119858981978166)))) (node (node (node (node (lf 4764917767) (lf 1572928) (lf 4764917767) (lf 4764917767)) (lf 35737416622125) (lf 43435743043599) (lf 66528306077785)) (node (lf 7600842263877932630150) (lf 12685058227) (lf 12617996333166656897094) (lf 3473689)) (node (lf 120409073885339) (lf 103366643761306) (lf 194621209362531) (lf 3359067)) (node (lf 3825606697) (lf 118211393167559) (lf 138554371571884) (lf 3383707))) (node (node (node (lf 109962438189190) (lf 126458199326806) (lf 109962438189190) (lf 109962438189190)) (lf 106114751783081) (lf 62127843418129) (lf 136904768684216)) (node (lf 10403111059) (lf 101717107957927) (lf 8120901719) (lf 3440943)) (node (lf 10478164998020038557708) (lf 68723570810909) (lf 15504007335) (lf 3506535)) (node (lf 32438747504683) (lf 5973352521) (lf 16175177961) (lf 133050571571216))) (node (node (node (lf 11476885643) (lf 136354877866086) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 63227623530515) (lf 139104597278908)) (node (lf 3691175943) (lf 8120639543) (lf 121510733373595) (lf 3473723)) (node (lf 160532187676712) (lf 9298010295745849426076) (lf 128108608430249) (lf 3375473)) (node (lf 1417261) (lf 6107553867) (lf 134706483585203) (lf 102266258800686))) (node (node (lf 43433863553039) (lf 133602945163411) (lf 1089990970954113170) (lf 3260675)) (node (lf 1261056277933621256) (lf 1116998273120780456) (lf 139103053766861) (lf 3211591)) (node (lf 96218610196615) (lf 12953559217) (lf 199018181902378) (lf 3342709)) (node (lf 26941189349415) (lf 6241787981) (lf 13724936101522781667380) (lf 133053121708086)))) (node (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 12322848423588720623630) (lf 13872528070710125199416)) (node (lf 44531361898505) (lf 16443187381) (lf 119311441748167) (lf 3391773)) (node (lf 14698111115) (lf 35738222026805) (lf 57731273482311) (lf 3490139)) (node (lf 11879653543) (lf 127008023109831) (lf 1892559) (lf 3506559))) (node (node (node (lf 2885804043) (lf 126458467762266) (lf 2885804043) (lf 2885804043)) (lf 132504104607917) (lf 132505178595529) (lf 68727329366077)) (node (lf 14161240211) (lf 828762948696850582) (lf 119311374647496) (lf 3162419)) (node (lf 14832607389) (lf 106115557187757) (lf 66528037642343) (lf 3309929)) (node (lf 3959808043) (lf 14027399367) (lf 16175145137) (lf 102265050841116))) (node (node (node (lf 15944059559947) (lf 138554572243056) (lf 15944059559947) (lf 15944059559947)) (lf 63225610002451) (lf 12470404365078758055954) (lf 1056831)) (node (lf 12282159251) (lf 8120705081) (lf 120960977617050) (lf 3350935)) (node (lf 12081004712) (lf 4362592303) (lf 136904835670185) (lf 3482023)) (node (lf 7315234829) (lf 120410416455883) (lf 134156727763122) (lf 119858445107246))) (node (node (lf 9731956875) (lf 1089971177462849682) (lf 7852466261) (lf 3350935)) (node (lf 32437539397643) (lf 33539064422427) (lf 139103053652125) (lf 3408207)) (node (lf 100617059360903) (lf 178126521466952) (lf 7584194605) (lf 3424633)) (node (lf 11142112670088899674126) (lf 14832738507) (lf 136905641320629) (lf 113262180548666))))) (node (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 11879702695) (lf 15906611405) (lf 1135043461982863540)) (node (lf 11745239183) (lf 4094074931) (lf 14832836821) (lf 3547567)) (node (lf 10404368996933625331722) (lf 103916399648939) (lf 1135028616360984732) (lf 3342675)) (node (lf 1035923583082487942) (lf 1630279) (lf 13429788193594314162220) (lf 3219847))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 62125695672337) (lf 13893197967) (lf 136905641238713)) (node (lf 1543675923) (lf 31339772796967) (lf 972895731106496662) (lf 3309861)) (node (lf 1286173) (lf 68723570860085) (lf 1612345848116068390) (lf 3162467)) (node (lf 11879653513) (lf 963883583378350214) (lf 70926084186217) (lf 105562780467216))) (node (node (node (lf 9597722763) (lf 1884262) (lf 9597722763) (lf 9597722763)) (lf 132504104607889) (lf 941365585509941392) (lf 14020088509751603462204)) (node (lf 5704491029) (lf 1515577) (lf 12765570287955625001034) (lf 3424567)) (node (lf 10403111055) (lf 139100906021037) (lf 66528037642313) (lf 3457387)) (node (lf 96218878664843) (lf 14027399305) (lf 64329148555315) (lf 1277980))) (node (node (lf 918820095555379338) (lf 102816619602099) (lf 120410953375891) (lf 8658067521)) (node (lf 14429905047) (lf 136902151184567) (lf 68725718605909) (lf 3522881)) (node (lf 30239724199943) (lf 35738222010417) (lf 7315677259) (lf 3424627)) (node (lf 12685025453) (lf 113263389532298) (lf 68727597867123) (lf 102266795671606)))) (node (node (node (node (lf 2617368583) (lf 113262583201856) (lf 2617368583) (lf 2617368583)) (lf 11745419407) (lf 1695823) (lf 2039929)) (node (lf 11745222791) (lf 7852236853) (lf 16443416725) (lf 3490065)) (node (lf 14698127515) (lf 846779546229620890) (lf 1576312102422495310) (lf 3473751)) (node (lf 3288670247) (lf 56630151012359) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 4899086345) (lf 138552290541646) (lf 4899086345) (lf 4899086345)) (lf 62126769446929) (lf 62127843434573) (lf 136905574121656)) (node (lf 5570256915) (lf 11437260579666835947542) (lf 118211594469526) (lf 3309867)) (node (lf 10478020865789331144716) (lf 68723839311925) (lf 15638257863) (lf 3408231)) (node (lf 15637749897) (lf 5436416071) (lf 13577380161132188991536) (lf 1179664))) (node (node (node (lf 10403045515) (lf 2064508) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 1728595) (lf 139104127525053)) (node (lf 1237015) (lf 4362543159) (lf 12765570287405265141786) (lf 3359035)) (node (lf 1581201) (lf 139101174472861) (lf 136905372803303) (lf 3244397)) (node (lf 95669055742090) (lf 8560262142083443769480) (lf 1666395641519685682) (lf 136349911810076))) (node (node (lf 43431850270731) (lf 133603213615283) (lf 981902380739747986) (lf 3162371)) (node (lf 1261038683465875464) (lf 864792845495992488) (lf 68725718491165) (lf 3227973)) (node (lf 10847144907794660253702) (lf 11806492703664705568816) (lf 199018853187658) (lf 3178869)) (node (lf 15906218125) (lf 5436448843) (lf 68727597867093) (lf 1490998)))) (node (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 26941189365777) (lf 52232104534031) (lf 70926621024345)) (node (lf 1187857) (lf 16443154611) (lf 12617996333166656897046) (lf 3490073)) (node (lf 12550627475) (lf 846779546229620890) (lf 1884387) (lf 3391835)) (node (lf 7046832169) (lf 113812943986823) (lf 1974503) (lf 3408255))) (node (node (node (lf 109962438246537) (lf 131955757547606) (lf 109962438246537) (lf 109962438246537)) (lf 97318524493969) (lf 62127843385361) (lf 1121530463204868280)) (node (lf 12013723795) (lf 101717107957911) (lf 8120901717) (lf 3457327)) (node (lf 10537361549) (lf 68723570745373) (lf 15503777959) (lf 3539303)) (node (lf 3154485291) (lf 7047094345) (lf 16175177937) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 63225475784723) (lf 63228026216531) (lf 139104060407996)) (node (lf 5838659591) (lf 4362543157) (lf 120410684874907) (lf 3506491)) (node (lf 1417385) (lf 9298023808193998979228) (lf 136905372803273) (lf 3408241)) (node (lf 4094009387) (lf 5302214667) (lf 133605898215603) (lf 105564793733166))) (node (node (lf 43433863536651) (lf 133603213598867) (lf 1744981) (lf 3285391)) (node (lf 1269787) (lf 1116998273120764072) (lf 121510733389981) (lf 3490121)) (node (lf 100616656707719) (lf 12953526449) (lf 1941613) (lf 3252619)) (node (lf 26941189349391) (lf 7315529805) (lf 13724936103172250435636) (lf 136351656640566)))) (node (node (node (node (lf 10134610055) (lf 138551351017536) (lf 10134610055) (lf 10134610055)) (lf 35737416622097) (lf 12322848423588720590862) (lf 13872528070710125068344)) (node (lf 10035389090457605750796) (lf 16443220149) (lf 119311441748119) (lf 3490077)) (node (lf 14698373275) (lf 35738222026797) (lf 57731273482279) (lf 3539291)) (node (lf 12416524455) (lf 118211393151111) (lf 1892527) (lf 3539327))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 114912858284177) (lf 14020102025498824900700)) (node (lf 14161436819) (lf 101167352135846) (lf 136354006204616) (lf 3277107)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 62129454243913) (lf 3342697)) (node (lf 3154468875) (lf 14564270279) (lf 16174948529) (lf 105563585773596))) (node (node (node (lf 24740957921293) (lf 136355683172466) (lf 24740957921293) (lf 24740957921293)) (lf 63225878437907) (lf 120410953392339) (lf 778303)) (node (lf 14429642899) (lf 8120639529) (lf 120960977551514) (lf 3375425)) (node (lf 1368103) (lf 4228341815) (lf 1117024664621465800) (lf 3506545)) (node (lf 11879686315) (lf 113813212455051) (lf 1099011914909499570) (lf 1425454))) (node (node (lf 113809185431691) (lf 1089973376486105234) (lf 7852499029) (lf 3416479)) (node (lf 50029725442059) (lf 11584834534455804051498) (lf 1135028616763703500) (lf 3440975)) (node (lf 127005875364007) (lf 1679561) (lf 8389501005) (lf 3449251)) (node (lf 11142112670088899641358) (lf 15906480331) (lf 139104664576213) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7a432c4650949 0x1f5a433c7af0446 0x1e9a434c223045e 0x1e8643487a10442) (w 0x1cb2434c3c30709 0x1dfc35a486b8f2a 0x2132437c73110db 0x1b7a438c8470a7a)) (q (w 0x1a1c37348738f2a 0x21d63bf877c8dcf 0x1dfc3ac48778dc6 0xf0c25f477d8efa) (w 0x21ee3ca86b090f3 0x1f4e1ae835b0fa5 0x198243ec53d0c35 0x1de243fc6890f26))) (q (q (w 0x1e543c948818f2a 0x221643587789107 0x1cca443c7950d9d 0x222e29488898d06) (w 0x1de2446c19f0581 0x223e33088839106 0x21cc358489190fa 0x220644086c28d63)) (q (w 0x1e4c449c7950ea9 0x225e33085b3112b 0x226621d843f0709 0x1a3a44dc40d0709) (w 0x5a40fd468f8e4a 0x227e43d8754913b 0xdba450c2730621 0x1e7433048a38442)))) (q (q (q (w 0x229e19087ca914b 0x20ea454c3610fad 0x7f2455c8330a12 0xd643ea48ad837a) (w 0x9dc00447d586ba 0x1a8c3c286bc915f 0x52235ec15504c6 0xb4415648b181ce)) (q (w 0x22d619183689167 0x190245bc29d0c19 0x22e633185f1064e 0x87610e85490b5d) (w 0x12b245dc01b0069 0x1cb245ec3bd0786 0x1df42d7472d9126 0x14dc25648bf8c46))) (q (q (w 0x230e14982789183 0x23160f081e50ca5 0x1772463c8870dbd 0x155c31648c98bf2) (w 0x233634487889197 0x1c02467c35906d9 0x1c9438147018eba 0x1b1a468c6b90e07)) (q (w 0x1e3437048d38d02 0x235e1b688d58f16 0x1b5a38ac7950e29 0x1e3436848d98d0a) (w 0x236646c871c91b7 0x1e2246ec667109d 0x19f437948df8e2a 0x1982470c6a906fa))))) (q (q (q (q (w 0xf7426f47998f32 0x1a0c35b48e389ea 0x239e37281ff11cb 0x23a6004808d1049) (w 0x23a4475c50d1065 0x23be43d878891db 0x23c641280930fbd 0x209400483e300b5)) (q (w 0x46408e800891e7 0x23de3ca86c291eb 0x1b7a47cc8770c3d 0x23f615888fb91ee) (w 0x1c32342c6850d95 0x1e54384470d8efe 0x1adc3ae879a8e13 0x23fe0ff86b78cc2))) (q (q (w 0x1bfa35dc6870d75 0x13d41c249018e1a 0x24163c6878a9207 0x2132483c1a302b9) (w 0x1fbc484c81505a2 0x2436118815c9217 0x1a9413286770d7d 0x19de375837c84cb)) (q (w 0x19f60aa867d0d51 0x2432354c5f90c61 0x77c188490d846a 0x241a487c33d06f2) (w 0x241e31886350bfa 0xc62488c33f0625 0x47c0a4491380a2 0x245e0468008922b)))) (q (q (q (w 0x46c48cc1170011 0x247604581489237 0xd8c3eb491f8236 0x24861ad87ee8faf) (w 0x8e41bc4923902a 0x249e46d86c4924b 0x1bea494c5f90bb5 0x1e3438b492b8f2a)) (q (w 0x2072497c70b125b 0x18b2498c6670cc6 0x19b440e49338bf2 0x198c42649358cd2) (w 0x24e6334884c926f 0x24ee40a866b1099 0x149c49ec8890e1d 0x1b1a4a0c499127f))) (q (q (w 0xb1c318486d90da 0x25161f184d89287 0x251e42984571079 0x252619183210fa1) (w 0x19841b688730f25 0x1f224a5c3330f27 0x206a4a6c8050642 0x149a4a7c81308ae)) (q (w 0x1c943ce49518a7a 0x24e649c88488f3b 0x254e19d82670621 0x20ea4aac6830eb5) (w 0x255e3e3884f09d6 0x11361c083830899 0x1d024acc5e70c3d 0x1df4311495b8f2a)))))) (q (q (q (q (q (w 0xcb40de830292bb 0xbd40ac82f092bf 0x55c0ad82f285e3 0x258610f836e85eb) (w 0x196c10f88e706dd 0x113c27148e78cbe 0x1dfc3b3496387a2 0x1d024b3c6d312cb)) (q (w 0x1e543b149699126 0x1d0643987408f2b 0x137427183fd07cd 0x1db24b5c09310e7) (w 0x67c0c2496d8d0e 0x25c61cf802a92df 0x25ce3f681691079 0xe12473c16911cd))) (q (q (w 0x1e34362497588be 0x1d8a4bcc76512ef 0x1de43114763919a 0x16c44b48572919b) (w 0x39406f800892d3 0xa4c14c831292f7 0x1dee482877a92fb 0x231c180497f8c7e)) (q (w 0x21b4156498186d6 0x7840e749838402 0xc4c4c3c319130b 0x2094285883a9313) (w 0x26363c2866e9317 0x263e0aa80010d46 0x1d924c8c1b7037e 0x1e543bc49938f1a)))) (q (q (q (w 0x8024cbc5cd132b 0x25e41594999837a 0x1cba4cdc65f0b9a 0x14a44cec7650f1a) (w 0xb54426499f8ba2 0x7f4358836c9343 0x19c433780009347 0x19c646d872e8cdf)) (q (w 0x19024d2c9050ead 0x249c15949a78bca 0x188a4d4c25b05fe 0x1aca440c2b11102) (w 0x26b636889ab8f1a 0xc0a4d7c13d0a0d 0x26c61b588c7918e 0x6144b883c7006d))) (q (q (w 0x26ce1aa8378830b 0x26d60ab81590486 0xac24dbc11f09b9 0x10f41c249b982d2) (w 0x197c12d8304887b 0x26f60b482009377 0x190a343c6870db1 0x33c0a446d98bce)) (q (w 0x270604888ec937f 0x1e224e1c1690a51 0x1a0c36449c5910e 0x96c18c8802938f) (w 0xdba4e5c24f1393 0x14f446649cd85a2 0x274629e8622939f 0x54a37dc8930df5))))) (q (q (q (q (w 0x1a0c372489389f2 0x27562f2865093a7 0x197c32d83211301 0x6740d389709303) (w 0x1d6e4e9875a834f 0xab24aec95d0b65 0x13c44814971924e 0x20924e9c4d91207)) (q (w 0x119c27149d791d6 0x197c4de49d98242 0x276e2448608937b 0x27761b588fb055d) (w 0x27523b2c9ab0ec9 0x13724eac5cb0aee 0x1d743a349df8242 0x15d44f0c6d50ebb))) (q (q (w 0x195c14f865093c7 0x271e4e3873293cb 0x279e32f8529055a 0x195c328829f0c11) (w 0x14a433889ba93d3 0x27ae2898169037a 0x15ca4f6c25b0601 0x278418149ef837a)) (q (w 0x1d0a4f0c1bd0ae6 0x27ce36289f18f1a 0xde24fac48508e1 0x15dc32b49f785ca) (w 0x1d9c3bf874493f3 0x27ee2e5856f0ecf 0x7f24fec68705fd 0x26ac3a1489f913e)))) (q (q (q (w 0x27fe08f83189357 0x2806207809111d1 0x5a41564a039316 0x281e08b8802940b) (w 0x1952504c48d0cad 0x87c3d94a0b867e 0x7cc1108a0d8fc6 0x28363d08a0c941f)) (q (w 0x12d44e8c65b13a1 0x284e2bc86449423 0x52250ac53b0c59 0x33250bc091004a) (w 0x306060829b0916 0x12a4066c3bf0751 0x104c294429b895e 0x1a043a187310aea))) (q (q (w 0x80435986b50cfe 0x104e32f8513037a 0x16c23a1c46509c5 0x1dfc3984a198af2) (w 0x223644681868e63 0x12ba50dc32d0f7d 0xe1250ec0250052 0x22f42548a1f890e)) (q (w 0xa42154a218802 0x25b42e84a238042 0x25b615985130d9a 0x1372512c7650ba1) (w 0x4640a44a2787fa 0x14942b485ae9453 0xf2c1c2456983f6 0xe7c2574a2b8912))))))) (q (q (q (q (q (q (w 0x21b643681fa945b 0x25dc38b4a2f8562 0x25de0ab82f68e2f 0x265630f89950b9d) (w 0x182a518c1bd0ff5 0x28ce3168635053a 0x16bc0fd851f0ae1 0x1a0c3aa86b30e8e)) (q (w 0x1b4436a86890cfe 0xcb42bc83030d9e 0x19fe0de865f0cb6 0xc62367c1e10421) (w 0x144c40b4747849e 0x27564ea856e946b 0x149c51bc9c70561 0x28ee2f2862c9473))) (q (q (w 0x1e242d7863f0a76 0x15a251ec65b0eaa 0x1a0c3aa86b50e66 0x1b1c36486890d02) (w 0xb5429e82b10d86 0x15a60b4865f0cb6 0x1582340c29305dd 0x1a0e3168631035a)) (q (w 0xb12344c75d0ae5 0x120c25246c3911a 0x44c686ea8d8f 0xbc01686eb86fa) (w 0x3c407980c70186 0x31e2cf8516805f 0x3ce1288259131d 0x1cce326829f0c19)))) (q (q (q (w 0xb124c6c5110bb5 0x14ec3174a3f84e6 0x290e13983189483 0x5641708187057d) (w 0x291e19e8314948b 0x1702470c8e102a9 0x12243284a498426 0x29362fc86509497)) (q (w 0x5a432f886d0565 0x15e4275864490db 0xa7c1ab4a4f8cb6 0x2e40754a518c9a) (w 0xe9e1df83a694a7 0x140e28183830a09 0x1374282c48d0bb1 0x12ec3164a5588c6))) (q (q (w 0x6b43184a578aba 0xefc2544a598c5a 0x23ec1b74a5b895e 0x9940aa48fb855e) (w 0x289e51384e284cb 0xb0252ec2730bc5 0x220c30f4a5f84d2 0x29862f388838cc2)) (q (w 0x131c531c92d0f2d 0x15c1f34a658cc2 0xdaa533c4dd09b2 0x1822534c6670666) (w 0xdaa535c2970baa 0x165247cc66b11f2 0x47c1894a6d880e 0x29c62bc856e94df))))) (q (q (q (q (w 0x29ce14b829f0621 0x1daa53ac39d095d 0x29de38e85cb0e4a 0x1c4253cc2730bb5) (w 0xc6c18a46858d0a 0x29f60ce818694f7 0x1e76330879d0e21 0x1e5a53fc7970cc1)) (q (w 0x1e2e330878b0f1a 0x1bcc1be47978c7e 0x148c44286228de7 0x2340a44a818a7a) (w 0x2a162ac862e9507 0x6c2388c7250e21 0x1a1c3cf4a878066 0x1912544c661060a))) (q (q (w 0x1ba436649c5938a 0x1984157879f0d9b 0x2a3606c82d51517 0x2a3e25280270951) (w 0x1982548c32d0601 0xea4252479b8f36 0x2a562588a93951e 0x2a5e01480270585)) (q (w 0x61a54cc2e90c69 0xafc1608a9b804a 0xb040ac8a9a953b 0x22543304a9b857e) (w 0x2a7e29e8522912b 0xafa550c1a50585 0x2e41604aa385ca 0x17f413585da954b)))) (q (q (q (w 0x1bbe377837c954f 0x1b46368878d14fd 0x153c3164aa98606 0x2ab631482c09557) (w 0x190a557c1a30ac1 0x12fc2544ab18bca 0x1bc6378837c9567 0x17642f182970c19)) (q (w 0x14a40c9854c956b 0x1c9438e4ab78a46 0x2ae609184e28e3b 0xde2368c6d10601) (w 0x298c2644abb8636 0x6b41bc4a638cc2 0x2afe1c6841a957b 0x1492560c39d0949))) (q (q (w 0x2540a44ac382be 0x23e616e88f8958b 0xdba563c387083d 0x9415f4ac9859e) (w 0xb9c3184acb8582 0x22ee0d088ba959b 0x1cca506c3651419 0x19a443e4733891a)) (q (w 0x876334821c90fb 0x22ca45ac3591169 0x199c4a548b386b6 0x19e633c80009297) (w 0x233dc67b0001 0x19d400046738ce6 0x19d635181548003 0x552351c6a502a9)))))) (q (q (q (q (q (w 0x1bb41be41558d4e 0xeee37b83ba86fb 0x1982287c7230a1d 0x1e3434e46618f3e) (w 0x1a4e3bf86928d3b 0x1a7a34bc7250d2d 0x1c941dd469f8e4a 0x1a4637486908777)) (q (w 0x1a8234cc6e90d31 0x1e1439346a18dd2 0x1a2e3c2868a8d4b 0x1ab2353c7850d55) (w 0x1e1c33946ab8f0a 0xdf63c3837c8ce7 0x2356c7770ddd 0x1d4c35140018ea6))) (q (q (w 0x19e639086788d47 0x1b02374c7210de1 0x1b7433d46c18dba 0x1b762428a6a8cf7) (w 0x257a376c6671169 0x24f429146ef86c2 0x1bde1ea8abe8de3 0x2a42390c92d0df9)) (q (w 0xadc46147238202 0x1c9e05f85da8e4b 0x11ba3a9c0210589 0xdaa393c5d90e4e) (w 0x24b453f47778642 0x1e161ea8a648eff 0x15162a1854511c1 0xb0415f80e314f9)))) (q (q (q (w 0x1e3602a81ce8f0f 0x1e7e00280b90d85 0x22d600380bd1311 0x16c249ec87f0dbd) (w 0x1d6c2d8495f912a 0x29ae1f084de94cb 0x24042104a91823e 0x14162418504957f)) (q (w 0x2b3e2ed84850bc5 0x164a568c92f099d 0xc4a569c65503da 0x237c2654ad5821a) (w 0x13ac080864515af 0x3740044ad9865a 0x16b256ec0e315b7 0x24f41b74895912a))) (q (q (w 0x2b8605c846e95bf 0x73a571c5110bc5 0x29941b64ae580a2 0x2b9e4d2864094cb) (w 0x21dc3114ae98b62 0x113c2ee487786de 0x2bb607384ac95d7 0x2b8e127844f15c5)) (q (w 0x2632577c1b911c1 0x374160498d849e 0x195a579c27515e3 0x15e44af4af5867e) (w 0x2bde1d184ae92bf 0x2be62e589650dfd 0x2bee039838f083d 0x1cba57ec721098d))))) (q (q (q (q (w 0x24bc24b4aff920a 0x45c13e4b018992 0x1cd2581c3150622 0xe3429184c70e3a) (w 0xbb40ae4b0587aa 0x17242644b0785d6 0x106a2e4c6430e46 0x1cf2391c5ad0df6)) (q (w 0x19ec39f4b098dd2 0x2c364c985ca9617 0x2a4a576c38715d9 0x1d743874b0f8b2e) (w 0xe3428984950ade 0x137a588c45707aa 0x160c4704b13823e 0x2b4c32845838b0a))) (q (q (w 0x2c5e3018650962b 0x18c258cc44f0951 0x1e4a58dc2c70bca 0x4042e44b1d8646) (w 0x235c52745c989d6 0x1e7a46bc65f0666 0x93c1894b1f817e 0x29dc2634b2181ee)) (q (w 0x2c8e1c384ae94ef 0x2c9627d84fd0709 0x1d42593c383097d 0x121c5254b298cfa) (w 0x2cae2bc863e9497 0x12b425280b908e5 0x17fc23085d8965b 0x2cc630085da965f)))) (q (q (q (w 0x19ea599c58914cd 0x107c20d803f001a 0x2cd61ff83e68cf7 0x12fa57bc0e915ed) (w 0x12bc2448b37877e 0x12b259cc0e10bba 0xfc42b74b3b870e 0x19f439f43f187f2)) (q (w 0x2cf62cb851687f3 0xe642524b3f8bb2 0x2cae2f38b2a9683 0x73a5a1c5e50bb5) (w 0xc625a2c319068e 0xcfc18a4b47839e 0x183445b8a9a9693 0x2d2e1d184ac9537))) (q (q (w 0xc545a6c29504f9 0xdfc5934b4f8632 0x2d4612782ae964f 0xdba089c1130629) (w 0x2ec1604b538dbe 0x2d5e1c6849496ab 0x11c45acc0bf1169 0x2d761c6849896b7)) (q (w 0x2d7e18981df0f19 0x2d861c083991659 0x137a5b1c58913d1 0x1c05e8b6587ce) (w 0xafa5b3ca6708e2 0x14445a14b6984e6 0x2dae1a3815c9687 0x13ce27b84f30709)))))))) (q (q (q (q (q (q (q (w 0xde25b6c39b0959 0x16243284b6f85ce 0x113c1e889d496e3 0x9fa4eac4dd09be) (w 0x2dce16282c30526 0x18c25bac0e30302 0x2b1a5bbc2c70962 0x2b1e0a484ad00d6)) (q (w 0x2de625d84b90709 0x21a25bdc0e91695 0x28ca434c4870802 0x572519c3810aae) (w 0xc8c1b54b7d8532 0x2e0619188ce96ff 0x940cf82b90305 0x18ba15cc4ad0a72))) (q (q (w 0x18d25c1c60505c6 0xd0c32a42b98572 0x1aac0e14b858c0a 0x25942e546ab8cea) (w 0x9c41624b878f32 0x18c25c5c0e11713 0xa7c3054b8d85c6 0x2e461a88656971f)) (q (w 0x18d25c9c5531531 0x115c5ab4b95834a 0x176a3cec79d16af 0x17f45c64aad955a) (w 0x2e5e23585e2971b 0x17025ccc9031499 0x16362c68b9b847e 0x13625cec1ed0ca9)))) (q (q (q (w 0x29325cfc40707fe 0x2e7c5bc4ba189ea 0x10041c24ba388ca 0x2e9e1398312974b) (w 0x2ea62fe826f0bb9 0x2e865bc8ba31741 0x293432983490a01 0x162c3294ba38bf2)) (q (w 0xe142c48a4c9757 0x2ebe2318903175b 0x2a725d8c33d06f1 0xcb42e44bb384e6) (w 0x2ed60d485608b93 0x1a0a5dbc5e50c5d 0x61a5dcc3810c06 0xe125ddc5590a9e))) (q (q (w 0x18ca58bc903162e 0x2cb25dec5e5058e 0x1bd25dfc381072a 0xd2c0ae46f586fa) (w 0xe042804bc1869a 0x894115867c9787 0x1af614286bc978b 0xde429d82130b5d)) (q (w 0x1dcc2f94bc78c5e 0xff450f4bc98dd2 0x13445698a4c9797 0x12a2569c5f907ba) (w 0x17625e6c46901c2 0x138a5e7c4610bf6 0x10f25e8c46b0242 0x11a425444398872))))) (q (q (q (q (w 0x2f4e14a8278887b 0x9825eac88f0c45 0x7042ba42618d7e 0x2f5e24084728d7f) (w 0xe7425680b91581 0x2b061ff8656873b 0x2f6605e80b514e9 0x2d8a5edc7110ed5)) (q (w 0x100c1c24b638706 0x2f7e1c1859297bb 0xc4a5f0c457092d 0x21fc4e74be3915e) (w 0x131c497849a939f 0x2f9646c8302925f 0x18c25f3c24f057d 0x101c3294be98c0a))) (q (q (w 0x574302862e97d7 0x2fb611e8243160e 0x2fbe32888690c59 0x1d225f8c6010ca5) (w 0x2c343854bf38e06 0x2fd607382ee961b 0x299a5fbc6250ca1 0xbb431a4bf98902)) (q (w 0x2ff60f4865297f7 0x182a5ffc04700c9 0x300e3178c018912 0x9fa602c29f0c5d) (w 0x301e15f82c301ba 0x15c2574c65d15d1 0x120425f4c098366 0x303608084c89817)))) (q (q (q (w 0x94607c0b90011 0x304e1cf84ac9823 0x138a60ac1cb0629 0x305e23384af084a) (w 0x191260cc2dd0fed 0x15242c14c1b865a 0x1d6c50c45478a8e 0x85410c86748eb7)) (q (w 0xc8c4638b80983b 0x85410c8154918f 0x308608f84e2983f 0x308e18a82950631) (w 0x1762612c1150629 0xc52613c4890902 0x12042374c298692 0x30b614a86549857))) (q (q (w 0x30be243848109b9 0x2332570c48115c1 0x2afc5ab48cd8e12 0x2b445ab4abf871a) (w 0x9bc1884ad188ae 0x30ce13b83129863 0x21de110853d10ed 0x221631188850a4d)) (q (w 0x30d613785fd0bb5 0x30de18a80bb0621 0x1bba61cc00701d5 0xfcc2d64c3b8202) (w 0x1cd4381842f0836 0xda61ec86b0eaa 0xdb440a4c3f8356 0x310e18d833f1883)))))) (q (q (q (q (q (w 0x31161cf80850855 0x2752623c90309b9 0x15c2624c9f11326 0x26742e54c4b8aee) (w 0x313614b827c933b 0xb1c2e589790561 0x25e631686350bca 0x313e2528c110959)) (q (w 0x12a4628c48709b9 0x14a2629c0b70176 0x315615889c7938e 0x227a62bc6bb03f9) (w 0x213244fca19037a 0x29c44274c5992f2 0x31761fd844698b7 0x31465138c510709))) (q (q (w 0x317e25784a9077e 0x213a514c0df1451 0x13cc48187c7065a 0x53440a4c619316) (w 0x318426f4c638f8e 0xb3c4ee4c659316 0xd5a4eec65f0cb6 0x31a60f38c67852a)) (q (w 0xc62635c32113b9 0xb3c47d4c6d8576 0x23f647e836e91f7 0x22637cbd70959) (w 0x120c5d24c71816e 0x9e25d2c4e309be 0x31ce2f185d9052e 0x190263ac37702a5)))) (q (q (q (w 0x178c4254c778b02 0x31ee233829a98f3 0x22c04781450012 0x16844eb898b0b3e) (w 0x26844388a3898fb 0x57c0c4819f0c6a 0x21d430e4a398cbe 0x194c2d985e50eb2)) (q (w 0x164c42689a110e2 0xdd41bb82310c6a 0x53c28387af0866 0x20942cf865b029a) (w 0x84c2d0859b1092 0x178c4e4884a8eb3 0x23dc4e4c2af049e 0x2054167836f0dbe))) (q (q (w 0x28e410882130eb2 0xf0427184dd00b2 0x128c250837f0702 0x197c32d83870752) (w 0x21242cf8847018e 0x39c3f780cf0b36 0x28a4004811d0292 0x16844eb8c7d1316)) (q (w 0x16cc10982108eb3 0x53c3d7843302be 0xb3c31a88150a76 0xacc15782c71342) (w 0x17444c986c50eae 0x209432f865b1396 0x1fbc067859b1092 0x275c63e814901ce))))) (q (q (q (q (w 0x16842cf88470a26 0xc6c1bc88149473 0xabc17f82c7059e 0x17443b686cd0d0e) (w 0x8140e5880304b6 0x113c2898a390366 0x197c43284a51096 0x1fbc067859f108e)) (q (w 0x2408e814901ce 0x275c63e898b1452 0x27223acc7590b42 0x26844e887830d9a) (w 0x289c02c8b79109a 0x1d64258849f09c6 0x52406780e70fde 0x31c32f8009023a))) (q (q (w 0x166c424859f108e 0x275c4c58c7d1452 0x11942f147598b42 0x96c51cc84b1393) (w 0xa5c2f14c7f849e 0x213a640c4650bb2 0x1da430289551432 0x179424485cd097e)) (q (w 0x122c0644c838cb6 0x12a41cd8c830542 0x320e4eb80e5095e 0xc040e081d7131d) (w 0x17443b68687060a 0xa042898c83089e 0x5741418c811096 0xdd4118823506ee)))) (q (q (q (w 0x57c0b282110426 0x197c15782ad01a2 0x2c514859f108e 0x53c3d784330546) (w 0x31c63f8981102a 0x200c07b810f0f8e 0x1d640728149023e 0x20944c58c7d13ae)) (q (w 0x5962cd88490b42 0x12bc32a839b1205 0x17442e6844f0bca 0x9e42f142818a26) (w 0x29c2641c4651902 0x25543ae85b10822 0xcb42bc83010daa 0xd4a208c65f0cb6))) (q (q (w 0x195c0f383750c0a 0xe0c5cf89e90ca2 0x213c4e9890307ce 0x8441cd82130822) (w 0x21244128a1d095e 0x1f1c07b80030b36 0x144c4018c7f021e 0x47c1518c831096)) (q (w 0x28a43ac80e50292 0x31c4c589d718fa 0x10462d0859f108e 0x8c411a860502b9) (w 0x205442783790caa 0x268418d8321065a 0x1a1c0b28301058e 0x134c2e8876d0d9a))))))) (q (q (q (q (q (q (w 0x212c2898411089e 0x197c1518c7f1906 0x28a42cf8847018e 0x1f1c08f880301ee) (w 0x1d640728149021e 0x16844c58c7d13ae 0xddc4c0881482cb 0xb0c108824f058e)) (q (w 0x5943f7817d058a 0x1f1c08f880301ee 0x1d640728149021e 0x16844c58c7d13ae) (w 0x10461cd84be82cb 0x12bc25484890c52 0xb0c13f84650bb2 0x213a5cfc0e5058a))) (q (q (w 0x25942b882810af2 0x144c36a86d30eba 0x320c63f884b060a 0x56c0f08b9f0fde) (w 0x5940d9820b03a2 0x52407b811f1006 0x28a43ac800301ca 0x275c423884918fa)) (q (w 0x31c2cf859b1316 0x2d3a0b2c65f0b42 0x196c47d42818396 0x23d44c547598cbe) (w 0x8bc3ad8b8091f7 0x21344d089588eb7 0x1a643c149598cb6 0x23f616788fc9703)))) (q (q (q (w 0x271e28989c70565 0x1fba63ec9ad0605 0x12042564c85859e 0x28ba643c39f145a) (w 0x6f44014a2f8cbe 0x322e28885749913 0x19e2646c59d108d 0xda41818c1f0376)) (q (w 0x96412886e70d0e 0x196c29489e70e6e 0xc024f3c1690cbe 0x279c2888c7f12e2) (w 0xe8c642884702d2 0x1f7c32f84af070e 0x2c3f789d702ca 0x96c16287ee92e3))) (q (q (w 0xcec13e49e7849e 0xbfa63fc3150632 0x323e0fe89ad935a 0x1f7c648c65f037a) (w 0x1d0c42589cb02ca 0x9fa649c31b13ae 0x325616282c305c2 0xe1264bc42709c5)) (q (w 0x9fc1604c998732 0x61c0ac819f1937 0x293443c4c9d96e6 0x10ec433867f109e) (w 0x21a445e83850806 0x12bc256842b08c2 0x5943ef814101ee 0xdcc5f586548877))))) (q (q (q (q (w 0xb0c1638981102a 0x1a0c438852702be 0x50407b849d0baa 0xe1c127851b1092) (w 0x17e443e884c9303 0x12a42ec84b10bca 0x50459783851302 0xcb452749819092)) (q (w 0x10ec1ca898097d7 0x222428d85171092 0xc1436988750daa 0x1f7c0de865f049e) (w 0x2fac42780f702ca 0x93c18288870f12 0x3dc32f8c9d0d86 0x42c3e3883b00ae))) (q (q (w 0x1f7c0de851b1092 0x23d4004811b1006 0x20521cac1650282 0x1f7c4338221029e) (w 0x21c430e443b82ca 0x17942fc884d1342 0x213c4c0c65b0bb6 0x93c4dd884b0cfe)) (q (w 0x1ad446d8875060a 0x1fbc0b481fb0d66 0x197c0de8517072a 0x42c3e387df01ee) (w 0x594004811b1006 0xe5628d88490876 0x30ec275832d1389 0x58c4c749bb8cb6)))) (q (q (q (w 0x16641ca49c582d6 0x31e21cac59d108e 0x211c4f58beb8a2e 0x3dc3f781650fbe) (w 0x12bc1c381650d86 0x281c05d80bd0282 0x54a1cac39517b2 0x101c28049eb812e)) (q (w 0xc24503c6550ca6 0xb7443b4bd98bb6 0xc0c4b385ca993f 0x1fd63f387f51943) (w 0x2024651c5130b95 0x259c2e74ca58606 0x69c176837892cf 0x88c3d24185830a))) (q (q (w 0xc6c2f28ca0834f 0x328632f86570ca2 0x196c33f88c718c5 0x1f7c0de843b0cbe) (w 0x327c426467f82ca 0x11cc40a86550bf2 0x43c0a681390276 0x5943ef865f0cb6)) (q (w 0x22f45ee8ca08273 0x134c425842b0a26 0x4e4092846509ae 0x200c0de867f109e) (w 0x321c002800301ee 0x12b42588a2d089e 0x21240b287df073e 0x5042ce88470b32)))))) (q (q (q (q (q (w 0x310c32b4139872a 0x15dc21583e907fa 0x25542d985af085a 0x21f43c187810dce) (w 0x17942fc884d10e2 0x211c32f865b17b2 0x135e086811f0876 0x27406182c701e9)) (q (w 0x17940ff89910c5e 0x14ec2a0851f066a 0x15bc2b98a4f0c7e 0x1d743c485b10b5e) (w 0x12fc35d869912aa 0xdfc38f871b0e2a 0x196c1e883e9099a 0x13362bc84b10cbe))) (q (q (w 0x17942ed82730309 0x2414527863f0636 0x10b443c8a190eae 0x53c3d784cd0856) (w 0x255c2bc88d7102a 0x20ec3e384d7109e 0x4e408f810d08e6 0x145c42488470876)) (q (w 0x12c43ef85990b3a 0x321c51684ad089e 0xc002800b073e 0x196c07b8141072a) (w 0x6cc3a3413982ca 0x21ec47b81fb0566 0x26ec4268803147a 0x10ec32f85790ad2)))) (q (q (q (w 0x6160b287df02d2 0x33c073849f0fde 0x1f1c42781390292 0x21321cac9571076) (w 0x1f7c266c43b0ad2 0x10b421544d782ca 0x12845bc8a1907be 0x135c21d865b030a)) (q (w 0x4e406780e70fde 0x147e1e8842a830b 0x28f4538842d0942 0x196c2bc85131432) (w 0x1b244aa81848c7f 0x1c44c841858f8e 0x19fe32f81fb03fe 0x21ec4f887550c7d))) (q (q (w 0x10ec12e867f0d66 0x135c0b287df02d2 0x135e06780e70fde 0x2faa31fc5170bc5) (w 0x20540a787af09ae 0xb4c16582cf049e 0x5a40c282b10566 0x39c07280090fde)) (q (w 0x146c32f80cf01be 0x52441d81650fbe 0x213c09c8957072a 0xe5609c8148830b) (w 0x14ec2f28ae70b5d 0x138a26bc6350c62 0xcdc2c284d7093e 0xf8c16982cb0cfa))))) (q (q (q (q (w 0xe5406f80e50012 0x4e432d82c71342 0x1304287884f0876 0x141a1cac491081e) (w 0x138c479845f0812 0x28bc1f181b309be 0x28a406780e50012 0x103c0b483950292)) (q (w 0x10ec0b287df0272 0x20540a681850f8e 0x23dc36f836f030b 0x10ec32f865b0562) (w 0x4e445887ef02d2 0xe5606781650fbe 0x1fbc1ca82cf0309 0x4e40a481391162))) (q (q (w 0xe4e37a8392830b 0x88447e439580e2 0x4e445887ee8a1f 0x19fe4c985ce8b0b) (w 0x316237ac6c504b6 0x5a42b48513078a 0x1f7c21d884b1206 0x113c24f84a30856)) (q (w 0xf8c3a184df09c6 0x61409c81650cbe 0x7322b4c0cf0b0a 0x195c02d833f069a) (w 0x10ac4348403080a 0x1d1e2508b7907be 0xdfc1b985010ca9 0x5342fc86830c62)))) (q (q (q (w 0x1aec0fd48c79772 0x272c39b81b311af 0x212c289899b0a52 0x5a406781390cbe) (w 0x2ee459683870b0a 0x2efc34185e5030a 0x1d1c463851b0b4a 0x169409c8165099a)) (q (w 0x1ebc11181850a36 0x5a42878815029e 0x196c32f8585019e 0x240b287df0ad2) (w 0xab20c2c0df01ca 0x6140a4450f84b6 0xa5c32941398272 0x4e609c8c8c830b))) (q (q (w 0x1f7a2b4c2211591 0x1ac40fd458582ca 0x1d1e28989e28d63 0x2122463c23d1761) (w 0x4e609c88fd8b32 0x12b24cdc8bd1749 0x25c24ddc3c90782 0xc0412d884b08ca)) (q (w 0xc841b686df110e 0x23ec07b865f0cb6 0x43c3e3811f1006 0x22b24b8c2a31316) (w 0x20943d780750cbe 0x272e0b281390fbe 0x5944f1c1bd0fbd 0x262c08f8803145f))))))))) (q (q (q (q (q (q (q (q (w 0x28f40798304947b 0x16c40ee805d0336 0x1d5404f80a10b66 0x1ae443d88db0d1e) (w 0x1d421989cb0d66 0x25c440a814f0f5e 0x1f7c32f865b0876 0x23ec00580f702ca)) (q (w 0x1f1c412811f1006 0x4e44c58149021e 0x776641884a8337 0x211c28b81690826) (w 0x5943ef898b0b2e 0x1d415188251006 0x262c08f81650fbe 0xb3c4d84971904a))) (q (q (w 0x1ebc0a788150642 0x3dc32f865b12e2 0x43c3e3811f1006 0x66c42481bd1316) (w 0x47c40181650fbe 0x66e09c898b0292 0x14a42ba89f10e5d 0x104c2898419082e)) (q (w 0x57c50e84651096 0x104e0b287df1316 0x9ac57b8517173d 0x105e5b982c508ca) (w 0x1aec20cc07503fd 0x6f4209472f8f5e 0x1fbc20b8181108e 0x1f7c40188250336)))) (q (q (q (w 0x52408f88fb02ca 0x211a0cdc1391316 0x28a40cd44138b2e 0x21920cdc1391316) (w 0x187c1c284b10732 0x93c2ee85e5091a 0x196c42689a1055e 0x39c3f780cf0cbe)) (q (w 0x4e44c58a2709ba 0x18ca20bc19b0282 0xe1424685dd1186 0x2de4432852d0732) (w 0x1d143668875082e 0x144428b85750e96 0x289c26e80e71906 0x1f7c0de82f907a2))) (q (q (w 0x37c0a084e302ca 0x105e09c898b0336 0xbfc2bc832d0f95 0x1b143ae88db0ae6) (w 0x12344a182af0d92 0xe14279884f0b2e 0x262c32f8399188e 0x1f7c0de8141019e)) (q (w 0x1fbc425825b02ca 0x2de4252819b01ce 0x5a44e344f38272 0x12941c384f3108e) (w 0x5943ef865f16f2 0x1fbc425825b019e 0x213a279c19b01ce 0x187c4ac85e50ca6))))) (q (q (q (q (w 0x31841cc84a50962 0x15dc289831b108e 0x1de42b9857505fe 0x1b1447b875d11b6) (w 0x21344d082af0d92 0x105c425825b09e6 0x1f7c32f865b037a 0x39c3f780cf02ca)) (q (w 0x138c1e88a2709ba 0x4e44c5819b0282 0x21942998516882f 0xcfc28384870a0a) (w 0x4f413e89dd102a 0xc5412782950636 0x16420b88030632 0x262c27184dd144e))) (q (q (w 0x39c3f78141019e 0x66c06f80e50012 0x179c33f44178272 0x194c157884f0d8a) (w 0x15442c9884d1342 0x33c32f85390b2e 0x128c22780e70fde 0x119428c884b0336)) (q (w 0x262c20b845f070a 0x5a44b644f38272 0x18c42b248fb8cbe 0x14e4279859706fe) (w 0x60c28c88fb108e 0x56c14a8293052e 0x1f7c127827d02b2 0x39c3f780cf02ca)))) (q (q (q (w 0x127c22780df01ca 0x1194425819b0946 0x60e09c898b082e 0x205419f86d9109d) (w 0x23dc48286df06d6 0xc6c32f865b0d8a 0xd0c2aa815c89e7 0x1dec30e45559206)) (q (w 0x155442785e70db2 0xac40af85390a76 0x196c42689a109e6 0x139418d898b0cbe) (w 0xa641b982ee8aab 0x2e3a47bc63114b2 0x26e442349438c9a 0x21344d0855509e6))) (q (q (w 0x13940b287df0cbe 0x146426f894311ee 0xc6418980590392 0x1fbc0a080cf0306) (w 0x37c072800901ce 0x117c0cd84a3093e 0x262c20b84651096 0x179447b41838272)) (q (w 0x259415785cf1342 0x6f417f86d311a6 0x5943ef865f0636 0x1fbc425825b089e) (w 0xae62a882b889e7 0x15dc31e89e9109d 0x264c2b982ff0b9e 0x1b24362875d11b6)))))) (q (q (q (q (q (w 0x211c15c89a1055e 0xe1428c81bd11f6 0x197c26f83d107c2 0x50406781650fbe) (w 0x113c06f80e50012 0x96c22f84a3093e 0x119442581831006 0x39c3f7898b082e)) (q (w 0x16a15cc1390336 0x104a0f7c1e503de 0x5943ef859311f6 0x173c2f3884f09ea) (w 0x268415786c51326 0x96c227865f019e 0x39c3f781831006 0x7bc232884b109a))) (q (q (w 0x262c20b82b909a2 0x37c09c80e50012 0x13cc329819b0282 0x179c42785e5093e) (w 0xabc36289930b9e 0x113c32f80cf1342 0x1fbc0c1880304b6 0x212c426819b01ce)) (q (w 0x4e44c5841708ca 0x23ee19189dc8aab 0x25941578b1b0b9d 0xbfa4acc65f11a6) (w 0x102402d81b318ca 0x20540a6850706fe 0x23ee32f884f11f6 0x5a431a8551108d)))) (q (q (q (w 0x197c15782b3058e 0x1f2a4b6c1650fbe 0xbac40a8c6b0ad2 0x194c2ab81ef02ba) (w 0x17943188a590c5a 0x25b436289930b9e 0x1b4c47d84f91206 0x13442aa89590dc6)) (q (w 0x200c12d84f30572 0x119422f884b0306 0x196c20b844f093e 0x5943ef898b0cbe) (w 0x39c3f78141019e 0x66c06f80e50012 0xcb463141398272 0x28842e041838646))) (q (q (w 0x2124254884d0c56 0x113c2f382c309b6 0x57c1e885770af2 0x15c42e885cd0426) (w 0x25940fe82010aea 0x1b5436988e50eba 0x50c035865f05fe 0x6f44c58139028a)) (q (w 0x66e0c181650fbe 0x93c4f380210d85 0x4e40a281650336 0x26b20cdc8470a26) (w 0x66c3f789bd04b6 0x1ac32f81bd0306 0x211c0b287df0272 0x15d44b185d08337))))) (q (q (q (q (w 0x26f435989f11326 0x289c4d742b98a26 0x9f423389df18a6 0x6cc18c8315052a) (w 0x50c03587ef0572 0x212c0b287df0272 0x8c06644179316 0x572066c4af0952)) (q (w 0x54c19e8373150a 0x1b64509884d1092 0x14c26f84e5027a 0x50c32d800900fa) (w 0x213c0cd88030272 0x2052279c31b1316 0xb0c163837306d6 0xc6c5c784f30042))) (q (q (w 0xc6418a827104ce 0x117c0a1865f0cb6 0x66c40184171316 0x1e243b686e7109e) (w 0x33422785d10f2a 0x211c2898139028a 0xb9c42644f39096 0xdac36c8555902a)) (q (w 0x1b8e163865f0cb6 0x187c426862b0b81 0x139425886e30c7a 0x266c42484ad058e) (w 0x15e401182c309be 0x7940ef815f07a2 0x8042ba85710012 0x13cc0d98051039e)))) (q (q (q (w 0x1aec3ae87790f12 0x1db43b487950dce 0x197c32d84170ba2 0x5943ef814300d6) (w 0x5140668467089e 0x200c42385130272 0x262c427884b0336 0xc4c0288984882f)) (q (w 0x200c20b824f0632 0x50c0b2884b0336 0x334232884f0272 0x66e4c58139028a) (w 0x105e64e802116e5 0x2cea279c9ad0401 0x6f415c46e38962 0x200c20b87ef04b6))) (q (q (w 0x5943ef814300d6 0x11944258467108e 0x262c09c8145019a 0x23ee10f87ae8573) (w 0x2440a808106da 0x14c370831b067e 0x162426f8c490cae 0x50c32f865b09ea)) (q (w 0x25664c581650fbe 0x14426f89430629 0x18b4011800900a6 0xe145bc89bb095a) (w 0x1194233845f0286 0x262c09c8145019a 0x144c4ac49438572 0x211c0b289430b46))))))) (q (q (q (q (q (q (w 0x334232884b08ce 0x262c0cd8139028a 0x12fc25649438572 0x137c02980090046) (w 0x117c0a1837f09ea 0x4e40a280cd08ce 0x25664a1898b0336 0xf9c449c89309bd)) (q (w 0x4e40a180030102 0x25664ac898b0336 0x2403e80531125 0x334233814312b2) (w 0x66c09c81451316 0x73c36e88c49127 0xcfc18a831300a2 0x66c15c89431126))) (q (q (w 0x5140a18165019a 0x1440e9419b8272 0x224e2cb819a8573 0x31424a1c3151005) (w 0x256625784a90732 0x263a4b1c43311d1 0x18242e7828304be 0xb043f7496d8bca)) (q (w 0xdcc1a58c9304fe 0x2d24401896d0ca6 0x15242bb857d005a 0x1d542d985b10142) (w 0x1ae443d89930d1e 0x54c42681ff0d66 0x12b429c84bb02be 0x240c27c89bb0732)))) (q (q (q (w 0xe4035865f0cb6 0x5943ef822300a2 0x1f43d789631096 0x224c4248003000e) (w 0x138c22f844f09be 0x14c3a1819b0a32 0x4e40a2898b0286 0x6f418d89428733)) (q (w 0x1aec48281fd1426 0x213c50c87610eae 0x196c26f84e50732 0x262c0a1806b0cbe) (w 0x1f7c111805100a6 0x1f43d7896302ca 0x224c4248003000e 0x197c64743998272))) (q (q (w 0x60c4f38c908a93 0x84232884b00d6 0x2404087af0446 0x5140cd895908ce) (w 0x4e41cc898b0286 0x5943ef88931092 0x179c2aa82c28307 0xc6c2e7827d06da)) (q (w 0xc6418a824f052a 0x1aec3ca81fd0366 0x16bc3b087550dce 0x14642bc85390a76) (w 0x196c42781831006 0x212c227806b0cbe 0x88c011802108ca 0x119c00480810f5e))))) (q (q (q (q (w 0x50c0a2819b12b2 0x212409c83991316 0x60e0b287df1126 0x137c1ff8bf713d1) (w 0x14e44dd83851206 0x2d2c01180210a32 0x117c23380090306 0x66c1cc895908ca)) (q (w 0x4e40a281431316 0x66e4dd855e8307 0x5a412d8a2503fd 0x22d428987ef1006) (w 0x2fc111884b0d86 0x280c3d7884708d2 0x59432f85851092 0x1664048808900d6))) (q (q (w 0x10a4257844f0b3a 0xe6609c81450306 0x50c1cc8c170011 0x60c048808d028a) (w 0x2e40a441398272 0x17e42ec41838232 0x43c27c84de8733 0x1e560018c388aab)) (q (w 0x138c05f859d0f3d 0x224e5a283128f3f 0x2ae4238848309bd 0x25c0938152916b) (w 0x1a3434d807b020e 0xec05686730002 0x7ec18182ff001e 0x27d42138182820f)))) (q (q (q (w 0xb744268ad30caa 0x169432f865b06de 0x275c455884f0876 0x27e42b941838272) (w 0x6f40c186df12b6 0x13e42aa84dd07a2 0xc8c3e3884f021e 0x4e42c288ab0642)) (q (w 0x29c33c41838636 0x2740aa802f01ea 0x1c403681630af6 0x7f40fd85af0b66) (w 0x1e0435d869912aa 0x197c32d89d10f06 0x179443e40a78a7a 0x1ad40f488750ca6))) (q (q (w 0x57c0ce81fb0496 0x7bc2c946738b4a 0x138c36e868d8ca6 0x374471800907c6) (w 0xafc0a2814101c6 0xde43f786730586 0x12d405382c71342 0x16140b2865f0c1e)) (q (w 0x1f1c419843b0b4a 0x211c0a787af029a 0x4e44eb88ab0b3a 0x11c42fc868c814f) (w 0xf8c27184df0906 0x38c06e88e30012 0x19ce16181450282 0x194c16085f904fd)))))) (q (q (q (q (q (w 0x56c0f4800501c6 0x19cc0ce824b030e 0x16740a782e706f2 0x21d44c0884a8ce7) (w 0x21b435a824f04b6 0x1fbc0b480d903f6 0x6f4053884d0ce6 0x213c2ce8517108e)) (q (w 0x1f1c19683250652 0xc6c0c18815029a 0x22ac4eb81650cbe 0x20cc21d85a50b0a) (w 0x212a0c1c2f90272 0x93c12d83259252 0x211c0de84cd10da 0x16144eb859d0a2e))) (q (q (w 0x4e441980d90876 0x7ec47786408d1b 0x211c2ed81690bca 0x197c32d859d0a2e) (w 0x275c2bc843b0b0a 0x21b4646469b8272 0x23be09c89d710db 0x250e2c281bd0876)) (q (w 0x93c12d869b1095 0x60c2c281bd1286 0x213c09c883301b2 0x7f2346c7ef0d1a) (w 0x1304475865f020e 0xd942c281391156 0x233c36f888710f6 0x41e32d81830876)))) (q (q (q (w 0x41a34dc79f11d9 0x1a6a083c585037a 0x275c0b281430122 0x275c21381391156) (w 0x12d443e469b8272 0x17942fc884d0f3f 0x284c238884f0bb6 0x139424188470a2e)) (q (w 0xf8c26f84e30b3a 0x52407180dd0012 0x21d418180f70d36 0x1acc35a88db120a) (w 0x196c2a481fd049e 0x161445589d70cbe 0x60c09c88330876 0x3ba2a4ca2f0d1a))) (q (q (w 0x1a7434981350132 0x3c204cc6b30d6a 0x21c425a861b1702 0x57c15f82e7109a) (w 0x314142809903f6 0x10ec2c2865f0cb6 0x1a340c181391066 0x53c3d7814d0f8e)) (q (w 0x15245178107102a 0x7540534099849e 0xb9c45b815d109a 0xd52053c37305ca) (w 0x55c0ce83790c9a 0x26405382bf030e 0x93c52285db0bca 0x53434682f902ca))))) (q (q (q (q (w 0x145c5178107102a 0x139409c89d70b3a 0x73403488f28133 0x4e445588eb02ca) (w 0x21342f2879e80d3 0xd340f786730ca6 0x284c42788e300d2 0x1b4c44388750f12)) (q (w 0x120c238809905fe 0x137c271800909ca 0x33c0a080e301ba 0x22ac0b2865f0cb6) (w 0x60c17c88330b4a 0x20540a7814d0d1a 0x15240358a2f020e 0x4e44eb859d108e))) (q (q (w 0xb9c508884c80d3 0x7ec0af82c3058e 0x1b5436988e510ea 0x1a40a480f70606) (w 0x275c32f859d108e 0x4e4419843b0b0a 0x41c40a868d0306 0x1a62a4806b145e)) (q (w 0x7ec17f815f17cd 0x31c204cc6bb0d0e 0x29e16182bf01c6 0x3dc1608a1715b5) (w 0x236c17f8303049e 0x29c0af81fb0d66 0x60c21d85850cbe 0x1a41f18a2f0d1a)))) (q (q (q (w 0x4d609c89d71156 0x2744c780c501e9 0x16cc0b180ad0afa 0x7ec17f83030ae6) (w 0x1a64343895b12aa 0x1e0c3bc87810d76 0x213443884b513a2 0x211c09a82c705ce)) (q (w 0x1b403483d10b3a 0x1ebc517854900e2 0x20540a6814f0f8e 0x275c32f865b020e) (w 0x4e4419843b0b0a 0x1902034c68d0306 0x2fc160409d8ef6 0x29c50b8c110012))) (q (q (w 0x275c26f84dd07c6 0x22ac0348803023e 0xaec0a440f58272 0x7fc0d9806b0632) (w 0x11c2083c15f03f6 0xf8c55c81358906 0xafc05380dd04e6 0x167453e41838586)) (q (w 0x213a0f7c33f06f2 0x59432d81ef1426 0x1acc4828a1709ca 0x275c07a8183020e) (w 0x1a440188ab023e 0x197c2c2843b0272 0x21ec36f865b1882 0x275c07a8183020e)))))))) (q (q (q (q (q (q (q (w 0x1a440188ab023e 0x197c2c2843b0272 0xaec4748148820f 0x41c18d831304e2) (w 0x23ac07a8183142e 0x1a4401811f13ae 0x52207ac1391156 0x275c13882b71382)) (q (w 0x41e09c88ab023e 0x1ccc0c1c5170bb5 0x120c174859d08e2 0xf8c55c815d09be) (w 0x1ac0a481cf01ba 0x6cc0f088151346 0xc6418d83730532 0x196c07a81070626))) (q (q (w 0x16144eb81650cbe 0x1a4401811f0876 0x2d1a07ac1391156 0xbbc3ac8157049e) (w 0x41e1b98299102a 0xc5412781b311dd 0x33c3ca81070626 0x10ec2c281650292)) (q (w 0x22ac0348803023e 0x41e07a87ef0272 0xc4c0f7c0bf192d 0x22ac0348803023e) (w 0x23ac4eb809111d2 0x239c64642858272 0x1ebc1428373102a 0xb1c083806b0112)))) (q (q (q (w 0x1fbc09c858513ae 0x47c0f7410781ea 0x23a445580691006 0x4e447589d70122) (w 0x5940468285130e 0x1a4401811f13ae 0x73a0f7c1391156 0x52418c81e10f2a)) (q (w 0x12f426b4285823e 0x29540d885790aba 0x145c0ae884f099a 0x291c19f8375108e) (w 0x644ee88150b3a 0x9f43ca8c71004a 0x93c05b8307052a 0x59432d831b050a))) (q (q (w 0x1fbc21d858513ae 0x524067810701ea 0x1a4401811f03de 0x21b2083c1391156) (w 0xc4c18a824f0366 0x7bc0a480cf020e 0x200c08f80f50fde 0x22ac4eb843b00d2)) (q (w 0x1a642485850272 0x1a207ac169108d 0x1a609c89d70b32 0x41e1c28463188d) (w 0x5640ab819d1365 0xb0415f80e3030e 0x596244862e8273 0xd7c128832705fd))))) (q (q (q (q (w 0xa161e083aa83df 0x190221dc1f102b9 0xefc1d544cd8af2 0x17402f898e8757) (w 0x17e28985cc80bb 0x137a2a4c5f914f1 0xe3420f45858612 0x19ce21985b28cb7)) (q (w 0x1fa2346c6b70401 0x23fa34cc7d30fae 0x3d43f7469b82d2 0x1a7621987ae81eb) (w 0x2235bc3630fdd 0xccc3e347598236 0x1e0e50287de8ef7 0x16b23cfc1a50c5d))) (q (q (w 0x47c18a47d38cca 0xf0c1e286328faf 0x21b64fe86608c67 0x19e435748ab8646) (w 0x139457a41c38386 0x3dc2b984cb0aee 0x197c18883130366 0x7840e846af867e)) (q (w 0x8442cf818891c7 0x134c24184728313 0x286437d841c91cf 0x1822475c43307aa) (w 0x23b632b8653091a 0x19741ea8ad71425 0x265c30e48ef8cbe 0x197404e861c91e7)))) (q (q (q (w 0x197c32e88ea813b 0x15e429e809c91d7 0x176c56788b6813b 0x22c047800891ff) (w 0x8404981869287 0xc640f0831292b3 0x22a645487fa92c7 0x25b640b838d1021)) (q (w 0x2c0a4b8c2990621 0x120c2374981868e 0x261e5048608930b 0x73c203859b0b25) (w 0x262e46286550ca6 0x7942c9859b039d 0x262c1c1848d0cae 0x266e5ce8650932f))) (q (q (w 0x8424b8c29312e1 0x181a4d1c1a5033e 0x246c4014607930e 0x26b638a84ce930f) (w 0x5fc4d7c5a10751 0x12a41df80bb058a 0x39c00480bd095e 0x1f7c1b089869363)) (q (w 0x26e629b86c29367 0x12bc05d82c51362 0x26c60738009017a 0x26f6066817f0129) (w 0x176a4acca7512b1 0xd644c349c1818e 0x26bc0c349c7902a 0x302c45e84ad1182)))))) (q (q (q (q (q (w 0x26b43bc49af917a 0x213441d861f07aa 0x19744e085e5104a 0x11cc4d980f70cbe) (w 0x12c424e84810856 0xad408e8007058e 0x15c0cf89af089e 0x1b0a4d6c0e7009e)) (q (w 0x1c8a460c0e71182 0x1ebc438843307aa 0x15dc42488251076 0x16842cd815d03e2) (w 0x12b41c388c102fe 0x15432f865d135a 0xad40cf811d0092 0x53c1bb82e105ce))) (q (q (w 0x39c4d889c706e6 0x23062d0829a8093 0x12bc4dc80e702fe 0x12607382b50092) (w 0x54a3eac7d51151 0x8441bb815d0466 0xa4c4d988a99346 0x1540858049058a)) (q (w 0x12607389b1009e 0x33405f820f0589 0x26b64dd8562809f 0x24c073859f009d) (w 0x22c404580091162 0xd843ef40498092 0x1244d7c803009f 0x5f414982c48093)))) (q (q (q (w 0x8424d8c7d505ee 0x67c3ea808f03a2 0xc0ab82e5034a 0x12bc24484109367) (w 0x31c23285d90952 0xc0478149024a 0x5341b087df000a 0x26cc4d88c951006)) (q (w 0x1046024800501ce 0x124208817d135d 0xac25d8c3e8823 0x112c44d49af895a) (w 0x2f3c0e883eb03ca 0x8442cd80c70b42 0x2f3c1f5889a83a3 0x93422581e9018e))) (q (q (w 0x43c09b839b03a2 0xc0a989af0276 0x176209bc08f0292 0x4da0e8c4a90c52) (w 0x74423281250296 0x5242cd85a1018e 0x1f540be808f16e6 0x144d9841105ce)) (q (w 0x12607380490006 0x200c09bc35f0fdd 0x167c460424d8092 0x19f4395851486bf) (w 0x1cae1ea841a8823 0x268c0c4489b8866 0xa4c14c830e9183 0x268c0c4837705de))))) (q (q (q (q (w 0x50400481cb1363 0x250c12680e501ce 0x28740148c6e9367 0x271e0a787ae9373) (w 0x8cc0ae49cb9246 0xa4c18688a893a3 0x272c004817d058a 0x26cc0a4811b021a)) (q (w 0xc62454c24d1286 0x9c416289b38412 0x30606084a89397 0xdcc4ebc20d0629) (w 0x272c3d1835b0f4e 0x45c06f8149010e 0x522454c24d1152 0x28a24e5c0e5011e))) (q (q (w 0x272c004846712d6 0x5224b5c1cb023e 0x272c00480df041a 0x279e12681cb13bb) (w 0xb124fcc5790e45 0x27ac45449fd82fa 0xac1e58c3e93d7 0x1abc4ab4a03895a)) (q (w 0x1bf449689f10996 0x1abe32f83d50836 0x209435784331091 0x82c50183871076) (w 0x1abe04b859b0b42 0x132c272865512ad 0x22a2501c65f0e3a 0x24126896b0d5e)))) (q (q (q (w 0x50408b830d13d6 0x72c4f380f70286 0x4344ee46af849a 0x1abe12681cb0d5e) (w 0x46c04588b11361 0x4340a949b18006 0x22a404b80091396 0x277612686af1362)) (q (w 0x24047817d0421 0x16b428e841a93cf 0x1d243af870114e2 0x15e42638a030e36) (w 0x211c427895707aa 0x197c32e88490866 0x18a45ec88251076 0x113c24082f304fa))) (q (q (w 0xa462789710622 0x166c2d080c7143a 0x84407b811f0b3e 0x22a404789cb1346) (w 0xddc4f38373029a 0x1abc12689b113ba 0x23040a183148ebf 0xddc1b989e70ebe)) (q (w 0x93435789b113ba 0x1abc1b98c368ebf 0x2e22460c75f049a 0x25c4918005137a) (w 0x24c35789b11152 0x37c12681170292 0xc62049c8c10ebe 0x45c0498097817e))))))) (q (q (q (q (q (w 0x24e12686af0ebe 0x1f7c357c35d1029 0x22454c0930ebf 0x26c603e88c18102) (w 0x277602880230011 0xc340048a1d0589 0x12bc4ee88b10236 0x52c4de49dd81ce)) (q (w 0x3040a4819f12b2 0x1c08b82711712 0x30607389dd000a 0x5724acc97d02b9) (w 0x1adc3ef49bd85d6 0x24c45482e70d6f 0x279e011814893bb 0x5224f5c27d0625))) (q (q (w 0x31c45624a0398e2 0x279e07289e6940b 0xdfc1c184731565 0x197c57e84209413) (w 0x46c0e483149423 0x22a41b9824d0012 0x27ae4be89ea942f 0x1adc17282e102b9)) (q (w 0x285e4548093142e 0xc4c13882f5039d 0x285c08b8007062a 0xdcc4ee8093049a) (w 0x60428b4a179152 0x28861398a3f11fe 0x93c22784b11329 0x279c18980c1095a)))) (q (q (q (w 0xb1c32e811f0fae 0x1adc510884b0bce 0xdcc50b80e50126 0x213c4ee884d049a) (w 0x25942e749959152 0xb14264824f0e32 0x12b44f3802901ee 0x197c22784730902)) (q (w 0x25fa512c0e5000a 0x12c40f8861f0aee 0x19c5128a8f0182 0x2654504883b12ae) (w 0x28840ae884b0bce 0x213c35b82e505c2 0x934163865d109a 0xddc0a689dd0126))) (q (q (w 0xc4548373029e 0x30650b80e5000a 0x276c25f84870ca9 0x2a3c2578a3f077e) (w 0x79457a461f943a 0xdfc188850102ba 0x120423984bf04e6 0x1b7432a497f800a)) (q (w 0xa451f82c511ce 0x187c4bf84ad13ce 0x39400282e505c2 0x5344ee80930d6e) (w 0x30450b88a906e6 0x1b744c5461f849a 0x1f5c4f38313095e 0x394060861f023e))))) (w 0x9341b98a170006 0x60c9dd1152 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(23,693273021172001792512732831754),(36,968376186882678847),(39,11677458491),(46,15717511525130361974661126),(47,1666395641519857714),(52,95),(73,118209916559423),(75,950362337122140307),(76,8782738975626274227393163868626986),(78,309521584107541999744901939256),(83,101167352037514),(96,14429921343),(99,1859759),(102,8486470663288824971407),(121,17833685210871661313736710),(122,126456051392551),(131,9335146996416699236506),(137,846779545692643467),(154,1089992620221554834),(155,12214329403),(156,5111736730875826035725387250909340),(170,222104838832168),(178,1121523865128444088),(193,134156727926962),(194,1139540460714762419),(196,55012618834602977764950150),(205,9150666052579047956630),(211,6862837375892594237487),(225,17531121683048928624328710),(232,75264598406562216347639958),(238,68312389450507019835555954),(247,11585118260682304167978),(270,13577348635934796931113),(304,14757656497436332810258),(306,34456525915544702910005266),(320,73146911988719982226849931),(322,1049465171377447046),(333,8486470663288824971398),(348,102266259726479),(376,136352328261814),(378,136351858475181),(402,1139547610090455154),(431,968389380350853254),(446,216059672625224),(457,25995004526041467670028294),(458,1744495223417501312228328409800719),(460,1139547611231699154),(462,1040450275608486035),(467,977398780709625990),(469,1035947225669755014),(477,129661131472797063147208712),(504,199018182058061),(508,198465338834984),(520,4206317070397085155368),(521,1974374),(523,599232499111764944048062873743),(524,91276814245717717129936913),(540,132505379938511),(541,71333560143779537458888844),(542,1094493471136465043),(550,131955691233424),(614,14020102025498824941628),(619,5050854837021547851609516750110768),(633,153522700935622380045549748238),(641,138553297944732),(642,133605831188693),(647,93695994050526330485137446),(655,936862535235256395),(674,36573880323514957748928556),(675,37783396483989687744757812),(676,9335174031210079281335),(682,139102919409821),(692,96718788444595699803676719),(705,37783101318056363772248104),(706,8117553791813956362419),(710,8892375593004521857169),(740,517286693199637728055689100903967705489437),(771,9150688575525389566132),(793,1121530461661241528),(799,133606099534002),(813,100949106390486919353589774),(816,237503102304318),(823,213856219643910),(824,2941243),(825,111225898279992691517685777),(826,213308745809960),(827,213310893555784),(828,222652312666118),(829,1012735900909727103666564030482),(830,224853617901608),(831,1878064824006098994),(832,864792845495984296),(833,9187577558973267247304),(834,2810167),(835,3547451),(836,233653469265962),(837,3186959),(838,38689094494803009225408526),(839,3514641),(840,3547409),(841,3449113),(843,3514649),(844,105565331505215),(845,316943783365179566349508534286),(846,79172421165135),(847,3514653),(848,3547421),(849,220455571390504),(850,3187043),(851,3186983),(852,1139547611231617208),(853,17531343052985563827470346),(854,218258695880776),(855,12885418031),(856,11843088944889862635558),(859,12215238719),(861,3547439),(862,34456489031063754745643026),(863,1630356946144419851),(864,3350835),(865,8486326530506415587462),(867,995414279334830278),(870,3547447),(871,6973661989615506342030),(872,38689094494810157191938074),(876,114852675792889122835365948),(878,136355885244595),(881,118207567044679),(883,3547457),(884,222656742391880),(885,3099395317538511470598),(886,11806479192865622130736),(887,11585118260681767100442),(888,1544791853705740358),(889,224306009833544),(890,11474397294631538090039),(891,100949106390489118846615631),(893,3023183),(896,3481935),(897,3514703),(900,3383639),(902,3449175),(904,3514711),(906,3383643),(907,2842935),(910,3514715),(912,2842959),(913,2596428236361126785952045410631750),(914,837771247530205330),(915,9003105606939157643476),(917,12322848429636101726278),(918,3023207),(919,130871532991395295157149734),(920,3449191),(921,136355885326525),(928,2974017),(929,1094495120404332698),(931,1418697111453122602),(937,824256598411174023),(940,102814740267142),(941,38690238422637303699038225),(942,3481963),(943,12886327359),(945,3121523),(946,3039535),(947,3039595),(955,96718788228421268221132829),(957,85770296107069),(958,3088753),(959,190773858123838),(961,93698170950976262201860146),(962,38689094629935189987024958),(963,8486331036855090684078),(965,209465555796030),(966,95669055742107),(969,4722789856972907184176),(970,117659959222411),(971,38690238436163497690366014),(972,230906032537662),(973,233105055793214),(974,2596433186609757704566984049025086),(975,1121530463204548777),(976,864786795631353905),(1001,13577366650333306880080),(1002,105565599940671),(1003,120409141239978),(1018,329424239422056211502017984732948494368794),(1074,1094495120471548102),(1075,95667176218673),(1076,14832836817),(1077,3383655),(1078,38689094494810157191938090),(1079,2941231),(1080,136354877808745),(1081,986403780940742794),(1082,3449209),(1083,2596448044912875706036737603469359),(1084,136354006204625),(1085,3383599),(1086,13872496542763753201752),(1087,227057741840446),(1088,2596448042192239092483072089964566),(1089,38690090862203211029659704),(1090,316949223900487379383126261798),(1091,3383611),(1092,3481959),(1093,1914086473058533414),(1094,69519986937908557633470598),(1095,207266532540478),(1096,316949224343254281396377288766),(1097,9334894772295564476554),(1098,38689795678274732618809406),(1099,38689795660254835611516976),(1100,116562259992721),(1101,100949475325370592500695057),(1102,91277699689437103546294314),(1103,2596457948432341321754656370974734),(1104,1094478076094898346),(1105,96718788444595699803684911),(1106,235304079048766),(1107,8855139778499468304443),(1109,316950432457200961457880449066),(1110,11142112676136280776718),(1111,1094477525801844870),(1112,118209782169742),(1113,11437526296992653131814),(1114,599229175598864247485581377675),(1115,1135043461982617785),(1116,14020088512500382261301),(1117,13423141001),(1118,118211527385238),(1119,316949224232551299505336025136),(1120,80274080784522),(1121,837771247731761298),(1122,139104596893867),(1123,1085473625619234989),(1124,1139547611231568050),(1125,1121530463808848073),(1126,12655042961844489355320),(1127,11806492703664571375664),(1128,2744623),(1129,3449143),(1130,3121473),(1131,15975159617400802197542),(1132,2842939),(1133,3416379),(1134,16912490561),(1135,3121499),(1136,3099395317540793450536),(1137,103916332474506),(1138,3481903),(1139,1089992620019769490),(1140,80273946493006),(1141,309519165333412422422504808462),(1142,9335169527061367193780),(1143,309519165370359962562552365082),(1144,9597206574),(1145,316949224343263289145656016946),(1146,14698111110),(1147,1121530462130905270),(1148,4464634531777360674876),(1149,79169199677487),(1150,1695856),(1151,9298276039463032791218),(1152,2810191),(1153,139103053766856),(1154,3416445),(1155,9187573042176412975271),(1156,136352327213111),(1157,136352328237113),(1158,106114953126063),(1159,869297544769192109),(1160,1139516821147631770),(1161,842270997189091467),(1162,120409073827982),(1163,113809252540550),(1164,102814740201606),(1165,12550627462),(1166,96217603424395),(1167,102816082477195),(1168,12214345791),(1169,12886392895),(1170,1085473625686343855),(1171,2580791),(1172,1139547611231699122),(1173,3383631),(1174,3416411),(1175,232760536037201907819716591638),(1176,136352327803005),(1177,1139547611231748312),(1178,136352327802993),(1179,16644055165),(1180,16644964481),(1181,16644571265),(1182,176480206962750),(1183,1544791853705510950),(1184,257522661479598424338324570134),(1185,11745247375),(1186,990912328639307915),(1187,8929260079443331440723),(1188,1134992872366907451),(1189,4612109392530649776157),(1190,8486340029205837258813),(1191,8929206021953145167936),(1192,13208413754460270542886),(1193,869297544702107818),(1194,3481969),(1195,138553096110173),(1196,842274846687953050),(1197,3383659),(1198,316949224232533276310196650032),(1199,38690238422645001287090224),(1200,96718788228421268019732497),(1201,102816283992218),(1202,3449203),(1203,1418697662014308402),(1204,38689795678261537136836650),(1205,986406528444915883),(1206,8486466149785069477952),(1207,1035929631336022183),(1208,102816753819818),(1209,8486484158686758821927),(1210,986406530055766216),(1211,1116998273120764077),(1212,41376927422658410936198717563786805270),(1213,14429642890),(1214,102816753819802),(1216,76473487157030168680571050),(1217,153521491862228812826698629134),(1218,995415378779332754),(1219,10402971706),(1220,842270998531358858),(1221,1139544858761191562),(1222,134156726853683),(1223,1918659564040838266886),(1224,1918673076490464280582),(1225,3416435),(1227,1139527816330961034),(1228,11142112676136213594126),(1229,139104597278893),(1230,1616856045618741330),(1231,34760417784597621097512998),(1232,16643465271),(1233,833262149740863630),(1234,3121521),(1235,14020628948305098670140),(1236,284744949599716521441556217878),(1237,2973999),(1238,9150634525731381903510),(1239,5050852365374812762992500056113287),(1240,9799082127),(1241,6899884020519520125071),(1242,76171218835662161023672476),(1243,120960977617083),(1244,73148055835466941607329927),(1245,128107534688406),(1246,1121502422503882920),(1247,10335928343),(1248,134156727500975),(1249,13208332681418425950255),(1250,31131758528153741401669642),(1251,1581072),(1252,1094498968963571890),(1253,118209245298823),(1254,96718788480624496822640688),(1255,316949224232528776009641082936),(1256,810745251451175057),(1257,1139531116342493384),(1258,916185046192899940987576410210),(1259,846779546028163215),(1260,986406529451647123),(1261,1117027414004408500),(1263,990912328639144083),(1264,32643727526974062936317978),(1265,11677425707),(1266,139104060407989),(1267,118210855911559),(1268,9335169527061367455956),(1269,73146948904731627220058258),(1270,94904919870141509616984090),(1271,1630362443702558767),(1272,3416427),(1273,2974007),(1274,1103514963975757970),(1275,869298094457880745),(1276,2596457948433226909596929457995846),(1277,4280162598437968822346),(1278,824256600088952967),(1279,120409074057386),(1280,13892731023),(1281,806229005225246854),(1282,62266284428242797739458694),(1283,9335151499467107565724),(1285,1139544860908855483),(1286,1080959577744744497),(1287,1080943079768596527),(1288,227808473316528056540720521230),(1289,14020102025498623443004),(1290,136905573990505),(1292,13577380167729594105904),(1293,7084252354570109820987),(1294,118211594215559),(1295,121510599164104),(1297,936862535503896711),(1299,120410617782426),(1301,134704738697353),(1302,968389382498336903),(1304,864793387331870763),(1305,9298280542513911234761),(1306,1035933475129811008),(1307,13245041498890371907606),(1308,1017933926738837618),(1309,136904768684149),(1311,1094477526070509718),(1312,136905573728361),(1313,1094477526070542490),(1315,869297544030929050),(1316,1085497268139327537),(1317,139104060383445),(1318,1139547611231781084),(1320,9039899997201130422428),(1321,963886330949066886),(1323,1121530462063894697),(1324,136905573990569),(1325,118211594494102),(1326,1094498968359362743),(1327,828762948898046099),(1328,316950433453550339013697060920),(1329,38689094629935189986885658),(1330,316946806196318507278103183408),(1331,990912328639299788),(1332,11806479192865823457309),(1333,990912328303329419),(1334,138554371711148),(1335,120409141239986),(1336,1630371792168960074),(1337,134702725243050),(1339,287236849347507371761057022026),(1340,1099011914909311159),(1341,102815746965565),(1343,228707009282110),(1344,316949224232528778208664404024),(1345,113809789468811),(1347,574464631308591724591334948998),(1348,38689094494809606832078874),(1349,38689094494807957900247062),(1350,38690090763120169191923762),(1351,118761685926023),(1352,990912328303599755),(1353,8486475169637500305608),(1354,8486470663288825380953),(1355,109413756493959),(1356,1121523865061089449),(1357,623996742240588306150480822446),(1358,8486331036855090659496),(1359,13208413754460270772294),(1360,824256049930616982),(1361,869295345343209638),(1362,950360688727310483),(1363,1121529913046130869),(1364,38689094494810157191872538),(1365,1121530463808970968),(1366,75264598406563314047271062),(1367,1080992019110232231),(1368,14020628948305098539068),(1370,9298276039463033012434),(1371,891425031574052344718489616454),(1373,106115221553213),(1374,1049444828667314345),(1375,2332732148481149351820365128089614),(1376,1139531665762771132),(1377,1612380482799722594),(1378,62266099870727869073277062),(1379,827009236169686802115452338255),(1381,101167352135815),(1382,1121530462130938039),(1383,133605831123122),(1384,2332732148481149351820365128089626),(1386,103366643826845),(1388,316950432973840415854866948125),(1389,100615448510598),(1390,12282159242),(1391,4722789856972907151408),(1392,981904030141407383),(1393,133597307232307),(1394,95669055742095),(1396,309520072839564486373655674928),(1397,134156727500883),(1398,118761685704775),(1399,25390246441298028774383656),(1400,101167352135827),(1401,133603012305043),(1402,1139540462862344379),(1403,1040449725516931207),(1404,1508769654561849426),(1405,100949106390483070995275783),(1407,3121511),(1408,232760536037206414168659542038),(1409,8929070911221921120426),(1410,2109625644050017495252614865633359),(1411,136902151184556),(1412,198467486580808),(1413,198463056855046),(1414,1544798451580813394),(1415,8892303539259110441160),(1416,284758853833219725797341454415),(1417,120960977551547),(1418,1139544862251253964),(1419,9335174027361318961352),(1420,118761685434451),(1422,38690238337060664240463920),(1423,1035943925054292115),(1424,103366642786331),(1425,118211594076231),(1426,139103053611165),(1427,16644776141),(1428,200664362090536),(1429,114852675792889122835538012),(1430,8929206035155875692742),(1431,1139544311555875029),(1432,1139544311555596466),(1433,76473450488742895968469198),(1434,130305953980554),(1435,136354006204615),(1436,614091709735945522443162370195),(1438,1974499),(1439,134156728017106),(1440,1040450275608510665),(1441,133602609111139),(1444,1139516821147566234),(1445,1040450275608019079),(1446,1089975025887764626),(1447,8929066404872709161106),(1448,11437787504121840328726),(1449,15200693613227263066160),(1450,828762947153215635),(1451,846785747288966696202599587919),(1452,116011027513491),(1453,8929188018558074314926),(1454,103366958029716727928578070),(1455,6936818042713524256939),(1456,8929264583050610270409),(1457,9335169527061703000269),(1458,8117553794013985980554),(1459,73148129640483477639512268),(1460,1094477526137757862),(1461,1139514622124392616),(1462,972895730502123655),(1463,1121502422705299632),(1464,1139544862318362829),(1465,8929061901822569136274),(1466,8929264565456209068167),(1467,136905572950073),(1468,136903762043084),(1469,1040450275608289415),(1470,103916265373864),(1471,96718788498638895332155448),(1473,1139547610493149365),(1474,1139547609687875765),(1475,38689906390261073732845630),(1476,842273746773524627),(1477,968376736504135827),(1478,1121529912375042229),(1479,1135041812513849533),(1480,1139540462862180509),(1481,1121523315305275561),(1482,1121523865061040297),(1483,1094498968963268755),(1484,9335174031210750632136),(1485,8892393620597372199057),(1488,9335174031209609765079),(1489,626472924476854018960980017339),(1490,986403230916870298),(1491,1094478076094898330),(1492,1121529911972421813),(1493,1139544862318100653),(1494,76473745663681218024734920),(1495,76473745663681217957617864),(1496,869297544769175725),(1497,73450729886136926427529384),(1498,1080992019110232241),(1499,136904768422005),(1500,9335174029561080512725),(1501,9187564044322335940742),(1502,1121523865060548665),(1503,8929206035155875651785),(1504,139101174472872),(1505,995415378108162204),(1506,1842034374364004401),(1507,7464543302034975121872213387386988),(1508,36272091640008665385730100),(1509,121510599155912),(1510,1094493471136735379),(1511,1121529913046393045),(1512,1094495119531794579),(1513,851282596369686674),(1514,38690090808160015501213752),(1515,1089990971155439762),(1516,5132053817913626334644123978662043),(1517,3039575),(1519,131957301878956),(1520,103367400751576146292432918),(1521,8965964399367460831366),(1522,12802319643320634392602),(1523,101167352037427),(1524,1139547609419415733),(1526,9335174030110970355889),(1527,9335174031760506552529),(1528,1139544312226742453),(1529,2974031),(1530,7932964744540468871319),(1532,8117553800061904339148),(1533,1121523865061171369),(1534,1139544858761240749),(1535,774704907479539853),(1536,1135041812513890484),(1537,76171514204269013099806900),(1538,1121523863249158325),(1539,8929061902373466046630),(1540,199023081128034),(1542,104575551798932480008347677),(1543,116008611299462),(1544,116009685147786),(1545,972895730904776839),(1546,846779546028163211),(1548,1116992767508553782),(1549,114852675792881974466011165),(1550,1747432393037717551),(1551,1819489987075645487),(1552,120410617757883),(1553,102816485294234),(1554,986391685037899933),(1555,133605831155925),(1556,1139513521471725722),(1557,981904030141407378),(1558,1139544860908757171),(1559,120411087610010),(1560,1094478076094881962),(1561,1094478076094660755),(1562,1121529913046163637),(1563,103366643761299),(1565,11585118278274758598685),(1566,888879638002563292213115723846),(1570,7933036814230610911367),(1571,1139531116342476954),(1573,199027510231082),(1574,1103514961828012178),(1575,972895730300936330),(1578,255045269358192319330250965014),(1579,15975159617400802197518),(1581,1630441611157323850),(1582,941365585442832528),(1583,986406529988247702),(1587,9298023808193931870364),(1588,9298023808193931911324),(1590,6899906535768877908119),(1592,98416425255046),(1593,8966135548799832473746),(1594,101716705116304),(1595,14020102025498824507437),(1596,124258908258418),(1597,69521315270132641979064454),(1598,11179006164834193850394),(1599,73147133372170714242826386),(1600,1094498968963571893),(1602,12214345785),(1603,968391031765778567),(1604,12482633771),(1605,199026838945834),(1612,1040449725651321031),(1613,73146875104243433853862034),(1614,599232499111764944048062873734),(1617,1666395641519857746),(1618,503670080150627156714773464916318807736346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545692,get4 s2545692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c02126c27d0631 0x17e4329461f8cbe 0x25fe28987f09153 0x164a4cac20512e1) (w 0x277632a8653080e 0x2baa504c3430621 0x10cc4b44a178bca 0x204a4b4c65d07aa)) (q (w 0x1fe2510c7ed06b6 0x1772512c81f06b6 0x2772514cc33017a 0x20c1084a2f853a) (w 0x1402041c23702ea 0x123459284011206 0x28f61e48aae82eb 0x18d2522c62f0c62))) (q (q (w 0x182c2448381155e 0xdfc2254a4f948a 0xe0c22344498892 0x295629e85ae8897) (w 0x29d624a89010835 0xde253ec3491849 0x5d432b4a85867e 0x165c2b141758ca6)) (q (w 0xd0c3294ab38b82 0xbb45424ab98c0a 0x2b4e1218a849593 0xe1256bc3d50995) (w 0x26742914ae7888a 0x2cb400283a8933b 0x19944fc4aeb88e6 0x19942bc889493f3)))) (q (q (q (w 0x2bf65bc8c2a912b 0x18ac0d683c90ac9 0x18ae0de85708acb 0x2ec2580c8d103fd) (w 0x24dc4274b1b85ce 0x237646e8814926f 0x158259dc2e7057d 0x1e6a5a2c5990b3a)) (q (w 0x18d2445c5131116 0x12d44264b4785ce 0x2e7605f827e9703 0x20525cfc2970baa) (w 0x2e044194bdd86b2 0x226a5fbc2e717d7 0x1cd43d788250e06 0xb0c1c3815f0a4e))) (q (q (w 0x20cc29e8049095a 0x2e044238849109a 0x213a024c65f0962 0x226e424882511de) (w 0x57418d834d12ae 0x5cc103829706f2 0xb9c56682c30582 0x5340a781410092)) (q (w 0x166c2d080f70962 0xa5c15f40498b3e 0x4dc17c804891df 0x2fda024c83b17ba) (w 0x5f416180938126 0x4dc024814111ea 0x1d8c320404997ba 0x2fde10383788ec7))))) (q (q (q (q (w 0x302e25283c11525 0x12a404584670011 0x305e07388b11396 0x27e257fcaff0a49) (w 0x2094424838d0866 0x197c3d78847109e 0x7ac02d83d11066 0xa7c004815d069a)) (q (w 0x82c0a4837901ba 0x16842cd820f040e 0x53c0b9817f02fa 0x2fac5a3853b159a) (w 0x12c409b8049182e 0x17ec28349f997ba 0x9fc26e8a270bf2 0xafc06e8297173e))) (q (q (w 0x2b340a689f90586 0xbe40248c1717d6 0xb9c258813717ba 0x4dc2588c1717d6) (w 0x224fcc04917ba 0x12a4160808b017e 0x305e07388b11396 0x30960a4820f0585)) (q (w 0x1b3e1ba86cf06a9 0x17e4367890d06f1 0x30e615d829704fe 0x18fe2fd846f0c7d) (w 0x2fda61fc59b149d 0x18fc61f8bf7853e 0x53461c82bf02fe 0x309406e814505f2)))) (q (q (q (w 0x12460b8beb159a 0x2f744fc81370126 0xd340ae463f8962 0x1814103837913f3) (w 0x30e415f81730c7e 0xbe461280dd028a 0x305c5f58acd029a 0x4dc5ee80490126)) (q (w 0xd341bc40498962 0x81c15f40938462 0xd8402487de8c7f 0x2f845ed85d08093) (w 0x246c4584bdb88ae 0x12941e08634982f 0x9c44d98148984b 0x18d45f549b381ba))) (q (q (w 0x45c0a44c418962 0x46c0a44c438012 0x72c6384c439886 0x255a624c313062a) (w 0x2b82628c4e509ba 0x2f44734ae1893e 0x314e25a883291cf 0x28622c6c4430b19)) (q (w 0x198c36c4a198cca 0x284e3328a128db3 0x27f25f0c50917c1 0x142c37b49fd81d2) (w 0x2d5e2858b568def 0x2dd2612c4bb1849 0x142c3ce4b75800a 0x1d6e336875a8f3b)))))) (q (q (q (q (q (w 0x22422b4c35b0ad1 0x198c53048918cd2 0x2b462858ad094c3 0x2c72497c509125d) (w 0xd644554b1d86b2 0x29d62868a749157 0x2c1243bc35d10ed 0x199426b4b058a1a)) (q (w 0x2661b0809889af 0x28a25dfc4bb177d 0x19a45954a2984ee 0xa0600382809657) (w 0x1e122b4c66d0ad1 0x143455f47858a16 0x2c763338b1c957f 0x2c42455c6671155))) (q (q (w 0x19b443b4b118a1a 0x227e332889e90ef 0xde262cc1e50b25 0xbd45d84c61853a) (w 0x15c26a83e898c7 0x2b3c30685da98cb 0x31be0be8b7298d7 0x26fa471c8e30421)) (q (w 0x144c2924c8380d6 0x323e17a8378991b 0xde2648c59b0fbd 0x3242649c2e10696) (w 0xb841bc4c9586c2 0x327e1c68526992f 0x1f6252fc0dd14bd 0x2fc14d4ca18b36)))) (q (q (q (w 0x329e06082c10012 0x61a654c0bb04fd 0x12b2655c27f000a 0x7c1614cad8752) (w 0x32c60bf8a44995f 0x32a2659c1450585 0x32a60a482c1052e 0xb9c107c20f1965)) (q (w 0x32ce1b087df026e 0x167c0b989f9187d 0xb9c17c8c07009e 0x29d24fcc29f026e) (w 0x211c419838d0866 0xf4442487af104a 0x178c2278c1100b6 0x12407382bb0282))) (q (q (w 0x226c41d4c3f826e 0x226e07b88f512ae 0x5f40f58c3f0292 0x167c2d080c70416) (w 0x17e43ef86cf06aa 0xd8417c829f13f2 0x53c659831b026e 0x309c25e46cf829a)) (q (w 0xb0c0ac80e7180e 0x167c0638cb10ac2 0x1f7c4fcc62f0792 0xd8417c86cf159a) (w 0x32545b7813705ce 0x32c416146cf826e 0xd643678814987f 0xe3449f8b568d9f))))) (q (q (q (q (w 0x250632f8940927f 0x21f424a85c50a45 0x1bfc43a870d0e62 0x20cc219838d083e) (w 0x1ebc478884d1096 0x1241b0865f10e2 0x3254424436180d6 0x14f446684988b8b)) (q (w 0x233632f865d071a 0x106c2d685671501 0x1ebc4198433071a 0x1de43c0892b12aa) (w 0x197c32e853d0c46 0x20943678049109a 0x17142d0859f108e 0x2f7406082c7029e))) (q (q (w 0xde40a288e29503 0x4dc17c8a810586 0x159c54f4a8197ba 0x1c0444485ad0836) (w 0xe3424c870f12aa 0x209442688330866 0x12432f865d10e2 0x33c42387af0d9e)) (q (w 0x84402a81491162 0x17140a78a810116 0x16842cf8bdd026e 0x16b652f815c8acf) (w 0x297e42b853d10c5 0x2092442c65d1109 0x1ebc2198a818b42 0x2124659cbdd029e)))) (q (q (q (w 0x1c6534cb5992a 0x11443794cb781ba 0xeec425867b092a 0x3b457987030e22) (w 0x25041638735187a 0x20cc1c688850a4e 0x21344388847104a 0x4dc024865f0cba)) (q (w 0x57c3678cb7014a 0x4dc2b3817f02fa 0x11462d085c5196a 0x22c23988f51161) (w 0xa6c2568ca70902 0x19ee0bf817d01ce 0xea447a838108e5 0x39c14d867b1162))) (q (q (w 0x5f400488330116 0x168409b856702fe 0x23d40a4467b88a2 0x24fc4a0883b019e) (w 0x20944258361071a 0x19ec2488871108e 0x1b3c0bf815f0092 0x171409b856702fa)) (q (w 0xd865ee814f0b42 0x125430d847b0ced 0x1c443bc866f0776 0x30f406980d701da) (w 0x2504442873510d6 0x241c6803912a2 0x19744388847104a 0x240c53540398cbe))))))) (q (q (q (q (q (q (w 0x12401c40d3820e 0x11442e28cb502be 0x5f42d0817f0d9e 0x1b3c42681370ace) (w 0x226c049815c8073 0x22c413583790636 0x325406080e70582 0x5342b3817d02e6)) (q (w 0x4dc1b085a117ba 0x2401c88330116 0x4dc2b3817d08a2 0x1cc0504039809e) (w 0x35e1fc854a8143 0x18ba076c5350bb5 0x38c64d41078b7a 0x301c0ce8187000a))) (q (q (w 0x29c0be800886c3 0x13a228c5ad0777 0x10cc412454b9966 0xa5c16045678f5e) (w 0x9ac31f45ad8c5e 0x17f465882be8b8b 0xd4c32a463f84d6 0x12432e895c8cef)) (q (w 0x19ee2a580390426 0x4dc5ee82e11219 0x2d52367c04f0072 0x3740a4473581ba) (w 0x30e44fc8acc910b 0x169417c8207057e 0x53409b8149000e 0x2f74027808b023a)))) (q (q (q (w 0x20b244dc6cf0072 0x226c426493f8b42 0x8c4367813708a2 0xe40278bdd046a) (w 0x20ec5f0883288a3 0x14ec5c1489b9096 0x255430f85b312ae 0x20cc387810108ae)) (q (w 0x212c44d883b0f8e 0x152c10980490cba 0x18fc07380cf08a2 0x5740a681370b4a) (w 0xe402782350462 0x11464268bdd0d9e 0x32c430fc29702b9 0x114416182c1109a))) (q (q (w 0x1b3c5ee8231046a 0x16940278039026e 0x4dc10382c288a3 0xddc31fc04f0072) (w 0x1cd40a446cf8072 0x25761ea84ce9283 0x14f4162817f102d 0x69417b867b0526)) (q (w 0xd64367863f058e 0x183c0278039026e 0x2d74419435988a2 0x168432f8825108e) (w 0x16cc3aa87090b3e 0xe410980490cba 0x39c067854b009e 0x211a01cc13706b2))))) (q (q (q (q (w 0x14f402780498b3e 0x15d201cc4510072 0x42c0a9413787aa 0xd6606082c08217) (w 0x13c2cd80391091 0x13e24284a88073 0xc421e6c3cd0069 0x8f458d4451856a)) (q (w 0x18fe05a83128a97 0x254c32fc78d0625 0x27da33dc33b02b6 0x9cc47f46cf8486) (w 0x27de2c586568f1b 0x27e663581790a2d 0x181e2c586071755 0x15e42898aff0c81))) (q (q (w 0x10dc2c14a6b8cba 0x2ecc0ce8b688b07 0x19e03381f095ff 0xc42228c4510421) (w 0x99c0ae4b558366 0x2f761188bb096bb 0x216261cc4850c15 0x210a61ec85d0bce)) (q (w 0xde2421c7cf09d6 0x254e19d89530406 0xde236dc6a30db5 0x187264ac2ed046a) (w 0x31402e4c9b8a7a 0x4c609981310186 0x2a3a099c4650bb1 0x17940994ca788ca)))) (q (q (q (w 0x284c4d28a189967 0xc541a28b5c934b 0x4441874cb58632 0x32e605a8318996f) (w 0x9cc5b480250581 0x5dc5ae82c09977 0x56c5174cbd804a 0x23ce32e88f2945f)) (q (w 0x32fe36e88e70ca9 0x12a425783bf143d 0x3306269846e943f 0x27744768bdf0c11) (w 0x32be0108cae9987 0x33161e283c30c69 0x182a1cbc3970855 0x29aa663c27304ce))) (q (q (w 0x23b2535c5e70a7a 0x1732664ccc303d2 0xf442714ccb976e 0xb0c0bc8b5c999b) (w 0xc1c1bc4ccf8582 0x198c3c586d899a3 0x132450b86428db3 0x21fc38e87890f17)) (q (w 0x300c5a34a17914a 0x18d266ac55919a7 0x154c66bc62f1802 0x3644404cd985da) (w 0x18ba440c2d5096a 0x96c1574cdb85da 0x1d8e3b185cc99bb 0x26f63178cdb1379)))))) (q (q (q (q (q (w 0xb8c66dc2e902b9 0x182c2428a8e99bf 0xd0c189460b9802 0x15402c874299c3) (w 0x3396177863099c7 0xc12673cb590bb9 0x136407b844f12ce 0x30da4b3c03909be)) (q (w 0xb940ae4ce9838a 0x209c0b487ea99d7 0x57c2cb80a719db 0x314061898e99df) (w 0x804036809b025e 0x1b5436b88e50d3e 0x26e10b80390606 0xf9c2c483fb0b81))) (q (q (w 0x193431985c08187 0x208c26f864f1206 0x33bc04d80f70202 0xd3c3e0831b0f52) (w 0x2c06182ed031a 0x15642cd87d9037a 0xd341a5815d0486 0xe4a04dc33f0ffa)) (q (w 0xecc1f9849308f6 0x15c415985d10b9a 0x259429485250aea 0x1b4c444875d11a6) (w 0x96c28982ff0daa 0x209c28b89291056 0x5dc0bd87eb04f2 0x2c3fe803902be)))) (q (q (q (w 0x7ec07b8c7c8187 0xe404d8cef0292 0x6c401880170032 0x1f643fe81bd0186) (w 0x90c18d833f0b36 0x574004855905da 0x12f200bc34d0696 0x1d9c2e6409b81ce)) (q (w 0x96c061c5130c56 0x17343b281fa818b 0xde42de8bec825f 0x85e29d8bb682f7) (w 0x62a1c9cbc102f5 0xcc06f81b11952 0x110c04a8005097a 0x10e42cd8cc5070a))) (q (q (w 0x17e430185970b82 0x1c31786350c96 0x5ec2ac833f000a 0x18ba21cc3930486) (w 0xe44f046338bf2 0x20941ea883a8d3f 0x16c0a2829a8ecb 0x279c25747678006)) (q (w 0x11cc3b3800901ca 0xc14d4767974a 0x32924f0c473024a 0x1fd24f3c8db1326) (w 0x80420f81690a42 0x1fd64f386b30dfa 0x279e01c83630fcd 0x20143d280750fe9))))) (q (q (q (q (w 0x328c3da4bb793ce 0x1fd64f387f500ea 0x1fc4429825b12cd 0xc0c36989650fea) (w 0x279c26c844f176e 0x47400b80691912 0x5040a18ca913c2 0x12f4202876701ee)) (q (w 0x18d40e687df088e 0x166c2168cc518ba 0x192c30185970b82 0x166431785e50c9a) (w 0xd3c1a6833f0636 0x18cc21c824302f6 0x5e0a783930ab2 0x5a431589f30559))) (q (q (w 0xbac2c5815c82f7 0x5ea1c9c01705da 0x5ee12d83630a26 0x2c22202c33f0621) (w 0x65c2a683f308f6 0x15d42e885cd0766 0x5ec0fd85250a52 0x22244728513037a)) (q (w 0x1b144c986c90eba 0xd8c0b4825b055a 0x10e6583801682f7 0x2eaa3b3c33f0ca5) (w 0x53428047f58c4e 0x189c2e084010c06 0x8f400b834d0ca6 0x21ca4b3c3930872)))) (q (q (q (w 0x72418989eb017e 0x16644b387d7023e 0xd34454801705ce 0x19a4b3c3930872) (w 0x144c4bc406783a6 0x80403a882a83a7 0x74c40487b5037a 0x5a415886c911ca)) (q (w 0x214c37a8cdc83a7 0x113c3f781d3100a 0x74e0a484e3019e 0x1bd64f38047009a) (w 0x7c415c805903a5 0x165c4f381f30dea 0x1404033811d0b32 0x10040f9814f029a))) (q (q (w 0x18a4301823d0b82 0xb1c32985e50c4e 0xd34454801705ce 0x259c64883930872) (w 0x74e0de87e6802f 0x10e41a680170cad 0xe428740178726 0xe4e46986fe8573)) (q (w 0x10e60fe88d10839 0x2152287c8d70cc1 0x317a37ac7f702d2 0xf2443247b588ca) (w 0xf0c43247f78782 0xf8c60548d7877a 0x177429680b70012 0x12342828ca710ca)))))))) (q (q (q (q (q (q (q (w 0x1d0c3fb83851796 0x119426e8a270f6a 0xe4332879a92cf 0x1b4601c86d093c3) (w 0x22cc29285e51319 0x21d446987310c3a 0x279e1378b30931b 0xaca4f9c22106d9)) (q (w 0x181449d4b0984b2 0x1d43d74bb791ba 0x17cc360877497db 0x10ea131c28904c6) (w 0x2062023c051008e 0x92221dca0f0f42 0x19ac42d46c1834a 0x15e43154c5f8cda))) (q (q (w 0x2b7e1688ade98fb 0x328e19e81c91141 0x26ca652c2730bb9 0x329e05383bb0e6a) (w 0x25da677c0c7039d 0x10cc4af497782b6 0x2f942654cf18cca 0x223e447861c97cb)) (q (w 0xa342f98bc50ee9 0x33d62e18c0699e7 0x7ec0fe800f02e1 0x4e009816e82e3) (w 0x5c20b7cbeb1105 0xafa0b8c6750d4e 0x2a942f14cf796ba 0x1d742b84cf984ea)))) (q (q (q (w 0x33f601c887e99f7 0x278267fc54f0c5d 0x1492680c57919f6 0x3dc0a44d038a8a) (w 0x19ca683c0cf1a0b 0x2b3c2374d09845e 0x15ac2654d0b8bc6 0x24b43c54d0d8c8a)) (q (w 0xbac318478b920a 0x13945584d0f8bfa 0x344623d85f69563 0x5ba353c6a70ce9) (w 0xe44f6416f80d2 0x344e034866093db 0x1b7c68ac06910fd 0x17e432a4d1786d6))) (q (q (w 0x346e12d86d09a33 0x326a68ec6490c59 0x157431b4d1f8cd2 0x348e1108b1c9a43) (w 0x149429483b30a99 0x1c5e38b82ac9a4b 0x2d0e3158b430c81 0x21b601c81bd10d9)) (q (w 0x34442e84d27849e 0x154c4de4d118b9a 0x34a64818654937b 0x9e20dac1b503f5) (w 0x17fc32a4d2b817e 0x34be28c85389a5b 0xbfa573c44315cd 0x8fc0ae4d31837a))))) (q (q (q (q (w 0x1a458e4d33848a 0xbfc05686bc963b 0x293a35ec0390606 0x194a69aca45052e) (w 0x174269bc29d0532 0xf245da4d398a26 0x2c925dac6a90c66 0x1aa43198d190792)) (q (w 0x15841e486309a77 0x277269ecb830c0a 0x34fe0ad8605052a 0x17d26a0c26b1661) (w 0x11f630e862308fa 0x161a2facb290b0d 0x18144ee4b2987e6 0x225e29e88969a87))) (q (q (w 0x144c53f89f10ae9 0x19f439f8d249a8b 0xa5414c82be9a8f 0x27be1ea89ee9a93) (w 0x27326a5c173180d 0x72c08949cd843e 0x35360f1813e8227 0xc4c18c81e106ad)) (q (w 0x354633c8c1e9a9f 0x8a6166822906dd 0x1f0219cc6db0671 0xe344e146db8666) (w 0xe142ae86349aa7 0x2ec40ef8a469aab 0x35662468cc69aaf 0x12f26adc6651091)))) (q (q (q (w 0x18c431784870792 0x30661678c189abb 0x1c9a6afc2210f25 0xe344454d618bf2) (w 0x197c1884d6382d2 0x27de1a389f68cbf 0x87c3db82d10f45 0x2cd26b2c36d06d6)) (q (w 0x1d43d34b3580b2 0xccc42e4d67901e 0xb1c31a4d698f96 0x5a4580865a9ad7) (w 0x35b612786d09603 0xb0a6b7c179180d 0x7fc1b7815f058e 0x35ce2a786349ae3))) (q (q (w 0x35a26bacb5d1539 0x33826b4c36b1146 0xea26bbc15d16ba 0xedc5e44d798006) (w 0x19ac1108ade9793 0x357e3368d5e9af7 0x143a6beccc70c61 0x6040044d7f82be)) (q (w 0x5a464f4d818a2e 0x360e1c68528993f 0x195a6c2c26f0625 0x8fc3d44d8789f2) (w 0x362e03c898e9b13 0x17642ed80bf1185 0x41608286789b1b 0x267e1c68513133d)))))) (q (q (q (q (q (w 0x3552081c1030209 0x17f431741059772 0x138622784e09b1f 0x195a2e9c5d30c5d) (w 0x77c0ae4d918a02 0x36560b48c8c9b27 0xcfc661824302b9 0x36661a686069b2f)) (q (w 0x20144038c9b1015 0x56c1a589dc9937 0x367614f85da9b37 0x227a6cfc1bd100d) (w 0x20943d7856700ea 0x5640ad824a913f 0x13ce0de84f29b43 0x1ea20d3c1a7100d))) (q (q (w 0x2a126d1c8290446 0x8f41bc4da58352 0x36a66ae86549b4f 0xb8c5f44dab8c0a) (w 0xe5e1f483969b5b 0x6740d48b6919a5 0xc526d7c2e502b2 0x35246034db1821a)) (q (w 0x36d661387269b67 0x18cc35483c91689 0x309c2ae84bc9b6f 0x34626dcc6330d52) (w 0x36ee2fc8d5d1782 0xa6a6ccc15b1b31 0x36f616184af0052 0x36fe59d85350bc5)))) (q (q (q (w 0x21922e9c52b0ba5 0x12ba6e0cb470a5e 0x128429c45378a6e 0x4cc6e086250576) (w 0x174e2328dbf0ba6 0x299a6dfcc271569 0x370645b8383091a 0x178a6e1cb9f0c5d)) (q (w 0x27e45514dc5893e 0x14d428b49f982b2 0x28fc173878d1b8f 0x136a6e4c2730582) (w 0x6f44064dcb87a2 0x35be0ac8d6e9b9b 0x35d6173854b1ae9 0x373e54e88c716b9))) (q (q (w 0x334a33dc2670cf5 0x3746173867b0a62 0xe8c5a585650a71 0x9c415a81c90012) (w 0x33525a5c313062a 0x369a66ac2e502b2 0x22f40ba4da7869a 0xd342c5823d0b82)) (q (w 0x26b459e8d4102ba 0x2b4a4d6c597002e 0x174c5704ad385ca 0x14ac6dd82c30bb2) (w 0x18cc35485530a62 0x2cbc25f45d38bf2 0x12a425783bf0a66 0x2ff65fe89dc9ba7))))) (q (q (q (q (w 0x17e43548ae10bb1 0x12a459b84ae9bab 0x375e2fc8a44966f 0x21e41bf83e91445) (w 0xc1cf8c4f097e 0x376e16286c31bb3 0xafc54e819d06f1 0x276c02786089bbb)) (q (w 0x13c50f8654809f 0xb0c0ce8b5c8c13 0x35d26efca850582 0x12841d34de199aa) (w 0x6f46bf44a1804e 0x378e0f4824a9aff 0x1e244f8824f1685 0x2d0e43f8a7f10da))) (q (q (w 0x2dba6f2c54f168d 0x301a6f3cda1053e 0xa40c34de9949e 0x2a746558c069bd7) (w 0x216461e805e9957 0x214c2f384cc9bdb 0x572266c85110ae 0x5e4139890f0cf6)) (q (w 0x15e43cb485396d2 0x19ec29a8c6a8f2f 0x5726f7c27316d2 0x5d2651c0091946) (w 0x1cd45024df1998a 0x41a6f9c27f000e 0x7cc2d14107852e 0x334c6f3862e9beb)))) (q (q (q (w 0x240c080a69bcf 0x37e604885a29bef 0x33146fdc5950b81 0x156448384bd06fe) (w 0x35d42a58b3b15fe 0x31ac56780e705ce 0x165c33d8b3d1b92 0x165c6f04dfd84e6)) (q (w 0xff61fe8c649bc3 0xd620d7c1af0799 0x7cc21d435981ce 0xc0601c8300879b) (w 0xc12181c0390605 0xe417f43058072 0x10ee01c88ac85ff 0x28ba32dc50d0cb5))) (q (q (w 0x142c39548ad8532 0x28be3368d088e57 0x16b2632c0171b31 0x2dc31f45ad85c6) (w 0x33660ac8cd88c7f 0x2952451c66d1145 0xd744b04a558cd2 0x8a61ad822892c3)) (q (w 0x181a66ac01719a9 0x45c4d9460782b6 0x2f9601c8be49367 0x2732673c27719cd) (w 0xd8c34d49cd86ba 0x34261b18d7a8d37 0x2b7a544c0391511 0xe45544adf86b6))))))) (q (q (q (q (q (q (w 0x14362868d629553 0x1722669c2e719a5 0xe444f45c98072 0x337601c8cdc913f) (w 0x2b5a451c35d1145 0xe4698450b8a16 0x273633589cc95af 0x2f6a4a9c2e112a5)) (q (w 0x19ac56f45098a12 0x257e332895e95bf 0x2c02286c3630a19 0x14c45a4b0186c6) (w 0x112e1c0844a97b7 0x34c620384010b81 0x358e22f84df0a0e 0x2402c842b0b45))) (q (q (w 0x17ec25e83bf198a 0x32ec4838853148a 0xc4c19e831916d2 0x145c63543bf84e6) (w 0xc4c19d83bf1bde 0xb0457981450282 0x5046e443bf84e6 0x9cc1df83730626)) (q (w 0x33646e88cf6877f 0x216c6f6885090a7 0x120c1c18b64920f 0x305a5b2c87308e2) (w 0x39c0a1811f1372 0x2d2c6fc80089373 0xc4c572805104e2 0x2d2e45880e7062a)))) (q (q (q (w 0x16462c84e31b21 0x180c25e837f014e 0x6a4317863513ea 0x355c0ae8271033a) (w 0x53419f8b490626 0x57262cc017150a 0x36846644cf783ca 0x194c14b8a9c9af7)) (q (w 0x36660af82bc9b23 0x37461a58da1192d 0x45c1628dc71a15 0x9cc1898141023e) (w 0x145c6dc4ded867e 0x73a2e9c5d31b76 0x239c50f4dbb83be 0x19541bc84071696))) (q (q (w 0x13c6bd88ed0a32 0x2d2e19f8dd101ce 0x240c08dd90b45 0x1544cb811f022e) (w 0x9cc51f88a10626 0x53c073833f1696 0x37666758dde9697 0x37640ab89ad0c0d)) (q (w 0x36f26ecc33f0cf6 0x33ac5cec2c1173a 0xb042dc818499d7 0x33ac170834b192e) (w 0x6166ec859918ca 0x13b430d85470c81 0x1b6416d8875120a 0xcb4530879914fe))))) (q (q (q (q (w 0x29522a3c5e70072 0x186c3c089550af2 0x33ae4268871108e 0x241404f812d1655) (w 0x2ba43b087570d22 0x159c67880750b62 0x7cc43387af104a 0x1674096c5790bce)) (q (w 0x7cc43387c719d6 0x53c426884f0bce 0x5344198b811096 0xb7c2c146919092) (w 0x16bc2d985f10bde 0x2d0a2c1c61b0c46 0x17c601c832d0af2 0x212434883bf1006))) (q (q (w 0x213c0a687c703e6 0xf4445a87648d23 0x126438787010842 0x16644128075071a) (w 0x38c06e80091066 0x53c3d780cf0282 0x20ec3b28abe8eaf 0x2c3424a4ae9904a)) (q (w 0x2d0e0038bda9657 0x524595844f10e6 0x1d41c68ae9023e 0x144c4198599104a) (w 0x53c3d787571096 0x76417f4757908e 0x26d454e8545049e 0x13bc276861b0c82)))) (q (q (q (w 0x1e2416382db0d0e 0x298433086d90ef2 0x200c01c832d19fa 0x1f1c0f988470eae) (w 0x213c42585e7029a 0x20cc5c0884d0b2e 0x23fc09c41d98d22 0x21b41278597167a)) (q (w 0x7646fe8803065a 0x1f1c0f9884f0d22 0x35ec54241d9829a 0x29d22a2c14f067e) (w 0x20942b38765070e 0x14ec438859d0a72 0x20ec28c8457117e 0x33dc18887d7056a))) (q (q (w 0x15dc2a282c705ca 0x2e04426833f11da 0x21244338dd11096 0x15f40aa4545829e) (w 0xb6c16f85e90dd2 0x2f5430d8435086e 0x1e6443a85af0b66 0x209216dc79b12aa)) (q (w 0x21c421d80750b3a 0xe433086bb05b6 0x212443385451006 0x21340a787af03e6) (w 0x2a1221ac84b1702 0x2b4c0ae454585ca 0x17a619f86070cf6 0x10b4348c53b0b81)))))) (q (q (q (q (q (w 0x10ec32d85230426 0x20923abc075071a 0x15dc3ab88bf8b32 0x6f441985130ae2) (w 0x1e6439886610d76 0x1e6c3808a7f13e2 0x200c209884b0072 0x1ebc0f984350bd2)) (q (w 0x10d60ec8833029e 0x15f4329831b0d79 0x29545ea85e50aee 0x211c438889102c6) (w 0x10ec03a88250b3a 0x19843aa88e50d0e 0x6f4287887f0f36 0x7cc4338039109a))) (q (q (w 0x17940b747578f5e 0x113c16185d9058e 0x126424a815f019e 0x1e64472870d0402) (w 0x6f403a838d0f36 0x165c59e8825108e 0xe43ab88490b32 0x10d42e18ded1006)) (q (w 0x21344198b8103b2 0x5be151814f0f5e 0x33dc0f28d970a89 0x76619f88ed1692) (w 0x144c2b881f90a49 0x29c08d8d5683f3 0x211c173853110a6 0x21ac4ad887f03f2)))) (q (q (q (w 0x219c29d85af0eaa 0x37844248de70af2 0x7cc425884f05ce 0x4e42cb8848886b) (w 0x21b404c824f10ce 0xe419681bd0cc2 0x53c3e384351006 0x213c0b782e7029a)) (q (w 0x1004215443583e6 0x168c57a83fd0a02 0xb0c6fb81e90052 0x47c08b811b1bbe) (w 0x31640a08143130e 0x2ff430182f9029a 0x5c19f82e7150a 0x301c01c8d7e8a63))) (q (q (w 0x374417385311006 0x10d400b884910ce 0x10d60a781f302de 0x4e21dfcdfd077d) (w 0x21b4424824f0b2e 0xcb417381f30be2 0x534401884f0f8e 0x7cc0b78435077e)) (q (w 0x5bc17384350ba6 0x256c0fc887e8273 0x15e452a875510d6 0x7e6289850882df) (w 0x1b621dfc1010fa1 0x2134425884f12ae 0x14c619d815c886b 0x36bc0ae4545867a))))) (q (q (q (q (w 0x334a2e9c1e70676 0x20f22f8c1590352 0x1d5e24c8be1071a 0x1042429c59d113d) (w 0x15e463e821d1172 0x1046219865a843b 0x22e6629887117a9 0x26d63e481011079)) (q (w 0x84253ac2350fbd 0xb0c1838ad3828a 0x1f7c0b98c07057e 0x4e453a837902b2) (w 0x2f9c3b14a7585ca 0x179c2bc851302be 0x1df443e476394d6 0x5341aa477d94aa))) (q (q (w 0x29ae138800890fb 0x1df2595c0391005 0x212442385790bce 0x2fac109884f1096) (w 0xc423bec84d06f2 0x23cc401824f038a 0x298443885130072 0x212c42488470bce)) (q (w 0xb84163815d109e 0x29d43be884d17d6 0x1f7c2cf81390fbe 0x12d43ff477d8272) (w 0x600082608fff 0x21243e385471005 0x2fac2a2884f1096 0x1df453a814d109a)))) (q (q (q (w 0x2da2130c1391922 0x1e342a3cc6b12a6 0x1df613987df018e 0x1f7c2e2890d0fbd) (w 0x17161bb813904c2 0xe442688b91091 0xde4530c2c71006 0x9842e281390efa)) (q (w 0x4e43be8b2a8b8b 0x10dc374426184c2 0x2254113815507ea 0x1ebc2c182df1426) (w 0x1de43c48755029e 0xa3442785ef10fe 0xc6c29e88b91122 0x5343e542df97d6))) (q (q (w 0x211c16f884c886f 0x167c2e282611092 0x2a72130c1390fbe 0x9cc3c6859b13f2) (w 0x4e464842df8a2e 0x21c40b7426184c2 0x2124423884d109e 0x2b0c15f416f9096)) (q (w 0x171643388488b07 0x1f7c0b785ef829e 0x179c438888e82df 0x212c424884d109e) (w 0x145c33d8c6a8efb 0x88c3d8488f84e6 0x223c0b7489190a2 0x5f40458c16911f))))))))) (q (q (q (q (q (q (q (q (w 0x30413882c30776 0x5721acc0e706b2 0xb04161826702e6 0xb1c3be48b997ba) (w 0x9841ac80e71172 0x1cb42944a75911e 0x1e3413985468e5b 0x151e447851714ea)) (q (w 0x9a4073820716e5 0x9a62a3890d04c2 0x9a43c6c0e70581 0x2012134c26102de) (w 0xe440488070ec6 0x2fc59185268ec7 0x301c13f815f0576 0x14f43c6827f852a))) (q (q (w 0xc6c3b187990e62 0x11e40af8d028a4f 0x93c12a8b87057e 0x19042bf85810a26) (w 0x30f448388070db2 0x1cc4266852710b2 0x29fc3cc87891326 0x133618d876310fe)) (q (w 0x1e64398827f0b05 0x297c40685130072 0x9fe430885d10ae 0x14942a0853f11c1) (w 0xfc40dc8db302be 0x19142b885ed0bd6 0x1e24444875d0c82 0x33f44f085790a26)))) (q (q (q (w 0x217c42d88551016 0xde418d827f099a 0x9a613482610a8e 0x29540c780450d55) (w 0x2554292856f0ae2 0x1e04143886b12b6 0x75464d88f30ef2 0x14f42bc8513013a)) (q (w 0x201c402815d0bce 0x1df401c880d1012 0xb84172816f03e6 0x213413482c70a8e) (w 0x2762a38b2a808b 0x53418d89571425 0xc6c32085e50266 0x15e452a821306f2))) (q (q (w 0x1d543c4884f04c2 0x11428b809d10fe 0x200a04ec849108e 0x306c3e3416f8a8e) (w 0x4cc2bc814d12ae 0x1de43c4861d0bca 0x9840b7803910fe 0x27416380450a2e)) (q (w 0x5be423884f0a7a 0x4cc23285a11b81 0x93c4e4883e84d3 0x9fe196886d1876) (w 0x13ac0808d0d1551 0x9fc3f18269107e 0x1984343885d065a 0x29fc496887f0f12))))) (q (q (q (q (w 0x5bc40384370072 0x151c28b8261013a 0x32cc421409d808a 0x1f3c1968c1b0c82) (w 0x98443f8789029a 0x216c2bc880b0072 0x145c022809d10c6 0x36841b040458a8e)) (q (w 0x5be2308a92813b 0x4b2134c1591a95 0x1f1c425859d029e 0x212442787df008a) (w 0x10d2096c0450b3e 0x213c3e38803065a 0xa1e1728d6e84ff 0x19ec07480e11945))) (q (q (w 0x9cc2cf8dc913f2 0x21244298802886b 0x10d43ef814f0bde 0x213c1308045025a) (w 0x1160a680450b3e 0x200a096c6bb0875 0x2d041c24435913e 0x116022884c886f)) (q (w 0x112266c59d1059 0x1d9426345278b32 0x358c38e89571076 0x261c2e580530ed6) (w 0x113c5ac8009182e 0x36f465e82430346 0xbe446382c31b9e 0x151e423851301ce)))) (q (q (q (w 0x220c5c384b11631 0x149c2a382c70182 0x211c42585e70a26 0x213c13080e7008a) (w 0x113c6e54527829a 0x1bbc5c3857501ee 0x19843438513037a 0x139401c8a7f13e2)) (q (w 0x179c196827f0db2 0x211c42587c70072 0x1f7c0a68803109e 0x1142cb884d0a4e) (w 0x4044e4883a84ff 0x6f44368aa9049e 0x200c42787c7065a 0xb7c13087df0a2e))) (q (q (w 0x165c0a6827f008a 0x116022859b008a 0x1f7a130c2e504d1 0x32fc30442698272) (w 0x163c67b8405056e 0x23b466481571762 0xcfc33d81d91986 0x37b2134c04504d2)) (q (w 0x9a602282691696 0x240718dd91bd9 0xc4c2f18055163e 0x17a413988a10a2e) (w 0x9fe022833f04d2 0x76467b814308a1 0x2a1464b82e511da 0x50415e41d9867e)))))) (q (q (q (q (q (w 0x33245ae8ce112a6 0x7641bb8231046a 0x76613f8045067e 0x82c0e28aa302b9) (w 0x9cc45085171662 0xcfc13f859b03b2 0x53c04e41d9808a 0x2a7a04ec1d906ee)) (q (w 0x15ec1da84b7072a 0x144c21d85b30ce6 0x1ebc4388a55139e 0x21244258847109a) (w 0x1f7c0a785ef1006 0x1e6c35d873112aa 0xb1c06086610f32 0x1f7c09c849106f2))) (q (q (w 0x323204ec09d03b2 0x2124425884710e2 0x36cc3cc815f0e62 0x76404e83731656) (w 0x82e07382c2813b 0x11946ed85d5140d 0x2cbc073814d166e 0x1f7c09c85a30a2e)) (q (w 0x200a04ec045013a 0x4e407382c11a4e 0x27418d83730fbe 0x84c16d409d83b2) (w 0x1ebc1a58c9710e2 0x574424884b109a 0x24c0a78beb1656 0x2740ec8261008a)))) (q (q (q (w 0xc6c0d982fe84ff 0xde412782110d0e 0x5cc551808b0cc2 0x200c0ae83bb046a) (w 0x2bcc04981d91656 0x9fc04e85171a82 0x9fe0ec8a61008a 0xb6e10388ef13b9)) (q (w 0x24a16fc1d91655 0x211c0ae89cf058e 0xd2c16d8c92872b 0x21341ca82e102b6) (w 0x2740ec826105be 0x82a16dc849008a 0x21341ca82e502e6 0xb6c59585171a82))) (q (q (w 0x1140ec827f013a 0x2bb4291420b9092 0xe428987990e62 0x200c42388711096) (w 0x76413f820b0962 0xe1c395883a85b7 0x12a4256856708ca 0x1c0c41280e7029e)) (q (w 0x12c44018039114a 0x9fc0ec82db0b42 0x276424820b013a 0x349a105c1010a15) (w 0xb9436782c10636 0x200c0738185135a 0x1f7c04e80450272 0x11604e859b03b2))))) (q (q (q (q (w 0x17bc3d780750875 0x209433086bb029e 0x1f7c40180390b3a 0x1142cf804504d2) (w 0xc42022c0450b2e 0x57204ec2bf0406 0x9d459c4139838a 0x21da0c2c469179a)) (q (w 0x47426f41d985ba 0x26cc15e420387c6 0x28fa134c27101ba 0x168a13fc273111a) (w 0x38436142db87c6 0x2fc5b942df84e2 0x193426f4395858a 0x145c02c8a791a16))) (q (q (w 0x35da1dac3130632 0x54a25bc315068e 0x9cc1da4527810e 0x151e03e8148876b) (w 0x12de25b81c91aed 0x54a1dac0070769 0x52403e80511852 0x15fe53583128af7)) (q (w 0x17722c1c6b106d9 0x13e426e446188c2 0x204c4ae880e8bd3 0x17be04588b08bd7) (w 0x1caa304c275172d 0x123c09f461d8e42 0xd7449e8960891f 0xe042408cac8ce7)))) (q (q (q (w 0x115c69c46ab88e6 0x149e29381488d63 0xa6a36cc599101d 0x2c7c2f146ab8d56) (w 0x1c45a472184ea 0x1d8e3eb857f00b2 0x54a2bfcc150afd 0x2fc552477d827a)) (q (w 0x1e3614b8c2c8f03 0x12a23f1c96d101d 0x2f42f1480981ce 0x144c09b48438176) (w 0x217e1638d9890a7 0x1d8c3eb80511161 0x21ae12a89c490c3 0xde233bc99b0ced))) (q (q (w 0x145b9488d8612 0x321c2398a2c911f 0x474541489f800a 0x23860e58318918f) (w 0x1182479cc250709 0x11a42f144618bfe 0x268c17b490784ea 0x25761388892927b)) (q (w 0x48c45a496d8242 0xf8426c48b5800e 0x26ce0de8302935b 0x137c23380530011) (w 0x23d414d814913f3 0x38463d4a5581ce 0x1d2c343830294c3 0x277e23389de94eb))))))) (q (q (q (q (q (q (w 0x16ba4d6c9ad14cd 0x46c4894aa38442 0x22d2489cc1704e6 0x6ac1774aa587c6) (w 0x2b0e31a862d053a 0x22ca576c96b0631 0x37c21e4b1984a6 0x2c8e3ca8148887b)) (q (w 0x176a432cc9910c9 0x1a063188a590d02 0x177a59cc253131d 0x12b25a0c483091a) (w 0x2cc065452f8a5e 0x2d2e04881488197 0x142c4224b9781ca 0xefc4224bb1905e))) (q (q (w 0x2f363bf850a877f 0x2f56011801f0959 0x198e331866510b5 0x22c42568bd50751) (w 0xe45bf43a981ce 0x2f9e0a587ae96ff 0x2f923bfc0690efd 0xf540348101065a)) (q (w 0x142c17e8a12982b 0x1d7438e87890ae6 0xe44f088a510fe 0xf5403485790cca) (w 0x21fe03a843885fb 0x285a60bc0e518e1 0x285e03480391ada 0x13fa60ac1bd1829)))) (q (q (q (w 0x131a60dc37f0702 0x6f456b857515c6 0x256c38a888707aa 0x5a4346488780d2) (w 0x2f34412468d80d2 0x156454c4ae380d2 0xbf617e8818979b 0x1914614c5791091)) (q (w 0xcb40808a16985b 0x30ee0a68502942f 0x9e261ec3231029 0x221c3c44c5988d2) (w 0x167c3ef4c7b9426 0x326e05b87249933 0x142a651c13b0751 0x33f246fca1311be))) (q (q (w 0x14b42ec4cad80d2 0xbac62c4cb38c5a 0x2b3431885d90bb6 0x332665984a498b3) (w 0x1a453f89051859 0x30f463d8848985b 0x165c412883b1932 0x236456b4c3d89ca)) (q (w 0x176c227824f098e 0x1e2432185e50bb2 0x205419183d5110e 0x166c3ef88dd00d2) (w 0x30b2443c517104a 0xbf401c84e50646 0x30f441288dd110e 0xbf661d883b09ca))))) (q (q (q (q (w 0x213a443c3d514e1 0x39c63942fd85fa 0x2062616c43d0952 0x12b249ac93518be) (w 0xea407381251af2 0xea62728784824b 0x30ee412893b1076 0x82c3e34c3d889e)) (q (w 0x1a401c8a7f125a 0x2f9262fc93b0417 0x1d940de81010642 0x209263dc0690f8e) (w 0x1f1a62fc83b18be 0x139462f4ce18202 0x113c49d83a898bf 0x209427e84fb086e))) (q (q (w 0xbf462f883b0072 0x113c01c8c3a8753 0xbe41d48517185a 0x10de1bf8bc28753) (w 0x14ba5b6c0e916d9 0xa64177452f81ce 0x14bc4618461140e 0x17e452c862d0d52)) (q (w 0x230c2ed452f887a 0x10f42978517024a 0xbe421b86a90bf2 0x1c9221ec2fd0752) (w 0x145c60585db08d2 0x10f459285511376 0x17e431686a905f2 0x9e21d4c2fd0752)))) (q (q (q (w 0x2cbc503834b024a 0x145c2ec84690bb6 0xbf41d482f90b2e 0x82c4124125886e) (w 0x14cc616420b9272 0x82c41d4279894a 0xea2092c12509ca 0x496092820b829a)) (q (w 0x10f65598abd0b81 0x10f4121823d02b9 0x192421b8175087b 0xbf409286010e66) (w 0x9e454941258752 0x20943c2883a84f3 0x24e413c852f889e 0x49417c803909ca))) (q (q (w 0x1702092c20b086e 0x185c017420b847a 0x1b1c1c2402f8c32 0x145c20385510a5a) (w 0x296462c8bc11152 0xea409285f90c5a 0x2052092c2fd05f2 0x10dc25f427998f6)) (q (w 0x322a1d4c125090e 0x17943ef85d9037a 0x220c4f8859b089e 0x209401c8a7f0f0a) (w 0x205416e80690eca 0x49425884e5109a 0x2062296c83b1276 0x2a2c3f74619914e)))))) (q (q (q (q (q (w 0x177406780e7049e 0x220c22785e5143e 0x209401c84e50f0a 0x205442682dd00d2) (w 0x14b449a81250962 0x20ec17e83a909fa 0x1b1e60c836e8a5b 0xea2105c58b0415)) (q (w 0x24a21d4c52d029a 0x1f7c180824f018e 0x2f9438f81bd0d0e 0x1f1c3b281010a16) (w 0xc6c2728069104a 0xbf42fc8487140e 0x2c9441d81250752 0x4941d484bb05fa))) (q (q (w 0x218c335881e824b 0x1f543c242fd9262 0x29e41398a9a8603 0x14b636d882e8753) (w 0x35d236dc35d13e5 0x2238fcb470ab2 0x235436d47259226 0x1ec40b487a28fab)) (q (w 0x23560898be2914f 0x28fa498c8af1311 0x2249ac18101d2 0x2e9c02a81118222) (w 0xc043fe49f39142 0xea434c8c3c8603 0x2ad4227859b0602 0x141409284e505fa)))) (q (q (q (w 0x200a17ec5970a2e 0x23743c24301824a 0x321433987ae8753 0x18942e08d3300d2) (w 0xea42278a930bb2 0x205446e8517186a 0x139434c87df104a 0x101c2008c1b0b36)) (q (w 0x165c28b850509fe 0x2ab21d4c2fd0602 0xea4651827301ce 0x145c17e83011836) (w 0x1e0a17ec5030b2e 0x178c4698c85049e 0x1fbc3c2844f0f32 0x1a428b8815108e))) (q (q (w 0x53417e883a8753 0x44446a42fd8a06 0x30a442741118226 0x337c0bc82be8227) (w 0x1f5450944ff84e6 0x235649a89f28fab 0x1ebc1ea856710fd 0x6cc43fc0691092)) (q (w 0x4340a58315079a 0x1a6440188250fbe 0x167c09e880311aa 0x20ec17e8503024a) (w 0x21fa46ac503029a 0x272a43fc84910ce 0x4f408849f3821a 0x494281880313e6))))) (q (q (q (q (w 0x49617e88d50b46 0x2a4a17ec1cb0011 0x263246ac483090e 0x5a43f9498d85a2) (w 0x356c4274a9b90a2 0x2ea452c8ce4955b 0x1e6255ac483091a 0x33c5a84abd80d2)) (q (w 0x198450f85e30d9a 0x1a42728785089e 0x2d460348ade8cc3 0x1a45e1cd091091) (w 0x165c40a884d1932 0x1a444c64be38fde 0x33b456f87990426 0x203c41687eb104e))) (q (q (w 0xea23ccc0691276 0x1e6441d893b09ca 0x1004203859b0fbe 0x49428b8b2f0a02) (w 0x2a544e743a997c6 0x242c4248785089e 0x1a449d884d108e 0xea441284371076)) (q (w 0xea649184e517c6 0x165c0348bc31099 0x1e663f7859f0fbe 0x24ec48486611075) (w 0xea427e88250a2e 0x20543f78799024a 0x1a644f981108cc3 0x4941d483490cc2)))) (q (q (q (w 0x14bc54941118602 0x166c46a8939097e 0x2d221d4c4e50b3e 0x53c0a0887f0366) (w 0x20ec3c2844f1ba6 0x165c49c87df09ca 0x27745fe8c628a5f 0x14bc4124661867e)) (q (w 0xea409283010222 0x1004203843c8a5f 0x23542d189e70a02 0x10f6092833f0a2e) (w 0xc0408883a90a5e 0x1a453143a9886e 0x4440a683a88a5f 0x10141028a848753))) (q (q (w 0x12fc54985d50182 0x31c3308b2f086e 0xc041d4859f0b36 0xea435b81250222) (w 0x2ed2088c111029a 0x2b8429343a9834a 0x2cbc2ec8bd90d06 0xc042cd859f0a2e)) (q (w 0x49408884370bf2 0x2404081528d33 0x1a0457081490af6 0x2cf446a85d917b2) (w 0xc0421b85f90b2e 0x2ad23ccc1250222 0x26c4051487f890e 0x57431986c10356)))))))) (q (q (q (q (q (q (q (w 0x15ec46046c18a56 0x17645ec8ae10292 0xd0c0a988f70d82 0x168c2fc8a07068e) (w 0x17e434c8ce70f32 0x21fc28084090802 0x102609281110602 0x281c34184831991)) (q (w 0x1d9c2038b79086e 0xc042048017067e 0x102609281110bf2 0x18b42a885170d01) (w 0x2c9427e85f916f2 0x33dc09d8b488af7 0x34ec52b857b05d6 0x13ec1a48ba3164a))) (q (q (w 0x4442fc840909fa 0x32ea088c1250602 0x15400481cf12ee 0x29e43998ba71142) (w 0x10262cd8b3d120e 0x15ee5d380551141 0x44418089350e49 0x1ccc2bd80088d33)) (q (w 0x145c2d18a7913fa 0xc0420482730d32 0x61608881850222 0x165c2cd84370879) (w 0x44418080451272 0xc4c09d8069030a 0xc0419f811104e6 0x5720c2c125030a)))) (q (q (q (w 0x15ec1a1834709fe 0x329423489350012 0x2b8416044098bf2 0x15242048516887b) (w 0x49408881850602 0x49603484948223 0x13220c2c0690995 0x1a4263430180d2)) (q (w 0x125603484988813 0x125a24cc0690935 0x1a4267449780d2 0x1076034841c8937) (w 0x106a20fc069083d 0x1a4210441b80d2 0x131e034894a8843 0x2a32264c0691515))) (q (q (w 0x1a439144cb80d2 0x13fe0348882899f 0x229234cc06914fd 0x1a43cd46c180d2) (w 0x1c960348a768e47 0x17223b3c0691511 0x1a456c45c980d2 0x1e6e0348afa8f33)) (q (w 0x22aa43fc069158d 0x1a4606488380d2 0x225603488949143 0x2e1a445c0691115) (w 0x1a421c48a580d2 0x1b4603486d08873 0x33c2455c06917c9 0x1a44f048c180d2))))) (q (q (q (q (w 0x241e0348d0091ef 0x257a436c06910d9 0x1a4691493580d2 0x1e4e03487929297) (w 0x35123c5c0690f15 0x1a4287495f80d2 0x1a6e034869a8a1f 0x2aa24d8c0691601)) (q (w 0x1a468449e180d2 0x298e0348d5e94af 0x273a53bc0691a35 0x1a43cb49cf80d2) (w 0x1d5e03487568f2f 0x19ca022c0690089 0x1a42f5467380d2 0x1a603488968bd7))) (q (q (w 0x300c44bc55917f5 0x5c0ac855905da 0x2a26388849494ff 0xaa378c6f10249) (w 0x9ac0ae4037806e 0x10f621e85de9517 0x1c9e39385fd02b9 0x232e2fc88cb1759)) (q (w 0x22aa546c5fb14b1 0x18ec31548ab8202 0x1acc46d89f105fe 0x18ee28981bd0876) (w 0x228618188d91141 0x236641e865b1061 0x2a1419f82eb1605 0x2a541758138952b)))) (q (q (q (w 0x158209cca851592 0xa741774aa98b3e 0xb8c477863085df 0x174e19f85d2956b) (w 0x154c5c983a70a71 0x14e60748c12874f 0x72c0918c6d0421 0x2b262728a12958f)) (q (w 0x32da56cc9bb0ac1 0x45465a4adf84e2 0xb8c4778cfe822b 0x2b860c881fa91df) (w 0x2bee0028b1f0535 0x5c2580c19901ad 0x1aec6b8417195c2 0x241434c4ae18dce))) (q (q (w 0x298e1ae8a62970f 0x1b0a3b3c1bd0ecd 0x32ec4dc47538ea6 0x2e8e1388cb89727) (w 0x29aa564c31b1591 0x2f0e16182c102fa 0x84256fc34515bd 0x4f426f4bd998d2)) (q (w 0x145c1da8d0b06ae 0x10721dacba704e6 0x2f8e50c86fb8df6 0x15c25f2c2e90581) (w 0x2d5a5fdc41117e6 0xe9a480c65b1202 0xff42154b5782f2 0x45c5c982c29807)))))) (q (q (q (q (q (w 0x55c0c44b9381ca 0x1aa20c4cc6718d2 0x14ba606cdd51742 0x110c58b452f88ae) (w 0x30245814c13888a 0x3066216841a9813 0x125a60dc4570935 0x144c5824c2d8e1a)) (q (w 0x30ee0ff87de960b 0x30f6424866d1029 0x211c425817b0fdd 0x317e2cc8c3c98b3) (w 0x237455c8b6b0ca5 0xc8408088a098c7 0x228642587c708ae 0x1efa633c55918c5))) (q (q (w 0x2c0a450c8a11156 0x144c4254c6992e2 0x200c0de88470ae2 0x322e1a3831498f7) (w 0x3162651c5571a39 0x1c742854ca599be 0x2de427e8278996b 0x20ec49d8c5f11ba)) (q (w 0x317c412427989ca 0x3c22c8b0a996f 0x7ec0928ab700ee 0x1aec38687310876) (w 0x6f463d874b0e8a 0x169449d860f0cba 0x212c28982f9187a 0x2c2e65b8847071a)))) (q (q (q (w 0x2c4442585f91b69 0x24ec25888dd1076 0x22d2588c833196e 0x32e60e78c7b80b2) (w 0x33262fc864916cd 0x2fc0ae82e91185 0x237449485d90526 0xb1c6528cdf9276)) (q (w 0x169449d860f0c5e 0x166c3ef8b3d0b2e 0x262a652c803187a 0x336c5814c7b98f6) (w 0x2d9c3278c7b12e2 0x24ec61e8cc90b16 0x1fba4b8c8dd18be 0x49438986cd0f06))) (q (q (w 0x176453c824f089e 0x329416389711252 0x19742c58cc90c5e 0x24ec2588c5f11ba) (w 0x20cc1c6859b167a 0x32dc61e8597108e 0x24ec3cf8c628f07 0x55c65c87d68f3f)) (q (w 0x1f5a4b8cc3d0b36 0x25c4631c15d03be 0x1e7c2fc8b670c9a 0x24ec62f88dd1572) (w 0x79c65249718f06 0x2c2c2fc88a91573 0x170410989711006 0x12ec4198b110f06))))) (q (q (q (q (w 0xdfc1c083ad0792 0x2cf449d84b111ba 0x166c3ef8597108e 0x16d465243ad987a) (w 0x237448186511336 0x9e45b84783987a 0x23743c18b1116f2 0x165c4238b3d1276)) (q (w 0x200c61e859b0fbe 0x93c3c387ee8f07 0x162406280c30b82 0x189431483851096) (w 0x1e0c2f286030bf2 0x211c49d88dd1006 0x30f42cd87df0b2e 0xe2c37540c3875a))) (q (q (w 0x7fc29481bf00f2 0x114c35d873103f6 0x15bc4fd874b0e8a 0x1e0e289865d07aa) (w 0x240c548811f1311 0x32dc12e87831076 0x5a410988dd07da 0x166c3ef8597108e)) (q (w 0x10542b74783987a 0x22243ae81ff0a52 0x17343b687690d76 0x1e1c3f781690f06) (w 0x19742cd87df196e 0x30f42cb88470a26 0x161432b47838426 0xf441ea883b1206)))) (q (q (q (w 0x17343b4875d0ade 0x144c2e08783049e 0x18a41c2884b0b12 0x179430185f90c4a) (w 0x211c65b893b11ba 0x30c1d68c3d0b2e 0x16f42dc879e8b0b 0x319c2e04783987a)) (q (w 0x2fe23cfcc3d1276 0x2de41c28b11090e 0x16143c1879f0b12 0x317c46e83ad0186) (w 0x165c4238b3d1276 0x358445040c3987a 0x6f413c83d51066 0x13f427a88031076))) (q (q (w 0x1e7c1c2831b09ca 0x18941e486530ca2 0x2cf465b893b0b82 0x292c61e859b0fbe) (w 0x9e646e80c30aee 0x23743c18ab90ca5 0x4ba1d6cc3d0b7a 0x4be32e816904b6)) (q (w 0x6f409783610fdd 0x144c10987df1006 0x7f21b0c8471096 0x17343b686bb17da) (w 0x30f432e824f1a66 0x274a2c2c213196e 0x20ec22788330976 0x4dc2e58d5307a2))))))) (q (q (q (q (q (w 0x27c44c987310aea 0x5a40fd86b30d6a 0x32dc2c287870fde 0x84c32e859b0fbe) (w 0x144c31486050bca 0x9e41d685f91096 0x24ec46e80c30aee 0x161661e8597108e)) (q (w 0x1e45bc89b11065 0x17d44c883ed07ee 0x172c2e680b104a6 0x84c65b85a50c72) (w 0x6dc423884b0a26 0x5740c687ef0fbe 0xd842c281b31302 0x166c2f285f90c52))) (q (q (w 0xeb43028c3d0b2e 0x24ec061857704f2 0x1cbc3b640b191ba 0x5a40ae82450162) (w 0x211c65b87ef1302 0xd84109865d0fbe 0x24ec30285f90c52 0x15dc1d685e511ba)) (q (w 0x165c2cd82790186 0x2c62c281b3187a 0x20ca1b0cbed196d 0xe34161872f81ce) (w 0xd840ff842102be 0x1db43b486bb0e02 0x1e1c1278d330b9a 0x144c2c2856b0162)))) (q (q (q (w 0x18142fc86291096 0x9e410983ad0bca 0x211c3ef80c30aee 0x237432e85970b36) (w 0x2c665b8c3d1276 0x211c42589011075 0x23742cb8a4d1826 0x10b465b8c3d1276)) (q (w 0x2b9c25c88330b6e 0x30f425888691276 0x26cc40140c38162 0x172c3b686871626) (w 0x3dc18d85e50a26 0x2e940ba8651089e 0x111c2018c5d09b2 0x317c2258bad1096))) (q (q (w 0x9e649d88dd187a 0xeb6401831b1365 0x6f420e8bf30ae9 0x32dc401851307aa) (w 0x16141a481528b0b 0x211c13c883b0cae 0x2eb4201884b0b2e 0x2374061844b088e)) (q (w 0x10b461e893b18be 0x30e05883c310d2 0x292c61e85b70161 0x30f446e80b115ce) (w 0x30f464880c306c2 0x107446882008163 0xd8606c87e88187 0x2afc568806b1a09))))) (q (q (q (w 0x161658681248897 0x2be2295c52b0a2d 0x1e0e22b86f70a26 0x315221cc0750871) (w 0x211c167851302d2 0x39c3cfc65d0fde 0x12942548387019e 0x165c2cd87df0162)) (q (w 0x115c2278833187a 0x14a41638a369143 0x2a4c0b48513184a 0x1f7c62f8597102e) (w 0x33c25283870cba 0x24ec468c0b10952 0x204425480e70fd2 0x30f4058859b1142))) (q (q (w 0x18b2450c457089e 0x2342480caab1816 0x1f7c5878b610f3e 0x12941c385c30b36) (w 0x39c62f87ef019e 0x2cfa3cfc0b10952 0x234646e884b0bf2 0x113c61e88a11276)) (q (w 0x212c3a383ac9143 0x16240de88cb0cae 0x165c53388470706 0x13641e880b118be) (w 0x200c46e84dd01ee 0x1d1e4db859b0fbe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(11,139104932995265),(23,5679394114126483548703681950130186),(27,495235863741076722881387413639),(28,516155),(34,136352395354240),(35,71333560143779537324466315),(36,1433702),(39,9150688575523980214422),(46,15717511525130361974661126),(47,1666395641519857714),(51,39216363952735839507381492535377657994),(52,38690090848697359413002288),(65,788223404620783751),(73,1139516820946280621),(75,950362337122140307),(76,1072111691360620170398830813226),(77,977397680795213975),(78,56826413432934087280435375),(80,82209907568657337390530567),(83,101167352037514),(88,14564196481),(96,14429921343),(97,198094285300995604837313069070),(98,35063092006406587828068399),(99,1859759),(101,116562393989269),(102,8486470663288824971407),(105,9335146996416430424203),(107,36271648864101102147436584),(118,1099011915244781735),(121,17833685210871661313736710),(122,126456051392551),(129,1824007880823758854),(130,626472924366146531820909822121),(131,9187564017384770920625),(133,105563519320203),(136,1094496220117393614),(137,16913399917),(138,8080516178031825715357),(146,1540279456911474758),(150,1950091077466054670),(151,21436154476303134535663187721095340074),(152,703177749821736581388625387526),(153,1099011914909573335),(154,1089992620221554834),(155,1630356947285434410),(156,626472924439766858985140256943),(170,222104838832168),(178,1121523865128444088),(183,73450730016758360065032392),(184,50180425800181940729301195231133532202),(186,1139540462124204220),(189,297140370178339762276472905775),(193,134156727926962),(194,1558296054712582170),(196,41874576557865098696580131602163679366),(205,9150666052579047956630),(211,8855274904080005603375),(215,15637487750),(218,91276187042908412123127846),(225,17531121683048928624328710),(232,75264598406562216347639958),(233,837769589873303595),(236,4464621029226359300143),(238,68312389450507019835555954),(247,11585118260682304167978),(252,34760417753075723381653526),(257,120960977592459),(261,9335137996364538454189),(263,101167352111247),(267,136901546647657),(270,517290349550174368700421426912865582178348),(276,11806492703664235683857),(294,73146911988722732079726738),(304,8929093428670369226921),(305,36272091640008663909163026),(306,34456525915544702910005266),(308,842274297670394003),(316,4462672393714328127092961248600111),(319,73450729886136376067539078),(320,8929066404873044705419),(322,1049465171377447046),(323,8929264569304701395113),(333,8486470663288824971398),(348,11437499272096421175334),(365,8855473103705027756171),(367,69521167570066619963170950),(375,1103487474238668968),(376,136352328261814),(378,136351858475181),(382,842269349062525062),(383,1414163272303001642),(384,1558296054712647706),(385,1414163272302936090),(386,1414162721943142426),(402,1139547610090455154),(412,37478951172067865624117276),(428,968376736504209471),(431,968389380350853254),(432,864791189852258327),(446,216059672625224),(457,2744631),(458,8929174493463661822102),(459,539804728908916651923290013831),(460,1139547611231699154),(462,1040450275608486035),(467,5050891987919620723782104919621766),(468,76473745663680668939722921),(469,1035947225669755014),(470,1414234199325794330),(474,2709853636959984384494912432340172311129899147),(477,828762948495360138),(479,9298140883638609731611),(486,1080969473349263407),(504,199018182058061),(508,198465338834984),(510,14832722075),(514,1139516821147631786),(516,1558296054712647754),(520,100949475365900790123339790),(521,1974374),(523,599232499111764944048062873743),(524,91276814245717717129936913),(525,1504246261309063238),(526,1504246261309063182),(527,1504246261309030414),(528,1504245711217672206),(538,62266542547535895852351535),(539,121510666248348),(540,198094285300995605387404460049),(541,1360119526280519694),(542,604188189753717388217981264050),(548,131955422773392),(549,371416772203367158193119158346),(550,131955691233424),(552,465521978879489530049099808910),(560,1139544310817661106),(574,7627107077052457967525339045756980),(583,74054823978158554413744268),(586,1540279456911376406),(587,1540279456911474710),(588,1540278906820018198),(589,1558295504352788506),(592,119310837670039),(603,9334894775043940892811),(611,562985691710357533),(612,4722645736836559159318),(613,4722911466257474052146),(614,136354944974926),(615,316946806196426601916638249030),(619,616559428347343398083389521968),(624,990912328102002771),(633,18740564079055466314121230),(639,4722911482202137542712),(641,138553297944732),(642,133605831188693),(644,34760233285634986286137366),(645,1558296054712623130),(646,38689869442723682464489519),(647,4722645732437975711782),(655,936862535235256395),(659,864787346192810134),(661,1908963),(662,9298086840439994327101),(663,38689869393186286123597850),(664,869298644482097320),(667,1040449725516800150),(668,972895730905047175),(674,106115557187752),(675,84672462856331),(676,9335174031210079281335),(677,9187564022332975931565),(682,139102919409821),(690,131957033476281),(691,113259362263121),(692,1441214007528054831),(701,1094478076094898315),(703,6936818045462168944774),(705,316932297389292595607324934182),(706,35063091961362347096424518),(710,1085495067303846033),(726,1121523862846480534),(738,131953073455153),(740,7708172398800220013494626989596701),(745,9187347847351838892209),(756,1139531116342124698),(757,104580127104928642834628634),(759,968374536943911051),(760,76171514204247570341306537),(762,37480832969660159670714408),(771,9335169527061702738093),(772,1094498968963309715),(773,9298262528113656627335),(780,8855301932278463569979),(782,1562799103845982278),(783,134702188298408),(789,1630362445313171503),(793,1139547611231748280),(797,2616740358641304438697562164551694),(799,103366643605651),(813,12322888959833724805134),(815,846779546229653676),(816,76473708774696118665044150),(817,136355549028477),(823,213856219643910),(824,2941243),(825,576496490189807633),(826,213308745809960),(827,76473561092630749182853276),(828,222652312666118),(829,869297544702107822),(830,224853617901608),(831,1878064824006098994),(832,75264635376617605148704950),(833,9187577558973267247304),(834,2810167),(835,3547451),(836,233653469265962),(837,3186959),(838,38689426536200734379425806),(839,3514641),(840,1085497266528452713),(841,3449113),(843,3514649),(844,27918336062),(845,4722830383871055749134),(846,79172421165135),(847,3984830019282997207066),(848,3547421),(849,220455571390504),(850,3187043),(851,162181455118376),(852,1139547611231617208),(853,599232500292500697545736077446),(854,218258695880776),(855,12885418031),(856,13651108585133172252722),(859,12215238719),(861,3547439),(862,6368958884011645846577117779017768),(863,1630356946144419851),(864,28723642430),(865,8486326530506415587462),(867,96723215973956399202287664),(870,3547447),(871,1085473625686335657),(872,576493741612089370),(876,132504036687936),(877,11806492730053185994799),(878,136355885244595),(881,118207567044679),(883,3547457),(884,222656742391880),(885,3099395317538511470598),(886,11806479192865622130736),(887,11585118260681767100442),(888,31435871780660690543067206),(889,224306009833544),(890,9150620988537844391975),(891,12322888962033217830991),(893,1661872248267030542),(896,3481935),(897,3514703),(900,3383639),(902,3449175),(904,3514711),(906,3383643),(907,12802319641121342767142),(910,3514715),(911,616566985831226315848868618414),(912,8966153571994233585811),(913,28455206974),(914,35063091961364546388115530),(915,616567590146571189319584022696),(917,1504252308690165830),(918,1661884893925785638),(919,12282159190),(920,3449191),(921,136355885326525),(922,101167351947411),(928,2974017),(929,1094495120404332698),(931,75264524592566522768523393),(937,8486326530506415587471),(939,846820508149126327687409426454),(940,102814740267142),(941,4612194969170108440593),(942,3481963),(943,12886327359),(945,599229175598801197092744413318),(946,14631419979),(947,576493191252271130),(955,96718788228421268221132829),(957,85770296107069),(958,121508921319568),(959,23287824446),(960,116010826260627),(961,35063091983881994500702287),(962,4722780864068645937214),(963,8486331036855090684078),(965,8458366497383761163934009743867930),(966,139102986346675),(969,576496490592567344),(970,117659959222411),(971,4722929496602324992062),(972,38690238400125353480118301),(973,12322888955985366491143),(974,316947410474810426097557692478),(975,616566985388499963826395947123),(976,864786795631353905),(986,1094495120403939478),(1001,13577366650333306880080),(1002,38690238422643900768813103),(1003,120409141239978),(1009,8486466157489234174016),(1018,76473745654669618575777965),(1019,1094502817254269129),(1023,963872582959571002),(1028,118761685926071),(1057,133605830647955),(1065,13355960679953819361322),(1071,824256598410469415),(1072,599229174639565999459250823302),(1074,73450766923757856256327884),(1075,95667176218673),(1076,14832836817),(1077,2332732137901572505995236178280458),(1078,576493741612089391),(1079,2941231),(1080,136354877808745),(1081,986403780940742794),(1082,3449209),(1083,36574175471422335386845231),(1084,136354006204625),(1085,3383599),(1086,9298028311794029068460),(1087,100953275899619970961244239),(1088,38690090808156165465628710),(1089,562985691509047338),(1090,100615649910926),(1091,13356005721448121065551),(1092,3481959),(1093,4722884453456339779622),(1094,7121285486749288890523),(1095,8929061901822569136263),(1096,8855473062466562695215),(1097,9334894772295564476554),(1098,563012082808258622),(1099,1121528812863496361),(1100,116562259992721),(1101,12618662937388286410774),(1102,91277699689437103546294314),(1103,8929206034605582499975),(1104,105561774055507),(1105,1441214007528063023),(1106,4722888963654916128830),(1107,8486322008206566809616),(1108,1139547611231781052),(1109,27808651491857247890653213),(1110,139104328556725),(1111,1094477525801844870),(1112,118209782169742),(1113,11437526296992653131814),(1114,8929210537655118815371),(1115,1135043461982617785),(1116,7121285486749557317782),(1117,13423141001),(1118,118211527385238),(1119,1974350),(1120,4612194968620151210001),(1121,837771247731761298),(1122,139104596893867),(1123,120410416005259),(1124,1139547611231568050),(1126,2454451367623817491130021256298518),(1127,11806492703664571375664),(1128,9187564031679159869554),(1129,3449143),(1130,8486497687635838484680),(1131,1094495120404390089),(1132,827013467521006100751174983694),(1133,3416379),(1134,16913006721),(1135,37783101241499018867474458),(1136,842270998598467723),(1137,57128607958316401283940490),(1138,3481903),(1139,133055739748507),(1140,80273946493006),(1141,309519165333412422422504808462),(1142,9335169527061367193780),(1143,9187564043223428407462),(1144,9597206574),(1145,9187446939189568438456),(1146,14698111110),(1147,233104854622267),(1148,4464634531777360674876),(1149,79169199677487),(1150,1695856),(1151,9298276039463032791218),(1152,75264635367604908268863694),(1153,139103053766856),(1154,3416445),(1155,563012082405433386),(1156,136352327213111),(1157,136352328237113),(1158,106114953126063),(1159,869297544769192109),(1160,1139516821147631770),(1161,8966085996559346000006),(1162,120409073827982),(1163,113809252540550),(1164,102814740201606),(1165,12550627462),(1166,96217603424395),(1167,102816082477195),(1168,12214345791),(1169,12886392895),(1170,1085473625686343855),(1171,2580791),(1172,1139547611231699122),(1173,3383631),(1174,3416411),(1175,27808651550416138681237526),(1176,8965959888621007880326),(1177,1139547611231748312),(1178,563012081197498416),(1179,16913465473),(1180,16644964481),(1181,16644571265),(1182,74960485199096212155089038),(1183,136351186878542),(1184,828762946817646734),(1185,11745247375),(1186,990912328639307915),(1187,8929260079443331440723),(1188,1134992872366907451),(1189,563012080190840879),(1190,8486340029205837258813),(1191,8929206021953145167936),(1192,13208413754460270542886),(1193,7121285486199667286183),(1194,3481969),(1195,138553096110173),(1196,842274846687953050),(1197,3383659),(1198,76471457997163262328856714),(1199,4722884453456608215082),(1200,11806492703664302841873),(1201,102816283992218),(1202,3449203),(1203,1094502817254269082),(1204,279807093233288777538457649169),(1205,986406528444915883),(1206,76472638606803327394144394),(1207,1035929631336022183),(1209,8486484158686758821927),(1210,986406530055766216),(1211,136352328261805),(1212,41376927422658410936198717563786805270),(1213,14429642890),(1214,102816753819802),(1215,1035927977571672118),(1216,76473487157030168680571050),(1217,153521491862228812826698629134),(1218,995415378779332754),(1219,10402971706),(1220,842270998531358858),(1221,1139544858761191562),(1222,8539496120686536751460355525763110),(1223,1918659564040838266886),(1224,1918673076490464280582),(1225,3416435),(1226,842274847292006575),(1227,1139527816330961034),(1228,11142112676136213594126),(1229,139104597278893),(1230,35063091988392191936053318),(1231,34760417735058025800417318),(1232,16643465271),(1233,833262149740863630),(1234,4612194975768184848432),(1235,14020628948305098670140),(1236,284744949599716521441556217878),(1237,2973999),(1238,990912328639299723),(1239,5050852365374812762992500056113287),(1241,1414163272302977050),(1242,8486484144393913065499),(1243,120960977617083),(1244,73147945028910507017592978),(1245,128107534688406),(1246,9187577554022981533865),(1247,10335928343),(1248,134156727500975),(1249,13208332681418425950255),(1250,31131758528153741401669642),(1251,1581072),(1252,1094498968963571890),(1253,118209245298823),(1254,11806461178466844139537),(1255,38690090848697359949873208),(1256,810745251451175057),(1258,916185046192899940987576410210),(1259,846779546028163215),(1260,986406529451647123),(1261,1117027414004408500),(1262,1139544862250991788),(1263,990912328974688403),(1264,576493741612023834),(1265,11677425707),(1266,139104060407989),(1267,1139544311555645621),(1268,9335169527061367455956),(1269,73146948904731627220058258),(1270,11585073225236054728730),(1271,13355929148158552530991),(1272,3416427),(1273,968376735967191175),(1274,1103514963975757970),(1275,1139543211641364653),(1276,66499000721098818089771142),(1277,4280162598437968822346),(1278,968374537145409671),(1279,120409074057386),(1280,13892731023),(1281,806229005225246854),(1282,62266284428242797739458694),(1283,9335151499467107565724),(1284,1139513522210095274),(1285,1139544860908855483),(1286,1080959577744744497),(1287,1080943079768596527),(1288,227808473316528056540720521230),(1289,1711436585461579836),(1290,136905573990505),(1291,73446966471072129072193565),(1292,1657393389933035568),(1293,7084252354570109820987),(1294,118211594215559),(1295,995413729243398294),(1296,981890284097585215),(1297,936862535503896711),(1298,1135012671428460607),(1299,120410617782426),(1300,1099011912359174291),(1301,134704738697353),(1302,968389382498336903),(1303,13577312602188029632529),(1304,864793387331870763),(1305,9298280542513911234761),(1306,1035933475129811008),(1308,1017933926738837618),(1309,136904768684149),(1310,1080992019110371495),(1311,1094477526070509718),(1312,136905573728361),(1313,1094477526070542490),(1314,9187577558973266985127),(1315,869297544030929050),(1316,1085497268139327537),(1318,1139547611231781084),(1319,623997044361407791257462669479),(1320,9039899997201130422428),(1321,963886330949066886),(1322,69521352181640139468365958),(1323,544997681681326127),(1324,136905573990569),(1325,118211594494102),(1326,1094498968359362743),(1327,9298276032309361516649),(1328,69521315270132644193656966),(1329,62126769537071),(1330,316946806196318507278103183408),(1331,990912328639299788),(1332,11806479192865823457309),(1333,842273747645841542),(1334,138554371711148),(1335,120409141239986),(1336,1630371792168960074),(1337,134702725243050),(1338,1634839654044090394),(1339,4722884429816101527578),(1340,1099011914909311159),(1341,102815746965565),(1342,1139531114798727325),(1343,1121529364297031849),(1344,1433678),(1345,113809789468811),(1346,1139516821147680944),(1347,574464631308591724591334948998),(1348,1932092624492609558),(1349,1094475326778867880),(1350,1121529912375287977),(1351,118761685926023),(1353,8486475169637500305608),(1354,626472924439766858985140256938),(1355,109413756493959),(1356,1121523865061089449),(1357,8855473083357954695207),(1358,8486331036855090659496),(1359,13208413754460270772294),(1360,824256049930616982),(1361,111225898279994892218802223),(1362,8929210537655454359691),(1363,1121529913046130869),(1364,1080992017096761512),(1366,16913399937),(1367,1080992019110232231),(1368,14020628999432590827580),(1369,74962293209714411527602344),(1370,1121515066753458342),(1371,891425031574052344718489616454),(1373,106115221553213),(1374,28186771518),(1376,1139531665762771132),(1377,9187523502581048852617),(1378,62266099870727869073277062),(1379,542274261241364605049249054859),(1380,1711489367120257137),(1381,101167352135815),(1382,1121530462130938039),(1383,133605831123122),(1385,792729753094504599),(1386,103366643826845),(1387,1414163272303001647),(1388,8855486620552029077654),(1389,100615448510598),(1390,12282159242),(1391,6899906537418346700947),(1392,8782736489774992637549300444160014),(1393,7600635069704280981530),(1394,95669055742095),(1395,132505379938449),(1396,65894057745526246259482638),(1397,4908912642396202648349303235002568),(1398,8080642281020952273050),(1399,25390246441298028774383656),(1400,101167352135827),(1401,133603012305043),(1402,1139540462862344379),(1403,1040449725516931207),(1405,69521167655635012883234963),(1406,9187460452737296728210),(1407,73450729886136926427553966),(1408,36271648864101102483046444),(1409,8929070911221921120426),(1410,284757644907391103968844857423),(1411,136902151184556),(1412,93694038682141518159069203),(1417,120960977551547),(1418,1139544862251253964),(1419,9335174027361318961352),(1420,93696215650149293718151206),(1421,9187347846252058771629),(1422,68723839295536),(1423,1035943925054292115),(1424,103366642786331),(1425,963870386151342219),(1426,139103053611165),(1427,16644776141),(1428,13429788193594314154028),(1429,1523775),(1430,8929206035155875692742),(1431,1139544311555875029),(1432,1139544311555596466),(1433,76473450488742895968469198),(1434,130305953980587),(1435,1117010919316668566),(1436,284742833647423240271369945094),(1437,1121502422369714342),(1438,1974499),(1440,1094498969097773234),(1441,73148092724462484783751307),(1442,128106997809320),(1443,1121523865061171383),(1444,1139516821147566234),(1445,113809789468807),(1446,1089975025887764626),(1447,8929066404872709161106),(1448,66524816007216),(1449,15200693613227263066160),(1450,103366643826731),(1451,616563963369094326633557729414),(1452,116011027513491),(1453,8929188018558074314926),(1454,842273747646120104),(1455,6936818042713524256939),(1457,9335169527061703000269),(1458,73148092724472930144239754),(1459,73148129640483477639512268),(1460,1094477526137757862),(1461,1139514622124392616),(1462,972895730502393991),(1463,1121502422705299632),(1464,1139544862318362829),(1465,8929061901822569136274),(1466,1089998115900416135),(1467,136905572950073),(1468,136903762043084),(1469,1040450275608289415),(1470,103916265373864),(1471,11806492736650255753272),(1472,16643727447),(1473,1139547610493149365),(1474,1139547609687875765),(1475,25569525822),(1476,842273746773524627),(1477,968376736504135827),(1478,1121529912375042229),(1479,1135041812513849533),(1480,1139540462862180509),(1481,7932942225992777425031),(1482,1121523865061040297),(1483,118211392782471),(1484,9335174031210750632136),(1485,8892393620597372199057),(1486,4908912641489139218137072927146134),(1487,134704335896755),(1488,9335174031209609765079),(1489,842273747041968275),(1490,986403230916870298),(1491,1094478076094898330),(1492,1121529911972421813),(1493,1139544862318100653),(1495,76473745663681217957617864),(1496,104581381537576550012780570),(1497,73450729886136926427529384),(1498,76473745663680668939780273),(1499,134703060787329),(1500,9335174029561080512725),(1501,9187564044322335940742),(1502,1121523865060548665),(1503,9187568539678377894089),(1504,139101174472872),(1505,6899911046515867697290),(1506,1842034374364004401),(1507,7464543302034975121872213387386988),(1508,297140974715045566830726447156),(1509,121510599155912),(1510,1121528812863414441),(1511,1121529913046393045),(1512,1094495119531794579),(1513,851282596369686674),(1514,118761685377159),(1515,1089990971155439762),(1516,5111642646223656232253289531670670),(1517,599229175598796675348692066443),(1518,869297544769167533),(1519,131957301878956),(1520,12618090910408166268950),(1521,37783101187449225933619214),(1522,1121496924475957398),(1523,1286160),(1524,1139547609419415733),(1525,16644751449),(1526,79170139185167),(1527,9335174031760506552529),(1528,1139544312226742453),(1530,7932964744540468871319),(1531,9039773892012980691111),(1533,2292179711394580208817167036194830),(1534,1139544862250991793),(1535,774704907479539853),(1536,1135041812513890484),(1537,8154397743114857177230),(1538,1121523863249158325),(1539,8929061902373466046630),(1540,896341735391520049004783960162),(1541,8597218685024632193230),(1542,76473745663672971351752855),(1543,116008611299462),(1544,116009685147786),(1546,37782326473737725026885661),(1547,118209513709706),(1548,1504317179809054790),(1549,12765664862997775466522),(1550,1747432393037717551),(1551,1819489987075645487),(1552,120410617757883),(1553,102816485294234),(1554,1121514518809747640),(1555,133605831155925),(1556,16107151469),(1557,981904030141407378),(1558,1896063827473743894),(1559,120411087610010),(1560,1094478076094881962),(1561,1094478076094660755),(1562,1121529913046163637),(1563,103366643761299),(1564,1135041812513841332),(1565,11142617080943813640206),(1566,16107700353),(1567,75264635363083714307678358),(1568,127557711626329),(1569,102814404690054),(1570,7933036814230610911367),(1571,1139531116342476954),(1572,6936818041062713122950),(1573,199027510231082),(1574,1103514961828012178),(1575,972895730300936330),(1576,1135022565288525917),(1577,14362288217),(1579,15975159617400802197518),(1580,599232498963907230590894014511),(1581,1630441611157323850),(1582,941365585442832528),(1583,13893107841),(1584,1103488024195801264),(1585,8080520683831147503784),(1586,1139543762806513837),(1588,8929070911222122463402),(1589,9298276039463032750258),(1590,6899906535768877908119),(1591,73146875099735434166681735),(1592,98416425255046),(1593,8966135548799832473746),(1594,101716705116304),(1595,14020102025498824507437),(1596,124258908258418),(1598,13356005721448120803375),(1599,73147133372170714242826386),(1600,1094498968963571893),(1601,10334953487),(1602,12214345785),(1603,968391031765778567),(1604,12482633771),(1605,1139513521673158810),(1606,1612351895497400358),(1607,9150454358654328373421),(1608,1974318),(1609,1139516820879220912),(1610,1121502422705234089),(1611,869298094457921712),(1612,1892398),(1613,102266997989527),(1614,599232499111764944048062873734),(1615,108202698242195238399959087),(1616,132504976212014),(1617,76473745654671819813880009),(1619,842274297670393994),(1620,74055635513298410416554126),(1621,599232499111769452597506064552),(1622,27717009467),(1623,101167351849095),(1624,75264635363083714307678375),(1625,75264635376620353927921863),(1626,1932094823784374298),(1627,12885958734),(1628,73148092724462486126166187),(1629,1094477526137757831),(1630,6899911046515666509959),(1631,76473708765672976156090523),(1632,8154424767462272884882),(1633,76473708765688919074701484),(1634,136903225057464),(1635,9298262511619103187123),(1637,111834825837838182355058738),(1638,120410617364555),(1639,8523238036351483216022),(1640,7121285486749288890539),(1641,76171514204269011489185972),(1642,9187568552321285021865),(1643,9298280542513306992820),(1644,9298280542513239957673),(1646,11437499272096421175318),(1647,604188189753600277585306419329),(1648,85768014356507),(1649,1094495120404078731),(1651,1099011912291958931),(1652,846779546028318867),(1654,8486430115490425069607),(1655,124806113878154),(1657,297140974715081595626671513649),(1658,6863017558368784269427),(1659,130304208887976),(1660,1094498966614499475),(1661,233653469462570),(1663,1121530463808970936),(1667,9529679895),(1669,8966135553199758000274),(1671,1121529912375124149),(1672,921139219441970303187357696050),(1673,28992077886),(1674,27717009470),(1675,576496490592567352),(1676,1139547611231649980),(1678,9335174027911947329752),(1679,13872496542763753201720),(1680,9187577545777181294761),(1682,891425031574052344718489354278),(1684,1139544860841803964),(1685,950361788171845811),(1686,1139544311153205436),(1687,1089998668676251814),(1688,1085495068377850032),(1689,132503232192657),(1690,623997044361407791257462661287),(1691,139104060121269),(1693,9335174031207529119901),(1694,626472924366146514227314466984),(1695,1139547611030003891),(1696,1139544311555612853),(1697,9335174029558261653676),(1699,7261399777570449922909246547361830),(1700,103916131229862),(1702,66497856833793073716871316),(1703,76169411027718040785748122),(1704,19646963250823611354791942),(1705,108202661326189092844003375),(1706,9187451442788792991913),(1707,869297544769151130),(1708,9298262516566905512115),(1710,1121530462466654392),(1712,76473745663672971553325268),(1714,6490985146439458115534816769703983),(1715,7600923328665922953231),(1716,6490995067489639504846908025143343),(1717,136904768684089),(1721,1121528813870317752),(1722,616566985831122729758635704488),(1726,623997043402050974995499638963),(1728,1022417731935420554),(1729,13208332681419566997542),(1730,1094478076094881946),(1731,1139540462795194525),(1732,8892258482369631731728),(1733,195610243976937196917075599370),(1734,9003105606937009922230),(1735,1121529913448792245),(1736,5132034006942586749124248197251240),(1737,98967926169768),(1738,13208386727914703872047),(1741,1139544862251032757),(1742,1094498966950027442),(1743,1080966172666880043),(1744,1080963428250927248),(1745,8855364976073895190575),(1746,9335101946125633388713),(1747,1139543209829400749),(1748,9335174031759029797048),(1749,9335174015264610517173),(1750,1139547609419407541),(1752,103366643761309),(1753,8929075414271926919334),(1755,9335174031208804188328),(1756,76473745663672971284644009),(1757,97318457401482),(1758,69521167673662056447795350),(1759,9298276039463033053394),(1761,9187523499831867146419),(1762,8966135552650069295255),(1763,1859751),(1766,1135009369000632363),(1768,76473413397076021429518480),(1771,76473745663680668939780263),(1774,69520355917831526730317998),(1775,76471679376112044857458838),(1777,8855504605810728960144),(1778,9187564043225643098295),(1780,5111783787408652625982233968566452),(1781,1035937327380496551),(1784,9335174027360647741624),(1785,40213325509441369353630309240347426950),(1786,131956832059439),(1787,1040432681274458250),(1789,76171219011314642461261996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1340f8823f18e9 0x54a026c3e700b2 0xa400d83cf088a 0x47400480e3111e) (w 0x57402684e30232 0x19341638c59179a 0x18b431a87df0c0a 0x169462f85970b36)) (q (w 0x24cc27c84f50c1e 0x2c43a389030aae 0x18da026c80311ba 0x2c446e8bb71a6e) (w 0x24ec026883a8233 0x7c661e844f1142 0xd1c3eb805910e5 0x93231bc11f09c6))) (q (q (w 0x21cc126c00700b2 0x138c31b815d179a 0x317c08c81f1023e 0x1d1c48185571266) (w 0x228449d80b11076 0x347446e8c3d089e 0x20ec3a389030aae 0x237422788a11276)) (q (w 0x328a0f8cc3d0162 0x13446e893b0162 0x24ec61e87471206 0x223e271811f11ba) (w 0x18dc1268bcd02b9 0x240c2ab893318be 0x1d1c26a88dd0162 0x155c08c804d1276)))) (q (q (q (w 0x1d1c27a83e71206 0x317c46e8c3d1276 0x240c2ab8d1d111e 0x30f405888dd0e8e) (w 0x144c4fd404d9276 0x165c31688470bca 0x2c4499884b0aee 0xf9e46e83d11276)) (q (w 0x135649d80b10c59 0x211c3f780c50fbd 0x165c5e688030b36 0x1814324815d1626) (w 0x212c1f384d50bca 0x15dc49d80b11266 0x30f42da88dd0b16 0x10c43540c583e2))) (q (q (w 0xbfc2928575015a 0x1a1c444875d075a 0x172c0de876d0ed2 0x144c0ea88030fbe) (w 0x57418d83470b36 0x279432b884b0bca 0x240c5d7884716e2 0x155c2ac854f162e)) (q (w 0x10e46e893b0a76 0x17042cd82790fbd 0x195c2cb81e7108e 0x23741bf84f50b1a) (w 0x12b45fa8634815b 0x79c2e083bd16ce 0x2c44998c5f0cae 0x2c5c1c081570232))))) (q (q (q (q (w 0x9e649d88dd015a 0x1d4a1d6c64d0c59 0x2c7c23888b101ce 0x18d43ef82c718b2) (w 0x183c2d285970b36 0x237449d80b11266 0xeb43298b9f077b 0x2c5c1c0827911ce)) (q (w 0x24ec0588933015a 0xef2056c80311ba 0x9ec40184f111ce 0x24cc056815d179a) (w 0x24ec46e81190162 0xd4c08783bc875b 0xeb432886570c06 0x2b40ae8bcd04f6))) (q (q (w 0x10c49981191006 0x30f40f8804d018a 0x2b646e893b0162 0x166c5ac8c4d1311) (w 0x2c4c0ae8bcd049a 0x2c4499865104f2 0x7c402680430232 0x24ec46e80c5187a)) (q (w 0x2208cc0ad023e 0x27ac5e684b716da 0x18d45ac8b5b0c9a 0x13c4499859b0c5a) (w 0x2b408f81191206 0x237402680c50086 0x24ec0f88c3d0162 0xef44c488028087)))) (q (q (q (w 0x11cc00380bf0b36 0x2c4499848311ce 0x200a026c8dd1276 0x2fc05e8b59077a) (w 0x166c328860308e6 0x237449d80b11266 0x1360218c3d009a 0x180c056caeb08d9)) (q (w 0x23745268651018b 0x155c02180b118be 0x24ec61e804d0a9e 0x44459e8d608233) (w 0x153c08c8483015a 0x317c46e804d0aae 0x10c49d8c3d0162 0x237466f86a8809b))) (q (q (w 0x40a056c93b0162 0x1dcc291849b071e 0x1d242fb87310e3a 0x144c2b789fb0e8a) (w 0x2e1440180ad1096 0x11dc30184830506 0xe140ae88470a2e 0x14ec2ab85590a9e)) (q (w 0x183c61e88dd0c72 0x27ea056c3d51276 0x212c1ea85131476 0x237449d80b11266) (w 0x162405684130233 0x237402685770b16 0x10c41d81f1187a 0x2b62cb8c3c809b)))))) (q (q (q (q (q (w 0xe340f386911339 0x279441985e502ba 0x23743cf86570ca2 0x2b4423851303e2) (w 0x10c49d804d11a2 0x17943c1424d987a 0x9e63cf86511066 0x20ec46e824d085a)) (q (w 0x13446880ad108e 0x93661e80431276 0x211c41d827911b9 0x24ec02688d1015a) (w 0x170213ccc3d0086 0x156413c842d172a 0x30f449d80b1049a 0x179450a8b04849b))) (q (q (w 0x13943cf87251066 0x2c41ea8513049a 0x2b4423883b03e2 0x10c49d804d11a2) (w 0x2404419424d987a 0x1d143988523071a 0x27ec2b7853b0bca 0x15dc1ea85130232)) (q (w 0x23440568847049a 0x24ec021883b009a 0x7c461e80b118be 0x222439d8ab68087) (w 0xee41e9876906fa 0x16144fd85cb0c2e 0x136289838d133a 0x732056cd1d0b81)))) (q (q (q (w 0xf4421040b19972 0x7362c58b908233 0x25436180bb0291 0x7c606e8007000a) (w 0x2d4a021c043196d 0x46c25b424d9a2a 0xdf622b849884f3 0x205440187770f8d)) (q (w 0x1e5454143ad8086 0x140718b72877b 0x2cf42828d6087cf 0x162c5268b990222) (w 0x24cc5c6855702ba 0x4044d9446d979a 0xd441a387c10ffa 0x202441044d58636))) (q (q (w 0x5722c2c44f08ae 0x18c432982e309aa 0x1a1c2c288a50bca 0x155c48144d59a26) (w 0x36222c2c62d0ca2 0xb1c31385c10ce6 0x17340ae824f153a 0x208c2c285e50c0a)) (q (w 0xd7455e896509aa 0x209c2cd87d90a26 0x11b6236882b179a 0xdac36f8cad0ff9) (w 0xc6c1a387fd0072 0x57431882c71756 0x143a26acbcd1b5a 0xfcc2fa821902c6))))) (q (q (q (q (w 0x27c40de862b0aea 0x161665080390d32 0x259428985cd04aa 0x169431c8039157a) (w 0x189c54e458d83aa 0x2b9c2e680ad049e 0x2af43d48965047e 0x162c32b85130ce6)) (q (w 0xd1c2cd87d906ba 0x17e4415858d0ffa 0x209c26a85e50c06 0x2b65e68dad02ba) (w 0x5742c5817508d9 0x18d42ab8bcd1b5a 0x165c40780ad058e 0x1ff2236c5990086))) (q (q (w 0x144c23683470b0a 0x169431c80ad05ae 0x17e441581d5104e 0x574021880f09aa) (w 0x165c2cc8bcd1b5a 0x17344b28abc815b 0x124c255882085af 0x148c2648387019e)) (q (w 0x18b4318853b058e 0x17942278abd0e62 0x209c12d85cd0ba2 0x1fac1ad8abd12ca) (w 0x16642cb80ad101e 0x192c604446d8086 0x29243c944938aee 0x1364533855907f6)))) (q (q (q (w 0x195c18d834702ba 0x1ff434c89f10926 0x2294227860508da 0x1fac1ad80430bca) (w 0x1664415880f015a 0xe1c676888a87f7 0x209c2cd8b2d0fb2 0x208c22b88211056)) (q (w 0x1794452860307f6 0x165c407835b0086 0x166405687eb1056 0x4401f8d5087f7) (w 0x1a342ba81fb1116 0x2c0c3ec81b319da 0x94c1fd864d0b36 0x179430285cd04ba))) (q (q (w 0x27c455e8965104e 0x10c39188e50d32 0x2b440787eb06b6 0x20ac23687fd0b2e) (w 0x33b465043fb8b32 0xfec316853b0a4a 0xd6c55e8731104e 0x165c056880f0fd6)) (q (w 0x1a021fdc0430b32 0xfea056c0ad0bf2 0x145c056882b0a26 0x2b62cb8599104e) (w 0x16cc1fdcd150ea9 0x124e11785b088db 0x1e2a255c4eb142d 0x1c4424c44d589d6))))))) (q (q (q (q (q (q (w 0x16365c386408b0b 0x107230bc2210499 0x19fc34c463787aa 0x19fe1c38d2e8c93) (w 0x2f8a340c0430f25 0x1c04391469187aa 0x1a2634487228e4b 0x92214cc2991809)) (q (w 0x363a124c15902b6 0xbbc31a473b85d6 0xbac1bc42ef8c5a 0x1d1e3ae87228e8b) (w 0x16323a4cc271519 0x17942c6c5790cca 0x1e2e2fc8d5c8f07 0x9923cfc0bf04f9))) (q (q (w 0x32540ae42658152 0x277414b8cc30f83 0x56c6a147d9838a 0xd0c53986529013) (w 0x223e1538d2490d7 0x35ca450c2d509fd 0x369a465ccff1802 0x237600b88d185ea)) (q (w 0x3302344c3d50d11 0x24ee18985e31086 0x120c26980bd08dd 0x2cf46ce865e92e3) (w 0x17aa137c26f02b6 0xf5424d45eb929e 0x1fb43f58457129f 0x26c65c38644933b)))) (q (q (q (w 0x69a4d9c8e50e45 0x69e0ff8201037a 0x1bca4e9c7250ded 0x9f2217c431085e) (w 0x281a218c46708ca 0xc844f0444d889a 0x8bc3c949e58202 0xd94190868093f7)) (q (w 0xe3454486c08d03 0x26c619189b0942b 0xcd619a83370ce9 0x246a19bc34316d5) (w 0xf542254a1782fa 0x28de49c80448897 0x93251dc91f1785 0x22b46614a498426))) (q (q (w 0x1d1e3a38574915b 0x292e40582d10ff5 0x1372544c2dd1099 0x193c5364a8d8e66) (w 0x319449c4a6d83da 0x7ea548c043126e 0xcec64b4aab8442 0x1adc401817902ba)) (q (w 0x1a1466e4ab98072 0xf242b04685892a 0x190423f85f2957f 0x34543c483231362) (w 0x2b460de850e8be7 0x21ca37dc6fb0b61 0x486003812116b2 0x2b52575c3491b61))))) (q (q (q (q (w 0xf246be4ad58692 0x9cc66b85610702 0x25946654af984ce 0x2c2e66a8d74960b) (w 0x20ac41386b11041 0x144c4234b0d9046 0x2c4618d8a62961f 0x20ea59fcd591ab9)) (q (w 0x142642588330a12 0x30e423884810c61 0x2d6e1108a1896a7 0x2d864868cd10421) (w 0xdf25b5c04307f5 0x78c0e7437d871a 0x38c5354b6d8146 0x162422185c0970b))) (q (q (w 0x6c41e58a2b0066 0x110e02f88408067 0x123e6ac848f198d 0x12f459f848b027d) (w 0x46c073834500c6 0x15640ae8557170a 0x99c15b827319ae 0x28c22083e4827f)) (q (w 0x5140a9805b1a66 0x46c1c1848709ba 0x2c2c0d7827116a6 0x72407380030b36) (w 0x335c2ac815d170a 0x9cc15b82671196 0x7e43ee413f827e 0x7e63f287db0fc2)))) (q (q (q (w 0xf963d88a150f55 0x110650a8947092d 0xc52245c21f098d 0x46c25e813f03d6) (w 0x2e140e480e70aae 0x99c66b855902ba 0x54a09fc273056e 0x99c465859b1616)) (q (w 0x123a3eec2b704e6 0x28a031c34500c6 0x34cc03e80610b76 0x99c0ae8003035e) (w 0x4fc31880630fba 0x9cc66b855902ba 0x2e1408d82b704ce 0x11041b6881080c3))) (q (q (w 0x1c344b286df161a 0x7e43578abd1a2a 0x128469789b70086 0x2bac18d8a510b32) (w 0x5c07380cf062a 0x1d41f240638962 0x4fc2cc8b0c827f 0x344c4b286bb03fa)) (q (w 0x1d8c0fc86af157a 0x18c0d983070b2e 0xcc4fa8213048a 0x2f34021862f0962) (w 0x9e400b81570ab2 0x166c073811b00c2 0x33c1388273049e 0x2e1400182bb056e)))))) (q (q (q (q (q (w 0x212c58785088067 0x9cc067824f00c3 0x369413c406381ce 0xc6c43384d6827f) (w 0xde4424884f0226 0x2d1c09f8af90be2 0x168415b8273029e 0x2a8a09fc033170a)) (q (w 0x10c40a88490226 0x22641e685b283f3 0xe141ef842b085a 0x7e413c8bb90aba) (w 0x34543aa84b1011a 0xa1429d80430d5e 0x12c431a88490006 0xcc5c282b7027e))) (q (q (w 0x1f7c03184b101ce 0x572031c59d0b42 0x46c15b82671aae 0x2d842d1413f970a) (w 0xaec15b8267028a 0xc09f8b570066 0x39c1398519170a 0xa161fd81f8827f)) (q (w 0x14ec3578b6b03f1 0xe9c13c8cd70fbe 0x146407380030b46 0x2e140198063027e) (w 0x9cc13382b70576 0x335c575815283f3 0x79c0ae81a9046e 0x22c108857f07cb)))) (q (q (q (w 0x9cc09f81f90396 0xc15d82b704ce 0x18e0318b850236 0x7e62e784570885) (w 0x203a1fdc7571045 0x14ec620444194c6 0x39c552813e8887 0x4fe5c2806304e6)) (q (w 0x9e45a98b3f136d 0x99c13882db074e 0xcc00182bb056e 0x39c55288b50a32) (w 0xb6e5c2806304e6 0x4fc16d83e5158d 0x18c3b1830717b6 0x9c413980e70236))) (q (q (w 0x2e1400182b704ce 0x4fe242847280c7 0x167c10881a915f1 0x99c1398cd70116) (w 0x72c01982bb056e 0x4fc3184033970a 0x1dec40a41a997ae 0xe9e2b3884885b7)) (q (w 0xf96174855919ad 0xf941618ccf1a69 0x99c139815d05d2 0x14bc41943e580c6) (w 0x301a247c84b1076 0x200a1d4c19d0752 0x1d427944a190da 0x1f1a26bc8030f5e))))) (q (q (q (q (w 0x20ec4278825182a 0x200a284c9571006 0x10cc20f451993c6 0x16ce1db8b008abb) (w 0x1e0445b8be50e4d 0x29746858acf0172 0x25622ddc27314f2 0x17f467f4727833e)) (q (w 0x10f45c6475785c6 0x10f6171826b0bfa 0x26da3b1c0d90929 0x2a043ef477b8a0e) (w 0x288c16147dd86c6 0xed602c83b48fc3 0x1dac272871d0601 0x115c0f485d10cae))) (q (q (w 0x212c69a8b0f1066 0x32f441d83791616 0xc24139859d113e 0x20944018987023e) (w 0xe416082c3049e 0x3dc32e804505ce 0x21a4215476b8282 0x16ec1d580590406)) (q (w 0x68c66b86351486 0xcec55c815d0a2e 0xb9c1ba833f067a 0x24189865d008a) (w 0x18c15f8145104a 0x38c06e80e71006 0x197402282e70072 0x9c447442038ed6)))) (q (q (q (w 0x5241608caf1006 0x114173876b0406 0x80e357865d0072 0x1f7c10187dd0fdd) (w 0x20ba101c8250b42 0xc6c2d088290b1a 0x574118809306f2 0x30fc0b985e5052e)) (q (w 0xb9c10182c30582 0xaec56945bb808a 0x2cec3c18cb08ed7 0x20bc18d81e10ed6) (w 0x80c118809306f2 0x20a42dd804505ce 0xa7c1038c968ed7 0xb9c0b98cb102ba))) (q (q (w 0x2aa23eec76b008a 0x2ad414b862f0792 0x2cec1738235121a 0x30b455e47e5808a) (w 0x208425885d9089e 0x21f460686a90bf2 0xde46a48db30a2e 0x1dac3ee87e50b3e)) (q (w 0x33c02282e70406 0x219a2ddc5a10b76 0x219c568476b829e 0x53c3ef88031092) (w 0x17e45fe47dd82be 0x1e444d38bc68fcb 0x44c19680990ec2 0x6f40a687c7109e)))))))) (q (q (q (q (q (q (q (w 0x84c17388031092 0x368460387e516de 0x53c02282e716de 0x1282410c7df0fba) (w 0x2cec12788210636 0x12863ef87dd008a 0x12823eec15f15a1 0x2dba250c2030b76)) (q (w 0x13ca11dc34d0476 0x57c654880300d6 0xb0c3ef82c1049e 0xde45228dd70636) (w 0xb0c0b9819d02f2 0x226a2ddc2e50406 0x11c426e80990e26 0x3740738141037a))) (q (q (w 0x180c25888671006 0x375c54c831b0c9a 0x68c3ef8379148a 0x53c0b9819d02f2) (w 0x68e2dd80cf05ca 0x145c60687490979 0x18cc35483c90aa6 0x5642dd81a3180e)) (q (w 0x12820d1c84905ca 0x128449c81a3155a 0x16ee49c84a08347 0x1d262ce8db71955) (w 0x53c41282e71ba2 0x366a410c5bb0346 0x21060ae88238c0a 0x208443ec2e70126)))) (q (q (q (w 0x2cea0d1c5bb0346 0x9ac687873b147a 0x12840d18aac8b77 0x12862cb8a9c8347) (w 0x68a410c9370089 0xb5a0d1c8250b32 0x212c12785e5161e 0x167457f878717fa)) (q (w 0x1141738b6f104a 0x80c54081a3067e 0x2bd46f88c0285af 0x61c0f48d57195e) (w 0xb0c6ef819d1bd6 0x20942ce878700c6 0x68c19f8b6f05ce 0xb5e54082d71272))) (q (q (w 0x377457f85f115f1 0x29122f8c2e716de 0xcf41f282bf0f06 0xb9c2ce85f10636) (w 0x209442788491042 0x17c60d182d70406 0xafc0b9895302b9 0x17c45ee83e50f07)) (q (w 0x68c16b882105ce 0x22e403187828347 0xb0a16bc2e717ba 0xb9c59d85f180c6) (w 0x68e45f81a28f07 0x2e9c49d84d30221 0x29741a3858b0cae 0x28fa45ac273159e))))) (q (q (q (q (w 0x18fa45bc029004e 0x1c9a45ccba303c2 0x22393ca4303c2 0x33bc52e48cb8c7e) (w 0x1c5d180b91172 0xb143938ba69173 0x9fa393c2730582 0x1c9c42180c70a6a)) (q (w 0x9cc00288b9058a 0x9cc6e382c484ff 0x9cc08f8d0a9173 0x14e431482f691d3) (w 0x9fc0c085a311d2 0xa74162819f0e4e 0x1d6413982c10bb6 0x1c9c13f88bf0346))) (q (q (w 0x5f43ac48b99172 0x9cc16287271172 0x38c00448b984fe 0xd1c1a28d4f0236) (w 0x9fc13981a302b6 0x2704076818691d3 0x3b60ac829f1a92 0x20a214fc3b51485)) (q (w 0x167c2ce87df0882 0xed645f831b0346 0xed43ac829f0011 0x68c07180e701da) (w 0x22e4474827f04e6 0x15ec07188ca81db 0x1ce2076c8b901da 0xfc692807b0d16)))) (q (q (q (w 0x86410f895f0a26 0x2aac0fd8201104e 0x2b74162815f0302 0x20ac0d9860f0016) (w 0x1cc468986bb101e 0x80c0d18043157a 0xc4418980551232 0x1b0c05a800880f7)) (q (w 0x265c6b48814816b 0x1b9c1e680a31132 0x6c0868d130a1e 0x38c162875302be) (w 0x167454e82c7016a 0x77c0f1807b0b32 0xc4c18881b300aa 0x1f7c07681a30086))) (q (q (w 0x204a02ac1570406 0x205c408881b0d62 0x299c2428b6680f7 0x47c57640b596c6) (w 0x9fe0ad898083c7 0x240c5b1897514cd 0xe043018d28853f 0x11062f882be876b)) (q (w 0x5222f8c00712d9 0x47c345c08f01c6 0x1d4e17484408e73 0x18fc0a4481b82ee) (w 0x20ae1108d9e904f 0x9ba056c0170159 0x1416f426f8b36 0x22e627a8b6285bf)))))) (q (q (q (q (q (w 0x2dfa474c00514c1 0x19b436d49198cce 0x1b6e1b1889c8cdb 0x80a44ec57b1195) (w 0xe427948cb9422 0x25164a289ac89e7 0x2572489c0031225 0xe43bb4953800e)) (q (w 0x25661ae8aaa8eef 0x80a4aec9690405 0x233410148eb91d6 0x1c7e6f2871e919b) (w 0x1f5246ac38111a9 0xe434047d58cca 0x25a601c89b08d03 0x1a23cbc6650f2d))) (q (q (w 0xd742c140698cd2 0x218608d88608b07 0x35924b6c5890cad 0x2d0449d497586ba) (w 0x26061ae8d689277 0x2632062c6250189 0xd74570466b8cd6 0xd94021836c86bb)) (q (w 0x19a633489ce86db 0x25a21b1c3630d19 0xb8c69e46678cce 0x25a60918b428d1b) (w 0x2bea4c6c1171371 0x17e406249a781c2 0x26b62a98516818b 0x5724d8c5a10fbd)))) (q (q (q (w 0xcac63b49b98686 0x15cc4d58200939f 0x184430986f09423 0x194423b8577009a) (w 0x169405a8b67161e 0x20cc423838d081e 0x13642589371172 0x137c2e083d11831)) (q (w 0xc0c0ae80f70ab6 0x195c18d834d06ea 0x1c0438986870346 0x1b3c0ae40b58e1e) (w 0x18462c5864b08ef 0x1a1c06980f70605 0x2424c8713016a 0xafc16080cf02ee))) (q (q (w 0xc6c1a6837302ba 0x113c2ea86110cae 0x68c2cb8847071a 0x1c445f58124816b) (w 0x93c18d82ff0dae 0x146405a85db0caa 0x1346a086090b36 0x211c1c6844f1006)) (q (w 0x24dc28b81a31066 0x1a7a026c597008a 0xc6c1a7857719c2 0x282c32a86511006) (w 0x8042908420816b 0x4dc0a787af00ea 0x1b5447287010eba 0x14643e381010606))))) (q (q (q (q (w 0x2bd418d834f1006 0x1d9405a86110cae 0x166c59e87df1a82 0x11432e81a3081e) (w 0x20ec2cb88471042 0x40453a8136816b 0x200c3e3826113c6 0xd2c19f834f02ba)) (q (w 0x1e1a069c1a30636 0x325c3c68613924a 0x34c367815d05c2 0x2d4632884b161e) (w 0x2d62cb88211076 0x1b741708613192d 0x195c32a8b330c22 0x34e2cb81a3081e))) (q (q (w 0x128c2db81a1079d 0x36cc2ad89e9093e 0x13414f845f173a 0x68c20788b914ce) (w 0x5741b9833f0b2e 0x24e4069834b069a 0x136232804c8343 0x251447a8177014d)) (q (w 0xcfc0d0804d09ba 0xd2c1a6815d06e6 0x2084022893901a6 0x11405a8938809b) (w 0x145c45a404d809a 0xcfc0d1840f0c0e 0x34e0a78dd0816b 0x27c431585771b21)))) (q (q (q (w 0x7f442586b30a26 0xbe428b85191a82 0xb840ac8597108e 0x1ebc03a82130696) (w 0x68c4108c93048e 0x11432e859b0fbe 0x19ec40141a1946e 0x68651b859b0342)) (q (w 0x208419f80b508ed 0x2d60d08a370b2e 0x1ebc21680750cb5 0x188429d814f0416) (w 0x1c3c38487010ef2 0x20cc5f5838d024a 0x17942f189c9089e 0x52214fc34d1756))) (q (q (w 0x53c0338047023a 0x13d427c829f056e 0x8f43ef88470346 0x145c548834d0b16) (w 0x166c05a804d0b2e 0x1140ae8da7058e 0x28dc41081a1109a 0x10dc2008ab2808f)) (q (w 0x1414023814d0a02 0x574548823d0b16 0x11428b81a1009a 0x28dc2cb8821109a) (w 0x20ec3b288aa808f 0xf4c017852480cf 0xc0c20e851301fa 0x1cc438180cf1096))))))) (q (q (q (q (q (q (w 0xb042ed88db0d26 0x93c35986b50d72 0x57c03a84d70402 0xf1c57381b10f5e) (w 0x240c2ad85c1085a 0x19343e3806709e2 0x90c18d834f14da 0x146402382e50d9e)) (q (w 0x1f7c05a88030a2e 0x165c32e88470b36 0x139451b80451042 0x68c207884d009a) (w 0x1166e68302805f 0x1102023c63711b1 0x2ed40ff8cab02be 0x24c1bc87df0426))) (q (q (w 0x197401782e7069a 0x213a026c15702b6 0x159c32d40678cca 0x8ec02686b90e06) (w 0xbc0d1840f00ce 0xb9c1d4404d8a36 0x125205ac159005e 0x301c06786a90962)) (q (w 0x68601782e70586 0x2a140ce82070495 0xa7e01782e70882 0x7fa170c68d02b9) (w 0x57c0b987df10ce 0x1aec386829f0342 0x159c32d87050dfe 0x68c1c6865d081e)))) (q (q (q (w 0xbc28d82e102b2 0x1360268067029e 0x6862a98633050d 0xb9c0ae8847053e) (w 0xb9c0d04287805e 0x211c54281a1805e 0xb9c0ae82870482 0x2f7c32c4241805e)) (q (w 0xbc1738d5d097a 0x2fa41a5868d0aa2 0x9040ac86051706 0x906248802f05ce) (w 0x19a05ac1a10169 0x261a033c04d0482 0xbe42208b490302 0x11c2120c02f05ce))) (q (q (w 0x23d41da84e30f02 0x159c20e83d10eca 0xbc17381a3081e 0x7fc35c87030302) (w 0x211c1208c0702be 0x378c10981df1152 0xd3404983790fbe 0x134248865d0476)) (q (w 0xb9c033815702b6 0x136332884f005e 0x7a46ab88a91319 0x20cc542833f053e) (w 0xb9c220814f155a 0x2dd46f94067805e 0x24c0f488a9173a 0xb040d1840f02b6))))) (q (q (q (q (w 0x90601782e701ce 0x904125817f05c1 0xb0c0a78375033a 0x90601782e701ce) (w 0x5cc6eb81f11939 0xd340ae81a102ee 0xb0c1208b6f1926 0x68c207814f01ce)) (q (w 0x2ab4419802f05ce 0x136026806703e3 0x24c11d8bed0fbd 0x19e01782e70346) (w 0x982120cc0d0585 0xb9c0d085171b72 0x1f7c420824b805e 0x19c0a787af00ea))) (q (q (w 0x124401781a3109e 0x19ea0f8c66503e2 0x6745ae815d013a 0x213c542833f00ce) (w 0x199402681f10882 0x1eca026c02f05ce 0x904125406780ea 0x68428b826102e6)) (q (w 0xbc173809302ba 0x68c20785a2813b 0x13442441a18342 0xde46f188a8809b) (w 0xd34049823b180e 0x1e0c173815b02ae 0x6840ae41f1805e 0x686017878303e2)))) (q (q (q (w 0xbc58d853116dd 0x1ebc433841883e3 0x906472814f0477 0x212440180390e46) (w 0x1343ef81a102be 0xbc1738a851926 0x324c542809d0346 0xba04ec02f05ce)) (q (w 0x2d604e80b510fa 0x1f740d040d381a6 0x1f7c401803901a6 0x274109804d016a) (w 0x11040ce8278816b 0x2d4017809d05ce 0x364c61b81810012 0x11040ce82070cf6))) (q (q (w 0xcfc04e802f05ce 0x110410385a3016a 0x68c207809d016a 0x8ea04ec02f05ce) (w 0x12ac47287c702a2 0x2ecc401803911ee 0x68c0ad8157149e 0x2743ef884f1092)) (q (w 0xbc173815f009a 0x2a745458d34816b 0x34e04e802f05ce 0x5dc5278af30011) (w 0xb9c05a80d302b2 0x182205ac09d005e 0x5dc52780090a2e 0xbc173809d02b2)))))) (q (q (q (q (q (w 0xe412088f681a7 0x2a7457c81a19006 0x57c05a883b01a6 0x21240d1802f05ce) (w 0x29c04e87df109e 0x29a05ac02f05ce 0x682069c02f05ce 0x213c42481a304e2)) (q (w 0x2bc40af809d0fbe 0x2d406981810012 0x18ba05ac02f05ce 0x98414b8ab5157e) (w 0x167c04e82e71bd2 0xbc3c18b3b016a 0x24344718b6e81a7 0x16ec3c182e7195e))) (q (q (w 0xbc05a859f01a6 0x2cec16180b70012 0x33e2069c02f05ce 0x5f4004802f05ce) (w 0x2d42cf851701a6 0x293c5fb8a448343 0x34c05a859f0342 0x2d601782e7013a)) (q (w 0x1e2446d892d0b91 0x1f1c01c8cad0d32 0x213c401884b1076 0x34e0a6809d009a) (w 0xa6c0d0cb9f1489 0x103c07382c10586 0xc01782e70346 0x12ac3e34241816a)))) (q (q (q (w 0x53442788031076 0x34e04e804d01a6 0x113c5668ab109b5 0x33c50a84990962) (w 0x106c03583d10292 0x1c043c4870d0cb6 0xe343918d15157a 0x1f1c419832d0072)) (q (w 0x213c40188470ace 0x274026802f1092 0x2d408e81a3081e 0x34e0a680d30482) (w 0x7c2120c7250821 0xcc0b9830f06ea 0x110404e891f0396 0x2d408d802f05ce))) (q (q (w 0x68c20780d30b46 0x219c21a4033829e 0x2124427814f01a7 0x2740d1840f0fbe) (w 0xcc2cf802f0f06 0x68c20780d28497 0x5fc3ef884f1092 0x34e04e80330496)) (q (w 0x3e427685c704c5 0x2b5c63e8a130c82 0x236c4f889050dde 0x1dac0fd4261865a) (w 0x30a40de82610d66 0xe406981510f8e 0xbc30782a31006 0x1f7c427884902be))))) (q (q (q (q (w 0x134019824b02fe 0x1d437d40d3813a 0x21843d785670eca 0xc0d1840f029e) (w 0x1f7c4278c291092 0x84c026809d02fe 0x5e40f885d30af6 0x2d401780330496)) (q (w 0x1e1c2e0403381a6 0xdfc66285970b2a 0xbc019801705ce 0x27616b802e809b) (w 0x18bc02684890135 0xb0404e871f1776 0x11042a58cbd07ca 0xcc017801705ce))) (q (q (w 0x145c6e284bc8137 0x334c0ab8597009a 0x2d1c14c84890942 0xb040128bbb0c5e) (w 0xb9c5b78033002e 0x53c26b4025805e 0x7cc0d18025049e 0xe40178b6f0636)) (q (w 0x9604d815f1006 0xbc17385970f0d 0x2c3c292404d8066 0x212c67f853b108e) (w 0xaec54582970b5a 0x7fc35a8731009a 0x200c3d7803900ea 0x68c0f9809b05ce)))) (q (q (q (w 0x574123821302be 0x94019823d0486 0x90c5454025805e 0x462026c033047a) (w 0x7ac423805b071a 0xd54419859703c2 0x5340a080e7028a 0x2b5c36a8701014e)) (q (w 0x9ac0268b6f0636 0xb9c1618b3b049e 0x1ebc03a809b1006 0xbc0198017029e) (w 0x26ca026c1a3004a 0x84c423843b0c76 0x301c425837911de 0x93c173804d1b66))) (q (q (w 0x26c40180391676 0x213c0a787af00ea 0x940178033002e 0x960198c910346) (w 0x19244c981f9128d 0xce2fd8cb2805f 0x178a026c2dd1015 0x2a8202dc46904ee)) (q (w 0x14c1f5409b833a 0x20940898688813b 0x57205acaad1076 0x34e68c8a4d03da) (w 0x216a08cca4b0fcd 0x5163f9881905a2 0x54668c81ed1499 0x4da0cec5670839))))))))) (q (q (q (q (q (q (q (q (w 0xccc40641a3837a 0x4920f5c9490f7a 0x4d427141f1871a 0x2fac24b413589be) (w 0x3643f841f98e22 0x1e92123c1f1092e 0x28343c9424b8296 0x2c944b6838484c3)) (q (w 0x9ae380842084c7 0x2962143c5790fa5 0x1dfc2f5429f8bf2 0x6f44f042d78086) (w 0xb9614f815c85c3 0x10c1b5866d0289 0xc3e219849285cf 0x216441f86b110a1))) (q (q (w 0x8842d843a9906e 0x14bc5908648876b 0x5b429443c788ae 0x170c51943e58722) (w 0x30740da86748833 0xd8a0dac2c9059a 0x2c220ddc1bb00ee 0xfdc2b740db81b6)) (q (w 0x64429243ef87de 0xa7c5be41918332 0x34b21fbcd190d52 0x3634318443589f6) (w 0x3d438b818488d3 0x3dc3b287ef1076 0xc542844477849e 0x5740f6895708ee)))) (q (q (q (w 0xbb41758cf7058e 0x57419e831088ef 0xbac67b84770a12 0x3544c7447785da) (w 0x93c15682b30596 0x3ec0d981b70632 0x15cc0c680f701fe 0x1b3438a895b0a16)) (q (w 0x3d43b2815d0f8e 0x1e243f7883b104a 0x179432383550f22 0x18bc18d829903da) (w 0x15dc4ab847706f2 0x7cc2d185b50b72 0x1e2416d864481f7 0x255c07d80431a2a))) (q (q (w 0x15241a940fb8aee 0x7b66a081511a32 0x14021a9c5131009 0x19542ec848309a6) (w 0x124e0de86da88ef 0x2af42b687311aa5 0xe34392842106c6 0xfde0a883f68943)) (q (w 0x4dc020838f0dd5 0xfbc1d7845b08a6 0x1e14289850b0842 0x1d7438083d50c6e) (w 0xe3e360871d0e46 0x30c21d7c33b1b09 0x100426c43ef8676 0x235c232844718ba))))) (q (q (q (q (w 0x114e34382fe888f 0x2d2a255c0251029 0x136608f84d781c6 0xbda26dc40f01d9) (w 0xb1416181ab04ce 0x26c2276c0250056 0x10c0898849076a 0x2c3c62d4519804a)) (q (w 0x36ec5b645259092 0x14c453d8a628a63 0xccc3e4454b8fbe 0x9c3f0455b90ae) (w 0x168450645678856 0x16642078203049a 0xb1c25580250086 0xdfc1e283968adf))) (q (q (w 0x206c2b043978006 0xe5e65783970abe 0xa24000c0a90001 0x16742cc83968153) (w 0x20e2144c4d90ade 0xe5e3d587c30916 0x306c42284c70f89 0x80c1e6824c8917)) (q (w 0x103c25580250086 0x1a62263c9b1058e 0x312c329402f805e 0x179422d83971322) (w 0x17342e884d7021a 0x144c0c8831b0516 0x20d4418867314c6 0x1f7c255800b0f56)))) (q (q (q (w 0xea4391875d1112 0x80c2d086991326 0x13642ce80250086 0x159a1cbc40f01da) (w 0xc6c32a83fd089a 0x24426b810d14c6 0x159c00f87e087fb 0x18f43178862803f)) (q (w 0x7c21685b100d2 0x298c245855b07a2 0xff426b810d01ee 0xa241cb802f0bca) (w 0x12ac50687df098e 0x34543aa86c10e3a 0x168434c89930752 0x167401280430406))) (q (q (w 0x212c20780ed09b2 0x2b2a00fc40f01da 0x1664263801f049e 0xa26506824c803f) (w 0xb7442688771091 0x211c5f584ab109a 0x13b21cbc5990fbe 0xe5c0c083a101c6)) (q (w 0xe5e2d0801f010a 0x152c1f48c031581 0x180c1d488990856 0x34d45228993068e) (w 0x103c10185990d32 0xc25580250086 0x136454b801f010a 0x110465e801b1976)))))) (q (q (q (q (q (w 0xe5c40d8a9d049e 0x93c45183a88037 0x1a644c98d130dce 0x94021840f0406) (w 0x12ac2cc87df04e6 0x7e00d82c709b2 0x7c68b831b00a9 0x6c16382e302ba)) (q (w 0x206c25580250086 0x16741cb840f0406 0x1d24142401b8b42 0x18d4318853b052e) (w 0x1f7c00d80250086 0x2a742cc840f0406 0x213a00fc59d0b42 0x15640188491296))) (q (q (w 0x21625e8b4502c9 0x18bc14b874900a9 0x2a7400f80850792 0x16843ef801b0956) (w 0x186200fc5990b3a 0x93411088070296 0x9402182891a2e 0x12ac00f82c70fbe)) (q (w 0x103c10185a10036 0xba4053401b8b32 0x6e001801b02ee 0x37da00fc711092d) (w 0x1463740858aca 0xb045578dc282cb 0x16642ce8003014e 0x18a415a8182814f)))) (q (q (q (w 0x167404880a7135e 0x3a4516839f09b6 0xb02053c5390976 0x3a451682c30342) (w 0x15ca0c1c5990b3a 0xb1c0de89190e82 0x60c401884f0226 0xffc5eb80ed149a)) (q (w 0x31141e88bcb07ba 0x28b42cc80051132 0x2de425d80e9190e 0x103c2d087df0a72) (w 0x140538bd68307 0x60c0748a2d0a72 0x179432a8518814f 0x21a4452831b0eaa))) (q (q (w 0x144c1308d15085a 0x11941ee884b0856 0x16640128043014e 0x2de41cf859d108e) (w 0x103c10185a10a72 0x60c0748a2d089e 0x6e255801b0122 0x342c05e80b90e4d)) (q (w 0x23e2053c27314ba 0x36fc54740bd98a6 0x10cc03a86368307 0xe0425c816e8343) (w 0x2745ff840c82df 0xe9c3ad87ae813b 0xe1401984a4850b 0x167c3af403396f2))))) (q (q (q (q (w 0x18c5f58060856b 0x247418c80cf049e 0xd6408681cb1486 0x82456f815c80c3) (w 0x2e245f58be505c6 0x212c574827104d2 0x23c03580091066 0x80c20787270292)) (q (w 0x130415a806106b2 0x18456e8b2b021a 0x18626082b51656 0x248c03082b5108d) (w 0x232c641892e80c3 0xe7e2cd8848872f 0x27c43988887156d 0x1ba437e86ff0e7a))) (q (q (w 0x1ac25984b50842 0x13a428981490896 0xe3422b839709ce 0xb121cbc20307aa) (w 0xaec5ec43a1942e 0x72c08d857f0632 0x18e456e80e30116 0x8240a443a980c2)) (q (w 0xc646a7897d057a 0x29ac1d042bd94d6 0xea431c8061057a 0x166c46f8848857b) (w 0xccc275820301ee 0xaf40478149102a 0xe5c3e642bd8752 0x1f241ac87c30e4e)))) (q (q (q (w 0xf42f68000872f 0x4dc24c85cb0ba2 0x1d7438689650842 0x126c38d87190e02) (w 0x1f3422b83d50a26 0x246c005817d147e 0x1f0c1c6839701ee 0xea448f82bd0f92)) (q (w 0xd6c101803906b2 0x248c03082b5102a 0x1ada000c75f1656 0xaf60008061804a) (w 0x6121acc67f083d 0x1c540e18409015e 0x75c3aa807300de 0x269450c88eb12ba))) (q (q (w 0xe461487af07aa 0x5344ab82bd03e6 0x53c2d283a70982 0x431c8203081e) (w 0x1220c2c21300e7 0x1d7439588870a3a 0x16941d382bd0e02 0x4101840f029e)) (q (w 0x35401680ee872f 0x3fc09483350cde 0x142c2048645015e 0xe5c34a871b0f1e) (w 0x1f1c3f78073045a 0x19741ea85790f5e 0x5344ab814f0406 0x13040008639004a))))))) (q (q (q (q (q (q (w 0xf405781c281ab 0x142c20485730022 0x1c544ad82270c6e 0x1d543d780731256) (w 0xf542bc8287099e 0xaf40f9865d0072 0xe9c260814d12ae 0x80c207814f0b4a)) (q (w 0x1912039c0010c72 0x15e41cb878f1576 0x197403980d5058e 0x431c814d12ae) (w 0x282000c1850982 0xe7c15e402d805a 0x220442640018002 0x1dd42f940738fde))) (q (q (w 0x220c5e285c70143 0x1d742bc81ef0ae2 0x1634689868711ee 0x28206ac0390646) (w 0x16ba050c039178a 0x220c06a85c71792 0x1d744aa81ef0ae2 0x11fc689868711ee)) (q (w 0xfd401c83230b1a 0x2bba077c5790cce 0xb341fa80ef076e 0x255437689350b5e) (w 0x11fc68986e711ee 0x199c01c83230b1a 0x106c26640ef8af2 0x125207fc7030ada)))) (q (q (q (w 0x117433c841f001a 0x29c426180af07b6 0x14fc42a80ff0ba2 0x1c0c37983b30772) (w 0x23dc3ae86c10e22 0x169433186991326 0xe4191858d08fe 0x202c0e085790cce)) (q (w 0x35a006c7070df2 0x341bd83f10a26 0x199c47b875d0b56 0x198c2bc80a1178a) (w 0x8940aa880b0b4a 0x10bc49f400d8456 0x96c4f6800d112a 0x3545e280a10fbe))) (q (q (w 0x344c34380ef0442 0x163423f85a50cc6 0x15e433380390646 0xb2448c400d9016) (w 0x198c68986e7001a 0x3640580390b4a 0x28616e84b51199 0x3562c587f50b81)) (q (w 0x1d8a06bcb350cad 0x5cc3a940ef896a 0xc445398b5d1986 0x6cc10840ff93ba) (w 0x6161e6843a8253 0x6cc26f8ac90629 0x15e4538857107a2 0x95c22a85d08387))))) (q (q (q (q (w 0x1d343a7866f0d5a 0x65c2d485870bea 0xecc01f801103b6 0x1aec64682010a1e) (w 0x264c39188891a26 0x144c3a383f30d32 0x7be392872a807f 0x2404a839d05bd)) (q (w 0x144c443422797aa 0x31c0998110845b 0x15dc4f742578b42 0xdee0a189d6857b) (w 0xac2c9837f0749 0x210c49d800915ea 0xe5e0a4833f061a 0x212442388cd1141))) (q (q (w 0x33c49c87ef109a 0x8440e58beb072e 0x17e40cf81ab06f6 0x20cc4ee815d0bca) (w 0x168419f8379058e 0x167c06389e70b36 0x25c41cc437b804a 0x175450543979a32)) (q (w 0xe5c17a439d92e2 0x31c1bd81c5148e 0xbd619f8379004a 0x8c40ae860113b9) (w 0xcfc17a8239046a 0xdee19f89dc85eb 0x81453942398472 0x8d40ae8239072f)))) (q (q (q (w 0x4e42cd88ac8473 0xbd411c8379004a 0x71413f4139867e 0x4e601282f50272) (w 0x1b144c98b0f0b99 0x36401287ef055e 0x103c101859d0fde 0x53c502884b004a)) (q (w 0x24444f5824f000a 0xb1c2f281c91066 0x231419f81df06f2 0x8e609c802504fe) (w 0xbd607b86b7091d 0x209443387650871 0x1f7c1d387af1092 0x47c17a865d074b))) (q (q (w 0x6cc6328139029e 0x79457a823909ca 0x25e217ac02504fe 0x3d458780d908ae) (w 0x167401287ef1076 0x103c10187df023e 0x20cc425823905ea 0x231431486270272)) (q (w 0xde40ad81e511da 0xcfc012827f03be 0x77c2fc8c8e8473 0x9fe19f8025118a) (w 0x1adc42684cb0fdd 0x369c0f488a91272 0x4e40128833150a 0x8e413f8311049e)))))) (q (q (q (q (q (w 0x14d401b41e9867e 0x50421b80090a66 0x53c3eb811b0286 0x291c09d8c3702ae) (w 0xbcc68c83990a2e 0x291c188839d03d2 0x56c0ab823904fe 0x277201bc33f004a)) (q (w 0x5c01b833f0bf2 0x8e617582a083d3 0x73a150c01706f5 0x2c0c32f8c4d000e) (w 0xcfc01282a10c0a 0x7a60f480370272 0x211c424853d00e5 0x1ce49c884d01ea))) (q (q (w 0x7a401288330fbe 0x4e401286b70272 0x20cc06c87ee8543 0xe3445f42f5804a) (w 0xac43658711092a 0x3d442387ef05aa 0xa8403087df109a 0x9441981e917d6)) (q (w 0x1fba030c2f50272 0x165c03042a1804a 0xbd606c889a80c3 0x93c42686b70995) (w 0x4e419f88330cbe 0x24e41508025006e 0x21aa01bc06103d2 0x16e40ae865f061a)))) (q (q (q (w 0x24ca030c33f0486 0x4ec5bc84770a56 0x17e44548d19080e 0xdc5a488091606) (w 0x945568939067e 0x32240d981398086 0x7a615080428277 0x7cc09d823d00c1)) (q (w 0x32240d989371692 0x1b7459b40618086 0x2cf40888b2f1416 0x1845428c690b32) (w 0x10145a487d70282 0x9449b833f006e 0x10c644813b0366 0x1b241c3826a80c3))) (q (q (w 0x25bc00482ad135e 0x50408d8379058e 0x9432e83090286 0x9ae1278043029e) (w 0x2a1a066c0cd0291 0x175406680e50316 0x156444b862f0976 0x291c18a815d06e6)) (q (w 0xfbc2cb814f004a 0x9aa0c5c0430b32 0x1d40c5811f0eca 0x1664423882502d2) (w 0x6cc0f4859704ee 0x53c3d78c8903e6 0x9ae03080430276 0x941848c6906f1))))) (q (q (q (q (w 0x291c0ae42a18086 0xa841bdc0431846 0x32240d9826b14fe 0x9ae021813b00c2) (w 0x12f41bf83c31bf5 0x156444b862f0912 0xc54523837b06e6 0x1082150c043002e)) (q (w 0x1d41c682ad0726 0xb1c423882502d2 0xde42cb85990eca 0x20cc1508309023e) (w 0x7a432e824f04d6 0x53c3d78c890366 0x9ae021813b00c2 0x213c21680fb0b81))) (q (q (w 0x534012865d083a 0x156408f87650b2e 0xfbc188833d02ba 0xc642cc882500ea) (w 0x1ebc64481b304d6 0x4ec0308017029e 0x4c43e340fb8086 0x2c07d87050d42)) (q (w 0x5744ab818d0012 0x3dc08b811f0236 0xc4418c831b067a 0x53464481b307de) (w 0x18400b814f0f5e 0x3ee13580430276 0xaca098c5450085 0x41c0ae437b9906)))) (q (q (q (w 0x1841358377047a 0x3222083c13b0086 0x90c083439396aa 0x41e09d804304d6) (w 0xdd409880fb14fd 0x184021813b1912 0x184083839280c3 0x1b6c4378d9480c3)) (q (w 0x1cea083ca4101f7 0x7a4083884b0b7a 0xbac14b8cff108e 0x90c109893702ba) (w 0xab2083c043047a 0x7ec35a88d31342 0x5c3f782130cba 0x104a09dc043004a))) (q (q (w 0x93c09d826b82d2 0x9403081070fde 0x4ee55681078086 0x2c0c62680071b75) (w 0x10c0128bfd1012 0x202413d43938fca 0x9449c87e50726 0x4ec08381f30086)) (q (w 0x4ee03a89c6820f 0x1b2447283938402 0x211c4128169055a 0x1fbc32e85970b32) (w 0x93c0308043004a 0x41c0218379058e 0x20cc5bc84a8873b 0x1d2c36682af01b2)))))))) (q (q (q (q (q (w 0x2fc1cc85110ae2 0x33dc09c8c9b1186 0x346445484070aee 0xa4c163824f0cba) (w 0x24e417680250fde 0x18a425443a98086 0x2a540ae863f118a 0x9ec13e879f006e)) (q (w 0xe7449c82ed0752 0xde41498061004a 0x147a1cec1070086 0x166455643a9870e) (w 0x53c3d78075104a 0x260a1dbc39d0086 0x7a41db826b0cba 0x10c1bc82c7155a))) (q (q (w 0xe74083824f00c2 0x18cc4d68398820f 0x145c4de815c84d7 0x2fc2fc8399073b) (w 0xcfc1a68bd304f6 0x10c0128939155a 0xdec279427b852a 0x165c423816906f7)) (q (w 0x2ec17f86d311a6 0xcfc5e987ef1006 0xc6c12780250cba 0x19741bd43b78086) (w 0x200c05d82ff124e 0x93c021802517a6 0xa821bdc1e90636 0x4c41218a7f0316)))) (q (q (q (w 0x5a41bd83070612 0x24dc0f48597108e 0x10c083827b076e 0x20ea083c06103e6) (w 0x27244ab87650812 0x24b438682471066 0x113c10086b30d6a 0x1ebc2f184b100ea)) (q (w 0x53453f8897104a 0x9432e8599029e 0x10c49b810700c2 0x146c28b81e902d2) (w 0x27242cc85088317 0x3f40794247820e 0x126416983910f8e 0x234c38683030562))) (q (q (w 0x80435986b511b6 0x3640b4865d09e6 0xc1e03a88be8543 0x75412388330542) (w 0x176c22785fd02ba 0x7a408380610bc6 0x200c0c5851b0a2e 0x10c0a787af029a)) (q (w 0x62c098831b126e 0x96c18384f28543 0x53c3d782a11096 0x7a40b4831b0086) (w 0x104c0c581311006 0x4bc32f88028263 0x41c31782a18bca 0x1cec425851302b6))))) (q (q (q (w 0x84c0f98597108e 0x4c449b82eb06f2 0xdee03081e90086 0x177c24080b30191) (w 0x212c2fe8d0f0472 0x211c1bd853b01f6 0xde410985970a2e 0x41c03082eb029a)) (q (w 0x4c402181e9126e 0xbae08385da8167 0x1c403680d11671 0x80415882ad00db) (w 0x86c39b86bb0d9a 0xbac42580fb1b2a 0xde43d782c70c4e 0x5a40ea823d029e))) (w 0x156428b884702ba 0x18432e853b0a9e 0x4c402181e9126e 0x2eb8166)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(6,74960263567918360487796791),(9,10847144907794660253719),(11,139104932995265),(13,136903090692231),(15,1932092624492707862),(18,1581239),(22,10035389107502116380679),(23,4908912642392955575482632607612978),(25,75264598429080214484648136),(27,139102583791803),(28,516155),(31,21270163236108662838164513141180153894),(33,1572993),(34,777502513860601809037712285722),(35,100953792421997814362005518),(36,1433702),(38,1116994966531817529),(39,9150688575523980214422),(42,1135039059975479343),(45,1094498968694907027),(46,15717511525130361974661126),(47,1666395641519857714),(48,8657428523),(49,1121499123834839191),(51,8855085735304879267855),(52,4464621029225822404656),(54,2332613293239801882793998857412623),(57,74962256289190365108879407),(61,916148777569752264776211759154),(65,788223404620783751),(66,72544146400066922349740170),(73,1139516820946280621),(75,950362337122140307),(76,1072111691360620170398830813226),(77,100617193595030),(78,39216688545572550490183228107072340111),(80,36574175471421785631088662),(83,8966135553199758074039),(84,35363220289262872636243974),(86,1139547611097399374),(88,8929210537653239644331),(89,1135039609396273199),(90,9298239996920775295018),(94,7895751462878636916796),(96,14429921343),(97,198094285300995604837313069070),(98,5132066197918740406717715165331656),(99,1859759),(101,116562393989269),(102,8486470663288825004182),(105,9335174031209676570792),(106,626472924402940925382088851629),(107,9335043406478376927403),(109,93694961032858202682998803),(118,133603213631566),(119,1540297598853234743),(121,17833685210871661313736710),(122,126456051392551),(125,34760454700588921770074154),(127,5132048865245372736234918402949290),(129,1824007880823758854),(130,626472924366146531820909822121),(131,12013543471),(133,105563519320203),(136,1094496220117393614),(137,16913399917),(138,8080516178031825715357),(140,9150449853955188408377),(144,986401580642582675),(146,1540279456911474758),(148,792729752825872427),(150,1950091077466054670),(151,21436154476303134535663187721095340074),(152,1135039609933144111),(153,1099011914909573335),(154,8929210537655118545042),(155,1630356947285434410),(156,131953946083457),(157,106108174065679),(159,1103514964244193426),(162,9150666030035837517881),(168,1139547611231649965),(170,222104838832168),(178,8929061901823173116039),(183,9187573049875075080398),(184,50180425800181940729301195231133532202),(186,1139540462124204220),(189,297140370178339762276472905775),(193,76171477315281166639186055),(194,91282754682830180527235086),(196,41874576557865098696580131602163679366),(197,9298244473577200738351),(200,1612345298024603689),(205,9150666052579047956630),(206,100952906644960378473758734),(208,12322933998028954394641),(209,13355884112162278826031),(211,747788326140383911643862843406),(212,9187568539678109270162),(215,15637487750),(218,7870322661647908724924154431004710),(221,38689426612764127604891659),(225,940943845724080294949532082274),(230,1139543211641249949),(232,75264598406562216347639958),(233,837769589873303595),(236,4464621029226359300143),(238,68312389450507019835555954),(241,986406528444940463),(244,1056822),(245,1135009371148263485),(246,626472924476808984062875590812),(247,4722776354421503213630),(248,12618036865563303231567),(252,15828423425603966484502),(257,639039),(261,9335137996364538454189),(263,101167352111247),(267,136901546647657),(270,517290349550174368700421426912865582178348),(275,534855083633995103040919691402),(276,11806492703664235683857),(278,109412398879118454166347855),(284,75264635151416730710327444),(285,747768377314694165829284913190),(288,316946806011882599434980302862),(291,5111768931825433170127217727905839),(292,1080969475833340078),(293,102265117949968),(294,576496490592534576),(299,1099011914573996207),(304,72541969292404120854446140),(305,9335137985368885264541),(306,34456525915544702910005271),(308,842274297670394003),(309,9335174031209005514921),(311,133606837543093),(316,1139513522344231051),(317,131954080374913),(319,9335146982121907003563),(320,8929066404873044705419),(322,72543149884023192219557947),(323,1657393389933232208),(324,72541969292404120854446136),(332,136904768463029),(333,8486470663288824971398),(335,1139547611231617193),(336,22381340333988072259079611383284816592070502637610),(346,15503720511),(348,11437499272096421175334),(350,13356510112510483324975),(363,599228873072216347671039295514),(365,105563586273341),(367,8486470650642897944723),(368,576493741612064794),(370,9335174031209408135340),(371,6490985163970653630572395797905455),(373,1135039612885934127),(375,9187523502581048852648),(376,136352328261814),(378,103372086783084842277593143),(382,842269349062525062),(383,1414163272303001642),(384,1558296054712647706),(385,1414163272302936090),(386,1414162721943142426),(387,132494305402895),(391,111225898279994890541080593),(402,1139547610090455154),(410,1747465378990456861),(411,139100906021032),(412,37478951172067865624117276),(425,1035930176594927674),(428,827017094815050381677673701390),(430,1072111387911986405949902807054),(431,968389380350853254),(432,864791189852258327),(433,4722830383870988599310),(438,1441187619047702576),(446,103367400792108542871592982),(455,316947410474814931345915494414),(457,91281020179935413154431014),(458,8929174493463661822102),(459,1103484725191123119),(460,1139547611231699154),(462,9187577551823958343852),(463,1433712),(464,6899906540167461298326),(466,72543592885131078260998186),(467,131955220938833),(468,936862531476611143),(469,1035947225669755014),(470,11806781000567619043384),(471,1094480824873951386),(474,111225898279994890608189487),(477,828762948495360138),(478,963884131925835915),(479,9298140883638609731611),(483,3813556033751113162182670510907454),(486,1080969473349263407),(498,13208332681419566800903),(499,1089973376687325319),(507,1139547611231650008),(508,198465338834984),(509,6937153602761000305435512970862614),(514,1139516821147631786),(520,100949475365900790123339790),(521,1974374),(523,599232499111764944048062873743),(524,9298280541962477576307),(526,1504246261309063182),(528,1504245711217672206),(536,8080642294215360282803),(538,1139544310683238557),(539,121510666248348),(541,1360119526280519694),(542,9187573047676252905653),(544,1121499123901980838),(545,117660093063257),(547,8966104026352763650192),(548,131955422773392),(552,465521978879489530049099808910),(553,1950091627960090666),(560,1139544310817661106),(564,75264635376617605148655798),(566,4722875446807511941168),(574,7627107077052457967525339045756980),(585,11142297323721472737327),(587,1540279456911474710),(588,1540278906820018198),(589,1558295504352788506),(592,316943783107001714360000569358),(597,1499200),(603,9334894775043940892811),(612,4722645736836559159318),(618,8458366497383761163933457907425306),(624,990912328102002771),(633,2213875028714106175502),(639,4722911482202137542712),(641,138553297944732),(642,133605831188693),(645,1558296054712623130),(646,38689869442723682464489519),(647,4722645732437975711782),(658,13356577748428644048970),(659,864787346192810134),(661,1908963),(662,9298086840439994327101),(663,38689869393186286123597850),(664,62870562857093628412641416),(667,1040449725516800150),(675,84672462856331),(676,9335174031210079281335),(682,139102919409821),(686,12322933991431280402446),(692,1441214007528054831),(701,1094478076094898315),(703,6936818045462168944774),(705,38688024574640084908064806),(706,1932092074401251350),(710,563013732679532604),(729,36271648864106050285371436),(738,131953073455153),(756,1139531116342124698),(759,968374536943911051),(760,9335038892432046801043),(762,37480832969660159670714408),(771,9335169527061702738093),(773,9298262528113656627335),(779,4722875425365827190831),(780,8855301932278463569979),(782,1562799103845982278),(783,134702188298408),(789,1630362445313171503),(793,1139547611231748280),(795,1504252308690165774),(804,4722888963653842223154),(813,12322888959833724805134),(815,846779546229653676),(816,76473708774696118665044150),(819,563009333223759931),(820,4464621029226359275576),(821,1042418959786412277015595376678),(822,1441214007528095791),(823,213856219643910),(824,2941243),(825,576496490189807633),(826,213308745809960),(827,76473561092630749182853276),(828,222652312666118),(830,224853617901608),(832,35738087718941),(833,9187577558973267247304),(834,284752808613717738307371589654),(835,3547451),(837,100617059254407),(838,76473745650164369345388712),(839,3514641),(840,37783101236989371926052878),(843,3514649),(844,27918336062),(845,4722830383871055749134),(846,79172421165135),(849,220455571390504),(850,3187043),(851,162181455118376),(853,599232500292500697545736077446),(855,12885418031),(856,13651108585133172252722),(859,12215238719),(861,3547439),(862,6368958884011645846577117779017768),(863,1630356946144419851),(864,28723642430),(865,8486326530506415587462),(867,96723215973956399202287664),(870,3547447),(872,576493741612089370),(876,132504036687936),(877,11142297321521979711530),(881,118207567044679),(883,3547457),(884,222656742391880),(890,9150620988537844391975),(891,12322888962033217830991),(896,3481935),(897,3514703),(902,3449175),(904,3514711),(910,3514715),(912,8966153571994233585811),(913,28455206974),(915,1094477526070411414),(918,1661884893925785638),(919,12282159190),(920,3449191),(921,136355885326525),(922,101167351947411),(924,986391135013691527),(929,1094495120404332698),(930,1121502422705283248),(931,576514633339748394),(939,9187573055923462529205),(940,102814740267142),(942,3481963),(943,12886327359),(946,14631419979),(947,576493191252271130),(949,106114549948465),(955,11806492703664504242205),(957,76170407264504506205298844),(958,121508921319568),(960,116010826260627),(962,4722780864068645937214),(965,9335174031209743958200),(966,139102986346675),(969,576496490592567344),(970,117659959222411),(971,563013732679778366),(972,38690238400125353480118301),(973,12322888955985366491143),(974,316947410474810426097557692478),(975,1089987120515678387),(976,864786795631353905),(986,1094495120403939478),(992,9187347846801613250732),(1002,4612194975767178215471),(1003,120409141239978),(1004,5132048865245557208181454417551531),(1009,8486466157489234174016),(1010,9335174031211018813617),(1019,1094502817254269129),(1023,963872582959571002),(1028,1139547611030061237),(1037,1121499123834757255),(1041,1139547611030102197),(1043,846779544618819726),(1045,8855274860648692310059),(1056,9335174029558597124264),(1057,133605830647955),(1065,13355960679953819361322),(1071,824256598410469415),(1072,73148092607368896418242694),(1074,73450766923757856256327884),(1075,95667176218673),(1076,14832836817),(1077,1139540460647653546),(1078,576493741612089391),(1080,136354877808745),(1081,986403780940742794),(1082,3449209),(1084,136354006204625),(1085,3383599),(1087,100953275899619970961244239),(1088,38690090808156165465628710),(1089,562985691509047338),(1090,100615649910926),(1092,3481959),(1093,4722884453456339779622),(1094,7121285486749288890523),(1095,59822521210098784730594229708680224808),(1096,8855473062466562695215),(1097,9334894772295564476554),(1098,563012082808258622),(1100,116562259992721),(1102,8965964399369407094918),(1103,8929206034605582499975),(1105,1441214007528063023),(1106,4722888963654916128830),(1107,8486322008206566809616),(1108,1139547611231781052),(1111,1094477525801844870),(1112,118209782169742),(1113,11437526296992653131814),(1115,1094484123408851079),(1117,13423141001),(1118,118211527385238),(1119,1974350),(1120,4612194968620151210001),(1121,837771247731761298),(1122,139104596893867),(1123,120410416005259),(1124,1139547611231568050),(1127,11806492703664571375664),(1128,9335169526508725649581),(1129,3449143),(1130,1035949424760234190),(1131,1094495120404390089),(1133,3416379),(1134,1139543209829384365),(1136,842270998598467723),(1138,3481903),(1139,133055739748507),(1140,8486488680436113793171),(1142,9335169527061367193780),(1144,9597206574),(1145,9187446939189568438456),(1146,14698111110),(1149,79169199677487),(1150,1695856),(1151,9298276039463032791218),(1152,75264635367604908268863694),(1153,139103053766856),(1155,563012082405433386),(1156,136352327213111),(1157,136352328237113),(1158,106114953126063),(1159,869297544769192109),(1160,1139516821147631770),(1161,1094492919501873291),(1162,120409073827982),(1163,113809252540550),(1164,1441220604597854264),(1165,12550627462),(1166,96217603424395),(1167,102816082477195),(1168,12214345791),(1169,12886392895),(1170,1085473625686343855),(1172,1139547611231699122),(1173,3383631),(1174,3416411),(1176,8965959888621007880326),(1177,1139547611231748312),(1178,563012081197498416),(1179,16913465473),(1180,16644964481),(1182,74960485199096212155089038),(1184,828762946817646734),(1185,11745247375),(1186,120960977617035),(1189,563012080190840879),(1190,8486340029205837258813),(1191,1558295504352829466),(1192,13208413754460270542886),(1193,9334894775044343546003),(1194,3481969),(1195,138553096110173),(1196,11142342363015744405542),(1199,4722884453456608215082),(1200,11806492703664302841873),(1201,102816283992218),(1202,3449203),(1203,1094502817254269082),(1204,8929210537654111821963),(1205,986406528444915883),(1209,8486484158686758821927),(1210,792356585258722914493996171311),(1211,136352328261805),(1213,14429642890),(1215,1035927977571672118),(1216,792357796324418884869007278127),(1218,995415378779332754),(1219,10402971706),(1220,842270998531358858),(1221,1139544858761191562),(1223,1918659564040838266886),(1224,1918673076490464280582),(1225,3416435),(1226,842274847292006575),(1227,1139527816330961034),(1228,11142112676136213594126),(1229,139104597278893),(1230,856720401243530424248489656346),(1231,34760417735058025800417318),(1232,16643465271),(1233,833262149740863630),(1235,8486470661088258408595),(1236,284744949599716521441556217878),(1237,2973999),(1238,136904835883177),(1240,1695790),(1242,8486484144393913065499),(1243,120960977617083),(1244,1139514622124327080),(1245,128107534688406),(1247,10335928343),(1248,134156727500975),(1249,13208332681418425950255),(1250,31131758528153741401669642),(1252,1094498968963571890),(1253,118209245298823),(1254,11806461178466844139537),(1255,14020102025498824499245),(1256,810745251451175057),(1257,38689426666822717974110270),(1258,916185046192899940987576410210),(1260,986406529451647123),(1261,1117027414004408500),(1262,1139544862250991788),(1263,990912328974688403),(1266,4722776346173823598621),(1267,1139544311555645621),(1270,11585073225236054728730),(1272,3416427),(1273,968376735967191175),(1274,1103514963975757970),(1275,1139543211641364653),(1276,66499000721098818089771142),(1277,4722875425365827223569),(1278,968374537145409671),(1279,120409074057386),(1280,13892731023),(1281,806229005225246854),(1283,9335151499467107565724),(1284,1139513522210095274),(1287,1080943079768596527),(1288,32643727526966914969813006),(1289,1711436585461579836),(1290,38689426653311919024750614),(1292,1657393389933035568),(1293,7084252354570109820987),(1294,118211594215559),(1295,995413729243398294),(1296,981890284097585215),(1298,1135012671428460607),(1299,120410617782426),(1300,1099011912359174291),(1303,13577312602188029632529),(1304,864793387331870763),(1306,1035933475129811008),(1308,1017933926738837618),(1309,842274297670394006),(1311,1094477526070509718),(1314,9187577558973266985127),(1315,869297544030929050),(1316,797207507151339576),(1318,1139547611231781084),(1319,623997044361407791257462669479),(1320,9039899997201130422428),(1321,963886330949066886),(1322,69521352181640139468365958),(1323,544997681681326127),(1325,118211594494102),(1327,9298276032309361516649),(1329,62126769537071),(1330,316946806196318507278103183408),(1331,990912328639299788),(1332,11806479192865823457309),(1333,842273747645841542),(1335,120409141239986),(1336,1630371792168960074),(1339,4722884429816101527578),(1340,1099011914909311159),(1342,1139531114798727325),(1343,1121529364297031849),(1344,1433678),(1345,113809789468811),(1346,1139516821147680944),(1348,16643530809),(1350,9150688562879261024410),(1351,118761685926023),(1353,8486475169637500305608),(1357,8855473083357954695207),(1358,8486331036855090659496),(1359,13208413754460270772294),(1362,8929210537655454359691),(1363,1121529913046130869),(1366,16913399937),(1369,74962293209714411527602344),(1374,28186771518),(1377,9187523502581048852617),(1378,62266099870727869073277062),(1383,133605831123122),(1386,139100771729565),(1387,1414163272303001647),(1388,8855486620552029077654),(1389,100615448510598),(1390,12282159242),(1393,7600635069704280981530),(1394,95669055742095),(1395,132505379938449),(1397,139100771664029),(1402,1139540462862344379),(1403,1040449725516931207),(1406,9187460452737296728210),(1409,8929070911221921120426),(1410,127248630037924704332562482),(1411,136902151184556),(1414,916148777569752264777151397938),(1415,15435980899),(1416,103911432658991),(1417,120960977551547),(1418,1139544862251253964),(1419,9335174027361318961352),(1420,93696215650149293718151206),(1422,68723839295536),(1423,1035943925054292115),(1425,963870386151342219),(1426,139103053611165),(1427,16644776141),(1428,13429788193594314154028),(1429,1523775),(1430,8929206035155875692742),(1431,1139544311555875029),(1432,1139544311555596466),(1435,1117010919316668566),(1438,1974499),(1444,1139516821147566234),(1445,113809789468807),(1446,1089975025887764626),(1447,8929066404872709161106),(1448,66524816007216),(1452,116011027513491),(1453,13577366650331427512367),(1454,842273747646120104),(1455,6936818042713524256939),(1458,73148092724472930144239754),(1460,1094477526137757862),(1464,1139544862318362829),(1465,8929061901822569136274),(1467,136905572950073),(1468,136903762043084),(1469,1040450275608289415),(1472,16643727447),(1473,1139547610493149365),(1477,968376736504135827),(1479,1135041812513849533),(1481,7932942225992777425031),(1483,118211392782471),(1485,8892393620597372199057),(1488,9335174031209609765079),(1490,986403230916870298),(1492,1121529911972421813),(1496,104581381537576550012780570),(1500,9335174029561080512725),(1501,9187564044322335940742),(1502,1121523865060548665),(1503,9187568539678377894089),(1504,139101174472872),(1510,1121528812863414441),(1511,1121529913046393045),(1512,1094495119531794579),(1515,1089990971155439762),(1518,869297544769167533),(1520,12618090910408166268950),(1522,1121496924475957398),(1523,1286160),(1525,16644751449),(1526,79170139185167),(1527,9335174031760506552529),(1528,1139544312226742453),(1533,2292179711394580208817167036194830),(1534,1139544862250991793),(1537,8154397743114857177230),(1541,8597218685024632193230),(1542,76473745663672971351752855),(1543,116008611299462),(1544,116009685147786),(1547,118209513709706),(1549,12765664862997775466522),(1550,1747432393037717551),(1551,1819489987075645487),(1552,120410617757883),(1553,102816485294234),(1554,1121514518809747640),(1555,133605831155925),(1557,981904030141407378),(1559,120411087610010),(1561,1094478076094660755),(1562,1121529913046163637),(1565,11142617080943813640206),(1567,75264635363083714307678358),(1569,102814404690054),(1571,1139531116342476954),(1572,6936818041062713122950),(1574,1103514961828012178),(1575,972895730300936330),(1576,1135022565288525917),(1579,15975159617400802197518),(1584,1103488024195801264),(1585,8080520683831147503784),(1586,1139543762806513837),(1589,9298276039463032750258),(1590,6899906535768877908119),(1592,98416425255046),(1593,8966135548799832473746),(1594,101716705116304),(1596,124258908258418),(1599,73147133372170714242826386),(1600,1094498968963571893),(1602,12214345785),(1605,1139513521673158810),(1606,1612351895497400358),(1608,1974318),(1610,1121502422705234089),(1612,1892398),(1614,599232499111764944048062873734),(1615,108202698242195238399959087),(1619,842274297670393994),(1620,74055635513298410416554126),(1621,599232499111769452597506064552),(1622,27717009467),(1623,101167351849095),(1626,1932094823784374298),(1629,1094477526137757831),(1630,6899911046515666509959),(1631,76473708765672976156090523),(1638,120410617364555),(1643,9298280542513306992820),(1644,9298280542513239957673),(1646,11437499272096421175318),(1648,85768014356507),(1649,1094495120404078731),(1651,1099011912291958931),(1652,846779546028318867),(1654,8486430115490425069607),(1657,297140974715081595626671513649),(1658,6863017558368784269427),(1659,130304208887976),(1661,233653469462570),(1667,9529679895),(1669,8966135553199758000274),(1671,1121529912375124149),(1672,921139219441970303187357696050),(1673,28992077886),(1674,27717009470),(1675,576496490592567352),(1676,1139547611231649980),(1679,13872496542763753201720),(1680,9187577545777181294761),(1684,1139544860841803964),(1685,950361788171845811),(1687,1089998668676251814),(1688,1085495068377850032),(1691,139104060121269),(1693,9335174031207529119901),(1695,1139547611030003891),(1696,1139544311555612853),(1699,7261399777570449922909246547361830),(1700,103916131229862),(1702,66497856833793073716871316),(1703,76169411027718040785748122),(1706,9187451442788792991913),(1710,1121530462466654392),(1712,76473745663672971553325268),(1715,7600923328665922953231),(1717,136904768684089),(1728,1022417731935420554),(1729,13208332681419566997542),(1731,1139540462795194525),(1733,195610243976937196917075599370),(1737,98967926169768),(1738,13208386727914703872047),(1741,1139544862251032757),(1743,1080966172666880043),(1745,8855364976073895190575),(1748,9335174031759029797048),(1749,9335174015264610517173),(1753,8929075414271926919334),(1756,76473745663672971284644009),(1758,69521167673662056447795350),(1766,1135009369000632363),(1786,131956832059439),(1787,1040432681274458250),(1789,76171219011314642461261996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545692 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdee2ba85990ec9 0xac4156821b00d9 0x1aec36686db0402 0x200c537837b0e96) (w 0xde43d782c702f6 0x8f40a781690a26 0x165c0ae884703aa 0x18432e85c314fe)) (q (w 0x183c0f485a5020e 0x2cc0988043126e 0x10b403a80c280db 0x16642e088250eca) (w 0x1974537831119ee 0x5a4175810700c2 0x53c3d7823d03d2 0x4c4059818b02ba))) (q (q (w 0x91c41940c38086 0x80210dc1e901b2 0xac436488e5060e 0x1ebc16380c30436) (w 0x8f40a7814d06f2 0x5a40c5851702ba 0x7a4030865d0a36 0x212c05981310086)) (q (w 0x212a036c41300da 0x9446840b391fe 0x19c417f40c3802e 0x197a098c25b191a) (w 0x2f04021418b867e 0x91e632865e8437 0x5c175c5c311d9 0x196a183c1590086)))) (q (q (q (w 0x111c35c88330e06 0x53403a85010402 0x34c42168ae70f5e 0x12341bc81ad0b82) (w 0xc1c42586570ca6 0x5a4121840f0cba 0x943f78597108e 0x1d0c41d41ad8086)) (q (w 0x18dc07b883307a2 0x1c0c181865b083a 0x80435986b911b6 0x10b457387af00ea) (w 0x943f781690cba 0x338441d43078086 0x3dc419896706f7 0x236c3988303193e))) (q (q (w 0x943f786b30d6a 0x17041c9853b0086 0x41c32e8acf060e 0x211c0b485170486) (w 0xc6c01287ef0b2e 0x6b419f8803069e 0x10c0368061117e 0x96c09d84f28487)) (q (w 0x10c01287ef02d2 0xc0c121884a8607 0x200c18d8597108e 0x18445f81ad067e) (w 0x10a0d6c04300da 0x2fac0f8413b8276 0x20cc2f18243889e 0xf54386883b1392))))) (q (q (q (q (w 0x4ec1008a110d6a 0x22fc08380610cba 0x1fbc0b481ad0aee 0x10c012806d002e) (w 0xc0e209851b0a2e 0x144c10089ab0ae1 0x104c183c65d02d2 0x15dc181884b0276)) (q (w 0x1fbc45f8061035a 0xbca0d6c043004a 0x16fc2db83791a6e 0x5c0d6821b004a) (w 0x1782179c06d0086 0x82c0ae86010486 0x27244198c9f0a76 0xf5438687311076))) (q (q (w 0x804508884b0d6a 0x145c4238169060e 0x22fc08380610cba 0x5c0d680250fde) (w 0x165c179806d0086 0x144c15086528417 0x41c0f98597108e 0x18410980250fde)) (q (w 0x8f40ae8bf11096 0x22fc09d820b0aee 0x1b402181ad0436 0x194c630815c8487) (w 0x170c021821b18ca 0x2fc4468815c8543 0x15dc12182a11096 0x6b410d813b0416)))) (q (q (q (w 0x10c0368017004a 0xbb449c406d917e 0x4ee021837900da 0x3cc182812b05fd) (w 0xe9c0ce83d7013e 0x59c07a859d104a 0x9403687ef02c2 0x1acc46d87af0086)) (q (w 0x7f435c87030d1e 0x18432e81f310ce 0x23242328a068257 0x212c41984610bf2) (w 0x4ac15882b901b2 0x7540fe86b511a6 0x57440187c710ce 0x41c03081f30cba))) (q (q (w 0x20240a780250fde 0xb1c09d806d1272 0x2122095c04306f2 0x10c0a6812b00da) (w 0x239c0a084a88257 0x231413f86570c52 0x1014488865f03ca 0xde449c812b006e)) (q (w 0x1b408381f30086 0x4ee5af84048257 0x309421489030749 0x3644df8833095e) (w 0x1fbc49c865d019e 0x263a0d6c043004a 0x5343e380fd0652 0xabc0b081670516)))))) (q (q (q (q (q (w 0x1fbc35a88d30566 0xbfc1828043004a 0x19740fe86b311b6 0x137441d420b80c2) (w 0x5343e381ad0202 0x3dc0218377029e 0x173c22780af0416 0x212c401825b060a)) (q (w 0x9449c87ef0fca 0x236c0368bfd0bca 0x84c0fe86b31326 0x4ac09d80610cba) (w 0x4ae02181f3020e 0x4ac0d6c06d1559 0x24a429586328257 0x368a10dc84b0417))) (q (q (w 0x16742a983a706b2 0x1c040fe814f1122 0x1b540af816911ca 0x212c12d82ff09e6) (w 0x200c0ae82ed0416 0x184012865d0fde 0xcfc18d806d020e 0x4ac0d6834b069a)) (q (w 0x1b449c412b8086 0x10a095c12b035b 0x50444f420b829e 0xdc4888a6f1236) (w 0x24a4425817b100e 0x20a42ce851710a2 0x50630787b300ea 0x3ec4f885a70ae1)))) (q (q (q (w 0x1b6c42586b3161e 0x167428b88471252 0x219c3d78075104a 0x4ac083806103e6) (w 0x2ab410580250fde 0x5ee03681ad0086 0x41c1bc82c70281 0x82c01287ef0256)) (q (w 0x6b40218aad02f6 0x2c14369414180da 0x96c09882ff0a76 0xc6c19f83731006) (w 0x2a6c3f780610282 0x24a44258513004a 0x167442881070a2e 0x82c3d980751052))) (q (q (w 0x4ac0d68043155a 0x4ea098c17b00da 0x17940978807067e 0x15dc1c3842b17de) (w 0x15d42b8852907a2 0x1ad429d89f10e62 0x84c0fd80fb0d66 0x24a442585130262)) (q (w 0x167428b8a9b10a2 0x5ec3d980751052 0x6b43f78aad0416 0x9432e812b00d6) (w 0x41c03081f30086 0x17e41ce406180da 0x3ee425806d9252 0xde2083c6011b35))))) (q (q (q (q (w 0x113c00f412b8526 0x4be464884a803f 0x2932098cb070085 0x2de4082413b8222) (w 0x1f7c2cd8938820b 0x20240ae414180c2 0x1f7c0e2813882f7 0x534021413980c2)) (q (w 0x50c43f88f0835b 0x3640af88330422 0x1c0466e82b9019e 0x1fbc3b687690d9a) (w 0x1843ef8043004a 0x1734289804883f7 0xb1c2f2862903f6 0x8c42d083a70126))) (q (q (w 0x96c0a780610fbe 0x10c01280170fde 0x12e46948a068417 0x337406c88330976) (w 0x1fbc3b681fb0d9a 0x9404982c7035a 0x1f7c11885a1074e 0x53c0a0801700c2)) (q (w 0xe3441241fb8086 0x20cc06c86850487 0x194c423858f16f2 0x50401287ef0b3e) (w 0x1843ef8093058e 0x1f7c2d084b10086 0x90c291427f80c2 0x36466e86c91112)))) (q (q (q (w 0x174422784a51066 0x211c2b085130782 0x9fc316853b0b3e 0x212c12d820b03f6) (w 0x24c16388030fde 0x9464a80170b42 0x10c03087df0282 0x94063846883f7)) (q (w 0x17e402180610fbe 0x176423588c28417 0x121c50380c71382 0x7ec2fc8d190416) (w 0x24c0a081ad004a 0x6b602180610fbe 0x1a1c66e8d070609 0x144c2e6876d0d9a))) (q (q (w 0x262c10688470bca 0x22a4425825b0b3e 0x6b40d981c719ee 0x32540ad8093058e) (w 0x943f780610fbe 0x5ec02181411006 0x5c03087df192a 0x5720bdc0430282)) (q (w 0x32540bd88230272 0x50400b80610fbe 0x19744d441398086 0x1dcc16585f682f7) (w 0xe2c06786e919ba 0x16841c38825095e 0x18bc1f6853b0a46 0x22243078639020a))))))) (q (q (q (q (q (q (w 0x11ec22788d30daa 0x25942e685e50ba2 0x211c289825b0da6 0x1b442589ed0b3e) (w 0x1843ef831b04f6 0x50400b815d0262 0x10c09c834b069a 0x16841eb8824835b)) (q (w 0x1dbc33781c10aea 0x36466e82cb1a22 0x6b441983e508b2 0x1d7446989650ba2) (w 0x27b436a86d31112 0x96c307831b0c72 0x1f7c2cf88470a26 0xd34036884b00c2))) (q (q (w 0xd2c0a0801704f6 0x1db20d6c0430272 0x19d468881b908a6 0x18e40b6866f0ede) (w 0x96c0c6860f0636 0x1f7c2cf88470a26 0x574036884b00c2 0x3f41a5827b069a)) (q (w 0x5c3e381ad01f2 0x10c09c834f0282 0x19d41f2866e8383 0x5ec36681b90e6e) (w 0x63418d81c10566 0x167c423851304b6 0x212c32e80610fbe 0x3e407e827b00da)))) (q (q (q (w 0xd3c3e381ad01b2 0xd340a0801702ba 0x3f602181390696 0x3c448184b11a41) (w 0x1d7434b899313aa 0x337436486cb0d8a 0x4c407e828d0522 0x1f7c2cf88470a26)) (q (w 0x9ec036884b00c2 0x364080883b01ee 0x5741a787c7035a 0xd2c1a68141002e) (w 0x3f2078c0430272 0x1db43668cdd0596 0x36413d806d1096 0xd2c1a68141002e))) (q (q (w 0x3c207ec0430272 0x96c07e85cd0bca 0x1f7c2cf88470a26 0xd34036884b00c2) (w 0xd2c0a0801704f6 0x22036c0430272 0x289c26f846707c2 0x20cc08289cb09ea)) (q (w 0x3dc080883b00da 0x1f1c0ae859f035a 0x1f7c0a080170262 0xd2c1a7834d00c2) (w 0x200c0f480430272 0x2ab40218139067e 0x10e03087df0b36 0x10c454640619a26))))) (q (q (q (q (w 0x2fc4ff406d8266 0x10c36040f190e6 0x416021846c81fb 0x4c6453807519d9) (w 0x2092033c0671051 0x212a09cc14f17da 0x17f4425414188ca 0x636300884a82f7)) (q (w 0x212a0d6c5db1095 0x22bc42541c18bba 0x7a62eb884a838f 0xdc20fdc04306dd) (w 0x10c1b4420b8086 0x9ee2e1827c8487 0x212a13ec5c308e5 0x17fc425427f8bf2))) (q (q (w 0xa460218622851b 0x212a150c0430c35 0x170c23842ed88c6 0xc0e2e1847485e7) (w 0x212a183c46b1095 0x10c2d843298baa 0xd3e02186448697 0x19021acc0430b5d)) (q (w 0x10c32143698086 0x9ce139884a86df 0x212a13bc2771095 0x10c1b5427584ea) (w 0xdc602188ce86d7 0x27d21c5c7431095 0x170c4ed43938b86 0xede02184c8873b)))) (q (q (q (w 0x2cb21dcca3f1095 0x2cbc42543c18b86 0xf260218d148787 0x2af21edc04309fd) (w 0x10c34c43e58086 0xfb6021872287d3 0x212a1f7c0430f09 0x2b3c42543f18a0a)) (q (w 0xff6021879887eb 0x212a1ffcbcf1095 0x2f4442544059742 0x1026021879c880f) (w 0x212a209c0431959 0x170c5df441b984e 0x10a62e18c9c883f 0x2dca217cc811095))) (q (q (w 0x152442544318b86 0x111e61a884a8873 0xa02225c5c318fd 0x170c5c742818b86) (w 0x105e2e18416889b 0x222a0e8c1d11095 0x170c52744538086 0x1166619884a88ab)) (q (w 0x212a22dc0431149 0x2704425445d9452 0x118e635884a88c3 0x181a099c1331095) (w 0x32ec42544658b86 0x11ae53c884a88d3 0x212a236cb691095 0x170c65444719152)))))) (q (q (q (q (q (w 0x11d6598884a88e7 0x182a23bc0431101 0x170c65f447b8b86 0x123e2e18cd88917) (w 0x212a24ac6331095 0x31cc42544a59752 0x12d6671884a8967 0x212a25ec0430da1)) (q (w 0x1ed442544c191ae 0x131e4f3884a8987 0x212a264cce71095 0x10c43644cb8fee) (w 0x133e0218792899b 0x212a26bcd191095 0x350442544d99a76 0x139e553884a89b7))) (q (q (w 0x11f2274cd0b1095 0x10c4af447d8086 0x13ce021850e89db 0x1a6a27fc04312c1) (w 0x10c11445058086 0x1426021850c8453 0x29da286c5c31605 0x170c655450f8086)) (q (w 0x13e2e1804e8a33 0x319228ec5c31b65 0x36e4425451f8b86 0x14ce2e189688a57) (w 0x212a29cc0430ce5 0x10c2c1453f8e42 0xe562e183948a8b 0x1aaa2a4c5c3113d)))) (q (q (q (w 0x170c430454b8b86 0x156e489884a8a9f 0x212a2afc5c31549 0x44442545619086) (w 0xd8e02183628223 0x212a2b2c0430d8d 0x170c5a645678af6 0x15be432884a8adb)) (q (w 0x212a2b9c66b1095 0x170c53f457b9262 0xf9e2e183e68b07 0x34ba297c0430a5d) (w 0x170c05845878b86 0x163e2e18b648163 0xd72126c0430499 0x3584425435d8086))) (q (q (w 0xe661cc884a8b27 0x212a2cac9331095 0x343c42545a3981a 0x16b62e18c4c8b4f) (w 0x25d22d7c0430eed 0x10c50a45b18086 0x16ee02187468b6f 0x1f62137c26f1095)) (q (w 0x10c4e945bf8b86 0x3b6076884a8b8f 0x1ea2e4c7571095 0x170c66b407b8b86) (w 0x6a62e181a88ba7 0x13522eac5c31619 0x212a26ac84b0086 0x227442545d78e4e))))) (q (q (q (q (w 0x176e2e18b4e8bb3 0x19222eec5c317ad 0x10c12045df8086 0x178602189808483) (w 0x273a09fc5c3027d 0x10f442545e38086 0x17ae45b884a887b 0x212a09ac5c30269)) (q (w 0x170c16b415182a2 0xb96172884a85af 0x982069c0d31095 0x10c4f242618086) (w 0x17ce02189fa8bdb 0x29922fbc0431a2d 0x10c18745f98086 0x17ee0218766861f))) (q (q (w 0x212a14fc29f1095 0x10c1e3405b80b6 0x6ee02181ba878f 0x212a2fec0431491) (w 0x1e2c4254435886a 0xebe1d7884a8bff 0x2b8a170c04305c1 0x10c30b46018086)) (q (w 0xa2602182888c0b 0x212a1c7c043071d 0x10c25040338066 0x170c021802e8943) (w 0x5962e18164805f 0xed21fbc3f71095 0x170c3cf43b58086 0x60e0c1884a8c0f)))) (q (q (q (w 0x212a0f6c1ed1095 0x29c425416f82de 0x3fe2e180fe814f 0x7ba01fc043007d) (w 0x95c42540438086 0x95e2e182f483df 0x91a135c26b1095 0x41c42542478b86)) (q (w 0x4ee09d884a820f 0x30ea036c06d1095 0x186440342f58f42 0x15602a88148b87) (w 0x28ba209c4130dbd 0x310c401460990e2 0x182e06e80050072 0x94308c24d1029))) (q (q (w 0x104c1d646138c16 0x5240a58117130e 0x1ebc06e8005004a 0x9440a8613045e) (w 0x2504163839f0c16 0x9c44b1441381ba 0x182e0028803130e 0x2054126822f073d)) (q (w 0x182c01c82c70f5e 0x83c17482e302ba 0x21e0128413010e 0x248c0008a85109d) (w 0x126c49683e90182 0x47c07b883b0eca 0x81c0be85a1041f 0x81e4e58a1d089e)))))))) (q (q (q (q (q (q (q (w 0xe7e51080011449 0x104e0ae8b791aa9 0x16441ff8447081a 0x145ee81a900ca) (w 0x16841f5859b018e 0xddc10740658006 0x27cc281815300ca 0x166c22489cb023e)) (q (w 0x842032c44f0b42 0x3254486815d038a 0x54c0d4c33f1046 0x81c2cd808f13e6) (w 0x1036012815287d7 0x27cc20683eb00c9 0x11341cb837880cb 0x6a425c862908f6))) (q (q (w 0x6a6047859b040e 0x8d41bb8ad90c5d 0x1f021bbc59f0b36 0x714186830b0472) (w 0x3940d483770422 0x81c00284b90192 0x3264f989cb011e 0x31e40e8890d1119)) (q (w 0x2a3c0a980c9088e 0x3944f989cb00ca 0xf2c0154065818e 0xae59b84bf093a) (w 0x213a064c6011075 0x3240d4c83b0002 0x1224330823992ae 0xc02015c0250056)))) (q (q (q (w 0x2432180c83b0c3a 0x1984542813f031a 0x80c060830112ae 0x113c1c383a7000a) (w 0x9401584ad0952 0x166c2d0820700ca 0x23c07289f301ee 0x83a180c9cb023e)) (q (w 0x198409f818d121a 0x113c18080c912ae 0x14012802b0952 0x23c07280f713e6) (w 0x166c10389cb023e 0x27cc0a980650b42 0xa4c186893c8057 0xe7a032c2c313fa))) (q (q (w 0x8cc30f824d13ba 0xc3410880830426 0x26e41cf40c98612 0x20c1098233049a) (w 0x2cda0c6c2110622 0x27744cb84c7027e 0x131a107c39f02ba 0x265c0ae8b3704fa)) (q (w 0x83c05a80050006 0x83e0d980050006 0xc2c10780310361 0x3240c68205038a) (w 0x194178890b102a 0x167c2cd80c70336 0x81c4e5811f0b42 0x23c072802b029e))))) (q (q (q (q (w 0x189406284a880cb 0x6c43148a8e8193 0x277419280c9027e 0xe7c05a40c9800a) (w 0x3220c6c5a10b36 0x57425780310736 0x27741928809027e 0x8140e2830b031a)) (q (w 0x166c06380050366 0x572018c5a10b3e 0x20c1198ad90532 0x47c01882110622) (w 0x81c2cf859b1396 0xac032808f029e 0x2654317403181ca 0x8cc56c861f02ba))) (q (q (w 0xc418682110106 0x81c2cf859b1396 0x19404780e50056 0xc344e882108063) (w 0xb0c4fe881b05c6 0x81c01580650062 0xae04780e51396 0x71a018c35b1029)) (q (w 0xcfc48881cb0b7e 0x1962cd802b1692 0x20e22c82fd0629 0x6a43f789a1076d) (w 0x71c036891f019e 0x167c28b8463049e 0x9401583af0106 0x1d94292406d80ca)))) (q (q (q (w 0x6361f6875d0193 0x25ac225828101e1 0x6a40c6419b804a 0x1942cd85a10336) (w 0x1492036c59f00da 0xfb43ae87650b3e 0x166c032819b0352 0x66e03281a8831b)) (q (w 0x50460b83e111e5 0x66c0f184c30716 0x1b42cf816f0182 0xf843bd419b831a) (w 0xac1c581410012 0x78e1e48788838f 0x84452285e506de 0x1644209809d05fa))) (q (q (w 0xc6c19e837306ea 0xebc224802b0106 0x71c4ab884f0222 0x5340b7851700b6) (w 0x53c0c6859f0336 0x1684032859b00da 0x13ac65a80fc80cb 0xac3ac406d8002)) (q (w 0x196032809d822e 0x17da0b7c02b0011 0x504439418d859e 0x83404b835e8337) (w 0xac0b780df0292 0x19340f74097813a 0x5044db813d0312 0xa0404580650056)))))) (q (q (q (q (q (w 0x72c18a83190bde 0x20520b7c09d012e 0x71e1cf8213099e 0x1fa43d185f30fe5) (w 0x57c1f288d30566 0x52c2cd81c70422 0x22c032839f0312 0x93c0b7891f019e)) (q (w 0x72c18a831b0632 0xac04e80970bde 0x1d84373820a8057 0x205449085f682df) (w 0x5744d185a31216 0x308c1408065018e 0x17bc48f808b0636 0x72c18a802b068e))) (q (q (w 0x2742015c09d012e 0x24740044097846e 0x144c67d409d9396 0x145c21e418987da) (w 0x114c3e441c78b92 0x81e229880483df 0x95456b828f0bbd 0xd62105c0610d0e)) (q (w 0x1a32107c34b0b66 0x36543f3423782b2 0x36543f44299900a 0xc063b88d1085e3) (w 0x17ea178c2f1102d 0x1c341f2430b84b6 0x7021adcbe10623 0x2d4440a41c1849e)))) (q (q (q (w 0x1a043eb880a86bf 0x79c1af87cf103a 0x56c109823d1b26 0x234211ec4f902ae) (w 0x11142e0435f8546 0x15cc03a853b0f5e 0x3d442383e50942 0xc41518815104a)) (q (w 0x21341af87df06e7 0x8f42cc859b0b2e 0x8f6481858b1066 0x17043998c630965) (w 0x13040998a39016e 0x8f40a08a1f0996 0x56c1518903167a 0x8f627a858b02ae))) (q (q (w 0xd7e259856109b9 0xf6c16887e30249 0xc41f2870d1066 0x94410c8d8a824b) (w 0x90c4cc80db0376 0x209407a8847099a 0x4943ff88151216 0x1aec37382a31066)) (q (w 0x49601880610d9a 0xdac0da80790cdd 0x202c4cc81bb01b6 0x20b442a86f5103a) (w 0x1b3435d86e70546 0x20cc092803100c2 0x5042cd87df03aa 0x166459e835f089e))))) (q (q (q (q (w 0x266c2f2834d0636 0x8f432b82a313ee 0x1702092c5970b16 0x79c58b855717de) (w 0x54413f847109ea 0x17f2092c58b024a 0x155c2c585c11ad6 0x1f7c16384fe847b)) (q (w 0x2b9c3d7859b0c6a 0x155c2788815047a 0xc403086e71206 0x17f2121c1250a3e) (w 0x21a42e08815059e 0x162c48185570486 0x90e092851f0062 0x311a128c4451735))) (q (q (w 0x143c2e780f7089e 0x166c3ef829904b6 0x1794151853b0aae 0xc41f289650e62) (w 0xc6c4cd85970a3e 0x90c4fb858b0cae 0x96c266434d824a 0x1e9410f84ce86bf)) (q (w 0x166c3ef835f0ff6 0x180c1a685c115ce 0x27dc4cd831b03ce 0xc42c582430cae) (w 0x17da0f3c1250a3e 0xd7c3fd82438232 0xc4151859b0fbe 0x11941a3831b0a3e)))) (q (q (q (w 0x1192092c12503ce 0xd1c17541e786a2 0x165c1b942eb82b6 0x194c14683850b32) (w 0x442146c7df0b16 0x9421a6c6570b32 0x8f440a435f8aae 0x5c0188b25002e)) (q (w 0xf04419423d839a 0x211c02186f7070e 0x11c41f687011076 0x2b427d83510b16) (w 0x49411e842d0b2e 0x10e0e680170062 0x20cc1f2870d04ad 0x13f402184b116f2))) (q (q (w 0x5c2388031039a 0x5e1a881250b16 0xa34419404383ce 0x205416885fd069a) (w 0x10c32b84fd024a 0x166c018858b06a2 0x14ec64f8832815b 0x1664128882d0222)) (q (w 0xb242498338839b 0x1edc27f821f0452 0x1aec39881cd0b62 0x98c03083e50dce) (w 0x1f7c056881d10aa 0x75415186390b36 0x10d400b8127024a 0xd442c580430cae))))))) (q (q (q (q (q (q (w 0x5e06185970062 0x1842021c2a311b9 0x223c68840ad8062 0x1a8c33e87710e7e) (w 0xe3a061c2c9059a 0x1ff43ef813703ee 0x195c27285990b36 0x30c12685f70636)) (q (w 0x75431c85a51002 0xf944b287310b16 0x10c01883ed0eba 0x8646a341cd824a) (w 0x166c3ef816903cf 0x1cc40ea85a5049a 0x94c061803107ca 0xd1c32985e50b9a))) (q (q (w 0x75431c85a5039a 0xf944b287310b16 0x302a0e6c0430062 0x732062c625018a) (w 0x14320e6c60f0a26 0x144c36c81370366 0x73440987fb068e 0xfb43ae815b0546)) (q (w 0x73609280430062 0x46418d85f70ff5 0x4662c5846505d6 0xf1c2e080c51065) (w 0x1ec42cc835f15ce 0x139441e85fd0a72 0x194c30185e50cae 0x1f7c16783470b16)))) (q (q (q (w 0x73440288170b36 0x10c01882a30232 0xc8428740c5824a 0x4664da87c9102e) (w 0x73616885130185 0x75431c85a50b5e 0x259439880610dce 0x31408c803107ca)) (q (w 0x205409280170086 0x179402f42298086 0x17da02fc58b0ca6 0x1efc02f831b039a) (w 0x1cc44b281190452 0x1694062825b07ca 0xc400b81d50c72 0x17e2cb81250086))) (q (q (w 0x31600b812506f5 0x3142cd82e10fbd 0x34c410984ce818b 0x10dc1f885630a02) (w 0x27dc12141198062 0x165c59e88150232 0x5c09281570546 0x31402f80430062)) (q (w 0x11c41a388028233 0x17c2c580c50232 0x11c40218908818b 0x17c2c580c50636) (w 0x10045598213015a 0x11c424684370a02 0x31418d86570ca6 0x49400b804300be))))) (q (q (q (q (w 0xda00bc1570b16 0x4c156404380ca 0x2dc2614013855e 0x17e0ee8a390ac2) (w 0xe72056c5e50381 0x6a405a40b78c52 0x31608d8280816b 0x3f208cc2d106d5)) (q (w 0x1e5448f41258b0a 0x7ac50d881e8383 0x7560f18a12839b 0x5920eec5790311) (w 0x2e450040e981d2 0x3b42af830282cb 0xc4424b41e3881e 0x1fc44c842a8453))) (q (q (w 0x201c30287fa80ff 0x73c0ad827a847b 0x1fea121c5db1312 0xaca0e6c1cd03d6) (w 0x1b343f781eb81ea 0x145c1fa8061049e 0x80c2d0859d0fbe 0x155402a4251881e)) (q (w 0x4745d2843f02a6 0x121458a805484c7 0x98c23789850706 0x9405c81e30846) (w 0x98e2d087df01ce 0x98e13180e3181d 0x148421583d10b75 0x211c09284f3070e)))) (q (q (q (w 0x200c11081bd0b3a 0x2340f188151092 0x9405c844f019e 0x16843ef872f01ce) (w 0x24131840f0406 0x78e2cc80e30172 0x26c2131c4d11309 0x23f420782030c0a)) (q (w 0x78c3f78815059e 0xe0c1ee846e851b 0x8a65f58228855f 0x167407e868303f1) (w 0xe0424084850b32 0x113c067840f0406 0x80c11441f99066 0x20cc22780cf081e))) (q (q (w 0x14ec08983588453 0x1ebc1fb83cf0446 0x1d5424b84b11092 0x1f7c07e83c90e22) (w 0xe1411485a10846 0x53c0fc82f30b32 0x98c15780270032 0x103c101883301d6)) (q (w 0x78c05c844f019e 0xf8c00441f9851a 0x126a114c0e50172 0x20ec3e388030202) (w 0x40607e871d0632 0x234c080824f03d5 0x16843ef87ef07ca 0x5342ce840f0406)))))) (q (q (q (q (q (w 0x33c4bd805700b2 0x8a41e881e3089e 0x124a02bc28d03f2 0x211c40188490446) (w 0x18435d87ef0f5e 0x9c21588990203 0x137c24181e3181e 0x80c3ef85990b3a)) (q (w 0x7ae02b85a1081e 0x21a41e2862d00e5 0x20cc013842b174a 0x26240a0857b0652) (w 0x137c05c81eb0486 0x80c2d087df0b32 0x78c02b859d081e 0xc0f18a5280e7))) (q (q (w 0xfc2b841eb80e6 0x3d442481c30a52 0x1e244f88b0f108e 0xf241f481b30e62) (w 0x7ac0a085db07ca 0x16843ef85990172 0x78c2ce840f0406 0x128c03f810083d7)) (q (w 0x120c02b840f0406 0xc0f580eb03c6 0x16742cc87df00e6 0x137c0f180b90b42) (w 0x303a039c16500ae 0x213a075c073023a 0x1ebc1fb82231432 0x125c2588beb1092)))) (q (q (q (w 0x3f41e487110eaa 0x103c10182ed1132 0x1a0a080c42d089e 0x40417983930702) (w 0x1c4424b84b117d6 0x3ac072883301fa 0x1664215859d0fbe 0x33c20782030b42)) (q (w 0x51c02b80b9089e 0x20ca039c07309a6 0x1cc1c384a3024a 0x113c067840f0406) (w 0x9c2518a5280e7 0x1dac40a402783c6 0x212408983b50696 0x80c3ef83c90eaa))) (q (q (w 0x1dac03440eb881e 0x93c10d884d1216 0x212415882b3058e 0x1f7c3f7884701ea) (w 0x103c10183e511a6 0x1664215842d01d6 0x9c2d0859d011a 0x40606781e300ae)) (q (w 0x303c072825108dd 0x78c05c80cf0202 0x1684075410180e6 0xe0c09f8599162a) (w 0x1cc080827d0906 0x245c21540eb8172 0x15c01380eb085a 0x1cc080830301ca))))) (q (q (q (q (w 0x4c462b40278172 0x3d202bc4f300c2 0x1ce3ef80250b2e 0x1cc4cc85990271) (w 0xe403086bb0fbe 0x1632039c8030b36 0x2134192884f065a 0x96c23085e51a3e)) (q (w 0x211c0638039049e 0x119c3b240eb8b3e 0x50c09483048203 0x4040ce412981ee) (w 0x3344e5806b0012 0x20cc09489bf123a 0xedc0af80cf01b2 0x167c0758825055a))) (q (q (w 0x21d407e87030b42 0x18434383e511a6 0x53c3e380390fde 0x21240128803029a) (w 0x1f5c0d440eb80e6 0x84c4604101926a 0x1ebc40180eb0072 0x4a62d08825029e)) (q (w 0x84c1ba82050201 0x4062cd8849109e 0x14ec4388b070361 0x7144aa815d050e) (w 0x84438783af0032 0x304424c858f0012 0x21cc0a4844f0172 0x20cc1c681c1023e)))) (q (q (q (w 0x211c412802500ca 0x20ec0d485c68033 0x20cc06c81010032 0xe9c423812900ca) (w 0x1fbc2cd859f1092 0x1684412814f004a 0x161c20340b9909e 0xe1c1e8876502be)) (q (w 0x211c2ae819d0562 0x90438188d30a76 0x1ebc07e83e5112a 0x2c3c5fd4101904a) (w 0xc1c0d9859f108e 0x4040d4887301e2 0x4a4032883301b2 0x1fbc42483a70226))) (q (q (w 0x20940a787af004a 0x50c035884f0b42 0x2e4045808f0012 0x1bc04f40b98b36) (w 0x64c0aa805d0cf2 0xd2c15c80d10afa 0xa0c083802d19ba 0x57434788d30eaa)) (q (w 0x3f41f283c9020a 0xe9c10982350462 0x1cc07580391092 0x209405c80431006) (w 0x53c3e387af0b42 0xb601287ef029a 0xb1c04982351081 0xb401287ef1342))))))))) (q (q (q (q (q (q (q (q (w 0x19e202ec04300e6 0x167c0aa88470f36 0xbfc02080f90372 0x1741bc831b0a1e) (w 0x1a743d782d30596 0xb1c0a687c7029e 0x1a1c07e8703005a 0xe4039884900c2)) (q (w 0x200c01287ef04b6 0x34ac13540418086 0x94083815d01f6 0x1740208a8080bb) (w 0x10c04980731342 0xb416380250fde 0x163410b88948083 0xe41968849074e))) (q (q (w 0x30aa021c80300e6 0x5ec252845d023e 0x57419d83af0b4e 0xb1c021806517ba) (w 0x1f1c0a78041109e 0x943f789a1029a 0x176540840f005a 0x24d41a582a90e59)) (q (w 0x212408983a70426 0xcec1c6892506f2 0x20cc0ae8847161e 0xb1c0328bdd0b3e) (w 0x1fbc0a78041109e 0x2a04207802d004a 0x2a04207804300ba 0x2684020884f058e)))) (q (q (q (w 0x1fbc0a7814d0f8e 0x21ca021c02d004a 0x47c4cf80c5089e 0x1fbc0d482a50552) (w 0x314439405d904a 0x113c22b883b023e 0x20941c6805d024a 0x36424788470b42)) (q (w 0x32541aa80651066 0x55c0a6802d1342 0x1fbc02181590082 0x110c44a405d804a) (w 0xc1c004406f8b6e 0x47c00c8873011e 0xe9c423806f0352 0x166c2cf81c11092))) (q (q (w 0x36402e85a1104a 0x32541aa80651066 0x10c0ac8157046a 0x1fbc0a6814f1342) (w 0x213c01682c7004a 0x11fc67940198082 0x16340ea85f7099e 0xb8c65e8440805b)) (q (w 0xf7c57e404182b6 0x12741d5404387c6 0x196191811880bb 0x9fc1fb8b7116f1) (w 0x213c01b881480df 0x10440d815c8127 0x27e2838a668083 0xedc1ad85e516ed))))) (q (q (q (q (w 0x44403740b98bbe 0x3ae16b881080df 0x394078c0810291 0x1e3413d40f9823e) (w 0x12a42438b3681f7 0x14ac4d684948203 0x88410c85f4820b 0x52c562410783b6)) (q (w 0x3740848007000a 0x216c03288068213 0x19642e88190fe6 0x1abc1e486df05cd) (w 0x1e403b866e8253 0x148c1d882a080ef 0x6435b41318a86 0x374239413f804a))) (q (q (w 0x55e09f82b4828f 0x1d7a0b2c02b0fbd 0xae595813f0056 0x28ec0bdc13f0ebd) (w 0x329c0bd41939656 0x2cac470819d9656 0x6a60c982bb02f6 0x9a40d4811b0775)) (q (w 0x246a0d4cb2b02f6 0x2cac0c981b181c6 0x4fc05088148383 0x5bc51740a1908e) (w 0x20d43d5853d05ba 0x2124624831b0142 0x166c4268213012e 0x6740e5808b0422)))) (q (q (q (w 0x110415f82670382 0x2cac40a82030352 0x33c0bd802b02ae 0xae09f819301c6) (w 0x2caa045c1b11655 0xf405440979236 0x4dc35884210b96 0xc401c83d50a26)) (q (w 0x115c101838d027e 0x1c64380875d12ca 0x80c1ea8c1b0e36 0x2e04b800b01ee) (w 0xdf4385892d129d 0x80c07b84570016 0x2e595811f1076 0x22c00582730741))) (q (q (w 0x5ea005c17b1656 0x31d2005c00b0092 0xc2410880ff0466 0x20e42cd83a1061a) (w 0x23c0be80010772 0x1f6c0048add1062 0x47c08b810d0016 0x30459586af0236)) (q (w 0x1a2c000c02b027e 0x83456d81488017 0x4595800b0396 0x247c535403182f6) (w 0xc40158319056e 0x5ec00580011656 0x409f89228003 0x93c2f281ac8003)))))) (q (q (q (q (q (w 0xae00080fc8017 0x2822018c00100c1 0x17da01cc15d16ba 0xf600088190b86) (w 0x1af2024c1f30d85 0x1a1c1b8836b032a 0xf22030c0010dce 0x41db408b8002)) (q (w 0x114c1558498812f 0x40c640a18002 0xc9423a82f68153 0x3f600081fe8183) (w 0x80207fc00103f9 0x40fd41378002 0x55e000836c827f 0xdaa0b7c0010561))) (q (q (w 0x4156417b8002 0x63600082b282fb 0xf6a0c9c00114d1 0x41f241958002) (w 0x6a600083e8833b 0xfba0d8c00107d9 0x420441c18002 0x7ae000889483c7)) (q (w 0x116a0fcc00108a5 0x423b41fb8002 0x7fe00084ce83fb 0x13ca100c00109d9) (w 0x433442038002 0x8360008796840b 0x1592034c00100d1 0x429742118002)))) (q (q (q (w 0x5c60008170842f 0xeb210dc0010499 0x40d342238002 0x8a600085b6834f) (w 0x16ea118c0010b19 0x411d42338002 0x8ee00085de846b 0x982120c00105ad)) (q (w 0x42fb42438002 0x94600085f8849b 0x6d206dc00101b5 0x430041b58002) (w 0x98e000860484c3 0x1282135c0010511 0x4017427d8002 0x2f600080bc805f))) (q (q (w 0xfa141c0010749 0x417a403f8002 0x7be00081ee850f 0x46202bc00100ad) (w 0x40ee41198002 0x496000812483bb 0x752144c00106b5 0x40c441d58002)) (q (w 0xa3600089988313 0x82a103c001040d 0x4009420b8002 0x8f6000823c8027) (w 0x2e2016c0010059 0x407540b98002 0x6000806481d7 0x19601886cd02dd))))) (q (q (q (q (w 0x2b60ca80ad012d 0x112a05bc29d016d 0x940f64195804a 0xa762a7856683db) (w 0x20ca123c33f048d 0x97c2fd425784ae 0x231c01384e284bf 0x1372150c3e3023a)) (q (w 0x16c02f42a58282 0x814371895080b7 0x145c0f48af6840b 0x87c03a80fe83d3) (w 0x323444481b08553 0xab6163824c8557 0x9cc23485d90581 0xac61eb86be855f))) (q (q (w 0xc7c44489650185 0x6c40ce821b0a26 0xace5a88b1d03fe 0xa7e2ca829f15b1) (w 0x62215ac0cf0319 0xb1c10d42bf807e 0xb4e59e84628597 0x224216bc6cd0319)) (q (w 0xb5c01842e182d2 0x33c0b742d781ea 0xbae0b4820505cf 0xc2179c0f50405) (w 0x12ba096c803025a 0x143a17ac4ad0bba 0x296c1c242ff839a 0x3600688628607)))) (q (q (q (w 0x5ba032c2cf00c9 0x6bc5614311859e 0x3c00881f8835f 0x460e287de801f) (w 0x240a091c123096d 0x7161fb85950aa2 0x5c2196c2c70445 0x7c0564171863e)) (q (w 0xa241fd401f8056 0x213c191802c815b 0x4a1a5c8490513 0x85403040138d4e) (w 0x2c740de8031069b 0x20ac07e43518646 0xb742d74355826e 0xc74115801286b7))) (q (q (w 0x6b2009c119063e 0x16042f285710a22 0xd321afc1b90bc6 0x21746cf8b1d0646) (w 0x321a6c031100e 0x20ea1b5c14505a2 0x1d9460d426184c2 0xb1c102436d9076)) (q (w 0x152c1ca878102be 0x4a102c0e90536 0x96c5a882d114ae 0x22c36f88510fe2) (w 0x8ca009c19d11a6 0x344417d85711652 0xc7c33e87510eea 0xdc60ce8965063a))))))) (q (q (q (q (q (q (w 0x6e60dc81db0ae1 0xdc40cb818f0555 0x63e289824d0436 0x76e33e877508f9) (w 0x4fa155c90b04c5 0x2ef21b9c2cd0456 0x7ac11889190a76 0x127c16141eb8646)) (q (w 0x34c1cc82e902e6 0x10140e2437587ee 0xe0425d856e838b 0x12e4549437786fe) (w 0x145c1cc437988be 0x9fc202890086f7 0x6e406143818282 0x215a061c513031e))) (q (q (w 0x30c15941b99106 0xace00c87de8187 0x1fe211dc5e50475 0x25fc3f981d3120e) (w 0x95419384cc871f 0x9741298990864f 0xfe01f89c28727 0x95410584c50609)) (q (w 0x97a105c0310d0e 0x82c0aa89c50206 0x6242ba857d07b2 0x58c0d489f112fe) (w 0x18aa0b1c7f102d6 0x1d4096403f807e 0x20943ef85c50f5e 0xc94695839882d7)))) (q (q (q (w 0xbcc2ce816a84ab 0x53c2e28803037a 0x6601280190fbe 0x17442278ccd0465) (w 0x620b5c19d12ca 0x1cc4175401980e6 0x1ce018819d0d9a 0x1f7a0fec53d03f9)) (q (w 0x23c3ef417382e6 0x2560f98094811f 0x1f7a0e7c1f3039d 0x5fc3ef41cb8396) (w 0x82610487de82ff 0x1f7a0c3c1f3030d 0x7cc5ac40c7818e 0xc160f98b1e84bf))) (q (q (w 0x1f7a1cac1f30851 0x7cc44942818502 0xe760f98416872f 0x1f7a1cfc4610fbd) (w 0x250c3ef43a193fa 0xeae1dd87de874b 0x1f7a1d6c1f31775 0x7cc54e43af987e)) (q (w 0xed667487de8763 0x14621dbc1f30991 0x11443ef43bb83e6 0xf160f98ae48783) (w 0xb7a1e3c1f30a7d 0x15fc3ef42df83e6 0xf2e48f87de8793 0x1f7a134c2690fbd))))) (q (q (q (q (w 0x7cc4c443cf8a4e 0xf5e0f9857a87ab 0x269a058c1f30161 0x7cc4a943d983e6) (w 0xf760f9865e87b7 0x922090c1f30241 0x1ce43ef424983e6 0x8d60f9823487bf)) (q (w 0x90a1f0c1f30be1 0x7cc135424383e6 0xf8e0f9853084d7 0xa0a123c1f3048d) (w 0x7cc0c5428383e6 0x89e0f982268317 0x1f7a143c1f3050d 0x2743ef42fd85fa))) (q (q (w 0x20e04187de813b 0x1f7a043c0870fbd 0x7cc08440c5818a 0x7ce0f985c48213) (w 0x1f7a1bac3750fbd 0x3a43ef4205840a 0x2e622b80b881d3 0xcac1af824f0999)) (q (w 0x36405c421d843a 0xcae00c88148173 0x8ac112831d03b5 0x22c5a8824d0ef2) (w 0x52c01e41db85a2 0x884108403d84d6 0x2de45dc83848423 0x1364503422b883e)))) (q (q (q (w 0x298c131831b058e 0x1b7c2b4435f84fe 0x15a442e43e58116 0x10641bc838487d3) (w 0x8bc10d437996f2 0xfae0a587b2870b 0x643fd83e5100d 0xfb6009885487cb)) (q (w 0x2ac112831d131d 0x337410d824d02da 0xdcc01886cd0572 0xac4055c08b0dbe) (w 0x17444858849104a 0x259415183ed0a26 0x96c0d489f1033a 0x1cc4061885082db))) (q (q (w 0x6744b281a913e2 0xac464280aa8187 0x211c4128b0f0ba2 0x20540b6860f0186) (w 0xa8c00c86391362 0x6a44f8819d12ca 0xbfa055c80304b6 0x30e00c80f7021e)) (q (w 0x17441e884e509c1 0x213c58785250cce 0x6406188150226 0x6a44f8819d12ca) (w 0x30e055880304b6 0x2ac06189b10191 0x2142055c1a913e2 0x8b440940c38a26)))))) (q (q (q (q (q (w 0x205c40f8819101e 0x1a8c12e83008193 0x75c007810f9322 0x19b4164835512b2) (w 0x8f40b4853d0a82 0xd4c14c87fb100e 0x1b7c1518019100a 0x1cc401886bb0116)) (q (w 0x5b6055819d12ca 0xbc424985a90c55 0xa8c40b8819146a 0x124c1b382b8844b) (w 0x8b612d84cd02d2 0x15dc0818d8712e5 0x2564107815502ce 0x2534110826306e6))) (q (q (w 0xc7c11688510026 0xc2c266831b063a 0x5b412d8225037a 0x1d5436f82a30032) (w 0xc436686bb0116 0x6a44f8819d0e62 0x1fea009c6390156 0xc435d8019044a)) (q (w 0x6a44f8819d0e62 0x10ac3fe41038156 0xf4420a842d00d6 0x29c45ad8355070e) (w 0x201c40681691386 0x22c3aa880506a6 0x67439880310d76 0x40c05581a913e2)))) (q (q (q (w 0x8b40dc41558026 0x5540b6c25b037a 0x1b3405581030026 0x3264009c0310d76) (w 0x15e4198820e8157 0x5561f280aa8207 0xa8c04586df0421 0x2d440a58a0e8373)) (q (w 0xc840dc87cb10b6 0x194a094c2a30252 0x15dc33780af0476 0x19d410781670076) (w 0xdcc45189590876 0x22c3aa86df0442 0xc2c0de80310d76 0x133418f831d0636))) (q (q (w 0xaa41f5403b84b6 0xec3e5859d1052 0x183c0de84cd0642 0xc435d851b0252) (w 0x4c00c832b04b6 0xfa2009c1550156 0x4c19581bd1106 0x22c36f815504b6)) (q (w 0x34fc12a40138156 0x4c151803b864a 0x92c0e640ab818e 0x10cc2b5841c815f) (w 0x4a6154830f00ea 0x8bc3d8853d03b5 0x52c3e3415596a2 0x1b7c16885af02aa))))) (q (q (q (q (w 0x18e4195884d0116 0x55642480131006 0x6e419541679932 0xf464c416782ce) (w 0xa8c0b38819028a 0x2ac01ec1550032 0xc8426c87c68157 0x98c53182c70636)) (q (w 0x200c1958849028b 0xf6055803d0026 0x3448c8a5f03b5 0x1b7c000801306d6) (w 0x6440182a30116 0x3600c803d102a 0x87440e40ab9932 0xdac1314155903e))) (q (q (w 0x4006851b02aa 0x1b7c3aa878913e2 0xa8c055808b0352 0x6401e88030026) (w 0x200c009834a8003 0xcac000860f007a 0x2e00582308003 0x2c62006cc910001)) (q (w 0x4e402833902d2 0x4c15c814b114d 0x93429c86390546 0x85401886cd05a2) (w 0xcac0068b510432 0x88c0008597024e 0x22c36f801905a2 0x166400040138656)))) (q (q (q (w 0x1eb415e8656807b 0x52c02f81110f52 0x1da055c00d0546 0x209460e828d01b6) (w 0xf4055883301ea 0x1aec5a882a30a2e 0x6a44f880310d9a 0x4c125831d0636)) (q (w 0xb44126800d0a72 0x4e00085970656 0x88a01ec0770519 0x22c36f80190026) (w 0x4e426832b05a2 0x307412c82a70079 0xc435d81ff099a 0xfe42a6403d8592))) (q (q (w 0x6dc10a86da8157 0x1be1c0806e824f 0x28d40de8169007d 0x6a44f88731102e) (w 0x52c3e4403f833a 0x14e42d781690f62 0x1b3404586df0572 0x200c006803f0062)) (q (w 0xfc16780190c72 0x3440186390032 0x11c42da8494807f 0xc9412a82950526) (w 0x41518517007e 0x4e00085970026 0x5ec10d832f03cd 0x674398808b0dbe)))))))) (q (q (q (q (q (q (w 0xb241668d46807f 0x20340b48127007e 0x643fd8353100a 0xc435d80010b4a) (w 0xfe009819d0e62 0x4620aac16d1029 0x1fec01f89cd015e 0x4c04586df0032)) (q (w 0x1aec00c8155001a 0x3400980310d9a 0xcbc10c8264807f 0x5ec10d817d02de) (w 0xc4366808b0dbe 0x5a409382cf015f 0x1fec402880d001a 0xc435d803f0032))) (q (q (w 0x6d40be41558026 0x6ec03c807701e6 0x20cc2cc80db105e 0xfc28b82a300be) (w 0x49c0b480010d9a 0x1aec0aa84930432 0x215c1b1832b0062 0xfe00680131b9a)) (q (w 0x21142f6814b0fa1 0x124c10f87b9007e 0xc435d8dcd10ae 0xcac00681550026) (w 0x166401e88248027 0x246400683230002 0x55404586df0026 0x600085970656)))) (q (q (q (w 0x201c3d2804d0709 0xe52006c0190ff6 0x39c45880490176 0xf605289c48027) (w 0x43f482ab0fe5 0xea201fc9b10032 0x2a7c0de8201085a 0x211c587822100d2)) (q (w 0x20544018849109a 0x26c40ce87310032 0x64026823c80bf 0x1a600c8a30809b) (w 0x6fc402803d0011 0x90c14581d70876 0xf3407f806904d6 0x1ac044808d034e))) (q (q (w 0xc435d801900be 0x217c4ac403d9362 0x24402f406984c6 0x93c2fd403d807a) (w 0x39c458804901ee 0x1ac044818480bf 0x1e6255803e80ef 0x21244238beb03b1)) (q (w 0x1e4026805f011b 0x17e426803f1362 0x17c04480770019 0x26c400c80310d76) (w 0x5dc26d82f6801b 0x1a416282c1069a 0x1340de85fb049e 0x400c80310d76))))) (q (q (q (q (w 0x2d2c07b80e30a2e 0xf403c800d01c6 0x4b2006c03f1362 0x1664006403d91f6) (w 0x1aec18e8170801b 0x8840188a6304c6 0x1362f380bc807f 0x205442481bd007d)) (q (w 0x3201fc0010032 0x106c5dc400d8b3a 0x174021807e80bf 0xe6402f8027053e) (w 0xa2c08140438036 0x30ac4c283f680bb 0x9d4183812e80d3 0x1de00d82a10012))) (q (q (w 0x17e03b805f0b25 0x58c1e885550fd9 0x1a0410182330f76 0x25fc1c781d30442) (w 0x400c87e90fe6 0x51c00440779362 0x57c522835500d6 0x212413182c719ea)) (q (w 0x1dc11b801b0542 0x344d880310d76 0xbc009883280f3 0xd542f282fb00d6) (w 0x33d40af8a4512b2 0x6c1318a63058e 0xc435d8077046e 0x4e03c800d1362)))) (q (q (q (w 0xb1c1b881070131 0x63c0c883f30416 0x367c06181890466 0x1e40098851107e) (w 0x6a439889f10656 0x26c43078031033a 0x18e4006880300ee 0x26c400c80548027)) (q (w 0x1fe2009c01300ef 0x1f9c3f9894b0076 0x26c400080190fd2 0xee28b8013001a) (w 0x2454180430215 0x6402f83c701ce 0x1dc006801b1362 0x3600985170076))) (q (q (w 0xb1c03587351109 0x32009c26306ba 0xfc401400d8b3a 0x37400980308077) (w 0x166400640138442 0x10e10f835c801b 0x39c47488f50139 0x39c218817f0a96)) (q (w 0x81202fc00d01d2 0x1fbc006884711d2 0x6743988c990002 0x39c02f8087109a) (w 0xa4202fc0010fde 0x21344388b8105ba 0x6440a8c9900ef 0x17c419808b0ef2)))))) (q (q (q (q (q (w 0xcb431a40799092 0x7aa04cc0190bd2 0x2644278b1d0b56 0x20ec258844f11ea) (w 0x33c1be8229024a 0x57c29d843107ce 0xe3458781f90a46 0x6440a8803108e)) (q (w 0x22c36f800d104a 0x674398802b0e22 0x21c64c80010fde 0x212402f883300f2) (w 0x311a02fc0010fde 0x1f1a03cc90313f2 0xd74190807517ce 0x39c110803114c6))) (q (q (w 0x26616e8262810f 0x33d40af814b0469 0x344128849046e 0xfa04ec0010fde) (w 0x264426809d0a36 0x1aec16383210f8e 0x154018826314c6 0x17c40188151092)) (q (w 0x145c1ba403f8032 0x7a41d0405f846e 0x5046de829b03a2 0x13e426983ce8133) (w 0x9fc1d782e901a6 0x4146ae80d2813b 0x1a404e82b7014b 0xdec28b81ad017e)))) (q (q (q (w 0x151a04ec27f046e 0xd6c3e340bd823a 0x18243d7814b017f 0x6c401889550dce) (w 0x6440a8803109a 0xa22061c00d104a 0x6440a8803013a 0x1fbc01f80c30c1e)) (q (w 0xa1204ec8490002 0x1d941fe87c70296 0x20ec02f884f0226 0x26202fc8490222) (w 0x30c04e805f01ce 0x212400c88151006 0xfc00087ef001a 0x1fbc043808c80bf))) (q (q (w 0x3441288030002 0x6440a884900be 0x51402a4087909a 0x6440a8803007e) (w 0xfe043805f1092 0x146c01d40559932 0x49201dc055007e 0x67c060403f819e)) (q (w 0x152c014843080ab 0x3407383d905ea 0x21e648803a80bf 0x1fba046c2d9020d) (w 0x23434040998002 0x18e42aa87c70446 0x23600c88151006 0x4c460f84790dd1))))) (q (q (q (w 0x2c74191836f0b96 0x23442783270bce 0x6f42ba83d107a6 0x21344238b0f0c56) (w 0x644018815104a 0x22c3c487790dbe 0x25940d8875d1112 0x236043800d033a)) (q (w 0x209441d8b0f0345 0x340d8875d1006 0xec2cb8087011a 0xf603a803c811b) (w 0x27601587110159 0x20940a5803d0f5d 0x21c0068019102a 0x1ebc03a8042807b))) (q (q (w 0x2b600688248087 0x18c41d882970775 0x4d2060c03b179a 0x11ca061c4e3060a) (w 0xd4c2e840b7816e 0xb1c160824f097a 0x2dc5b881cd049a 0x12b422784d316f2)) (q (w 0x22c40148a1d01ee 0xf641ce83950862 0xf401d801901ce 0x2340ce89650132) (w 0x5bc00d010e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(5,8338491333949885218867),(6,1695930),(7,63228830932999),(8,102815948431406),(9,824239553497276463),(11,139104395567159),(12,1581242),(13,136903090692231),(15,36574212297355938035589142),(18,1581239),(19,14161666199),(21,428),(22,4612226513062418980924),(23,8486484122404553154610),(24,432),(25,75264155635162102235725938),(27,139102583791803),(28,9334894775044209459368),(29,1966266),(30,1523869),(31,83018967040070),(32,1121499123834781831),(33,130872972157233700102742063),(34,777502513860601809037712285722),(35,100953792421997814362005518),(36,8486326530504804843567),(38,7895769480029280935996),(39,9150688560678224183411),(42,76472896883739457244946546),(43,69520835506133846121111594),(45,8338914727844826472562),(46,7464236255425580073083747067961392),(47,69521278376633501658013743),(48,1072090530805345312993221902378),(49,1121499123834839191),(50,35737819201558),(51,8855364976076176875535),(52,76473745551076383328977010),(54,562999986502213658),(55,9335174030109829611634),(57,64984227425315542352191535),(59,13873068562588591906881),(60,76472638732913461467144326),(61,916145150349553536621353631794),(63,7822351843439678726283),(65,6936818029516498550830),(66,72544146400066922349740170),(67,1523758),(69,413),(70,16644522099),(71,9597673518),(73,117660294545472),(74,7600707155339020124207),(75,30790016974870),(76,1523894),(77,100617193595030),(78,69521278336062065973321750),(79,76170407264504506339655836),(80,846785747288935166056197447731),(82,76473745668169971828949106),(83,8338910223695779127410),(84,4362567735),(85,36271907132028932963270696),(86,1523790),(87,2535583470432600512978176665026598),(88,8080637769174517440559),(89,9298276030114432434290),(90,1135039062124118058),(91,8486488680434771058753),(92,9186996512698122297394),(94,120406590759051),(95,1441237650786230331),(96,616563660768578428617878298671),(97,569518614656015118688978886703),(98,842273195205484590),(99,1859630),(100,7342856270845740186177092350533696),(101,116562393989269),(102,8486470663288825004182),(105,9335174018562608398450),(106,626472924402940925382088851629),(107,9335043406478376927403),(117,65894353303307921782210586),(118,102816619053134),(119,1540297598853234743),(120,84672462856327),(122,126456051392551),(124,986406528444670087),(125,9335043393282626437235),(126,1360113478899384334),(127,1360113478899417102),(128,1117014218052878486),(132,927842139089559599),(135,4125806661722910723193016098528404945544478726),(136,995415378846400626),(137,16913399917),(138,8080516178031825715357),(140,1441218405574606903),(144,986401580642361391),(145,9335038892432046751883),(146,47834259308566),(148,911224825362320074575377195025),(149,869298094323687600),(153,1099002568590942322),(154,8080637785666051260531),(155,1360112928808026126),(156,113262650056719),(157,76473745632143375913828466),(159,175926222979120),(160,120410953375858),(168,1139547609687761010),(171,175926223011888),(178,14429937710),(181,8080367521855894339626),(183,1396146674501730326),(185,100616656707630),(186,1139540462124204220),(190,1396146674501828646),(193,76171477238713925323776114),(195,1035920284480225327),(196,63229167198250),(197,9334921798841399607343),(198,1396146124410372118),(199,7342539321923665311812695863287864),(201,1441220604597829661),(202,7121285479051029528691),(205,8080642291464701821042),(206,420),(208,12322933998028954394641),(212,416),(215,9187451431792199934086),(216,424),(224,50583642456143),(225,940943845724080294949532082274),(226,9335174024612539981938),(227,9187564036076602826866),(229,102815813951534),(230,1135012671697158205),(231,94569476735023),(232,75263971167721363864731762),(234,68727060791356),(238,563013182924054570),(241,4243215057748501389391),(246,76473745587108477003858034),(247,8486204898674880069660),(248,12618036865563303231567),(249,131951059410991),(252,63228831383590),(253,63779392733266),(254,4464621029226292109350),(255,4362567728),(256,63228831416362),(257,26391433527334),(259,8486340006663701348390),(260,94019452526638),(262,68727262290012),(267,517964540790104090),(269,4362534960),(275,534855083633995086548178124847),(276,463919145969901590),(277,5132066196407472397690141375299699),(283,9335174029561080242357),(284,1135026966690496538),(288,65894058092310014569480218),(289,1080943079768686639),(291,76473450290566367670067247),(292,1080969475833339951),(294,4362567736),(296,4169450593402942357552),(299,12618554848791562485815),(303,116011027292207),(304,119860592607258),(305,62126769504303),(308,842274297670164526),(309,1080943079768653871),(311,132503701987442),(313,102816619585650),(315,102816350888050),(316,1139513522344231051),(317,819754100241612915),(318,3800421135786149535758),(319,139104933027954),(320,6899902023371278147630),(321,8855419053358713266218),(323,91280983579209279060885518),(334,8080520683831348519046),(336,14698537099),(338,990912328974418034),(341,9150449851751534698543),(342,12415672380),(343,846779546632380530),(345,1581102),(346,1396198901304148006),(351,37480943623100255049170982),(357,12415672368),(361,9298276038360434098290),(363,8486321959278500765718),(365,105563586273341),(367,8486470650642897723439),(368,72544035327700243075948583),(370,9335174016363585175666),(371,1396198901371297830),(373,7261870225915882372859095769604143),(374,120410819158130),(375,9187523502581048852648),(376,886434588447329560670866243631),(377,1035927973074952234),(378,8043748798918967836787),(382,842267148361449518),(385,968390482211733654),(392,1396151622304055318),(404,134704335839346),(405,1523776),(406,1441257446358589596),(410,1747465378990456861),(411,139100906021032),(423,1711436585126035516),(424,4612199464522995908655),(425,1035930176594927674),(428,1657386792527921200),(430,130872972157190267312922638),(431,626472923554408671703195983919),(432,864791189852258327),(433,463901001343385614),(436,1711436585663037500),(438,12766128796983192379418),(443,9187519000632232583282),(444,5111783787106052186673450977951859),(453,986406529451376754),(457,34758646685478119228637190),(459,9334894772294222168111),(460,1139547610090717298),(463,134152364900398),(466,9799065646),(467,131955220938833),(469,828762946549137454),(470,9187564044321865908271),(474,846779545893888046),(475,1098981123281535023),(476,842273746773524594),(478,963884131925835915),(479,9298140883638609731611),(480,465521978879489530048764035118),(481,1139534964968824946),(482,94569476775983),(484,6936818045460759494702),(485,102814404665390),(486,1080969473349263407),(490,842270997189050415),(491,6899775913785283199023),(493,9334894775043001311279),(494,846779546229637167),(495,986391135013363758),(496,9335038892432046579759),(497,62870452059533946307805231),(499,837770147146031219),(504,124259646742642),(511,1121520566459342962),(520,100949475365900790123339790),(535,1017933926738862194),(540,9335174021861613166706),(544,1121499123901980838),(547,1121520564580032626),(554,623997044287575753677314777203),(565,1099002566443196530),(566,842274297670320242),(581,76473708626048742719709299),(586,1139547610493157490),(597,1499200),(602,986406527370879090),(618,1032495794575179479080858001434),(619,1139547609687883890),(627,1121520564311597170),(628,8338910223695174844530),(642,463901001410535438),(644,4243215055548873891887),(645,1558296054712623130),(646,6936818044912748806259),(654,6973707030560253460595),(655,1139543209829310579),(661,76473745587105178536190066),(662,9298086840439994327101),(665,8080637777418975797363),(667,1040449725516800150),(674,2398346971951317467174),(676,8043748803866770071667),(677,569518312461471699435135221875),(682,139102919409821),(685,968376736503914610),(692,1441214007528054831),(694,851280397144834163),(705,1121528811319795827),(707,1044962120431878259),(711,66196584758190690435940467),(713,76473745587107379573063794),(726,1103481976277581939),(727,1441187618846343197),(745,9298280537012527595635),(746,916145150349553544317935140914),(747,842273745968218226),(748,6936818045460558168178),(749,6899902032168378056819),(752,96723363809133160428929071),(757,896319142465953906),(767,9335174019114646044786),(771,950359589014364275),(827,76473561092630749182853276),(828,222652312666118),(835,3547451),(840,37783101236989371926052878),(850,3187043),(861,3547439),(870,3547447),(883,3547457),(884,222656742391880),(896,3481935),(897,3514703),(902,3449175),(904,3514711),(910,3514715),(920,3449191),(921,136355885326525),(930,1121502422705283248),(942,3481963),(958,121508921319568),(1002,4612194975767178215471),(1003,120409141239978),(1028,1139547611030061237),(1037,1121499123834757255),(1043,846779544618819726),(1065,13355960679953819361322),(1077,1139540460647653546),(1081,986403780940742794),(1084,136354006204625),(1085,3383599),(1092,3481959),(1100,116562259992721),(1105,1441214007528063023),(1112,118209782169742),(1113,11437526296992653131814),(1117,13423141001),(1118,118211527385238),(1122,139104596893867),(1129,3449143),(1130,1035949424760234190),(1138,3481903),(1146,14698111110),(1149,79169199677487),(1157,136352328237113),(1159,869297544769192109),(1160,1139516821147631770),(1162,120409073827982),(1165,12550627462),(1173,3383631),(1186,120960977617035),(1194,3481969),(1195,138553096110173),(1196,11142342363015744405542),(1202,3449203),(1211,136352328261805),(1224,1918673076490464280582),(1230,856720401243530424248489656346),(1232,16643465271),(1240,1695790),(1245,128107534688406),(1249,13208332681418425950255),(1254,11806461178466844139537),(1260,986406529451647123),(1263,990912328974688403),(1272,3416427),(1279,120409074057386),(1281,806229005225246854),(1283,9335151499467107565724),(1289,1711436585461579836),(1292,1657393389933035568),(1299,120410617782426),(1306,1035933475129811008),(1315,869297544030929050),(1320,9039899997201130422428),(1322,69521352181640139468365958),(1329,62126769537071),(1333,842273747645841542),(1335,120409141239986),(1342,1139531114798727325),(1345,113809789468811),(1346,1139516821147680944),(1348,16643530809),(1386,139100771729565),(1387,1414163272303001647),(1390,12282159242),(1395,132505379938449),(1397,139100771664029),(1402,1139540462862344379),(1415,15435980899),(1416,103911432658991),(1417,120960977551547),(1418,1139544862251253964),(1425,963870386151342219),(1427,16644776141),(1438,1974499),(1444,1139516821147566234),(1445,113809789468807),(1448,66524816007216),(1454,842273747646120104),(1469,1040450275608289415),(1473,1139547610493149365),(1477,968376736504135827),(1481,7932942225992777425031),(1483,118211392782471),(1496,104581381537576550012780570),(1510,1121528812863414441),(1522,1121496924475957398),(1525,16644751449),(1537,8154397743114857177230),(1551,1819489987075645487),(1552,120410617757883),(1553,102816485294234),(1559,120411087610010),(1575,972895730300936330),(1576,1135022565288525917),(1590,6899906535768877908119),(1592,98416425255046),(1596,124258908258418),(1605,1139513521673158810),(1608,1974318),(1612,1892398),(1623,101167351849095),(1658,6863017558368784269427),(1700,103916131229862),(1702,66497856833793073716871316),(1703,76169411027718040785748122),(1715,7600923328665922953231),(1728,1022417731935420554),(1729,13208332681419566997542),(1738,13208386727914703872047),(1741,1139544862251032757),(1748,9335174031759029797048),(1749,9335174015264610517173),(1758,69521167673662056447795350),(1766,1135009369000632363),(1786,131956832059439),(1787,1040432681274458250),(1789,76171219011314642461261996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2545692 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf4410d81f50401 0x23d467a80c3058e 0x57c29d83e71706 0xd4c1c682070a46) (w 0x20cc0d88889100a 0x33d428e8daa8187 0x16bc0c787c881b7 0x6c43ae808b0dbe)) (q (w 0x211c5878d8281d3 0xb1c06d80f382be 0x18e405680c301d2 0x6c4444860f0b4a) (w 0x30e419803b0656 0xb0c0678229108d 0xe340f740db858e 0x3cc06d41038f92))) (q (q (w 0xb1c06084b1104a 0x20cc06181cd049a 0x6c44448019016e 0x21c04c832b001a) (w 0x27205bc08d007a 0x30416184b1019e 0x3a440140c3801a 0x183c01d85a5058e)) (q (w 0xb041278ad681b7 0x27408180cf0642 0x30c258815f1006 0x3401886870182) (w 0x93431c81cc8183 0x2b406082c701b6 0xcac05b805f1066 0x234043803d0032)))) (q (q (q (w 0x17e01d85970132 0x2134401803d017d 0x23604586df0656 0x640e683bf0089) (w 0x5040e88dbc808b 0xba429540ad81ce 0x2de27384f901a6 0x200c05b8351109d)) (q (w 0x2b4648832b0002 0x26401d8597167a 0x2de006805f011a 0x640f6832d0bfd) (w 0x342cb8b3d015a 0x17c04c808b0dbe 0x2b605b808d0076 0x17c0008dcd00c1))) (q (q (w 0x7fc10a83510656 0x2dc40180ad039a 0xcac00080190062 0x18601d805f1922) (w 0x164a034c0690731 0x9fc33b8b3d07e2 0x71c006801900de 0x26401d808d00be)) (q (w 0x341a88044801b 0x21c01886871006 0xcac02f8001007a 0x3617c800180c2) (w 0x6642381130311 0xc64140860710e5 0x201dc0011846 0x9b4000403d84ce))))) (q (q (q (q (w 0x17e19d8000808b 0x2030c3430001 0x47c00040878682 0x26608d8000811b) (w 0x2056c30d0001 0x43400040b78612 0x30608b8000817f 0x2061c3150001)) (q (w 0xc4c00040d3862e 0x3a61a4800081b7 0x2079c3190001 0x44000410384e6) (w 0x4160e580008023 0x2083c33f0001 0x9dc000410b867a 0x45e1388000821b))) (q (q (w 0x208dc1c90001 0xd14000411d868e 0x49e48d8000823f 0x2096c90f0001) (w 0x97c000412f8772 0x51648a80008263 0x20a3c4390001 0x111c000415595ea)) (q (w 0x59e0ca800082c7 0x20b6cb490001 0x1f5c0004171872e 0x5ee542800082ef) (w 0x20bfca470001 0x2d74000418594fa 0x63e23580008313 0x20c8c46d0001)))) (q (q (q (w 0xedc0004195876a 0x68e1e08000833f 0x20d3c5330001 0xf2400041ad85be) (w 0x6e61e58000836b 0x20ddc2690001 0xf5400041bd9a9e 0x7261eb8000838f)) (q (w 0x20e5cb8b0001 0x45400041cd8a1a 0x7465898000822b 0x20e9cb930001) (w 0x9e400041d787b6 0x76e435800083b3 0x20f3caeb0001 0x48400041e987ba))) (q (q (w 0x7ae13780008243 0x20f6c9df0001 0x3b400041ef9842 0x7d619b800081db) (w 0x20ffc81b0001 0x1104000420187be 0x18e0318000840b 0x2103c8270001)) (q (w 0x1764000420b8bae 0x8462ed8000841f 0x210acad50001 0xf84000421994de) (w 0x88e2f58000843b 0x2112c9110001 0xdc00040a7814e 0x8a61238000806f)))))) (q (q (q (q (q (w 0x2116c55b0001 0x27fc00041c38386 0x8c614e8000845f 0x20c5c18b0001) (w 0xbf40004227844e 0x20e04180008467 0x20b2c1650001 0x29ac00040c5818a)) (q (w 0x24e0498000846b 0x2020c0410001 0x2764000423b98da 0x3e607c8000847b) (w 0x2123cc8b0001 0xabc00040398072 0x609180008497 0x35a006c00d015d))) (q (q (w 0x2be074855509f2 0x50402d81830011 0x18341f8894480b7 0x10bc099814100b6) (w 0xe608e803880b7 0x35e17481730409 0x1fe2074c2db109d 0x30a091c7f103ba)) (q (w 0x6cc05a41738636 0x1fb442987ea8307 0xb8c10242558fe2 0x35c008820902ba) (w 0x4402082328413 0x57408e81948467 0x67438680ee832b 0x21343f781651066)))) (q (q (q (w 0x26c44238825071a 0x1da077c1651066 0x20540b288330ef2 0x3244424808b004a) (w 0x18540fd407781de 0x222422b81e30a46 0x145c0d880a70a26 0x20cc423838d1076)) (q (w 0x2be057818481df 0x5ac439844f0141 0xec58780c50366 0x20941c687ef011a) (w 0xac38888471066 0x12c40f8403b82ca 0xe6408e844f05ca 0xb442740a182c6))) (q (q (w 0x20c424831b0142 0xac388803b1922 0x23441980770c1e 0x205428b8825108e) (w 0xee0b289b10566 0x21cc0a2844f007d 0xe3401d8003011e 0x23442389b1104a)) (q (w 0x1a201dc1651066 0x364092403f8a2e 0xe3441d87ef08ae 0xe7a041c847104a) (w 0x20c13f803f021a 0x594419803b1362 0xb440a403f80ee 0x212406182b30636))))) (q (q (q (q (w 0x20cc0418c910306 0x26c403b860f02ca 0xb601d803f109e 0xb407b80bf0471) (w 0xb601d89b1007e 0xee043811f02b9 0x4141048add0289 0x18c0dc8234807f)) (q (w 0xfe100803f045e 0x65411980390185 0xb406b8c91046e 0x8ec0a4403980ee) (w 0x6ec10283a50466 0x102041c24d058e 0xc6c06181b50022 0x9464880c90106))) (q (q (w 0x29c4d881b10eba 0x1dc01f81650a2e 0xeaa008c039005a 0x23c00440398376) (w 0x86c18d82130346 0x5944d880eb049a 0x30404c80f7004a 0x31c0534083858e)) (q (w 0x30401c82330106 0xfc0b280110132 0x9ea008c077005a 0x1fca016c56d0256) (w 0x10443d340398246 0x207a01fc817101e 0x203c40987bf00da 0x4664c801080db)))) (q (q (q (w 0x1de12982c902f9 0x15040c683910725 0xbc40b481dd03f2 0x73a041c817103e) (w 0x89428f827b000e 0x6dc055408782da 0x23e2828363032e 0x366a050c10b01b5)) (q (w 0x2ae0ad818b052e 0x3fa062c1690405 0x1d12063c1b111ca 0x1ac06340c980be) (w 0xb42dc81da81af 0x8a405d80ad04f6 0x2ee15f81f8815b 0x2d4410d8199021d))) (q (q (w 0x36544b2800f03ee 0x2ec0db819d0e62 0xc4366816900ee 0x97400a8678801f) (w 0x23c16888b302de 0x3c07e8221183e 0xc436686bb00ee 0x36541d980bb037e)) (q (w 0x5a40fc819d0e62 0xb4050815c801f 0x6cc06382130192 0x81200ac12102ce) (w 0x72a016c2e902f2 0x1de07081310a6e 0x98c531875500b9 0xe8c2c3405d8116))))))) (q (q (q (q (q (q (w 0x184404408f8302 0x138c02c80f280c3 0x56422a40a190e6 0x98c1638205030e) (w 0x5642e940e18022 0x3ae10283ad030e 0x1fbc07fc5691029 0x212401886e70022)) (q (w 0x163c07c8008820b 0x3e6008808d043a 0x3fa085c3a305e9 0x3fe42480310dce) (w 0xc002827b02e1 0x23c0428b7a821b 0x76441980770012 0x1de0088105005a))) (q (q (w 0x1de03b8df50021 0x24042c07d1645 0xc6c0d981cc811f 0x20541108a63018e) (w 0x5c4638814900d6 0x4404780071092 0x2672086c011021a 0x43407b808d01fe)) (q (w 0xac38e84910022 0x31c1218d6681ff 0x84406d81b30636 0x280a063c3cd04f6) (w 0x5c40028011012a 0x31e00880c7000e 0xc6c0e681b30505 0x3dc04682410486)))) (q (q (q (w 0x31e00880ff018e 0x5c4004806301e1 0x212207fc01103ae 0x9046fb82c71146) (w 0x3e407f80f70182 0x3e601681d90022 0x18c0d980d70291 0x440a9817103ce)) (q (w 0x37da07fc02d03b2 0x23406082410596 0x3e41e680ff01ee 0x1b9c063802d03b2) (w 0x1dc00880610062 0x81c0d980d680ef 0x35e18d80c78186 0x37d207cc2431029))) (q (q (w 0x73a03bc01100ee 0x71c108827b02b6 0x298a086c00501ff 0x298a06bc22101ae) (w 0x2fc40a884901d2 0xd74110884881d3 0x22c440a806b01ce 0x2564424410f8062)) (q (w 0x6cc6a4815f102a 0x18c07980db037a 0x47e0a5807d0292 0x30c06d811b0311) (w 0xf3440a81570636 0xc435d86e7023e 0x1dc01680090187 0x2052016c011020a))))) (q (q (q (q (w 0x42416082c70bc2 0x205206ec11701ba 0x5241e6806b06ba 0x37401680e301e2) (w 0x1dc00880310dce 0x19c07e402d820a 0x205410280e102be 0x30c08f82e9079a)) (q (w 0x1b9c06e86bb0012 0x1dc082802d0062 0xfc40c40678022 0x1ac1e6835d1022) (w 0x19c071814901e2 0xac018810f0e06 0x3a40828011005a 0x1674016c01100ee))) (q (q (w 0x17602e884e807f 0x205c3f48a351385 0x212403f8a63070e 0x44115838302a6) (w 0x674398802d0542 0x23c07c4067807e 0x85406d831b00ce 0x844030805904f6)) (q (w 0x1782033c0110012 0xf341794077859e 0x6cc01c80770296 0xc437380110422) (w 0x19e033803f102a 0xc435d80f5050d 0x37c0a4806b0112 0x2c4403d407f9092)))) (q (q (q (w 0x109c1e684e3018e 0x6740a489650112 0x5c4098824f18e2 0x22642480070022) (w 0x21243f483610105 0x67439880310d9a 0x1fc419808901ae 0x212401f802d0022)) (q (w 0x18413d406780ce 0xb3c135407f838e 0x205401c80770296 0xc437382110366) (w 0x19c001800500fe 0x152201cc011007e 0x74601403f81ca 0x79444c865707c6))) (q (q (w 0x36a40f481cd0c06 0x298c131831b058e 0x24404c80111092 0x18413d808d007e) (w 0xa9c3f7401d8182 0x6cc2f28203005e 0xc6c0f481cd118a 0x741e6824304d6)) (q (w 0x1842ce827b102a 0x49c01f88330182 0xb401c808d0022 0x211419987c4803b) (w 0x212440a821714c6 0xfc419801d12ae 0x23405f80f7005a 0x760088039024e)))))) (q (q (q (q (q (w 0xaec4ac81b301a5 0x241028a8302be 0x98c009831b058e 0x1aec00d801114c6) (w 0xb440a88490062 0x7400d8127003a 0x6cc1084013805a 0x205415588488037)) (q (w 0x7625580110026 0x4c0088a8904c5 0xbba009c849003a 0x7605182450b7a) (w 0x165c05784f706f1 0x54c573801c805b 0x127c22f81af005a 0x4d427181d10292))) (q (q (w 0x2402c804b00a2 0xc4200ec0130422 0xc436687ef01ea 0x165c2a580cf102a) (w 0xe600e80130022 0x87c3d485090f61 0x205400d825500ae 0x27c400480850b2e)) (q (w 0x7401c88330352 0x33200dc0130022 0x7606f85970262 0x20943f78509108d) (w 0x7441980398b2e 0x6e00980110036 0xb6a00ec5970025 0x46400787af0296)))) (q (q (q (w 0x1fbc4238b0f139a 0x4400e884d102a 0x3e00d80310dce 0x1400180ff0021) (w 0x26ec2e0400f801e 0x1e404d864f117a 0x165c07388b114aa 0x12ac544824c8037)) (q (w 0x2c40a4822f00c6 0xc6c08e801b034e 0x48400482310002 0x3c40a940018022) (w 0x4c057800101c6 0x1df40e84001801e 0x2405e80530462 0x6e09080e71162))) (q (q (w 0x2054426804d109d 0x52418d822f00c6 0x4d40d3823100b2 0x6e090801b0b1e) (w 0xb401d8d4d0229 0x37ea016c1ff0082 0xbdc4bb89bb0136 0xb45938879097e)) (q (w 0xf465781530196 0x71c0a4822708be 0x38c07888730b1e 0x484000801b0006) (w 0x600780130022 0x20d200dc0e70a95 0x8ec04e81b30176 0x20ca016c15f019e))))) (q (q (q (q (w 0xb45f2824f005e 0x12c4102862f0bca 0x18e42ac8bcd05d2 0x2132016c59703b2) (w 0xee412802f81de 0x75c004801b005a 0x35200dc5970022 0x81408e824703be)) (q (w 0x11c216802f0082 0x67438189650baa 0x8c01082f50056 0x71c0a4824f00d6) (w 0x165c00d800301c6 0x152a00dc01103ae 0x6b2016c0e70b2e 0x4c008802d0b2e))) (q (q (w 0x3ca016c00f0002 0x18c56e815d0236 0x1ec02185d4805f 0x524127823500fa) (w 0x6744b2802f0092 0x3ac17182e90062 0x400d80110b2e 0x6e0168013001e)) (q (w 0x6c017c5970075 0x4c0078001005a 0xb1c47d821a8037 0xbd40178205102a) (w 0x3c40a480230042 0x400d800501c6 0x16640098011001e 0x31c40e340018026)))) (q (q (q (w 0x42a002c0110542 0x3e07280c1011a 0x16b407d88d5140d 0x5c054831b03d2) (w 0x2fc3f788150182 0x23405f8239011a 0xdb4419401b81ee 0x6c010c02b0e3a)) (q (w 0x3dc0098011003a 0x35200dc001011a 0x76020858b02ea 0x13c24581010ca9) (w 0xa4162803d016e 0x264004808d05ea 0x54a011c0e70182 0x8c020801d047e))) (q (q (w 0xe6c0e980bf0026 0xbd401482c5016e 0x30404c8009011a 0x64c3e2401d81ce) (w 0x1b9c2968bb10a16 0xac018824d0e3a 0xb1c00e895700da 0x26407b800903a6)) (q (w 0x404680c1017e 0x23407b80210036 0x600985990002 0x94055827b0449) (w 0x6e0f98a188027 0x22c3aa8849109e 0x4009814f074e 0x862cb801d8022)))))))) (q (q (q (q (q (q (w 0x9400881390029 0x15c10980c8802b 0x940d9811b02ba 0x93c16b87ee8047) (w 0x5fc0ae805f01a6 0x152c06780090046 0x740a78583002a 0x440008021004a)) (q (w 0x3d44d082e6802b 0x2402881490fde 0x9401886cd02ce 0x8400a80110002) (w 0x5240a78094802b 0x4400a800701be 0x6c04940078002 0xd940a783a71092))) (q (q (w 0x20cc01c808b0eaa 0x40088025000e 0x1c001810c800f 0x1e00080250022) (w 0x2b46fa4015824e 0x440078239004a 0x23405f80f70002 0x20ea007c015000e)) (q (w 0x20cc00ac957042e 0x23405f800f006e 0x1e000800701ee 0x1fba007c5990025) (w 0x1ac043813705c2 0x3c10380c7008a 0x5b411281b3029e 0xc435d8007020e)))) (q (q (q (w 0x3e00080250022 0x141c2128c2f094d 0x4c40f6823d144e 0x140a680090292) (w 0x4e5cb80110542 0x9410881b30031 0x1c2ce800f0002 0x3c2cc8006801f)) (q (w 0x3d40f980fc801f 0x1ac2cc80310d76 0x53c00780df0292 0x401280110b3a) (w 0xfc093400f800e 0x3e003800f011a 0x2400cc0250779 0x6e0008007001e))) (q (q (w 0x4c40a4842703dd 0x6c0038011000a 0x95c05c8bea800b 0x71c12787ef1076) (w 0x20cc008802b0e22 0x1c0078019004a 0x6408680050002 0x1c00080250022)) (q (w 0x2fc00a4005801e 0x20cc00280f7011a 0x6000800f006e 0x712002c27f0149) (w 0xcc400640078002 0x93c15a400d8152 0x3dc0b981d4801f 0x2b7410540158366))))) (q (q (q (q (w 0x72200dc001011a 0x28c0a1807d0102 0xe9c24a81ab034a 0x102c20182510aa6) (w 0x54458a831b02ba 0x4ec08885770caa 0x88413f8061000e 0x7600880011092)) (q (w 0x13944ab808d0549 0x1ebc0a582db0faa 0x21ec49589550252 0x213c2b486df0dca) (w 0x442480110fde 0x764128815003a 0x16404f813d02ed 0xe2c152819b144e))) (q (q (w 0x37d2010c08d0282 0x212200ec011003a 0x14163802384c6 0x440a801100c2) (w 0x88402e4005803a 0x7428d8df4803b 0x205430780051092 0x98c00840058022)) (q (w 0x2124002890b102a 0x213c167800c800b 0x400887ef01ea 0x42cb806f001b) (w 0x3d406c8064803b 0x165c00e88330fde 0x7600288150022 0x2340bb84b50335)))) (q (q (q (w 0x25c06783028053 0x7a42c4824f0652 0x5c1e186570caa 0x5f2015c0010022) (w 0xc6c0f4824f01ea 0x5c018824d0d9a 0x3200bc0110b2e 0x242c3f780170b2e)) (q (w 0x1640a8005003a 0x64200bc0230021 0x7640bc801d855a 0xd4051402d8002) (w 0xdfc20081590492 0x145c016850706ae 0x4f40a98a51031e 0xc6c05081d105da))) (q (q (w 0x78402c83c50096 0x6c11782190006 0x40c40a8011011a 0x152001c001000a) (w 0x4bc16080c11b02 0x4411680e7038e 0xb600080050206 0x644125817903e9)) (q (w 0x29c28b8023058e 0x1440a8011005a 0x1352011c0030002 0x1b843e3883b05b6) (w 0x2fc163813f005f 0x82c160822101ee 0x40c00880e71092 0x1782018c001109e)))))) (q (q (q (q (q (w 0x3dc05f82c7005e 0x40c008820b0582 0xc0118001109e 0x72017c815000a) (w 0x83c18d85170a6a 0xc4053802f01c6 0x400288150046 0x1ccc26f40038006)) (q (w 0x6c117821900b2 0x63c0538147011a 0x40c2cb802d0a2e 0x313a00ec001000a) (w 0x88c0c780b30c52 0xb0406080091b02 0x8b407381c7025e 0x8e00081030022))) (q (q (w 0x28c0af82130a89 0xdfc2008d491176 0x4f42838153037a 0x12c18d82ed03a2) (w 0x6cc0f08059078a 0x6c11782190142 0x440008103011a 0x20540028003003a)) (q (w 0x6c59e80a68037 0x14001801d0046 0x5a40fe40038002 0x1fa440c8817103a) (w 0x6e2ce8002800b 0x2341508b4b0011 0x21241ff835e8013 0x67c013800900d2)))) (q (q (q (w 0x145c008827f0732 0x32004c0010b32 0x24000840f01da 0x26001801b102a) (w 0x1440c80731065 0x103c07687e91216 0x2440e80010006 0x1664008801b102e)) (q (w 0x242c00b40058006 0xc20780ed0012 0xc2cc80050002 0x135c00381108007) (w 0x4b40f440058002 0x6340b7824f058e 0xc6c00540078022 0x260008007031a))) (q (q (w 0xddc0a08a270065 0xb54175400b8002 0x41c002400d909a 0x23400540058b3a) (w 0x98400a80b48017 0x1d43484015909e 0x53c1d381f30f5e 0x2c42788251076)) (q (w 0x165c0088849000a 0xe2409240058b3a 0x3144277844f0dd2 0xcd41b4834f08fe) (w 0x2439486a502c2 0x3640e185110a2a 0x1f1c41288490226 0x146c0a6808d109e))))) (q (q (q (q (w 0xdc000859d0b2e 0x674469808b0f12 0x1441981a913e2 0x2122004c0110006) (w 0xdc0048957002a 0x5342cb859d000a 0x4cc50340058006 0x261ff810704fe)) (q (w 0x404680130041 0x33c12782d68017 0x113c0668c790027 0x20ec13081c101ee) (w 0x255c0088025104a 0x145c00483ff0016 0x4001814d000a 0x15040688990802b))) (q (q (w 0x14141ac800700e2 0xc6c14788d3018a 0x6740f987af0eaa 0x53c04581d5041a) (w 0x213c07a88470226 0x255c00a85991092 0x941ff80090016 0xc0008011029a)) (q (w 0x9f2003c0050a2e 0x1ebc423882500ea 0x1c4198011029e 0x2d2a004c0050006) (w 0xa840e481c70026 0x440028025011a 0x2e00080030012 0x71c07a800f1695)))) (q (q (q (w 0x400880190392 0x3640c6400f804a 0x304274824f01ea 0x234c004800b001e) (w 0x145c0038833033a 0xc0128001000a 0x284c42740058022 0x50418d810718a2)) (q (w 0x1e424808d0052 0x20940a781a10f5d 0x1e240a680071076 0xc0d887010116) (w 0x1e00088490022 0x16a004c5970b3a 0x940008029020e 0x16e4163817a8017))) (q (q (w 0x3e08381550056 0x3d442682d502f9 0x44400782d3049e 0x9400381eb0016) (w 0x44001819d11a6 0x400280090a2e 0x21240068846800f 0x234c00480070b32)) (q (w 0x44002819d0e62 0x36416a801e800f 0x2fac4198001109a 0x943f78005000e) (w 0x6 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  intro h48 h55 h59 h61 h76 h79 h80 h95 h97 h111 h112 h117 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have good : Claims4 f s2545692 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4055,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1155 u55 55),(R u98 Z1942 98),Z2998⟩,⟨(R u79 Z331 79),(R Z1287 u81 81),(R u98 Z2145 98),Z3333⟩,⟨Z628,(R Z1470 u61 61),(R Z2377 u112 112),Z3684⟩,⟨Z963,(R u98 Z1736 98),(R u53 Z2762 53),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,(R Z1984 u55 55),(R Z3095 u59 59)⟩,⟨(R Z378 u16 16),Z1337,Z2205,Z3458⟩,⟨Z663,Z1503,Z2610,Z3756⟩,⟨(R u82 Z999 82),Z1791,(R u127 (R u119 Z2852 119) 127),Z3900⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1225,Z2047,(R Z3199 u61 61)⟩,⟨Z455,(R (R Z1390 u95 95) u123 123),Z2276,Z3561⟩,⟨(R u80 (R u79 Z751 79) 80),Z1532,Z2654,Z3801⟩,⟨(R u53 Z1043 53),(R u98 Z1828 98),(R Z2911 u128 128),Z3949⟩⟩,⟨⟨⟨Z276,Z4166,Z276,Z276⟩,(R Z1256 u17 17),Z2093,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z554,Z1421,(R Z2327 u125 125),Z3615⟩,⟨Z922,(R u63 Z1568 63),(R Z2696 u114 114),Z3832⟩,⟨(R u82 Z1107 82),Z1887,(R Z2963 u125 125),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4062,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1167,(R u98 Z1949 98),(R Z3015 u114 114)⟩,⟨(R u79 Z335 79),(R u18 Z1297 18),(R u98 Z2157 98),Z3341⟩,⟨(R u79 Z645 79),Z1479,(R u63 Z2394 63),Z3716⟩,⟨(R Z967 u81 81),Z1751,Z2793,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,(R u119 Z2003 119),Z3113⟩,⟨(R u1 Z420 1),Z1346,(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨Z677,Z1508,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨(R u82 Z1009 82),(R Z1795 u97 97),Z2872,Z3906⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4137 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1230,(R Z2061 u112 112),Z3220⟩,⟨(R (R Z507 u66 66) u76 76),Z1395,(R Z2299 u61 61),Z3577⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1536,Z2665,Z3808⟩,⟨Z1057,(R u98 Z1839 98),Z2922,Z3955⟩⟩,⟨⟨(R Z299 u66 66),Z1264,Z2106,(R u63 Z3269 63)⟩,⟨Z558,Z1429,Z2337,Z3620⟩,⟨Z935,Z1628,(R u53 Z2707 53),Z3839⟩,⟨(R u82 Z1115 82),(R (R Z1903 u97 97) u117 117),Z2968,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4068,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1176 u95 95),Z1960,Z3082⟩,⟨(R u79 Z344 79),(R u18 Z1308 18),Z2170,Z3399⟩,⟨Z650,(R (R Z1495 u95 95) u125 125),Z2488,Z3722⟩,⟨(R u18 Z972 18),Z1766,(R (R Z2801 u114 114) u117 117),Z3879⟩⟩,⟨⟨⟨Z173,Z4114,Z173,Z173⟩,Z1210,Z2017,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z426 1),(R Z1366 u59 59),Z2223,Z3536⟩,⟨(R Z694 u16 16),Z1515,(R u119 Z2627 119),Z3787⟩,⟨Z1021,(R u34 Z1801 34),(R Z2883 u55 55),Z3912⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4154,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,Z2067,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u12 Z515 12),Z1401,Z2307,Z3591⟩,⟨(R u80 Z817 80),Z1546,Z2681,Z3817⟩,⟨(R (R Z1074 u81 81) u117 117),Z1852,(R (R Z2938 u59 59) u61 61),Z3960⟩⟩,⟨⟨Z306,Z1273,(R Z2114 u97 97),Z3318⟩,⟨(R (R u12 Z588 12) u16 16),(R Z1443 u76 76),Z2361,Z3639⟩,⟨(R Z941 u17 17),(R Z1632 u16 16),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3847⟩,⟨Z1126,(R u34 Z1910 34),Z2978,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,Z1976,Z3089⟩,⟨Z354,(R u82 Z1325 82),(R Z2195 u59 59),Z3439⟩,⟨(R u79 Z657 79),(R (R Z1499 u95 95) u125 125),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3737⟩,⟨(R u18 Z985 18),Z1780,(R u127 (R u119 Z2840 119) 127),Z3883⟩⟩,⟨⟨⟨Z194,Z4123,Z194,Z194⟩,Z1217,Z2040,Z3177⟩,⟨(R u65 Z447 65),Z1375,Z2252,Z3542⟩,⟨(R u80 Z700 80),Z1525,(R Z2644 u123 123),Z3793⟩,⟨(R u53 Z1032 53),(R u34 Z1813 34),(R u119 Z2889 119),Z3917⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1247,Z2080,(R Z3229 u128 128)⟩,⟨(R u12 Z522 12),Z1407,(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨(R u82 Z907 82),(R u63 Z1557 63),Z2691,Z3828⟩,⟨(R u18 Z1083 18),(R u53 Z1872 53),(R (R Z2959 u123 123) u125 125),Z4022⟩⟩,⟨⟨Z319,(R Z1282 u81 81),(R u34 Z2122 34),Z3325⟩,⟨Z624,Z1447,Z2365,Z3670⟩,⟨Z952,(R (R Z1654 u95 95) u128 128),(R u53 Z2755 53),Z3858⟩,⟨Z1140,(R u34 Z1922 34),Z2992,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4056 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1156,(R u98 Z1943 98),Z3003⟩,⟨Z332,Z1288,(R u98 Z2148 98),Z3335⟩,⟨Z637,(R Z1471 u61 61),(R Z2378 u112 112),Z3686⟩,⟨(R Z964 u81 81),(R u98 Z1739 98),Z2767,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1192,(R u119 Z1987 119),(R Z3096 u59 59)⟩,⟨Z402,Z1341,Z2211,Z3488⟩,⟨Z664,Z1504,(R (R Z2615 u55 55) u59 59),Z3757⟩,⟨(R u82 Z1000 82),Z1792,(R u119 (R Z2855 u117 117) 119),Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1226,Z2053,(R Z3200 u61 61)⟩,⟨(R u12 Z460 12),(R (R Z1392 u95 95) u123 123),Z2281,Z3572⟩,⟨(R u80 (R u79 Z752 79) 80),Z1533,Z2655,Z3803⟩,⟨(R Z1044 u17 17),(R u98 Z1836 98),Z2912,Z3950⟩⟩,⟨⟨⟨Z281,Z4167,Z281,Z281⟩,(R Z1259 u17 17),Z2096,(R u63 Z3265 63)⟩,⟨(R u79 Z555 79),Z1424,(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z924,(R u63 Z1571 63),(R Z2697 u114 114),Z3833⟩,⟨(R u82 Z1108 82),Z1893,(R (R Z2964 u123 123) u125 125),Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,(R u119 Z1168 119),(R u98 Z1950 98),(R Z3016 u114 114)⟩,⟨(R u79 Z340 79),(R u18 Z1299 18),(R u98 Z2158 98),Z3382⟩,⟨(R u79 Z646 79),Z1481,(R u63 Z2396 63),Z3718⟩,⟨(R Z969 u81 81),Z1752,Z2794,Z3874⟩⟩,⟨⟨⟨Z139,Z4111,Z139,Z139⟩,Z1200,(R Z2006 u111 111),Z3117⟩,⟨(R u1 Z421 1),Z1355,(R Z2220 u123 123),Z3498⟩,⟨Z679,Z1509,(R u119 Z2621 119),Z3774⟩,⟨(R u82 Z1010 82),(R Z1796 u97 97),Z2878,Z3907⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4138 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1231,(R Z2062 u112 112),Z3221⟩,⟨(R (R Z509 u66 66) u76 76),(R u12 Z1397 12),(R Z2300 u61 61),Z3578⟩,⟨(R u80 (R u79 Z805 79) 80),Z1539,(R Z2671 u50 50),Z3809⟩,⟨Z1063,(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨Z300,Z1265,Z2109,(R u63 Z3271 63)⟩,⟨(R Z562 u76 76),Z1433,Z2339,Z3632⟩,⟨Z936,(R Z1629 u16 16),(R u53 Z2710 53),Z3840⟩,⟨(R u82 Z1119 82),(R (R Z1904 u97 97) u117 117),Z2971,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,Z1969,Z3083⟩,⟨(R u79 Z346 79),(R u82 Z1316 82),Z2185,Z3434⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),(R u53 Z2499 53),Z3724⟩,⟨(R u18 Z974 18),(R Z1768 u33 33),(R (R Z2802 u114 114) u117 117),Z3880⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z4115 u48 48) u112 112),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1211,Z2021,(R Z3121 u123 123)⟩,⟨(R u65 Z441 65),(R Z1367 u59 59),(R u12 Z2232 12),Z3538⟩,⟨(R Z695 u16 16),Z1516,(R u119 Z2632 119),Z3789⟩,⟨Z1023,(R u34 Z1802 34),(R Z2884 u55 55),Z3914⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1239,Z2070,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u12 Z516 12),(R u12 Z1402 12),Z2309,Z3593⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),Z1547,Z2682,Z3823⟩,⟨(R (R Z1075 u81 81) u117 117),(R u53 Z1855 53),Z2947,Z4017⟩⟩,⟨⟨Z307,Z1274,(R Z2115 u97 97),Z3319⟩,⟨(R (R u12 Z590 12) u16 16),(R Z1444 u76 76),Z2362,Z3641⟩,⟨Z948,(R u80 Z1644 80),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3848⟩,⟨Z1129,(R u34 Z1911 34),(R Z2989 u50 50),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,(R Z1979 u55 55),(R Z3092 u59 59)⟩,⟨Z356,(R u82 Z1328 82),(R Z2196 u59 59),Z3446⟩,⟨(R u79 Z658 79),Z1500,Z2594,Z3738⟩,⟨(R u18 Z986 18),Z1781,(R u127 (R u119 Z2841 119) 127),Z3884⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4124 u48 48) u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1222,Z2041,Z3192⟩,⟨(R u65 Z449 65),Z1381,Z2257,Z3543⟩,⟨(R u80 Z701 80),Z1527,Z2647,Z3794⟩,⟨Z1037,Z1824,(R u119 Z2891 119),Z3944⟩⟩,⟨⟨⟨Z244,Z4163,Z244,Z244⟩,Z1248,Z2083,(R u63 Z3235 63)⟩,⟨Z528,(R u12 Z1410 12),(R Z2324 u111 111),Z3602⟩,⟨(R u82 Z910 82),(R u63 Z1560 63),Z2692,Z3829⟩,⟨(R u18 Z1089 18),(R Z1874 u33 33),(R (R Z2960 u123 123) u125 125),Z4023⟩⟩,⟨⟨(R Z322 u15 15),(R Z1283 u81 81),(R u34 Z2125 34),Z3327⟩,⟨Z625,Z1452,Z2374,Z3680⟩,⟨Z953,(R u34 Z1719 34),(R u53 Z2756 53),Z3859⟩,⟨(R Z1151 u55 55),(R u98 Z1932 98),Z2994,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u119 Z1159 119),(R u98 Z1944 98),Z3004⟩,⟨Z333,(R u18 Z1290 18),(R u98 Z2151 98),Z3337⟩,⟨Z638,(R Z1473 u61 61),(R Z2379 u112 112),Z3688⟩,⟨(R Z965 u81 81),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2768,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4105 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1197,Z1997,Z3111⟩,⟨Z406,Z1342,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨Z669,Z1506,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u82 Z1007 82),(R Z1793 u97 97),Z2859,Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2056,(R Z3201 u61 61)⟩,⟨(R u12 Z471 12),(R (R Z1393 u95 95) u123 123),Z2294,Z3574⟩,⟨(R u80 (R u79 Z755 79) 80),Z1534,Z2656,Z3805⟩,⟨Z1051,(R u98 Z1837 98),Z2920,Z3951⟩⟩,⟨⟨(R Z294 u66 66),(R Z1260 u17 17),Z2102,(R u63 Z3266 63)⟩,⟨(R u79 Z556 79),Z1425,Z2329,Z3617⟩,⟨Z926,Z1606,(R Z2699 u114 114),Z3835⟩,⟨(R u82 Z1109 82),(R (R Z1899 u97 97) u117 117),Z2965,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 Z1171 119),Z1955,(R Z3017 u114 114)⟩,⟨(R u79 Z341 79),(R u18 Z1303 18),(R u98 Z2160 98),Z3384⟩,⟨(R u79 Z647 79),Z1490,(R u63 Z2399 63),Z3719⟩,⟨Z970,Z1763,Z2795,Z3875⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4112,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1201,Z2011,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R Z1363 u59 59),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨Z691,Z1510,Z2623,Z3784⟩,⟨(R u82 Z1011 82),Z1799,(R Z2880 u55 55),Z3908⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4139 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1234,(R Z2063 u112 112),Z3222⟩,⟨(R (R Z511 u66 66) u76 76),Z1399,(R Z2301 u61 61),Z3579⟩,⟨(R u80 (R u79 Z806 79) 80),Z1541,(R Z2673 u50 50),Z3810⟩,⟨(R (R Z1071 u81 81) u117 117),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨Z303,Z1267,(R Z2111 u97 97),(R u63 Z3273 63)⟩,⟨(R u12 Z573 12),Z1438,Z2348,Z3633⟩,⟨Z937,(R Z1630 u16 16),(R u53 Z2719 53),Z3841⟩,⟨(R u82 Z1120 82),Z1905,Z2972,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4070 u48 48) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1184,Z1971,Z3085⟩,⟨Z349,(R u82 Z1319 82),(R Z2191 u59 59),Z3436⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u18 Z981 18),Z1777,(R (R Z2804 u114 114) u117 117),Z3881⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4118,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1213,Z2027,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1369,(R u12 Z2233 12),Z3539⟩,⟨(R Z697 u16 16),Z1519,(R u119 Z2633 119),Z3791⟩,⟨Z1025,(R u34 Z1810 34),(R u119 Z2886 119),Z3915⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4156,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,Z2074,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u12 Z520 12),(R u12 Z1404 12),Z2311,Z3594⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1551,Z2683,Z3826⟩,⟨Z1076,(R u53 Z1866 53),Z2948,Z4018⟩⟩,⟨⟨Z310,Z1277,(R Z2116 u97 97),Z3323⟩,⟨(R (R u12 Z591 12) u16 16),(R Z1445 u76 76),Z2363,Z3644⟩,⟨Z949,(R u80 Z1646 80),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3849⟩,⟨Z1130,(R u34 Z1916 34),(R Z2990 u50 50),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,(R Z1982 u55 55),(R Z3093 u59 59)⟩,⟨Z360,(R u82 Z1329 82),Z2198,Z3452⟩,⟨(R u79 Z659 79),Z1501,Z2597,Z3739⟩,⟨(R u82 Z997 82),Z1789,(R u127 (R u119 Z2849 119) 127),Z3885⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4127,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1223,Z2043,Z3195⟩,⟨(R u65 Z450 65),(R Z1388 u95 95),(R (R Z2271 u76 76) u112 112),Z3553⟩,⟨(R u80 Z713 80),Z1528,Z2652,Z3799⟩,⟨(R u53 Z1038 53),(R u98 Z1826 98),(R u119 Z2892 119),Z3945⟩⟩,⟨⟨⟨Z249,Z4164,Z249,Z249⟩,Z1251,(R Z2086 u33 33),(R u63 Z3236 63)⟩,⟨(R u79 Z550 79),(R u12 Z1413 12),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z1562 63),Z2693,Z3830⟩,⟨(R u18 Z1095 18),Z1880,(R (R Z2961 u123 123) u125 125),Z4024⟩⟩,⟨⟨(R u79 Z328 79),(R Z1285 u81 81),(R u34 Z2131 34),Z3328⟩,⟨Z626,Z1455,Z2375,Z3682⟩,⟨Z960,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u53 Z2757 53),Z3860⟩,⟨(R Z1153 u55 55),(R u98 Z1936 98),Z2995,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1162 119),(R u98 Z1948 98),(R Z3013 u114 114)⟩,⟨(R u79 Z334 79),(R u18 Z1293 18),(R u98 Z2154 98),Z3339⟩,⟨(R Z640 u15 15),Z1478,(R Z2381 u112 112),Z3706⟩,⟨(R Z966 u81 81),Z1746,(R Z2779 u50 50),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1198,(R u119 Z2000 119),Z3112⟩,⟨(R u1 Z408 1),Z1343,(R Z2218 u111 111),Z3495⟩,⟨Z671,Z1507,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u82 Z1008 82),(R Z1794 u97 97),Z2870,Z3903⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4135 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1228,(R Z2059 u112 112),(R Z3202 u61 61)⟩,⟨(R u12 Z472 12),Z1394,(R Z2297 u61 61),Z3575⟩,⟨(R u79 Z761 79),Z1535,Z2664,Z3806⟩,⟨Z1052,(R u98 Z1838 98),Z2921,(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨(R Z295 u66 66),Z1262,Z2103,(R u63 Z3268 63)⟩,⟨(R u79 Z557 79),Z1427,Z2335,Z3619⟩,⟨Z934,Z1617,(R u53 Z2706 53),Z3837⟩,⟨(R u82 Z1113 82),(R (R Z1901 u97 97) u117 117),Z2966,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4067,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u119 Z1174 119),Z1958,Z3071⟩,⟨(R u79 Z343 79),(R u18 Z1306 18),(R u98 Z2163 98),Z3397⟩,⟨(R u79 Z648 79),(R Z1494 u95 95),(R (R Z2404 u15 15) u48 48),Z3721⟩,⟨(R u18 Z971 18),Z1765,Z2799,Z3877⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4113,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1202,Z2014,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R Z1364 u59 59),(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨(R Z692 u16 16),Z1513,(R u119 Z2626 119),Z3786⟩,⟨(R u82 Z1012 82),(R u34 Z1800 34),(R Z2881 u55 55),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4140 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,Z2064,Z3223⟩,⟨Z512,(R u12 Z1400 12),(R Z2302 u61 61),Z3589⟩,⟨(R u80 (R u79 Z811 79) 80),Z1542,Z2678,Z3813⟩,⟨(R (R Z1072 u81 81) u117 117),Z1850,(R (R Z2935 u59 59) u61 61),Z3959⟩⟩,⟨⟨Z304,Z1268,(R Z2112 u97 97),Z3317⟩,⟨(R (R u12 Z586 12) u16 16),(R Z1441 u76 76),Z2349,Z3635⟩,⟨(R Z940 u17 17),(R Z1631 u16 16),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3842⟩,⟨(R u82 Z1121 82),(R u34 Z1906 34),Z2977,(R (R Z4041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1185,Z1973,Z3088⟩,⟨Z353,(R u82 Z1323 82),(R Z2193 u59 59),Z3437⟩,⟨(R u79 Z656 79),(R Z1498 u125 125),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3735⟩,⟨(R u18 Z983 18),Z1779,(R u127 (R u119 Z2837 119) 127),Z3882⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4120,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1214,Z2030,(R Z3123 u128 128)⟩,⟨(R u65 Z446 65),Z1370,(R u12 Z2239 12),Z3540⟩,⟨(R u80 Z699 80),Z1520,(R u119 Z2639 119),Z3792⟩,⟨(R u53 Z1027 53),(R u34 Z1811 34),(R u119 Z2888 119),Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1245,Z2076,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u12 Z521 12),(R u12 Z1406 12),Z2320,Z3595⟩,⟨(R u82 Z906 82),Z1552,Z2690,Z3827⟩,⟨(R u18 Z1081 18),(R u53 Z1868 53),Z2958,Z4019⟩⟩,⟨⟨Z316,Z1280,Z2117,Z3324⟩,⟨Z618,(R Z1446 u76 76),Z2364,Z3658⟩,⟨Z951,(R u80 Z1649 80),Z2753,Z3854⟩,⟨Z1132,(R u34 Z1917 34),(R Z2991 u50 50),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,(R Z1983 u55 55),(R Z3094 u59 59)⟩,⟨(R Z377 u16 16),(R u82 Z1332 82),Z2200,Z3456⟩,⟨(R u79 Z660 79),Z1502,Z2598,Z3741⟩,⟨(R u82 Z998 82),Z1790,(R u127 (R u119 Z2850 119) 127),Z3886⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,Z2044,(R Z3198 u61 61)⟩,⟨(R u65 Z452 65),(R (R Z1389 u95 95) u123 123),(R (R Z2275 u76 76) u112 112),Z3559⟩,⟨Z722,Z1530,Z2653,Z3800⟩,⟨(R u53 Z1039 53),(R u98 Z1827 98),(R u119 Z2895 119),Z3946⟩⟩,⟨⟨⟨Z261,Z4165,Z261,Z261⟩,Z1254,Z2091,(R u63 Z3246 63)⟩,⟨(R u79 Z551 79),(R u12 Z1414 12),(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨Z917,(R u63 Z1566 63),(R Z2694 u114 114),Z3831⟩,⟨(R u82 Z1103 82),Z1882,(R Z2962 u123 123),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨Z330,(R Z1286 u81 81),(R u34 Z2134 34),Z3331⟩,⟨Z627,(R Z1469 u61 61),(R Z2376 u112 112),Z3683⟩,⟨Z961,(R u98 Z1735 98),(R u53 Z2761 53),Z3861⟩,⟨(R Z1154 u55 55),(R u98 Z1937 98),Z2997,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
