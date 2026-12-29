import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138550948364346) (lf 141838208024582) (lf 141838208024582)) (lf 15637881001) (lf 129206509478091) (lf 1085497268139327664)) (node (lf 44533509398537) (lf 7583703087) (lf 63228026216531) (lf 3285391)) (node (lf 7896026205551422750854) (lf 12416639143) (lf 51133398278219) (lf 3244363)) (node (lf 87971601793174) (lf 1135011022429913260) (lf 7584161895) (lf 3473791))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 7315497035) (lf 2007157)) (node (lf 5570256915) (lf 1080961229026328720) (lf 1744981) (lf 3359007)) (node (lf 32437673615379) (lf 466969) (lf 1810525) (lf 3490139)) (node (lf 88521357631641) (lf 14228750536) (lf 59930565173323) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 138554572243056) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 1695823) (lf 1892567)) (node (lf 117108257235091) (lf 133602810945683) (lf 9003002018649834406036) (lf 3522863)) (node (lf 102815008776339) (lf 103916399648939) (lf 995415378645057692) (lf 3178861)) (node (lf 30239724199943) (lf 118211393151111) (lf 68726792478797) (lf 131951865233436))) (node (node (lf 918828891648401546) (lf 3288719403) (lf 12396576851988690042896) (lf 1711436585662906428)) (node (lf 100615582834835) (lf 12148170901) (lf 14430134471) (lf 3350935)) (node (lf 103914386186381) (lf 68723570860077) (lf 57731273482279) (lf 3252619)) (node (lf 1035923583082487942) (lf 14027399305) (lf 1135037413930401964) (lf 126455514972206)))) (node (node (node (node (lf 9799024774) (lf 128656685744206) (lf 9799024774) (lf 9799024774)) (lf 32438747504683) (lf 129206375243915) (lf 63228563054643)) (node (lf 792721505079361672) (lf 7583703081) (lf 12470512453668838203410) (lf 3416479)) (node (lf 84122774184073) (lf 12282290327) (lf 12765561280206010400794) (lf 3244369)) (node (lf 10738720918) (lf 4094042145) (lf 7047274537) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 1917034) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 7315628109) (lf 8389566549)) (node (lf 14161191059) (lf 32439284441139) (lf 7852466261) (lf 3522847)) (node (lf 50031738740763) (lf 101717040857240) (lf 51133398229021) (lf 3514795)) (node (lf 88521290514584) (lf 56630687899719) (lf 1630362445917274154) (lf 1245208))) (node (node (lf 11476770955) (lf 12684992683) (lf 12322848423588720623686) (lf 7852597337)) (node (lf 1237015) (lf 837769598330101906) (lf 48934106587159) (lf 3359031)) (node (lf 120409073901723) (lf 846779546229620890) (lf 6376087583) (lf 3285391)) (node (lf 10846928735012546469894) (lf 1646665) (lf 13429734148749316948012) (lf 102265185058846))) (node (node (lf 5301854225) (lf 97318524510375) (lf 114912858284177) (lf 139104127525053)) (node (lf 118208171548823) (lf 16443187381) (lf 972895731106496662) (lf 3473729)) (node (lf 8117288054694580748428) (lf 4094009373) (lf 1612345848116068390) (lf 3449251)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 119858981978166)))) (node (node (node (node (lf 581639) (lf 126458199326806) (lf 581639) (lf 581639)) (lf 58827831894059) (lf 129207314768011) (lf 1666395090623021106)) (node (lf 936845490254913672) (lf 132503030849709) (lf 120410819158163) (lf 3547567)) (node (lf 7969822190145161576596) (lf 3825655861) (lf 121510733373595) (lf 3408215)) (node (lf 18144022470673) (lf 175925887369248) (lf 132506789404873) (lf 102264245534736))) (node (node (node (lf 110512261177481) (lf 128658296356966) (lf 110512261177481) (lf 110512261177481)) (lf 1053937981860438154) (lf 15906480331) (lf 139104664576181)) (node (lf 12013756563) (lf 32439284424723) (lf 14832804051) (lf 3260709)) (node (lf 87421711769739) (lf 1531963) (lf 12839492372788570325020) (lf 3359079)) (node (lf 1417385) (lf 12027664488512367419398) (lf 129758144512202) (lf 100066027552796))) (node (node (lf 13624500363) (lf 11879686285) (lf 114363102478534) (lf 206715971502136)) (node (lf 30238650327059) (lf 3825639475) (lf 52232641470487) (lf 3522871)) (node (lf 8043618171440365453450) (lf 846779546229620890) (lf 1859683) (lf 3482023)) (node (lf 96218610196615) (lf 7047159881) (lf 132507057873101) (lf 1294366))) (node (node (lf 5301985291) (lf 11812593830) (lf 1080978823360118984) (lf 139104060407996)) (node (lf 100615985488019) (lf 1499191) (lf 5973401625) (lf 3195205)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 15638257831) (lf 3391869)) (node (lf 7046897705) (lf 58829979623499) (lf 132507057856721) (lf 131953610063926)))) (node (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 10994736874783114616842) (lf 1053962173398212746) (lf 16309313747)) (node (lf 1812127763) (lf 132503030833297) (lf 981902380739747986) (lf 3490065)) (node (lf 1269787) (lf 3825655849) (lf 120960977617050) (lf 3211609)) (node (lf 2214846481) (lf 178126521466952) (lf 1080992019110232232) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 14027432077) (lf 138554908508340)) (node (lf 1220629) (lf 11289920815357093109778) (lf 16443449557) (lf 3162411)) (node (lf 120407060603027) (lf 1414163272303001642) (lf 121510733389981) (lf 3359083)) (node (lf 1368103) (lf 113812943986823) (lf 1941613) (lf 119857237147676))) (node (node (lf 112709673787531) (lf 15906218125) (lf 1712209) (lf 68727329366109)) (node (lf 47830836371463) (lf 7852204085) (lf 12617996333166656897046) (lf 3473723)) (node (lf 85837127663781805736280076) (lf 4094124077) (lf 15705358563) (lf 3424627)) (node (lf 100617059360903) (lf 15638012103) (lf 139104396091597) (lf 133051511095326))) (node (node (lf 5301985311) (lf 62125695688749) (lf 50033618231379) (lf 3162371)) (node (lf 118209782210711) (lf 1396146674501828646) (lf 119311374647496) (lf 3162439)) (node (lf 2214846487) (lf 139100906021021) (lf 127008828350631) (lf 3359103)) (node (lf 15637749927) (lf 58829979607051) (lf 132506990739664) (lf 1523770))))) (node (node (node (node (node (lf 1138823) (lf 119860592590926) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 113813212455051) (lf 1990771)) (node (lf 82209907429036952849055752) (lf 3288702993) (lf 50033618214931) (lf 3293443)) (node (lf 1253401) (lf 12416639127) (lf 12765570287955625001034) (lf 3342667)) (node (lf 87971601793174) (lf 1135011022027194524) (lf 62129454243913) (lf 3506559))) (node (node (node (lf 13356032135) (lf 133055537627226) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 5167996941) (lf 8389566579)) (node (lf 5570453523) (lf 1080961229026295952) (lf 5973385299) (lf 3408159)) (node (lf 50029859659795) (lf 101717107974297) (lf 68725718605909) (lf 3539291)) (node (lf 88521357631633) (lf 1630279) (lf 58830516477995) (lf 100065759117336))) (node (node (node (lf 5033385995) (lf 138554706460786) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 5436465223) (lf 1892535)) (node (lf 99516339658901) (lf 102816619585683) (lf 1761367) (lf 3211569)) (node (lf 120407194820755) (lf 103916399648923) (lf 1135028616360984732) (lf 3244397)) (node (lf 56628540203047) (lf 127007486173319) (lf 68726792478765) (lf 133051376877596))) (node (node (lf 918828892453707914) (lf 3288719399) (lf 132505178595533) (lf 1711436585126035516)) (node (lf 118207768879251) (lf 16443154611) (lf 118211661586583) (lf 3375425)) (node (lf 121508719763613) (lf 68723570860061) (lf 57731273252903) (lf 3375481)) (node (lf 1035927981128999046) (lf 15638143177) (lf 1135039063399170220) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 131955220676686) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 129207314800843) (lf 1666395641519816786)) (node (lf 936836693155217544) (lf 7583703057) (lf 120410953392339) (lf 3449251)) (node (lf 101715631349911) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3162451)) (node (lf 10671571094) (lf 3825606689) (lf 7584161865) (lf 86871082516496))) (node (node (node (lf 92919001325703) (lf 1966192) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 100344827939109294114947084) (lf 8389566517)) (node (lf 10403111059) (lf 63225610018867) (lf 7852499029) (lf 3178789)) (node (lf 50031738707987) (lf 833265998702641304) (lf 68725718605853) (lf 3260771)) (node (lf 88521290514576) (lf 56630687948871) (lf 1630361895557480490) (lf 126454038577176))) (node (node (lf 13624254603) (lf 11611234445) (lf 114912858300615) (lf 7852466233)) (node (lf 30238650343447) (lf 1089971177462849682) (lf 52232775720983) (lf 3408183)) (node (lf 120409073868947) (lf 103366643826858) (lf 6376054863) (lf 3375473)) (node (lf 10847144907794660253702) (lf 5973286983) (lf 13429788191944845393964) (lf 113260301500446))) (node (node (lf 5301985297) (lf 96768768688294) (lf 132505178595473) (lf 139104597410012)) (node (lf 100615582834823) (lf 12685058197) (lf 1777753) (lf 3522881)) (node (lf 8117414157133615939732) (lf 8389107757) (lf 1612345298024710182) (lf 3187075)) (node (lf 3825606697) (lf 1663051) (lf 1657386792527921200) (lf 1490998)))) (node (node (node (node (lf 2617434119) (lf 128657222615126) (lf 2617434119) (lf 2617434119)) (lf 58827026554891) (lf 981897982156300426) (lf 16443662547)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 120410953375891) (lf 3383707)) (node (lf 7969822186296669536392) (lf 3825655849) (lf 120410684874907) (lf 3424599)) (node (lf 2214846493) (lf 175925618933792) (lf 132506789404841) (lf 117657408552976))) (node (node (node (lf 900812294115631238) (lf 131956831289446) (lf 900812294115631238) (lf 900812294115631238)) (lf 1053944578930204810) (lf 13758980237) (lf 139104664330421)) (node (lf 14161240211) (lf 63225878470707) (lf 16443416787) (lf 3309861)) (node (lf 102815008792731) (lf 33539064487979) (lf 139103053766869) (lf 3424615)) (node (lf 1482921) (lf 12027736546106405347334) (lf 129758144512170) (lf 102265050841116))) (node (node (lf 909820593553113227) (lf 15906250925) (lf 13960339658) (lf 206715971371064)) (node (lf 47830836371475) (lf 4094074931) (lf 47834326425623) (lf 3359035)) (node (lf 8043618172539877081226) (lf 102816283967642) (lf 63229100089443) (lf 3506545)) (node (lf 127005338443943) (lf 7047028745) (lf 132507057873069) (lf 126454441230366))) (node (node (lf 3154370567) (lf 11745444006) (lf 941365585509941392) (lf 1139544861982818492)) (node (lf 118208171532435) (lf 31339772796967) (lf 12691760790363645214744) (lf 3227973)) (node (lf 1302559) (lf 139100906021045) (lf 128108608413863) (lf 3416479)) (node (lf 11879653543) (lf 58829979639883) (lf 132507057856689) (lf 138550679928886)))) (node (node (node (node (lf 11208302727) (lf 1785946) (lf 11208302727) (lf 11208302727)) (lf 10994736881380184383498) (lf 1679437) (lf 16309313715)) (node (lf 3422740499) (lf 132503030800529) (lf 1089988771796639890) (lf 3277077)) (node (lf 32437673631771) (lf 3825655833) (lf 120960977551514) (lf 3342681)) (node (lf 2214830105) (lf 1679561) (lf 128108541313192) (lf 128652524994576))) (node (node (node (lf 221195) (lf 133056611369066) (lf 221195) (lf 221195)) (lf 4094009387) (lf 15906611405) (lf 1990887)) (node (lf 10182981059645553156114) (lf 102816619602099) (lf 14564368533) (lf 3244331)) (node (lf 102814874558603) (lf 1414163272303001626) (lf 139103053766813) (lf 3391851)) (node (lf 30239724216359) (lf 118210990497927) (lf 68727060930667) (lf 1277980))) (node (node (lf 95118293082253) (lf 8707709976289488486540) (lf 62127843434573) (lf 68727329366077)) (node (lf 47832447049751) (lf 7852236853) (lf 12617996333166656798742) (lf 3506491)) (node (lf 88521223397517) (lf 4094124061) (lf 16242229475) (lf 3228021)) (node (lf 127005875364007) (lf 13490512009) (lf 139104396091565) (lf 138549069316126))) (node (node (lf 9961593105863934033926) (lf 3288719401) (lf 63227757764691) (lf 3187075)) (node (lf 7896026205551489900690) (lf 1396146674501828630) (lf 1794139) (lf 3211591)) (node (lf 2080595991) (lf 139100905971869) (lf 15503777959) (lf 3383707)) (node (lf 12416589993) (lf 12175256455500821782538) (lf 132506990739632) (lf 126456320278586))))) (node (node (node (node (node (lf 1204359) (lf 1687630) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 129207314784459) (lf 64329148555347)) (node (lf 114910844559501) (lf 7583703085) (lf 63227757748243) (lf 3326211)) (node (lf 84628054252200188107210772) (lf 12282388647) (lf 12765570287955625000986) (lf 3375437)) (node (lf 87971601793174) (lf 4094107697) (lf 62129454243881) (lf 3539327))) (node (node (node (lf 891803995751907463) (lf 138553095848026) (lf 891803995751907463) (lf 891803995751907463)) (lf 129205167038635) (lf 6241787981) (lf 7852679253)) (node (lf 10403094675) (lf 1080961228892078224) (lf 6241820755) (lf 3440927)) (node (lf 32437673615371) (lf 101717107875993) (lf 51133398294557) (lf 3244381)) (node (lf 88521357598865) (lf 47834058006599) (lf 1630362445917470794) (lf 102264782405656))) (node (node (lf 5033517067) (lf 7315234829) (lf 52232104534087) (lf 1761463)) (node (lf 117108525703317) (lf 133603213631667) (lf 52232775721043) (lf 3277107)) (node (lf 102815008776331) (lf 103916399583387) (lf 6376087639) (lf 3309933)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 68727060930637) (lf 138548935098396))) (node (node (lf 3154255883) (lf 3154468903) (lf 114912858316945) (lf 139104664527069)) (node (lf 87421443301511) (lf 12685090997) (lf 14430134423) (lf 3408193)) (node (lf 121506572181645) (lf 4094074909) (lf 1612345848116297798) (lf 3408249)) (node (lf 1384489) (lf 14564270217) (lf 1974385) (lf 102266795671606)))) (node (node (node (node (lf 188423) (lf 119861129461846) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 120410416439435) (lf 1666395641519816754)) (node (lf 936845489248239752) (lf 91882494582086001678942224) (lf 118211795902611) (lf 3482023)) (node (lf 6789122479188201341064) (lf 1515577) (lf 121510733439179) (lf 3342675)) (node (lf 1318945) (lf 175925887434800) (lf 7584161833) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 1982578) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 14027432139) (lf 13724936101522781667380)) (node (lf 12013723795) (lf 63225878454323) (lf 7852433429) (lf 3195173)) (node (lf 50031738707979) (lf 101717040758936) (lf 68725718491165) (lf 3309923)) (node (lf 88521156264080) (lf 47834057990151) (lf 130307900137643) (lf 138548666662936))) (node (node (lf 11476885643) (lf 15906218155) (lf 114363102478534) (lf 7047159865)) (node (lf 47830836387863) (lf 1089973376486105234) (lf 48934106488855) (lf 3424567)) (node (lf 120409073868939) (lf 103366643826842) (lf 6376054815) (lf 3441009)) (node (lf 10847144912192706764806) (lf 7047028807) (lf 13429788193594314162220) (lf 117658348077086))) (node (node (lf 3154370571) (lf 96768768688294) (lf 132505178579089) (lf 139104597409980)) (node (lf 118207768879239) (lf 16443220149) (lf 5973401685) (lf 3547567)) (node (lf 8117414157133615939724) (lf 8389107741) (lf 15638257891) (lf 3219847)) (node (lf 7046832169) (lf 50033081294923) (lf 1657386792527724592) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 1053955576194228362) (lf 16443662515)) (node (lf 1204243) (lf 132503030849705) (lf 133605361344659) (lf 3211529)) (node (lf 7969822190145161576584) (lf 3825655833) (lf 120960977617098) (lf 3490135)) (node (lf 18144022437905) (lf 1441184869865881632) (lf 132506789159081) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 133056342933606) (lf 900812294652502150) (lf 900812294652502150)) (lf 1053944579064422538) (lf 14832771277) (lf 138554908754100)) (node (lf 14161436819) (lf 63225610002451) (lf 14295916693) (lf 3326245)) (node (lf 120407194837147) (lf 33539064487963) (lf 121510733455517) (lf 3457383)) (node (lf 1482925) (lf 118211393167559) (lf 129758144315562) (lf 113260167282716))) (node (node (lf 42333143965709) (lf 12684992653) (lf 13960339654) (lf 206715166064696)) (node (lf 47832446984211) (lf 7852171315) (lf 52232641372183) (lf 3391803)) (node (lf 1286173) (lf 1548349) (lf 194621209362531) (lf 3359091)) (node (lf 100616656707719) (lf 14027399367) (lf 139104127639757) (lf 128653464518686))) (node (node (lf 5301854215) (lf 1450033) (lf 1080978823225868432) (lf 1139544861982818492)) (node (lf 100615985488007) (lf 31339772796951) (lf 119311441764505) (lf 3293509)) (node (lf 18144022454295) (lf 103916399599773) (lf 15504007367) (lf 3473789)) (node (lf 12416524455) (lf 50033081278475) (lf 132507057660081) (lf 113262180548666)))) (node (node (node (node (lf 13355786375) (lf 126458467762266) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 5436448843) (lf 16309182643)) (node (lf 5570224147) (lf 797232803100295312) (lf 1089990970819895442) (lf 3522841)) (node (lf 50029859676187) (lf 466997) (lf 990912328639266970) (lf 3359067)) (node (lf 2214830097) (lf 1745097) (lf 131957033337000) (lf 131951059927056))) (node (node (node (lf 352267) (lf 138554169589866) (lf 352267) (lf 352267)) (lf 7315234859) (lf 15906480269) (lf 1990871)) (node (lf 86321931657363) (lf 102816485367955) (lf 16443482325) (lf 3309867)) (node (lf 120407060603019) (lf 1414163272302936090) (lf 139103053717661) (lf 3441003)) (node (lf 56628003282983) (lf 127007083520135) (lf 62129722712141) (lf 126454307012636))) (node (node (lf 112710479126669) (lf 1433647) (lf 62127843434569) (lf 1711436585663037532)) (node (lf 47832446984199) (lf 12416622771) (lf 12617996332616565440534) (lf 3522875)) (node (lf 103914654638235) (lf 8389107771) (lf 16242262243) (lf 3277173)) (node (lf 127005338427527) (lf 14564335817) (lf 1135039063399416012) (lf 100067235512366))) (node (node (lf 5436088337) (lf 62125695688745) (lf 63228026200147) (lf 3195139)) (node (lf 7896026202252887867526) (lf 1396146674501730326) (lf 52233044189259) (lf 3342663)) (node (lf 10551960966121102983190) (lf 139100905906333) (lf 1044962122311188646) (lf 3408255)) (node (lf 11879653513) (lf 12175328513094859710474) (lf 132506990543024) (lf 128655343566906))))) (node (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 120410282221707) (lf 64329148424243)) (node (lf 114910844690577) (lf 3288670225) (lf 12470512451469814947858) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 12282388631) (lf 12765570287955624935450) (lf 3490127)) (node (lf 10738720922) (lf 4094107681) (lf 7047274569) (lf 83572547584016))) (node (node (node (lf 9740205152083120300038) (lf 1884262) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082649227) (lf 7315529805) (lf 7852679221)) (node (lf 12013707411) (lf 1466419) (lf 6241853525) (lf 3490079)) (node (lf 50029859659787) (lf 101717040857256) (lf 68725718605901) (lf 3318163)) (node (lf 88521223381137) (lf 56630151028807) (lf 1630362445917470762) (lf 119856968712216))) (node (node (lf 10403029131) (lf 11879686315) (lf 5302214727) (lf 133056343752886)) (node (lf 954862087250813074) (lf 133603213598867) (lf 48934106587207) (lf 3309875)) (node (lf 120407194820747) (lf 102816351084699) (lf 6376087631) (lf 3342701)) (node (lf 56628540137479) (lf 1035945575462789254) (lf 68727060930605) (lf 100066161770526))) (node (node (lf 3154370577) (lf 1360113478899417126) (lf 132505178595529) (lf 139104664395965)) (node (lf 100615985504407) (lf 12416622741) (lf 14430036119) (lf 3440961)) (node (lf 6936696433977169445004) (lf 8389107765) (lf 1612345848116297766) (lf 3424633)) (node (lf 3288670247) (lf 15638012041) (lf 62129722695729) (lf 113261912113206)))) (node (node (node (node (lf 319495) (lf 1753174) (lf 319495) (lf 319495)) (lf 32438747488267) (lf 129206509461643) (lf 1666395641519685682)) (node (lf 936845490254913676) (lf 97318524526737) (lf 133605361361107) (lf 3514795)) (node (lf 7969714099905612644488) (lf 3825655861) (lf 121510733439131) (lf 3359063)) (node (lf 18144022470681) (lf 175925887434784) (lf 13282160193960348811304) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 2064508) (lf 110511187435657) (lf 110511187435657)) (lf 837765199746654346) (lf 14832738507) (lf 139104664576213)) (node (lf 14161207443) (lf 63225475784723) (lf 14564368595) (lf 3227941)) (node (lf 87421711769747) (lf 101716906541208) (lf 12839352759550854397980) (lf 3342691)) (node (lf 160532187676712) (lf 56630687883271) (lf 129207851638955) (lf 86871887822876))) (node (node (lf 13624369291) (lf 12685025453) (lf 114363102478534) (lf 206715971502168)) (node (lf 47832447000599) (lf 1482805) (lf 52232641470535) (lf 3473719)) (node (lf 8043492070650799079562) (lf 103366643761306) (lf 6375989279) (lf 3457393)) (node (lf 100617059377319) (lf 5973352521) (lf 139104396091627) (lf 119857371365406))) (node (node (lf 5301854219) (lf 11812593834) (lf 132505178546321) (lf 139104597278908)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 5973401673) (lf 3178821)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 15638257863) (lf 3375485)) (node (lf 3825541129) (lf 58829174317131) (lf 1657386792259289136) (lf 128655075131446)))) (node (node (node (node (lf 4765048839) (lf 133055269191766) (lf 4765048839) (lf 4765048839)) (lf 10994520702001000833034) (lf 1053962173263995018) (lf 134706483585203)) (node (lf 3422724115) (lf 132503030849681) (lf 1089990970954121427) (lf 3244303)) (node (lf 7969822190145161560200) (lf 466999) (lf 990912328639266970) (lf 3539287)) (node (lf 2214846489) (lf 630857) (lf 131957033582792) (lf 1179664))) (node (node (node (lf 900812294652559497) (lf 138553901154406) (lf 900812294652559497) (lf 900812294652559497)) (lf 1417261) (lf 15906513101) (lf 134706416484532)) (node (lf 7748434236364146507923) (lf 63225878437907) (lf 14832836821) (lf 3162407)) (node (lf 102814874558611) (lf 32439015923739) (lf 139103053766861) (lf 3342697)) (node (lf 12081004712) (lf 127007486189767) (lf 129207784521898) (lf 117658213859356))) (node (node (lf 86321394720907) (lf 15906349229) (lf 13893189830) (lf 2072701)) (node (lf 30238650327047) (lf 4094107701) (lf 12617996333166656897094) (lf 3440955)) (node (lf 51131384569877) (lf 4094124085) (lf 194621209395299) (lf 3391859)) (node (lf 127004935774343) (lf 14564270279) (lf 139104127639725) (lf 131951999451166))) (node (node (lf 5301985287) (lf 3288719405) (lf 1728595) (lf 3129438)) (node (lf 118208171532423) (lf 31339772698647) (lf 119311441666201) (lf 3342661)) (node (lf 2214846491) (lf 139100906021037) (lf 15504007335) (lf 3539325)) (node (lf 11342766217) (lf 58829174300683) (lf 132506789224625) (lf 119859250413626)))) (node (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 6241755211) (lf 1099011914909499570)) (node (lf 3422773267) (lf 1080961229026328744) (lf 1089990970954113170) (lf 3391773)) (node (lf 50031738724379) (lf 466985) (lf 120410617757850) (lf 3391835)) (node (lf 2214797329) (lf 1745101) (lf 1925227) (lf 133050571571216))) (node (node (node (lf 614411) (lf 133057014022256) (lf 614411) (lf 614411)) (lf 4094042157) (lf 8707854109071898132620) (lf 1990839)) (node (lf 99516071190675) (lf 133603213615283) (lf 16443416725) (lf 3457327)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 139103053652125) (lf 3457387)) (node (lf 56628540153895) (lf 127008023109831) (lf 62129722712109) (lf 128653330300956))) (node (node (lf 918820095555379338) (lf 26941189349415) (lf 62127843434513) (lf 1711436585663037500)) (node (lf 87421443301523) (lf 12685058227) (lf 14564384967) (lf 3277117)) (node (lf 121506840682651) (lf 68723570860085) (lf 1892455) (lf 3342709)) (node (lf 1035927981531660455) (lf 15638077641) (lf 1080994218401956012) (lf 1425454))) (node (node (lf 5436219409) (lf 3288719377) (lf 63227623530515) (lf 3227907)) (node (lf 7896026205551489900678) (lf 1396146124410372118) (lf 52233044189211) (lf 3162443)) (node (lf 88521357615255) (lf 851282596235411612) (lf 1908841) (lf 3441023)) (node (lf 15637815465) (lf 120410416455883) (lf 132506722107568) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e3614582810f19 0x114a422c3dd0741 0xf54229484788b2 0x1e342f7484988ae) (w 0x1a863bd86a09097 0x1604413484d8dc6 0x21463bd86e2909f 0x114a429c12902f9)) (q (w 0x1a44375485588ca 0x215e3b487668dd7 0xe4c32888598dce 0x1d9c3b4874c90b7) (w 0x217e09487f890bb 0xe82430c3df08a9 0x1604327486389ee 0x1a4c3bc867690cb))) (q (q (w 0x21a63bd876290cf 0x1b4a435c77b0ef1 0x1c9c359486d8ef6 0x21be1cc81af0dea) (w 0x15ac438c68d0e69 0x21ae435876290e7 0x21de43288758cee 0x1b2243cc7630ca1)) (q (w 0x102c28a486990d2 0x21f61e0845690f7 0x115243fc42d1089 0x1dec3a54881885a) (w 0x17bc442c7791107 0x11a41d048878cee 0xf84012488988ca 0x223634886a89117)))) (q (q (q (w 0x1abc447c7610e85 0x1bca448c1af0b96 0x223e1cc85cb111e 0x9ca34cc7290d31) (w 0x70c13348938452 0x225e103834e912b 0x1f7c44cc2810725 0x22763c186769137)) (q (w 0x227e33b86910f09 0xe8c22a46a98d52 0x62405581869143 0x229607281889147) (w 0x229e40785451035 0x212a454c40d08ad 0x15243e8484b8b02 0x6643cb48ab9036))) (q (q (w 0x22be32685ee915b 0x62a458c2c70011 0xc5c17c48b381f2 0x22de1ae838c916b) (w 0x22e6315835f0cbd 0x160432a885d0bd5 0xa4413748bb8b76 0x22fe16e82c8917b)) (q (w 0x2306124824d0cd9 0x17e2461c86d0dc5 0x102c3df48c58b9e 0x1bca463c7b90f6a) (w 0xe6439288c98ec2 0x16c2297c52f1197 0xde41a648cd8b9e 0x23460748188919f))))) (q (q (q (q (w 0x432469c6930edd 0x1ca438348d5864a 0x1b3634586cc8e0f 0x235e3b887730dc9) (w 0x236609c813d0011 0x1b6a46dc77b0e39 0x1dcc36a48dd8d1e 0x237646e872091bf)) (q (w 0x23863fc8379105d 0x20ba471c8db0edd 0x4c400448e58a76 0x19da474c12f11cf) (w 0x227c368477f8efe 0x14dc1ff851a913f 0x218e27a886291d7 0x203a35fc68d0d7d))) (q (q (w 0x103402948ed8a96 0x22477c8050012 0x23ce0a188f1828e 0xbf247ac77b0d91) (w 0x23de3f5865310d2 0x1b8a47cc8590ca5 0x23f617e88fb91ea 0xe6438c876d0de1)) (q (w 0x1da438946f189e6 0x1c3a38cc6a50e27 0x23fe3b1870f8ef6 0x402480c6cd0d49) (w 0x1a4436049038156 0x241629b83a08d83 0x1a9a483c7730ee1 0xc5c3f5468f8d1e)))) (q (q (q (w 0x24260a281868d4f 0x1ac415c86810d89 0x242e37783988d03 0x1a1e0d786870d69) (w 0x61235ac0af0a31 0x15343e8490d81be 0x24460a4818a921f 0x1f7c489c2270011)) (q (w 0x5140a08008922b 0x24660a2818a922f 0xe563f588fd0729 0x1c7a47ec1430309) (w 0x1c46388891b8ee6 0x15a248ec3b508a9 0x145248fc68b0e66 0x76c1394921881a))) (q (q (w 0x2496240881c9247 0xd6c3e24927906a 0x21443bc47c586ba 0xdb43bcc6770722) (w 0x1fec1ad87bc9253 0x24b62c085689257 0x1f52497c90f101d 0x154c41449318aa6)) (q (w 0x206a49ac82d1267 0x9ba49bc7bb023a 0xf7c2cd4939844e 0x1e0a49dc5fd0bf6) (w 0xf8c2ff47838e52 0x1a343a7493d87ba 0x20bc295881a927f 0x16441f449418f76)))))) (q (q (q (q (q (w 0x10dc2f1494388ce 0xe741cf8474928b 0x1d9c3118652928f 0x1d3431d868b105a) (w 0x16ec45d85ed104e 0x252642785e88e9b 0x1a4c416874b0c76 0xbf447b86c90c46)) (q (w 0x6e418087eb019e 0x13c43a6827504e2 0x1ce24a5c5bb061a 0x253e3b1894d8ef6) (w 0x188c1f586530b52 0x18ec2bd882d08ae 0x17a442e865492a3 0x16ec4a8884f10bb))) (q (q (w 0x213c2bd845492a3 0x1d2c2f685eb08b2 0x1fac17e86c90d26 0x201418681b90602) (w 0x37c47849538a96 0x25560c4818701ca 0x9cc0fd82470549 0x1e5c145895304e2)) (q (w 0x132c3d48955034a 0x243c26188a709e2 0xf0c22a49538bca 0x2422c882712af) (w 0x50c0a3874d1176 0x42c3cb818b0516 0x229c1868955034a 0x9c40fd832c8e9b)))) (q (q (q (w 0x78a4acc6430af6 0x9c40fa83010046 0xc3441388bb04ea 0x252c22c845512b2) (w 0x16ec4a9874d0f52 0x243c2a588050986 0x9cc14882328e9b 0x52407e801f04e2)) (q (w 0x255418180ab028e 0x62a45dc189030e 0xcb40d68303026a 0x17fa4a5c1fb052e) (w 0x24ec2bf85e108c6 0x20b43b1863b0caa 0x23dc36486230d26 0xcac06782fd036a))) (q (q (w 0x6e40fa83010fd6 0x1ea4278894b04e2 0x1d3441588bb061a 0x152c402882f1052) (w 0x7d6261890f114e 0x191c17485130c3d 0x7740db84570ab2 0x7ec14883010046)) (q (w 0x81c153826f04e6 0x1a4c369833d0676 0x243fc838f0dc6 0x50c0a3814906da) (w 0x6840c587bb0232 0x22ec0c681f50216 0x243c186874d1056 0x152c40284c3114e))))) (q (q (q (q (w 0xcf20fac829105e 0x1b8c10886930da6 0x5241b683930ff2 0x62c3dd827f0232) (w 0x69408581a10f2e 0x42e0c688a7061a 0xcae1b182110679 0x52409a87f90f76)) (q (w 0xb94194474d8232 0x20b415987f9069a 0x70c15388270c76 0xc0c3f582fd05f6) (w 0x1b4c3a6818b0192 0xca245dc30d0d92 0x18fc194c32d0366 0x1d8c3298623105a))) (q (q (w 0x1ea427888bb0d26 0x229c487830d0216 0x1f7c414882f0986 0x187c416410b83ea) (w 0x16ac31086230aa2 0x1cfc1f585130ca6 0x1a4c34684570ec6 0x1b6427880210422)) (q (w 0x3f43fc88bf0da6 0x2ac0a4874d0f52 0x6240c389550606 0x229c487830d0216) (w 0x20bc2a588050986 0x42e0fa87df1052 0x70c30f862111ed 0x1fac31d88270ab2)))) (q (q (q (w 0xc0e13f839283eb 0x9c2196c44b0bf1 0x2c4165454b84ea 0x1f7a45dc34b069e) (w 0x1da43ac48bf80ce 0x10dc12685e0921f 0x17fc2fd826d1297 0x6e40e1882b0fbe)) (q (w 0x194417c857f109e 0x1a4c34487630d96 0x154c30687550eae 0x20bc3118829104e) (w 0x115c216841692a7 0x124044495988aa 0x16ec2fd882a92b7 0x253c328495d8b72))) (q (q (w 0x257e2dd884f0b4e 0x6643dd81330fa1 0x25861c6839306da 0x170425183d10de1) (w 0x169c30586530ca2 0x1a2c39c87550ece 0x258437186e70d26 0x257c41582970f2e)) (q (w 0xd2c103804d0462 0x19044138553069a 0x18f441686231052 0x1d524b0c275101e) (w 0x22dc30686e30ef6 0xb944b087f90566 0x7ec19381b505ba 0x154c3f5830d04ea))))))) (q (q (q (q (q (q (w 0x188c4148641104e 0xca4081863d105a 0x24ea3bdc80f0c8a 0x20ac2dc895d0402) (w 0x2576186895f0b4e 0xe0c099813f1155 0xd4c17283270362 0x252c2fd49618696)) (q (w 0x1d8c328857f0bfe 0x257441587390d26 0x1fe44b0820712be 0x1dec4a982a70566) (w 0x209c41685530c46 0x1914320863d0fd6 0xc34407882f1052 0x10dc2f0410b8216))) (q (q (w 0x8043bdc5ff0bf6 0x254e1e084549297 0x21461c788510e71 0x924aec1fb0539) (w 0x235c1c7495f8782 0x70c40e48d78cc2 0x25343b749618fd2 0x1d5c3b986ca92c7)) (q (w 0x234e469875492cb 0xfa24b3c12f0309 0x3cc00449698402 0x62c206896b81ee) (w 0x160442e496d8a3e 0x3dc478485d8b76 0x23c60c481870156 0x25be16e82e50699)))) (q (q (q (w 0x25b60c584e512d9 0x1f7a4b8c21d04dd 0x6e40e1897384e2 0x25de0a4818692eb) (w 0xe4c45b818d0ff2 0xe3c461833a92f3 0x1fe41ae82b312f7 0x62408c8149031a)) (q (w 0x25f649788a70316 0xd341a982490461 0x20142a3881a92ff 0x260e3b586789303) (w 0x26160d780010d56 0xbf24c3c20b0426 0x1d5a4c4c6530996 0x259417d498b8ee6))) (q (q (w 0x132c17d49658c1a 0x1a243b186cb0ca6 0x132e3aa87570d26 0x131417d88690ca5) (w 0x1316265860f09a2 0x133c18581b90ad5 0x1d54306860b054e 0xc6c3d444cb8e62)) (q (w 0xce1f28032899f 0xc2a268c6230fb5 0x19e40004869854e 0xf541e346798cf6) (w 0x115c22986430cf7 0xc003840d01fa 0x3d40788008931b 0x264618d82fc931f))))) (q (q (q (q (w 0x11524c6c98d0315 0x1ad40c549938042 0x51c4c646b58286 0x2656311860e931b) (w 0x265e36c86bf04cd 0x25ca4ccc1430011 0x243cb801f04fe 0xd343dd80ad0346)) (q (w 0x25e41c7835506da 0xbf436486930dc6 0x20140818315131a 0x6340c580c911da) (w 0x24bc4538149030e 0x115c33d84529337 0x394004840d0cf7 0x266c3d4899d81be))) (q (q (w 0x24bc45381490316 0xe424cdc8ed100a 0x267e13f874d1186 0x1a4c37186a7071d) (w 0x9bc103833d0da6 0x62c08c899f0fbe 0x6940c68797133a 0x201449788a712aa)) (q (w 0x266c3fc835d11da 0x267e3f5855f12ea 0x66c0c381350f75 0x1a4c371838f031a) (w 0xc5406782fd0d92 0x1fe41ae899f0f52 0x24bc45389751336 0x266e2af87eb101e)))) (q (q (q (w 0x26224cfc2470465 0x20b430f86a70c42 0x1d9c19d82a70566 0x1a4c34586c90da6) (w 0x144c1c886e30dce 0x8c0c48457031a 0x4643f581b9003e 0x26260a381430012)) (q (w 0x70c10889970e99 0x267c4c482730fbe 0x9d43f58829028e 0x1f7a3a6c35d0662) (w 0x6e40e1898984e6 0xc544cf8395132f 0x26740c687a9131a 0x1d340c581870192))) (q (q (w 0x24bc453833106ba 0x1fac4768805101e 0x6da1cac2750abe 0x16ec1b8882b052a) (w 0xfac04385a9035a 0x150a3a6c45708aa 0xe6c1ce86b502c6 0x1d3401083c70012)) (q (w 0xd4c1a6821d040e 0xbec0e182a70fbe 0x1a4c364873905fa 0x263418a89790dc6) (w 0x61c064899d0f52 0xe543fc81490316 0x157c2ac899b04ea 0x20a4417892f114e)))))) (q (q (q (q (q (w 0xe563f588ed100a 0x20ac196c32d0af9 0x16e42dd857f0a36 0x197c32881b90a42) (w 0x1dc43b382fd0cc2 0x1a4c344868b0d92 0xe3c37186e50dce 0xd340c38355031a)) (q (w 0xa9c15987f90292 0x188c4be84c50192 0x18ec416855d0d4e 0x229c3f58395104e) (w 0x203c414882f125e 0x263a1cac8ed100a 0xc2a2a1c0e7131a 0x24ec0d981d5059a))) (q (q (w 0x9d42dc85bb1056 0x1dbc1ae83910cbe 0x1a4c00487f90dc6 0x51c0a48143031a) (w 0x150c0c581890996 0x20b441386230aa6 0x20141ca863f0c86 0x42c4178829101e)) (q (w 0x42e49788a711da 0xe56139899f04e1 0xe3c265c8c30679 0x2544415474d86ba) (w 0x24ec41788290d4e 0x81c119899f049a 0x1d9e08586410c8a 0x1d9c13780870359)))) (q (q (q (w 0x13a4275839503a2 0x115c22a851308b2 0x50c09a80090782 0x25b40bf81470292) (w 0x1f8a3b3c10b11e2 0x1ffa3f0c7e110ba 0x1f8410887fb10ba 0x1f7618b87dc8fc3)) (q (w 0x8443d283150fc9 0x1fe43a687e10fba 0x190432288290d4e 0x13a4275882f0216) (w 0x6b4289845908d6 0x23c422b8455031a 0x4d400480f70782 0x4640a381490286))) (q (q (w 0x42c4b687670216 0x144c43184e88ecf 0x241e0845707fe 0x3a40c581470286) (w 0x14623b3c10b0ece 0x11dc29087f90292 0x183430586610566 0x1a4c34487550ee2)) (q (w 0x6341c786e30dca 0x1eec478855306da 0x190441486a7104e 0x20b431186450fd6) (w 0xacc4b247dd8c7a 0x1a9c41387f90aa6 0x1054028834f1052 0x146428f81630a72))))) (q (q (q (q (w 0x62c0c380c909ca 0x1fac32087dd026a 0x18f441686230c8a 0x58e0858767105e) (w 0xd7433084ff0675 0x1a4c345876f0dae 0xacc30687550eb2 0x1d9e16f82ca89ff)) (q (w 0x62c1a7835301e6 0x25042d58133040e 0x188c27f87f909fa 0x190441388290aa6) (w 0x1fac31e882d1036 0x42c0b1882f0c8a 0x32418b896489fb 0x20b432287eb0316))) (q (q (w 0x118c20b47dd8c7a 0x5141e0845708aa 0x16ec41587dd122e 0x1dbc39e84fd0cba) (w 0x1d543ac86930d16 0x188c27f87f90c1a 0x190441388290aa6 0x1fac31e882d1036)) (q (w 0x58c41789810c8a 0xf044ac44fd8216 0x1f8648b81450fbb 0x3cc22b80510011) (w 0x62c1a984e701ee 0x1fe427e82a70fc2 0x206c2a9862309fe 0x20a43f58827105a)))) (q (q (q (w 0x19140b1882f1302 0x58e085863d0c82 0x81c33089630b55 0x13f61a6835306aa) (w 0x19842d58355112d 0x1a4c345876f0e7a 0xa9c30687550eb2 0x147c29083eb09fa)) (q (w 0x16ec41544fd8a32 0xe8439e84670b4a 0x1d641f583ff0d16 0x122c305845708aa) (w 0x20b4311847709c2 0x133c32944ff8c7a 0x22fa267c4eb10c6 0x26223f0c01f04e6))) (q (q (w 0x23dc033885d8372 0x218c3d480cb0636 0x1fac3f084e909d6 0x153c40283c10c8a) (w 0x16ec415846b0f2e 0x188c2d585a5040e 0xfac22a863d105a 0x153c40283c108ae)) (q (w 0x25d413a83928fc3 0x1ea418d818f05fa 0x133c27480c901da 0x1a2437187630d96) (w 0x1f8439c873b0d26 0x241e0845707fe 0x52c09f814d0f76 0x188c32287eb09fa)))))))) (q (q (q (q (q (q (q (w 0x201427f863d105a 0x7c274418f8a9e 0x236409e83950782 0xd8c10887bb0fbe) (w 0x20a408c833b067e 0x18f441687f90566 0x198227ec6450fd6 0x1f8628c852106ba)) (q (w 0x137c26783ff08ad 0x1dbc36b87e109fa 0x1d64349868b0ec6 0x1fe4159860d0eaa) (w 0x153c40284ff031e 0x1fac41687d10c46 0x22ac322882f1052 0x58c413863d126a))) (q (q (w 0xe82085c10b0c82 0x11342f1816388ce 0x146c270848b0876 0xacc19f418f8a3e) (w 0x13f634886dc89bf 0x198227fc77709be 0x3cc0c546918c46 0x1dde205887c8dbb)) (q (w 0x114a3f0c0f10315 0x10ec2f183a108ce 0x123c30c85b1049a 0x42c205851f0a36) (w 0x225e0e1856a90fb 0x1dba45fc96b0315 0x197a4a8c33b10da 0x1a34367496d86ba)))) (q (q (q (w 0xacc1a987f892f3 0x62c455497d854e 0x25ac20784569337 0x13c2db49a189ce) (w 0x254433049a3809a 0x4bc4a087bb06c6 0x245c3fc82b30012 0x254608c88ab105e)) (q (w 0x250415981330ff1 0x13a423b85090c1e 0x1c743aa8765099e 0x1dbc3b886930d12) (w 0x25441e081191036 0x266c320855b1346 0x20bc31188ab1342 0x19143f5863d105a))) (q (q (w 0x260420083eb114e 0x16e42d944cf8216 0xd743a6865f040e 0x46409987f90d4e) (w 0x115c2678189031a 0x156c4d189510782 0x22ac4d0899b0c82 0x20b441786230216)) (q (w 0x229c32287eb0c7a 0xdb433045099302 0x133c28489410f76 0x268c4a883c108ae) (w 0x26844cd86410ab6 0x20bc311810b1156 0x19143f5863d105a 0xbe2267c8a71302))))) (q (q (q (q (w 0x209c35386510ac2 0x102c40288ed0c82 0x183429084770a2a 0x1b2c3ac86610c1e) (w 0x1a2434587630ede 0x1b4c36a86d70d26 0x20bc08582b30676 0x197a284c2f1099e)) (q (w 0x1a242da87710b72 0xe3c3a686e5040e 0x102c0c4818d062e 0x20b431e88ed100a) (w 0x133c417810b0a12 0x25142fa82708a13 0x8c2b0c24d045e 0x115c22985b70b62))) (q (q (w 0x156c47688050816 0x42c31f86430c8a 0x102c22b468b899e 0x8447688050daf) (w 0x51c004810b01ee 0x16c23aac4cf0286 0x20ba2b0c5b70ac2 0x1dd23a6c18d0e9a)) (q (w 0x1f7c33181c310e6 0x81c2da82730b72 0x145418b85210e9a 0x15842a8855b0c32) (w 0xe8c01183c3104e 0x2014205845708a6 0x133c417810b11da 0x158634587eb0ff2)))) (q (q (q (w 0x1d3631e86231059 0x14243a685610311 0xd8c34587eb0eaa 0x51c3fc87bb0012) (w 0x20bc0a48143026a 0x1972284c119099e 0x52c29087f909fe 0xf0427080090a2a)) (q (w 0x1fac417874d0232 0x81c4d1882d0c8a 0x102c2d885b90b6e 0x133c3e8854f100a) (w 0x24bc320863d0ab6 0x102c22b810b0a12 0x14243e8854f100a 0x63a27fc4cf0216))) (q (q (w 0x102c2db85b1049a 0x63e320863d0ab6 0x20b4322897d0fd5 0xf7c23945098c7a) (w 0x20122b0c5fb0bfa 0x2bc476849b10fa 0x146c258818b09ca 0x1a2e26784ff0a3e)) (q (w 0x1f440c7854f1009 0x13fc267810b125e 0x16dc30c849a8eab 0x12c434584e5015e) (w 0x133c085851f0a36 0x1a2e27f87550316 0x25ac3acc8ed1009 0x62c34584110816)))))) (q (q (q (q (q (w 0x42c26784ff0eaa 0x229c20588048217 0xc5c1c944cf91da 0x1a2e2e785b289ff) (w 0x173c415845f1291 0x1a3437447558b72 0x133c20888be8ecb 0x133c4d0818a8eeb)) (q (w 0x1f423bac7751302 0x102c43ec8050a9e 0x188433548bf9156 0x6e410382729293) (w 0x1b2436982f9067e 0x25f6011827092a3 0xc5c4bdc35b12f5 0x1eec15988f1031a))) (q (q (w 0x4640a481350ff2 0x18f441686450fd6 0x22fc26787751337 0x19c425e8540934b) (w 0x173c145882a934f 0x57c0d186710f2e 0xe4c1c787bb06aa 0x1dd408c810b12f6)) (q (w 0x26a6371818d117e 0x1f7c4d5c22904dd 0x26b61c9827504fe 0x257e0f981fd12bd) (w 0x1b8c0c689ad0f2d 0x20ac4d5889a935b 0x11544d6846b010e 0x260426789170782)))) (q (q (q (w 0x22fc3ba818d134a 0xacc4d449ad8dc6 0x19143f589ad0ff2 0x26a6267863d105a) (w 0x254417c81c30fbd 0x1f7a4a8c6c90566 0x6e40e189ad9126 0x26c61b981b6935f)) (q (w 0x16cc1a5895f0bae 0x1d3a4afc2291356 0xa042f683930eca 0x16cc2dc85cf1056) (w 0x269c33647658216 0x1f7c3b285ad068a 0x26bc17c82a712be 0x4cc1e0845508b2))) (q (q (w 0x1b244a887f9122e 0x42c0c689a90d26 0x19143f581190ab6 0x18f44168641104e) (w 0x133c3ba804f12d6 0x26944c08401117e 0x1dd4027896b0312 0x191435388bf099e)) (q (w 0xacc4bd44cf899e 0x1dd62e7866a8ecb 0xe441ad89110ff1 0x17ac3a7868d0dd2) (w 0x1eec415884f0516 0x6842dc85cf0f2e 0x1ea42d880e7034a 0x18fc32183210ab6))))) (q (q (q (q (w 0x634267810b0fd6 0x19143f546e9862e 0xc5c374892f0e9f 0x22fe18b87c68dd3) (w 0x24bc19089550f51 0x190c2ad46e98dd2 0x191435349118c7e 0x229a374c6e912ab)) (q (w 0x1eea374c6e912aa 0x4bc3b2c7f90eca 0x115c1e08009122e 0x22ac3748119009a) (w 0x19042ad85b71302 0x20b432287eb099e 0x62c0c688a70c7a 0x229c4c088ab1342))) (q (q (w 0x260445589a10312 0x25f4117495f914e 0x1ad44c681490012 0x14cc0d280870a36) (w 0x173c2ea83a108ea 0xf542db85b10bae 0x24124b5c45708a6 0x25ee28a89058a66)) (q (w 0x24442ba86470c32 0x115c22983d512d6 0x15d4270897a8aeb 0x42c22b845307aa) (w 0x147a2bac95f099e 0x186627083bb11e6 0x1fe43aa888312a1 0x23440288270f2e)))) (q (q (q (w 0xf741f2802504d2 0x18c117800909d2 0x51c0a4814302fe 0x1fac374851f0232) (w 0x14ec2ba882d0c8a 0x16c41d086190bae 0x16dc08585370a66 0x257c31e86410ab6)) (q (w 0x13940c5417f899e 0x5fe4af817f0a1e 0x1fac0c686e90ec9 0x46431e882d0c8a) (w 0x5fc28d81350292 0x15d43ac895f099e 0x145429983a082ff 0x21f422b84e1076a))) (q (q (w 0x18f42ad85b10baa 0x5fc1f2c92f0c82 0x5fe4af84cf0216 0x257c26783e50215) (w 0x15d6010800887cb 0x15d422b88f10eb1 0x61c0c481470286 0x5fc4af84cf07ca)) (q (w 0xf961ee84e882ff 0x133e0da86371181 0x6d446084b90c6d 0x52c055823309d2) (w 0x19b2374c4930c7a 0x22b442847558bbe 0x20a435387d10b56 0x209c49a864506aa))))))) (q (q (q (q (q (q (w 0x24bc31e817f0c82 0x22ec171866e8ecb 0x93411848518696 0x2522441c67110a2) (w 0x8c2478c60b0b72 0xdcc1654949899e 0x25fc4a4885112a3 0x115c20685130a1a)) (q (w 0x191427084930916 0xf9422a48518c7a 0x14cc05683a1076a 0x23ac1a985190596) (w 0x177a1f2c63d0c8a 0x18dc1d0866b08ce 0x25ae033879692bf 0x177c235898d8fa2))) (q (q (w 0x22ac22b83ff0cd6 0x5fc43e83c108aa 0xe324d0c92f0216 0x159c2bf820504ea) (w 0x1a4c34686e30e6a 0xbf419486c90d9e 0x324076801f0032 0xc5c4d084b909d2)) (q (w 0x11541ff851112be 0x52c00483c108ae 0xddc0db823107ca 0x18f449a835506e6) (w 0x1f7c32287eb0386 0x21f44288641104e 0x42c0bf892f1156 0x14cc0a585188033)))) (q (q (q (w 0xed41e083a10012 0x42c229845507fe 0xf9643e88ab125e 0x22367c0ed0011) (w 0x147c22b814b0782 0x268643e88ab125e 0x14641a785331291 0x252428888829293)) (q (w 0x18f432280191342 0x24bc455887d10a2 0x147a00cc10b02fe 0x214400c814d081a) (w 0x22ac497817f0216 0x2414490401990fa 0x103422b84e1076a 0x14541da890490a3))) (q (q (w 0x8443fc488388ae 0x1b2c344873b0b56 0x18f449a831705fa 0x1fac0e1817f1052) (w 0x190441387df0c8a 0x32449783eb0032 0xed422a887f09d2 0x220c1ff85330742)) (q (w 0x21f4455810b125e 0x1d463a8873e9293 0x137c2d589a18db2 0x269641687f90422) (w 0xfac4a485190232 0x21f4455810b1106 0x18f43208827126a 0x20a449786450fd6))))) (q (q (q (q (w 0x6600c87df02fe 0x77c0d881b312bd 0xffc28683a11116 0x122c22b84550012) (w 0x6427284e10926 0x18f4320864502fe 0x24bc455887d10a2 0xbb433540198216)) (q (w 0x257c2ef81df8ce2 0x19aa49ac3a108ce 0x133c31b826f04a6 0x24d622a8935036a) (w 0x18f4270848b0a1a 0xed449a448b87fe 0x9ba49ac63d0742 0x9ba4a4c24d04a6))) (q (q (w 0x19c44afc249049e 0xd1413949a79292 0x2ac004801f072a 0x19c433584b909d2) (w 0x24bc43e885102fe 0x22ac28c80190216 0x19bc25c84e89353 0x8cc0048345003e)) (q (w 0x17d413782710dd2 0x214422589a90bbe 0xffc49a848b0a32 0x5fc497887d1156) (w 0x1ba60858019134e 0x78c49ac1f304dd 0xf941e083950466 0x19144d386e908aa)))) (q (q (q (w 0x6424588510c82 0x5fc49788ab10fa 0x7c0f143e58216 0x1ba6137827303e6) (w 0xd3433682e30c6d 0x133c2ef82330eca 0x11a427486e9040e 0xed422a887f08ce)) (q (w 0xf9429985110742 0x5fc1f583ff0916 0x214431e86410c8a 0x42c49788ab10fa) (w 0x138444140198032 0x21f400c83b588ae 0x66085892f1156 0xe541f2c04d04e5))) (q (q (w 0xbe44bc87348917 0x122c3ef44cf8ad6 0x1d960dc81c30e6b 0x154c18b82b3099e) (w 0x1fac413882d0ff2 0x5fc1e089171052 0xe8c31e86410c8a 0x21f600c84e70316)) (q (w 0x14cc29b86190741 0x42c43e89810a2a 0x18da270c4e10032 0x19c4335861985da) (w 0xe7c217843110fb 0x18f40bf810b082e 0x8c4d2873490ff 0x209c41680090aa6)))))) (q (q (q (q (q (w 0x50c0a488290fd6 0x13841f5804f10fe 0x5fc273818b0232 0x18f432086450032) (w 0x220e4cd801889c3 0x21fa455c2b30675 0x19aa43fc04f1106 0x25441a948838b72)) (q (w 0x16e4108866d0ff2 0x1a2439d85a50b56 0xbec4b286cb0c42 0x142418b87df0aa6) (w 0x1ba44148827105a 0x5fc085800900a2 0xfac31e86410c8a 0x62c07b80f30192))) (q (q (w 0x142643f874f0032 0x147a43fc7730e75 0x19b2497c18b09ca 0xd542dc89518c42) (w 0x1d5c19d85a50c1a 0x111434486d50e76 0x1d9417c84cf0d96 0x20143fc85530566)) (q (w 0x5244148827062e 0x1fac416892f0232 0x42c28484571302 0x1904322801902fe) (w 0x1452222c4e10c7a 0x19aa267c533091e 0x14dc21b85150c26 0x169a267c4cf0742)))) (q (q (q (w 0x154c108833d1342 0x16e424588270fbe 0x19ac01183c306aa 0x12cc00487f90cde) (w 0x126c08c81470292 0x20b428a86b50a36 0xf5441484cf120a 0x5fc085845708a6)) (q (w 0x11143ac88a70032 0x1b641ad833c899f 0x16ac270c73f0d1a 0x209c26783eb0aa6) (w 0x84409a87bb0232 0x5fc414848b0fbe 0x640c581490ff2 0xb22284c445114e))) (q (q (w 0x1b56337861f05be 0x20b431f87578c5e 0xe840a485130a12 0xf0c1dc818b0ab2) (w 0x5fc08585750046 0x6435a800907fe 0x11144538759081a 0x1d5c1d04509899e)) (q (w 0xffc0c5888b0a26 0x115420686b50012 0x1cec2d447578c7e 0x1b2c33586890b72) (w 0xc6c47b82fd0c42 0x3244ce87a909e2 0x1f7c10881c30eae 0xfac00c810b072a))))) (q (q (q (q (w 0x20a44538759081a 0x156431f87eb0a12 0x18ec41384cf02fe 0x1b52344c4450ff2) (w 0x13542b446cb8c7e 0x1a4c364873105fa 0x20ac42786510ec6 0x188431783a108ce)) (q (w 0x62c28983170d96 0x42c34481b9003e 0x6435a800907fe 0x142422a88a7081a) (w 0x18fc3f584450eb2 0x209c267817f0ab2 0x269c2ef44d58c76 0xe844bf866b08ce))) (q (q (w 0x1464247861d0c26 0x5fc08584d50292 0x133c20683ff0032 0x1d642848455114e) (w 0x11ac0d644d5888a 0x19ac47083770bbe 0x39424d84b30cde 0x5240c3818b0a32)) (q (w 0x1a2635a86570662 0x4643f585430315 0x1b6419c833d0566 0x8442d4873f0d1a) (w 0x177c2fa826f0fbe 0xd542dc82570466 0x64085866f0cd6 0x133c20683ff07d6)))) (q (q (q (w 0x11540bf8829114e 0x11143fc87590a12 0x1b2e259849a8d93 0x1f7c10884e10b51) (w 0x176c2fa823304de 0x10341f5810b0b72 0x20a44538759099e 0x138622287f902fe)) (q (w 0x1a9c262c2b30989 0x93c49d86430fd6 0x1384338837f0362 0x1eec08c86210ff2) (w 0x18cc3658519026a 0x142422a86890d92 0xffc20686b50012 0x11144538759099e))) (q (q (w 0x1354416817f0032 0x190c42744e18216 0x1d2c1c685ef0d4e 0xcf436986930dc6) (w 0x269c3ef82110502 0x11640bf88290216 0x11143ac850908aa 0xdfe3fc837f06aa)) (q (w 0x137c42786430fd5 0x1a343a586d90bd2 0x16a439c873f0d26 0x177c4a487df0422) (w 0x20ac1bf86710b72 0x20a41f5863309c2 0x4d408c87f908b2 0x1a2436486cb0a32))))))))) (q (q (q (q (q (q (q (q (w 0x1034004850908aa 0x42c0bf875907fe 0x133c35a84d5105a 0xdfe00c8445114e) (w 0xffc2ef81b50c6d 0x11143ac88a7099e 0x186433844df82fe 0xdfc1d0846709be)) (q (w 0x135441686890d92 0x1ad4004850908aa 0x10341ff80190216 0x11144538759099e) (w 0xe543ef437f82fe 0x23dc0fa81b909ab 0x267430a87a909e2 0x1434206817f0c8e))) (q (q (w 0x1fac18b86210192 0x14443ac818b0a86 0x111445384cf06fe 0x131441641f58032) (w 0x1fac18b81f50c76 0xdfc288818b0a86 0x1d644538019099e 0x7d631084450ff2)) (q (w 0x6d416f84670ea9 0x2b42ba82c908aa 0x241420683ff02fe 0x14440c585430216) (w 0x229c00c84cf06fe 0xb260fa84450eb2 0x131631d85590c3d 0x7c00480df0359)))) (q (q (q (w 0x10342ae83df0afa 0xedc22a8469030e 0x7d416484c50c8e 0x62c2a1817f0a1a) (w 0x24143ac80190a22 0x42c1bf853b099e 0x11520fac445114e 0x15d42ef82c988ce)) (q (w 0xd341a780ad049a 0x10341ff817f0cd2 0x62c08589050eb2 0x229c267837f0a22) (w 0x137e0fa8019088a 0x39422a84690359 0xd0405688ef0aea 0x62c0c3890511da))) (q (q (w 0xddc03180190a22 0x133c20683ff03ea 0x42c1bf853b0eb2 0x15f2270c445114e) (w 0x11a40d6899d03a6 0x232284c44b07be 0xf6c06f81ad0526 0x157428484550aea)) (q (w 0x6dc270897f098a 0x19b41bb837300c6 0x1d6420683ff02fe 0x42c482853b0a1a) (w 0xdfc288818b030e 0x6422288a7099e 0xb2a0bfc4df03ea 0xd3430a80ad05c6))))) (q (q (q (q (w 0x150c0fa817f0cce 0x42c1bf85110316 0x11143ac88a70032 0x66222880f099e) (w 0x17e2085c4fd0671 0x12f4338417f8b22 0x7d63b5870a835b 0x147a1bfc76b0dfd)) (q (w 0x9fc3ce43db8816 0x97414084458fc6 0x11163c68444898b 0x1cca267c5bb0cc5) (w 0xefc22b44df8ed2 0x142625b83a089c3 0x9ba2a1c023089d 0x50c0c54575809a))) (q (q (w 0x1a260da82a48c33 0x17e42fe81ff0b35 0x1b2627886528d1b 0xa8615181b10541) (w 0x1d2a151c2a706a5 0x13c22946d391ea 0x1b6611582728dab 0x115237fc7510b51)) (q (w 0x1dbc331470b87ae 0x260c37746938d26 0x2612377c3990002 0x18e2398c2a90562) (w 0x61a31cc66705da 0xb141a94667828e 0x1ce625c866a8e67 0x1132018c0310741)))) (q (q (q (w 0x19c3c7473b8816 0x1a0634081ae8e7f 0x1d5628f842f0a31 0x3362a680cd02f9) (w 0x1a8a2bcc5790ab5 0x21ac32947578ee6 0x1d9631187598cee 0x140c3b4c91b0ef9)) (q (w 0x19042ad478d8cee 0xfd437747e38c7a 0x95c335486b87da 0x145402784149117) (w 0xdb41c748a78a32 0xb8c30b863691c3 0x23be47c838e91db 0x184247bc43b0bc1))) (q (q (w 0x1c7219bc5ab066e 0x1692349c5030d26 0x1d5c38f471d8b76 0xe6446487088e3f) (w 0x11e4377446188c2 0x15fc2ff47098906 0xc841c9865504ea 0x232649a82728eaf)) (q (w 0x1c0a47cc3eb08a5 0x41fe86850dc2 0x24d61908654925f 0x10044b2c5d50b61) (w 0x26060d2818892f3 0xbea4c1c133030d 0x1aa40be489f913e 0x26761aa834e9337)))))) (q (q (q (q (q (w 0x1c52480c90105f5 0x136c3c1c6770f06 0x1aa635488529343 0x1dcc3bec77d0ced) (w 0x269632e87718ee2 0x268237bc6f70731 0x1ca438a49a181b6 0x269e27e87848e2b)) (q (w 0x61a4d4c677067e 0x1bb436849af831a 0xe8c22c844c8da3 0x26d636882fe9367) (w 0x19da4dbc0db02f9 0x16042b24885910a 0x1bce37983989373 0xcfa4ddc40f08a5))) (q (q (w 0xa404549bd8252 0x2706007856a937f 0x141a228c3a308a1 0x1bd41cc49c38252) (w 0x1bd6120888e8733 0x1c823c0c7810ced 0x53428f47218e52 0x223e4d386768e53)) (q (w 0x13024d3c0db05f5 0x39c0c444c1818a 0x223e447833a938b 0x14124e3c859071d) (w 0x11523b4c6770ed2 0x11224e4c02108ea 0x92411749cb8756 0xc8447749cd8682)))) (q (q (q (w 0x18e625e8638939f 0x214a4a1c3b71285 0x1a0c00048538a92 0x1a1634280008d07) (w 0x233ec67d0001 0x1aac0d740018cfe 0x1aae35681ae8cff 0x6ba356c6af035d)) (q (w 0x1acc0d746af8d62 0x10ae382842a835f 0x1a7a33bc7850ced 0x1bb434e469f8ee6) (w 0x1ac63b586f88d3b 0x1ae2359c76b0d6d 0x1db433e46b78ed6 0x1aae3b686aa8cfb))) (q (q (w 0x235cc7610eb5 0x1d8435640018ec2 0x1bb63b086f28d5b 0x1aba379c7490e55) (w 0x1c9c34146af8e92 0xe6639383988d07 0x23b2342c6e10d09 0x15344db46e18966)) (q (w 0x1c162a689a08df3 0x1c9e27784ed0731 0x1c4c285817b09b9 0x1cae3be877f1236) (w 0x17fa3a4c3f31395 0x178412981b10b36 0x19423b0c68d0eb7 0x17ac32f876b870a))))) (q (q (q (q (w 0x219c49f89070ec6 0xe3a3b6c7810efa 0x246c3be477386b6 0x1e361f9878c8f0b) (w 0x21ba1e7c3cf10dd 0x8c2476c5870b12 0x2cc4bf49a1809a 0x219c37149b7800e)) (q (w 0x274644285ec9397 0x1362363c6830d8d 0x114a4e9c65311fe 0x4640c349d587fe) (w 0x27662ec868c93af 0x17e42ff82530bc1 0x19bc12b85de93b7 0x277e1b5868693bb))) (q (q (w 0x17a24f0c131030d 0x3dc0c44885910a 0x272e4e5839293c7 0x19524f2c6e30721) (w 0x1c3242cc39310b2 0x140a849e78d0a 0x27a613a808e82a3 0x14624e8c5bb13a1)) (q (w 0x1bba4f5c11908ee 0x238c28249ed89de 0x27be06484dc91c7 0x19824e9c0cf13a5) (w 0x238e1b1811f11c6 0x140c30585a10cb9 0xf1c22a49f1920e 0x27ce22984170006)))) (q (q (q (w 0x178a4fac4b30cdd 0x16c42db89f7849a 0x274e18d89d293f3 0x1c724fdc0f50311) (w 0x188c2a98865129e 0x238e29588e2929f 0x171e2e385c510dd 0x27e24eec9dd0cd5)) (q (w 0xd743bc49fd8816 0x474295850493ff 0xbb617686709403 0xe82501c42f0b61) (w 0x60a502c53d0a7e 0x1a1c3a34a078232 0x1ce625b87389413 0x1722505c5bb0cb9))) (q (q (w 0xf542fc4a0d8e86 0xf7c2fd4a0f87b2 0xb643164a118bfa 0x112216cc64f0caa) (w 0x1052509c425083e 0x10142d84a158862 0x10cc0454a178ba2 0x17bc21486f49433)) (q (w 0x169237ac5810bd2 0x282a50dc429083e 0xddc1184a0b8c46 0x185c1a64a1d86a6) (w 0x4fc1a64a1f8cde 0x288e3b3834e9443 0xf8c4624a2586a6 0x4ec1a74a2787ba))))))) (q (q (q (q (q (q (w 0x126a515c22d1453 0x21aa516c51b0166 0xeac26b4a2f81b2 0x26de05a89b69463) (w 0x171c18f82890719 0x198c330862b0c52 0x116c2e285e88c57 0xe6c2c889da9467)) (q (w 0x28de20a851a946b 0x229c24d80070166 0x117c14585ee9473 0x28ee343875e88bf) (w 0x14640c2847713dd 0x14e429a83a093df 0x16dc21d89f6947b 0x1aec10c49f78b62))) (q (q (w 0x68c0c342198d5a 0x290612a808e947f 0x290e24280d309b9 0x2112522c5d10b61) (w 0x1452422c4b7086a 0xd741c74a2d945a 0x292609c8518948f 0x2592525c35d0721)) (q (w 0x243c3054965880a 0x6340c44a4d8efe 0x29460168114949f 0x22a529c2470539) (w 0xd6433f4a55831a 0x1e0c2408a3094af 0x10ec21885148f07 0x296621a83a09463)))) (q (q (q (w 0x22252dc2c50699 0x176c3364a5d80b6 0x29861f5845094bf 0x27f44fb839f1459) (w 0x2996205845294c7 0x28b2533c4af10f5 0x154c2b24a6987fe 0xa3435586c294d7)) (q (w 0x1b0e1f58456851b 0xdfe485837f07f9 0x21ee25e84b310f5 0x298a534c39f14d1) (w 0x740894a638816 0x146a536c3c70042 0x1ce427c4a6f947a 0x299a538c5cf144e))) (q (q (w 0x1b843394a67896e 0x29162008a4494e7 0x150253ac0c1016d 0xa243434a77873a) (w 0x6fc2b34a79850a 0x102c4234a7b8b12 0x29fe30382fa94fb 0x15922b7c56f08a9)) (q (w 0x10bc2844a818746 0x2a0e20088548a13 0x58a542c4310bf1 0x1ce41d0416388c6) (w 0x13e239cc5cf144e 0x61a543c39b073e 0x1d6a544c457009e 0x2a144ed475b8862))))) (q (q (q (q (w 0x1d6e3ad868c93b7 0x1842542c46b08a9 0xf0c22b4a8b854e 0x2a3e10a85aa951b) (w 0x21f224ac4951491 0xe82524c39f0bb2 0x27641d04a91886e 0x2a561cf85de9527)) (q (w 0x135a54bc48109b1 0x21d432a4a998902 0x23be31188ee90eb 0x61254dc8b10699) (w 0x237419e4a9d81e2 0x2a86318866c953f 0x126a551c4fd0679 0x1a9c3284aa5816a))) (q (q (w 0x2aa607b818a954f 0xd4a555c227069d 0x1340044aad8452 0x162c2c685c6955f) (w 0x2ac611683528b1b 0xe3a559c0790fcd 0x19fa55ac31d06ce 0x292a55bc27704f6)) (q (w 0x1a0a55cc35d0996 0x6ba55dc123024e 0xd4a55ec27704f6 0x279255fc34f05be) (w 0xd3a4f2c86706b6 0x1a43f34ac1827e 0x2b1614b826e9587 0x2b1e2b885f704e1)))) (q (q (q (w 0x9ca564c4af0931 0x19ba565c8c903c6 0xfc4974acd85be 0x146c0598514925f) (w 0x2b4614b8270959f 0x2b4e2ac861f0c8d 0x1c46285871109ad 0x16dc2d984310825)) (q (w 0xde450f851895ab 0xd3250fc53b027e 0x160442c42c7858e 0x2940b848598502) (w 0x7e40f14ad782da 0xd3c058834a95b3 0x2b6e12785fc8163 0x5a40b5825500c1))) (q (q (w 0x23ac1db83a095bb 0x2b860dc827295bf 0x1132571c9050a31 0x1ab4380444d88ce) (w 0x6c4148893a8e03 0x2b9e38e882e95cb 0xe0a265c4cb0721 0x2b40044ae985be)) (q (w 0x146c2588a5895d7 0x6c41194a598a3e 0x1341ca8acb03c6 0x170c32f4aed9596) (w 0x23f607988fc95df 0xe52578c2271449 0x1445654af383b2 0x2bd622a8453077e)))))) (q (q (q (q (q (w 0x4420c1c1310305 0x11ac3cb4af7817a 0x2be6140827f1056 0x61257dc29b0121) (w 0xf5452c4afd81e6 0x184252cc45708a6 0x213c3284aff88ee 0x7140de89849603)) (q (w 0x19b421d8540838b 0x16e42da4b038cde 0x1adc33f4b0587d6 0x2c1e21a84748d6f) (w 0x99a584c98b0c1d 0xacc17c4b0b8d82 0x2c3e0358796961b 0x146a588c6230ca1))) (q (q (w 0x2c5609a8b138a76 0x146a50eca1d0699 0x1ca6394849b0962 0x2c5e001800701f9) (w 0x209a58cc4b10935 0xee41644b1b8386 0x14cc4fa8ae28593 0x119c1e34533873a)) (q (w 0xaa41af833893eb 0x2c7e1ec83c6963b 0x1832590c57b04e5 0x10c42db4b238aa6) (w 0x1e43e84b258b66 0x2c6e58d87ea964f 0x1eea594c0db09b1 0x2cb64178b2b86da)))) (q (q (q (w 0x1ffc3eb811b0f81 0x2cc62e985b2965f 0xd74085c10b0ced 0x1af634186bc9667) (w 0xd141374217842e 0x2cde0a2834e966b 0x143e28784b10939 0x18da59cc1d904e5)) (q (w 0x2cee338866d097a 0x2cf606f81410315 0x147a59fc95f069d 0xb941a54b41816a) (w 0x2d161bb88ba9687 0x18da5a3c4b10931 0x8841ca41ad835a 0x176c5724b4984e6))) (q (q (w 0x8842eb85b29697 0x2cfe10e8b3e8baf 0x18d25a1c2dd1685 0x245c3fc41ad835a) (w 0x2d362e785fa8c6b 0x2bf25a7c3f30891 0x1341194afd825e 0x147c3aa841496a3)) (q (w 0x2d4e0a4834e8eab 0x1fb25aac6231075 0x10ec2ef4b578aa6 0x2d6e1b9834a96b3) (w 0x9ca5aec1d104e1 0x8a456a4b5f83ba 0x2d8600f818895ab 0x2b4a5b1c01f1125))))) (q (q (q (q (w 0x2d643374ad38c76 0x7741384b598cda 0x2d9e00f827096cb 0x281421a89050a81) (w 0x8845984b69897a 0xb5c21283ce96d7 0x19742f4823f03d6 0x146a1e7c5eb0cbe)) (q (w 0x16042f5465d827a 0x6da5b7c28116db 0x43a5b8c2990536 0xde45604b73805e) (w 0x173c17687749583 0x19b45b4867085db 0x2dd62e7866c96d3 0xe825bbc3f30a0d))) (q (q (w 0x4fc28c4b7988de 0x22162dd888496f7 0x169a5bec37b0cdd 0x13c44e94b7f8422) (w 0x2e06027815293a7 0x2e0e502837d0ce9 0x21ce2a988730f01 0x925c2c3df0b39)) (q (w 0x1ea25c3c0f503b2 0x2e2e4078b8989e2 0x9aa469c8d30cbd 0x8ac1374b8d840e) (w 0x7fc0fc8270971f 0xe6c20b88489723 0x148428c89409727 0x22b645687d0972b)))) (q (q (q (w 0x4525cbc04b00c5 0x30c08b4b998192 0x2b0e561878e9737 0x45a319c6330741) (w 0xf8e2cd83e307ce 0x270a287c0b30a1d 0x153459449c38a92 0x2a5e2a28a969653)) (q (w 0x1d225cec0e51301 0x152450047498a8e 0x15362a68a429403 0x1e0a385c3dd0e15) (w 0xc57a47838a8e 0x1c462a287109487 0x3fa2a7c54f0e55 0x104a07dc0fb000a))) (q (q (w 0x3fe2d885b300a2 0x2bc2395c5451531 0x151c3c64a99800e 0x2bc612685de8f1b) (w 0x1ee000869700f5 0x1a5e0278511082d 0x54257ac5530acd 0x102c52c41518006)) (q (w 0x8c2b98ad8973f 0x14412682328ae7 0xe6c2f04ba18b5a 0x9c40e781b69747) (w 0x2e9e119826e974b 0x15a2184c3090315 0x27d422b4ba98756 0x73c49d49f588a6)))))))) (q (q (q (q (q (q (q (w 0x2eae13881db83b6 0x2a725d1cba30b35 0x2e4c1e34a9d825e 0x14433d4bad92b2) (w 0xe8c1f58710975f 0x20da388c45508a6 0x19144074bb18b02 0x61607381849767)) (q (w 0x16cc2d88051045d 0x2ed61f5844e845f 0x11d45dbc40b1091 0x16cc59285e29773) (w 0x2eee2c088348bc7 0xc2a5dec5811061 0x19ea5dfc1d901ea 0x203a5e0c003081e))) (q (q (w 0x20b45e1c81b152e 0x2f1e1f985aa978b 0x44a5e4c5f50b61 0x30606080b7095e) (w 0x18a5e5c21d1179 0x2ac1a6443d887a 0x2f3e2ed8670979b 0x297e2ed81ad14bd)) (q (w 0x16ca02fc05f04b5 0xaec0db4bd18452 0x2104311883e97a7 0x1f0c295882297ab) (w 0x1b7e35786de8f87 0x2f5e25a84b305dd 0x53a4bec97d08ad 0x2c6058834f009e)))) (q (q (q (w 0xd325ecc5810ca1 0x11525a0c14b1682 0x4fc28d4bdb8046 0xd3c1ba8bd297bb) (w 0xb141a54bdf86a6 0x2f8e0ec827097c3 0x2d6459d8a950c6d 0x2a5628880b08c6f)) (q (w 0x2f9631b82531675 0x178e2f182530b65 0x1dea5f3c1cf04e1 0xfac28f4ba39746) (w 0x2fae028845297d3 0x193a3b8c7710d21 0x16362e3858d09de 0x18325f6c2b305f5))) (q (q (w 0xdcc1a648d391a6 0x222e445866e97df 0x2fc640381c30fcd 0x19ea5f9c11b0f71) (w 0xfcc40d4bf58006 0x11b41d04bf7900a 0x2fce0948bf297f3 0x17a5fdc1b91719)) (q (w 0x8443f7405f846a 0xc5d342358fca 0x47c09487ae974f 0x6560ca879697fb) (w 0x2ffe3cd80670fa9 0x1f62585cb0b0ced 0x17fa600c79f00ce 0x36c17e4c0388d6))))) (q (q (q (q (w 0x301e22b8804980b 0x224a604c2291191 0x1e44024c0b83b2 0x303e5878804981b) (w 0x62a608c2810721 0xac417f4c1381ca 0x178e2f1826e982b 0x2f1260bc0e30d9d)) (q (w 0x7f414f4c198e2a 0x1f4a60dc08f0116 0x272a60ec7ab032e 0x2a7c28349cb862e) (w 0x1e4c03387cc953f 0x17263a285c88f9b 0x61a4efc36713bd 0xf410d48e791ce))) (q (q (w 0x10442db4c1f84ce 0x99c00781cc9843 0x308e15e834c839b 0x1a1a0e5c0130395) (w 0x22612c3190622 0x196c2f54c27826e 0x4bc4864c298ca2 0x19fc35981cc921b)) (q (w 0x30ae1bb89b0839b 0x169a616cb5d0011 0x102c5674c2f8ea2 0x30c661286f6959f) (w 0x19e2619c40d08a5 0x645994125824a 0x1ab63568a0c9667 0x6da506caa30ced)))) (q (q (q (w 0x30d614a8aa38522 0x2cca4b1c9630cbd 0x283c22a4c37840e 0x100620085b4941f) (w 0x60261cc27504dd 0x644334181831a 0xe3c61ec6e31877 0x2562620c35d187f)) (q (w 0x2b2c0018c438046 0x644474c4584e6 0x31260e98270988f 0x22d2625c1b904d9) (w 0x10dc5324c4d8372 0x313e06b8678886f 0x272a628c5931699 0x644f24c5384ea))) (q (q (w 0x3156508890493cb 0x1de2629c01918a5 0x316613a8c578032 0x272a62dc6b30cfd) (w 0x643be4c5d8032 0x318600c867698bf 0x68448688a511cd 0x319661e839298c7)) (q (w 0x18843ba4c6784ea 0x31ae18b838e98d3 0x19de33b8c6d8dd6 0xacc4474c6f8032) (w 0x21245838452911f 0x31c614089fe960f 0x31ce18c81bb05f1 0x313a090c1210249)))))) (q (q (q (q (q (w 0x6ec398412581a2 0x313e104820f0382 0x22d2085c2110215 0x1b4e0e18b6f0da6) (w 0x31d6039806d0d05 0x17f263bc62f0cdd 0x6344e24c798b9e 0x16dc0268a5898f7)) (q (w 0x2de62368b7898fb 0x31fe17482e50cd9 0x2da2640c5530c21 0x22641c5fd1422) (w 0x11bc0bf4c8581c2 0x39c0d0818882ff 0x1954254862c990f 0x28242e6462d8ca2))) (q (q (w 0x221e2c088869413 0x154c3be887f0b55 0x322663a8abc8efb 0x1dae2c0876b16d9) (w 0x43a645c3231735 0xc5c3d84c8d87c2 0x32462408994991f 0x13fa363c6c70571)) (q (w 0x89c5144c9384fe 0x25c614789709453 0xd341a982490705 0x325e0348804992b) (w 0x9d40dc826312e5 0x1b1e04f86c69933 0x1be264dc2870725 0xdba480c0db1202)))) (q (q (q (w 0xa3c137436f8dbe 0x32761d588968dbf 0x19fa64fc02d0225 0x19c3ce4ca1861e) (w 0x219c37183029947 0x2ace55987c690cf 0x1e8e18b83210f45 0x1de2652c29317cd)) (q (w 0x175420047798502 0x329e37d83b28803 0x9fc654c3170f1d 0x1f5a655c391071e) (w 0x16b450a4cad80f2 0x10442da4a1580a2 0x1f041b68840995f 0x32ce33c87409963))) (q (q (w 0x1e5233bc6770f8d 0xdf45e74cb580ce 0x203406d87e8979f 0x32de09186ee901b) (w 0xd3a65cc05d0115 0x4ec6134cbb8446 0x32fe02d816c997b 0x53e0018005029d)) (q (w 0x33061c788991961 0x330e0db8bd317dd 0x22a662c2e3036d 0xdf465f4cc7805e) (w 0x10fc56b8b80997f 0x14d40628168887f 0x2e06061810c8a6b 0x3326061837b02d5))))) (q (q (q (q (w 0x1e22528c32514a1 0xa044e5478986b6 0xa6c2ca8c029397 0x3336311882e9997) (w 0x96a667c0570115 0x174e02d82250ba6 0x2ea221fc43f02d9 0xc5c3f34ba98386)) (q (w 0x334e1bd81b699a3 0x2f1a66ac53b0ce1 0x95c3bd4cd78422 0x9540b44cd98bf6) (w 0x4b434143818702 0x148428e412b8256 0x11ee23d86ee825b 0x141228ec2111379))) (q (q (w 0x5d62408a9702ea 0x26f609383f90a15 0x7fc66dc247036d 0x337e0e18af499bb) (w 0x202a670c0790fa5 0x6443dd4cad995a 0x328e65187d68323 0x2a92671c5cf045d)) (q (w 0x14ec5bd834d0a66 0x8b42db4aa5827e 0x339e2c0887499cb 0x1dea674c2e30599) (w 0x8c0f045938b26 0x20e45ea8b2283c3 0x16ec5aa4bd5907e 0x10144fb8a2c96ab)))) (q (q (q (w 0x13c33d49f7873e 0x23c1f08034945b 0x10bc34b40358112 0x96612c843c87c3) (w 0x26f221ec547169d 0x68c4f045498a92 0x2b60568bcc8d2f 0x297a2e9c2990ba5)) (q (w 0xde455249bd836a 0x297e54a834e93c3 0x174a0bac54502e9 0x151c5bb454586ea) (w 0x174e50b89f68a8f 0x28da4fbcbd51065 0x1d5424d84b1073e 0x285e5b688208963))) (q (q (w 0x18ca51bc24d036d 0x2a56482866f1492 0xc2a552c62116b1 0x91c1184b4f8372) (w 0x2dde2dd882896b3 0x27c648d898b13e1 0x1e1a5e6c0c91789 0x19c3e9478789e2)) (q (w 0x33ae34b800897ab 0x20b441789410ee1 0x33be2dd8b6c99db 0x24ea678c2c30011) (w 0x6443e84ba39746 0x154c46941918f2e 0x1bf41d848d38c46 0xf3e2e383ce8dfb))))))) (q (q (q (q (q (q (w 0x171e1b1811b0675 0x1e5a50bca171039 0x8740db4c97992e 0xd6125803499e7) (w 0x99a42cc32110b1 0x2a5c5dd4cf58502 0x178e11485e29777 0x16d422982531289)) (q (w 0x2516115840f04de 0x33de1a783771985 0x327a67cc469089d 0x88c6614c9f864a) (w 0x33c41a6422399ee 0x33de205867a9987 0x33ee05e81a70219 0x281465f8cd302d5))) (q (q (w 0x334e05e802d005e 0xd4a610c22b1841 0x146267ec2290586 0xde46614cff8a76) (w 0x444019810c9a03 0x340e0d081848067 0x22640c4811901 0xc7c64d4cfd99fa)) (q (w 0x2f9e14a8be69937 0x338c34582491379 0x283e0b18a0e9a0b 0x2a4e1cf84631525) (w 0x341e14a81cf04d9 0x3426345824919c5 0x330c02880070e51 0x2aac661472996a6)))) (q (q (q (w 0x2d4e3348c549557 0xfa2171c2e31599 0x2f1a018c5950062 0xbc5fc45958aa6) (w 0x15c4ad8535011e 0x2d3a566c297158a 0x22cc3944b4f861a 0x11ee242847a8e53)) (q (w 0x7125fcc46b1865 0x3d40c54c33855a 0x342e0fd82a498ab 0x33ca686c3c30dad) (w 0x343e138827303f6 0x114a688c6cb13b9 0x8a414e4d138eb6 0x345e18383529a2b))) (q (q (w 0x14522f5c2810bd5 0x22d268cc8a70822 0xaac45a4d1b8386 0x347e30e83529a3b) (w 0x22c048825100c5 0x1ec419587e49a43 0x91c68a432b8fde 0x17f42d985f903fe)) (q (w 0x348e0a280089a2b 0x115a692c2271595 0x173c07f4d27882e 0x34ae3c285469a53) (w 0x1f4233bc0190ced 0x27fa0cac7a9032a 0x643c249ff8032 0x1ea40cf87968f0b))))) (q (q (q (q (w 0x201469588289a5b 0x6fc17e4d2b8032 0x2ddc41543198632 0x31c600c8c7096ef) (w 0x84408f835b153d 0x6441487bb17ee 0x1eec0c987d0823f 0x2f4071810e953f)) (q (w 0x34c62e78a109a5f 0x19fa53bc39b14ed 0xa041c64d33863a 0x34de3d183929a6b) (w 0x34e63cc81c30f1d 0x164a679c2bf19e5 0x28a454d45938362 0xd3c679834c9537))) (q (q (w 0x34ee14a8b5c99e7 0x28a65148c271535 0x2aa254dcb77105d 0x70c3f84c278266) (w 0x643bf4d3d9066 0x30e661c83928eff 0x1a323b4c0190ed1 0x2f8269fc5cf16d2)) (q (w 0x5f252dca5b009a 0x6426b417d8032 0x141e00c850689af 0x140a282c0190a09) (w 0x6426d45038032 0x137600c84dc89b7 0x142a26cc01909b1 0x64224450b8032)))) (q (q (q (w 0x24a600c89288893 0x1d92349c0190d25 0x6444f47658032 0x238e00c88e2913f) (w 0x1db23acc0190eb1 0x6444e476d8032 0x1e0600c8780913b 0x26a24e9c01913a5)) (q (w 0x644cd49a98032 0x284e00c8a129337 0x22124f7c01913dd 0x6443948858032) (w 0x293600c8a4c90e7 0x269243bc01910ed 0x643b849a58032 0x42e00c810a8ee3))) (q (q (w 0x1df24e8c01913a1 0x64585477d8032 0x283600c8a0c9617 0x1de24e5c0191395) (w 0x6444747798032 0x2f8600c8ce6911f 0x21d2673c01919d9 0x644f848758032)) (q (w 0x219e00c886693e3 0x1aa2443c019110d 0x9bc3ef40198032 0x33b638a84da8d53) (w 0x13724edc9db08a5 0x8ac49147198e32 0x350e054816e9a83 0x99a5efc13f17bd)))))) (q (q (q (q (q (w 0x176c56d4d4583d2 0x7366a281cc95b7 0x331a49ec93d021d 0x331e29e8a0516f2) (w 0x35160b48845022d 0x211608788450125 0x2ac2042c08502e1 0x30ec3b74ab1828a)) (q (w 0x18aa6a4c6631a8f 0x318461d86eb0ede 0x8444d44d4b86ba 0x353e32083c49a9b) (w 0xf5c2274d5189d2 0xf741eb873a889f 0x24641838ab09aa7 0x1d52183c91115aa))) (q (q (w 0x2b2a6aac14b015e 0x25bc1974d578452 0x35662408768865f 0x142a6adc11b1201) (w 0xb943374d5d8902 0x1c7e38f850a9abf 0x104a659ccb30b99 0x12c12c4413885e)) (q (w 0x1eea6b0c453011a 0xc5d74d6386b6 0x154c4164baf8462 0x359e5f580529acb) (w 0x350e09c8d430a31 0x32ce10a820d1965 0x35a630f891115a5 0x35ae2ec85cf114d)))) (q (q (q (w 0x30ca6b6c6e90fbd 0x1372619c09f0086 0x14126b7c50b02f6 0x120426e4d718902) (w 0x1fe43b987ba9ae7 0x35de2e78b689aeb 0x3fa6bcc0031a4d 0x269a6bdc5b1085a)) (q (w 0x30ec3a54d7d854e 0xe6c07f4d7f8bde 0x319449f88ae9b03 0x36c4cd48af8f02) (w 0x88611086de9b07 0x137236fc1970199 0x351c32f4d858e2a 0x36261408c649b0f))) (q (q (w 0x32da584cb0918bd 0x149c291850b0a92 0x1e341d683a51236 0x12041f9854f18be) (w 0x142c22384dc874b 0x152623585fc875b 0x153e2d9857704e5 0x295237fc6ff0f01)) (q (w 0x6344524a558052 0xac07588d49b17 0x23565ae87de8057 0x363602e846d0125) (w 0x363e1aa852102d5 0xfa26c8c0bd02d1 0x6d414f43e98042 0x1d443c04d938366))))) (q (q (q (q (w 0x365e2dd8d869b2b 0x1a02552c3551549 0xbe417e82d30136 0xa1437586d1071e) (w 0x36666328c610512 0x30e2340c2d30d01 0x18242854d9b8452 0x1a2a304c3f3178e)) (q (w 0x30ec43c4d9d8452 0x367e383889c90f3 0x17e413a857f10b5 0xc6c3ac485b8bfa) (w 0x368e1aa8c6e9b43 0x1bfa6d2c4df0efd 0x26841a54da787e6 0x30f447049a1869a))) (q (q (w 0x36966d285669b53 0x142a6d5c1c31615 0x36be2408dad87e6 0x36c63f487e70fde) (w 0x1f3c3ea8daf0fb1 0x10741fd47d98f96 0x1d266cf87489b5f 0x1d5e37187630ead)) (q (w 0x36ce22e845b0ded 0x89c54c863b0dd1 0x18ec2ae857c9b6b 0x17dc5c88b849b6f) (w 0x251c5814db98afa 0x2c865908aca9607 0x238a6dacdb51231 0x33b444e48e38c46)))) (q (q (q (w 0x1dfa6ddc3ab19db 0xd746a44dbd8e26 0xa0c1438d329a93 0x1422699c391071e) (w 0xf5e229845507ae 0xd4a284c1930ee5 0x64c4944dbf860a 0x36566ca85aa9b83)) (q (w 0x1cac26d880d0f9d 0x370e21486ac901b 0x37163f586a705f5 0x288e558822d1445) (w 0x28f24f0ca1f13c1 0x14642dc8b771422 0xd34103861d0b52 0xe3c13a8355069e))) (q (q (w 0x1a9c09f87eb18ba 0x1e043a88c610dd6 0x22b250fc8290c7e 0x16e45bb8549030e) (w 0x347c5bd4ab1831a 0x198c2d48521040e 0x4fc13a83891562 0x1e043a88c3b0ede)) (q (w 0x2ac61f58a1f1052 0x25dc15389a70fa1 0x2ac41c68355069a 0x1bac3688a1f031a) (w 0x1fac1f586a718c2 0x4fc31e880f0c7e 0x13740bc87d092ef 0x63423b850d13de)))))))))) (q (w 0x14415189a693df 0x27bc0c387550fa2 0x201438a86d10756 0x25dc44e8c61031a) (w 0xfac09f86a7143e 0x18f4407863f0fd6 0x151c63b104e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(12,409860003831472150),(21,6752269527285920596103),(24,4888595568657767060404891605606545),(25,455612715245090992391564951686),(26,435807186179695355393494622342),(47,321265438430319699119964784956359499186314),(61,2877899250978227568646),(66,544756790596415182150296567953),(86,103366643605651),(88,65893947393870761792094364),(96,527418073891008798754985894024),(102,10551929440923711389721),(125,963870386419859607),(127,8707921672962785788108),(133,481918149437308975),(143,579421832443488136436658954287),(144,1751932692720738310),(146,1751930493697449994),(149,1824007880823758854),(150,986403780672307293),(167,981871590655615111),(168,981886983818403975),(177,132505379938511),(186,7018560508610361091499881717309471),(190,1288047087694594070),(191,1085497268072161425),(192,87421510402081),(193,720663362091008139),(194,824246703410593945),(199,9298217479472999424154),(200,86871888756769),(202,86871620321313),(214,1103514965451964596),(215,222104838832168),(226,31131758528153741401669642),(229,10847144907794660253719),(230,6125540257300004097690147737665578),(237,8892393593657189851303),(239,139104060407989),(240,1035937327380496551),(250,3187027),(267,17531121683048928624328710),(268,32038452888361113923944458),(272,129204361732241),(273,9334894775043940892811),(279,8707921672960638042284),(282,8633913996085943459883),(300,130302598029450),(326,33851841631294956146851856),(336,131953275027600),(337,73450877604215149808558205),(355,1094478076094660755),(356,132505044328583),(364,113652751979875015265550420),(369,139102986346675),(374,1139543212648267957),(385,1441182670238515217),(387,71032435610619941236367519),(388,100616522424474),(396,1396172513025007638),(404,12416630936),(405,6369256027706776000641441565368346),(406,596758434119240261596547211430),(407,842274846419402904),(411,7505387856700126030729720984199195),(439,37478951172067865624117276),(447,32039633624114613744893962),(448,5111711970866114490478215791067284),(458,1053944579131490442),(460,222656742391880),(466,37783175096029308653264927),(470,856757873700759480692629520406),(474,1139531116678078666),(487,4237642504136466491769222900821201007961079848),(491,121510599196879),(493,1058466323049865370),(496,128657693171867),(497,70428415323580756971954324),(498,96218408771723),(500,70125667467947568205463687),(512,1139539912234213546),(521,995415378242396298),(533,124523344331401877609070604),(539,1067482319001608397),(542,12322906976431257542726),(543,321263112565330333312722423503567937839244),(546,131953073455153),(548,1504246261309063238),(550,1085481323207401670),(551,977395482241876169),(552,114363102478407),(559,1657386792259280913),(560,3099417838839076028432),(573,34759827421229969580310534),(581,1053944579131490459),(586,1094495670428213395),(600,599233709255209296722970951818),(608,73752592536779443454320793),(610,131951059410991),(613,2213875027614258954266),(615,14020088508102268911676),(616,1134993975368638494),(618,1053944578527281198),(619,1540279456911474758),(620,1540279456911474710),(621,1540279456911376406),(622,1540278906820018198),(623,3449191),(624,127008023109834),(638,3547451),(639,175925551824928),(641,1558296054712647754),(642,1558296054712647706),(643,1558296054712582170),(644,1441184320109928477),(645,1558295504352788506),(647,133055739748507),(654,94904624852840169098043423),(663,3431499767861029175324),(665,1139531116543705242),(666,66196547657538609962229900),(673,936862535503896711),(674,8892389092256384262289),(675,12765628834750780792858),(676,1085497266461343889),(677,11745411121),(678,12618090908207934595091),(679,1062978720179282090),(688,8892393606303452627088),(695,128108608487631),(697,128106460790951),(698,96768768565387),(700,133056142303399),(710,7626495531045867648397989466505256),(713,9298244509318174343337),(714,109412029908202684592807978),(739,11585118260681968443421),(740,14905473674646081077292),(745,76171255918323485374070989),(747,1139539913509036205),(753,9298240006267967332527),(757,1657386792527921199),(772,7343088965789655503642497999257626),(780,120407194779795),(789,114859759342609027713007676),(790,113652751979875015265288244),(793,1139545409590984885),(794,87421577379898),(795,76473487395749536770457772),(796,16443482301),(814,990912328102027403),(819,120407261962379),(827,819741997626818590),(828,213856219643910),(829,1035945575932575878),(830,216055242899462),(831,213308745809960),(832,34456636623030742931537938),(833,222652312666118),(834,224851335921670),(835,224853617901608),(836,1080963428250878096),(837,1139543212648317098),(838,1085497268005109960),(839,3514655),(840,1711436585595797564),(841,37782916774058281973399612),(843,87421711687819),(844,3514641),(846,3547417),(847,3416349),(848,3383583),(851,1491001),(852,11812552750),(853,216057524879400),(854,33853944816841031007174696),(855,220455571390504),(856,3187015),(857,3186983),(858,120960977199251),(859,164380478373928),(860,3252597),(862,164378196393990),(863,3481903),(864,3547439),(865,13893156939),(867,34456525915544701768908806),(868,1693417237404647449),(869,1103514963975757970),(870,3449143),(871,968358042658816138),(872,3547447),(873,4169450606046654906415),(874,114363102093451),(875,129207314800838),(876,129204361674891),(878,118208171557011),(879,1288077324264357913),(880,16443400371),(884,1035927981598785687),(885,3547457),(886,218258695880776),(887,3099395317538511470598),(888,3283907800872843280408),(889,3285347),(890,7464233777429623068099558614106184),(891,224306009833544),(892,10551929453568162258970),(894,15052930516600733884422),(895,59380809154602),(896,181972664418344),(898,396364600662482975),(899,3514703),(900,27506272503542194532073478),(901,14564319433),(903,3383639),(904,62871779981883183280570394),(905,3449175),(906,3514711),(908,1292580927314640918),(910,13356005721448725102666),(911,1292583126337929242),(912,3514715),(915,222657078026316),(916,599229174639565999459586490502),(917,12618090910408166268998),(920,17833685210871661313736710),(921,1094477526070542490),(922,1053944578527420462),(924,1139543212648243404),(925,1058466322915647686),(927,819734300642893855),(932,3948067152569081397327),(934,14429429877),(935,1761334),(936,3481963),(938,8634062630277010899082),(939,15201202598601981952025),(940,7785349176),(941,76171219020333936612565192),(944,76171219020333936612573384),(946,68727194976312),(947,1089975025887764626),(948,50583642456090),(949,113652604369893079082917949),(950,563013732679909480),(952,68727195009084),(953,1441184320109936669),(954,1139544862318485724),(955,1058466323385409671),(956,62126433886240),(957,9298244509318241452204),(958,517972787932512298),(959,420),(960,424),(961,4243215057748501389391),(962,347),(963,684626314170916880),(964,702640710801121296),(966,481935743771099215),(977,12215058489),(993,8929206002164486258781),(994,138548934582331),(998,963857191340261423),(1004,7018312956572696246439134701535258),(1006,8634058129426229575815),(1008,100615985512595),(1009,1859799),(1030,6937123890990246386647276030976070),(1058,4482848325663525781442146834940040),(1059,13893189713),(1060,13893189833),(1061,13577587343757813801040),(1062,2629919),(1063,15435964521),(1064,1139531116678078603),(1065,10551947470165694996502),(1066,113813212446865),(1067,3449209),(1068,4169428079801643827225),(1069,8892393607397057691680),(1070,11408883751),(1071,102260688543771),(1072,128106997817542),(1073,119311441690777),(1074,1693417239149863000),(1075,30789479956497),(1076,828762947891413043),(1077,27506161805062804009533446),(1078,3383611),(1079,3099395317540793450536),(1080,3481959),(1081,517972787932479526),(1082,6980042808),(1083,63779258556504),(1084,7785480248),(1085,1103511116020621519),(1086,1139543762471190740),(1087,3416427),(1088,113813212455110),(1089,139104597278829),(1090,563012083009781840),(1091,62129319837744),(1092,116562259992721),(1093,139104597278893),(1094,3547423),(1095,517946946456313882),(1096,37480722275684918531293224),(1097,129205167055014),(1098,11142297321521979711530),(1099,13208332681418425950255),(1100,1441214006924009504),(1101,1441247545853935648),(1102,428),(1103,30790016974870),(1104,13960339527),(1105,10738720915),(1106,87971601784967),(1107,8634067138824709456076),(1108,120410416398475),(1109,11585073225236054728730),(1110,10604380193),(1111,508955691529404448),(1112,1094477525801844870),(1113,118209782210714),(1114,170427993702438),(1115,1441220604195176496),(1116,1711436585125765173),(1117,8929070911221921120426),(1118,132502896615594),(1119,100066161795102),(1120,139104596893867),(1121,2629947),(1122,1139543212648366288),(1123,7490080713748104462364),(1124,11745444009),(1125,191870416814152),(1126,1139543212648317130),(1127,1139513522008596634),(1128,118208238706841),(1129,37783175100541705447243826),(1130,96768365748270),(1131,4612208486565724749856),(1132,120407060603014),(1133,3383643),(1134,2842939),(1135,3416379),(1136,1441220603993653277),(1137,4612203982417817985053),(1138,121510732996732),(1139,720663362090975366),(1140,87421711769734),(1141,1139531116141191322),(1142,3874280172425214066732),(1143,4612203980767074123808),(1144,111834973357709642949214290),(1145,120407194820742),(1146,3383607),(1147,1135037413930541228),(1148,13960339531),(1149,2629943),(1150,986406526632845459),(1151,3088727),(1152,26296202859679909463449626),(1153,7896026205551691227270),(1154,139103053766856),(1155,3416445),(1156,102815075917963),(1157,213310893555784),(1158,720663362091032723),(1159,3449203),(1160,1859767),(1161,842269349062525062),(1162,842267148361449518),(1163,102815008776326),(1164,102815008735371),(1165,3416411),(1166,118211460325577),(1167,1896072624640409638),(1168,990912328639307915),(1169,127005875364010),(1170,8486484121853924925523),(1171,8929260079443331440723),(1172,68722698223645),(1173,1035930179346415677),(1174,1612350795918393382),(1175,3911061066183835009030),(1176,8633787858466026315806),(1177,128650578813027),(1178,206715166064665),(1179,119857236664347),(1180,102816149790859),(1181,1085497268004847784),(1182,596747853951963501626255376520),(1183,3481969),(1184,138553096110173),(1185,8892371093803075444872),(1186,9298240006266692165771),(1187,131955691233424),(1188,15906234541),(1189,76171219020309195453202601),(1190,3383659),(1191,37783175123059703584325706),(1192,139104060145781),(1193,118211460325511),(1194,1761337),(1195,127007553347719),(1196,1053962173465280650),(1197,6494024117452704669832),(1198,833263249520951440),(1199,12685009069),(1200,8486484158686758821927),(1201,1634875391997739068),(1202,1139539913509396685),(1203,720663362091008147),(1204,65289669010057027776749704),(1205,9664061471),(1206,1711436585663037499),(1207,102816753819802),(1208,102816082665617),(1209,11812519982),(1210,96763935907879),(1212,1139539913509298381),(1213,1139531116342493384),(1214,932356185352691847),(1215,8633918497494601515146),(1216,87421443293329),(1217,102815075917981),(1218,1918659564040838266886),(1219,32340684347767820887670790),(1220,11409866798),(1221,3416435),(1222,10604380207),(1223,100615985488010),(1224,1396146123604959254),(1225,114363102060679),(1226,1666400589322010674),(1227,93465401024551),(1228,986375739971551366),(1229,17594266632214),(1230,102815746965565),(1231,1053944579265749130),(1232,8633923006042299809964),(1233,129207784136843),(1234,68727262249052),(1235,11437373169657520209951),(1236,32438948806682),(1237,129205167063215),(1238,129205166981166),(1239,10671570977),(1240,1139514622124327080),(1241,113813010128967),(1242,1950088878576943126),(1243,1053958323832209555),(1244,1612350795918622790),(1245,129206576603275),(1246,1139543762806472877),(1247,7674566194725924208775),(1248,1612345298024710151),(1249,12765561280205473407007),(1250,100616052662425),(1251,207261968826400),(1252,72543187047768551517716615),(1253,62126098341920),(1254,851278747542053002),(1255,522465939313393689),(1256,563012083009585200),(1257,522465391034163225),(1258,120410483581133),(1259,10738720795),(1260,9335137995265026924744),(1261,9298244509318241714383),(1262,9335151511563212128460),(1263,224858516987944),(1264,1139531116610805917),(1265,118208238706823),(1266,32438814507037),(1267,186368428949510),(1268,936836693155217457),(1269,120960976576539),(1270,26901809598238475948212230),(1272,1032479775976032704315389599826),(1273,579425459663930110651060027592),(1274,8892366589103936454790),(1275,916151800327122249307646722098),(1276,9298240006267967471818),(1277,100616052662407),(1278,76171182131347190535807180),(1279,68723436552224),(1280,12765709898993713274909),(1281,1062978719844114637),(1282,139103053611165),(1283,87971601760283),(1284,37480832969660159670714408),(1285,14020088509202183315548),(1286,32989308600346),(1287,1085497266797142217),(1288,132506990485680),(1289,1504253408134668358),(1290,130305953980587),(1291,111230030877649032968880176),(1292,7674768884197953249416),(1293,1630361895557636173),(1294,76473192009122789901680778),(1296,986391685037965469),(1297,599234010305928438636254216331),(1298,8929066404872709161106),(1299,1139543212648243401),(1300,8965964399368870273158),(1301,1058449279075721355),(1302,8486466158036507517062),(1303,1845914700889494800027447644577810),(1304,130306826453197),(1305,13577366650333038239821),(1306,9298244509318174605513),(1307,130304208887976),(1308,599233709292125307270466224332),(1309,205062408601640),(1310,121510733349021),(1311,87421711761553),(1312,7674696811761380884625),(1313,7933036814229268979851),(1314,1085496717980852429),(1315,1441220604195176480),(1316,1139543762806735053),(1317,1441220604195110944),(1318,63779392733266),(1319,10671538209),(1320,65288746528717261354746001),(1321,797232803033186448),(1322,7674534665130150518817),(1323,1747430194484248616),(1324,120410416431258),(1325,1094478076094898315),(1326,6494033124652764766344),(1327,66800641758581733673123996),(1328,114363101438023),(1329,623994928667413969166757707983),(1330,129207314809039),(1331,1058466323519676623),(1332,8929215044004330725581),(1333,13208386729564038815814),(1334,569517707961641409315949715604),(1335,986399382491603098),(1336,1139543212648243414),(1337,9335115471769533120691),(1338,64383048328715367900954771),(1339,121510666248348),(1340,224857711607857),(1341,1612345298024587305),(1342,129207314800721),(1343,93696068076206599713513494),(1344,1612398074985767010),(1345,129206509478033),(1346,132505044304017),(1347,14564376781),(1348,932353985255563403),(1349,1666430276136091730),(1350,127007486197895),(1351,13355924648406880313355),(1352,130306356682952),(1353,9335137995264959815880),(1354,76473487400244890865991861),(1355,12618090910408166268950),(1356,8929066404873044705419),(1357,138554573144173),(1358,824246703410618515),(1359,10604478497),(1360,1139544312226742453),(1361,1085466478122492072),(1362,9335133493862006169661),(1363,206720400785512),(1364,118208171556999),(1365,6936818045462168944774),(1366,1058448728716075162),(1367,94018647244934),(1369,927841589400092719),(1370,175930249486368),(1371,213308745850927),(1372,4611951757196500664346),(1373,1824007878944710662),(1374,222104838873135),(1375,102816485294234),(1376,1139531114798727325),(1377,927841588460568607),(1378,132502896590993),(1379,1085495618804785327),(1380,981904030141407378),(1381,1035927981598785670),(1382,4888602985113667842125120987603083),(1383,1058466873409659027),(1384,132502896558225),(1385,73753441168072177142382770),(1386,71032730812578761746538634),(1387,8117414157133615882380),(1388,1049465169229701254),(1389,1139543210836074669),(1390,544755278406032920444406988938),(1391,76473081472792229632860314),(1392,11745443879),(1393,1139531116342476954),(1394,1085497268004839597),(1395,13356577678601401155658),(1396,1135011021960085660),(1397,98416425255046),(1398,70730646787499311108415622),(1399,14020088509751536091181),(1400,1080994218401956011),(1401,8633913996643820191879),(1402,13208386729564038815782),(1403,65288783381671362860073107),(1404,114912857038895),(1405,8892267485169968095368),(1406,968361891486474387),(1407,1666447868322136114),(1408,1693479911514054712),(1409,626471413208817966489548325008),(1410,129204025663563),(1411,1080985420496978064),(1412,63779392602162),(1413,26391433527334),(1414,11437499272096421175334),(1415,9664323631),(1416,1693422187086413880),(1417,1139531115805253786),(1418,1139531115805270173),(1419,963870386017198219),(1420,1089992620221554834),(1421,126456051392551),(1422,11585118260682304167978),(1423,1049465171377447046),(1424,896316393150300294),(1425,13651113095330943262770),(1426,129207784546474),(1427,10603847727),(1428,12617969311018801094687),(1429,10470006845),(1430,16912711741),(1431,8855274911783164182555),(1432,1085496717980573866),(1433,68723436568618),(1434,851283145722814619),(1435,846779545692659851),(1436,100617059385479),(1437,1139543762470928564),(1438,102815008759955),(1439,102816082665626),(1440,986399381686542483),(1441,102816753819818),(1442,76473487157030168680571050),(1443,995415378779332754),(1444,837765749569536138),(1445,1139543212312354989),(1446,1139543212648366256),(1447,824256598410469415),(1448,1053944578930204827),(1449,9335137990317962666160),(1450,8929278042715557077101),(1451,8486321992267675230262),(1452,1053939631262097546),(1453,1139513522210095274),(1454,96768768680071),(1455,127005338452103),(1456,91819959640199),(1457,1058448728514551943),(1458,127005405601927),(1459,96768768532615),(1460,1139540462124204220),(1461,1085496717980590253),(1462,1657386792527913008),(1463,1657386792527913007),(1464,132503232192657),(1465,65289410570967669760229521),(1466,1139544862318485692),(1467,131957099831405),(1468,132505379938449),(1469,990912328639144093),(1470,1139544860908757149),(1471,13355929156955920621615),(1472,55617266144289887205113992),(1473,9335151509361906786461),(1474,131957033410728),(1475,7305734908138730094727),(1476,10201276503),(1477,14362542169),(1478,96768768655403),(1479,129204428857483),(1480,15637799081),(1481,1053962173465305226),(1482,1135022565288525917),(1483,918845935957803149),(1484,7969822190145161461783),(1485,65288783476248604570755208),(1486,87421443252359),(1487,129207314800794),(1488,130305752514731),(1489,76171219020333934464827560),(1490,824257699667894444),(1491,8633913992795529773191),(1492,108202698242195238399959087),(1493,1085497264850731183),(1494,70730646931632093517660294),(1495,70730646913613844503167147),(1496,1135033558256984169),(1497,1499222),(1498,114363102445643),(1499,129207314800841),(1500,72544220132995625224077456),(1501,6937183316945289473972841579470870),(1502,1053968764226060393),(1503,6789226075725204021383),(1504,1058472370632253579),(1505,12618554848791562485782),(1506,12618662937388286410774),(1507,13355924648408021327914),(1508,8892389113699277291697),(1509,132503701938349),(1510,12618662937388286926936),(1511,1139543211641249949),(1512,1062978719843836079),(1513,842273747646120104),(1514,1035914782559297553),(1515,7859263338288086687922),(1516,1693417239149862968),(1517,114363102191751),(1518,990912328102273181),(1519,8080516178031825715357),(1520,62129319903288),(1521,100617126535303),(1522,76473487395749536770457777),(1523,132503433502889),(1524,120410617364555),(1525,114363102224523),(1526,11437499272096421175318),(1527,1139513522210095258),(1528,8486430115490425069607),(1529,981870484633411611),(1530,1035945575932575883),(1531,119860592730187),(1532,1085487920612253835),(1533,96768767647783),(1534,711654509138894875),(1535,1053929183887835183),(1536,1089957980906864687),(1537,1085495067438088337),(1538,11437373169657520111647),(1539,13557612622),(1540,129205167055017),(1541,1058448729051619463),(1542,13824811039),(1543,13825605679),(1544,1441214007192444960),(1545,87421510426759),(1546,11437247068317056942099),(1547,118207768879242),(1548,15828396406213748391958),(1549,72543223806133317556904076),(1550,1035914785915191329),(1551,747805852612901954708832616486),(1552,1058470171944280203),(1553,846779546430816403),(1554,224853953536044),(1555,968376734893449351),(1556,931042135330205494972193898544),(1557,139100906021032),(1558,792729753027231882),(1559,1914089222441812010),(1560,3099395317541129084972),(1561,2332732142737570950374980342571035),(1562,132503232192687),(1563,94016633266226),(1564,1441248099434954784),(1565,413),(1566,321),(1567,4026990624),(1568,68723436617760),(1569,8634058125025498710151),(1570,70730646931628243549544618),(1571,32989308665882),(1572,127005405601961),(1573,96768768688167),(1574,170435509936178),(1575,2176963526717933445159),(1576,9335137998015349260457),(1577,11878719520),(1578,100615985512583),(1579,4026925088),(1580,11878760480),(1581,162181455118376),(1582,3691380768),(1583,416),(1584,432),(1585,10671595673),(1586,3758489632),(1587,11878727712),(1588,1139543212648267893),(1589,175925887426592),(1590,238048294395936),(1591,4026982432),(1592,563012079788089376),(1593,1396146124410445865),(1594,222654258995218),(1595,1139544311153205436),(1596,1139543212648169648),(1597,100615985504289),(1598,8670987648569691422859),(1599,139104060121269),(1600,111829881547431942942285874),(1601,1139543212715114672),(1602,824242854582894726),(1603,100615985537177),(1604,234214121812516882),(1605,65288746582760457151651976),(1606,65289705903524282327285908),(1607,100066027577372),(1608,13651153627726515724338),(1609,1441182120482701329),(1610,9298001285247925452954),(1611,13825605663),(1612,401447),(1613,175924612169745),(1614,108202661326189092844003375),(1615,65288746528713412862705809),(1616,1747427995192492072),(1617,1080950781652107311),(1618,100617059377297),(1619,14462706763836066160646),(1620,100065222270992),(1621,11806735941475158581280),(1622,1080977170870698031),(1623,1062978719373934731),(1624,1135039057962598461),(1625,2515296122368783587787465577086982),(1626,981863889644150815),(1627,225330477396380492665574211590),(1628,7674768860558251925640),(1629,846779545893945483),(1630,102814874558598),(1631,76472675437228434505547921),(1632,96723363809133159824875552),(1633,6936818045460759527558),(1634,134702188298408),(1635,626470505813215743348665622668),(1636,76472675473257231524511897),(1637,1085481323140030609),(1638,16912392307),(1639,7674566196924947456136),(1640,113261912113209),(1641,626446022704158281875865084041),(1642,1139540462795194525),(1643,109411734719758510718410799),(1644,9298244509318241558704),(1645,98967926169768),(1646,128105185681579),(1647,108203104088588605979025455),(1648,1035914782559559727),(1649,76473450479738993033724076),(1650,1058470170803527819),(1651,1135040161635336252),(1652,1103514962096447634),(1653,716158662213771398),(1654,48384350666774),(1655,13577366650333239762992),(1656,842273747645841542),(1657,8965964399368870363290),(1658,1360149213027319846),(1659,8671005662968670707846),(1660,932356187030601873),(1661,55616380669045303061651592),(1662,71031291808897980798419078),(1663,1139531116342124698),(1664,76471457997153916479946886),(1665,824246153520562329),(1666,76473487400253688703828142),(1667,1085468127255675049),(1668,76473450479738993235148974),(1669,1080965627274166416),(1670,1058472920723611783),(1671,842274847224881318),(1672,5132048865247069985325532231336082),(1673,76171219020333936612597960),(1674,72846488553454369890590864),(1675,842273747041992855),(1676,8117553796213143863435),(1677,1396172513025081391),(1678,1396179110094872614),(1680,62871669612204502599942280),(1681,842260551895761030),(1682,8486344547104015343750),(1683,8634058125027982229642),(1684,76473450479738995181469900),(1685,1053955568677117978),(1686,10201727009),(1687,65289927079803932852248712),(1688,1139543212648112304),(1689,1747572581306990609),(1690,1441214007192518703),(1691,1441251946517626912),(1692,8486322008206566809616),(1693,132502896582791),(1694,8855473083357954695207),(1695,9335137998015282348220),(1696,1058472918307430539),(1697,8117553784115227156620),(1698,4239479217460481894408915371786376),(1699,381),(1700,68726725247035),(1701,563012082002886715),(1702,481917599077490714),(1703,968387183005720710),(1704,65289927305010855409795206),(1705,1058466323519627465),(1706,70730241049204429214081162),(1707,8671005645374336917638),(1708,517964540790104090),(1709,215419400557778545337688121373),(1710,12765664862997775466522),(1711,1139544860908789941),(1712,71636529590043332133920904),(1713,10469482555),(1714,133048088453219),(1715,7674777890847049482379),(1716,9003105611336935686322),(1717,76473450488742895968469198),(1718,1035927981263085614),(1719,856757873700759480692294336543),(1720,12765664863547799822362),(1721,12618090910408099020822),(1722,1441254145809383456),(1723,9335137998013873062076),(1724,8634058125027982229639),(1725,8707921672962785812686),(1726,11437787517865735675935),(1727,62129386946608),(1728,8707921672962785788105),(1729,391843406298734618),(1730,1932092074401251350),(1731,68727262249020),(1732,62126165450784),(1733,87421443170337),(1734,72845344589573134576918664),(1735,5903665253400881897533),(1736,66496823744058005826723980),(1737,131953543487662),(1738,58830449360938),(1739,563013732679901244),(1740,34458555084417158242156576),(1741,11806974655902626807840),(1742,9335137998015013806255),(1743,335),(1744,63777580441625),(1745,12684025888),(1746,57181517660198),(1747,486447589735653418),(1748,68723235094557),(1749,463901001410535466),(1750,12765628834200420999194),(1751,12175256457150223441930),(1752,7018293144695921571928420030791706),(1753,1837530776011939919),(1754,6899902034917492736139),(1755,1053969871657287846),(1756,69823804952427337207898278),(1757,463919145969901590),(1758,343),(1759,842273747042099354),(1760,68722698215453),(1761,33853944816850376856010792),(1762,170436516528150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c1c68c991169 0x1441a7835306aa 0x346c3ef44198832 0x1441a98acb054e) (w 0x1fac31d88270006 0xa2c23049778c7e 0x2db42f484ed09de 0x20ac5bb884f17c2)) (q (w 0xe6c20d842d0eb6 0x10642208977082e 0x18f440787eb0cae 0x318436886eb0d4e) (w 0x209c31f8c3b0e96 0x26fc3d4441b8c76 0x1be436f818d115a 0x105c3e88433085a))) (q (q (w 0x4640278133197a 0x1fac44e868f0836 0xa8c31e880f0c7e 0x20ac3108b008547) (w 0x10bc2188a930cd6 0x20bc4bb84170736 0x1a9c3f5841b0832 0x1d8c63086d10dd6)) (q (w 0x106631d863f1876 0x188444f82a715a5 0x213c5f086510992 0x10b4218868d1056) (w 0x142c20b84770736 0x1d8c20c8119009e 0x1a9c44e8c3b0e42 0x18fc3f583eb1036)))) (q (q (q (w 0x18ec413863d101e 0x1f4454f8d828833 0x1fac08c8149027e 0x18fc20c863d101e) (w 0xd3431c85188837 0x23da309c6150c26 0x2ba231cc2570cd2 0x20aa151c82f0546)) (q (w 0xe3413a828116a6 0x70c45a88f50dc6 0x6dc15188c90fbe 0x1a9c3f5863b104e) (w 0x146415f82a70c7e 0xd5420c841b0c3a 0x2a6c36942a38682 0x9bc49d87df1056))) (q (q (w 0xa8c0d8824f06ee 0x18ec41383410c72 0x1464153863f0fd6 0xa8e20d84190c3a) (w 0x230449d8a9b0dfd 0x6c41038247049a 0x318230ec8290c76 0x106c1a74639936a)) (q (w 0x18561f586150c3a 0x185630a841b0699 0x194427684ef1861 0x16f4336862110ee) (w 0x1d8c3a885a91536 0x20ac4278c3b0f02 0x924123824d1276 0x1fac11b81b1040e))))) (q (q (q (q (w 0x209c31e880f0c7e 0x2a6a30ec8290c76 0x213c5b6865112a2 0x19a631d88271056) (w 0x2b943ef82111b55 0x1fac13a82530cd2 0x1d8c3a5863f0d4e 0x20a431d88271876)) (q (w 0x56c0d2805e8cd3 0x62c3d480470866 0x324067825b0312 0x301417e85b90fa2) (w 0x1f7c10881c30b52 0x1b443a8866904de 0x18743f58c610f02 0x209c3fc86a707d6))) (q (q (w 0x18f440788290c76 0xec39840478c7e 0x2c2c50683af04fa 0x8440e1810b125a) (w 0x9bc49d87df1056 0x137c1aa824f04ae 0x1fe430e877f008e 0x1fac1f582370362)) (q (w 0x209c31e880f0c7e 0x3252023c8290c76 0xa8c1ba83770836 0x11e0da80470c2a) (w 0x20a449d8a9b11a5 0x1dc202fc827105e 0x190c3b380b5172a 0x20b41a982a700be)))) (q (q (q (w 0xe3a02fc82f06aa 0x339c3718149153e 0x2d632186a71876 0x20ac54d89630e39) (w 0x154c417893b0c46 0x2d40adc829104e 0x6c41ba837700be 0xd54023882d07d6)) (q (w 0x96e1248257049e 0x159c151cc4b0fbd 0x1dfc6ca84df0422 0x154c49d882b109e) (w 0x3134136441b904e 0x318408586d10fbe 0x190c3f586158566 0x96c3fc841b0da7))) (q (q (w 0xd5412782570492 0x20b41f588290362 0x1854414425b808e 0x22ec3fc87eb105a) (w 0x11c0da825b0c86 0x16a42dc8b3a8dbf 0x6e413687df0422 0x1e043688751161a)) (q (w 0xd7441786a718c2 0x6d445d87f90dbe 0x96c414882d07d6 0x1b7e02386430fd6) (w 0x2ddc2fd857f154d 0x1e043b187510b52 0x1bfe10388291876 0x6b4460882f0c46)))))) (q (q (q (q (q (w 0x6d432186df049a 0x96c023882d07d6 0x2a6c311876a8dbf 0x20ac460882f02b6) (w 0x6c40da893b035a 0x1cf442b824d04b6 0x81c2d5894d0e96 0xfac36f88270aa6)) (q (w 0x56e4148047105a 0x154c6ca82110d51 0x20b436f815b104e 0x1cf6023882907d6) (w 0x16e43118b3b105d 0x21fc4c585a50c1a 0x1fe41a582a718be 0x209c2a9815b0e7a))) (q (q (w 0x20b41f581b50dbe 0x56e12d8829008e 0x154c306898b18bd 0xd2c32182a7104e) (w 0x1f7a36fc82d1176 0x84454d873d8522 0x21fc4148d950b4a 0x13244ca476798be)) (q (w 0xacc3b5c765113e 0x190c40787eb0d4e 0x1d9c2a988270c82 0x1fe41f58c5f1316) (w 0x19b441786230dbe 0x91c4168253035a 0x20a4023825b02b6 0x188c3064047836a)))) (q (q (q (w 0x317c417898b02b7 0x6d41a582a71676 0x73445b425b8c06 0x28c15982ad038a) (w 0x188c01f8a4d0c1a 0x1b8c4c586bf105e 0x317c3c08b0b0cda 0x8dc0da81ad1876)) (q (w 0x96c3fc82111b2a 0x180c1278253048e 0x301a36fc82904ea 0x15ac64e87678746) (w 0x203c3c081c310e2 0x18fc31e88270fd6 0x11c36f882d0c76 0x18fc6b288268dbf))) (q (q (w 0x1dac41748d38c86 0x6b4407866d0d4e 0x209c3fc86410566 0x6d430185531176) (w 0x317c4c588d30fd6 0xa9c35382f88ed7 0x209c3fc81c30696 0x1dac416863b0cd2)) (q (w 0x94c1278c610da2 0x1b7c46987eb048e 0x1eea36fc8290fbe 0x6340ce88ad1306) (w 0x19a43f587f918ba 0xa3c3cb82750c7e 0x96a334c24f0dbe 0x91c0da88bb11a6))))) (q (q (q (q (w 0x20b4414824f04a6 0xd746cb48f78cd2 0x6b4336882f0c46 0x23dc3fc894d905a) (w 0x1b7c148882b0cd2 0x20a40da824f04a6 0x1b7e5bf87de8cd3 0x2304336826d0b72)) (q (w 0x18343108623105e 0x26a247bc98b10fe 0x31cc4c285a90086 0x18543ef83570422) (w 0x8dc2dc824d04e2 0x6e462f887f0cd2 0x318436882b3116a 0x30dc41746159052))) (q (q (w 0x18540d6866d0ed6 0x209c320880f01aa 0x6e400988f70aa6 0xbc415988b51b8a) (w 0x31843688c5f036a 0x6b630188290cd2 0x159c4de85811055 0x23dc31181b9105e)) (q (w 0x21c462f898b0c1a 0x169a30ac6030f02 0x24ec33c85b9042a 0x16042c4882b0cfe) (w 0x6c44398567075e 0x21c462f887f046e 0x25b23b5c8270f02 0x20bc2dc88f78c46)))) (q (q (q (w 0x180c0d889bd1276 0x16e413886de92a3 0x6e44a8882b129a 0x185415682b70ed6) (w 0x190c469880f104e 0x6d40d687eb0c8a 0x317c43f8c3b0ede 0x6b630188290cd2)) (q (w 0xcf230ac6d31051 0x1f7c108810b1866 0x21c42b381b904da 0x317c3c0884f11be) (w 0x24ec20d85531056 0x8dc0d88615104e 0x95c1aa86691052 0x2dba0d6c1ad0492))) (q (q (w 0xddc49d882b1536 0x209c33481b104ae 0x20ac4de882e867b 0x16e43068b6f0c46) (w 0xcf41a5825b054e 0x317c3c0898b127e 0x180c0d687f90fbe 0x9bc41488270aa6)) (q (w 0x2d402f425b8cd2 0x2d141aa825706ea 0x6d412d86431176 0x1fe430186690362) (w 0x145440d405f835a 0x168452684770902 0x188c3b8865f0a42 0x2ca205acc5f120e))))))) (q (q (q (q (q (q (w 0x32f43e8800b13da 0xa9c15a834d0266 0x27c44ca89410a46 0x206c24083f107f2) (w 0x96e4c5882f0c46 0xb2c1a6813f1655 0x1bfc05a825b1682 0x1904321880f0fd6)) (q (w 0x20bc3118c5f1052 0x227438a86031676 0x154c54d85a6816b 0x21fc05a88271276) (w 0x9241268b3b18be 0x6b43fc805f040e 0x20a40d881b50c06 0x2c2a02fc669008e))) (q (q (w 0x2d63ef81c30502 0x6fc18c84cd1259 0x1b443938b1d035e 0x10744388be111be) (w 0x1a9c62f8c61110a 0x8743fc861d0f02 0x1fac11b8207016a 0x209c31e880f0c7e)) (q (w 0x20b431d884f1052 0x114440240b580be 0x21c422c8ba9125a 0x1f7c0e18781110a) (w 0x19a402380b504de 0x18f4407863f0fd6 0x18ec4278829104e 0x24b205ac05f105a)))) (q (q (q (w 0x1e044388ba90ece 0x21e20d6c7df0386 0x9bc46086210d4e 0x213c05a882f035a) (w 0x18fc3f58669008e 0x18ec413863d101e 0x15a205ac05f105a 0x6b60e18ba90ece)) (q (w 0x96e1a582a71169 0x26c06e803f0cf1 0xbf417c85a90cfe 0x1fe435382111172) (w 0x1b440d6858904b6 0x31843b7887f10e2 0x70c61d8c5f0f02 0x934417826f0fbe))) (q (q (w 0x24ec2ed85b904ae 0x1fac40780b51056 0x18ec31f863d104e 0x8dc0d8805f105a) (w 0x11e33480471052 0x17e0d885db1275 0x15f205ac2b31351 0x23ec52341ad877a)) (q (w 0x128c244425b97da 0x19fa19ec4db09ba 0x5ec092833b06ae 0x227c0908ca0877b) (w 0x13f439883bd1336 0x8ac2db43bd98c2 0x9046e1441b881e 0x1bc03a83bc88a3))))) (q (q (q (q (w 0xe441c983590626 0xe3a2b4cc3b0dc6 0x79c0f582f90666 0x241443d87748667) (w 0x31f22c4c46702c6 0x10b450c45a18816 0x52c4db8754885b 0x69c5b94615800e)) (q (w 0x31e40ff88c48c3b 0x1b4e1bc8cd48cd3 0x59a36fc0eb1909 0x8b459b46ff826e) (w 0x21604380848ecf 0x31e4236854901fd 0x2a8c136476b8b9e 0x1f42136c2bb1a0e))) (q (q (w 0x209a0cbc7a9032e 0xeac6b948799266 0x22ee2198b969173 0x2306046824b0461) (w 0x207e4118b23103d 0x17aa469c27f1251 0x207a2f5c82b1536 0xe4240fc60f0902)) (q (w 0x10242da48fb9962 0x63404488ac8b6b 0x24ee4cd87d09267 0x223444c817d0fad) (w 0x33c26d493f8dd6 0x23e647c850a929b 0x3e44c78d411781 0x258e0018a2c92a3)))) (q (q (q (w 0x28b24b6c5f50549 0x115a4bbc04d1246 0x78422a48819102 0x19c3c387cc83c3) (w 0x26d629b8a688f0f 0x2d124dbc2951891 0x177e57885df036a 0xc2a4dfc14918a9)) (q (w 0x27b607581d5064a 0x23c04680290351 0x27be056818a8353 0x28824f8ccff153d) (w 0x8945984a1986f2 0x14de29b8a48943f 0x346210fc21f1179 0x1c6aa48bd9242))) (q (q (w 0x174e4b285d29243 0x17723c3c1730f0d 0x51439445dd8bbe 0xc61ce80308bbf) (w 0x2032394c0e91aa1 0xe74238480d8986 0x28860038a2288e3 0x206a511c1a71599)) (q (w 0x69c663411f823e 0x25de0018976945b 0x11c2018c46f0061 0x4f45114471873e) (w 0x29a61dc83a09447 0x187a12bc2570bc1 0x3c36345e18c26 0x30144d383650076)))))) (q (q (q (q (q (w 0x2234368838f0df2 0x2a4422946138dd6 0xd84577461f9092 0x2a4664887ce86c3) (w 0x315c551c27f0f2d 0x21e46d24ab19a5a 0x249a566c827105a 0x207e584898b103e)) (q (w 0x35ec2fe8cdd0bf1 0x5aa2e8cb250ba2 0xde451443818702 0x200c09487f49453) (w 0x4a46d647cb8f96 0x20a454d8da695a7 0x1b1a574c81b100a 0x5b454f42d185a2))) (q (q (w 0xa2c4574aef831a 0x20ac4278aa6915f 0x2c0618b87e4954f 0x1f4a591c3170fe1) (w 0x17446944b2597b2 0x2cc618b8a468ba3 0x34ba59bc0e319f5 0x38c05b4b4590c6)) (q (w 0x1ecc1b6880096e7 0x18c45be47c58f8a 0x2dde1d584d69003 0x2c6628d8b190a3d) (w 0x28de2d88a370b6d 0xacc28588dd067d 0x2e842fd48dd8902 0x36e25bec9ab04de)))) (q (q (q (w 0x17d42a785af04d2 0x1154563845716fa 0x2df62258bc88a9f 0x1f4a3e1c7c31085) (w 0x1e5a5cac7ed01b6 0x8620cec7bb033a 0xcec19c80410472 0x2ea614981b6972f)) (q (w 0x9643384bc9851e 0x14be214852e980f 0x115237fc0bd0dfd 0x190440745738ae6) (w 0x1e2603487889863 0x26e227fc4ff0fdd 0x31261d58c338aa6 0xb9e08a82e7021d))) (q (q (w 0x1fdc08e8bfd0f65 0xd6c3da411d97e6 0x266c06d8ac28f67 0x2b0e1088a0c8fef) (w 0x2c8a5f9c29518a1 0x20ca5fec38f1822 0x20fc41088391902 0xa042f64c4b902a)) (q (w 0x94404582a0989b 0xba61748d5e84a3 0x136260ac0d51829 0x314638788f514fe) (w 0x7c60f881e90acd 0x22da63bc53d18ed 0x42c58586e305e6 0xbce1ae82111876))))) (q (q (q (q (w 0x31f63d4819b0f75 0x32163fe85530ff5 0x22525abcb570fdd 0x354c1d04c958422) (w 0x1f8c2db4a6794ce 0x229406f8aae9943 0x2abe4c08187158a 0x32c663c86690539)) (q (w 0x280e2e78a031a51 0x309443a84cd05f9 0x21c42b385570e5e 0x133663086d10f02) (w 0x30963ce81990fad 0x65a663c4811add 0x2a0266ac18d13f6 0x4a42854a818afe))) (q (q (w 0x6446324cdd8902 0xc34687896f027e 0x20a24b7c27104ea 0x115c1f588270efa) (w 0x81c15d830b0042 0x764605864304e6 0xd1c010830a9a1f 0x9cc31f8b1908ae)) (q (w 0x16ec41b4d1983b2 0x163268dc5a90efa 0x2db40cc8b55156a 0x20c43cd87d5107a) (w 0x2f941d084a11a36 0xc2c01283410772 0x2d563218275040e 0x1eac60e832118c9)))) (q (q (q (w 0x11642f78bbd0efa 0x1d445aa80eb1326 0x1e04375874b0ec6 0x7f44158c611876) (w 0x343c0db81e5052a 0x9d4139821d040e 0x18fc605864304e2 0xfac1ff882d03b2)) (q (w 0x7644df896f1a32 0xfea3d5c80f0c7e 0x1c0621082430e02 0x154c0e683690f79) (w 0xfc0f487010b4e 0x1d4463086c11616 0x20a0f4c2d70f02 0x36bc1fd87990846))) (q (q (w 0x261c38181f103de 0xa9c30884850d0a 0x81c2d182130696 0x262c3c0887103d2) (w 0xd5463282d718be 0x20e0c88c0118ae 0x261c1a584851515 0x154c3be81f1040e)) (q (w 0x317c4c5878110e2 0x319416b8bd503d3 0x1e620f7cc5706aa 0x1f3460081ef03d2) (w 0x315c1aa8c6505ae 0x5243e681910106 0x3002041c4fb027e 0x8dc3e681cd03d2)))))))) (q (q (q (q (q (q (q (w 0xd541a782070462 0xbc46328c5705ae 0x22b463086c10fbe 0x20c58c8c5507d6) (w 0x227434c800b05e2 0x18fc3d587df0c86 0x1eac3ef8aa30882 0x1eac3ef89bf17fe)) (q (w 0x7364b587de8107 0x24a43ed85891771 0x7343c587af04fe 0x644686855b0ba6) (w 0x102c58c8453027e 0x18fc3d587df0106 0x21ec3374083937e 0x298c30f8345120a))) (q (q (w 0x156c23585b10b6e 0x34345328bb71632 0x25ea0f4c63f0816 0x7be482863f1a22) (w 0x7c6235846513b9 0x30ec3b18865104d 0xc340ec889a846f 0x3ac0148113004a)) (q (w 0x2a7c41582371716 0x1b2c25c84bf16f6 0x1bac4df81f10c42 0x222431f864318c2) (w 0x11a40f4846b120a 0x44c22581ee8227 0x1194234846b03d2 0x1f7c1038b388227)))) (q (q (q (w 0x20a443c8c4d0b4e 0x190c54d882d1056 0x7c6257810e83df 0x1d2c3a8811303dd) (w 0x11642358c3b0f02 0x2b9a089c63f03d2 0x7be415882910f2 0x81c3a88bdf0536)) (q (w 0xa43be80910f02 0xfac66a8829104e 0x7a4321813f1632 0x2a7c31f882d031a) (w 0x8de0418113137e 0x2d62211cb591181 0xc2c1a782bb1752 0x319462b830d06aa))) (q (q (w 0x244045827500b6 0x1154011801d0042 0x108c4ce877888cb 0x25c45d444858fbe) (w 0xaec4fb848504e2 0x190c62f898b054e 0x9c4149832e8973 0x8425c897f0616)) (q (w 0x69c22a8023003a 0x1d6a197c63f08ca 0x4fc58c832f0592 0x44c31f81e90c86) (w 0x344a197c2370106 0x1ef2232c6430592 0x7ba25cc83706da 0x1d8441687810ea2))))) (q (q (q (q (w 0xffc4ab863f03d2 0x20c08984530772 0x358225fc003000a 0x12141a18b3b17ca) (w 0xc744c343438bca 0x20e42a6877d063e 0x20fc3eb8833102a 0x1a345b88d60890b)) (q (w 0x9741a184848b13 0x2f921a1c89d0e2a 0x1f7c13982710682 0x34840c685890686) (w 0xc2c15d84bf13c2 0xee4011801d0042 0x18fc4df800b0746 0x114c1ff895703d2))) (q (q (w 0x140418113061a 0x114c1f584550006 0xc00280830226 0x12165f187de8687) (w 0x319437582751982 0x8dc197846518c2 0xc0f481130686 0xd946444237800a)) (q (w 0x1f5c40a87c101a6 0x1f7c08c8899127e 0x18c1258273069e 0x30fc13a83550352) (w 0xd0c4df8a9f18ca 0x8dc4da80030226 0x18fc0028c610dd6 0x2b0457886d280c7)))) (q (q (q (w 0x26d400281e900c6 0x6a2031c63f046e 0x278412c8a9f18ce 0x26fc03182c90d1a) (w 0xc32181130686 0x301a031c237000a 0x9d41aa808d14be 0x1bac0c68393071e)) (q (w 0x108c5608c611a42 0x18c0ec801b0a86 0xd0c0898237136a 0x26fc001800503d2) (w 0x1400180830c7e 0x18e1dc88608037 0x16b45a140838b32 0x105c50f8d15036e))) (q (q (w 0xe6c1dc8467089a 0x156c00d859b0006 0x20c32182010c7e 0x165a041c6430402) (w 0x249c308406380c6 0x20b2089c565106a 0x204a089c11310f2 0x44c408881714d6)) (q (w 0x9418583a3054e 0x21c44c5898d01ea 0x2e443ef878118be 0x2e4c2cd81f90406) (w 0xc321857f0c7e 0x1e82089c01b0106 0x6a63cf87951922 0x30040f4ca910fb5)))))) (q (q (q (q (q (w 0x317c4c581a900ce 0x27344f68ab0846f 0xb246bb859b06aa 0x1f7c001868b1962) (w 0x945c58bcc84b3 0x166c0fc820313da 0xa9c22a801b07be 0x227438a8259046e)) (q (w 0x156c00d8063143e 0x302c3ef863f0c86 0x302c3ef87cd0226 0x80c01242598226) (w 0x3d4164859b03f2 0x7e6321806304b2 0x1e4c3db88d31031 0x209449487b884b3))) (q (q (w 0x1f0c283432f9aba 0x6a413f832f1046 0x227462f87211316 0x1a2c2db83eb04b2) (w 0x63408c8133068e 0x156c00d89fb18aa 0x302c3ef863f0c86 0x273469f4259854e)) (q (w 0x1f3213fc0030d16 0x96413f8237846e 0x8c010830b054e 0x302c3ef81f90772) (w 0x156c00d80630226 0x18e041863f0c86 0x20e0c689fb1159 0x30a2089c4d11649)))) (q (q (q (w 0x6643cc87a10b02 0x20c63241138226 0x342a0fcc30d098a 0x7641398271043a) (w 0x20b20fcc1f90fbe 0x1bac632838d0226 0x30ec3b1874b18c2 0x9fe40f8c5e8227)) (q (w 0x20d44218cef1075 0x2094325872a8687 0x227438a827f0c46 0x20446198812889b) (w 0x2f940898343089a 0xa9c1a3834118aa 0x6cc3a588710616 0x30ec3c083a30042))) (q (q (w 0x8744ac8275054a 0x9cc605882b04e2 0x6c31f800303b2 0x114a089c1f90c86) (w 0xd5433783e11606 0x3154099818d0ef2 0x211c62642a593f6 0x10ec2dc84170687)) (q (w 0xf86001866f0cda 0xd541bc81911821 0x318437582a507c2 0x1e6a152cc3b0e96) (w 0x1f521f0c7991902 0x10ee3e987cf1902 0x10ec65a806707c1 0x114c22c888687c3))))) (q (q (q (q (w 0x1de419784b907d6 0x3154099818d0232 0x188415283e113f6 0x11143ef880f04fe) (w 0x262c625889d0e42 0x6c321811318be 0x9fe31f882d0c7e 0x6e41a582071615)) (q (w 0x844ac42a58616 0x310c185432f8006 0xc13f82a7065e 0x309213fc1f90036) (w 0x16cc4fd85b9189a 0x116462b8207031a 0x7540f083551616 0x156c18582a50372))) (q (q (w 0x1d2c22287df0c7e 0x20c62b41e19876 0x3572197c44506aa 0x16dc1a783eb0232) (w 0x115c00e820487c3 0x19c0f44205946e 0x8142d68b3b0352 0x317c4c587cd1802)) (q (w 0x285c1f08c008353 0x6a42d985b90f9a 0x11143ef81f900c6 0x1d2c44e87210542) (w 0xc1415d82a71876 0x156c089827f065e 0x6a600d863f0c86 0x7a641a8b6f107d)))) (q (q (q (w 0xf844088b6f1029 0x16cc2dc8a1703d2 0xcbc0d48c55068e 0x1c8422287df0ab6) (w 0x44c61d874b113a 0x9fc00d863f0c86 0x7a642587d28353 0x19c3c38bbb0f29)) (q (w 0x1f346518d7f03d2 0x3ac010845508b2 0x6a40f080c901ea 0x30ec38a874b04fe) (w 0x44c3ef8445113a 0x18fc321801b03f2 0x2e2c60c889c8227 0x18fc00d80c901d6))) (q (q (w 0xa9412c84168353 0xc341d1835508ae 0x219c3958c570fa2 0x206c4168af900ce) (w 0x118c0d480030f2e 0x44c041889d0e2a 0xa920f0c01b0c7e 0xc345848355054e)) (q (w 0x219c240864b18ae 0x1e5c40d882d15f2 0x18fc04181a903c2 0x8da0f0c80f0036) (w 0xc2c15382590c7e 0xa7420b81f30cd2 0x17e4129843112ba 0x6a40f084530bfe))))))) (q (q (q (q (q (q (w 0x18c00d80030fbe 0x2f4c18540638226 0x8740d4cc65061a 0x9c414a827504e6) (w 0xc4ac802103b2 0x18c60580830036 0x21643d440638226 0x33545c5882b104e)) (q (w 0x1f7c031846b0227 0x44e08987de83c3 0x33545c58c3b0ead 0x44e0f081130f52) (w 0x1c844168cc70fa1 0xe8c1f5889d0e2a 0x11ac229846b08aa 0x6c40d8063173a))) (q (q (w 0x786089863f101e 0x9454384bb14d1 0xa7c0f9802b14a2 0xa4075809104a2) (w 0x1d1c59585ca83d3 0x2dbc21382430d0e 0x2cec47d84b9110e 0x2c4211859f0b5a)) (q (w 0x1d2c3ef829f03ca 0x364c0d38b9d1876 0x114c62b82d706aa 0x1bac00182750726) (w 0x63400d863f18c2 0x18c01481e103d2 0x91c05841f38226 0x315c1aa845303e6)))) (q (q (q (w 0x6345ce801b04ea 0x18c0f081e9034e 0x22ec22940b18226 0x954125834e83e7) (w 0x53c058808d03e6 0x2e7400d81e9034e 0x44c031802903c2 0x20ac14088868163)) (q (w 0x2c422c8113904e 0x2c632187df03c2 0x9d44b88cd50351 0x25640108ca504e2) (w 0x764449801b0006 0xc2a00dc0630162 0x3ac66d8bd30646 0x329413889710036))) (q (q (w 0x18c05881d904e6 0x18e38a84d88037 0x2e02058c8670f2d 0x12dc042414f8646) (w 0x22c44480c5021e 0x21652e805b049e 0x13e20d4c63f0599 0x294401280c50772)) (q (w 0x2140db81d50056 0x19144fd8a9f029e 0x3ac0c680830052 0xae25a81f0804b) (w 0x2bca041c1a90615 0x9466a40858006 0x3ae5c589ce804b 0x53e05780ab07b5))))) (q (q (q (q (w 0x359a0d4c0031a49 0x16636a840300b2 0x16720eac1b30d11 0x264a0f0c3e70406) (w 0x19341e741e988d6 0x1f5a0f8c31d063e 0x62a0f9c7db110a 0x1d2c37a41318262)) (q (w 0x80e29d8bdc83f3 0x48c4cd809d0a15 0x26f2102c89d0e42 0x224211bccb115b6) (w 0x13c44a6424b884e 0x94e5a9877484a3 0x35da0efc51103bd 0x34c1d642559a62))) (q (q (w 0x1444ac42598906 0x1445c9427f88ae 0x9c214fc3c70cf6 0x31e2150c5ff0ae6) (w 0x15e42db42a584aa 0xcd444f42bb88ae 0xcf2166c99b187e 0xe6c4ec42d78e1a)) (q (w 0x146c1f58336860b 0xc8e67f853b08ee 0x1bb4157847f0c21 0x28243a087430cf2) (w 0x9040f685e70b9a 0x2c2c1e6803f0022 0x262c3c0887115ea 0x154c6ca842118be)))) (q (q (q (w 0xcbe1b18770855f 0x20b219ac6231b2d 0x367c21e43ad8c7a 0x19441c585ee878f) (w 0xf863d18c3e879f 0xce21b1c363188d 0x1b4427e8b0d17f6 0x18ec41643e78566)) (q (w 0x108e0c689e28807 0xacc586825f0671 0x2d44f58b08884f 0x13c43d344318566) (w 0x10ee26d84dd0902 0x10f63d480cf1789 0xce2222c6030c8d 0x1b44630444d8e62))) (q (q (w 0x1e3432c8a4c88cb 0xfcc3c087510b4a 0x1674100811688ff 0xe2c43a41e183c2) (w 0x1d2c2c5845d0bde 0x33c3d442019876 0x12ee5de8838896f 0x120425fc6231499)) (q (w 0x149c2e289a4898b 0x966091825889f3 0x7ac159830f172d 0xacc13286388a87) (w 0x18fc4164573816a 0xafe15f882c8af3 0x20b2160c2c11059 0x22c441645898c62)))))) (q (q (q (q (q (w 0x1576301855c8b17 0xb2a2cbc61b1059 0x180c24e42cb8c06 0x1666317882c893b) (w 0x125a247c48f1059 0x180c24d44978c06 0x127e301849e8937 0x20b22cdc6171059)) (q (w 0x180c36542c5858a 0x156e301855a8b47 0x28e22e2c60310f9 0x180c52445d38c06) (w 0x125624a882c8bcf 0x143a2ffc6031531 0xb1c416450f8c06 0x185e30189bc858f))) (q (q (w 0x18da30dc6031675 0x180c673461f8c06 0x18c63018a948c5f 0x14da31bc6031a09) (w 0x180c2ef45378c06 0x18e652d882c8bbf 0x20b231dccf31059 0x180c258463d8e66)) (q (w 0x18fe6b4882c8963 0x1f6220cc4191059 0x180c51046478c06 0x177630185dc8d13) (w 0x2b3234cc6031449 0x178441646cb8c06 0x1b4e3018b188bc3 0x20b2386ca291059)))) (q (q (q (w 0x31dc416472b9002 0x8de30182368e67 0xaea3a1c60319d1 0x180c21e42bb8c06) (w 0x180e550882c887b 0x142a22fc84f08bd 0x206c4148bf70f0a 0x1f723a3c1490232)) (q (w 0x314c13847578006 0x3dc0c4818d0eb7 0x23b23b0c6450fd6 0x1ed457a85290a4a) (w 0x169a292c609100e 0xa2c1438a1b1412 0x20743ca836d0aa6 0x149611f85250f72))) (q (q (w 0x16ac2d383ef1411 0xdb42a9828b050e 0x1ee440e88030f2a 0x23b43284529847e) (w 0x11f4303880707e2 0x14a43b486090a0e 0x1c8461d87630a4a 0x1e043a88871113a)) (q (w 0x2f5c0db4525847e 0x181c3a34529893a 0x14a427484eb0ca6 0x30fc29289810652) (w 0x81c10e834518ca 0x74432081191872 0xa9c61d87630dc6 0x1d5c35382f90556))))) (q (q (q (q (w 0x309c0c4818d0046 0x1dfc366800501ee 0x1d840dc8aa90292 0x20a41d686450fd6) (w 0x2524043896c8a4b 0x26ac56a8bd108aa 0x1d8401181d10a4a 0x2aa40a480030fc6)) (q (w 0x252a0e8c0f70312 0x244c1a745258362 0x2fdc0f742c7858e 0x169e0e889168a53) (w 0x169c36e81d10011 0x7444598db483a3 0x8ac56541d18b4e 0x1e8c63245a78006))) (q (q (w 0x1d1e159889e8c13 0x19c433785d90c65 0x1d5e6d387e68c67 0x1d863c08553185d) (w 0x1fea3abc7570fdd 0x5b23c3c7fd10e6 0x2bd20a9cad702a6 0x337c3f2416d8b02)) (q (w 0x33aa3c5c7fd0ff6 0xacc6a6479393c6 0x13a428783ac8f2b 0x1e7e6cd87de8a1f) (w 0x197a3d0c35518ad 0x14be31186910a5e 0xe323d3cdbd152d 0xb9419347ab987a)))) (q (q (q (w 0xa640ce8c5c85cb 0x176c508853b04ea 0x100c02f47b7920a 0x19c43e1c24f0f73) (w 0xe323dbc5db0f6e 0x1bac3ef8317084e 0xf9a1c6c4fd0da2 0x318430b8355049e)) (q (w 0x31841c683170f6e 0x1fe43db861706aa 0xe363db861706ee 0x1fe21f3c56d0b65) (w 0x29da3dbc89f0566 0x176c30b85c506fa 0xacc58447cd873a 0x1d643db87f90992))) (q (q (w 0x47c3fc44c9901e 0x2b145b28034823f 0x47c3ef8ae5155e 0xa642a4888b0a42) (w 0x6c45c1819d153e 0x18840c6838d0bb6 0xd61c687cd0992 0x186a08fc37d0c2d)) (q (w 0x17a1bbc1b506ee 0x93c1248b4d07ce 0x176c1bb80350c2e 0x17e4af87de806b) (w 0x9261488b0f0fbd 0x2014148ca0f0741 0x176c33685990492 0x176c338853f006a))))))))) (q (q (q (q (q (q (q (q (w 0x9260ce80350f72 0xd412482990f71 0xdde1278a408493 0xd601a87c30491) (w 0x44425a8d8b0e51 0x2de4074818d10c6 0xddc236846f18fa 0x176c0ce8a9f0a92)) (q (w 0xc9c127837d031a 0x92617881b1036a 0xd412486170759 0xeb44074035862e) (w 0xc5c63387b88493 0x185a08fc11f006a 0x35d2127c0351b46 0x271c32843778d4e))) (q (q (w 0x93c3dc43e7862e 0x9d401a8c56849f 0x314c2fe424f849e 0x19b425e8541086a) (w 0x47c12783550ce2 0xd62ed838d006a 0x47e17d81cb05f1 0x203c27580c90f4d)) (q (w 0x180c59b8b9b19f6 0xdec017818d18fe 0x20143c688288397 0x1204160863e849f) (w 0x173c332824f08ee 0x14ec40d85210396 0x28140178b45101e 0x14fc0cb818d115a)))) (q (q (q (w 0x113c4a1867a8397 0x1c00285cf082e 0x2d1429e8b790a76 0x93e502853f005e) (w 0xa641f18c7f036d 0x93c0bf85490bf2 0x2de4502818d1996 0x65c05e853d115a)) (q (w 0x16c04941cb8396 0x2bec0db424f8532 0x2de401781cb049e 0x6344568197140a) (w 0x43a0e5ca9f0a7a 0x28b40b280570d9e 0x22b40c68197005e 0x14f429f81cb0742))) (q (q (w 0x17cc1f44165953e 0xb9c5cd8c7f0202 0x72c14d81b71916 0x63454f802f049e) (w 0xbc0c681650122 0xe844568b79032e 0x59654f853d0a7e 0x16243fc82bf0c7d)) (q (w 0x1c8469581750252 0x6dc44e870b0e2a 0x2b2440780910536 0x5942758a2709ee) (w 0xe845bc802f049e 0x63445681971036 0x14ec29e81cb0a42 0x5963e88a9f0a7e))))) (q (q (q (q (w 0xbe20bac9670011 0x2d41c3820715c2 0x237c3bf86cd1156 0xb2a0e5c2b318be) (w 0xd340b582e1014e 0x93e2578496814f 0x27ba160c1450bfd 0x244d8838d8282)) (q (w 0x2afc0db43e38582 0x74c0ee83e287d3 0x1d6c3f543e38c86 0x31f21f1c64307c6) (w 0x624099891701ca 0xf8e1f1818d030e 0x15f42fb81ff1709 0x1f7a0ffc9570786))) (q (q (w 0x31b438b43e387c6 0x10ee4ac83a30876 0x1eb42788c510d91 0x1b9c48388570d22) (w 0x14841c786e30dca 0x634064843b0d6a 0x228c0c587a306aa 0x1fac0a08b3d13de)) (q (w 0x7740ff443b8582 0x157421d800916ca 0x178a0ffc6430582 0x2d7c59085770a9e) (w 0xb0632182291126 0x7fa1f0c35507c1 0x22720ffc80f0582 0x2cf400442c19b0a)))) (q (q (q (w 0x61c0c68c3f0f46 0x24e413781dd068a 0x61a137c35504e2 0x293c59e80e51a46) (w 0x1eac62b87a3031a 0x9be1aa826f04ea 0x1d9c1c68b5f0011 0xe34004443b8452)) (q (w 0xbfc3f5438d83ba 0x324153877f0d9a 0x89c48c81450692 0x221a4c1b9071a) (w 0x21d21c6cb3d01ca 0x33b41d1857d0afe 0x203c1c687a31716 0x9cc113843b0aba))) (q (q (w 0x63462e8db0871b 0x62c0c481190292 0xe32227cc5f1236 0x10ec407844f0192) (w 0x9bc1a4827104ea 0x190c0ffc3e303fe 0x351c267426f8fbe 0xe362dd87608693)) (q (w 0x19521f1cdbd09b1 0x1c7a21dc4d911fe 0x1362227c8530252 0x203c3bf87131716) (w 0x1b7c27284770192 0x125e24f857888db 0x12e025804f02d1 0x22a405784e5092d)))))) (q (q (q (q (q (w 0x11dc160446d88da 0x32440783a3092f 0x11b623684c989c6 0xb2a267c3a30581) (w 0x1a644bf8231036a 0x20ac45787968a7b 0x203c44e871509b2 0x3242478163115a)) (q (w 0x4044c9845908ee 0x11b4222846d015e 0xacc34c87f88a7f 0x1df42a982070c22) (w 0x243c3f58829104e 0x14fc444848f0efe 0xfac4c986d708ee 0x40401084570a26))) (q (q (w 0x2cba247c46d015e 0x14f44cd87c50ef2 0x2e440f981a70fbe 0x11ac5c289dd03c2) (w 0x69e1ef857f08b2 0x16a4218865b0671 0x20bc3fc82110566 0x317c27e887f0fd6)) (q (w 0x1f7c29e866b18c2 0x69c23a8ac70be2 0x69e20183df1052 0x7842358add0321) (w 0x12bc25a81a7031a 0x100c1ef849b0b46 0x144c286848f1b6e 0x264c22b888107d6)))) (q (q (q (w 0x7c00180fb0192 0x2bc08080210dae 0x272408040fb88da 0x12641cf839d08da) (w 0x2ae20c8c0af01f6 0x206c41787f90252 0x9cc13a8207115a 0x7345b1801f16ce)) (q (w 0x126425981910eea 0x2bc08080fb168e 0x846bc401f88da 0x64400f87d08323) (w 0x12641cf846d0202 0x17a200fc0af01f6 0x140a0c8c7531106 0x6443908c3b03f2))) (q (q (w 0x20ac427843b09de 0x195c40d86a7104e 0x167c25984a10192 0x12641cf84170806) (w 0x8422b83eb0006 0x7c0f4899308b2 0x203c07d8b47093e 0x11dc23680af0202)) (q (w 0x149c0938cb6803f 0x1364281850b09de 0x20bc44e87150e42 0x7c40780c91036) (w 0x11dc22b83eb0fa2 0x126425080210016 0x11b4057810101f6 0x9fc139401f89ca))))) (q (q (q (q (w 0x6340258a9e81f7 0x4060848cce8097 0x4263eb88bf1b11 0x186a0c8c4e31511) (w 0x10ac15c882f0b72 0xd6c47081570102 0x1bdc05d802700aa 0xbbc34d86c50d2a)) (q (w 0x25c35786ab0d0e 0xf4c05c84ad054e 0x7b41aa823f05b6 0x31ac083810505f6) (w 0x1bac34e86d11a6e 0x10ec38b870f0c42 0x2e2419484d913a6 0x1ea418a84770192))) (q (q (w 0x130c07e800b0fd6 0x9e23683eb015e 0x9e01384e5101d 0x1561cf83ff0931) (w 0x394057840f0011 0x2c2040c01f004e 0x1ba43ef80978d4e 0x14424f846d0806)) (q (w 0x2bc0748055082e 0x7c01381a50102 0x15420b804f030e 0x2bc00f802701d2) (w 0x103400440558102 0x9c05780e500aa 0x132422b4027803e 0x2bc0044027804e)))) (q (q (q (w 0x39407b8b8a80ab 0x11dc06483e3003e 0x15400f80f7101e 0x11b40c88b1680ab) (w 0x7c02a8027031a 0x133c0c68a888103 0x203c02a84770192 0x9c00f808101d2)) (q (w 0x9e6668650803f 0x209a02ac0cf1321 0x14945d140818c82 0x2844f38488815f) (w 0xeac6dd82c10946 0x2e64cd803b00ea 0xd541c38d7d0699 0x3de35389a68177))) (q (q (w 0x292a082c2f718c9 0x41e1ae8a470a86 0x31ac13a83550549 0xf9a0abc3170726) (w 0x15fc1aa8a0518d2 0x173c2fd82a51a62 0x27f421b85b08323 0x28ac66141a78816)) (q (w 0x1bac2a58392839b 0x33f40a5800883c3 0x308a0f4c1d91842 0x32c4cd41ed86e2) (w 0xe3a065c7a90fa2 0x31920f9c17d109a 0xed20fcc28b0332 0x33845f842b98816))))))) (q (q (q (q (q (q (w 0xb8e17182ca85df 0x8a46048b3f07d1 0xca62468a7485ef 0x2321dac46b12a5) (w 0x9ec504408d8866 0x62a120c2410502 0x1dca078c0f1025e 0x67c181419b8336)) (q (w 0x1fc459887fe833f 0x1b8c5fe43039082 0x33446c443d39876 0x272c3f543e39016) (w 0x1dc038867887d3 0x26c1698ab700e3 0x2c8c17e82f918ba 0xf8c1f487f11a7a))) (q (q (w 0x1de1e9877f0d9a 0xbe409282d30cfd 0x9ec131806d05fa 0xf4c62e86cd04ee) (w 0xf8e59187f10efe 0x193a215c1a312cd 0x10c62c385650796 0x1a2a219ca0305d9)) (q (w 0x1fc1c94437845a 0x318437583c700fa 0xec50986ee80fb 0x13b443585030a16) (w 0x174203fc48109de 0xdec6a143c78866 0x2f4c5ad44338a76 0x1a0c2e4443b836e)))) (q (q (q (w 0x34210803f048a 0x141c0ac8663013a 0x1a7c483817d1402 0x1b8c37286a111b6) (w 0x1cdc2c741598a56 0x11b62a98838848b 0x67a244c50116ed 0xc840cd419f862a)) (q (w 0xc562a587de8337 0x1c00281371a01 0x4760b9811c891f 0x203a24cc5df0c71) (w 0x7440ff443d887a 0x127e186839283ff 0x103400184c30cf5 0x2832251c6431766))) (q (q (w 0x103452c44ad8236 0x13262068bf4895f 0x32a2267c1b103c5 0x138e62b838f0516) (w 0x1f8c52c85a115d9 0x103400184e10352 0xf9452c45038946 0x140c33d84570af6)) (q (w 0x1be21f2c40d0006 0xb02281c0db0e32 0x32845e0450d81b6 0x136257804d081a) (w 0x1e6c69c88730f31 0xe8c1d687d100ce 0xc5fc84570cf6 0x12bc0a384a3081a))))) (q (q (q (q (w 0x144e1f287df009a 0x149625783ad12c5 0x365438185bd07f5 0x8d43f2868516fe) (w 0x34c5ab87ef0fe2 0x8d662f887f01b6 0x46419588510fe5 0x53463084fd027a)) (q (w 0x1f7c02684a3095e 0x1bf4439432b87ca 0x1e2c0e186850b06 0xfee3ca87ff0ff6) (w 0xacc2e388511079 0x3441fd87fd0f7e 0x3411a880f0656 0x1dfc4cd84fd09be))) (q (q (w 0x13ec220852518c2 0x1f7c09e81190072 0x534026851307ca 0xcf211ac4a3095e) (w 0x1cc40fa83af001a 0x1c5413e880f0cfe 0xeb416982b1047e 0x26a4561889d1616)) (q (w 0x1f5c10881c30f2a 0x1f1c3ea87d30f92 0xad417f41f589f6 0x1cc0e183fb04fb) (w 0x1b442b987fb0ffa 0x5e43bf84df18c2 0x1fac29284c90986 0x13428981f5046a)))) (q (q (q (w 0x1f7c25180390882 0x51c0a6811907ca 0x15cc3fc404d895e 0xf943ef814d0232) (w 0x138440787eb01b6 0x128c257840d009a 0x136201804c83eb 0x1f6c2a88aff12f5)) (q (w 0x1f541b1890f0b42 0x1f243ca82b30efe 0x1fac02681f50f5e 0x4f408c83e50fbe) (w 0x10344248147029a 0x22026c4a3095e 0x85a0fac04d159e 0xfcc5e385a5047a))) (q (q (w 0x22743038062846b 0xc6c0678da1113e 0xc5c53f865280c7 0xdac18f867e847b) (w 0x1b8c55a8c5718ca 0xc3443442d39876 0x6da18dc38f0676 0x20e138808303f6)) (q (w 0x266a195c3f7151d 0x86217acc4705ea 0x2d84004433d807a 0x2de12780b686c7) (w 0x5c602d837d02e1 0x37c05e893d0741 0x2fb41c38338849f 0x1dfc63086cd09fa)))))) (q (q (q (q (q (w 0x46405a437d8566 0xabe157876087cb 0xfde11984cf0729 0x1ea1fdc22b195d) (w 0xd5426544a3807a 0x22ac4618c6a895f 0xdec50286328993 0x88611087de8997)) (q (w 0xd5c1ac81e70519 0xa366358c5d116a 0xb9a147c28f1159 0x1e4a267c0ed0052) (w 0x18d40c344e195fa 0x1cc2289c9e30662 0xcec5068209041e 0x1d1a107cc6109fa))) (q (q (w 0x2c6c17e433b8192 0x14ae33e86fa8a4b 0x5c605e8171036d 0x25a229ecb1b1615) (w 0x16c1d081b70776 0x295445643bb80ba 0x14fe21181970846 0xeea2a0c423032d)) (q (w 0x133c08a810f018a 0x150407688ad0052 0x2a7c211818d0a7e 0xa465c43bb8846) (w 0x6344318a9f115a 0x108c0cb83bb0846 0x14fe21188ac8777 0x108c29f8029032d)))) (q (q (q (w 0x2d7408987de8a7f 0x1164322832703f6 0x2de43208115099e 0x634076810f018a) (w 0x22b454f81970a7e 0x35fa076c3bb0846 0x2042c08be10716 0x2de441584eb08b2)) (q (w 0xeec087c8ad09ea 0x3b6211819701da 0xc9e24981390a2d 0x3b4193865d0011) (w 0x30dc0294327953e 0xacc4568a9f00ae 0x1d3c07680090ff2 0x3b4004813d075a))) (q (q (w 0x218c30e4053953e 0x14c07180bd147a 0x2a7c0cb83270a72 0x27c44174053915a) (w 0xc9e54f84930272 0x2409e8b13105d 0x2a7c0768053064e 0x7ec272811480a7)) (q (w 0xe840db802f0112 0x30c0628cbf10c6 0x12c09e8407117a 0x20bc004853b00ae) (w 0x65c076818d064e 0x12e02988ad153e 0x2de413a89d11055 0xbc045808908b2))))) (q (q (q (q (w 0x101c29a88290742 0x65c0c680570822 0x2d12193c8ad153e 0xeee29c8a3d005e) (w 0xeec0b582df0701 0x2405e849316e6 0x65c076818d064e 0x236432b88ad153e)) (q (w 0x3b454f80530096 0x23f407680088097 0x199a029c04b031a 0x12e0258053031a) (w 0x114a029c7c5111d 0x234463e42df9112 0x6342704327831a 0x3b40ba4381864e))) (q (q (w 0x63469680e90306 0x1f7a0bac3270702 0xe1c3a34183958a 0x364424e4327911e) (w 0xe061cf84350872 0xe1e69780b319a5 0xe7e1ea80ed1a9d 0x2ce1c080b30939)) (q (w 0x43e0ba810f032d 0x70c1c0cad10fbd 0x190441388b50372 0xeb41598c610da2) (w 0xeee45686450fd6 0x127418b833b09d1 0x1fac02583ad08e2 0xe7c08783bb0c8a)))) (q (q (q (w 0x1f7a19dc1750ff2 0x2cc1d043bb84d6 0x13a401783ad091a 0x43c19d80e31a5e) (w 0x65c025818d073e 0x2ce0ba88ad153e 0x6e427983cb1259 0x81c53c826b0e36)) (q (w 0x311c506887505aa 0xf3c13a83890716 0x44c42787df0bde 0x1dfc3a5876309be) (w 0x1f4441581291876 0x22242508641104e 0x1fe440d810308d6 0x12c2618197115a))) (q (q (w 0x2ce059845902ea 0x43e3468ba11589 0x1fac16e83e516e5 0xeb40888645091a) (w 0x2454180c30742 0x2fac60b899f19b6 0x9c41398293040e 0x1fe454f80ed031a)) (q (w 0x6e40598175115a 0xe8c087882b125a 0x1dfc26f845308aa 0x5d441380b3115a) (w 0x70c58683ac821f 0x191408887eb061a 0x1f7c0c680e3017a 0x9d464a874e8223)))))))) (q (q (q (q (q (q (w 0x15c4dd808f1052 0x43c3ef81110012 0x63463086c10da2 0x2a7c05988ad01da) (w 0x43e0ba88270ff2 0xbc6678b450011 0x63454f810f0736 0x5d405988ad01da)) (q (w 0x20a44f48c94805f 0x1b0432287eb1506 0x1fe40c687df18c2 0x13d41d0805d104e) (w 0x2a7c05988ad09ee 0x20aa087c175005e 0xdec1d6882f129e 0xa5c1478153036e))) (q (q (w 0xf5c41483eb005a 0x2a0c42a808b011e 0x12c0c68059021e 0xe8402e882709d6) (w 0x2cc45684f709ea 0x65c0ba802f153e 0x5d40cb402f82ea 0x43e311876c80b3)) (q (w 0x10240048c1715ed 0x43c2dc85b101fe 0x6342c08bd9061a 0x2a7c2ad805901da) (w 0x209c0258c3b0ec6 0x43e0ba8623005e 0x43c4158d810d19 0x23dc2dc855b0166)))) (q (q (q (w 0xbc61d876f105e 0x1942087c7f90096 0x11f415688ed12aa 0x17042e1847f0c1a) (w 0x317c4c588290aa6 0xa6411741118c46 0x15fc4158601052e 0x43c275864f10ee)) (q (w 0x188c456855b0166 0x1dbc47b81110b72 0x209c61d8763105e 0x12c40d802f100a) (w 0x21ba087c1750ff2 0x29ec30686270c4a 0xe9c32287eb0566 0x154c2de85bf1372))) (q (q (w 0x13a2088c77f09be 0x2460b83c5070e 0x16c407f84090736 0x22b454f80ed031a) (w 0xfcc08885a481ff 0x12a437841118aa6 0x116c22e8be10ca2 0x16e45b685e90716)) (q (w 0x1604088882901fe 0x206c2ad81030986 0x21fc61d87630e96 0x20144138c5f1316) (w 0xbc02c87f9021e 0x3fe415804b02ea 0x16e42e2839d0d19 0x20a42a983f30b4a))))) (q (q (q (q (w 0x156c0b285e71a52 0x209c62f887f1036 0x2f240474103900a 0x16e43ef843f06f6) (w 0xfcc2ca85a50422 0x1fe40c688290aa6 0x22b402e88051036 0x17542e2408f953e)) (q (w 0x13dc4318a05011e 0x43c08180ff09ea 0x2a7c4138c5f10fe 0xbc05981750096) (w 0x1f7a017c3ad00b2 0x7ec08a404b852e 0xba02cc02d0126 0xdc40b3402f8c82))) (q (q (w 0x4ec65d408f8186 0x16c1ba86ff0012 0x65c01780ed031a 0xba02dc8ad153e) (w 0xa6c6c64093869e 0x13ac35387648167 0xde441783ad0c8a 0x361a07fca9f005e)) (q (w 0xcd441485b50b72 0x2cc41583ad0c46 0x16c0db8197005a 0x2ce0c68a9f115a) (w 0x20ba077c0ef14a1 0x7ec49940b38166 0x65c016818d022e 0x40402c4103915a)))) (q (q (q (w 0x40c06283a107aa 0xd541bc80ff0166 0x22b402d81b70126 0x65c54f813b011e) (w 0x2a9a02cc18d005e 0x1d8c1d686230c82 0xe8402c80311876 0x3bc0598103018a)) (q (w 0xd541bc882f01fe 0x23c0db88ad0126 0xbc0cb8a9f0276 0x202018c05b031a) (w 0x3bc3f58b0b0386 0x22b40cb818d07ba 0xde44e8882e80b3 0x1641d0843515de))) (q (q (w 0x11646a2882b018a 0x22c13a829b03f6 0x8b44ad87df1052 0xb40188207044e) (w 0x63409d808f036e 0x22b454f8197005e 0x7ec422403180b6 0x5a40db802d166e)) (q (w 0x4dc07180bd011e 0x3b40c680310012 0x22b454f8197005e 0xaf4194403180b6) (w 0x187401683a1036e 0x2d1409b80e3017a 0x15c02e800910c6 0x2a7c456805b0062)))))) (q (q (q (q (w 0xbc076818d032e 0xc40c685128063 0x2bf4004402f805e 0xc634b81a313c6) (w 0x166266891f0efd 0x16e48586b10765 0x176007801110e5 0x10602080431b29)) (q (w 0x1f7a021cc090fbd 0x2cfc3ef408b843a 0x24e29d87ba811f 0x1f7a059cc390fbd) (w 0x158c41340c585ee 0x1c4c11e84d881c7 0xbf2076c8570d9a 0x217c40d40ef8372))) (q (q (w 0x40609b81ec81ff 0x237c61d86e3020d 0xe943f4410398be 0x19f465341078fde) (w 0x1fac07f86f8821f 0x446407889d0d1e 0x2dd208ac48111c5 0xca08bc58906f6)) (q (w 0x316c08f40338356 0x4ee1ae8ac2823f 0xa320a9cb31105d 0xd74264406980d2) (w 0x190c320811082cf 0x79c10a83bc8223 0x2d458680d706b2 0x334400c84c918ba)))) (w 0x1fd43e588090fce 0x5a663086d102e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(12,409860003831472150),(13,963884132261617799),(15,14161666199),(18,113811735502881),(19,1693492006074777656),(21,7859263322892843270280),(23,1761313),(24,118208171581585),(25,3732379362683433193840726416425094),(26,139104395567159),(32,58830448975883),(33,129205167005742),(35,1917101),(37,132503030603822),(38,14698537099),(41,76169189527141825707958298),(42,1396163716931960857),(44,282282369328673176275783090214),(45,30830707804499984368852998),(46,63229100089351),(47,12684992558),(49,517962341498150937),(52,53175407655696214195809802730827153439),(56,213860313587730),(59,8855473096556791848992),(61,2877899250978227568646),(62,3948013102775342137361),(63,57495885427258946542957251502866055174),(64,1761382),(65,460569009612024922586586726546),(66,1053944579668435079),(69,102815948431406),(70,7674768884199026991240),(71,102815948292142),(73,139103053766684),(75,100065222189088),(83,544750443698991235197847158899),(86,103366643605651),(87,76171219020333935068840108),(88,79168595681312),(89,1441245343005392928),(90,517946396431958042),(91,4422102624257213091369524367876211),(92,282281462117727569246406565910),(93,767579347320991775760293568543),(96,527418073891008798754985894024),(98,129205166882862),(101,711652307699499034),(102,10551929440923711389721),(113,126450884206631),(117,7895891074466749612057),(118,15532676472404940611606),(119,1396207697464320022),(120,100615985537171),(123,11437801028664550637599),(125,8634058125027579388070),(127,119859249930267),(128,102816485187731),(129,37783175091508114692096032),(130,247724370401951767),(131,4746623644122356301449358861582367),(132,8855256897377339179038),(133,481918149437308975),(135,30830486416546749686562822),(136,1040451373172523039),(137,131956831027247),(138,4612203982418153529373),(139,9335137998011993661554),(142,981886983817388059),(143,6287799533827022899667315317899304),(144,1751932692720738310),(146,1751930493697449994),(149,1824007880823758854),(150,986403780672307293),(152,87421711728779),(157,563008781253206042),(167,1058466322848080019),(168,981886983818403975),(169,1441290423183532064),(171,11807055750386759950368),(172,53337808909400814550790875937740398618),(173,1666400589322141746),(177,132505379938511),(178,1139543211708235809),(179,4612203964823819780122),(180,38884340952089903297910337349481660447),(182,13208386732862775025702),(184,5131994377749018893908951772061841),(190,1288047087694594070),(191,1085497268072161425),(192,87421510402081),(193,132502560841774),(194,824246703410593945),(199,9298217479472999424154),(200,76473450479711503295897632),(202,86871620321313),(203,10604445729),(205,175925820104729),(206,10470162465),(207,1441182120482643985),(211,9298240006267967594703),(212,1035930730847658123),(214,8560329705973458714759),(215,222104838832168),(226,31131758528153741401669642),(229,6456878372194774949914),(230,71031328720404924974973062),(232,118210050777247),(234,131953543487632),(237,8892393593657189851303),(239,9335115471219240378523),(240,1950154857059385376),(244,71032730817071915745009831),(247,109417084915129658790273098),(248,7708226811039760817520235367694393),(249,2213861508018545573910),(250,1058466873409659014),(252,62126165319697),(255,571984822147315738251050770478),(256,508955141706686497),(257,1139531115805499549),(258,409868250168680467),(263,18136064257743956060880902),(267,17531121683048928624328710),(268,32038452888361113923944458),(271,132502896615563),(272,129204227285038),(273,9334894775043940892811),(282,60149737269758787654810196241998233606),(283,76473450479729096623521907),(288,4575283464424284102703),(290,15053047625036465766440),(292,933974),(293,37480722275687667310362664),(295,40047293748989299493529522600487837832),(296,1540278906014588953),(297,76473561187229983072297136),(298,9335137998013872963760),(299,1135037413930401981),(300,104584701379487241093767187),(301,37783174879837282938126358),(310,72844680538322124993282214),(311,69823362131476081516896302),(318,11437499269896189689875),(319,1053962173465280683),(328,1085497266797142220),(335,579425459663930110100767072390),(336,8892267506062165672111),(337,96768432128039),(338,1139543212648005808),(343,307043890308155370335036063782),(348,1139539913039601871),(349,8670902070828439232627),(351,102816485367922),(352,47834259308566),(354,102816619585650),(355,6936818041062712983666),(356,132505044328583),(357,819754100241612915),(358,2176968032515577339926),(360,34456525938062699905761286),(361,213313644789792),(363,1010262439420710375717817466898),(364,113652751979875015265550420),(367,116562125734033),(369,9335043393282626437235),(370,103916265455784),(371,7969808679346279465096),(372,139102986379445),(374,1139543212648267957),(375,69520835506141546326384679),(377,4612167936026800947247),(378,18136064266755552825303066),(385,96723363809149660955541536),(386,1139543212312625357),(387,71032435610619941236367519),(388,100616522424474),(394,11140472878),(396,1396172513025007638),(397,6491148554827686996450446789574682),(401,503678055741790088286143465109240276279323),(403,4243016879569996300310),(405,13355924648407215857675),(406,596758434119240261596547211430),(407,563013181514407965),(409,792375319070627035314632597536),(410,563013182924087356),(411,7505387856700126030729720984199195),(414,3910943956098768789544),(417,13577735994431354273839),(420,563012083009683516),(432,14020088509751536082989),(433,752189109372600458),(439,37478951172067865624117276),(443,1441254147555033120),(446,4243016879570600337430),(447,32039633624114613744893962),(448,132502292406318),(454,4612203994514123972650),(458,1053944579131490442),(460,222656742391880),(470,1761394),(474,1085485721588998279),(477,96768433111086),(478,146093548989188213655050731526),(483,9335137998015014060238),(487,113652604369893078814294049),(489,1080963970153963552),(493,1058466323049865370),(496,103916063883296),(497,8855256872088571740191),(499,522474735406604320),(500,100063141814304),(507,579425458483194356601214550150),(509,1062978719373975691),(512,1139539912234213546),(513,1892466),(521,995415378242396298),(524,1053962173196755058),(525,1058470171138973835),(531,6369444173129812637842476311650351),(533,716158662482223249),(534,923349534779777160),(536,13873563895874768879689),(537,9335038889131766866060),(539,9335137998015013806219),(541,9334894775044209459368),(542,103371201321320822661120055),(546,126458199982195),(548,1504246261309063238),(550,6368825186185023938097789209231366),(551,27506087995559712257204246),(552,33853944816850376856051752),(559,1657451114293485585),(560,3099417838839076028432),(562,311),(566,8855491060922825105507),(573,34759827421229969580310534),(578,100617126207534),(580,846782120142559458392667709515),(581,1053944579131490459),(583,1139513522344140947),(586,990912325082046578),(587,116004315774998),(588,66195625441946408410243206),(589,963886882650996851),(591,175934275977248),(593,2877899264722257182726),(598,270248416054075421),(599,6973134998631323271194),(600,579422134970316159343226077299),(603,83568722632727),(604,1135033560404377661),(605,1080992568865276009),(607,68727195058258),(608,73752592536779443454320793),(610,563013181917323351),(612,4243021385370123370522),(613,1139543210299138205),(616,1134993975368638494),(618,1053944578527281198),(619,1540279456911474758),(621,1540279456911376406),(622,1540278906820018198),(623,3449191),(625,11806735941478715457568),(636,563013732679770189),(638,3547451),(639,11806970149549589790752),(641,26297162157928485549760538),(642,1558296054712647706),(643,1558296054712582170),(644,1441184320109928477),(645,1558295504352788506),(646,391858252256043039),(647,8154433776309922652310),(654,94904624852840169098043423),(658,93700237342093589631852566),(660,7342856270845887814179475564683371),(661,179771359182854),(663,940872213031908473189024890908),(665,1139531116543705242),(667,1139543211574403187),(670,1035927973074952234),(674,8892389092256384262289),(675,12765628834750780792858),(676,1085497266461343889),(678,12618090908207934595091),(685,15436898419),(686,15705333875),(688,8892393606303452627088),(692,2914851306263915266079),(695,128108608487631),(698,96768768565387),(700,1499250),(709,842271545871089778),(710,7626495531045867648397989466505256),(713,9298244509318174343337),(714,109412029908202684592807978),(715,15235178610),(716,139104664330354),(717,134704335839346),(723,1058472368484507787),(738,1139540462862499955),(745,579422437386274564424498511987),(747,1139539913509036205),(750,72544293987523164351414387),(752,68312389427989571186147442),(753,9298240006267967332527),(757,13577938677313427013679),(767,6899902034917157068915),(772,100065759068192),(777,8782565635006407011434389515264029),(778,8634062628076712738963),(780,120407194779795),(781,1139540460714754163),(782,65289410557456870878118033),(783,76473413581726354863652979),(789,114859759342609027713007676),(790,113652751979875015265288244),(791,1135026963334717500),(792,76473450407667105478910067),(795,76473450479738993033724019),(797,6936818041063652671602),(798,842273747041992818),(803,7018293144695921463842028973703194),(820,1139543212648169641),(827,819741997626818590),(828,213856219643910),(829,1035945575932575878),(831,213308745809960),(832,34456636623030742931537938),(833,222652312666118),(834,224851335921670),(835,224853617901608),(836,71031291804385585078034547),(837,1139543212648317098),(838,1085497268005109960),(839,3514655),(841,37782916774058281973399612),(844,6899902032168378056819),(851,1491001),(852,11812552750),(854,33853944816841031007174696),(857,3186983),(859,164380478373928),(860,3252597),(862,164378196393990),(863,3481903),(864,3547439),(865,13893156939),(867,34456525915544701768908806),(869,1053968764360261670),(870,3449143),(872,3547447),(873,8080637785666051260531),(874,114363102093451),(876,129204361674891),(878,118208171557011),(880,16443400371),(885,3547457),(886,218258695880776),(889,3285347),(890,7464233777429623068099558614106184),(892,10551929453568162258970),(896,269898132273184108093777444874),(898,396364600662482975),(899,3514703),(900,27506272503542194532073478),(902,9334894770645156020338),(904,62871779981883183280570394),(905,3449175),(906,3514711),(910,13356005721448725102666),(912,3514715),(915,222657078026316),(917,1139531664151781490),(921,1139527816330846322),(922,1053944578527420462),(924,1139543212648243404),(925,1058466322915647686),(926,132503030833198),(927,819734300642893855),(929,1103484175300837491),(931,517946396499173398),(932,3948067152569081397327),(934,14429429877),(935,1761334),(936,3481963),(938,8634062630277010899082),(939,70729761325728686972256298),(944,517973337956999210),(946,68727194976312),(948,50583642456090),(949,76473450479738995181224081),(950,563013732679909480),(952,68727195009084),(954,1139544862318485724),(955,1058466323385409671),(956,62126433886240),(957,9298244509318241452204),(958,517972787932512298),(959,420),(960,424),(961,4243215057748501389391),(962,347),(963,70730646787462470421659686),(964,5756032712778524876831),(965,7261682063565781206096727329161263),(970,4243233054552609906714),(975,11806974655894640771104),(976,12683968544),(977,12215058489),(979,517963990832963606),(981,4026990640),(985,927827290380279867),(994,138550948626493),(1008,100615985512595),(1019,62266394973562410019053594),(1030,846816880043695580120248672326),(1063,15435964521),(1069,8892393607397057691680),(1070,11408883751),(1073,119311441690777),(1074,1693417239149863000),(1075,30789479956497),(1078,3383611),(1079,3099395317540793450536),(1080,3481959),(1081,517972787932479526),(1082,6980042808),(1083,63779258556504),(1084,128658296430691),(1087,3416427),(1088,13893214406),(1090,563012083009781840),(1091,62129319837744),(1092,116562259992721),(1094,3547423),(1095,517946946456313882),(1098,11142297321521979711530),(1099,13208332681418425950255),(1100,1441214006924009504),(1102,428),(1103,30790016974870),(1104,13960339527),(1105,10738720915),(1106,87971601784967),(1107,8634067138824709456076),(1109,11585073225236054728730),(1110,10604380193),(1113,118209782210714),(1114,170427993702438),(1115,1441220604195176496),(1116,103367400792108542871592982),(1119,100066161795102),(1122,1139543212648366288),(1123,7490080713748104462364),(1124,11745444009),(1125,191870416814152),(1126,1139543212648317130),(1127,1139513522008596634),(1130,96768365748270),(1131,4612208486565724749856),(1134,284753715308100463677694885914),(1136,1441220603993653277),(1138,121510732996732),(1139,720663362090975366),(1140,87421711769734),(1141,1139531116141191322),(1143,4612203980767074123808),(1144,111834973357709642949214290),(1145,120407194820742),(1146,3383607),(1147,1711436585595928635),(1148,12766083761535063834650),(1152,26296202859679909463449626),(1153,7896026205551691227270),(1154,139103053766856),(1155,3416445),(1156,102815075917963),(1157,213310893555784),(1158,720663362091032723),(1159,3449203),(1160,1859767),(1162,842267148361449518),(1163,102815008776326),(1165,3416411),(1166,118211460325577),(1168,8634062628076712550547),(1169,127005875364010),(1170,8486484121853924925523),(1173,1035930179346415677),(1174,1612350795918393382),(1175,3911061066183835009030),(1176,8633787858466026315806),(1178,206715166064665),(1179,119857236664347),(1181,86863566290966),(1184,138553096110173),(1186,9298240006266692165771),(1187,131955691233424),(1192,8670902060383414247575),(1195,127007553347719),(1196,1053962173465280650),(1200,8486484158686758821927),(1201,1035945575932190859),(1202,1139539913509396685),(1208,102816082665617),(1209,11812519982),(1210,96763935907879),(1211,7896138809287613046923),(1212,1139539913509298381),(1214,932356185352691847),(1215,8633918497494601515146),(1216,87421443293329),(1217,102815075917981),(1218,1918659564040838266886),(1219,32340684347767820887670790),(1220,11409866798),(1223,100615985488010),(1226,1666400589322010674),(1227,93465401024551),(1228,986375739971551366),(1229,17594266632214),(1232,8633923006042299809964),(1233,129207784136843),(1235,11437373169657520209951),(1238,129205166981166),(1239,10671570977),(1241,113813010128967),(1243,132506654728361),(1244,1612350795918622790),(1247,986391135013560455),(1248,1612345298024710151),(1249,12765561280205473407007),(1250,100616052662425),(1253,62126098341920),(1258,120410483581133),(1259,10738720795),(1261,9298244509318241714383),(1262,9335151511563212128460),(1263,224858516987944),(1266,32438814507037),(1267,186368428949510),(1272,9335038905074752634913),(1273,579425459663930110651060027592),(1274,8892366589103936454790),(1276,9298240006267967471818),(1277,100616052662407),(1279,68723436552224),(1282,139103053611165),(1283,87971601760283),(1284,37480832969660159670714408),(1285,14020088509202183315548),(1286,32989308600346),(1289,1504253408134668358),(1290,130305953980587),(1291,111230030877649032968880176),(1292,1139531114798792861),(1293,1630361895557636173),(1294,76473192009122789901680778),(1295,1085496717980688557),(1297,72845861093901949281116299),(1303,1845914700889494800027447644577810),(1304,130306826453197),(1305,13577366650333038239821),(1306,9298244509318174605513),(1309,205062408601640),(1310,121510733349021),(1311,87421711761553),(1313,7933036814229268979851),(1314,1085496717980852429),(1315,1441220604195176480),(1317,1441220604195110944),(1318,63779392733266),(1319,10671538209),(1321,797232803033186448),(1323,1747430194484248616),(1324,120410416431258),(1328,114363101438023),(1330,129207314809039),(1331,1058466323519627468),(1334,569517707961641409315949715604),(1335,986399382491603098),(1336,1139543212648243414),(1337,9335115471769533120691),(1340,224857711607857),(1341,1612345298024587305),(1342,129207314800721),(1344,1612416773058781282),(1345,129206509478033),(1346,132505044304017),(1350,127007486197895),(1353,9335137995264959815880),(1357,138554573144173),(1358,824246703410618515),(1359,10604478497),(1362,9335133493862006169661),(1363,1693485416723169396),(1364,118208171556999),(1365,6936818045462168944774),(1366,1058448728716075162),(1367,8892118861434395500689),(1369,927841589400092719),(1370,175930249486368),(1371,213308745850927),(1372,4611951757196500664346),(1373,1824007878944710662),(1374,222104838873135),(1375,102816485294234),(1376,1139531114798727325),(1377,481918149437284378),(1378,132502896590993),(1379,1085495618804785327),(1383,1058466873409659027),(1385,104576031409769848825667615),(1386,71032730812578761746538634),(1388,1049465169229701254),(1391,76473081472792229632860314),(1393,1139531116342476954),(1396,9298240005717674803242),(1397,98416425255046),(1400,1080994218401956011),(1404,114912857038895),(1408,102266795671609),(1410,129204025663563),(1411,1080985420496978064),(1413,26391433527334),(1414,11437499272096421175334),(1416,1693422187086413880),(1418,1139531115805270173),(1419,963870386017198219),(1421,126456051392551),(1422,11585118260682304167978),(1423,1049465171377447046),(1425,131953610063929),(1427,10603847727),(1428,12617969311018801094687),(1429,10470006845),(1430,16912711741),(1432,1441220604195168288),(1433,68723436568618),(1434,851283145722814619),(1438,102815008759955),(1440,986399381686542483),(1441,102816753819818),(1444,837765749569536138),(1445,1139543212312354989),(1446,1139543212648366256),(1447,824256598410469415),(1448,1053944578930204827),(1449,9335137990317962666160),(1451,8634112154473641828406),(1455,127005338452103),(1457,1058448728514551943),(1458,127005405601927),(1459,96768768532615),(1460,1139540462124204220),(1461,1085496717980590253),(1462,1657386792527913008),(1463,1657386792527913007),(1466,1139544862318485692),(1467,12618036865563303231567),(1468,132505379938449),(1469,990912328639144093),(1470,72846451619424479909306545),(1471,13355929156955920621615),(1475,7305734908138730094727),(1476,10201276503),(1477,14362542169),(1478,96768768655403),(1479,129204428857483),(1480,15637799081),(1481,1053962173465305226),(1482,8486322015906839584791),(1484,7969822190145161461783),(1486,87421443252359),(1487,129207314800794),(1489,76171219020333934464827560),(1490,824257699667894444),(1491,8633913992795529773191),(1493,1085497264850731183),(1494,70730646931632093517660294),(1495,70730646913613844503167147),(1496,1135033558256984169),(1497,1499222),(1498,114363102445643),(1499,129207314800841),(1503,6789226075725204021383),(1504,1058472370632253579),(1505,12618554848791562485782),(1509,132503701938349),(1511,1139543211641249949),(1513,842273747646120104),(1517,114363102191751),(1519,8080516178031825715357),(1520,62129319903288),(1523,132503433502889),(1524,120410617364555),(1525,114363102224523),(1526,11437499272096421175318),(1527,1139513522210095258),(1529,9335137998015349252265),(1531,119860592730187),(1537,1085495067438088337),(1538,11437373169657520111647),(1542,13824811039),(1543,13825605679),(1544,1441214007192444960),(1545,87421510426759),(1546,11437373171306787553299),(1547,118207768879242),(1549,72543223806133317556904076),(1551,747805852612901954708832616486),(1557,139100906021032),(1558,792729753027231882),(1560,1892438),(1562,132503232192687),(1565,413),(1566,321),(1567,4026990624),(1568,68723436617760),(1569,8634058125025498710151),(1570,70730646931628243549544618),(1571,32989308665882),(1572,108203104115611853010952271),(1575,2176963526717933445159),(1577,11878719520),(1578,100615985512583),(1579,4026925088),(1580,11878760480),(1582,3691380768),(1583,416),(1584,432),(1585,10671595673),(1586,3758489632),(1589,175925887426592),(1591,4026982432),(1592,563012079788089376),(1593,1396146124410445865),(1594,222654258995218),(1597,100615985504289),(1598,10470228001),(1600,111829881547431942942285874),(1601,1139543212715114672),(1602,8634112156672665083962),(1603,100615985537177),(1604,234214121812516882),(1606,65289705903524282327285908),(1607,100066027577372),(1609,1441182120482701329),(1610,91277847448039477437923375),(1611,13825605663),(1612,401447),(1613,175924612169745),(1614,108202661326189092844003375),(1615,65288746528713412862705809),(1618,100617059377297),(1621,11806735941475158581280),(1622,1080977170870698031),(1625,2515296122368783587787465577086982),(1630,102814874558598),(1634,134702188298408),(1636,76472675473257231524511897),(1637,1085481323140030609),(1638,16912392307),(1641,626446022704158281875865084041),(1643,109411734719758510718410799),(1644,9298244509318241558704),(1646,104576326557677776622018591),(1647,108203104088588605979025455),(1649,76473450479738993033724076),(1650,1058470170803527819),(1653,716158662213771398),(1656,842273747645841542),(1658,1360149213027319846),(1659,8671005662968670707846),(1660,932356187030601873),(1662,71031291808897980798419078),(1663,1139531116342124698),(1665,824246153520562329),(1667,1085468127255675049),(1668,76473450479738993235148974),(1675,842273747041992855),(1678,1396179110094872614),(1683,8634058125027982229642),(1685,1053955568677117978),(1686,10201727009),(1688,1139543212648112304),(1689,1747572581306990609),(1690,1441214007192518703),(1692,8486322008206566809616),(1693,132502896582791),(1694,8855473083357954695207),(1695,9335137998015282348220),(1700,68726725247035),(1701,563012082002886715),(1702,481917599077490714),(1705,1058466323519627465),(1707,8671005645374336917638),(1708,517964540790104090),(1709,215419400557778545337688121373),(1710,12765664862997775466522),(1713,10469482555),(1717,76473450488742895968469198),(1718,1035927981263085614),(1720,12765664863547799822362),(1722,1441254145809383456),(1727,62129386946608),(1729,391843406298734618),(1732,62126165450784),(1734,72845344589573134576918664),(1735,5903665253400881897533),(1738,58830449360938),(1740,34458555084417158242156576),(1742,9335137998015013806255),(1746,57181517660198),(1747,486447589735653418),(1748,68723235094557),(1749,463901001410535466),(1752,7018293144695921571928420030791706),(1753,1837530776011939919),(1757,463919145969901590),(1759,842273747042099354),(1760,68722698215453),(1761,33853944816850376856010792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ee417813b1051 0xff410241758fbe 0x7b6092867e8357 0x190c3f580db064d) (w 0xbc40787f901fe 0x13b402d41118222 0xb043d383cb0022 0x1c84285841f00f2)) (q (w 0x16e6ac8481113a 0x2b8a088c1110805 0x34c41d082530966 0xbb210ec537054a) (w 0x241c297422d920a 0x8be37284a707a2 0x2d340db856d0bad 0x1e43ef829717e6))) (q (q (w 0x146408c84c90fce 0xbb433884b306aa 0x5fc48283a10eea 0x8ba11ec5370b9e) (w 0x23bc1f388d70236 0xd7431181671662 0x8f441787eb0d4e 0x13ec3218c970ff2)) (q (w 0xa2408f41678222 0x15a4117c35906ae 0x1a9c15989cb18d6 0x1b8c36886430fd6) (w 0x20ac4028c3b18c2 0x100c2af81670ff2 0x96c47287ba82cf 0x190440780db1ab6)))) (q (q (q (w 0x1a9c1598a8d03ea 0x102c32187f90fd6 0x446201811102ce 0x20ba0b3c5cf0b89) (w 0x28f429d83c91a96 0x1d1a0faca9f0a42 0x8f63f586a701b6 0xbc3fc880f0c86)) (q (w 0xedc67c41118222 0xae014802a84a7 0x31aa088c1110805 0x8f4407422f845e) (w 0x96e01787f9047b 0x190c3fc86410479 0x58c56f8454847b 0x9ae09c8cff0922))) (q (q (w 0x142211ec23d0805 0x1b8c08d835b05ea 0x2eac3ef42719876 0x31ac19a87f284e7) (w 0xa3e695881a851b 0xa6640d8bf71ab9 0xbd640782dd9052 0x191440780ff05b9)) (q (w 0x156c1e3889d0e42 0x1eca17bc7eb047a 0x9d414b8c570f12 0x156c31b85cf1756) (w 0x4e46164329847a 0x12cc0db8cff052a 0x14ec0b3877505da 0x173c1fd8b6b0652))))) (q (q (q (q (w 0xbb611e855b0c6e 0x2832194c35b0959 0x12cc1aa8cff0232 0x14ec0b387750ce2) (w 0x1fe417683290f62 0x156c2e7868b040e 0x15aa176c2f7047a 0x1eec1d589e51932)) (q (w 0x203c43c8827100a 0x1fe43bf84df0c8a 0x1d82194c23d05da 0x201c108855311e2) (w 0x1dfc48780791012 0x316219dc8a708ee 0x132c3378ba506aa 0x19142e9839d0966))) (q (q (w 0xdd629d88a7179e 0x14ec1ba833b0fbd 0x14dc17687f90652 0xbb63f5823d05ee) (w 0xbb417bcc3d02ad 0x1b8c17883768653 0x5a4401433b9876 0x5a4593806882d3)) (q (w 0x1b8c17887f90566 0x5cc3bf86cd1876 0xcac068898480d3 0xd5c1ac81bf038e) (w 0x31ac45a8553059a 0xbc43de87bf191e 0x1dfc3668c3b0dc6 0x31aa0b4c2710566)))) (q (q (q (w 0x183c310866f06aa 0x30ec37188a708ee 0x1ed21bdc77f121e 0x9c41bd853b02d2) (w 0x1a429b87f90566 0xbb41948c5f10fe 0xc2a034c5e5047a 0xa9c13a8269093e)) (q (w 0x13f4064833f1756 0x1204391844f0dd6 0x206c103812919ba 0x18dc3458645101e) (w 0x233420583eb0b9e 0x55a0b4c7eb0ab6 0x47419f886d0dc6 0xe74225868c823b))) (q (q (w 0x148423b816709d2 0x5f44e1850b0192 0x203c36d868f0e42 0x81c09488dd067e) (w 0x173c39c83eb0d16 0xacc2ad88cd148a 0x71c0908a568253 0xcfc19c82cf037e)) (q (w 0x23d443681b7116a 0x55c0c886e3052a 0xacc08e8129103a 0x81c20587f902d2) (w 0x18dc3458b6b119a 0x476034823d0ab6 0x36542d282051965 0x270c2148019001a)))))) (q (q (q (q (q (w 0x1acc48541218b4a 0x19c64d85870392 0x1e5c25088730aca 0x115c23581630746) (w 0x4841f583f108a6 0x1bac00684df10fe 0x643bf8c5f0e42 0x20a4413889d18c2)) (q (w 0x8f42f288791036 0x1fe408e80690cae 0xef464d807a8243 0x34410682150dc6) (w 0x2d43ca8c3b00ba 0x3fc41488270032 0x110411e81211036 0x4863fc811d00d2))) (q (q (w 0x46408d83230f75 0x2fc21980328253 0x2b140db830100c2 0x8cc00483951192) (w 0x1860268b4b010a 0xd6421087450b99 0x2b0c5bf8c751b2a 0x1ea403087df0422)) (q (w 0x191440780cd01a6 0x21fc41485e50cae 0x266c064817318be 0x18611e889d0d1e) (w 0x2c3411982750545 0x1a9c01a8c5d0f2a 0x21fc09480610fd6 0x1dfc62f86cd121e)))) (q (q (q (w 0x14dc02688791052 0x1a408e87f90242 0xeac03f4061847a 0x1a6069848116ee) (w 0x189c11c83330431 0x1fac55380b518ba 0x1d4034880f0c8a 0x2014593801900de)) (q (w 0x5cc40d80ff104e 0x30ec3b186e300c2 0x227439087150e0e 0x1a611e877f0d9a) (w 0x3374069841f125d 0xcf205fc00d1ab2 0x272c31382850512 0x1fac5538c5d016a))) (q (q (w 0x6405f880f0c8a 0x110440d80ff1056 0x22743b1872100d2 0x167c030823d1876) (w 0x29f42f440198ff2 0x11dc0bd82c080d3 0x46408d87bb19fe 0x116c2e540bf8756)) (q (w 0x35fc5b683590e82 0x1bc64c831b0cf2 0x2fc4cd80c901b2 0xeac2a6892d0372) (w 0x167c32b8645101e 0x1d2c37188270b02 0x227438a87f91876 0x318427e877f09be))))) (q (q (q (q (w 0x36cc2f440bf900a 0xd543398a790b72 0x14ec31086270c4a 0xddc5538c5d18d6) (w 0x160440280bf0fd6 0x1844158019104e 0x30ec3b1874b0dc6 0x16e403440bf847a)) (q (w 0x1d2c05f840b0b62 0x209c4158c3b0b02 0x64030823d0ab6 0x19e423e890a8033) (w 0x2b4c1d38a1b040a 0x20141478bf70656 0x20a440d889d0e42 0x2fe15b81c480d3))) (q (q (w 0x147403685bf06ae 0x1f7a066cb6f0ef2 0x1a406680d381f6 0x5b41d180170372) (w 0x1fe4413882b1372 0x21e440d80ff1052 0x1dfc26f8c3b0e96 0x317c43f8c6109fa)) (q (w 0x5e11e80610032 0x317418b89cb045d 0x1b8c41987ed0566 0x1a63bf86cd1876) (w 0x36541ab806d0e01 0x9d45c640cd837a 0x111c3ef85ef0b56 0x1d2c4028c0d0886)))) (q (q (q (w 0x3343bc40fb9876 0x30ec3a58b6f0422 0x3ec220804d09aa 0x26e40b6884f0372) (w 0x20a43fc88271056 0x21fc00b84fb10f2 0x643bf8c5f09be 0x114200bc23d00c2)) (q (w 0x2ad4330865f063e 0x188c1ae8a4713fe 0x1b8c3b787f9105e 0x17942cf80171876) (w 0xc742c68bb28033 0x1fac3b18289094e 0x30ec4ff8771187e 0x16041ae876d07ce))) (q (q (w 0x20ac417862310ee 0x8f400c87f9104e 0x12944374019802e 0x10c41b081eb1436) (w 0x21fc61f8771156a 0x1b8c3b1876f09be 0x317c1ae89ff149a 0x20bc3118c3b0efe)) (q (w 0x21e441487f9104e 0x8f400b801900c3 0x6601f8682802f 0x72432680131b75) (w 0x154c1d588730aca 0x17bc121824a8027 0xc7418f838516da 0x326449640cd8b02))))))) (q (q (q (q (q (q (w 0x4760df88b48237 0x4863bc80cd1b11 0x1a9c3f580db0599 0x58e00b85788253) (w 0xe8205cc17b0171 0x18b20b3c889123a 0x1a320b4c6870ebe 0x6462e788c507b2)) (q (w 0x58c1d68129101d 0x121a00bc7f9002e 0x2143ef412993ce 0x58e2758be0810b) (w 0x4a20decb8f0fbd 0x151c102850b0a46 0x34390806f07e6 0xbea094c99b113a))) (q (q (w 0x19fa0dfc3190d02 0x35c09286c7023a 0x4760938123037e 0xb4a05cc4fb0171) (w 0x1b463a8679157a 0x72661d86e3156a 0x1a020f5cabd0721 0x1b341b5809f0632)) (q (w 0x8363bf8c3f113e 0x1fa10ac2970a91 0xeac12c88b901b2 0x1c8438a87070f06) (w 0xbc33d407f913a 0xfac03f8805004a 0x96c44e87211aba 0xbc407823d104e)))) (q (q (q (w 0x86640d80ff002e 0x7c627784ed03e1 0x1d242cc87751051 0xb4048845916f2) (w 0x2f3c39581b70536 0xbc407818d02ca 0x22b40cb881b153e 0x2c14331422f900a)) (q (w 0x13bc38442398a0e 0x5e403a806f1b76 0x90e017880f0a16 0x2ddc16084ef145d) (w 0x149c29182430a02 0x2274390871504b2 0x92e017880f0756 0x81c1258239051d))) (q (q (w 0x8bc417835d141a 0x30ec3b781731036 0x8be402889d0e42 0x11e41f6872705b1) (w 0x30ec3b187690a0e 0x1d74396889d0e42 0x1c9c24442598de6 0x1cb412c8a130486)) (q (w 0x227439087150e0e 0x966017880f0756 0x151c1f98a130485 0x90e017880f0756) (w 0x28cc31587270401 0x1cb412c835d0496 0x16044dc82430aae 0x20141d5822f1056))))) (q (q (q (q (w 0x1b8c40d802f101e 0x1c1c61d876f0e96 0x1dfc26f889d0e42 0x332c33489f2845f) (w 0x2f3c182872b036e 0x596235802f02ca 0xf433c85571381 0x1c9c263890b0e5a)) (q (w 0x15e43f5425989de 0x964450870504e3 0x137c017880f0906 0x148c293859f0efe) (w 0x1c8450682070472 0x23e461d876f113a 0x5d2151c89d0e42 0x81c15182b7958a))) (q (q (w 0x594417835d141a 0x22b440d8a9f08d6 0x5960b98827045e 0xa8e1cb84250de9) (w 0x1ae437684ef05b1 0xa8c166c5310e4a 0x16042858507094a 0xe2c0b184c08547)) (q (w 0x22242f78a050b32 0x11dc229845908d2 0x13bc5f041638b02 0x17bc250838b0dea) (w 0x1da422984591112 0x167c15183eb02c6 0x1d2c0c9802f101e 0x22743908c3b0ec6)))) (q (q (q (w 0x232c29841638b02 0x16f421285e88547 0x142c28384a5059a 0x1c8461d87630e96) (w 0x3c49642cd913a 0x3e27784c70e12 0x3c5f085790d4d 0x13bc27682a285a7)) (q (w 0x12ac1d482a285b3 0x1da416c886509ae 0xb341f883f905a6 0x203c41781631052) (w 0x22b40cb8a9f0326 0x227438a8c3b0ec6 0x1604017877f09be 0x5cc00b823d104e))) (q (q (w 0x19641c58b6c82c7 0x2212169c86517c2 0xb4c277825908c2 0x141c25284830a4e) (w 0x664017880f0a16 0x1c8461d87630e96 0x16043bf84df113a 0xd2411c882884b3)) (q (w 0x1184442837e8473 0x149c29182d309de 0x81c12c80450472 0x16040b1835d141a) (w 0x8bc22081651056 0x1d2c3b1876f0e42 0xbc4078c3b113a 0x209c40d82190332)))))) (q (q (q (q (q (w 0x5c07f87f9047a 0x203c2778200808b 0x5e46dd40ff805e 0xfd4007802f101e) (w 0x1d2c017880f1466 0x1dfc26f85811876 0x227439085070ed2 0xa5c6b58baa801f)) (q (w 0x1e426e87df08ee 0x227412d81790e2a 0x1140c98093115a 0x8f441388050756) (w 0x5c017880f02e6 0x27c40b0825482c7 0x11dc0488089114e 0xbc407817309ba))) (q (q (w 0x5e40c68d8d0e2a 0x1cac0db802d0536 0x65c44e8bcf02c6 0x64c04988ad153e) (w 0x209c40283ab008a 0xbc4078173047a 0x116c1e74089802e 0x1374037847b0c0a)) (q (w 0x1d2c017880f00ea 0x227438a8c3b0ec6 0xac00440ff81fe 0x16040bc80fe8057) (w 0xeac3bf84df1372 0x3fe017880f104e 0x229c396859f0aad 0xa422d842d0e4e)))) (q (q (q (w 0x4f41f580090892 0x137423b89f10a2a 0x1c54383818d1b76 0x26e44568197113a) (w 0x203c1d5877f09be 0x5cc54f8495005e 0x22441580ff02f2 0x24c11e8827100a)) (q (w 0x22602280170326 0x3324086832502e1 0x4e405e8cd301c2 0x65c0c680250012) (w 0x3fe02688ad153e 0x2f3c5328233132d 0x13454f882708d6 0xd6451d413d915a))) (q (q (w 0xf42c08a0d0c5a 0xac409e807b1056 0xbec58d81c70552 0x1a9c06d8319180a) (w 0x110407f825b0fd6 0x203c41780930112 0x30ec3b181930332 0x209c017877f0d9a)) (q (w 0x1143fc817702e6 0x11ea03dc23d002e 0x1d426e806f09de 0x10a40bc83ab1b76) (w 0x203c31187710cbe 0x1c5461d876f005e 0xb5a044c827113a 0x137403780a30d0a))))) (q (q (q (q (w 0x2240bc871500ea 0x2274017880f0756 0x2261ae8c47104e 0x2b3c0ba8ac51535) (w 0x9432f85210012 0x1dbc12d86230ee2 0x81c32b88ad1876 0x2014026835d141a)) (q (w 0x1fe40bb807b0112 0x5cc00b823d09f6 0x299415b4093808a 0x28e0b988ad08d6) (w 0x30141588c4f0945 0x2c01287eb0d4e 0x20ac0fa84950012 0x201402680930146))) (q (q (w 0x311c50682070112 0x5dc03d865706ba 0x203c0b987f9153e 0x1b3402284fb0332) (w 0x8f400b802f0efe 0x3e125800e8017 0x5e18982890725 0x1a2c67182470549)) (q (w 0x25942b040459a12 0x40c41e407b8b9e 0x2774518866a8113 0x1834308862108ee) (w 0x2a464640938aa6 0x94c1ed873b032a 0x28f409c83b71aa6 0x28e0a7840b031a)))) (q (q (q (w 0x24b2054c4770259 0x1dfc26f81c70022 0x2edc23a8a6481ff 0x4b623582a08207) (w 0x4e6156835f0215 0x35c068852b0761 0xe3415740d781b6 0xad41558986827b)) (q (w 0x1dfc36682ff00e6 0x4f41d78986829f 0x1e1c2c282b50556 0x1fec0e1878b05fe) (w 0x137c36687fd0fca 0xb4417e413d8efe 0xec0e1807305fe 0x58644686d102fa))) (q (q (w 0x61c45183630915 0x228c2d3800882c7 0x51c20886d282cb 0xae42224147800e) (w 0x63c3bb899882e3 0x2fa46ca4173809a 0x1dfc487861108ee 0x2060408b8a82eb)) (q (w 0x1152031c4f100c5 0x73c3ef41798322 0x64611587de831f 0x1f7a0cac2290fbd) (w 0x7743ef419983b2 0x76614a87de839f 0xa720eec25d0461 0x89c3ef41f584ba)))))))) (q (q (q (q (q (q (q (w 0x74e0e987de8403 0x1f7a10cc2930fbd 0x1b643ef422784d2 0x8ae46487de8453) (w 0x1f7a117cac70fbd 0x17fc3ef42319486 0x91e12e8a1c8473 0x1f7a125cb4b0fbd)) (q (w 0x2b543ef42559692 0x96e5c387de84b3 0x1f7a0edc1db0fbd 0x2d9c3ef4269977e) (w 0xa564be87de8527 0x1f7a14bc9230fbd 0x2e9c3ef429d9722 0xaa612e8c1a8543))) (q (q (w 0x1f7a155cca50fbd 0x97431b42ad92e2 0xae668387de856f 0x1f7a168c9450fbd) (w 0x97402242d39556 0xb5e5f387de808b 0x1f7a16cccfd0fbd 0x18ec3ef42ed9446)) (q (w 0xc0612e897e85f7 0x294a191cb650fbd 0xc1c3ef432584ba 0xca612e8bae860f) (w 0x1f7a199c5750fbd 0x87c3ef433d955a 0xcfe12e89a0843f 0x1f7a1a4c5d70fbd)))) (q (q (q (w 0x26dc3ef435f9b3a 0xd8e20d87de86c3 0x1f7a1bbc25d0c29 0x2d7c3ef437b9a76) (w 0xe1e4bb87de86ff 0x1f7a1cacb350fbd 0x25443ef426d84da 0xe6e61a87de872f)) (q (w 0x1f7a11bc25d046d 0x2abc3ef425d988a 0x6a60d487de873b 0x1f7a1cfc5e30fbd) (w 0x1c343ef43a596c6 0x72e0e587de874f 0x1f7a1d4cbcb0fbd 0x169c3ef42c7858e))) (q (q (w 0x7460e887de875f 0x1f7a0ffc1ff0fbd 0x7a43ef41e183c2 0xec66ab87de83d3) (w 0x1f7a041c0830fbd 0xfdc3ef43b387f6 0x4b609687de876f 0x1f7a1bac3750fbd)) (q (w 0x5943ef416382c6 0x85610a87de82cb 0x2c7a1dec02f101d 0x2e2200ec091003a) (w 0x2ac0048dbb01ca 0x6340c381890192 0x2c3e84091877a 0x9d44ba88b48157))))) (q (q (q (q (w 0x318462e80690da2 0xf163fc82b305e2 0x16e41f58d5d142d 0x81c1c485b30b6e) (w 0x60408c80b51156 0x1d2c39084fd0192 0x30ec44e8c61113e 0xacc1de83170ab6)) (q (w 0x2ac0b883c50ff2 0x6e418a417185e2 0x1b4458683c998ca 0xf5618b83cf98c2) (w 0xc5c1788077079d 0xc5c44f80c9149e 0x5c405587f90566 0x111401782f682e3))) (q (q (w 0x99a0b8c17105e2 0x164360820904f2 0x1660e1858118c2 0xa24142835702d1) (w 0x30ec62e8c3f0ec6 0x8264278169862e 0x1fe40b886571056 0x209c5f0882a84cf)) (q (w 0xbc0b288a51716 0x2ac1788267031a 0x1644154279862e 0x9e413383bd104e) (w 0x99e3fc81710b3e 0x99a104c2090ff1 0x2294696427985ee 0x8560c6821502ca)))) (q (q (q (w 0x85441380911009 0x99c1d785cf04f2 0x2012048c2f10156 0x5e210ac827193a) (w 0x2e6417e428988d6 0x1b445a681fb03fa 0x6dc6d28c610afe 0x34b40ce81c3022e)) (q (w 0xd40b88289104e 0x63404880450aa2 0x99c13c802f14e2 0x1dfc26f8214822f) (w 0x1142a88317022e 0x9e41de82670122 0x1fe4620882e8123 0x21d208bc091062e))) (q (q (w 0x2e2c17e84db01c6 0x5940c488a50192 0xef4017818d05e2 0x1c5463086d1062e) (w 0x2c3402c40e3913a 0x38c413882b1636 0x167c1788c610da2 0x45c3fc8317077a)) (q (w 0x281c10740598156 0x70c17e80c901ba 0x1eac13d8c610da2 0x6720b2c31701c7) (w 0x22941ce8009121a 0x11ac5ed4171831a 0x61c402897311d2 0x31f45c58dbb0096)))))) (q (q (q (q (q (w 0xebc0b884b71a5a 0xef4017818d05e2 0x20bc1ae8165104e 0x6341de87f9104e) (w 0x16404880ab022e 0x33c4c087a480b3 0x1e440dc82fd0192 0x319413a828b12e6)) (q (w 0x1af2048cc610da2 0x3411d821b0136 0x2c3417c82fd007a 0xa0469a81c3112a) (w 0x6344eb81ca807b 0x45e0648180819f 0x16cc1f585b90d25 0x17d414a41718b6e))) (q (q (w 0x5cc53289f50b62 0x12c09641738816 0x72e1ea87f8825b 0xd641ab81e7023d) (w 0x1b4461f8c65161a 0x47e18b82b318c2 0x1f42051c0a3159d 0x8a20f3c0590222)) (q (w 0x13e02781910576 0x72c0f380cf0ff1 0x1a0c01d80b4819f 0x2c3463981af04ca) (w 0x37406a835906ae 0x227c1de87ab0da2 0x362414082b318c2 0xbc445f87d70f92)))) (q (q (q (w 0x79e4e5882a8323 0x99405a41fb819e 0x32458681810232 0xacc630889f0da2) (w 0x33c0c887f90303 0xc5c0fd80590222 0x7ee20586d28323 0x1b4427e8427116d)) (q (w 0x54a0fec35d0dd6 0x1fe461d86e302ae 0x6043e841538322 0x16408887f9062e) (w 0x1f6a067c153019e 0x446630818103fa 0x1c20a9c1a5162d 0x33c2014071982a))) (q (q (w 0x24c463405980b2 0x115c495835b0a22 0x46409a8023111e 0x32430c818b0012) (w 0x13426a81b905fe 0x243c63086d109f6 0x110415980590efe 0x84273829e8127)) (q (w 0x9fc05a81190316 0xbc4049825d040e 0xd5c4c2409380b2 0x30fc0e3809d050a) (w 0x1b445868bed18ca 0x30ec371801718c2 0x1a9c41588050656 0x20a403485530c22))))) (q (q (q (q (w 0x21fc3bf890f05e2 0x16404982b318be 0x14a034c7f90156 0x2a2029c119026a) (w 0x7bc6a4861107d6 0x14c54d882f10f2 0x317c43f877f121e 0x1fe415980ab00b2)) (q (w 0x754063405380d2 0x25cc4a38b0702de 0x3cc11880510092 0xbfc14f83b70372) (w 0x318c51f80c90042 0x4641aa87c50316 0x81c13f80b50672 0x13f436882f104ba))) (q (q (w 0xacc055805918c2 0x12602980690ff2 0x14c02485290111 0x317c43f87f900d2) (w 0x324193404980b2 0x6340c481870232 0x2ac02487f900a7 0x1a623688328093)) (q (w 0x70c64a83851619 0x2932044c2b30216 0x134c4c3861105aa 0x161406e80d519ea) (w 0x1ffc09e81c3112e 0x1fec642878b0ffa 0x137c63086c105e2 0x12402c877f121e)))) (q (q (q (w 0x20c418b803c8127 0x1b0461d86e31072 0x12402c8c610da2 0x46408b8b948153) (w 0x8443ca808906fa 0xf141de80930152 0x318436886c105e2 0x24461840498092)) (q (w 0xbc411e8b010f92 0x47a044c7ff0092 0x22602480890abe 0x14c024823d0fa1) (w 0x22604480498ff2 0x24641c828109fd 0x222049c49b19fd 0x2f424d408983ce))) (q (q (w 0x14ec67f816b096a 0x12602480888153 0x324044c0ef0e69 0x12432b8208818f) (w 0xc5c04440cf9056 0x32402c8c610da2 0x1f440c681870312 0x356067800b0113)) (q (w 0x84417882810a79 0x16441487f901aa 0x5941c48c9481df 0x3543e880ef1066) (w 0x33c0c683bd1052 0x2c3fc8c610d82 0x33e024840300b2 0xc5c5238bb102d1))))))) (q (q (q (q (q (q (w 0x30ec37183030092 0x100c06787f905e2 0x31c0c340d58092 0x6343e883170312) (w 0x2c06a8c610da2 0x213c2f540c780b2 0x31c61d874b1056 0x1242018059019e)) (q (w 0x3740e082fc8093 0x11ac00e8454818f 0x14c0e5401d9806 0x93a029c0ab0ff2) (w 0x4c400487a90342 0x7dc2fd80c90bb2 0x78c56c805505fa 0x1ccc4b982a10372))) (q (q (w 0x3174368835504ea 0xd402c8c61187e 0x2ac1d6880f0806 0xc5c178804900a6) (w 0x2d446b640558676 0x1f442018189030e 0x1641788055031a 0x14c024800b006a)) (q (w 0xdbc0e18d1c80a7 0x68c50340558ff6 0x32412f8d39016a 0xbc402a8bed161a) (w 0x30fc43380ab0cae 0x9dc63086d1062e 0x5540298c5d04f6 0x9ac299809280ab)))) (q (q (q (w 0x2c52049c6411036 0x24c40d8537082a 0x26409586790072 0x2adc0d780b50232) (w 0x2fb458681c104be 0x2ac02a87f906ae 0x9ec13b8c610da2 0x30fc1aa805318ba)) (q (w 0x35d402c83170092 0xe661d86e3062e 0x1e5c01881a30039 0x14c18b88670156) (w 0x7662e82750092 0x2c6c4028071156d 0xbc400e83ad101e 0xd5c63086d118ba))) (q (q (w 0x30fc02980390ff2 0x35d401c8403062e 0x7618b8c3b0dc6 0xef40c68165104d) (w 0xe41c4853c8073 0x2ac3fc821105e2 0x14c02c801d1052 0x1fe40c084028073)) (q (w 0x7405583170072 0xe6417801d80a6 0x1fe461d86e31662 0x14e00580890093) (w 0xbf4006803b0cf1 0x70c56182b1156e 0xd741798b33163a 0xbc44178827117e))))) (q (q (q (q (w 0x84463084fd0da2 0xef40c680e28077 0xd74179838b104e 0x1fe4029803b0072) (w 0x164414801d0016 0x277c12240398092 0x104063844c8077 0x2b0c343872f0aaa)) (q (w 0xd7458e827704f6 0x844088882f05e6 0xe42af83170ff2 0x318427e86d10016) (w 0x20a402983bd003a 0x20a00ec04900b2 0x1d0c0cc826905d2 0x57c097866f0012))) (q (q (w 0xe60c5818902ba 0x299433d80870909 0xe5c0c4840b0206 0xfac3c28d5c8083) (w 0x1040a8867b1036 0xd24322880f0072 0x4642ad836312f2 0x743f583970316)) (q (w 0x743f540398156 0x9540ea80828083 0x4bc0048199090a 0x1260c581890346) (w 0xe5c02487c50c5d 0x69c3e882d10082 0xe62ad800b0072 0x135422b840d01a5)))) (q (q (q (w 0x5b42b281b90746 0x209c43c8829109e 0xe43bf84df1056 0x12600e82708073) (w 0x190c02040398072 0x357201cc03900a7 0x243c44e8721066e 0x120462f887f0efe)) (q (w 0x263c30c800880ab 0xe5c0c44059809a 0x20e4b1818680e3 0x21e017818d02c6) (w 0x46413a84af1a7d 0x9cc3fc8467040e 0x173c0bc868b0316 0x2ac2ad8041072e))) (q (q (w 0x15441440898072 0xfac3fc88791036 0x1914042880f0cf6 0x22402ac08500b2) (w 0xe2042c0ab0082 0x4543dd408982e6 0x24097882f1036 0x203c1cb818b009e)) (q (w 0x156c05580890ff2 0x1c42027c041010a 0x96c4128b7d0902 0x81c5c580371572) (w 0x5444c4827518c6 0x1214164838106f6 0x203c3fc804f0332 0x21404481190072)))))) (q (q (q (q (q (w 0x2ac1cb818b0ab6 0x15402086450082 0x1042bc80ab0082 0x1f4201bc0410c86) (w 0x2aa01cc18d00e2 0xdc3f58039010e 0x1fac321800b003a 0x1d2c066400b803a)) (q (w 0xf4c01bcd891876 0xde01b87788073 0x20ac4138c710241 0x167c61d874b0ff2) (w 0x263c0c4404f8016 0x2f040208055831a 0x13e027802f0156 0x8443be845914c1))) (q (q (w 0x20a414088871372 0x1fe4415882710f2 0x2c3bf84df009e 0x36245a78cf4809f) (w 0x104027857880e3 0xc7c13b8dc2809f 0x292c55a88f70ee2 0x216417835d148e)) (q (w 0x167c2f2855b056e 0x1b8c0058579010f 0x1fe40278c3b0ede 0x1df42bc40898082) (w 0x844322867b07d6 0x2243fc8829104e 0x2c2a049c00b0082 0x19418e8359017e)))) (q (q (q (w 0x2c462b82111a9a 0x2be441388290f2e 0x3d40c5811908d6 0x104049804f0156) (w 0x1963fc800b0112 0x8c09a8d630635 0x1942298455082e 0x46416485791526)) (q (w 0x13c05580f50316 0x30ec37180930006 0x1040448c6109fa 0x4643fc813b0ff2) (w 0x2c04480f50316 0x2e04980410156 0x1fac055808300a9 0x74005818d005e))) (q (q (w 0x31f2005c0410c86 0x13e0c68023938a 0x239a02ac1a51389 0x6344fd804f153a) (w 0x19600e874e809f 0x1545c489350f51 0x15622f884f0f2e 0x201400e87eb0c86)) (q (w 0x203c61d87630e96 0x2c055882b00ca 0x1f1450687f880cb 0x62c08c8143078e) (w 0x6f44c780090856 0x60c103855b0016 0x2ac4b980410332 0xc22041c0650096))))) (q (q (q (q (w 0x25cc12582330666 0x23a451f408980ca 0x263c10f8ba28127 0x66415588f30316) (w 0x60c025808912e6 0x1f1431780ab00ca 0x66404180890126 0x60c02589730082)) (q (w 0x62a041c0650156 0x263c0ec81b703be 0xf1c46683b300f6 0x2ac005824b0b9e) (w 0x1ab432f407b80ca 0x188c55a831f0506 0x1e5c1c8832f0a5a 0x1fe43dd882f1aea))) (q (q (w 0x179461d86e30ede 0x10464387c500ca 0xd7431180ea8113 0x19143fc882f0f52) (w 0x167c03d80890082 0x2ac04180410ab6 0x34cc359801280f7 0x20a43cb835b063e)) (q (w 0x20143dd88271aea 0x74322880f0ff2 0x1e044388c3b0dc6 0x4e0208c870016) (w 0x1ea41ba819b0f75 0x10403285370ff2 0x4c0058c3b0dc6 0x226055808300f6)))) (q (q (q (w 0x9d41dd85b903b5 0xfcc63282070b4a 0x206c41483210b2a 0x201441388790f52) (w 0x10403280130112 0x1e043a880ab0106 0x1ec030807b0016 0x10618e82408027)) (q (w 0x1942f280850ff1 0x11461d876f0dc6 0x4c2ad80650b3e 0x35d402089e4808b) (w 0x1fe432b8b150f76 0x2af4252839880c3 0xd74330860b0862 0x20bc09c862313fe))) (q (q (w 0x16ac1f583ef00c2 0x21e44148b7f0422 0x1b8c3fc8805104e 0x21c461d876f0ec6) (w 0x1dfc48787810ea2 0x2ac00980450016 0x21e466b8828808b 0x1fe4402881b010e)) (q (w 0x30ec3b786e300ca 0x11400587810ea2 0x33aa005c0530026 0x31ec0c68d2d13f6) (w 0x2c3f580ab01e2 0x8c0554013803a 0x2c00e87eb031a 0xcc4005c0490026))))))))) (q (q (q (q (q (q (q (q (w 0x761d8800a8027 0x1b8c011c6a70f3d 0x2a7c022c00b1876 0x6542ad839f1582) (w 0x2a7c01140498016 0x30ec37181951582 0x2a7c62b40238016 0xd541ca813f04ea)) (q (w 0x2c0ca834b06a6 0x8c2cb839e80a7 0x8e005804900a6 0x8c2ad81e91359) (w 0x8e01185790016 0x2822024c0c50015 0xda46ca842106ca 0x29ec3b08c6b00a7))) (q (q (w 0x20cc3e0883900d2 0x21c461d86e30fe2 0x177433a40618f02 0x14ec67f88eb0dc2) (w 0x2c09f83791432 0x2a9c5528c6a80cb 0x30ec3b186e30fd6 0x33fc50a8a7280d3)) (q (w 0xde41018a190a76 0x1a203dc00b027e 0x1a6005808b0046 0x1a454f806500f5) (w 0x21740b640658046 0x2c8c18b87ed0fde 0x21c461d86e30166 0x2b04034ca9f0f02)))) (q (q (q (w 0x196005802300ca 0x20f425d83171621 0x1ee61d87630fde 0x1d82041c02f0889) (w 0x81c03d88271536 0x6e40b684b8810b 0xd541a7813f1312 0x21c461d86e3051a)) (q (w 0x8c042807b0f02 0x2c0328445005e 0x21c59180b2810f 0x30ec3718445005e) (w 0x1960328023010a 0x2a042c38d0fb5 0xafc0054087857a 0x24e1b9800a8113))) (q (q (w 0x2a04cc3710015 0x65400540ab844a 0x2fe2c5800a816b 0x2a062c14d0015) (w 0x4fc00540c78296 0x34e0a4800a819f 0x2a06ac1450015 0x4cc00540dd868e)) (q (w 0x3ae0a0800a81c7 0x2a077c1370015 0xd3c00540f18696 0x3d61a8800a81e7) (w 0x2a081c34d0015 0xd4c005410b86f2 0x456162800a8223 0x2a045c08b0015))))) (q (q (q (q (w 0xb0c00541178402 0x4ae1a0800a823f 0x2a097c3450015 0x8e40054131922e) (w 0x4d6123800a8267 0x2a09bc013042d 0x2cf400541399212 0x4f612c800a8277)) (q (w 0x2a09fc9ad0015 0x2dec005408f811e 0x50e560800a8283 0x2a0a2cb430015) (w 0x2d04005414997a6 0x5360098c1e8297 0x2a0a8cbef0015 0xab4005415d9856))) (q (q (w 0x58e2a2800a82bf 0x2a0b2ccbd0015 0xb4c00541698446 0x5be16c800a82d7) (w 0x2a0b9c2fb0015 0xc0400541799306 0x626183800a8303 0x2a0c8cce50015)) (q (w 0xcf400541958c7a 0x68e490800a8337 0x2a0decd170015 0xcfc00541c797be) (w 0x7560098d988397 0x2a0edc35f0015 0x10c00541df8832 0x78e1bb800a8087)))) (q (q (q (w 0x2a056c0ad0015 0x1a2400541e79b7e 0x7de50c800a83df 0x184a0fec9bf0015) (w 0x9b400542018026 0x82634c800a8407 0x2a107ca1f0015 0x6a400542118bc2)) (q (w 0x8561cf800a8353 0x2a00dc01b0015 0x2afc0054217874a 0x87e24c800a8437) (w 0x2a111c3a70015 0x29c0054225922a 0x8a61d4800a814f 0x2a118c2c70015))) (q (q (w 0x7fc00541d183a2 0x8ce137800a83ff 0x2a05dc0bb0015 0x33c400541e983d2) (w 0x406080800a8473 0x2a0e6c1cd0015 0x10ec005423d886e 0x916247800a8483)) (q (w 0x2a11ac0130469 0x4c106400b919e 0x6fe00981be841b 0x1a0208ec0130239) (w 0x4c0b042478026 0x58611581b68027 0x26c04e8b570c21 0x23c0b0409b81a2)))))) (q (q (q (q (q (w 0x1be408c808f8436 0x2bc42cd867481a3 0x7dc29d88eb19fe 0x9220b0c0cf0216) (w 0x1fac35387bb0402 0x1943e88c6102c2 0x36c10642018046 0x209c353882f0df2)) (q (w 0x1f44630888d0fd6 0x80403283ad101e 0x83610c88d48403 0x209c40280b90df1) (w 0x31843f5888d0fa2 0x19410083ad101e 0x1fac06887d08173 0x318444683ad101e))) (q (q (w 0x50a05cc0b900ca 0x1182068ca9f02c2 0x16a431484ef083a 0x2a9c0fc8be1110a) (w 0x1a9c417884f1536 0x1d4441587d1104e 0xef461d87810ec6 0x2e406884411052)) (q (w 0x196103802300ca 0x209c35389971809 0xef463086d10fa2 0x19603280b90fd6) (w 0xeac3aa80db092d 0x209c40280cf0fa2 0x1fac1de8117153e 0x19603280b90046)))) (q (q (q (w 0xa9c068c317113d 0x33c3e8811101b6 0x1fac1de8065153e 0x191400d40658172) (w 0xc3400f830a8173 0xd541f58c3f0a3e 0x1b2c0818d950372 0x31c414884f10f2)) (q (w 0x15e405c82250472 0x50e08b82071056 0x20a44138c491765 0x20142bc878110e2) (w 0x19441580230286 0x2406381108287 0x58602680b90472 0x5b44dc81b901f5))) (q (q (w 0x209c414884f10f2 0x1e0443887510fa2 0x50c0b085791056 0x15e207dc02300ca) (w 0x40c4178355066a 0x2a7c067882b03ee 0x201410381608287 0x4542a98c4902ea)) (q (w 0x20a44158143054e 0x1e044388a9f019e 0x19407d8827077a 0xc5462b40238046) (w 0x3ee3538c3e80cb 0x10540ec8b530a35 0x2d40498537036e 0xd5407d4115822e))))) (q (q (q (q (w 0x14a0fbc1030287 0x1eec3b088e114f6 0x20a4353887901f6 0x1b8c43887eb104e) (w 0x7dc0678c3b0f02 0x2d410380230bca 0x1fac37c87d080a7 0x7dc08c8c61111a)) (q (w 0x14e02983ad101e 0x81c414887902e9 0x14c06e82a7016a 0x5cc1cd88d482eb) (w 0x4ac0ba80bf0112 0x8c08b805301ba 0x37662987ea80a7 0x22b2029c0530d52))) (q (q (w 0x8c05a81758306 0x1d541d584968307 0x1f4406d812d100a 0x22b441380cf05da) (w 0x1fac0c18197153e 0x14e0118053077a 0x654101855b03d1 0xc2a0c1c0b50336)) (q (w 0x51400482170332 0x524078815d0706 0x31406386a90e7a 0x2d415c81c70306) (w 0x54416b81b68307 0x2e40b0808b0472 0x63c5d14195809a 0x584045819512e6)))) (q (q (q (w 0x58602980230306 0x9d402588ad18ad 0x2e40b5835502c2 0x12c20b0c02300a6) (w 0x45c08a84150296 0x79c1dd414b8a6e 0x60c12586450296 0x656242822482d7)) (q (w 0x2e8c057818f0615 0x1914258811f0346 0x5ac0c1808b022e 0x21e40ad882e815f) (w 0x5ac0578111054e 0x2be0c1877f121e 0x7640a487a10205 0x15e405782750e7a))) (q (q (w 0x11dc25f882e815f 0x12c2a9875502d6 0x2a7c456882705da 0x15e40578829032e) (w 0x14c011818302c2 0x31c0ca86a8823f 0x24ea0adc053023e 0x3194186830b0192)) (q (w 0x33c54f8119044e 0x1cf40a48275023e 0x14c011815b03b2 0x56c0ec873d0482) (w 0x1eea011c02300a6 0x8c41787d11b82 0x47c067815b04ea 0x59c444808c8047))))))) (q (q (q (q (q (q (w 0x305c01680c105be 0xe3c271830d0f46 0x5441aa8061036e 0x4cc32b81030016) (w 0x22c1038c610dd6 0x14e043861e805b 0x124045802d0256 0x1240998bad044a)) (q (w 0x310c4b9402d8046 0xb40178bac80c3 0x8c024813300c2 0x22c0298224805b) (w 0x20342758a6c80a7 0xf04165880f05c2 0xd540818053000a 0x18241c98c57061a))) (q (q (w 0x318444e87150dd6 0x25641d18b9304ea 0x4cc0118049005a 0x42c50280a6805b) (w 0x2e4c016818d153e 0xb601180490266 0xb4079810b00d1 0x165440d402d8092)) (q (w 0x81c4148805104e 0xb409e87810ea2 0xb601181330ab6 0x3cc0858a9f0285) (w 0xe343f9402d805a 0x333455340538fda 0x3ca034cc3b0ec6 0xb4034408d86aa)))) (q (q (q (w 0x42c1068172805b 0x1a654f88ad0446 0x20ac35383c903a9 0x1a601680690fd6) (w 0x81400b82db1309 0x1fac07d80ff00de 0x30663086eb104e 0x221422c81df08a5)) (q (w 0x20a4415884f105e 0xb4011808f016a 0x2d4574402d80d2 0x50c07940ff840e) (w 0x13b42c6865e823f 0xc646dd83110c96 0x47c1de80db134e 0x3cc0888355054e))) (q (q (w 0x1b443b1876f01fe 0x20144178c611876 0x1fac41587d1104e 0xb60118069005a) (w 0x1f1a034c9a30279 0xb8c07840ff98ba 0xf040ae850f075a 0x740218863000a)) (q (w 0x319200ec0b50802 0x256435383a30236 0x32406d880f003a 0x1e04065899b10e2) (w 0x1f443f581190046 0x2a9a00ec1a9104e 0x1d8c06d880f0e9a 0x744178c3b1336))))) (q (q (q (q (w 0x20ac3f5802d0232 0x514086401d8fa2 0xb9a065c0b5042e 0x25645f0802109d6) (w 0x8340db80c30196 0x1a9c0b2815f0052 0x6340cb8a9f115a 0x20ac01681a9003a)) (q (w 0x30200ec023104e 0x1d8c1c98aa7050a 0x318461d86a70dd6 0x206c415882917ee) (w 0x6e409f4029900a 0x15443c088710ace 0x213c413802900d2 0x2240db40299056))) (q (q (w 0x88402180f10ab6 0xb32044c0b500d2 0x2244148bf700fe 0x2a7c45681930216) (w 0x209c3e881190cae 0x2261de88051036 0xa4044800f105d 0x213c40d801d100a)) (q (w 0x46441587d1104e 0x8d2007c023005a 0x760378075040a 0x3c05a81750089) (w 0xeb44d3880e8053 0x16e404a8761048e 0x18464182070012 0x1b4413a82870166)))) (q (q (q (w 0x31741aa823f0dd6 0x20a43cb80fb18c2 0x1fac3e888270d4e 0xa409681a90046) (w 0xa745d1402d801e 0x8a462e82750ef6 0x2ce15381028113 0xa401680890fd5)) (q (w 0x3c09688ad001e 0xd9c08e8128805b 0x16e406d8c83105e 0x4dc2ca8da7037e) (w 0x1d40378275047e 0x814368875118ba 0x31843c086a706aa 0x201441480fb17ee))) (q (q (w 0x1fac3e888271036 0xa4016800f0046 0x1c840bb8242801f 0x20143e8889d0e0e) (w 0x3c41488271036 0x3e0118029005a 0x156c10a804302b9 0x5c4240880e8053)) (q (w 0x76c41789410c8a 0x59407883550052 0x2e41b1816f0472 0x206c2ad80b5001e) (w 0x1a402440298046 0x15e4011855b0052 0x2e45d64029801e 0x45c1c38110805b)))))) (q (q (q (q (q (w 0x203c64082a7005a 0x209c3bf890f0c8a 0x8c01488291036 0xef400e402d801e) (w 0x21e45fb880500fe 0x1f44413881b1052 0xa401687810ea2 0x3e00785790046)) (q (w 0x764ed8a8108a9 0x8e00781d10889 0xa4c60982750c11 0x62c00f8211017e) (w 0x34c0248559009a 0x1ea2014c00f0046 0xd5412882311826 0x203c3bf80fb0e26))) (q (q (w 0x1fac007802303a2 0x209c40283ab0047 0x34c0e8880f0052 0x3c06989af001e) (w 0x2eb406e80608053 0xa400781d10352 0x2e743d4402d808a 0x1c54098879704a2)) (q (w 0xeac44e802300fa 0x206c41488050d4e 0x74440787eb104e 0x1140168029001e) (w 0x61c45281308047 0x634014c17918fa 0x8e0078023005b 0x203c3a5876300a9)))) (q (q (q (w 0x20ac4028c3b03a2 0x7f40698059015e 0x1e9a021c023001e 0x62c06480e71716) (w 0x15e440d880f0262 0x2932022c1d10172 0x12043c185650c92 0x1e042bc855310e2)) (q (w 0x209c1d5881b1052 0x20140c48049901e 0x3c0e88043008a 0x3c011804f0046) (w 0x1f4c04287d4801f 0x1fbc02987f08047 0x8e01187d68087 0x1fbc3f983350fe1))) (q (q (w 0x1f6c47087ae808b 0x36a43d7404f917e 0xcd2029c8bf0fb6 0xef441580230176) (w 0x89410681b680ab 0xd5405940598116 0x1a63d080f080c3 0x1be06380c50011)) (q (w 0xe4203ac00d1335 0x1f60e9897304ea 0x6dc0a88c6b0089 0x22c63086eb00fa) (w 0x40c1aa819b001e 0x1fac240850c808b 0x167203ec80f1036 0x11542be83df053a))))) (q (q (q (q (w 0x16203fc1cf0786 0x19454f88ad0132 0x8940818355039e 0x363c5054059801e) (w 0x2c417882b066a 0x20a40cb8a9f017a 0x164022818d0336 0x3c2018c3b0ede)) (q (w 0x3dc3f540458222 0x203c3e88c610da2 0x3c02282a70c82 0x29c2908a0a808b) (w 0x20a454f882f1056 0x16661d876f031a 0xf0c2be822f08a9 0x15c44b94065839e))) (q (q (w 0x22605a808599b2 0x95c19685f70add 0x3c1138a5907fe 0x2d42ae8089016a) (w 0x9fa044c00f008a 0x7ca053c0b5077e 0x1f4406d8317126e 0xd840db81010fd6)) (q (w 0x29c40783550116 0x19411281030112 0x3c1b081b702a2 0x22c02280b50aba) (w 0x6dc0328225010e 0x22c022800f06c2 0x164a044c0b50aba 0x190425840af83b2)))) (q (q (q (w 0x2ee05a8117001e 0x2e2c59481e10e2d 0x89c02580330f46 0xd5433b87eb010a) (w 0x6dc175809905ca 0x203c04580b5015e 0x2ec00281a30926 0x3c3aa811508ee)) (q (w 0x22408b808b008a 0xd840db4085816a 0x1f9a05fc08b02a2 0x31bc060c7f3020e) (w 0x19dc0428641101e 0x22405f810306aa 0x2160078045016a 0x240205fc5910359))) (q (q (w 0x1fa2061c317126e 0x30c3e840c58eae 0x73c05f84cb018a 0x21c33682250b72) (w 0xd840a581b7198a 0x1140078641101e 0x2d42ae808b040e 0x21409582a70112)) (q (w 0x30406d80d08187 0x190440782a70fa2 0x2bc0db80870176 0x214045800f008a) (w 0x21605a80890186 0xd841128101036d 0x2a7c456804b0646 0x114007808b010a)))))))) (q (q (q (q (q (w 0x1160078403011e 0x2164078d830fd5 0x11408c87d10c82 0x3bc54f4087801e) (w 0x1574007807f044a 0x33c54f407f816a 0xef408c82dd0113 0x21c03f889d0e42)) (q (w 0x14a03fc0b5008a 0xd840db86310fee 0x19405f8381101e 0x31c11281cf0c82) (w 0x22c08c800f019e 0x2d42ae8045025e 0x1484174405380fe 0x206c01984810a0a))) (q (q (w 0x1a94076891b0102 0x1fac37c80db0d46 0x4643e8880f0abe 0x22c1b081b7025a) (w 0x3bc02980a71206 0x15740328225014a 0x114007807f016a 0x246c6b8881a8067)) (q (w 0x25043f586f90d46 0x3bc01987d1101e 0x3c03280a7044a 0x2d42ae80450232) (w 0x212019c05300fe 0x11400786410232 0x1943c2864680cb 0x4640078641101e)))) (q (q (q (w 0xcc02980b5008a 0x12c19182248067 0xcc54f88ad01de 0x100c022800f00fe) (w 0xdfc0044033801e 0xdfc0b28a9e8097 0x21c0198045001e 0x100a019c00f0c86)) (q (w 0x3c045804583fe 0x17c07940538066 0x20bc595862e80bf 0x74402f823280cb) (w 0x100c007803300a6 0x22c0254053801e 0xcc07580d5001e 0xcc0078053008a))) (q (q (w 0x8cc0458296808b 0x3c022803303a2 0x337a007c00f0806 0x1fcc41b883d1762) (w 0x2a7c1e9800e8067 0x1da022c3550216 0x186c2dc85ad0686 0x12e0078c3b0e96)) (q (w 0x362418b80390fd9 0xf8c022804a8073 0x209a025c00f0212 0x1afc1038281112a) (w 0x14e3f5800f0f02 0x1f5c69e8b231809 0xef43f5805300bf 0x3c3bf86cd0096))))) (q (q (q (q (w 0x186c126861e8097 0xbba022c04b008a 0x12e1408cf5112a 0x1e0435f87eb195a) (w 0x14e007855b034e 0x1c0c63a84f90355 0x1a1c0d7806d0c46 0x33d41b5836712c2)) (q (w 0x1e0435f83d30072 0x42403b844107c6 0x2e540bb805a80ff 0x33d444a89610fa6) (w 0xef43c086bf0502 0x1fac02f800f0fd6 0x1dfc366807f077a 0x2ac0db81e500a6))) (q (q (w 0x14e103800f0b3e 0x10c02dc9cb07c5 0x15401940238046 0x21c403d80431056) (w 0x8c3bf86cd0f02 0x1141038053001e 0xce01c83e28047 0x8c007808d07a5)) (q (w 0x209c353803c8047 0x1afc36687eb001e 0x30ec3c0877f0dc6 0x209c4278cde8073) (w 0x1b3402f8039001e 0x1fac3c0877f10e2 0x8e0078023077a 0x53201cc2a701e9)))) (q (q (q (w 0x11611d803d8d6e 0x14e40e8abb035d 0x20dc0d3899b06d6 0x2c2c44a804b020a) (w 0xc3c37180170ef2 0x30ec14080731b12 0x532025c7810d7e 0x1aec55e8c5706d6)) (q (w 0xfac102800118ea 0x69c541882113f2 0x167c656807300da 0x1f5c033879d1082) (w 0x2a2000c7810d7e 0x63454f81970216 0x8743b54055805e 0x315c37182751956))) (w 0xd542ad800f1876 0x17e01185cf0c36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,41875550227429854999984184531039338528),(5,139100167577754),(7,46),(9,1072090532207275337998464704534),(11,1441214006856851488),(12,222656137936902),(13,117661637206151),(14,886441239347352598669689675874),(15,14161666199),(17,72544035498905755708506227),(18,113811735502881),(19,1693492006074777656),(20,10738720801),(21,527426233476203905599208038538),(22,1302561),(23,1761313),(24,118208171581585),(25,594280738806783720590466613279),(26,139104395567159),(27,4575301495318890536992),(28,103365502779443),(29,37783064406563713448386600),(30,747747822181267056001584267302),(32,4575283464424619647023),(33,623994323983120690773282439210),(34,6125550162029170395355732733394982),(35,1917101),(36,8634112174271495594063),(37,23021327197289189431321220744708771696280512757791),(38,14698537099),(39,96723363547925487659778078),(41,4665493981526539683044809479774214),(42,9335038876487181557793),(44,5111761502068175172336184351154209),(45,8855256840752490348575),(46,63229100089351),(47,5132031531062286799406669667131424),(48,10335264819),(49,63227757518873),(50,138553096110195),(52,97867943772192),(55,14698111110),(56,747771098652333547634081218592),(58,17594266632199),(59,8855473096556791848992),(62,8043744286520898011167),(65,126456051949601),(68,120407127711777),(72,96722921060268090038018080),(73,16980091061),(75,100065222189088),(76,12685058205),(77,916146359717950851494646571027),(81,581901642010817710317032857633),(85,15772000427),(86,12617703571),(88,79168595681312),(89,12617728051),(91,4422102624257213091369524367876211),(92,13893034119),(99,14698111123),(102,111225750706041202963619897),(103,14698127515),(105,14698143899),(106,10671579275),(107,23576710133417695275835402),(113,10671595675),(117,10671579283),(120,12617924778),(122,103366039781530),(127,819741996821512222),(130,247724370401951767),(132,8855256897377339179038),(135,30830486416546749686562822),(137,131956831027247),(144,111225750706041202963505184),(146,1751930493697449994),(151,12684976283),(152,10671579270),(154,9335106441476708581423),(156,10738720907),(157,10671562899),(160,120960977617053),(163,8670956120620299018355),(167,2332742040212813377453618920415254),(169,64684246689392452439253131),(171,11807055750386759950368),(172,53337808909400814550790875937740398618),(177,1085496714423672977),(178,10537361542),(180,1139511322314227851),(182,13208386732862775025702),(190,1288047087694594070),(191,1085497268072161425),(192,1053940179675463727),(194,824246703410593945),(200,129207784521867),(203,10604445729),(206,10470162465),(207,1441182120482643985),(211,9298240006267967594703),(214,8560329705973458714759),(222,100616723710103),(226,31131758528153741401669642),(228,4611897705204140883974),(229,1053945678844493871),(230,8670816491989286207622),(238,1053936882281431087),(241,1053962723153567791),(245,14906410396426915143712),(246,16624648679265192862998538),(247,8670789457197181001843),(248,940945655644502052919950630969),(250,797231703320035375),(253,71032472540147878844317811),(258,409868250168680467),(260,819748601005752435),(263,132506923581613),(269,12148097178),(270,76473450479735144071774323),(271,8080520681630714650758),(278,9335137998014544150709),(283,76473450479729094610018351),(284,100617327558790),(286,1139543212648317067),(290,139100503122067),(297,1040445326933696657),(318,11437499269896189689875),(327,1053962173397303322),(328,1085497266797142220),(332,104580127104886313314869274),(337,4575211411229903487004),(338,1139543212648005808),(340,72543223797119520225722415),(343,307043890308155370335036063782),(352,47834259308566),(356,132505044328583),(357,819754100241612915),(369,9335043393282626437235),(378,104580717454794300018548762),(379,1139543212646916128),(386,1139543212312625357),(402,797231153564221487),(404,70730646913613844368941103),(410,563013182924087356),(470,1761394),(474,1085485721588998279),(478,704545),(483,9335137998015014060238),(496,103916063883296),(497,8855256872088571740191),(500,100063141814304),(513,1892466),(521,995415378242396298),(542,103371201321320822661120055),(546,126458199982195),(562,311),(603,83568722632727),(604,1135033560404377661),(610,563013181917323351),(616,1134993975368638494),(623,3449191),(641,26297162157928485549760538),(645,1558295504352788506),(658,93700237342093589631852566),(685,15436898419),(700,1499250),(781,1139540460714754163),(782,65289410557456870878118033),(792,76473450407667105478910067),(827,819741997626818590),(829,1035945575932575878),(837,1139543212648317098),(839,3514655),(851,1491001),(863,3481903),(864,3547439),(865,13893156939),(870,3449143),(872,3547447),(873,8080637785666051260531),(874,114363102093451),(878,118208171557011),(885,3547457),(892,10551929453568162258970),(906,3514711),(910,13356005721448725102666),(912,3514715),(927,819734300642893855),(936,3481963),(944,517973337956999210),(946,68727194976312),(956,62126433886240),(959,420),(960,424),(977,12215058489),(979,517963990832963606),(1008,100615985512595),(1069,8892393607397057691680),(1075,30789479956497),(1080,3481959),(1081,517972787932479526),(1083,63779258556504),(1084,128658296430691),(1087,3416427),(1088,13893214406),(1091,62129319837744),(1094,3547423),(1098,11142297321521979711530),(1099,13208332681418425950255),(1100,1441214006924009504),(1102,428),(1110,10604380193),(1113,118209782210714),(1114,170427993702438),(1119,100066161795102),(1126,1139543212648317130),(1159,3449203),(1160,1859767),(1170,8486484121853924925523),(1176,8633787858466026315806),(1179,119857236664347),(1184,138553096110173),(1195,127007553347719),(1218,1918659564040838266886),(1219,32340684347767820887670790),(1223,100615985488010),(1226,1666400589322010674),(1229,17594266632214),(1233,129207784136843),(1239,10671570977),(1241,113813010128967),(1244,1612350795918622790),(1253,62126098341920),(1258,120410483581133),(1276,9298240006267967471818),(1306,9298244509318174605513),(1310,121510733349021),(1330,129207314809039),(1331,1058466323519627468),(1335,986399382491603098),(1341,1612345298024587305),(1345,129206509478033),(1346,132505044304017),(1359,10604478497),(1364,118208171556999),(1369,927841589400092719),(1371,213308745850927),(1374,222104838873135),(1397,98416425255046),(1404,114912857038895),(1413,26391433527334),(1421,126456051392551),(1428,12617969311018801094687),(1429,10470006845),(1430,16912711741),(1451,8634112154473641828406),(1460,1139540462124204220),(1466,1139544862318485692),(1477,14362542169),(1486,87421443252359),(1487,129207314800794),(1498,114363102445643),(1504,1058472370632253579),(1505,12618554848791562485782),(1525,114363102224523),(1538,11437373169657520111647),(1542,13824811039),(1543,13825605679),(1544,1441214007192444960),(1560,1892438),(1565,413),(1567,4026990624),(1578,100615985512583),(1579,4026925088),(1582,3691380768),(1583,416),(1584,432),(1589,175925887426592),(1594,222654258995218),(1600,111829881547431942942285874),(1601,1139543212715114672),(1604,234214121812516882),(1609,1441182120482701329),(1615,65288746528713412862705809),(1621,11806735941475158581280),(1647,108203104088588605979025455),(1658,1360149213027319846),(1659,8671005662968670707846),(1665,824246153520562329),(1678,1396179110094872614),(1683,8634058125027982229642),(1695,9335137998015282348220),(1708,517964540790104090),(1710,12765664862997775466522),(1720,12765664863547799822362),(1732,62126165450784),(1738,58830449360938),(1749,463901001410535466),(1752,7018293144695921571928420030791706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3c03dc26318b9 0x22d415a8c7480ff 0x21ca042cabd0103 0x21444a4087855e) (w 0x1b3468e87810d7e 0x98462e40858efe 0x3222042c0850117 0x23645a8c5d056a)) (q (w 0x1b3403f808f9a3a 0xe3a03fc00f0efe 0x186c1aa8c570082 0x1d846ca85b90842) (w 0x10661d86e30cae 0xe8c03c8a850fcd 0x1e3c02082650ad6 0x1fb45ab87ef00ce))) (q (q (w 0x3c3c0887100fe 0xd54103803880ff 0x24c40e1804105f2 0x1f1c3ea88bf0cee) (w 0x1dfc366807f0fa6 0xe6007802300be 0x70c3bf86cd011d 0x31ac03088b48083)) (q (w 0x1b8c3bf86cd0386 0xea02fc00f1876 0x1d94328803b87a2 0x188c18b8c6b03ca) (w 0x1d8c02f8837036e 0xe42f28c3b0dc6 0x17e2ad8023041e 0x31ac328803b0ca5)))) (q (q (q (w 0xee18b86e30ec6 0x1fa422983eb0409 0x2acc0e48b9f08d6 0x1fcc033878f00e6) (w 0x8c007805f0f8e 0x7b40a7405f8072 0x29ec15782130416 0x21c441e855310e6)) (q (w 0x1b340e18d1d0f02 0x26c0e440618efe 0xbf4039877f121e 0x1dfc3668061062e) (w 0x9ec01d40618386 0x18441b862318ba 0x23e0078c3b0bca 0x1742e1803f1309))) (q (q (w 0x261a01fc7611b2a 0x347415a803f0022 0x70c53d88970c1a 0x13443ea87db1262) (w 0x1e04438808f0fa6 0x3c3bf890f0d9a 0x8c02f87eb0023 0x3a011c0830072)) (q (w 0xce32b859f0066 0x20ca01cc2070435 0x156c025403f9396 0x20cc0e180008097) (w 0xcc10d82070096 0x3c01182cf0ab6 0xc4c0228cf48003 0xce14087791132))))) (q (q (q (q (w 0x43e987d70386 0x30ec3718023059e 0x167c00787810d7e 0x11632b80cc8003) (w 0xfac67a82050389 0x86c4fc836b040e 0x2a0c3f480450fe6 0x1b4559873f173e)) (q (w 0x1f1c3f887791132 0x156c2cf80010fda 0x1d2c3718023059e 0x3c3c086bf1876) (w 0x84c1e680d68003 0x11040a78cdf10e6 0x2264189809119ea 0x30ec371807707c6))) (q (q (w 0x70c3c088710d7e 0x20cc18b8898808b 0x11661d86e3008a 0xad417f809d0c21) (w 0x161467a805d130e 0x1f5449881c319be 0xb3c02287d30fae 0x1b343c088710d7e)) (q (w 0x3652022c77f121e 0x9941d18459176a 0x21c40b689b9110e 0xa04559804b8f02) (w 0x1fb43f88b570fde 0x8c0078001008a 0x5f45cf80528003 0x6ec082836b100e)))) (q (q (q (w 0x315c03c868f0382 0xb3c007889d1616 0x11641b87d30046 0x1b463a812504f9) (w 0x2adc3bf86cd04c6 0xb3c0078045157a 0x8c01c87d30046 0x1884237885a808b)) (q (w 0xa945ba8d3f064a 0x114049868b0b9e 0x6cc2ad800f062e 0x232022c0010046) (w 0x1b340e18023059e 0x14e00780450efe 0x2ca01cc0391b55 0x14c02788b50132))) (q (q (w 0x30ec37181c30046 0x3c022877f0d9a 0x81c13a8daa809f 0x13c049868b054a) (w 0x8c2ad800f008a 0x202022c7eb0002 0x2027cabd04c6 0x3172008c0450022)) (q (w 0x8c16787d3009e 0x13e007877f0d9a 0xa9c17c8085117d 0x1b346d5820701ea) (w 0x14e04981c30efe 0xabc15a8015130d 0x22fc43988b505fa 0x14c13d80850faa)))))) (q (q (q (q (q (w 0x13c0e180110cae 0x1dfc3668023059e 0x21ca008c00f008a 0xfac1d185ab04ca) (w 0x1cfc235845308aa 0x1fb43c087511566 0x443f78b570f8e 0x60078001008a)) (q (w 0x1fac0078039104d 0xe2c60240118046 0x209c0e1877f0d9a 0x43f583bd001e) (w 0x140a000c0110fa2 0x5640f54011924a 0x2543de84b918ea 0x203c1da800902ca))) (q (q (w 0x115440e83a30022 0x19c3cc846b14ca 0x268c2f2859f059e 0x1e440388370ab6) (w 0x460008119001e 0x30ec00ac6230075 0x20dc00881b703ca 0x462ad820f0bca)) (q (w 0x44011c041001d 0xfa008c7eb0fa2 0x8e00780110046 0xa0400b836b0079) (w 0x1f5c0e18d1d1822 0x167c01187d30fb6 0x1e0435f8c3b0dc6 0x3c008877f0d9a)))) (q (q (q (w 0x12f414840118fd6 0x19b4288842f0826 0x8f4466812f0ce2 0x5e2ad868b0b9e) (w 0x4007801100b6 0xcc0ab87d68047 0x1b8c35f86cd1a3a 0x167c61d87810efe)) (q (w 0x3c01187d30386 0x167c01b40238022 0x1fc400787ed0cae 0x8c0008011002e) (w 0x1d40e488368023 0x26c0308119001e 0x1dfc48781191336 0x1f44000800f0022))) (q (q (w 0x3c02088268047 0x70c04580868067 0xcc3e987d5006f 0x4400780230cae) (w 0xce140804a8047 0x105c31883b900dd 0xc1422a84530126 0x1fc4235807f0daa)) (q (w 0x1fbc3f68b570066 0x1e43f380670f1e 0x1f1c008800f0002 0x26cc2b540398046) (w 0x99413085ed07d6 0x1fc402185bb0e3a 0x1dfc26f8c3b0e96 0x1fb45ab8c5f10fe))))) (q (q (q (q (w 0x7201dc7f30fde 0x1f9c01c803b08d6 0x1fb403380790f1e 0x137c0118b570f8e) (w 0x4600780110efe 0x318444686f91861 0x1ec18b82fc803b 0x5ec0078c610da2)) (q (w 0x16a200ec011003a 0x3455e82b50032 0xbf468e82f90b72 0x9d413182611906) (w 0x22fc33b80ff06aa 0x317c43f8c610da2 0x36007801d0faa 0x42200cc109001d))) (q (q (w 0x1fac007801d001a 0x8e00c82f7001b 0xbdc011805b001d 0x52006c7eb001a) (w 0x179461d80ff04f6 0x3c00e87db0032 0x1fac00680110abe 0x32008c643001b)) (q (w 0x303400740158c8a 0x27c4ca40198fa2 0x266c03981c90142 0x21a00ec77f121e) (w 0x602011c26104c6 0xe6007804d0472 0x20aa01dc40f0321 0x30ec3a588270242)))) (q (q (q (w 0x240568070807b 0x1de41aa80f1040e 0x1b044158239001e 0x2e42ad803b18c2) (w 0x20a443c8032807f 0xfc00788271056 0xce00680190022 0x33da01fc0d90391)) (q (w 0x24dc6ae40418036 0x24122881b101e 0x6c01d88cd07d6 0x203a021c55b0c8a) (w 0x20bc04a801d007e 0x6c02080430012 0xcc007803b0c8a 0x4444e87210ab6))) (q (q (w 0x2200ec00d0032 0xce0268039018e 0xca401182a700d1 0x206c40780471902) (w 0x243c32b88271052 0x131440740238efe 0x8c41788791036 0x7400a801b0066)) (q (w 0x64006800f0022 0x22402a400d8fa2 0x94c5374011801a 0x7c0154015819e) (w 0x28f41d081410922 0x2a7c456804d031a 0x190c02c401d832e 0x20a4415833506aa))))))) (q (q (q (q (q (q (w 0x22b400c80150816 0x2a7c0678011105e 0x9401c401f801a 0x7c2ad8001034e) (w 0x640068a9f019e 0x28c0fd401f8022 0x8e067800d005e 0x227439086c30a15)) (q (w 0x1f41d181770057 0xef440d8481005e 0x6400f800d0c86 0xb041d1802a8067) (w 0x129c20f82a28077 0xb046b88d5d0796 0x406d8b290232 0x227439087150fd6))) (q (q (w 0x341de84810066 0x5a40d882a8807f 0x240b2845900ae 0xfc01282450226) (w 0x640c6800f0cae 0x7c40d88ad0066 0x7e0068a9f02aa 0x9c31181f110ed)) (q (w 0x20ac2c0801f105e 0x1dbc3b1874b104e 0x341de80331876 0xffc51a801c803f) (w 0x11ac00880150046 0x2a7c00f8019115a 0x7040874011801a 0xac60281270246)))) (q (q (q (w 0x1b441d183cb062e 0xbc630807d0f4e 0x1fac06d84810882 0x642af800f077a) (w 0x190c00680111036 0x206c240803a8023 0x406d8119019e 0x2a7c00c83bd0fd6)) (q (w 0x1872000c00d0022 0x7453380e1017a 0xbc4ea803903f6 0x22b40cb816508d6) (w 0x40128a9f003e 0x327a00ac00d0032 0x38405e81b7016e 0x73400482390132))) (q (q (w 0x760b28bc102c6 0x1314153800b105d 0x7441488791902 0x243c0b280151036) (w 0x209c00080250efe 0xbc54f81970022 0x7c4568019077a 0x22cc000c7d1001a)) (q (w 0x62c0a981868017 0xb2c0da81dc801b 0x1de2008c1810412 0x61200ac82b165a) (w 0xfa44154019834a 0x643cb401d801e 0x2014190806b0f52 0x74000800f1b12))))) (q (q (q (q (w 0x2e7c01c40199056 0x39c5c58bc2803f 0x1c54459818b0192 0x7400c801f113a) (w 0x740008c550002 0x203c14c803c8033 0x5439086570c86 0x4640078645113a)) (q (w 0x6406980e3003a 0x3ac00480b90002 0x400e801901aa 0x6340148000802b) (w 0x7bc0044015802a 0xc459540198002 0x324c63580370f2e 0x19043f588271052))) (q (q (w 0x31843758001001e 0x34607401d8032 0x74000800f0012 0x1fac03187a8803b) (w 0x7409d86dd101e 0x2aa4000401d8002 0x5fc11681b6803f 0x75c0d640238536)) (q (w 0x8dc0fa85f708e6 0x3c10e84450046 0x16bc20280ab002a 0x1410486d30b5a) (w 0x1e8c5c587648047 0x2e2c5ce8796804b 0x8c417876510ce 0x74007801f0d4e)))) (q (q (q (w 0x2e2c21e401f8002 0x1ac3cb8b9d0047 0x7c554889d0e2a 0x201400e8001001e) (w 0xc00280110fd6 0x2c00ec00f003a 0x31543f080088017 0x74000800b028e)) (q (w 0x7e48883c68017 0xd545c58aa90399 0x1ea41908c3f0eca 0x7c41780651a06) (w 0x7400a80010016 0x1ea41908c3e8017 0x87c1aa818b01ce 0x400781e30012))) (q (q (w 0x4005801d18aa 0x19140248804804f 0x7400580270c86 0x37c1f080ac8017) (w 0x6600080190316 0x1e5c3f5819f0f51 0x845428c610dd6 0x3c00c818b01ca)) (q (w 0x6600a800b0002 0x454284e70315 0x3a43d180b0803b 0x540078001003a) (w 0x76000818b0016 0x860078aeb0269 0x2fac3f58af918b9 0x3c01080070412)))))) (q (q (q (q (q (w 0x40c580190016 0x345758180800f 0x1eea006c001001e 0xdb400481390342) (w 0x3184375800f1956 0x400c882f001a 0x2600e80fd000e 0x20bc00480df0049)) (q (w 0x62c003801d0002 0x1400840078002 0x3c00c80070006 0x164c780008007) (w 0x190c33d80510379 0x2c00080f9000a 0x3154000818b0006 0x192001c0010006))) (q (q (w 0x55c3f54005802e 0x19400a8c610dd6 0x400180d301c6 0x25046ac881a800f) (w 0x227438a80228013 0xb8c290828e8017 0x2e7465583550396 0x318437580350016)) (q (w 0x2274390880f1b62 0x464007864100ca 0x4c406980eb01c6 0x1c00080150006) (w 0x20a401b88268017 0xa3a006c7eb0cae 0x34c071800d1282 0x3c003800b0232)))) (q (q (q (w 0x192003c0010006 0x34c0718015003e 0x2e00380010006 0xbd2003c645000d) (w 0x2c003889d0e42 0x400180d30232 0x40988002800f 0x115c00284168017)) (q (w 0x2c32083c11102 0xc06980e301aa 0x1600a80070002 0x2da423583551955) (w 0x3c00b85cf12ae 0x118c693400b8592 0x2c22289570786 0x34c63086eb01aa))) (q (q (w 0x203c09880090002 0x34c0718119002a 0x1400380010006 0x2400d81308013) (w 0x40018007000a 0x15e4000c001005a 0x1600083ac8007 0x3182003c0010805)) (q (w 0x38c4d740098026 0x1e8c25b85248017 0x1c63086d1101e 0xc3f5800f000a) (w 0x462328c04801b 0x209c0008009001d 0x1440787eb01b6 0x1a9c0084005800e))))) (q (q (w 0x1fac00780071636 0x143e84007877a 0x15e43e880070006 0x4c40c340038002) (w 0xc00681a5173a 0x1404b800e800b 0x1c005819c800f 0x42bc8003000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  intro h7 h31 h32 h48 h55 h59 h60 h61 h95 h96 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4064,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1011 82),Z1881,(R Z2911 u128 128)⟩,⟨Z372,(R u32 Z1191 32),Z2076,Z3324⟩,⟨Z564,(R u123 Z1376 123),Z2281,Z3665⟩,⟨(R (R Z771 u71 71) u95 95),(R Z1548 u96 96),(R u60 Z2652 60),Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,(R u34 Z1911 34),Z2965⟩,⟨(R u1 Z424 1),(R Z1232 u96 96),Z2117,Z3460⟩,⟨Z630,(R u60 (R u32 Z1413 32) 60),Z2329,Z3739⟩,⟨Z804,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2706,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4164,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z1958,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z489,Z1271,Z2166,Z3543⟩,⟨Z656,Z1478,(R Z2377 u112 112),Z3810⟩,⟨Z934,Z1790,Z2761,Z3957⟩⟩,⟨⟨(R Z296 u66 66),(R u7 Z1132 7),(R Z2033 u48 48),(R (R Z3200 u61 61) u64 64)⟩,⟨Z541,(R u82 Z1322 82),(R u123 Z2210 123),Z3613⟩,⟨Z705,Z1509,Z2598,Z3854⟩,⟨(R Z966 u81 81),(R u98 Z1838 98),(R Z2804 u114 114),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4109,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1025,Z1888,Z2932⟩,⟨(R Z400 u71 71),(R u32 Z1200 32),(R Z2089 u33 33),Z3331⟩,⟨Z593,(R u123 Z1387 123),(R Z2301 u61 61),Z3691⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u32 Z1620 32),(R u60 Z2656 60),Z3896⟩⟩,⟨⟨⟨Z172,(R (R Z4136 u48 48) u112 112),Z172,Z172⟩,Z1064,(R u34 Z1922 34),(R u60 Z2977 60)⟩,⟨(R u65 Z441 65),Z1236,(R u34 Z2131 34),Z3467⟩,⟨Z634,(R (R Z1443 u96 96) u124 124),Z2338,Z3763⟩,⟨(R (R Z826 u96 96) u112 112),Z1754,(R (R Z2724 u55 55) u61 61),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1107 82),(R Z1979 u55 55),(R u60 Z3085 60)⟩,⟨Z512,(R Z1282 u81 81),Z2174,Z3572⟩,⟨Z660,(R Z1494 u95 95),(R u63 Z2398 63),Z3823⟩,⟨(R Z938 u17 17),Z1799,(R Z2776 u50 50),Z3965⟩⟩,⟨⟨(R u7 Z309 7),Z1156,Z2044,Z3223⟩,⟨Z545,(R u82 Z1329 82),(R Z2218 u111 111),Z3617⟩,⟨Z719,(R u32 Z1514 32),(R (R Z2619 u55 55) u59 59),Z3861⟩,⟨(R u18 Z972 18),Z1850,(R (R Z2880 u55 55) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1038,Z1898,(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z404 u71 71),Z1212,Z2097,Z3339⟩,⟨Z614,(R u60 Z1398 60),Z2311,Z3718⟩,⟨Z779,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2679,Z3902⟩⟩,⟨⟨⟨Z186,Z4153,Z186,Z186⟩,(R Z1072 u81 81),(R u98 Z1937 98),Z2998⟩,⟨(R u65 Z449 65),Z1247,(R u98 Z2148 98),Z3493⟩,⟨Z646,Z1447,(R Z2355 u48 48),Z3784⟩,⟨(R u82 Z906 82),(R Z1768 u33 33),(R (R Z2747 u119 119) u125 125),Z3944⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1114 82),(R (R Z2007 u71 71) u119 119),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨Z524,(R u18 Z1290 18),Z2183,Z3579⟩,⟨Z669,(R Z1498 u125 125),Z2488,Z3830⟩,⟨Z949,(R u34 Z1813 34),Z2782,(R (R Z3972 u48 48) u112 112)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2058 u112 112),(R (R Z3227 u125 125) u128 128)⟩,⟨Z550,Z1341,(R u60 Z2233 60),Z3633⟩,⟨Z723,Z1532,(R u123 Z2629 123),Z3874⟩,⟨(R u18 Z985 18),Z1860,Z2897,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4123,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1046 u17 17),(R Z1904 u97 97),(R u123 Z2952 123)⟩,⟨(R u1 Z417 1),Z1224,(R Z2112 u97 97),Z3397⟩,⟨Z618,(R u60 Z1403 60),(R (R Z2325 u111 111) u125 125),Z3726⟩,⟨(R u32 Z785 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2696 u114 114),Z3912⟩⟩,⟨⟨⟨Z194,Z4158,Z194,Z194⟩,(R u18 Z1077 18),(R u98 Z1944 98),(R (R Z3017 u114 114) u124 124)⟩,⟨Z459,(R Z1260 u17 17),(R u98 Z2157 98),Z3517⟩,⟨Z651,(R (R Z1469 u31 31) u61 61),Z2364,Z3801⟩,⟨Z917,Z1779,Z2753,Z3951⟩⟩,⟨⟨Z277,(R u82 Z1121 82),Z2011,Z3194⟩,⟨Z530,(R u18 Z1303 18),(R Z2193 u59 59),Z3594⟩,⟨Z695,(R u32 Z1502 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨Z960,(R u98 Z1828 98),Z2793,Z3978⟩⟩,⟨⟨(R u7 Z320 7),Z1186,Z2065,Z3317⟩,⟨Z557,(R (R Z1363 u31 31) u59 59),(R (R Z2270 u112 112) u124 124),Z3642⟩,⟨(R u7 Z729 7),Z1536,Z2636,Z3880⟩,⟨(R u82 Z1000 82),Z1872,(R (R Z2906 u119 119) u128 128),(R (R Z4056 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z1882,Z2912⟩,⟨Z379,(R u32 Z1196 32),Z2077,Z3325⟩,⟨Z565,(R u123 Z1377 123),(R Z2297 u61 61),Z3670⟩,⟨(R (R Z772 u71 71) u111 111),(R Z1552 u96 96),Z2653,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R u34 Z1912 34),(R u60 Z2966 60)⟩,⟨(R u1 Z426 1),(R Z1233 u96 96),(R u34 Z2119 34),Z3462⟩,⟨Z631,Z1423,Z2335,Z3741⟩,⟨Z805,Z1746,Z2719,Z3923⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4166,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R u7 Z1965 7),(R u127 (R u123 Z3062 123) 127)⟩,⟨Z497,Z1273,Z2170,Z3546⟩,⟨Z657,Z1479,(R Z2381 u112 112),Z3813⟩,⟨Z935,Z1791,Z2762,Z3958⟩⟩,⟨⟨(R Z298 u66 66),(R u7 Z1135 7),Z2040,(R (R Z3201 u61 61) u64 64)⟩,⟨Z542,(R u82 Z1323 82),Z2211,Z3614⟩,⟨Z713,Z1510,Z2604,Z3858⟩,⟨(R Z967 u81 81),(R u98 Z1839 98),(R Z2805 u114 114),Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4110,Z88,Z88⟩,Z1027,Z1892,(R (R Z2933 u59 59) u61 61)⟩,⟨(R Z401 u71 71),(R u32 Z1202 32),Z2091,Z3333⟩,⟨Z597,(R Z1388 u95 95),(R Z2302 u61 61),Z3697⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u32 Z1623 32),(R u60 Z2664 60),Z3897⟩⟩,⟨⟨⟨Z175,(R (R Z4137 u48 48) u112 112),Z175,Z175⟩,Z1065,Z1929,(R u60 Z2978 60)⟩,⟨(R u65 Z443 65),Z1239,(R u34 Z2134 34),Z3488⟩,⟨Z637,(R Z1444 u124 124),Z2339,Z3771⟩,⟨(R (R Z827 u96 96) u112 112),Z1763,(R (R Z2726 u55 55) u61 61),Z3934⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1108 82),Z1985,(R u60 Z3087 60)⟩,⟨Z518,(R Z1285 u81 81),Z2177,Z3574⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3826⟩,⟨(R Z940 u17 17),(R u34 Z1801 34),(R Z2778 u50 50),Z3969⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1176 u71 71) u95 95),Z2047,(R (R Z3224 u125 125) u128 128)⟩,⟨Z546,(R u82 Z1331 82),Z2223,Z3619⟩,⟨Z720,(R u32 Z1515 32),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u18 Z981 18),Z1852,(R (R Z2881 u55 55) u64 64),(R (R Z4041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R Z1900 u97 97),(R u123 Z2941 123)⟩,⟨Z405,Z1214,Z2103,Z3341⟩,⟨Z615,(R u32 Z1399 32),Z2320,Z3719⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2680,Z3907⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4154,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1074 u81 81),(R u98 Z1938 98),Z3010⟩,⟨(R u65 Z450 65),Z1248,(R u98 Z2151 98),Z3495⟩,⟨Z647,Z1452,Z2361,Z3787⟩,⟨(R u82 Z907 82),(R Z1769 u33 33),(R (R Z2748 u119 119) u125 125),Z3945⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1115 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨Z525,(R u18 Z1293 18),Z2185,Z3589⟩,⟨Z670,(R (R Z1499 u95 95) u125 125),Z2499,Z3831⟩,⟨Z950,(R u34 Z1815 34),Z2783,Z3975⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2059 u112 112),(R Z3228 u125 125)⟩,⟨Z551,Z1343,(R Z2245 u48 48),Z3635⟩,⟨Z724,Z1533,Z2630,Z3875⟩,⟨(R u82 Z997 82),Z1866,Z2898,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4124 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u17 17),Z1905,(R u123 Z2953 123)⟩,⟨(R u1 Z420 1),Z1227,(R Z2114 u97 97),Z3417⟩,⟨Z621,(R u60 Z1404 60),(R (R Z2326 u111 111) u125 125),Z3732⟩,⟨(R u32 Z789 32),(R u98 Z1735 98),(R (R Z2697 u114 114) u124 124),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4159,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1081 18),(R u98 Z1948 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨(R Z484 u2 2),Z1262,(R u98 Z2158 98),Z3521⟩,⟨Z652,(R (R Z1470 u31 31) u61 61),Z2365,Z3803⟩,⟨Z922,Z1781,Z2755,(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z287,Z1126,Z2014,Z3195⟩,⟨Z531,(R u18 Z1306 18),(R Z2195 u59 59),Z3595⟩,⟨Z699,(R u32 Z1503 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3845⟩,⟨Z961,(R u98 Z1829 98),Z2794,Z3980⟩⟩,⟨⟨(R u7 Z323 7),(R u32 Z1187 32),Z2067,Z3318⟩,⟨Z561,(R (R Z1364 u31 31) u59 59),Z2276,Z3644⟩,⟨(R u7 Z735 7),Z1545,(R u123 Z2640 123),Z3881⟩,⟨(R u82 Z1007 82),(R Z1874 u33 33),(R (R Z2907 u119 119) u128 128),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4105 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1886,Z2920⟩,⟨Z395,(R u32 Z1197 32),Z2080,Z3327⟩,⟨Z588,(R u123 Z1382 123),(R Z2299 u61 61),Z3671⟩,⟨(R (R Z773 u95 95) u111 111),(R u32 Z1617 32),Z2654,Z3886⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4132,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1058,(R u34 Z1916 34),(R u60 Z2968 60)⟩,⟨(R u65 Z437 65),(R Z1234 u96 96),(R u34 Z2122 34),Z3463⟩,⟨Z632,Z1428,Z2336,Z3745⟩,⟨Z808,Z1751,(R (R Z2721 u55 55) u61 61),Z3924⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1095 18),Z1969,(R u127 (R u123 Z3063 123) 127)⟩,⟨Z498,Z1274,Z2171,Z3559⟩,⟨Z658,Z1481,(R u63 Z2394 63),Z3816⟩,⟨Z936,(R Z1795 u97 97),Z2767,Z3960⟩⟩,⟨⟨(R u7 Z303 7),(R u7 Z1141 7),Z2041,Z3220⟩,⟨Z543,(R u82 Z1325 82),(R u123 Z2212 123),Z3615⟩,⟨Z715,(R u32 Z1512 32),(R (R Z2615 u55 55) u59 59),Z3859⟩,⟨Z970,(R u98 Z1840 98),Z2859,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z1893,(R (R Z2934 u59 59) u61 61)⟩,⟨(R Z402 u71 71),Z1205,Z2094,Z3335⟩,⟨Z612,Z1394,Z2307,Z3706⟩,⟨Z777,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u60 Z2665 60),Z3900⟩⟩,⟨⟨⟨Z184,(R (R Z4138 u48 48) u112 112),Z184,Z184⟩,Z1069,(R u98 Z1932 98),(R Z2990 u50 50)⟩,⟨(R u65 Z446 65),Z1242,(R u34 Z2137 34),Z3489⟩,⟨Z638,(R (R Z1445 u96 96) u124 124),Z2349,Z3773⟩,⟨(R (R Z829 u96 96) u112 112),Z1764,Z2736,Z3939⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),(R u60 Z3091 60)⟩,⟨Z519,(R Z1286 u81 81),Z2179,Z3575⟩,⟨Z664,(R (R Z1496 u95 95) u125 125),(R u63 Z2401 63),Z3828⟩,⟨(R Z941 u17 17),(R u34 Z1802 34),(R Z2779 u50 50),Z3970⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1177 u95 95) u119 119),Z2053,(R (R Z3225 u125 125) u128 128)⟩,⟨Z547,(R u82 Z1332 82),(R u60 Z2226 60),Z3620⟩,⟨Z721,(R u32 Z1516 32),(R u123 Z2622 123),Z3868⟩,⟨(R u18 Z983 18),Z1854,(R (R Z2883 u55 55) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4120,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R Z1901 u97 97),(R u123 Z2942 123)⟩,⟨Z406,Z1215,Z2109,Z3352⟩,⟨Z616,(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3722⟩,⟨Z782,(R (R u32 Z1632 32) u64 64),Z2692,Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4155,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1075 u81 81),(R u98 Z1942 98),(R (R Z3013 u114 114) u124 124)⟩,⟨(R u65 Z452 65),Z1251,(R u98 Z2152 98),Z3496⟩,⟨Z648,Z1453,Z2362,Z3789⟩,⟨(R u82 Z910 82),Z1777,(R (R Z2750 u119 119) u125 125),Z3949⟩⟩,⟨⟨Z262,(R u82 Z1119 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨Z528,(R u18 Z1297 18),Z2188,Z3591⟩,⟨Z671,Z1500,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3833⟩,⟨Z951,(R u98 Z1826 98),Z2787,Z3976⟩⟩,⟨⟨(R u7 Z318 7),Z1182,(R Z2063 u112 112),(R Z3229 u128 128)⟩,⟨Z555,Z1344,Z2253,Z3639⟩,⟨Z725,Z1534,(R u123 Z2634 123),Z3877⟩,⟨(R u82 Z998 82),Z1867,Z2901,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4127,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u34 Z1906 34),(R u123 Z2954 123)⟩,⟨(R u1 Z421 1),(R Z1229 u96 96),(R Z2115 u97 97),Z3439⟩,⟨Z622,(R u60 (R u32 Z1407 32) 60),(R Z2327 u125 125),Z3733⟩,⟨(R u32 Z791 32),(R u98 Z1736 98),(R (R Z2699 u114 114) u124 124),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4161,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1083 18),(R u98 Z1950 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z486,Z1267,(R u98 Z2160 98),Z3524⟩,⟨Z653,(R (R Z1471 u31 31) u61 61),Z2374,Z3805⟩,⟨Z924,Z1782,Z2756,Z3955⟩⟩,⟨⟨Z288,Z1129,Z2017,(R (R Z3198 u61 61) u64 64)⟩,⟨Z532,(R u82 Z1316 82),(R Z2196 u59 59),Z3596⟩,⟨Z700,(R u32 Z1504 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3847⟩,⟨Z962,(R u98 Z1836 98),(R Z2800 u114 114),Z4017⟩⟩,⟨⟨(R u7 Z362 7),Z1189,Z2070,Z3319⟩,⟨Z562,(R (R Z1366 u31 31) u59 59),Z2278,Z3651⟩,⟨(R Z747 u31 31),Z1546,(R Z2643 u119 119),Z3882⟩,⟨(R u82 Z1008 82),(R Z1875 u33 33),(R (R Z2909 u119 119) u128 128),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z1887,Z2922⟩,⟨Z399,(R u32 Z1199 32),(R Z2088 u33 33),Z3328⟩,⟨Z590,(R u123 Z1383 123),(R Z2300 u61 61),Z3686⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u32 Z1618 32),(R u60 Z2655 60),Z3895⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4135 u48 48) u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1063,(R u34 Z1917 34),(R u60 Z2969 60)⟩,⟨(R u65 Z440 65),Z1235,(R u34 Z2128 34),Z3465⟩,⟨Z633,(R (R Z1442 u96 96) u124 124),Z2337,Z3756⟩,⟨Z814,Z1752,(R (R Z2722 u55 55) u61 61),Z3930⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1103 82),(R u7 Z1971 7),(R (R u123 Z3068 123) u124 124)⟩,⟨(R Z509 u66 66),Z1280,Z2172,Z3560⟩,⟨Z659,Z1490,(R u63 Z2396 63),Z3817⟩,⟨Z937,(R Z1796 u97 97),Z2768,Z3964⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1151 u31 31) u55 55),Z2043,Z3222⟩,⟨Z544,(R u82 Z1328 82),(R u123 Z2216 123),Z3616⟩,⟨Z718,(R u32 Z1513 32),(R (R Z2616 u55 55) u59 59),Z3860⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2872,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4115 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,Z1894,(R (R Z2935 u59 59) u61 61)⟩,⟨(R Z403 u71 71),Z1211,Z2096,Z3337⟩,⟨Z613,(R u32 Z1395 32),Z2309,Z3716⟩,⟨Z778,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2670 u50 50),Z3901⟩⟩,⟨⟨⟨Z185,(R (R Z4140 u48 48) u112 112),Z185,Z185⟩,(R Z1070 u81 81),(R u98 Z1936 98),Z2997⟩,⟨(R u65 Z447 65),Z1245,(R u98 Z2145 98),Z3491⟩,⟨Z645,(R (R Z1446 u96 96) u124 124),(R Z2351 u48 48),Z3774⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1766,Z2745,Z3940⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1113 82),(R (R Z2006 u71 71) u111 111),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨Z522,Z1288,Z2181,Z3577⟩,⟨Z666,(R (R Z1497 u95 95) u125 125),(R u63 Z2402 63),Z3829⟩,⟨Z948,(R u34 Z1810 34),Z2781,Z3971⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2056,(R (R Z3226 u125 125) u128 128)⟩,⟨Z548,Z1337,(R u60 Z2231 60),Z3632⟩,⟨Z722,Z1525,(R u123 Z2628 123),Z3873⟩,⟨(R u18 Z984 18),Z1855,(R (R Z2884 u55 55) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4121,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1044 u17 17),(R Z1903 u97 97),Z2948⟩,⟨(R u1 Z414 1),Z1218,(R Z2111 u97 97),Z3385⟩,⟨Z617,(R u60 (R u32 Z1401 32) 60),(R Z2324 u111 111),Z3724⟩,⟨(R u32 Z783 32),(R u34 Z1719 34),(R (R Z2694 u114 114) u124 124),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4157,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1076,(R u98 Z1943 98),(R (R Z3015 u114 114) u124 124)⟩,⟨Z455,Z1254,(R u98 Z2154 98),Z3498⟩,⟨Z650,Z1464,Z2363,Z3800⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1778,(R (R Z2752 u119 119) u125 125),Z3950⟩⟩,⟨⟨Z275,(R u82 Z1120 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3177⟩,⟨Z529,(R u18 Z1299 18),(R Z2191 u59 59),Z3593⟩,⟨Z690,(R u32 Z1501 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3835⟩,⟨Z953,(R u98 Z1827 98),Z2788,Z3977⟩⟩,⟨⟨(R u7 Z319 7),(R u32 Z1184 32),Z2064,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z556,Z1349,Z2258,Z3641⟩,⟨(R u7 Z726 7),Z1535,(R u123 Z2635 123),Z3879⟩,⟨(R u82 Z999 82),Z1868,Z2904,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R u34 Z1910 34),(R Z2963 u125 125)⟩,⟨(R u1 Z423 1),(R Z1230 u96 96),(R Z2116 u97 97),Z3452⟩,⟨Z628,(R u60 (R u32 Z1412 32) 60),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),Z2700,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4162,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1087 18),Z1955,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z488,Z1268,(R u98 Z2163 98),Z3540⟩,⟨Z654,(R (R Z1473 u31 31) u61 61),Z2375,Z3806⟩,⟨Z926,Z1789,Z2757,Z3956⟩⟩,⟨⟨(R Z295 u66 66),Z1130,Z2021,(R (R Z3199 u61 61) u64 64)⟩,⟨Z539,(R u82 Z1319 82),(R u123 Z2204 123),Z3602⟩,⟨Z701,Z1507,Z2594,Z3849⟩,⟨(R Z965 u81 81),(R u98 Z1837 98),(R Z2802 u114 114),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨(R u7 Z363 7),(R u32 Z1190 32),Z2074,Z3321⟩,⟨Z563,(R (R Z1367 u31 31) u59 59),Z2280,Z3661⟩,⟨Z751,(R Z1547 u96 96),Z2647,Z3883⟩,⟨(R u82 Z1009 82),Z1880,(R (R Z2910 u119 119) u128 128),Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
