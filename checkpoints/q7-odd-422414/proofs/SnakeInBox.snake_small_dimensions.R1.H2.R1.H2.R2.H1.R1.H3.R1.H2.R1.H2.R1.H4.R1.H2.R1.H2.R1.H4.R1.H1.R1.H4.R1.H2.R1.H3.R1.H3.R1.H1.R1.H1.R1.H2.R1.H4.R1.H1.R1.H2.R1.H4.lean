import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2518939 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 1990887) (lf 16912449603)) (node (lf 30238247673875) (lf 1876181) (lf 3309867) (lf 30238247673875)) (node (lf 10551960966121102983182) (lf 14430036119) (lf 3539315) (lf 10551960966121102983182)) (node (lf 129204361732267) (lf 66528037642343) (lf 133051511095326) (lf 129204361732267))) (node (node (lf 9597689991) (lf 101717107974297) (lf 68727329366077) (lf 136354072559706)) (node (lf 100615985488019) (lf 14698504331) (lf 3522875) (lf 100615985488019)) (node (lf 1400995) (lf 12765570287955625000986) (lf 3383707) (lf 1400995)) (node (lf 12684992653) (lf 1630362445917274154) (lf 15704809578) (lf 12684992653))) (node (node (lf 13624254603) (lf 103916399648939) (lf 1056889) (lf 138553901154406)) (node (lf 50031738740763) (lf 133605361361107) (lf 3424599) (lf 50031738740763)) (node (lf 30239724216359) (lf 2072797) (lf 15704342544) (lf 30239724216359)) (node (lf 1450033) (lf 138554371768492) (lf 11677859886) (lf 1450033))) (node (node (lf 11745353871) (lf 139100906021045) (lf 3244303) (lf 11745353871)) (node (lf 120409073901723) (lf 16443482325) (lf 3391851) (lf 120409073901723)) (node (lf 12416524455) (lf 860261) (lf 133051108442136) (lf 12416524455)) (node (lf 32439284424723) (lf 2007157) (lf 117660227125306) (lf 32439284424723)))) (node (node (node (lf 1204363) (lf 1499191) (lf 1892535) (lf 126458199326806)) (node (lf 30238650327059) (lf 12027664485213765386246) (lf 3457327) (lf 30238650327059)) (node (lf 10671571086) (lf 66526426882121) (lf 3408249) (lf 10671571086)) (node (lf 129204361715851) (lf 57731273269289) (lf 12215148598) (lf 129204361715851))) (node (node (lf 11208417415) (lf 1116994424628740248) (lf 14020102025498287898684) (lf 917605)) (node (lf 118209782210711) (lf 6241755211) (lf 3440961) (lf 118209782210711)) (node (lf 10773348927599370633250) (lf 120960977617050) (lf 3506559) (lf 10773348927599370633250)) (node (lf 26941189349415) (lf 129758144512202) (lf 16643981347) (lf 26941189349415))) (node (node (lf 13624369291) (lf 103366643826858) (lf 3195139) (lf 138554169589866)) (node (lf 10671579275) (lf 1089988771796639890) (lf 3490139) (lf 10671579275)) (node (lf 56628540137479) (lf 1810649) (lf 16912449552) (lf 56628540137479)) (node (lf 7583703087) (lf 1657395039200706608) (lf 102266795671606) (lf 7583703087))) (node (node (lf 3422773267) (lf 4094042145) (lf 3440927) (lf 3422773267)) (node (lf 120956615032972) (lf 48934106587159) (lf 3244397) (lf 120956615032972)) (node (lf 8560118009301034123400) (lf 1908965) (lf 10940039198) (lf 8560118009301034123400)) (node (lf 102816619602099) (lf 68727597867061) (lf 126456320278586) (lf 102816619602099)))) (node (node (node (lf 1105927) (lf 170427993604118) (lf 66528306077785) (lf 136353804124246)) (node (lf 47832446984199) (lf 5973286983) (lf 3408183) (lf 47832446984199)) (node (lf 2214846489) (lf 14564384921) (lf 3539321) (lf 2214846489)) (node (lf 4094009387) (lf 136355080093924) (lf 14362001443) (lf 4094009387))) (node (node (lf 1812062219) (lf 33539064487979) (lf 139104060407996) (lf 16643981413)) (node (lf 10330573015638421454856) (lf 1663119) (lf 3178821) (lf 10330573015638421454856)) (node (lf 1417385) (lf 68725718605901) (lf 1335312) (lf 1417385)) (node (lf 1360113478899417102) (lf 1941613) (lf 100067235512366) (lf 1360113478899417102))) (node (node (lf 25840603766799) (lf 1548349) (lf 3326211) (lf 136355683172466)) (node (lf 14698111123) (lf 7852499029) (lf 3309923) (lf 14698111123)) (node (lf 127005875364007) (lf 106993846205060452603936802) (lf 100065759117336) (lf 127005875364007)) (node (lf 7583703057) (lf 64329148555315) (lf 15369420854) (lf 7583703057))) (node (node (lf 12013723795) (lf 1441222253529661472) (lf 3195173) (lf 12013723795)) (node (lf 1302559) (lf 52232641470535) (lf 3441009) (lf 1302559)) (node (lf 32438747488267) (lf 1612345848116297798) (lf 10603749406) (lf 32438747488267)) (node (lf 6863008549520194945170) (lf 139104933028053) (lf 138550948364346) (lf 6863008549520194945170)))) (node (node (node (lf 4764852231) (lf 12282388647) (lf 1693423836756508760) (lf 126458467762266)) (node (lf 87421443301511) (lf 58829979623499) (lf 3522871) (lf 87421443301511)) (node (lf 352291) (lf 1117012018962530456) (lf 3391869) (lf 352291)) (node (lf 12684992683) (lf 59930565173291) (lf 1876003) (lf 12684992683))) (node (node (lf 5033385995) (lf 1414163272303001642) (lf 8658067577) (lf 128658296356966)) (node (lf 32437673615379) (lf 63228026216531) (lf 3342663) (lf 32437673615379)) (node (lf 1876141) (lf 139103053766869) (lf 14362001424) (lf 1876141)) (node (lf 792729753094504590) (lf 68727060930605) (lf 119858445107246) (lf 792729753094504590))) (node (node (lf 11745222795) (lf 68723570860085) (lf 3482023) (lf 11745222795)) (node (lf 102815008776339) (lf 14295916693) (lf 3424615) (lf 102815008776339)) (node (lf 3288670247) (lf 1089997568963535010) (lf 15369175064) (lf 3288670247)) (node (lf 1466419) (lf 1666395641519685682) (lf 133053121708086) (lf 1466419))) (node (node (lf 14295408787) (lf 680003) (lf 3162407) (lf 14295408787)) (node (lf 52228882915351) (lf 12617996333166656897094) (lf 3359091) (lf 52228882915351)) (node (lf 90067113590792198824411146) (lf 127008828350631) (lf 15369224222) (lf 90067113590792198824411146)) (node (lf 7852171315) (lf 2040051) (lf 15435874371) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 1990871) (lf 119861129461846)) (node (lf 30238650343447) (lf 1867988) (lf 3359023) (lf 30238650343447)) (node (lf 10551960966121102950414) (lf 972895731106496662) (lf 3342709) (lf 10551960966121102950414)) (node (lf 129205167038635) (lf 62129454243913) (lf 136350046027806) (lf 129205167038635))) (node (node (lf 13355786375) (lf 101717107875993) (lf 14020102025498824900700) (lf 138553095848026)) (node (lf 118208171532435) (lf 15772246155) (lf 3350935) (lf 118208171532435)) (node (lf 1466531) (lf 12765570287405265141786) (lf 3408255) (lf 1466531)) (node (lf 15906349229) (lf 1630361895557480490) (lf 917539) (lf 15906349229))) (node (node (lf 10403045515) (lf 103916399648923) (lf 1056881) (lf 15704391786)) (node (lf 50031738707987) (lf 120410819158163) (lf 3490135) (lf 50031738707987)) (node (lf 56628540153895) (lf 6376087639) (lf 917520) (lf 56628540153895)) (node (lf 3288719405) (lf 62129722695729) (lf 133052584837166) (lf 3288719405))) (node (node (lf 1812111379) (lf 12685107373) (lf 3293463) (lf 1812111379)) (node (lf 120409073868947) (lf 9003002018649834406036) (lf 3441003) (lf 120409073868947)) (node (lf 15637749927) (lf 893029) (lf 136349643374616) (lf 15637749927)) (node (lf 63225878470707) (lf 68727597867123) (lf 119859250413626) (lf 63225878470707)))) (node (node (node (lf 1335435) (lf 30239992635415) (lf 1761463) (lf 128657222615126)) (node (lf 47832446984211) (lf 14430036103) (lf 3522863) (lf 47832446984211)) (node (lf 10671538318) (lf 66526426882073) (lf 3424633) (lf 10671538318)) (node (lf 6862972516324592599178) (lf 66528037642313) (lf 12482723875) (lf 6862972516324592599178))) (node (node (lf 13355901063) (lf 9150418326558640242840) (lf 139104597410012) (lf 1876080)) (node (lf 7896026202252887867526) (lf 7315497035) (lf 3473729) (lf 7896026202252887867526)) (node (lf 1384611) (lf 120960977551514) (lf 3539327) (lf 1384611)) (node (lf 26941189316623) (lf 129758144512170) (lf 16644333688) (lf 26941189316623))) (node (node (lf 13624500363) (lf 103366643826842) (lf 3227907) (lf 16241279088)) (node (lf 12550660251) (lf 1744981) (lf 3318163) (lf 12550660251)) (node (lf 88859811084653856798556166) (lf 1802456) (lf 86871619387416) (lf 88859811084653856798556166)) (node (lf 62125695688721) (lf 1657395039200673840) (lf 12214362166) (lf 62125695688721))) (node (node (lf 5570256915) (lf 175925887369248) (lf 3490079) (lf 5570256915)) (node (lf 120958896783508) (lf 52232775721031) (lf 3342701) (lf 120958896783508)) (node (lf 1400875) (lf 1941733) (lf 95668115193886) (lf 1400875)) (node (lf 102816485367955) (lf 112434528969722038816768052) (lf 128655343566906) (lf 102816485367955)))) (node (node (node (lf 1006706695) (lf 1396146124410372118) (lf 13872528070710125199448) (lf 138552827412566)) (node (lf 84023517438318590189256710) (lf 7047028807) (lf 3424567) (lf 84023517438318590189256710)) (node (lf 2214846481) (lf 16711885013) (lf 3187075) (lf 2214846481)) (node (lf 4094042157) (lf 136355080077480) (lf 14362632278) (lf 4094042157))) (node (node (lf 2885804043) (lf 33539064487963) (lf 1139544861982818492) (lf 16644874360)) (node (lf 972861642219094152) (lf 13557612686) (lf 3227973) (lf 972861642219094152)) (node (lf 1482921) (lf 14832853205) (lf 11677319184) (lf 1482921)) (node (lf 1360113478899384334) (lf 68727060930667) (lf 102266258800686) (lf 1360113478899384334))) (node (node (lf 9961448974183116652550) (lf 4094124085) (lf 3350935) (lf 138554706460786)) (node (lf 12550627467) (lf 14564368595) (lf 3342691) (lf 12550627467)) (node (lf 127005338427527) (lf 106994141352965631956762658) (lf 102264782405656) (lf 127005338427527)) (node (lf 11879694508) (lf 64329148424243) (lf 126456051843126) (lf 11879694508))) (node (node (lf 12013756563) (lf 175930450772000) (lf 3260709) (lf 12013756563)) (node (lf 18144022454295) (lf 52232641470487) (lf 3457393) (lf 18144022454295)) (node (lf 58827831894059) (lf 1612345848116297766) (lf 117658348077086) (lf 58827831894059)) (node (lf 8929043885775664726162) (lf 139104664330421) (lf 14362001475) (lf 8929043885775664726162)))) (node (node (node (lf 2617434119) (lf 12282388631) (lf 16711884985) (lf 128657491050586)) (node (lf 100615985504407) (lf 58829979607051) (lf 3359035) (lf 100615985504407)) (node (lf 417827) (lf 51133398278219) (lf 3416479) (lf 417827)) (node (lf 15906218155) (lf 58830516477995) (lf 1876131) (lf 15906218155))) (node (node (lf 5033517067) (lf 1414163272303001626) (lf 8658067569) (lf 15435956326)) (node (lf 50029859659795) (lf 102158438020455122562727954) (lf 3342667) (lf 50029859659795)) (node (lf 1876149) (lf 16980353243) (lf 14630469648) (lf 1876149)) (node (lf 96768768688270) (lf 110016824881924623227781164) (lf 15369355310) (lf 96768768688270))) (node (node (lf 96217938911367) (lf 8389107765) (lf 3514795) (lf 96217938911367)) (node (lf 120407194820755) (lf 14832836821) (lf 3457383) (lf 120407194820755)) (node (lf 3288670217) (lf 1089999767986790562) (lf 126454038577176) (lf 3288670217)) (node (lf 32439284441139) (lf 1666395090623021106) (lf 136351656640566) (lf 32439284441139))) (node (node (lf 14295441557) (lf 811075) (lf 3211559) (lf 14295441557)) (node (lf 52228882882575) (lf 12617996333166656897046) (lf 3391859) (lf 52228882882575)) (node (lf 90068884478223274941366282) (lf 15503777959) (lf 126454441230366) (lf 90068884478223274941366282)) (node (lf 4094074901) (lf 2040039) (lf 15704342595) (lf 4094074901))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 1990839) (lf 14362124374)) (node (lf 47830836387863) (lf 1630279) (lf 3408175) (lf 47830836387863)) (node (lf 87421510402190) (lf 1777753) (lf 3252619) (lf 87421510402190)) (node (lf 102816082649227) (lf 62129454243881) (lf 138549069316126) (lf 102816082649227))) (node (node (lf 10134610055) (lf 136901614297241) (lf 14020102025498824900668) (lf 15436914790)) (node (lf 100615985488007) (lf 129207314768011) (lf 3375425) (lf 100615985488007)) (node (lf 1859747) (lf 120410684874907) (lf 3441023) (lf 1859747)) (node (lf 15906218125) (lf 130307900137643) (lf 1335408) (lf 15906218125))) (node (node (lf 11476787339) (lf 103916399583387) (lf 3162371) (lf 133056611369066)) (node (lf 50031738707979) (lf 120410953375891) (lf 3539287) (lf 50031738707979)) (node (lf 30239724199943) (lf 6376087583) (lf 16241278992) (lf 30239724199943)) (node (lf 3288719401) (lf 1657395039200706664) (lf 136351119769646) (lf 3288719401))) (node (node (lf 1812127763) (lf 139100906021037) (lf 3490073) (lf 1812127763)) (node (lf 120409073868939) (lf 1761367) (lf 3457387) (lf 120409073868939)) (node (lf 12416589993) (lf 958565) (lf 138548666662936) (lf 12416589993)) (node (lf 63225610002451) (lf 66528306159669) (lf 12483076154) (lf 63225610002451)))) (node (node (node (lf 1335443) (lf 170427993702438) (lf 1117025763931635894) (lf 14362214486)) (node (lf 30238650327047) (lf 15503777927) (lf 3277107) (lf 30238650327047)) (node (lf 87421510402190) (lf 14564384981) (lf 3449251) (lf 87421510402190)) (node (lf 8633859947400709554314) (lf 66528037642281) (lf 12483584058) (lf 8633859947400709554314))) (node (node (lf 13356032135) (lf 1116994424628641944) (lf 139104597409980) (lf 16241279077)) (node (lf 48930482233367) (lf 7315628109) (lf 3522881) (lf 48930482233367)) (node (lf 1417379) (lf 120410617757850) (lf 10200743952) (lf 1417379)) (node (lf 25841409253391) (lf 129758144315562) (lf 16912449571) (lf 25841409253391))) (node (node (lf 11543879818) (lf 103366643761306) (lf 3285391) (lf 16643981424)) (node (lf 14698143899) (lf 5973385299) (lf 3514795) (lf 14698143899)) (node (lf 100617059377319) (lf 1859683) (lf 10939990040) (lf 100617059377319)) (node (lf 7583703085) (lf 1990771) (lf 117659958689846) (lf 7583703085))) (node (node (lf 10134659219) (lf 175930450870320) (lf 3522847) (lf 10134659219)) (node (lf 120958896783500) (lf 52232775720983) (lf 3375473) (lf 120958896783500)) (node (lf 32438747504683) (lf 2007269) (lf 100066161770526) (lf 32438747504683)) (node (lf 102816619585683) (lf 112434676543674628493180980) (lf 12483166266) (lf 102816619585683)))) (node (node (node (lf 1543626759) (lf 12416639155) (lf 1693423836756607080) (lf 14630559834)) (node (lf 87421443301523) (lf 7047159881) (lf 3473719) (lf 87421443301523)) (node (lf 2214797329) (lf 14564368537) (lf 3219847) (lf 2214797329)) (node (lf 7315267629) (lf 1925227) (lf 14630469667) (lf 7315267629))) (node (node (lf 5033287691) (lf 33539064422427) (lf 1056863) (lf 16912449637)) (node (lf 972878684850667668) (lf 1728595) (lf 3293509) (lf 972878684850667668)) (node (lf 1876137) (lf 16980353243) (lf 12214255632) (lf 1876137)) (node (lf 1360112928808026126) (lf 68726792478765) (lf 11677491246) (lf 1360112928808026126))) (node (node (lf 96217938911371) (lf 4094124077) (lf 3416479) (lf 138555109113976)) (node (lf 14698111115) (lf 14832804051) (lf 3359079) (lf 14698111115)) (node (lf 8486322021408760414342) (lf 106994141370980030466244642) (lf 117657945423896) (lf 8486322021408760414342)) (node (lf 11879694504) (lf 1666395641519816786) (lf 128655075131446) (lf 11879694504))) (node (node (lf 14161240211) (lf 581699) (lf 3309861) (lf 14161240211)) (node (lf 18144022454287) (lf 47834326425623) (lf 3482023) (lf 18144022454287)) (node (lf 58827026554891) (lf 1612345848116068390) (lf 119857371365406) (lf 58827026554891)) (node (lf 8929061900174174208146) (lf 9298276040563618513076) (lf 14630469699) (lf 8929061900174174208146)))) (node (node (node (lf 4764917767) (lf 12282290327) (lf 1121530463204868280) (lf 14630649946)) (node (lf 118208171548823) (lf 12175256454401242972170) (lf 3391803) (lf 118208171548823)) (node (lf 811043) (lf 50033349713947) (lf 3473789) (lf 811043)) (node (lf 12685025453) (lf 1630362445917470794) (lf 15436374118) (lf 12685025453))) (node (node (lf 9597722763) (lf 1414163272302936090) (lf 1056893) (lf 133056342933606)) (node (lf 32437673615371) (lf 120410953392339) (lf 3342675) (lf 32437673615371)) (node (lf 1026919682631073954) (lf 16980353237) (lf 1875984) (lf 1026919682631073954)) (node (lf 96768768655502) (lf 138554371817700) (lf 126455514972206) (lf 96768768655502))) (node (node (lf 10671480967) (lf 8389107757) (lf 3547567) (lf 10671480967)) (node (lf 102815008776331) (lf 16443449557) (lf 3342697) (lf 102815008776331)) (node (lf 7046832169) (lf 1876069) (lf 128653061865496) (lf 7046832169)) (node (lf 63225610018867) (lf 16443662547) (lf 138550679928886) (lf 63225610018867))) (node (node (lf 1237015) (lf 630857) (lf 3309863) (lf 1237015)) (node (lf 10551681742394114621454) (lf 12617996333166656798742) (lf 3424627) (lf 10551681742394114621454)) (node (lf 90068884532266470469812234) (lf 1044962122311188646) (lf 128653464518686) (lf 90068884532266470469812234)) (node (lf 12685058227) (lf 2040023) (lf 917571) (lf 12685058227))))) (node (node (node (node (lf 1335431) (lf 16443220149) (lf 1892567) (lf 15369683030)) (node (lf 47832447000599) (lf 56630687883271) (lf 3440943) (lf 47832447000599)) (node (lf 10671571094) (lf 66526426882133) (lf 3375481) (lf 10671571094)) (node (lf 129205167055019) (lf 66527500754985) (lf 11678277678) (lf 129205167055019))) (node (node (lf 11208351879) (lf 833265998702641304) (lf 14020102025498824769596) (lf 15705350250)) (node (lf 118208171532423) (lf 128657491845258) (lf 3408193) (lf 118208171532423)) (node (lf 368681) (lf 120960977617098) (lf 3473791) (lf 368681)) (node (lf 1433647) (lf 129207851638955) (lf 16241680498) (lf 1433647))) (node (node (lf 11476885643) (lf 102816351084699) (lf 3187075) (lf 136355146301546)) (node (lf 10671579283) (lf 133605361344659) (lf 3391835) (lf 10671579283)) (node (lf 56628540203047) (lf 6376054815) (lf 16643981328) (lf 56628540203047)) (node (lf 3288719377) (lf 13577380161132188991536) (lf 138550143057966) (lf 3288719377))) (node (node (lf 3422740499) (lf 16980091067) (lf 3359007) (lf 3422740499)) (node (lf 14832328853) (lf 52232775721043) (lf 3178861) (lf 14832328853)) (node (lf 15637815465) (lf 1876195) (lf 10603487262) (lf 15637815465)) (node (lf 92487031319405306755432466) (lf 68727597867093) (lf 15369453626) (lf 92487031319405306755432466)))) (node (node (node (lf 89070240874630) (lf 170427993702422) (lf 2039929) (lf 133055269191766)) (node (lf 47832447049751) (lf 126458200121478) (lf 3359031) (lf 47832447049751)) (node (lf 18144022437905) (lf 16711885015) (lf 3473785) (lf 18144022437905)) (node (lf 8633913990596238000266) (lf 108807751456828358694338600) (lf 1335363) (lf 8633913990596238000266))) (node (node (lf 11275411590) (lf 1531963) (lf 139104597278908) (lf 16242221170)) (node (lf 10330573015638421454868) (lf 1663175) (lf 3547567) (lf 10330573015638421454868)) (node (lf 1482915) (lf 1810525) (lf 10603446288) (lf 1482915)) (node (lf 1360113478899417126) (lf 129207784521898) (lf 16912769148) (lf 1360113478899417126))) (node (node (lf 1171471) (lf 102816283967642) (lf 3293443) (lf 16912449648)) (node (lf 12550627475) (lf 7852466261) (lf 3162467) (lf 12550627475)) (node (lf 100617059360903) (lf 63229100089443) (lf 95667712540696) (lf 100617059360903)) (node (lf 7583703081) (lf 64329148555347) (lf 119858981978166) (lf 7583703081))) (node (node (lf 10403111059) (lf 175930450870304) (lf 3178789) (lf 10403111059)) (node (lf 120958896734348) (lf 48934106488855) (lf 3408241) (lf 120958896734348)) (node (lf 58827026571307) (lf 1892455) (lf 102265185058846) (lf 58827026571307)) (node (lf 133603213598867) (lf 139104664576213) (lf 136351925076026) (lf 133603213598867)))) (node (node (node (lf 2617368583) (lf 100617327796375) (lf 1693423836756607064) (lf 15369715802)) (node (lf 100615582834835) (lf 1663051) (lf 3506487) (lf 100615582834835)) (node (lf 319523) (lf 16711884953) (lf 3375485) (lf 319523)) (node (lf 11879686315) (lf 59930565173323) (lf 14631067738) (lf 11879686315))) (node (node (lf 2885902347) (lf 32439015923739) (lf 25636634718) (lf 16913309820)) (node (lf 1269787) (lf 63227623530515) (lf 3342661) (lf 1269787)) (node (lf 1482925) (lf 1810651) (lf 12482723856) (lf 1482925)) (node (lf 96768768688294) (lf 68727060930637) (lf 117659421818926) (lf 96768768688294))) (node (node (lf 10671480971) (lf 8389107771) (lf 3449251) (lf 10671480971)) (node (lf 14698373275) (lf 16443416787) (lf 3408231) (lf 14698373275)) (node (lf 1384489) (lf 1053968771944571042) (lf 119856968712216) (lf 1384489)) (node (lf 11879678120) (lf 1666395641519816754) (lf 12214730806) (lf 11879678120))) (node (node (lf 117108257235091) (lf 614467) (lf 3326245) (lf 117108257235091)) (node (lf 52229017165847) (lf 52232641372183) (lf 3539313) (lf 52229017165847)) (node (lf 58827831861259) (lf 1612345298024710182) (lf 10604027934) (lf 58827831861259)) (node (lf 4094074931) (lf 9150688575524852891828) (lf 1876035) (lf 4094074931)))) (node (node (node (lf 4765048839) (lf 828762948696850582) (lf 2072701) (lf 133055537627226)) (node (lf 100615582834823) (lf 15772377291) (lf 3440955) (lf 100615582834823)) (node (lf 1368227) (lf 12765570287955625001034) (lf 3359103) (lf 1368227)) (node (lf 15906250925) (lf 1630362445917470762) (lf 15704342563) (lf 15906250925))) (node (node (lf 10403029131) (lf 1414162721943142426) (lf 8658034801) (lf 136354877866086)) (node (lf 50029859659787) (lf 133605092925651) (lf 3359063) (lf 50029859659787)) (node (lf 1368103) (lf 1810645) (lf 15435874320) (lf 1368103)) (node (lf 96218677297294) (lf 130307833233580) (lf 128654538260526) (lf 96218677297294))) (node (node (lf 11745222791) (lf 12685107381) (lf 3383707) (lf 11745222791)) (node (lf 120407194820747) (lf 14564368533) (lf 3359083) (lf 120407194820747)) (node (lf 11879653543) (lf 827491) (lf 10201464856) (lf 11879653543)) (node (lf 63225475784723) (lf 1099011914909499570) (lf 12482797626) (lf 63225475784723))) (node (node (lf 17044108140563) (lf 11953940565911115726914) (lf 3162411) (lf 17044108140563)) (node (lf 10551960966121102983190) (lf 12617996332616565440534) (lf 3473779) (lf 10551960966121102983190)) (node (lf 102816082665643) (lf 1908841) (lf 10604118046) (lf 102816082665643)) (node (lf 12148170901) (lf 2039991) (lf 16643981379) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ce0e881c90a65 0x195e13a827b06e1 0x135232cc5330795 0x1484233465b8a42) (w 0x121a32ec4a508cf 0x1484252465f8a1a 0x198e06080fe8cc3 0x142a256c45d0959)) (q (w 0x199e25486658a1a 0x19a6285850d09e1 0x120a335c1d104e5 0x7441e5466d8a42) (w 0x104e1c084128cdf 0x116c294c529086d 0x19ce081867188d6 0x19d622f851f086d))) (q (q (w 0x148428346778a0e 0x115c28584168cf3 0xdc432d85068a17 0x126a33dc3810826) (w 0x132c23a467d8a42 0x19fe13f8129096a 0x136a340c677082d 0x1a0e1bb84db88b2)) (q (w 0x120a33bc6770825 0x19e424744838cc2 0x1a1614f83268cf3 0x11b2343c52109d9) (w 0x61c0df446d88ba 0x1a2e0a381ae8d13 0x9ca346c16b0499 0x1174295468f8392)))) (q (q (q (w 0x2640854691886e 0x1a5603081bc8d27 0x6c232cc3810cb1 0x2a4086469782e6) (w 0x1a6e12b826c8d33 0x1a760e481af0906 0xf1a26ac68709a9 0x10b234fc4190cd2)) (q (w 0x1292350c1990336 0xb4c14146a38cfa 0x40a352c3290696 0x42a353c2710cba) (w 0x27408346a9813a 0x26c04e85cc8d57 0x18408446ad820e 0x164e2c9800e8d5f))) (q (q (w 0x129a358c4570925 0x15d2359c5190a36 0x146c24e46b58686 0x165e2cb800e8d6f) (w 0x1ae631183430c25 0x3a35dc5af001d 0xcf4141458d8b1a 0x10da35fc34b0d7b)) (q (w 0xc5414145258a4a 0x1262361c6bf0d83 0x1842dc46918d22 0x1b1e30386c28d8b) (w 0x15c2cb46c98686 0x1b3622c84888d97 0x184a367c4ab0366 0x173a368c585068e))))) (q (q (q (q (w 0x185a369c5cd0686 0x3a36ac6070686 0x123a2cdc2830b36 0x19e4108448f8a42) (w 0x199e33384168daf 0x84436cc48f0949 0xdac1b6842a8db7 0x130628684c08dbb)) (q (w 0x148425f46df88d2 0x11a2370c507097f 0x162400744698d62 0x122427a85268b13) (w 0x1b8e0d98489886e 0x1462245c45d0915 0x116c23546e58a36 0x11ae030810c88b7))) (q (q (w 0x1b9e06e80570211 0x11cc0f3844d0919 0xdac1b6842c83cf 0x18dc2d7813c889b) (w 0x4a4229847688e7 0x11de150832a88a7 0x41a246c0550211 0x1ba606c85af812a)) (q (w 0x432375c187036d 0x3a376c0dd00aa 0x1242377c0dd01b2 0x1bce11d86f18d6e) (w 0xdd2263c51b098d 0x124a22bc45709b2 0xd1c2db44938cbe 0xd1c303465f8ad6)))) (q (q (q (w 0x1ad42b946f58af2 0xd1c1a286028d6b 0xa8419346b58d6a 0x5460a881be8def) (w 0x10dc13886610a3d 0x160c1a286208cc3 0x1bee1c083748df3 0x1bf62c183470c21)) (q (w 0x15f22c3c587001d 0x13ca37fc581069e 0xf8c20b470188b2 0x1c1629084de8e07) (w 0x1c1e1e286690831 0x126e22f849b0479 0x8a611681330451 0x8ae09881370455))) (q (q (w 0x1092116c1c704e5 0xad418143998732 0x13f628684fc8e13 0x137a153c2a70565) (w 0x1a1e1e384df8d0e 0x148427c470b873e 0x1242387c4ed0e1b 0x1062388c4fb0a36)) (q (w 0x19f428347138a0e 0x101c201863c8e2b 0x1824200860e8e2f 0xe0438347178e2e) (w 0x1422383c4350766 0x38408447198dca 0x9bc351823a8e37 0x1c7e28984448e3b)))))) (q (q (q (q (q (w 0x1c86094800108de 0x160a0b7c16f02ea 0x146c27d417587c6 0xf5c388820e8e47) (w 0x105c176820e8e4b 0x117c22a85070922 0xbb621a84f909f6 0xb9c1078679082d)) (q (w 0x10d417683d905e6 0xf8c1fd861085db 0xbce38b86130c12 0x135a22ac4a50459) (w 0x184226bc4fb0a36 0x182227dc63f080e 0x13ee27d83fb07fa 0x183a0bac1750b09))) (q (q (w 0x184233cc3f907fa 0x1c9e33c86510806 0x1ca62e684050c1d 0x1ca420584030bb1) (w 0x6c424182708bb3 0x111c22280008e53 0x111e0f18716888b 0xf62395c6e509dd)) (q (w 0x1bc4109472d87c6 0xa3c159472f8472 0x6f40cb818e8e63 0x4840df418f837e) (w 0x63e0c78197823e 0x95c13786a30479 0x78c11f46a3886a 0x117622e84a08e67)))) (q (q (q (w 0xdda250c3e3084d 0xd9c1ac4735828e 0x1740854737824a 0x1cee0b5823c8e73) (w 0xbb239ec29f0565 0x1d060f1873f87c6 0x10623a1c3810e25 0x116425547458702)) (q (w 0x1d1e1f0842a88b3 0x1d2609f816b037d 0x13ca3a5c1870375 0x944217445988b2) (w 0x1294139474d87c2 0x1d460f183da8e9f 0x1d4e1fd83f906b1 0x1d56202840906b1))) (q (q (w 0x17403086ef0315 0x484083810b008e 0xce619c82828ddf 0x83a3abc2dd07ed) (w 0x1d6e13787598db2 0xf543a3c3b10e8d 0x1d7e07183288ebb 0x6ea272c4f509c9)) (q (w 0x6ea3b0c19b033e 0x10c43b1c199033a 0x57c0dd47618ec2 0x57c01481548ecb) (w 0x6fa3b3c1bb037e 0x8ea3b4c18f008e 0x65c2c3476b83c6 0x146c2704587801e))))) (q (q (q (q (w 0x1db622e823889c3 0xa0a3b7c2e10861 0x1dce1a587718666 0x19aa349c05d0d25) (w 0x71c2a14775886a 0xc2c20c47778b82 0x69c0e487768ef3 0x1dde29987768ef7)) (q (w 0x10a23a2c4350e89 0xecc1e4477d8766 0x136628684d88eff 0xd2a286c13703ad) (w 0xc34141478185ba 0x124e24981ae8f07 0x13e41ea47858422 0x105a22fc34f08be))) (q (q (w 0x4c40e944f98616 0x1bc410741d383aa 0x1bc63ae839c83ab 0xdd23aec48f09d9) (w 0x135621a83cb09aa 0x6c23c3c189037d 0x18415946cd8d9a 0x165c1a185928f13)) (q (w 0x15362a6800e8f17 0x1cce39981e303a9 0x9fc000871f0961 0x76c0f087208963) (w 0x1e3616a834a8e3f 0x1d12095c12b001d 0xb7421547158e2a 0x17841a185e28f1f)))) (q (q (q (w 0x18241a186188f23 0x16dc1a185b88f27 0x15541a185568f2b 0x18341a1861c8f2f) (w 0xd5e1b383568f33 0x9ca3cdc335085d 0x4a23cec20f0db2 0x21407f41e783ce)) (q (w 0xde439b479f868e 0x1e861f1868086f3 0xd623d1c4c70a45 0x10aa1acc403080e) (w 0x11a408147a58346 0x199c13747a7841e 0xecc1ce46678882 0x1eae18982828f53))) (q (q (w 0x80610082070491 0x10da3b2c765037d 0x1a4410745238a46 0x149e29384368d23) (w 0x19c407f44f589ea 0x11a6234820e8f5b 0x10fc2e047af81fe 0x19c633886628f63)) (q (w 0x146428dc51b0a45 0x9fa3d9c4230a33 0x69407744b7896e 0x1ace3598428834b) (w 0xf14279c4f509e5 0x17142e0838109eb 0xec4201879507f2 0x133426147b58b7a))))))) (q (q (q (q (q (q (w 0x8fc22e852a8987 0xcfc1a547b7886e 0xc9a3ddc3050f73 0xf123dec7b50666) (w 0x12623dfc4130cd2 0xc141a54499895e 0x1f0603e8106895f 0x42a290c5210e25)) (q (w 0xa7c3de47138056 0x17123dac4010f6a 0x1ed63da87b107f2 0x147e21b85210a3d) (w 0x14862dd87b50505 0xdc23dac08f01fd 0x12cc13f47bd8702 0x1cae39584228967))) (q (q (w 0x146c24e47c3878a 0x1e3228dc23d093b 0x14842dd828305a6 0x1e3603e810a8a43) (w 0x196213fc4b504fd 0x133426444b589e6 0x1f16072832c8993 0x19de2de86770b81)) (q (w 0x12d62e084b50b79 0x1a1224ec49d0475 0x1f263ca87c78666 0xc823e5c33d0855) (w 0x147a190c4370f46 0x17142e083810f76 0x10aa3d1c5bd07f2 0x1e8c14147bb8d7a)))) (q (q (q (w 0x1f2414147a38b76 0x1ec420187a30b76 0x62a3d1c3f90b8a 0x1e8a3d8c2410332) (w 0x4941ab47a38802 0x7d609181f486af 0xd6a1fbc36d07ed 0x48c0f9435b824a)) (q (w 0x62e090818a83e7 0x5520c6c1210319 0xdb41fa4155823e 0x7c609181f087eb) (w 0xe421dfc36b077d 0xda41c9439186d2 0xf061b583c08727 0x1d5a1dec36b0779))) (q (q (w 0x4943a9475786da 0x1d5609287548ea7 0x1ec21acc12506b1 0x4640bd47b18246) (w 0x104e21f841282f7 0xa721f6c36507d9 0x4640be429d84ee 0xe3e1b0838e82fb)) (q (w 0xeea1f5c36507d5 0x9e415d43bb86c6 0x5e608c81788577 0xa220a5c1170295) (w 0x4741a9428984ea 0xd4608e835086a7 0x198a1aac11d06a9 0x1543c34663868a))))) (q (q (q (q (w 0x19ee21f867a8f0f 0x1a720cbc1970ecd 0x4640b7469d8886 0x113e227800082df) (w 0x2228c4510001 0x112c00044498892 0x112e23781288003 0x4a2237c4710251)) (q (w 0x14ac21b412988ea 0x11962668464886f 0x11e2238c513099d 0x144c23f44758a26) (w 0x112628a844888f3 0x2237c51508dd 0x141425940018a0a 0x118e265846288ff))) (q (q (w 0x9fa227c4cb089d 0x128c228427f8996 0x47e08f800e88a3 0x3a097c12f001d) (w 0x4840074125824a 0x48e091800e8243 0x3a096c12d001d 0x15a400744a38b1e)) (q (w 0x132e2ce800e8967 0x3a266c5a7001d 0x16ac00744cf8b4a 0x144e2d0800e8a0b) (w 0x4f2007c531001d 0x2c09e4007800e 0x36006813c8017 0xd4209ec27b06a5)))) (q (q (q (w 0x9ec1aa435184f6 0x4f61af813c86a7 0xd4a1a8c35f06a1 0xd9c1ad435386be) (w 0xd6e21e869a86ab 0x196228ac3470f69 0x10e425a452b887e 0x1eec2e383f90b8a)) (q (w 0xb0415f82d70f2a 0x1e8c29085bb0506 0xc24183827e857f 0xafe20082be84ff) (w 0xec41d987bb0b8d 0x16fc2dd8381078a 0x12d62e08307857e 0x104a290c1c104e1))) (q (q (w 0x19d425245318e32 0x13ce27983c88ad3 0xbea2c7c4590791 0x17122cec4170dc2) (w 0x13b425ac3f9096a 0xa0c2de82e10cea 0x168620187950b76 0x19d427687810969)) (q (w 0x16ec14185bd0b42 0x171422084030f2a 0x126410744b587f2 0xc1c04381d909ee) (w 0xc5416e854f07be 0x16f42dd85c10ee6 0x10142d882bf06ae 0xfe42e284030b6e)))))) (q (q (q (q (q (w 0x12d42dd82830582 0xafe1fc85c50882 0xefa183c0b70211 0x1f2c25ac42f0346) (w 0x14ce29983c88b43 0x134a2d2c56904e5 0xecc27945a788a2 0x95c06b85b289e7)) (q (w 0x3342b545ab84de 0x16ae2d585b38222 0xa0a15fc401057d 0x16fe2dd85bd867e) (w 0x9ba2cec0870b39 0xe5c21146598ad2 0xe5e372831f07aa 0x10ba34dc1e30f5d))) (q (q (w 0x66c1e046e184ce 0xd2a3b3c3a9075e 0x9c08f47a38b7e 0x19d427685328f5f) (w 0x14ce2e3842b0762 0x167433b84090b61 0x16741f185328b3b 0xc142e085c50b7e)) (q (w 0xae418a854f05ba 0xa0c3d1830d0b6e 0xafe15f85c30b76 0x141c137874d082d) (w 0x12fe26284bf095a 0x16aa299c5a706a1 0x16cc32c459d8ad2 0x16742e3879b04a2)))) (q (q (q (w 0x43c3cf459d8652 0xb742ce854e8b4f 0x16e43d182d3062a 0x16fc2dd8283057e) (w 0xc56052810a857f 0x197c2a7c0cd0651 0xd2c18682d30f2a 0x16fc2dd8283057e)) (q (w 0xee41db867e857f 0xafc18987a28773 0x10aa15fc5bb0506 0xfc61f884b5896a) (w 0x167615a8297064d 0xf2a2d5c29f0ecd 0xfda2d8c27308b2 0x7641254207840e))) (q (q (w 0x81c21845b3816e 0x114c27542078856 0x16ee16d878e89d7 0xecc2114207840e) (w 0x170e26883508b7f 0xaa615682a90739 0x16fa156c45309b9 0xa9419544dd87c6)) (q (w 0x9940c642a581ca 0x7f40f9418d849e 0xb222dfc24f049a 0xd6a2e2c32b00ea) (w 0x60c1e045c7839e 0xf6233bc3af0752 0x1d34137467f856a 0xa5c378474d8d02))))) (q (q (q (q (w 0x1bc6194832b056a 0xc9a3c7c2db0505 0x95c13745c58b8a 0x1ed606883288f47) (w 0x924126807303e5 0x112c23c81788f77 0x149427e83d482f3 0x1f26391852288f3)) (q (w 0x171634282d30b89 0x62a3e5c2d30d09 0xb5c34247cd8336 0xfc414147cf85c2) (w 0xb6e16d87ca87e3 0x1f2e0e681cf08a5 0xe1e1c3814306e5 0xcb23e8c08f0205))) (q (q (w 0x4223e9c2c701c6 0x198a3eac2b30092 0xa3415947d7811e 0x1f6e16183288fb3) (w 0xbea163c2c70f69 0xf8c33347b58572 0x1f7605081068ccf 0x17023a1c6750e85)) (q (w 0x42a2e0c2bf0886 0x59c1c947df8136 0xfa41f383b88fc3 0x1f8e0c2824c87cf) (w 0x93a2c4c0c70b11 0x15a41ad47e5830e 0x1c2e1d9870a8ad3 0xee61c5838d0771)))) (q (q (q (w 0x112a2c4c0c90b11 0x113a3f3c1c3038a 0x93a3f4c0bb017e 0x6fa0fec24d03fa) (w 0x6fa0aac76502aa 0xa7c2e247eb805a 0xcac03a83268b8b 0x199e12b866680eb)) (q (w 0x92a3f6c0cb0211 0x1cc12441ef83de 0x68402647ef849a 0xfda3f8c0e901d6) (w 0xca21eec3dd05ae 0x1b5c3a243398672 0x1c8c37846d7828e 0x78c1eb46f189c2))) (q (q (w 0x1c3e38783c48e8b 0xf2226bc4d707a9 0x6a41cf47f38762 0x136c27283c706e6) (w 0x1d6a3fac4350e02 0x1b6c139475b886a 0x1fde03881228db7 0xcb419582d50505)) (q (w 0x1fee0c285be8ff3 0x6fa3cec4350f39 0x1f523fec121023e 0x72430e47d580ae) (w 0x1dd608a87748fff 0xea218ac05d0629 0x41a3e6c3af0f9a 0x28c2a648018146)))))))) (q (q (q (q (q (q (q (w 0xd3c1ea48038aaa 0x201e1d883ac900b 0x6ba404c72307b1 0x78c106480b8916) (w 0x120e24181ae901b 0x203e252848f0419 0x1ca2408c1a30781 0x164a409c16b04a2)) (q (w 0x92a40ac0a50142 0x5ac403418d831a 0x92c409824e900f 0xb2416a832a9027) (w 0x2aa3e2c7c5102f 0x109240cc0030012 0x96411c47198e32 0x21c36d425983b6))) (q (q (w 0xd2a36dc115086a 0x2642cb481b8b7a 0x1ec1414095812a 0x155c3608095016a) (w 0x1b5435a86db00f7 0x1ffc1a1853b0686 0x71c40940b58686 0x1b2c083853b00e2)) (q (w 0x1fb4065804f00ba 0x83c0f18791086a 0x123c200861f00fa 0x14ec0e38273094a) (w 0x51c3c984350d6a 0x1b2a05ac343016a 0x42c083805d018e 0xd0c35a80b5038f)))) (q (q (q (w 0x2d408a807a816b 0xd0c35a86d50a76 0x2d63d586be80f7 0x1e2a03dc07b0da5) (w 0x1b2e35a80a50142 0x1ad403d81c7838e 0x71c35a407b8686 0xefc2dd41c78686)) (q (w 0x1afc05a822b0506 0x187a115c6d50d86 0x13c420086650e06 0x72c383877f0f26) (w 0xc1420d86210f32 0x16f429d84350696 0x1b5430d822b0c46 0xbdc17586d68457))) (q (q (w 0xbde0a3838109aa 0x1c0421183b90795 0x10d4284850f0dca 0xee439583c889ab) (w 0xf8c0ee84d5082a 0x1e4c200861f0e7e 0x165430a843505ee 0xeaa17bc3430bea)) (q (w 0x12540b587010fe6 0x42c03e82110f0a 0x1d9c3c982b1028e 0xbdc310875307f6) (w 0xa0c3cc82cb0396 0x1ad436a853b086a 0xbde19783430c46 0xd2c20d86c10451))))) (q (q (q (q (w 0xbde36a86d305ee 0xbdc36180b50451 0xd0c36a81c70456 0x1eac1a5407b80f6) (w 0xc1518730838f 0x8ae21a87788453 0x15c17bc0c90211 0x1ee35a807b0837)) (q (w 0x11c147837b037d 0x42c04a80990faa 0x1ec3ca86c50212 0xa3a1bdc3430d6a) (w 0x1f54023881902a2 0x1356084810b0006 0x9443c987150479 0x1f8431080ef06fa))) (q (q (w 0xd2c0e3830505be 0xe9c3c8804d067e 0xa9c0b581870302 0xac0df81bd0f12) (w 0xdec26a85970052 0x42c084806f016e 0x1ad403d86c50f2a 0x1e6436a83430506)) (q (w 0xcfe1a783d680f7 0x41a1bdc4890369 0x110c32744898196 0xeac408824c89ab) (w 0x1b4e3b684368d8b 0x1c26646d784ae 0x42a36dc62f0016 0x1eba381c09900b6)))) (q (q (q (w 0x1fbc0dd81b70086 0xb841fb4715849a 0x922170c431085a 0x1c6420a4215842a) (w 0x15402d812e8e33 0x5940b081b6825f 0x1cae13287ba82c3 0x63a1fbc76f07ed)) (q (w 0x9320c0c1bf0302 0xfd239fc17f0ec6 0x53c0df43f587ee 0x114c269813c87ef) (w 0x1d8e3b481088ea7 0x20023b6c0c71001 0xd3c2e9476f81b2 0x1e1613082488ef3))) (q (q (w 0xeba3c5c0290215 0xecc2be4791830e 0x10b61df842c8f27 0xcbc2574205840a) (w 0x9b23d7c4170f2b 0xa40de47d5901e 0xe041e347e1804a 0x15ea3f9c1c90fdf)) (q (w 0x135c1b847ff8dfe 0x10ec1d984f489af 0x6c4018823c89eb 0x20060b9866d0cfa) (w 0x149a407c173073d 0x154a341c34f0d06 0x1542408c5ef0616 0x6da409c5db0616)))))) (q (q (q (q (q (w 0x132022c1bd008a 0xfe07580ef007e 0x3be0b381630379 0x1d520b1c3370d49) (w 0xd9c1ac416786ce 0x1ee172807a86b3 0x2052020c0410099 0x10ec3bf47558152)) (q (w 0x128621c84a08eff 0x1ed23bec43b0ef9 0xd1c3e843438686 0x1f4621f87f28f6b) (w 0x1f0a3d0c4390f41 0xd841dc47c38876 0xf9e1b183e68773 0x137225fc441097d))) (q (q (w 0x243fd44dd887e 0x1a3e221868e8fe7 0x1b5a3fdc061054d 0x66c1df46d7887a) (w 0x42308052902b 0x14e1a783728003 0x1f72230c4d306a5 0xa3c3fd481d818e)) (q (w 0x19041c08654903f 0xea4025818a9043 0xab41c7418b8756 0x28405287fc855b) (w 0xf061e083aa871f 0x208e31e83810ca1 0x209631c83810c8d 0x184a413c00d0ff9)))) (q (q (q (w 0x1c52414c60f07c6 0xae41ea482b830e 0x18bc1f18636905b 0xf8c36d482f8c66) (w 0x2c00685050d76 0x192a36dc82f000e 0x5e2418c64f07c6 0xf8c2ed41798322)) (q (w 0x20d60ba85809067 0x1052409c8130b99 0x17c3ec48378702 0x10141ff88348fb3) (w 0x20e6380877e906b 0xd0a102c1370409 0xefc170483b8616 0x20f40cf82e0907b))) (q (q (w 0x20fe0e5852e85c3 0x146621c85190941 0x200a420c1e3041d 0x1532401c2e5014e) (w 0x9b22a6c0a1014a 0x1e9421746cf8d9e 0x3400381208f4b 0x23c04185549087)) (q (w 0x154404285cc908b 0x1c2654847908a 0x2126312800b001a 0x149a405c80b086d) (w 0x23c108484b8876 0x213e241826c909b 0x5ea428c11104dd 0x5ee11c823b006e))))) (q (q (q (q (w 0x1aca429c35b0c91 0x15a2359c35b087a 0x11043264569887a 0xecc40748558886) (w 0x156c088857a90af 0x1734423869a90b3 0x3b619780ec8d37 0x10a242dc15306f9)) (q (w 0x1442b9485d887a 0x1d563aa810690bf 0x218604d80610215 0x218e38180c90b25) (w 0x1d4a432c5ab0d69 0x52a3a9c3e307d2 0x203400d817b024e 0x19f4247884103c6))) (q (q (w 0x5ee00d814a824f 0x219e20a8421078d 0x1d122d7c0c70b5d 0xf123a2c60f1052) (w 0x105420c829107ce 0x1c0426d86650f7a 0xe040e7884b0a4a 0x21ae272839e90d3)) (q (w 0x63a436c29f00e9 0x16c2c9486f80be 0x2f605e844490e3 0x15a43e5846110d1) (w 0xb041414569887a 0x1282439c6b510d3 0x107c30888290f5e 0x21ca3d7c60f087a)))) (q (q (q (w 0x76c36b48758c0e 0x18142f9860d0ad2 0x21de0b585cd0b22 0x2dc43cc3370655) (w 0xa7c29c81130d46 0x5ac2b988770d6a 0xf3439387170c16 0x1cdc43284368d47)) (q (w 0x1eba432c43d083e 0x145c12b886507f6 0x127c33e845d0cca 0x1a8c30781e30472) (w 0x5ac12b85cd0c16 0xecc435884a8d47 0xcbc35286028f5f 0xe0443984f48d4b))) (q (q (w 0x1c62432c6070c1a 0xf8430683b30702 0x1c9c1ab886507be 0x10f41e684010e2e) (w 0x1a8c1abc39504ae 0x3dc21b43df8bc2 0x95c21e884104de 0x1ac425285cd0c1e)) (q (w 0x8e424f867d08ba 0x5ac1ef860f03c6 0x15cc2f082570b9a 0xf7e02f859281ef) (w 0x15a428383e90829 0x127e1c0843d0cea 0xec429c81d10d65 0xa7c34283ad065e))))))) (q (q (q (q (q (q (w 0x183424f86b510ea 0x18142f987170e4e 0xf3430582570b22 0x11f42408126875b) (w 0x224093c037089e 0x210411c823b0036 0x78c247867d041a 0x210407c823a8113)) (q (w 0x10f4247867d0cea 0x3e630781e304ae 0x14e224fc29f0d69 0x129413785698226) (w 0x16442f980890d47 0x183c2b98257087a 0x1a9421440898b9a 0x127428b80b70182))) (q (q (w 0xebc1d8849f0cea 0x10f430387370756 0x78c305857304ae 0x222352c5cd0c1e) (w 0x69c1d686a506de 0x3e4351408986ae 0x17342b98257087a 0x2262f080f70112)) (q (w 0x8ec03e80b708d5 0x78c247867d1082 0x19400d812681ef 0x2104406823b0472) (w 0x9bc252848f0cfa 0x12941ad401b83c6 0x65c05b873a81f3 0x14e2093c10b0212)))) (q (q (q (w 0x1c0430683810cde 0x95c21e826f0956 0xf3439386090bc2 0x4542d7855486af) (w 0x16c02a85390b26 0xd6c0e087e0875b 0x1bc25281890b26 0x42c084867d032e)) (q (w 0x95c1ab83ad024e 0x164a093c0890bc2 0x65c014866f808e 0x42c084806f0ec6) (w 0x2240938357075a 0x3dc25241278802 0x183c12b843d04de 0x1cca07bc5e10b9a))) (q (q (w 0x1f40cb80b702d6 0x17341d6810b0212 0x3de30780f70bc2 0x1b9411c83990e89) (w 0x1294253867d0e1a 0x16442f9801b04de 0x183c0f18257087a 0x6e27d841f05e6)) (q (w 0x1f405b86f31081 0x6c1d6810b0212 0x183c0f18257034e 0x173409380f706de) (w 0x19ba00dc0890bc2 0x22603781bb0fc2 0x1bc08a88630aa9 0x3de1d6810b0212))))) (q (q (q (q (w 0x6f40b5813f0e5d 0x10f438e41278376 0x58c30142f384ae 0x181c17980b70182) (w 0x178400d81d90ae6 0x1fda179c5730ad2 0x1c0c083810900aa 0x129429081ba86af)) (q (w 0x164c33e812f008e 0x2dc039823b03e2 0x6c0ec83570e06 0xbcc2f08257087a) (w 0x1c402d80aa80e7 0x8ec05b81070212 0x1cc13784a50cfa 0x95c21e801b03b2))) (q (q (w 0x8ea038c2f30bc2 0x42c05b807d03aa 0x173403883ad0212 0x178412b801b03b2) (w 0xe0438b401b85e6 0xd042154071882a 0x1c41f083c90762 0x12a425586650e02)) (q (w 0xfe4221861104de 0x7041e682510c1a 0x1ce38083c880e3 0x10c41d8858f04e5) (w 0x18341a084430382 0xd2a038c61300e2 0x1b1c30940ab8d82 0x11042d2412f8036)))) (q (q (q (w 0x7c6200860883ab 0xe0420a8747078d 0x1141ef81bc85e7 0x180c1638211027e) (w 0x1294233848f0cc6 0x17342b9884704de 0x11041fc8610808b 0x17840388251008a)) (q (w 0x11600d86130682 0xb1e21783ef0505 0x184c3038341008a 0x112a022c01b025e) (w 0x110c306435788ea 0x78c022860e8733 0x9aa1d6c5cd0bc2 0x15cc42381c10eb2))) (q (q (w 0x13c093426b8b9a 0x211c3ad826b0f4e 0x19fa093c5cd0ae6 0x180c3cd832907c2) (w 0x124405b80c10e46 0x1e7430788410d36 0x211c30981c100e2 0x49c12885cd0ae6)) (q (w 0x18240a981b880e3 0x164c1a7804f02d6 0x34430580fd047e 0xc9c150829f016e) (w 0x15cc33186030652 0xf841eb83d9056a 0x116c35b8723085e 0x183c42084970922)))))) (q (q (q (q (q (w 0x49c1288071008a 0x17342f0812f108e 0xeb42b9801b0c26 0x1c619a86b4808b) (w 0x6c30983410089 0x1832022c5730ad2 0x184420c80fd8702 0x10041fc83050c12)) (q (w 0x9bc25486650696 0x17342f081e30c1e 0x4be05b8106824f 0x1784107807d0476) (w 0x1294247867d0b9a 0x49e022812704de 0x42207bc0f70a71 0x3dc09340898112))) (q (q (w 0xb1a093c0450732 0x21c20dcc6130c0e 0x41c08580c70192 0x6e4307884100fa) (w 0x70413984a5091e 0xc641a541b98732 0x226044810a84d7 0x41c08580c710e1)) (q (w 0x31c03680ea858f 0x16c02a8593058e 0x6c2e681b90112 0x17840938251008a) (w 0x184a022c04501ee 0x6e022801b0682 0x13ea022c43f106d 0x7241ad406d828e)))) (q (q (q (w 0x13441a983868113 0x54222844f0896 0x6bc108817102da 0x784336848f0cb6) (w 0x1b3c25281e303b6 0x95c21e835b0faa 0x72430640f7828e 0x134c0b88450824f)) (q (w 0xd4411c814500ca 0x78c40688410ed6 0x16442f9860f0e8a 0x123c33e870d03e2) (w 0x49c07b835b094a 0xe542f986050b22 0x16dc30982570c22 0x3de2f085cd0036))) (q (q (w 0x18320dcc48306b5 0x5cc30981470d3a 0x4f440741f18c16 0x113c22584d1076a) (w 0x9640f181e1088a 0x19f438288010472 0x6e425281450282 0x49c0b9825706b6)) (q (w 0x17cc07b860b03e2 0x16dc2e685910c0a 0x3de2f0801b0c26 0xdcc1bb83890511) (w 0x112c26884b906a6 0x54222844f08a2 0x784247865b0422 0x5c40b681e303b6))))) (q (q (q (q (w 0x6e43ea86cf094a 0x51c12b843d06b6 0x8e40f186788373 0x7c60d784850d6e) (w 0x164430285f30371 0x13ec09383950c26 0x7c20dcc40f0b9a 0x5cc093806d04ae)) (q (w 0x3dc20781b90c16 0x184c00d85b70b9a 0x504106406d8bc2 0x2e605c80bc81ef) (w 0xe1a05ec1730da5 0x78438f845108c2 0x1f443ae820c8373 0x124c10641e1828e))) (q (q (w 0x7407e837483e3 0xd441f283d6803b 0x84207ec4d10252 0x123c32d81b9003a) (w 0x213c252817102da 0x18142f9812704da 0x760a384410b22 0x740b98127109d)) (q (w 0x1f5200ec1470882 0x78c00e41b9824e 0x760a384410372 0x199427682f30c19) (w 0x49c0d784870cda 0xd040a384410462 0x7843064289803a 0xd0414484310762)))) (q (q (q (w 0x111c00ec01d04a2 0x6c2db806d0c22 0x1c5a0f0c5e10b9a 0x5c40b6844f01fa) (w 0x83c11d823900ca 0x1294247867d0e1a 0x18142f9812704da 0x5040a2801d0b22)) (q (w 0x9b207ec4410372 0x8e433e84a5024e 0x11040f080fd02e6 0x6c2db806d0c22) (w 0x24a07ec5e10b9a 0x105c07d80ad00ca 0x1c9413981b1047e 0x12b4245845d0a0e))) (q (q (w 0xf5c280870d0f92 0x11c41a884010c1e 0x504094844b08c6 0x164430281f1028a) (w 0x24e1f086090882 0x1552039c0730929 0x4a422780810156 0x83407b820f028a)) (q (w 0x1834049817100e6 0x49c218842f0762 0x164430386050be6 0x761a0801d0882) (w 0x15ca039c3410861 0x6941df4081908e 0xd2c360831905be 0xd041ca860700e6))))))))) (q (q (q (q (q (q (q (q (w 0x95412981e1003a 0x17342f080fd04a2 0x1844036801b0b6e 0x1b430380b48037) (w 0x11c3fc401b8036 0xd3c1ed401d875e 0x106416783ec80db 0x13ac1dd4073882a)) (q (w 0x148c27083a28127 0x218435a40ad869e 0x12843ca841281f7 0x129c25486e50cca) (w 0x183c414860d04de 0x184c12b843d080a 0x182400d86110bc2 0x1d5207ec01b0812))) (q (q (w 0x6c05b830700aa 0x6c1ff80fc824f 0x696220827281fb 0x69430681d10a71) (w 0x18442208675094a 0x6e41ff801a8373 0x8f43a483728373 0x9bc252867d0cb6)) (q (w 0x9ac3c0843283c3 0x7820f8c2510682 0x199411d841507a2 0x9bc25284a90cfa) (w 0x3ec093806103e2 0x183c21a85e10d6a 0x10243048381080a 0x3f40dc860d0036)))) (q (q (q (w 0x81c1a540fb8c22 0x3ec0f0c335024f 0x3ee07e801b080a 0x13c25283070935) (w 0x1ad421a872904e2 0xfd4350423d82e6 0x62c1d581370332 0x72411e860b02ce)) (q (w 0x101436481f10c1a 0x3f400d85e10c06 0x3ee07d85b70372 0x3ec19a8405024d) (w 0x69207dc0fd0036 0x14e40e887ef08b2 0x3f630683b10c22 0x1822093c4ad04e5))) (q (q (w 0x10d400d840901fa 0x6c1ff80fb0372 0x3f608a855481f7 0x20e4255418b8a72) (w 0x69606681068333 0x10c0dcc81d0b25 0x26c356810b0e72 0x62c2b485730412)) (q (w 0x1cb207dc0fb0036 0x17c0de418b8572 0x9d413c82fe83e3 0x8fe0de85c0847b) (w 0x704027813f0356 0x23c23485148357 0x9c602c876484d7 0x1152144c05f037d))))) (q (q (q (q (w 0x21c2a542c78cea 0x210a172c2e5108e 0x51c37142f38016 0xc6606085c8860f) (w 0xd4e22081c90b49 0xe821b9c3b90795 0x3426743758d1a 0xf6a1c3c00b000e)) (q (w 0x113a1c4c1e30572 0x1f0a061c0c3018a 0x51c02940c58766 0xeb641f857e8733) (w 0xed62f681730c85 0x1f321c3c62b070d 0x30431143b9853e 0x1e8432543d98be2))) (q (q (w 0x5cc32443df8c9e 0xf7c32643ed8be2 0xdce1b983c887bf 0x192c3218831067d) (w 0xfd609083ae867f 0x133a20fc0db0fb9 0x10ce26585050e86 0x200a010c021005d)) (q (w 0x26c2a6402f813a 0x27610482e48137 0x1fba102c2030409 0xcf42d042e5887e) (w 0xab61b082ac867b 0x1d4a0bcc11902f1 0xd8c0494361823a 0xd8e08d871e8127)))) (q (q (q (w 0xcf21b9c43906e5 0xd941b0433d87de 0x111e21d84f286c3 0x115605280a10241) (w 0xcfe326833f0c75 0x1934306883109f1 0xb9430e44618abe 0x66e0cd82f288c7)) (q (w 0xe5e2638723072d 0x119e2a3830b0a59 0x2082234c8110bc1 0x17ca241c51f0f42) (w 0x19a4209423d847a 0x7b409142e585ca 0x147c2418822890b 0x121e02c82288907))) (q (q (w 0x1882241c48307bd 0xb92231c61908c6 0x4841e0448f8762 0x124e0e481ae8923) (w 0x48224ac3431045 0x125e126824b03da 0x126e0918121049d 0x32250c33b0651)) (q (w 0x15434c400d829a 0x46c08e83da894f 0x1b615c806c8237 0x12a633a84a50e99) (w 0x1cc224bc7e3092d 0x182a255c0490086 0x1a1a25cc57d068e 0x13ae21a88570766)))))) (q (q (q (q (q (w 0x75a0d2c0a50349 0xec434f44f382ca 0x123a27cc1e1060a 0x123e217843107c2) (w 0x78418283bf0346 0x13ac2c280710ee6 0x1bd42bf81c90702 0x16041a7856f0dfa)) (q (w 0xd1c2bd84b9068e 0xffc00183b901f6 0x197c202840902ce 0xb6c3b944fb834a) (w 0x53c02f818f0506 0x69437a800309f6 0xb9c17584d689f7 0x996132848e85cf))) (q (q (w 0xecc172c2e705c9 0xc1413283be85d7 0x1bd4038877303c2 0x197c2bf81c90dfa) (w 0xbac36841e1868e 0xe0437f81e1106a 0x15fc2bd85810392 0x13ec1ff86fd068e)) (q (w 0x197c20484050972 0x7242d84265834a 0x15cc32f84350ad2 0x1bf420486090702) (w 0x99430683ff034a 0x9841ee833884cb 0x1c4218842b048a 0x1bfc17242618dea)))) (q (q (q (w 0x160441a83b30702 0x10141a3857f0af6 0xe0438542e58812 0x1764304860d069e) (w 0x205413086d105ca 0xffc37e8209086a 0xa240b584090972 0x13ec0a781bd0382)) (q (w 0x9960d2826500be 0xebc2d582450f35 0x1fe43e78167053e 0x13ec132829f0506) (w 0x21ba0b3c1a50dea 0x102c0b341a5829e 0x1ad4365873882cf 0x15ea0b3c1670006))) (q (q (w 0x1612132c619068a 0x185a172c623068a 0x59a175c579068a 0x1843fe41678816) (w 0x18741a2857e87bb 0x16e41a2856a8857 0x10d41c085b0891f 0x164c1a384b289af)) (q (w 0x18241a3857a89f7 0x18341a3857e8a43 0x141c178845e8a9b 0xbc617384130cf6) (w 0xe042c086ff02ea 0x1dca22fc6fd068e 0xe0427586d109f2 0x1ad437a84350dfa))))) (q (q (q (q (w 0x1bfc2b7865f0392 0x153435a834703c2 0x7b40c641e18972 0x1ad40f080fb01c6) (w 0x6361ff816709f6 0x1fd4173850f0825 0xd1c2c086ff106a 0x1d7c07d41e18702)) (q (w 0x201426e82b5065e 0xd3c3fa84ff0a3a 0xecc0f0860f1052 0x101432f818d0da2) (w 0x1bf41c084b90d6a 0x15340b384fb07fe 0x1424115418d8a42 0x10141a385810de2))) (q (q (w 0xfcc00641e181a2 0x1dc171818f0ec2 0x1b0414182b10586 0x12e437a81e10a96) (w 0x15341ff86fd0702 0x1bfc35a807100ea 0x6342028521068e 0x982006c16709f6)) (q (w 0x38c0f6824f102a 0x3ea03bc3ff0d6a 0x59c27d8077001a 0x1bfc41a82f0801b) (w 0x1de1c083470b02 0x10520c6c77100e9 0xa5c3d484e30cca 0x183c414834f031a)))) (q (q (q (w 0xe0400686d100ee 0x10d425c83ff0dfa 0x148435a84050dea 0x360b384fb0a9a) (w 0xa7c2d5807100e9 0x1cdc0b384fb001a 0x1f12006c6b5080a 0x12e2038c00901ca)) (q (w 0x205c196407788be 0x2415084ab031b 0x59c00684050d6a 0x186c1a2857c801b) (w 0x187c1a2858083c3 0x36205800c8457 0xecc21a83050f7d 0xecc3df42618702))) (q (q (w 0x10d43138637105e 0x137c1e242f18702 0x2012196c435073a 0x104e21a83b30e1e) (w 0x4dc0d187570f35 0xefa22fc335040e 0xcd4103845f0b8a 0x137606d87da88bf)) (q (w 0x101422fc45f0ee5 0x11da26fc3350dba 0x102c26f44e381be 0xf8c13044df87fe) (w 0x141428984cb099a 0x59c20f86bb099e 0x101439b84df0b56 0x13ae1a5800d09c6))))))) (q (q (q (q (q (q (w 0xe041a782e70a61 0x13341f183b30846 0x164c28285130996 0xb9e21a86bb099e) (w 0x63220fc41f0019 0x107c17380df0542 0x137c2d5800d02ce 0x13ac19784050e6e)) (q (w 0x3ea06fc3ff0816 0x434025821b049e 0x1ec0b384ab0e62 0xb9e006805701be) (w 0xb9c03d81670371 0x3620580df001a 0xd2a06fc2c50ebd 0xd1c29c41678f06))) (q (q (w 0x6e62a681cb075a 0xb162f083470add 0x15b2006c4090019 0xb9e00683470e82) (w 0xbc631282f10c55 0x342b683470b99 0x107e1a38580875b 0xb9c2c044238e2e)) (q (w 0x3400d82c5068e 0x16ac20382f085cf 0xc3c3c183670c66 0xd3c19644cd860a) (w 0x13341a5432d8766 0x59e36e8166899b 0x1d042c044cd899a 0xb1600d82c5068e)))) (q (q (q (w 0xd1e21a850b09e1 0x6e41bf885b0cbd 0xecc21a877f078a 0xf8c20f437f8a9a) (w 0xdfa20fc6d11052 0xd1e18286fd068e 0x13ec1a382610a41 0xc9c15782e70ebe)) (q (w 0xa0c2a682d30dee 0x1bf420f86d10dea 0x98626684b906aa 0x7cc10081ff05c5) (w 0x10940b582510492 0x13bc38286e50742 0xabc27d837f09da 0x1bdc193875f052e))) (q (q (w 0x1bd4141800d086a 0x153425c83b306aa 0x1c427d41ff899a 0x1c2100c28d055e) (w 0x4cc0f940718542 0xdf40b583930492 0x13c01381b90362 0x343ec82b30cbe)) (q (w 0xa5c192837483e7 0x1b94212825103e6 0x13b4277848b0e0a 0x80427d837f09ee) (w 0xa0c21a81ff0586 0x12e41d983550dea 0x1c626680710a9a 0x183c196859d0825))))) (q (q (q (q (w 0x1b442a680770702 0x133425c86fd083e 0x98403882c480ef 0xeb400680770a42) (w 0x133437e841f0da2 0x6c440383c880e3 0x140427f848b0e02 0xf542114077886a)) (q (w 0x17c32f81b900ee 0x804092873d009e 0x1d42a682e7054a 0x1a1415a84cd093e) (w 0x16ac39b836f069a 0x1b4437e841f00e2 0x1bd40e34071899a 0x117a038c071099a))) (q (q (w 0x71c03884cd0dea 0x173a038c4cd0dea 0x6e6006856d068a 0x7ce2f183450add) (w 0x7fe03884070d69 0x74429d83450a5d 0x105428787010796 0x10ac0ff82650702)) (q (w 0x8ac21a86f907c6 0x1ad41fe807105ca 0x1e0c35f41ff80e2 0x1c435a82eb03fe) (w 0x14820ffc40300e3 0xc142a684010e0e 0x1b4437e84b900e2 0x202100c34b03fe)))) (q (q (q (w 0xcf41414081813a 0x804130c6dd013b 0x80603883f900e2 0x7fc37a88690d09) (w 0x1ad20ffc0710402 0x1c603881ff0806 0x7fe18786330505 0x312100c33700e1)) (q (w 0x20bc31286270702 0xa8631586370c66 0x1af417283e30189 0xcbc0f0842b0702) (w 0x8ac37c82eb00e2 0x80435a840704ca 0x51c0c3848e818b 0x1264420821103e6))) (q (q (w 0xeac03e84150a22 0x1f0c15783b10606 0xb54172876707c6 0xe041a482830d7e) (w 0x101c13280c50856 0xcbc21a822b06b2 0x6e417586b500e2 0x1ad420182010df2)) (q (w 0x80435a83fd0402 0x150c08a855e80e3 0xa2c0538302818b 0x4b424841b980e2) (w 0x7860e884d6825b 0xe82096c1250259 0x6643ba41f38766 0x78431c419983a2)))))) (q (q (q (q (q (w 0x16c441081990c8e 0x80608a843503a2 0xc343c182f103fd 0x7820ffc407060a) (w 0x1b043dc41e1822a 0x8ae36a81990f2e 0xcbc15087831035 0x101c20181ff0696)) (q (w 0x9961a0834a83ff 0x9941a486dd0f05 0x182a0ffc1ff0543 0xa0c29c87990456) (w 0x1ae4115c07b0daa 0xb7435f42a583fe 0xa0c15286bd096a 0x552152c1ff0daa))) (q (q (w 0xff415242af830a 0xb4e2de81c6858b 0xfc2115c2c50455 0x1b5411586130d7a) (w 0x8ae03d82a5058a 0x151432281990ac1 0xb160e88536854b 0x1c04212877f04ae)) (q (w 0x105c284850f0dca 0xb761d9843507c6 0x151c171c1990ac5 0xcdc11542dd85ba) (w 0x7fe1fe81fe85cb 0x153a173c62b0505 0xb9417382eb8582 0x17b2178c0710456)))) (q (q (q (w 0xbc432587410e36 0x138c26e84cf00ba 0xb9411580710c9e 0x175c32681ff0c1a) (w 0x17b2178c2e7001a 0xbb419c81e301c2 0x12d432583e105ae 0x175c17382f104c2)) (q (w 0x34306862b0c9a 0xb940ff822b00e2 0xb5e3a085ea84c3 0x6c13082a505ba) (w 0x802176c00d03fe 0xbc62a0855d0802 0x1562175c2eb00e1 0xa0c29e81998332))) (q (q (w 0x8ac13082f105d6 0x1b043b942eb85ca 0x1dfc22c826c85e3 0xc3e21a81d104ae) (w 0x189c192c53d0bce 0x98411582eb05e2 0x20443a082a485d7 0x7fc00d826105da)) (q (w 0xb742ea42ed801a 0x3417682a51026 0xa96175826103fe 0x1a4c007830f0b19) (w 0x1c4271828309ba 0xb5c32242dd864a 0x984172822b05ba 0xb5e00681ff0036))))) (q (q (q (q (w 0xb5c16ec5d10155 0xbac172800d054a 0x191c1718260854b 0x141434982a50a8e) (w 0xa94319828309ba 0xb94115807109c6 0x78c2008652854b 0x74410081150f3a)) (q (w 0x21c2f8854904c2 0xa942ee81ff0036 0x1a4c1528565001a 0x18dc14184dd0d76) (w 0x8ac03884e3054a 0xac408441ff85ca 0x1c40ff80e10656 0xa0a0ffc2e50456))) (q (q (w 0x80636e84b50f02 0x71a0ffc2e503fe 0x7fc115862b0ee2 0xda4113841c84c3) (w 0x89e09d813506da 0x341a483330506 0x18da152c1ff0456 0x71c313853d0332)) (q (w 0x6660ff8261054a 0x7fc0e3c6dd07e1 0x6660cc822b066a 0xc5c130c3370695) (w 0x66611581ff0332 0xd9c14182c10f8d 0x100c00d807b0b56 0x4320ffc199001a)))) (q (q (q (w 0x28c096422b80ba 0x6e415882a30216 0xd2c14182d50ece 0x6e63c1819900e2) (w 0xa8c05180a70b35 0xdac1e083a90dde 0xd640dc81390502 0x6c051c19900e2)) (q (w 0x1cf20dcc00d00f6 0x1d4096805d051a 0xd9c39b877109c6 0x7fc0dc829f0b56) (w 0x1c20dcc19900e2 0x78439341ff8dce 0x15543cc85390e2e 0x78603d83cd0806))) (q (q (w 0x19b40ee84ed06e5 0x72c03b81b107ae 0x19dc15f816b069a 0x13c1588061049e) (w 0x36408381090fee 0x7fc03884350b26 0x1ae400685cd0c1e 0x14e42f985910f32)) (q (w 0x6e430382830596 0x78405188290332 0x1743f6407780f6 0x28c038861100ee) (w 0x181c16981b900f6 0x1fe202ec07b0146 0x38414f85ab06ce 0x66403881b900ba)))))))) (q (q (q (q (q (q (q (w 0x1de07380b280bb 0x6c37481ff0259 0x17400686930146 0x4b2051c19900e2) (w 0x1dc427180750d26 0x1ec14f85ab06ce 0x664038805d0146 0x1c613d853280bb)) (q (w 0xa0c35e83ef0dc1 0x3420186070036 0x172006c07b00ba 0x6e02e81670682) (w 0x6c02e86070d7d 0x7442c740a380f6 0x1eac10383b10eea 0x1af436485550146))) (q (q (w 0x181c30187990a72 0x10d403d800d0036 0xb6c1a5400d80ba 0x3419a86dd0506) (w 0x19d4006c19900ba 0x10fc21c864e8037 0x1ee006865880bb 0x28e21c843b0c99)) (q (w 0x2ce006814706f5 0x15fa073c1430421 0x3436b41678f26 0x6e60e4826c8333) (w 0x13520e5c00d0cc1 0x61409041e1887a 0x70412887148243 0x51c2eb41ff84de)))) (q (q (q (w 0xa6425842078c76 0xa8e00685248533 0x9ca0eac00d03a9 0x3419041ff83fe) (w 0x3fe00680fe854b 0xbe2081c00d0205 0x3408042bf801a 0xb2e006831e8203)) (q (w 0xbfa16ac00d05f9 0x3417d42d7801a 0xb8e006832285b7 0x19ca172c00d0d4d) (w 0x343d042eb801a 0xbc6006869085db 0x10da17cc00d0d01 0x3429142fb801a))) (q (q (w 0xbfe006852885fb 0x1eda187c00d0a4d 0x343d6431f801a 0xc8e00684f48643) (w 0x11e2192c00d0d05 0x343d9432d801a 0xce600685188667 0x212a19ec00d0939)) (q (w 0x343d74345801a 0x2f600680bc868f 0x2b21a6c00d088d 0x3440540ad801a) (w 0xc1e006830686b3 0xd4a1b4c00d0a35 0x342414353801a 0xdce006874286db))))) (q (q (q (q (w 0x10ca1bac00d07bd 0x3428f437b801a 0x8f6006823c86ff 0xb1a1cbc00d072d) (w 0x3433842c7801a 0x3600684a8875b 0x85c0918025037d 0x941fb43df83da)) (q (w 0xfc60dd85c087df 0x20642380810ad9 0x40a1fbc85f0a71 0x18c07f441380a2) (w 0x9b2031c07f015e 0x5c4227812904a6 0x6c40a0814502da 0x1fe256848b0366))) (q (q (w 0x16f203bc0770695 0x12b413641b38c5e 0x1b9417e441785f6 0xd2c31786c0883b) (w 0x4542a241b38366 0xc7a0d9c1b30ac2 0x9440e5441f82e6 0x36220800c8847)) (q (w 0x48a215c14f0d11 0x93a091c28900b2 0xa9a219c1ed00de 0xae41524435850a) (w 0x10de15c82e2854b 0x1e0058007104d 0x782173c44305cd 0x78617382810d7e)))) (q (q (q (w 0xb9a140c1bf0b81 0x78642a81e10626 0xbaa173c01b0e9d 0x78400d431383c2) (w 0x11060f0807a8873 0x6c276444784a2 0x21416d44598796 0x78418f445f8616)) (q (w 0x120e0f082fc88f3 0x12461ed848f8e46 0xbc224ec1e105fd 0x12a60f1849f83c2) (w 0x2258c1110f3d 0x2fc05d828703a2 0xb5c081868f04e6 0x604281110962))) (q (q (w 0x1092042c4c305ad 0x78419640bb883a 0x12c6261849c817f 0xbf225ac1c905cd) (w 0x7840e544b99012 0x41c06580fa899b 0x44c2b940998132 0x14e407e85390132)) (q (w 0x1fb402b85928133 0x44c2aa85730dd2 0x14e404c80fb022a 0x3fc22d849c8133) (w 0x3fe272830e81fb 0x2ee1d9843b0175 0x68e0d1819f1055 0x12d2183c1e1060d)))))) (q (q (q (q (q (w 0x7dc0f3443b8886 0x7de0a9828883cf 0x78404c866b0a71 0xf8402244b5894a) (w 0x78400d84b489ab 0x78417d44b58c1a 0x107620e842889af 0x6143f98401032d)) (q (w 0xdf407783928853 0x1bc08544dd87f6 0x7440e544df8d5e 0x78415144e383c2) (w 0x64c0fd872089d7 0x18c057815b0026 0x4e08180b104e6 0xe1a031c2570839))) (q (q (w 0x2be131814d04be 0x2be057814f092d 0x2c606780d3099d 0x108a057c14f015e) (w 0x150c24b81e10226 0x1bb402181c10afe 0xc05781bf036e 0x6741c34103830a)) (q (w 0x53610181b702c2 0xcfa0adc215043d 0xa8c41e816189fa 0x76437581b70482) (w 0xb840b082a283f7 0x58402f868882c3 0x15fc08981ca842b 0x94412081bf00b6)))) (q (q (q (w 0x7ec0e08543042a 0x582098c1d90262 0x6dc0ce819f0756 0xffc098838702fe) (w 0x2bc20284090e6e 0x7b426781e903b2 0x56a081c1e10206 0x2bc081821f029a)) (q (w 0x88c13384608263 0x80c00d83870a0e 0xffc10f840503c2 0x4c40bf80af0816) (w 0x88c1c3414d8206 0x81441e415b8442 0x56c2af830b06ea 0x4c40c3817f029a))) (q (q (w 0xffc205864d0c1a 0x2bc2028103043e 0x1294009826e815f 0xc84018846508b6) (w 0x44417582ff0036 0x18a42d185fd0afe 0x444175401383c2 0xfbc02184ce8207)) (q (w 0x2c2098c0af037e 0x10cc1278131029e 0x44c17240b1815e 0x1542a181e10afe) (w 0x6dc1ef804f0382 0x9440588217037e 0x922058c0af00fa 0x2c605780b10436))))) (q (q (q (q (w 0x7040e581130a85 0x9442bf821d037a 0x2c40c2845503c2 0x7840814131815e) (w 0x9426780970abe 0x15fc03e8131009e 0x2c4057818508aa 0x157c1858012812f)) (q (w 0x183403784cf013e 0x1f4205821b0496 0x2bc0c284550c9a 0x4e1ff80b1012e) (w 0x160a037c0ff0745 0x784173409783aa 0x187406085ec815f 0x3fe0f0806e8163))) (q (q (w 0x1bea05ec1e10179 0x78c18f410385de 0x210436c87a28263 0xb5c16682ba829b) (w 0xb441f5415b85aa 0x145c12b8063084a 0xa7c00e41618036 0x67604183ac803b)) (q (w 0x61c0dd815f0d11 0x67e089841282bf 0xf1a0dbc1c90efd 0x59e2bf858502ce) (w 0x78406287770395 0x7ee0c383aa8377 0xb52101c2d90591 0x18426f4205810e)))) (q (q (q (w 0x86e01682a6842b 0xe3c243818902a1 0x12aa054c0610152 0x54425542218006) (w 0x119c1fb4151808e 0x14ac2c1422380a2 0x98e0f0841684bf 0xefc15dc1370e55)) (q (w 0xdac0cd42c9902a 0xb36064809a8337 0x7ea16ac43d0f45 0x10f40a641a38346) (w 0x10e0218150829b 0xef20a8c0f10445 0x10fc43342238592 0x17602e836c8593))) (q (q (w 0x18a16cc43f06e5 0xc0214063887a 0x176207805c8087 0xb8c16580b701d9) (w 0x15ec41b858281db 0x15fc0e8852e85cb 0x48e09181be85d7 0x66e1d4819b075d)) (q (w 0x15ea098c1e10261 0x98a18fc5d3011e 0x12c41a1433f84a2 0xdce17581ca86db) (w 0xa921bac003054d 0x784187438783c2 0x117a1d4c4db0747 0x5cc1b443ad8dbe))))))) (q (q (q (q (q (q (w 0xefe089853a877b 0xdca18cc3190b9d 0x784137437383c2 0xffc3ab834a84df) (w 0xf2209bc1370f4a 0xd0409b43c78392 0xa942d984b8826f 0x101409b42a58572)) (q (w 0xf7e0b58358826f 0xfae2c1830b0a95 0x17a207cc01b01f1 0x17521f7c5eb069e) (w 0xb41ba440f8ef2 0xb603081bf02aa 0x8420dfc1730d15 0xbec24c837f05de))) (q (q (w 0x150c089857e85df 0x8ae052822a86eb 0x1902209c05f0855 0x80c3f844178766) (w 0x101406b83370652 0xe4206bc003000a 0x20b4302420387fe 0xd941af86150c5a)) (q (w 0x80e20482028723 0x14ec2a3818b0a91 0xefe1df85748317 0xb220bac17505c9) (w 0x151c29f85490702 0x15620bac1750226 0x16642fb85790002 0x784112885905a6)))) (q (q (q (w 0xfc16f82828003 0xd0409b844d0696 0xefc15c800102ea 0x9b418a825106ea) (w 0x13b428380990366 0xb9c22d84c3095a 0x1dec17f82fb0036 0x102406b840503c2)) (q (w 0x6f40bf84f28003 0x170402f814f0512 0x5d40d940018002 0xbec25682e704da) (w 0xb8400d850709da 0x87c12382410456 0x7040eb802b0266 0x6f41ff817f054e))) (q (q (w 0x53c14484130026 0x101400181e100be 0xfe000840901ae 0x170429c8099058d) (w 0x15020bac1e1007e 0x1ffa112c53f00da 0xae41ed82250226 0x1b42be4225877e)) (q (w 0x49a144c57b0aea 0x5d418a81e1044a 0xbf439182fb0eee 0x35c20481e1007e) (w 0x6cc0934175880a 0xfc17d877702ea 0x9220bac40503c2 0x78410f813f07be))))) (q (q (q (q (w 0x9401582a6844b 0x9c10d42c98006 0x5d40ec82c9043e 0x9e00080d70006) (w 0xc541d883c706e9 0xd640e5816b0756 0x87c112813f04a2 0x1ddc2e084050e6e)) (q (w 0x5d60f0801b09da 0x1ec412182670d89 0x2dc21b41cb8006 0x8961d7824d052e) (w 0x10614b804101d9 0x66c159802302d1 0x60c0d8804f0082 0xefc15c822502d6))) (q (q (w 0x410180990366 0x13240e987770b82 0x78417d848b05fe 0x9c0e5821903d2) (w 0x10142048737007e 0xbec3bb812701ae 0x1942011c03f03c2 0x10631e864b0fa2)) (q (w 0x182430687d10c21 0xec42318041044a 0x8c11582470756 0x1ddc2e087370396) (w 0x6c27682ff0992 0x10140f08409007e 0x8e01383ff01ae 0xf2412482510375)))) (q (q (q (w 0x1060f083b1074a 0x1462a180510afd 0x14ea076c25f0af5 0x3b40cf8151092a) (w 0x6c41fb805108b2 0xacc02083ab02d6 0x94052809f0056 0xffc011817500fa)) (q (w 0x130c24584ed004e 0xbfc17d801b08b6 0x401f85c10eee 0x102439b80d703c2) (w 0x1ddc1734001880a 0x8e26182da8037 0x9e10f840503e9 0xaba01fc0030349))) (q (q (w 0xb9a020c00300b2 0x4cc286405183a2 0xba4386872c80b3 0x109206bc14d094a) (w 0xbb2076c26d0786 0x4ce1a58127860a 0xdfa0a6c1a30781 0xe0407381430206)) (q (w 0x40e21f82fb0932 0x54606480c70a09 0x5820b4c3fd0969 0x1f2c1e881618a06) (w 0xecc12c839f0332 0xbec22e834509ca 0x5820bac2570176 0x3cc10741618f96)))))) (q (q (q (q (q (w 0x12b40ed82d5067a 0x3ce12b82fb0932 0xafc0c1c40701f5 0xa720cdc4c3079e) (w 0x66c1ed87a90636 0xa4c14a83830c7e 0xbfc31885ff096e 0xbf4391834509ca)) (q (w 0x95c05d82d10146 0x17bc0bb83b300c6 0xd3c15641778976 0x13940bb827d0552) (w 0x5843e58063068a 0x7342f780a30766 0xc8c31881cf0b52 0x3e40ba816103c6))) (q (q (w 0xecc05186310b52 0x4ba031c5ef0c8e 0x83c19e858300fa 0x126403181db01e6) (w 0x17bc12b80a305f6 0x784089805080c7 0x7e00f814a80a3 0xee2051c1870299)) (q (w 0x784163401d803a 0x74422182e681e7 0x6cc2a2864b025f 0xacc1d384dc829b) (w 0x17c146815303ee 0x36182800c82c3 0x83a0bac34104ca 0x126404183210466)))) (q (q (q (w 0x324246417785f6 0xa401286888193 0x66e12b84408053 0xda20cfc30b0409) (w 0x4dc15d41a383c2 0x12c153413782fe 0xde41d741a58566 0x8cc17841b38f12)) (q (w 0x1ee0f0832100f6 0x1a5a0ddc1e106fd 0xadc1ed41cb8ef6 0x13a4222847f03be) (w 0xf0c1dd809309ce 0xd400c819502ba 0x14c0da83590526 0xc3c26d82fb0916))) (q (q (w 0x1bc15582fd0e46 0xf8c05d4019869e 0x24e2ac878280df 0x15920aec4030299) (w 0x199441b83e304ca 0x5340f080930546 0x156c1fe85630806 0x532049c55f080e)) (q (w 0xfe40a641958802 0x20340d48238836b 0x21c2eb41a983c6 0x20c04941d38abe) (w 0xbac0574083908a 0x7841c5837e83b7 0x16141ad856e83bf 0x6e60f081b883d3))))) (q (q (q (q (w 0x7d629781110a59 0x7d408a81130a95 0x80e412864283eb 0x78415c83e30659) (w 0xcc41db8332840b 0x10140a6421983c2 0x8961e68354843f 0x1062115c1e104e5)) (q (w 0x78420a424383c2 0x97e160814c848f 0x109a133c1e10789 0xf34206426d83c2) (w 0x9f60f083ca84e7 0xbe2149c3cd0e6d 0x1f4c0a6429583c2 0xa8e0f08324853b))) (q (q (w 0x1b6a0f7c1ef0299 0xf3441e42ab879a 0xabe0f0833c855b 0x1ca15bc1e110a1) (w 0x784056407383c2 0x8b60f0822c815b 0xdea02ec3cd00b9 0x7841cb42c183c2)) (q (w 0x2ce0f080b2858f 0x1eea0ffc1e103fd 0x78403f42c9879a 0x6760f0819c80ff) (w 0x59a111c3cd0445 0xf342df416783c2 0xaee1e682ba85a7 0x107a0c6c3cd0319)))) (q (q (q (w 0x78417242e183c2 0xa960f082a485cb 0x6a173c1e10779 0x78407c401b83c2) (w 0xbae1e6839081f3 0xf1a076c1e101d9 0x2740a642f183c2 0x5360f08176813b)) (q (w 0x4da0bbc1e105dd 0xf340d94137879a 0x660f080188367 0x78602d80a70215) (w 0xbbe0f781210499 0x7860f080cb0935 0x78217cc3e3048d 0x15421441e18ede))) (q (q (w 0x32c0f084a70dda 0x1540c4815483c3 0xd3c43542fb8006 0xa8c2f442fd8746) (w 0xe0402942a38bd6 0x17a41cc85c880a7 0x78c17042ff8bd6 0xc3e1f0829485c3)) (q (w 0xc6e3cf82b90759 0x176a097c12f0bad 0x49e2e881270f56 0x32190c5d10f55) (w 0x43c19085db0682 0x15b409385dd0a6a 0x17741a080ab0aa2 0x1b02006c5d1024e)))))))))) (q (q (q (w 0x20643f840ab8ba2 0x41c141830d05be 0x132087c0cd066e 0x3ac08281a1007a) (w 0x1ce42c4403d81d2 0x130c16d807d007a 0xb7c25a849d0572 0x43c2e78305061a)) (q (w 0xa0c00685d10156 0x362e8878f0ba2 0xf616e85d10b79 0xf42a881150a69) (w 0x1360668162807b 0x4ba055c25104dd 0x206a074c535007a 0x15ba006c00d0ba2))) (w 0x3f2075c84d101a 0x5ec1064127811e 0x9a40d4412f841e 0x2c7)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660295028871),(3,8412526041763293757582),(5,1026919682631073931),(6,12214755382),(7,80273610948624),(9,102816619552880),(12,1382802750310584181911351040286974821047517218),(13,1425440),(14,8670996659618042036398),(15,10847144921538958262311),(16,11275460745),(17,1932092624492707862),(19,56221839838157080735432850),(20,1058448728514551943),(22,70730646931614499184394399),(23,968361341193633816),(30,12214255649),(31,1053944579668435079),(32,1035930730847658123),(33,963870937316548747),(34,1693419988130340967),(38,15302615199),(40,7583555601),(41,108203325485551235583762470),(44,1482929),(46,1135033558055673944),(49,74962034730071763123576887),(54,111829881547431942942285874),(55,4612231017211802509372),(56,32040297801453765893636102),(57,113652751979878864227467316),(58,120960977551507),(59,972862741932064904),(61,265742616732360726),(63,71946493676244855658828510660783128590),(64,963870386419859479),(65,83566574952471),(66,1932092074401251350),(68,1441220607819079727),(73,14429650968),(74,8043496572600890507354),(75,1116979572227964958),(76,14362001441),(77,824246153117777944),(78,139103926255730),(81,1135036313881764015),(84,1058446529491361943),(85,21476384800),(86,517972787932512298),(87,393248),(88,981886980864598043),(89,463901001343385614),(90,16980582628),(92,117570471193471488694116358),(93,563013732679901244),(94,481918149437308975),(95,63779392733266),(97,122407096840672632358789126),(98,10201464865),(100,11745353867),(107,53337808931686455267356489541686280224),(111,990912328974688403),(115,1396172513025007638),(116,1490998),(117,93698613920561149874987046),(118,114859759342610678390005820),(119,128104850071694),(121,3154378769),(123,1396146124410445865),(124,8389091376),(125,14362820694),(126,17594266632214),(127,58830449360938),(128,1288047087694594062),(129,108203325476538537428312105),(135,8412701705239176405144),(141,203417369329699),(143,91819019944070),(144,842269349062525062),(145,806240551976616082),(146,124804368777350),(147,391843406298734618),(148,14905419600110310195234),(149,92918531571846),(150,1135036308512653446),(151,93702598165046504173453352),(152,517946396431958042),(153,120954668654707),(155,1139513521807401075),(158,194621209362531),(165,10847144907794660253702),(166,2250768519609297657881),(168,1116980129165262968),(170,8486322025257252274310),(173,846853145309220564801958363154),(174,1761394),(175,1058448728514699406),(176,129208119844999),(177,777520040665255825968759955489),(179,111230473617488214889988126),(180,2039894),(183,2170465435547780508135207559380998),(186,16979533856),(187,4464580488032479010854),(188,247606446115881703097323814922),(190,10994736881380184383498),(192,6862977020473640075402),(193,15503671382),(197,916151800548384033569820262416),(198,8080637785666051260531),(199,8633913992245169733770),(202,1892466),(203,8486322025257252348046),(204,68723436568618),(205,8389091360),(206,3357573164031870754841),(207,12618117929805699014681),(209,32989308600346),(210,1053962172861079694),(213,3288653839),(217,71031845175188647159521395),(218,2039922),(219,1657393389933256751),(220,175929444237359),(221,8121024600),(223,91277847448039477437923375),(227,139104932937948),(229,1360145915297783822),(233,819738702582046743),(234,8120565792),(237,10603462686),(239,66528037503049),(240,118210050777247),(243,2312442301262406305528384630046738),(244,11807051216545395376158),(247,846779544618819698),(248,96768768655495),(249,13356005721448724906026),(250,10604445729),(251,127005338452103),(253,1062978719843836079),(254,102816485294234),(255,1441254696841199648),(256,16980459740),(257,1117021365884239977),(258,4612231017210795745367),(259,1035927977369919527),(266,11745353875),(268,563013732679770189),(269,8634058103033588433031),(271,1499250),(272,126458199761035),(273,1067481767098105971),(274,15705333875),(275,1121522215793639576),(276,1058472370631721099),(277,21475229728),(278,175925014822929),(286,188030850195478),(287,96768164479022),(289,206716307046488),(291,206716307144808),(300,11585118260682304167978),(303,120410819158130),(304,1794264),(305,491568),(306,2072792),(307,202317723697256),(309,3209981194294905790490),(310,1711436585662906428),(311,21475328032),(312,96218677321867),(313,1117019165787865203),(318,202317723664432),(319,122408203798455938494070850),(320,93469629595694),(324,7505070978810781734718419558088734),(329,15436898419),(330,8121122904),(332,145657470238016244339653328211612732047366),(334,986399381619105906),(336,2072791),(337,70730646787462470421659686),(338,56826413126651923451830359),(339,1053962172860842122),(340,1630361895557636173),(341,76171477031524700146016371),(342,76473708729631534216478835),(343,32989308665882),(347,175925887229977),(349,9334894774494520754291),(351,1540279456911474758),(352,9150620968747843764312),(354,102262165159985),(355,1032479775976032704315389599826),(356,6936818044912748806259),(357,1558296054712647754),(358,824246153386319896),(361,6899902032168378056819),(362,175930249535520),(363,1540278906820018198),(364,66528037625944),(365,1540279456911474710),(368,4243233054552609906714),(369,1558295504352788506),(370,113648177664750485859344414),(371,481918149437284378),(373,1666451723256750181),(374,68727597850712),(375,6936818041062712983666),(376,202317723697199),(377,1026919682631098536),(379,10671472779),(380,1693422187489157224),(381,8671005642625087955083),(382,517973337956999210),(383,7261682063565781206096727329161263),(387,463901001410535438),(391,16442663000),(393,17594266599438),(394,12282224775),(396,8043618185727237677083),(397,299616249482075199291347124249),(399,8486322015906839584791),(412,563016481593065532),(415,1548336),(417,12618090910408166268950),(418,28455182449),(419,563012083009732650),(422,68727060914224),(424,194620672491619),(425,66528037167136),(427,10884029392041627942946),(429,175930249535536),(432,37783396502000237560561704),(433,2028404386284037923462673126735878),(438,517963990832963606),(441,86865445388318),(442,10604118049),(451,517964540790104090),(452,111829881506892948957519927),(455,6752296548333794738314),(457,16644907176),(465,424),(468,359),(474,1053944574902657067),(492,9298140900131283918875),(494,788217355763269766),(499,2535600817311215543840439949131810),(501,9150296712869919252510),(502,9298212957725321977899),(503,8634112156672665083962),(504,96768432914478),(506,8670987639219748421766),(519,8634112154473641828406),(523,9298194903193631940710),(525,1302667),(534,1139544861848338604),(538,1053962169102712903),(539,12765664862997775466522),(540,413),(541,7583686688),(544,491552),(546,14351864145614343323654),(547,1548320),(548,14499438098204019736582),(549,14315123789751604543522),(551,14942159955973048975366),(552,15089733908562725388294),(553,15089887040847405711394),(554,824252750724522122),(555,1896072624640409638),(557,3514655),(558,3547451),(564,9150548933144977547322),(565,96217939001494),(566,3547423),(567,14499591230488700059682),(568,3187043),(569,1135006073687965820),(570,3186983),(571,120960977158283),(572,32438948806682),(577,416),(578,842273747645841542),(580,12550660246),(581,3547439),(582,96217939001483),(583,371),(584,63228495937586),(585,1360149213027319846),(587,6936818045462168944774),(588,3547447),(590,428),(591,3691397142),(592,139102919475354),(593,80273610948675),(596,63225878470678),(598,3547457),(599,1802329),(601,711649014735487006),(602,1753174),(603,15052993570294320398402),(607,12655605966224877092896),(608,3449175),(609,3514711),(611,3416411),(612,3514715),(613,1035908187906162790),(614,4026925088),(615,80273610948720),(618,1693488158186807399),(619,432),(620,3449191),(621,3481959),(624,3416427),(625,62126433763345),(626,3481963),(629,420),(638,3449203),(642,1116972981198831736),(649,1053922586415644778),(650,10551929453568162258970),(707,657603620183785518),(710,837749804301860922),(715,981864992377716826),(723,10551929440373620023313),(725,138554237534427),(727,10671562899),(733,139104060383445),(734,1867997),(736,1425454),(737,222108463186019),(739,1441220607819079721),(811,196819561537603),(814,2629919),(818,3449209),(819,4612231017210124394528),(836,1058448728514674830),(837,11142297321521979711530),(841,10671562887),(842,96768768655519),(843,11142315338119512449038),(852,118208171548814),(853,118208171557017),(855,11745353882),(856,3449143),(859,3416379),(861,1134987379708313724),(862,16980410589),(864,15302598809),(865,16980410521),(870,1914056233065988110),(878,16980418780),(882,3416445),(896,3481969),(897,96217938993287),(900,972895730300797011),(904,3039543),(905,109412078436487),(913,3416435),(918,13651153631026661179442),(920,1035945575596540038),(922,13208332681418425950255),(924,10671538311),(927,842269349196808334),(933,1058448728581857422),(936,13651108582383788974135),(946,96218677321870),(948,8633913992245169840270),(950,14429708435),(952,15302631643),(955,1425457),(957,401455),(958,14020088508102268911676),(961,15302598871),(962,1139513522210095274),(963,1058442130840871051),(964,111063963394207),(965,91819892392071),(966,10671472663),(968,1058470170803527855),(980,13356005721448725102666),(981,16711975129),(986,10551929453568162258958),(990,13208413754460270772294),(992,10671570967),(997,15089945614031377539106),(1003,86441553801713007995387935),(1004,127007150432391),(1007,100615985504398),(1008,96768768532615),(1010,1058448728716075162),(1011,14315123789751940145186),(1012,122407096840658888262115334),(1013,896312544523829383),(1014,12550660238),(1016,120956615032970),(1019,98416425255046),(1021,8634058120078233428106),(1030,1396179110363324454),(1037,1867992),(1038,12282224787),(1039,579425459663930092505896403078),(1040,9298276032309361516649),(1049,9150404784419448447030),(1053,103367622207080622914215958),(1056,1396179110363324438),(1060,1035926881885814886),(1062,1396163716931960863),(1065,11807051242930184871984),(1070,1711436585126035516),(1078,129207382007955),(1084,14698496154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518939,get4 s2518939 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518939 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1fb20bdc0871081 0x12720d0c5c100c2 0xa4414c4085810a 0xb2c1638039059e) (w 0xae41c3836d05ae 0x7ec31383370c2e 0x51c0a485e70b82 0x127c108884103ca)) (q (w 0x16641b5835d06ce 0x135c24c84730bee 0x120c26384eb0982 0xcbc09c81350276) (w 0x8601080768293 0x23c2bc81070216 0x89c1a5814900fa 0x17441fe84b51092))) (q (q (w 0x4ec0da83fb07fe 0x1b7203bc139026a 0x1de03b81498682 0x1b720d4c36d0c2d) (w 0xd2419341fb866a 0xecc1a7839d052e 0x16ac15a862b0c4e 0x120c26084e105b6)) (q (w 0x6a40fd847309d6 0xc1418b8559010e 0x212425a85d100ee 0x6d41fd83fd07fe) (w 0x4e409a83670276 0x1cb411985e680ef 0x185c15c8387054a 0x13ac12884fd066e)))) (q (q (q (w 0x1dc31982ab0672 0x4ec09c813508e6 0x11431541a9865e 0x21240fdc0770c66) (w 0x13ac33281a9032a 0x89e09d8139026a 0x18cc20882670c55 0x10841d1870100ee)) (q (w 0x18cc16c862a8523 0x4e442480770533 0x89c148813b026a 0x4d409c819508e6) (w 0x2122113c1a90276 0x4d409c81950532 0xf9a148c0770276 0x18ac2fb85990206))) (q (q (w 0x217413682910612 0x120c26c86e5044e 0x11cc03b863309d6 0x4e40ca8849065e) (w 0x87c2e8813b026a 0x19940fd41038352 0x57442482ab09d6 0x1dc0818607080e)) (q (w 0x40e09d8139026a 0x11cc03b81330c65 0x4e409a813b0206 0x18cc25782d88267) (w 0x4cc0ca884900ee 0x40c09d8139026a 0x13ac332804480ef 0x40e0f085c0808b))))) (q (q (q (q (w 0x1de0a480770c55 0x17b2099c3b305f9 0xaf414141358876 0x1dc141413980ee) (w 0x52603b86c28277 0x1e0a0d4c0770d79 0x1dc3d541e180ee 0x89e03b86c083f7)) (q (w 0x1dc2005c0770015 0x1dc2de426d80ee 0xa4603b82f28507 0x2d2003c077000d) (w 0x1dc04e40b580ee 0x7603b801c813b 0x132087c077021d 0x1dc40d404d80ee))) (q (q (w 0xa66043821080ef 0xa962f9808f0479 0x1d42155c08f0109 0xad6247827904f6) (w 0x9e413d83e3017d 0xad615a85de857b 0x17fa163c3fd0479 0x6540da85f90f7a)) (q (w 0xb3e1d4827b04ea 0xb6e13d82750e69 0xcbc165833b0be9 0x12741f084c9085e) (w 0x9e413d8277017e 0x17fc15e8601067e 0x17e215ec5fd0392 0x13ac26c82db07f6)))) (q (q (q (w 0x17f215ec5b5057a 0xaf615e82cb859e 0x9d4030878d0109 0x5742f982bd04f2) (w 0xb3c1558570859f 0x9e413a815d0be6 0x17fc10582c68557 0x13f43de837707b6)) (q (w 0x9d427584c109b2 0xaac2fe827904f6 0x3942fa420b8bf2 0x7dc05b84a305c6) (w 0x9e413b81870fca 0xaec3c2800a81cb 0x1ea4251860104e2 0xe8c0b584e503ee))) (q (q (w 0x9dc07285fb01fe 0x82c2fe820904f6 0x2e15e849d0992 0x9ec00581d90921) (w 0x17d2005c2b504f2 0x11ac05b80db05c6 0xa9411e857100fa 0x130c15e827904ee)) (q (w 0x2c203849d0992 0x2e10581950416 0x396005840b0b95 0x7de00584090b95) (w 0x136415f84110cad 0x127405f84eb0986 0x3942f983ff0bfe 0x9ec13a81f70bf2)))))) (q (q (q (q (q (w 0xb2c00585cb04f2 0xf6c14287088017 0x197411540e586e2 0x7f400341f78202) (w 0x57e0c3815f0e7e 0x8b2105c4991099 0xb542f6422d822a 0x69c00d423d8c9e)) (q (w 0x1834047836c8037 0x9d619b832884e3 0xb0c09d40d181a2 0x81c40640d181a2) (w 0x9de10a85c0840f 0x1a52063c0c7020d 0x8b411585c10382 0x84409f8543018a))) (q (q (w 0x129403e85af0abe 0x175c26b84990872 0x175a116c0c70142 0x51c14c4279843e) (w 0x7bc088844684f7 0x7be116857f019e 0x7bc2f681110339 0x8b42bf80d10c3a)) (q (w 0x67611380768223 0x9e408881ef8abe 0x193418d81ee8223 0x102c306811107fe) (w 0x1874116857f0162 0x3cc2a141ef81a2 0xdd40f780130b82 0xc441384013845a)))) (q (q (q (w 0x15fc068861d060a 0x44400985d7045a 0x78403b40f380ee 0x2dc03c87f083c3) (w 0x131423685a70276 0xa0c1a583050686 0x242a181e10c1a 0x157c08880d10c3a)) (q (w 0x8b42bf80f30106 0x5ba004c0130bae 0x2c13f40138016 0x3ce005844e80f3) (w 0x12da088c00b08a1 0x2c222416f8016 0x7be005844883c3 0xf9a113c00b0fd1))) (q (q (w 0x2c1b1422d8016 0x2e600580b884e3 0x1fa061c00b0185 0x2c00c407f8016) (w 0x6611a81b08017 0x8820d8c26d08ed 0x3540d8423582ba 0x35443683f481ab)) (q (w 0x1d603a80d5024a 0x127c24e83d30045 0x14da011c087052a 0x594003408780a2) (w 0x6f2013c1bd004e 0xc0c0802700b2 0x140a7805f0d12 0x27c0fa80ae8007))))) (q (q (q (q (w 0xc0de81c1014a 0x8ea001c14f00be 0x60a013c239006e 0x2c42f681e304d6) (w 0x27e0f0844a80b3 0xbf20a7c78b07b9 0x5c4138400b8016 0x117411d81a302da)) (q (w 0x4fc109416589ae 0x29e053873882db 0x1da0b8c18f0b81 0x29e05381f50622) (w 0xc4435580210d51 0x4ac08a8093005e 0x106c3b680a7001e 0xbe03186548043))) (q (q (w 0x3a031c009099d 0x7d2007c4b30226 0x860108093833a 0x13aa053c0ed048d) (w 0x3fa076c17708ae 0x170201bc0370072 0x1cfc2e0403982fe 0x5de0ff85c08257)) (q (w 0x17020afc15f0b81 0xd5c097417f8f22 0x60e0cd85848303 0x21c20480590bad) (w 0x3ec3eb800c80b3 0x16426b846d080e 0x14430e400d8812 0x12a2006c00d0a76)))) (q (q (q (w 0x1c440c54059811e 0x2640fa81491082 0x14dc01e81e30042 0x3c4204803d011e) (w 0x3401081130132 0x3cc240400d832a 0x63e047807a8317 0x1ddc159804f03ed)) (q (w 0xcac14680b70fb2 0x3414f826d00ea 0xf42548536801b 0x8404c803d011e) (w 0x3401ec1130812 0x124c2d1400d832a 0xcd41004075822e 0x17b40db85f08347))) (q (q (w 0x6c621c84ed0bd6 0x3a2043c0870bd9 0x101c07d8087031e 0x1bc2f841b78812) (w 0x1be2f785eb0bda 0xf60ca803d036d 0x30405c86150895 0x3961a780e48173)) (q (w 0x5d432680510a8d 0x193c0288548836f 0xb542f741b7836e 0x17b20dec439094a) (w 0x66c1f185e9008a 0x1160db803d037a 0x110412884d5085d 0x10e428383410162))))))) (q (q (q (q (q (q (w 0xf6401e85ef0bd2 0x2e40a1820c8163 0x64c1298233011a 0x16540ea826f00f6) (w 0x1ac421c84a50182 0x87c18c407b89d6 0x304310861900f6 0x1ee022803d0162)) (q (w 0x4ea058c045043d 0x2e619b832904be 0x1ee05b804500f6 0x1ce229850300e5) (w 0x3ec060c51501d1 0x2c424e845b02ba 0x57203dc07b008a 0xfc2e04143808a))) (q (q (w 0x64e18282d8807f 0x97403480e703cd 0x13ac220849f0d62 0x50c07d808f00d3) (w 0x162c2f2804500f6 0x2c42e4803d0bd2 0x50c09380fa808b 0x66c05885c9008a)) (q (w 0xfa4053404580f6 0x29e0c9826480f7 0x11602280f10125 0x16b2058c1cf0455) (w 0x46408e859f068e 0x8e011855281cf 0x55200cc0f50031 0x2b2078c2b30fd6)))) (q (q (q (w 0x4cc00540f5852e 0x2c14380128017 0xa8c1c281e503ba 0x17940a382ff0426) (w 0x17ac2e485e90b16 0x2e27584d90d62 0x17a42f682d90bdd 0x2440388388823b)) (q (w 0x8540a7876880e3 0x170a093c6af00c2 0x49a061c3890186 0x49a0a1c6af046a) (w 0x11e357802d008e 0x53e10a82fb07b9 0x4720aac17b0aad 0xe04076411d88d2))) (q (q (w 0x3b60a385ed0bde 0x8e23480230bdd 0x1e4176417b81f6 0x81410c835109a2) (w 0x17c42f785e307c6 0x6242e041b78bda 0x61e0c385c08313 0x170202fc05f0b81)) (q (w 0x16c2e0415382a6 0x6160c285c080b7 0x170202ac0550b81 0x65c2e0406180c2) (w 0x6f63c485c0832f 0x17020f2c7870b81 0x1fec2e041e78eca 0x7de38185c083eb))))) (q (q (q (q (w 0x17020ffc46b0b81 0x1f842e04201871e 0x3be07785c0840b 0x7210ac81f0b81) (w 0x12342e0401d834e 0x86624b85c0834f 0x1702003c0070b81 0x10c2e0422b8d5e)) (q (w 0x8ce3a585c08087 0x1702054c0a90b81 0x5842e041238246 0xb601685c082c3) (w 0x1702020c0410b81 0x28c2e040c98192 0x7c60f885c08147 0x1702014c0290b81))) (q (q (w 0x6cc2e04137826e 0x48609085c08367 0x170211ac2ef0b81 0xc2e0423987ba) (w 0x50e0a185c08007 0x1702093c1270b81 0x3c42e0414f829e 0x11e02385c081e3)) (q (w 0x8a204cc0210131 0x354093422980ae 0x70411f4047808e 0x8fe0e885468477) (w 0x94c0394247815e 0x110428381cf039a 0x2ca039c43903aa 0x2dc11b8105009e)))) (q (q (q (w 0x84403e809102ca 0x135c24c8147041a 0x15fa059c263038a 0x60c082c57b014e) (w 0x99a0b2c0450ade 0x141c0e782e5045a 0x10e413183090e02 0x159c1c082d9068a)) (q (w 0x15fc0e7c2570af6 0x59404c81050b0a 0x6f2082c0450ade 0xac0cb85bb074a) (w 0x184132810b0276 0xb542a44165829e 0x8f40ea81d10a6e 0x65e21c84a502ea))) (q (q (w 0x4120dec20902c9 0x157a0b2c20902ca 0x9ec0a482650326 0x65c04c84d70932) (w 0xc14187419382ca 0x9441328341085e 0x12940c9863b0372 0x9f20b2c1650872)) (q (w 0x13b4062835b1042 0x47421c81c1094a 0x53c0858693040a 0x65c010820900c2) (w 0x6ba062c10502ca 0x1dec07682630462 0x12640a3820d0916 0x65c04c80c509ae)))))) (q (q (q (q (q (w 0x18ec044864081db 0x10e425280ed0bd2 0x1932044c0c502ca 0x6f42c140c5848e) (w 0x4ea076c089008a 0x99417883b10b76 0x10e4276864d01da 0x8fc1ad40ed8112)) (q (w 0x195421c84a50c9a 0x22604485ef01da 0xf5a076c2c5015d 0x62a082c36506be) (w 0x4640c8817d00ce 0x8341088033002a 0x51c183868b101a 0x76a00ac1c90372))) (q (q (w 0x10ec1034033831e 0x135c24c8209026a 0x3b607685ec80cf 0x4d62b781130a6d) (w 0x1da0b2c1fb04c1 0x226044807783f6 0x5f605b87c1093d 0xada0c5c1471019)) (q (w 0x12942c28565029a 0x45c0c0414d8872 0x203412a825302b2 0x135c24c8441015e) (w 0x78c27584fd020a 0x9dc0b08238815f 0xdbc05780ec82b3 0x9a0b0c08901db)))) (q (q (q (w 0x11ec0f7846f04aa 0xe341f280eb0296 0x1adc24c80910116 0x135c24f81bb052a) (w 0x1612013c1e30906 0xc14174872d04ca 0x120c24f80270e46 0x78c2bb85670132)) (q (w 0x160c2bf80278ade 0x584044800d06de 0x6240d981e481d7 0x12611581590092) (w 0x1340bd8149036d 0x222026c36f072a 0x1aea024c0eb0092 0x32606481f70b5e))) (q (q (w 0x4c206bc0d70ccd 0x4a40d680f30062 0x94c40680f700fe 0x1264048808b04aa) (w 0x135c24f809904c6 0x15dc21d81c903c6 0x3ae2bf856f0ace 0x1242f783530bd9)) (q (w 0x3de21d864c81e7 0x10e425282a10479 0x12fc41d861c8297 0xc14087855f03a6) (w 0x8241a082650292 0x35c11e410f86a6 0x52c25a810f0c9e 0x3402480eb06a6))))) (q (q (q (q (w 0x3dc07981e30112 0x6b403f40d78092 0x2dc157813104d2 0x20340828117020e) (w 0x126427e807d0116 0x26426b84eb093e 0x134075407f83c6 0x2640108089001a)) (q (w 0x1fc02485e501ae 0x224006804901d6 0x514109400d81ae 0x340ca40498122) (w 0x36c0ff400d8112 0x2241fd800c809b 0x1f406681fe801b 0x3540b8813f0426))) (q (q (w 0x78c00684d70932 0xc04147407f80c2 0x4c405b81ff0056 0x1fc016816b034a) (w 0xae006820900c2 0x5b2016c06d02d1 0x3540ff817100fa 0x12a2036c00d00c2)) (q (w 0x68a03fc10b00fa 0x96c0bc4089801a 0x4cc3d4803b0882 0x17b405880890be2) (w 0x17942f483ef0bd6 0x120c2708439094a 0xcc0b440d7801a 0xac006857d008a)))) (q (q (q (w 0x6740cd814c8067 0x1b2044c0d70112 0x135c24c8089019a 0x15ba036c0d703c6) (w 0x341048087008e 0x76a019c033010f 0x1640b44089808a 0xcc044802d0aea)) (q (w 0x13ac27e802b015e 0xae04381e300da 0x8403b81490045 0x11c04940238132) (w 0x1f02016c00d0412 0x1502019c841019a 0xaa02cc57d0226 0xb6033802b805a))) (q (q (w 0x4c1ed81f9017d 0x244045849305ea 0x2c0a38735070a 0xfbc17f85eb0bda) (w 0x122c10485e50bd2 0x13ac27e84d909ae 0x18e2005c02b001a 0x10e42528643002a)) (q (w 0x3426b84990916 0x1f0418f40138056 0xb840c584a9016e 0xb404c800b0026) (w 0xac26b84990412 0x160a009c0ed0017 0x561ba803d004e 0x4c005836f016a)))))))) (q (q (q (q (q (q (q (w 0x2540638596804f 0x1c2015c09902aa 0x10dc01d808b0736 0x127426481310952) (w 0x26415c811b0712 0x5f4016c4eb09fa 0x78c26b84990056 0x16c02a81a30057)) (q (w 0x34011802700fe 0x9e009800b06de 0x4c005836f0029 0x16140898548802b) (w 0xcbc0fd834a8077 0xdd401d82570efa 0x9c09a801500b2 0x3421c85170026))) (q (q (w 0x1bc134834c802b 0x17b400685eb0026 0x2c1fd80270be2 0xdbc019802a804f) (w 0x15426b84990016 0x4c00a807f00b6 0x46403a4013804e 0x9e00d8012802b)) (q (w 0x50404f40238046 0x124c12982550116 0xb2015c0310952 0x13ac27e861b0186) (w 0xac34b402d8132 0xb40b982e1017a 0x41424581c90346 0x78c02484eb09fa)))) (q (q (q (w 0x26400684d70932 0x643e0857e8057 0x2f425480b704d2 0x78c015864305c2) (w 0x2c1b780150046 0x3400984d70916 0x340d8800b804e 0x129442940238026)) (q (w 0x8c005800d0872 0x643e085848057 0x2f407c84a9016e 0x2c013802b05c2) (w 0x8c0f184d70916 0x9c01181630026 0x4c26b849908ba 0x752009c1b50017))) (q (q (w 0x17b40da85ef058a 0x6540a140198016 0x6409a800d0016 0x4c0a4811c8047) (w 0x17c200cc0190042 0x342f58019069a 0x6542f680230392 0x208403940198016)) (q (w 0x2c01782d50c6a 0x10e4252823d01ce 0x842011c019001a 0x5d40624027828a) (w 0x7a016c0130057 0x112c14c819f08ea 0x101c0588565096a 0x16b431a80c90caa))))) (q (q (q (q (w 0x95c1298255047a 0x110425284990986 0xdbc21c84d7093a 0xb402281830046) (w 0xba00fc0130032 0x10e4252823d06a6 0x4c006801f0056 0x11a011c093003f)) (q (w 0x8c006800b032a 0x77c0b740238412 0xb441b082a900f2 0x73405d87cb0252) (w 0x95c03d877d06de 0x16140e781e90b8e 0x15fc2be85670aee 0x138400c80450b06))) (q (q (w 0x141c25284830dca 0x3400f80990872 0x34005809c8057 0x127c0328478805b) (w 0x3fc01a827103c2 0x114c22584d3027a 0x1a5c24980170282 0x95431a83ed037e)) (q (w 0x6e41ad885304a6 0x129400c800b0392 0x135c24580150872 0x5e011800d005a) (w 0xdc1388091004d 0x7143f38471027a 0x66405982e70386 0xed412b80f904b2)))) (q (q (q (w 0x5c314864f0c86 0x126400c800b0056 0x135c245801508ba 0x3400f8099005a) (w 0x1572005c0130046 0x161a006c541022a 0x18406a8201009a 0x56054810a8027)) (q (w 0x840938221034d 0x2e00580e8802f 0x3ec0ce83eb0485 0x15fc2c183810816) (w 0x11421c85070af6 0x2c1ff80198016 0x7c0308014803f 0xffc04440158016))) (q (q (w 0x102c005401f8016 0x7fc10e82808047 0x1cc410a82210096 0x18401f80130046) (w 0x4e00a800b003e 0x59a00fc28f054d 0x5c0494023814e 0x2a009c0150026)) (q (w 0x4e00980158812 0x20ec28240178036 0x294050809b0b2e 0x29c096402780fa) (w 0x207428284cf0996 0xa4c00e80270e72 0x4c24e84c30132 0x8400c82290016)))))) (q (q (q (q (q (w 0x66005821f002e 0x8a00ec04f0395 0x160c2bd81c90702 0x8e21c84ed0afe) (w 0x144a006c7df0019 0x360068057103a 0x54417b830b0581 0x42405082cd0212)) (q (w 0x11401180990216 0x6400580170026 0x7440e858c804f 0x122c006802700ae) (w 0x2c00b802309ae 0xc5400980450032 0x4c00c800b0046 0x2a006c015008a))) (q (q (w 0x42a005c00d07fe 0x8bc005400d80aa 0x5fc02f81248027 0x10414f80f1053a) (w 0xa4c10f800b030e 0x56005829f02fe 0x5e31f81330ca9 0x191c324820305f1)) (q (w 0x193200cc4390a0e 0x3d40c64017802e 0x161200ec0d10c76 0x7ac00540238266) (w 0xae0c3800a804f 0x2a016c0e30015 0x374005402f81c2 0xd6069800a8067)))) (q (q (q (w 0x2a01bc0cb0015 0x33c005403b81b2 0xfe124800a807b 0x2a022c24d0015) (w 0x93c00540478496 0xe601c800a8093 0x2a025c1850015 0x904005404d83da)) (q (w 0x166122800a80af 0x5e2032c12b0015 0x86400540678026 0x1be0bb800a80db) (w 0x2a038c2c90015 0x37c00540738446 0x1de119800a80eb 0x2a03cc2d30015))) (q (q (w 0x28c00540418082 0x6000800a80f7 0x2a014c0290015 0x7f4005407f826e) (w 0x226090800a810f 0x2a045c2350015 0x68400540918206 0x266244800a812b)) (q (w 0x2a04dc4850015 0x4c034400b82be 0x1e0f380068027 0x1a62eb84e30a69) (w 0x1e0438065000d 0x19632381f30ca9 0x193c28a808f0025 0x175c2d186290c76))))) (q (q (q (q (w 0x2009c4d708da 0x20cc1ea40018816 0xfa04fc40f0bba 0x2ac023403f84a2) (w 0xab2023c4d7095a 0x7c202bc057004e 0x174a050c05f0436 0x1772051c053041a)) (q (w 0x1a2053c5d30266 0x402034c313011e 0x11f404681ab044e 0x11b4097820f041a) (w 0x1c4c00f408d8932 0x244030804103ea 0x2a4014814e8153 0x432014c0610216))) (q (q (w 0x1d202dc0a500b6 0x186044827304da 0x184043844700e1 0x128409c827280c3) (w 0x1d609c827480e3 0xe8405684170039 0xe8c27280750032 0x21e40b5829700e2)) (q (w 0x54030800500f2 0x56040849e800b 0x2e200ec06903b5 0xac41d74005800a) (w 0x2e149802b0016 0xe40058057008d 0x17c14581a480af 0x2c13980570112)))) (q (q (q (w 0x8c2be4057800a 0x4cc30d40238af6 0x27a030c6190c46 0x7c15c804f0f6a) (w 0x13f424e845b096a 0x14429f406989d6 0x1461d184db00a6 0x14409f823b03a9)) (q (w 0x1460b58019002e 0x234182838101c9 0x28c0ea811700ba 0x55c00c8017014e) (w 0x76401387f70522 0x8c0308069008e 0xe40b580890012 0x135c24c80570096))) (q (q (w 0x13ac27e83a309b6 0x5a004c0050016 0x2840e0801903aa 0x5ac002800b0012) (w 0x1872004c0570096 0x111c022400b80c2 0x272004c009002f 0x3a200cc0090056)) (q (w 0x12d424e845b0f6a 0x7c027801c804f 0x22c128815d096a 0x14015804b0012) (w 0xc740ea8064803b 0x1ac08884bd02b6 0x82c0428031022e 0x135c04785150f6a))))))) (q (q (q (q (q (w 0x139424e84c308b6 0x3a404b80130746 0x704142828b096a 0x4402f80a1034a) (w 0x12c0b58009003a 0x5c01580050032 0xcd40398430800b 0x175a004c0590056)) (q (w 0xc0a008c5d5014e 0x12d4188828b0272 0x3f403e85150106 0x15fa009c49d08b6) (w 0x4400980178046 0x2dc01680890012 0x26015816b000a 0x10b415683f30275))) (q (q (w 0xac00280590072 0xa2c02880628027 0x145402784b5054e 0x116c02580b70202) (w 0x5ac0158011093a 0x140048013002e 0x1da004c02b02d6 0x1fc15881e703ae)) (q (w 0x4e14983af00f6 0x10e4252800900dd 0x12d405b80c08013 0x12d406081da8033) (w 0x127422d80b702ba 0x4a002c0050012 0x24c00240098056 0x4e21a82d6800b)))) (q (q (q (w 0x12007c03d001d 0x6a40e3401d82ca 0x4a00fc009000a 0xae4013808f009e) (w 0x130c00580170022 0x2e25a8041093a 0x76402780270511 0x2c0b58049000e)) (q (w 0x1400f83fd096a 0x7400484830e46 0xa6c0338372800f 0xa2421b80b103ba) (w 0x15b42be85750afe 0x12d4175800b0032 0x120c39184c707fa 0x135c256849d08b6))) (q (q (w 0x24003801f016e 0x140da801d000a 0x1e11580058126 0x14003802f0051) (w 0x4223806c800b 0x222003c093000a 0x140008009807a 0x4041b9400b800e)) (q (w 0x13340e083f1009e 0x47a008c49d08b6 0x4e0028001006a 0x1c05b803f0021) (w 0x10c00740118016 0x1c00080110042 0x4c091400f800a 0x3c026800b000e))))) (q (q (q (w 0x115404c4007800a 0x2e00380050096 0x85c140400f8092 0x3c04d800d00aa) (w 0x1c002805b0016 0xcc00182388017 0x410a40038076 0xc019802f0122)) (q (w 0x600380050016 0xe4a001c093008d 0xa3402f837d01de 0x67400a400582a6) (w 0xc0ec840701d2 0x1400440038002 0xac11280030002 0x12b40378001032a))) (q (q (w 0x4204809309ae 0x604a800107f6 0x1b341d140038036 0xe0498002800b) (w 0x1240b5877b0009 0x13c000841b0fee 0xc0838109004a 0x3006e)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h78 h80 h95 h96 h97 h103 h104 h112 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u102 := (R u112 (R u104 (R u103 Z2039 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2042 103) 104) 112)
  have u120 := (R u112 (R u104 (R u103 Z2045 103) 104) 112)
  have u72 := (R u112 (R u104 (R u103 Z2046 103) 104) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518939 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R u127 (R u123 Z3055 123) 127),Z4101⟩,⟨Z515,(R u98 Z1742 98),Z3524,Z515⟩,⟨(R Z748 u31 31),(R u123 Z2216 123),Z3841,(R Z748 u31 31)⟩,⟨Z1053,Z2652,Z3978,Z1053⟩⟩,⟨⟨(R u65 Z115 65),Z1423,Z3195,Z4131⟩,⟨Z550,(R u103 Z1893 103),Z3596,Z550⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2299 u61 61),Z3881,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1119 82),(R (R Z2724 u55 55) u61 61),Z4008,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1478,(R u63 (R u32 Z3271 32) 63),Z4157⟩,⟨Z634,Z2096,Z3719,Z634⟩,⟨Z922,(R u112 (R u78 Z2371 78) 112),(R Z3913 u72 72),Z922⟩,⟨Z1182,(R (R Z2805 u102 102) u120 120),(R Z4030 u120 120),Z1182⟩⟩,⟨⟨(R u103 Z346 103),Z1533,Z3385,(R u103 Z346 103)⟩,⟨Z660,(R u98 Z2160 98),Z3803,Z660⟩,⟨(R u82 Z998 82),(R u34 (R u18 Z2557 18) 34),Z3937,(R u82 Z998 82)⟩,⟨Z1247,Z2965,Z4054,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,(R u127 (R u123 Z3062 123) 127),Z4118⟩,⟨Z524,(R Z1768 u39 39),Z3540,Z524⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2231,Z3859,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1065,Z2657,Z3984,Z1065⟩⟩,⟨⟨(R u65 Z128 65),(R Z1443 u96 96),(R Z3201 u61 61),(R Z4145 u120 120)⟩,⟨Z557,(R u34 Z1910 34),Z3616,Z557⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2325 u111 111) u125 125),Z3885,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1130,(R (R Z2747 u119 119) u125 125),Z4013,Z1130⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1495 u95 95) u125 125),Z3319,Z4161⟩,⟨(R u78 Z646 78),(R Z2114 u97 97),Z3739,(R u78 Z646 78)⟩,⟨Z937,(R u112 (R u104 Z2472 104) 112),(R Z3917 u72 72),Z937⟩,⟨(R u32 Z1191 32),(R (R Z2883 u40 40) u55 55),Z4034,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1620 32),Z3463,(R u1 Z423 1)⟩,⟨(R (R u78 Z719 78) u80 80),Z2174,Z3813,(R (R u78 Z719 78) u80 80)⟩,⟨Z1021,(R u98 (R u82 Z2583 82) 98),Z3962,Z1021⟩,⟨Z1262,Z2978,Z4059,Z1262⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1366 u28 28) u31 31) u59 59),Z3085,Z4122⟩,⟨Z532,(R u34 Z1801 34),Z3574,Z532⟩,⟨(R u32 Z783 32),(R u112 Z2256 112),Z3864,(R u32 Z783 32)⟩,⟨(R u18 Z1081 18),(R (R Z2694 u100 100) u120 120),Z3995,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1452,(R (R Z3227 u125 125) u128 128),Z4149⟩,⟨(R Z590 u28 28),(R u104 (R u103 Z1988 103) 104),Z3632,(R Z590 u28 28)⟩,⟨(R u82 Z906 82),Z2337,(R Z3899 u72 72),(R u82 Z906 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2753,Z4017,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z308,Z1500,Z3327,Z4165⟩,⟨(R u78 Z651 78),(R u34 Z2134 34),Z3773,(R u78 Z651 78)⟩,⟨Z961,Z2511,Z3923,Z961⟩,⟨(R u32 Z1202 32),Z2921,Z4043,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z446 65),(R u32 (R Z1630 u31 31) 32),Z3489,(R u65 Z446 65)⟩,⟨Z724,Z2181,Z3828,Z724⟩,⟨Z1037,(R (R Z2615 u55 55) u59 59),Z3967,Z1037⟩,⟨Z1282,Z3003,Z4064,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u123 Z1382 123),(R (R Z3096 u28 28) u59 59),Z4127⟩,⟨Z543,Z1860,Z3579,Z543⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2273 u100 100),Z3874,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),Z2707,Z4002,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1469 u31 31) u61 61),(R u63 Z3265 63),Z4153⟩,⟨Z630,Z2076,Z3651,Z630⟩,⟨(R u82 Z912 82),Z2361,(R Z3907 u72 72),(R u82 Z912 82)⟩,⟨(R Z1178 u119 119),Z2768,Z4024,(R Z1178 u119 119)⟩⟩,⟨⟨(R u103 Z342 103),Z1507,Z3335,(R u103 Z342 103)⟩,⟨Z656,(R u98 Z2152 98),Z3787,Z656⟩,⟨(R u18 Z971 18),(R Z2538 u97 97),Z3933,(R u18 Z971 18)⟩,⟨Z1235,(R (R Z2935 u59 59) u61 61),Z4047,Z1235⟩⟩,⟨⟨(R u78 Z492 78),(R u34 (R u1 Z1668 1) 34),Z3498,(R u78 Z492 78)⟩,⟨Z737,(R Z2191 u59 59),Z3833,Z737⟩,⟨Z1044,Z2636,Z3974,Z1044⟩,⟨(R u18 Z1297 18),(R u127 (R u123 Z3045 123) 127),Z4091,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R u127 (R u123 Z3056 123) 127),Z4114⟩,⟨Z518,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u102 102),Z3536,Z518⟩,⟨(R Z749 u31 31),(R Z2218 u111 111),Z3849,(R Z749 u31 31)⟩,⟨Z1058,Z2653,Z3979,Z1058⟩⟩,⟨⟨(R u65 Z118 65),Z1428,(R Z3198 u61 61),Z4132⟩,⟨Z551,(R u103 Z1894 103),Z3613,Z551⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2302 u61 61),Z3882,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1120 82),(R (R Z2726 u55 55) u61 61),(R Z4009 u120 120),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1479,(R u63 (R u32 Z3273 32) 63),(R Z4158 u120 120)⟩,⟨Z637,Z2097,Z3722,Z637⟩,⟨Z926,(R u63 Z2394 63),(R (R Z3914 u72 72) u120 120),Z926⟩,⟨(R u32 Z1184 32),Z2872,Z4031,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z411 1),(R u78 Z1534 78),Z3428,(R u1 Z411 1)⟩,⟨Z663,Z2166,Z3805,Z663⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2560 18) 34),Z3938,(R u82 Z1000 82)⟩,⟨Z1248,Z2966,Z4055,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1355,(R u127 (R u123 Z3063 123) 127),Z4119⟩,⟨Z528,(R u103 Z1790 103),Z3543,Z528⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2233,Z3860,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1070,Z2664,Z3985,Z1070⟩⟩,⟨⟨(R u65 Z129 65),Z1444,(R (R Z3224 u125 125) u128 128),(R Z4146 u120 120)⟩,⟨Z562,(R u34 Z1911 34),Z3617,Z562⟩,⟨(R u82 Z901 82),(R (R Z2326 u111 111) u125 125),Z3886,(R u82 Z901 82)⟩,⟨Z1135,(R (R Z2748 u119 119) u125 125),Z4014,Z1135⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1496 u95 95) u125 125),Z3321,(R Z4162 u120 120)⟩,⟨(R u78 Z647 78),Z2117,Z3756,(R u78 Z647 78)⟩,⟨Z940,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3919,Z940⟩,⟨Z1192,(R (R Z2884 u40 40) u55 55),Z4036,Z1192⟩⟩,⟨⟨(R u1 Z424 1),(R u32 (R (R Z1627 u28 28) u31 31) 32),Z3465,(R u1 Z424 1)⟩,⟨(R (R u78 Z720 78) u80 80),Z2175,Z3817,(R (R u78 Z720 78) u80 80)⟩,⟨Z1023,(R u98 (R u82 Z2586 82) 98),Z3963,Z1023⟩,⟨Z1267,Z2989,Z4060,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1367 u31 31) u59 59),(R Z3092 u59 59),Z4123⟩,⟨Z534,(R u34 Z1802 34),Z3575,Z534⟩,⟨(R u32 Z785 32),(R u112 Z2261 112),Z3866,(R u32 Z785 32)⟩,⟨(R u18 Z1087 18),(R (R Z2699 u100 100) u120 120),Z3996,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1453,(R Z3229 u128 128),Z4150⟩,⟨(R Z613 u80 80),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3635,(R Z613 u80 80)⟩,⟨(R u82 Z907 82),(R u112 Z2356 112),(R Z3900 u72 72),(R u82 Z907 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2755,Z4018,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z323 u39 39),(R u32 Z1501 32),Z3328,Z4166⟩,⟨(R u78 Z652 78),(R u98 Z2145 98),Z3774,(R u78 Z652 78)⟩,⟨Z962,Z2512,Z3924,Z962⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z2922,Z4044,(R (R (R Z1232 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R u32 (R (R Z1631 u28 28) u31 31) 32),Z3493,(R u65 Z449 65)⟩,⟨Z725,Z2183,Z3829,Z725⟩,⟨Z1038,(R (R Z2616 u55 55) u59 59),Z3970,Z1038⟩,⟨Z1285,Z3010,Z4081,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u123 Z1383 123),(R u123 Z3107 123),Z4128⟩,⟨Z544,Z1872,Z3589,Z544⟩,⟨(R u18 (R u1 Z838 1) 18),Z2281,Z3875,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),Z2719,Z4004,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1470 u31 31) u61 61),(R u63 Z3266 63),(R Z4154 u120 120)⟩,⟨Z631,Z2089,Z3670,Z631⟩,⟨(R u82 Z914 82),(R u78 Z2365 78),(R Z3908 u72 72),(R u82 Z914 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2779,Z4027,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z343,(R u32 Z1513 32),Z3337,Z343⟩,⟨Z657,(R u98 Z2154 98),Z3789,Z657⟩,⟨(R u18 Z982 18),(R Z2539 u97 97),Z3934,(R u18 Z982 18)⟩,⟨Z1236,(R (R Z2938 u59 59) u61 61),Z4048,Z1236⟩⟩,⟨⟨(R u78 Z498 78),(R u34 (R u1 Z1669 1) 34),Z3500,(R u78 Z498 78)⟩,⟨Z742,(R Z2193 u59 59),Z3835,Z742⟩,⟨Z1046,(R u123 Z2640 123),Z3975,Z1046⟩,⟨(R u18 Z1305 18),(R u127 (R u123 Z3049 123) 127),Z4093,(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),(R u127 (R u123 Z3057 123) 127),Z4116⟩,⟨Z519,Z1746,Z3538,Z519⟩,⟨(R (R Z772 u80 80) u111 111),Z2223,Z3854,(R (R Z772 u80 80) u111 111)⟩,⟨Z1063,Z2654,Z3980,Z1063⟩⟩,⟨⟨(R u65 Z125 65),Z1430,(R Z3199 u61 61),Z4142⟩,⟨Z555,Z1898,Z3614,Z555⟩,⟨(R u82 (R u65 Z866 65) 82),Z2320,Z3883,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1121 82),Z2736,(R Z4010 u120 120),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1481,Z3317,Z4159⟩,⟨Z638,Z2103,Z3724,Z638⟩,⟨Z934,(R u63 Z2398 63),(R Z3915 u72 72),Z934⟩,⟨(R u32 Z1187 32),(R (R Z2880 u40 40) u55 55),Z4032,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z417 1),Z1535,Z3437,(R u1 Z417 1)⟩,⟨Z664,Z2170,Z3806,Z664⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2561 18) 34),Z3939,(R u82 Z1007 82)⟩,⟨Z1251,Z2969,Z4057,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u123 Z3068 123),(R Z4120 u120 120)⟩,⟨Z529,(R u103 Z1791 103),Z3559,Z529⟩,⟨(R (R Z776 u95 95) u111 111),(R u112 Z2250 112),Z3861,(R (R Z776 u95 95) u111 111)⟩,⟨Z1072,Z2665,Z3986,Z1072⟩⟩,⟨⟨(R u65 Z130 65),(R Z1445 u96 96),(R (R Z3225 u125 125) u128 128),Z4147⟩,⟨Z572,(R u34 Z1922 34),Z3619,Z572⟩,⟨(R u82 Z902 82),(R (R Z2328 u111 111) u125 125),(R Z3895 u72 72),(R u82 Z902 82)⟩,⟨Z1141,(R (R Z2750 u119 119) u125 125),Z4015,Z1141⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R (R Z1497 u95 95) u125 125),Z3324,(R Z4163 u120 120)⟩,⟨(R u78 Z648 78),(R u34 Z2119 34),Z3763,(R u78 Z648 78)⟩,⟨Z948,Z2488,Z3921,Z948⟩,⟨(R u32 Z1197 32),Z2912,Z4039,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z434 65),(R u32 (R (R Z1628 u28 28) u31 31) 32),Z3467,(R u65 Z434 65)⟩,⟨(R (R u78 Z721 78) u80 80),Z2177,Z3826,(R (R u78 Z721 78) u80 80)⟩,⟨Z1025,(R u98 (R u82 Z2587 82) 98),Z3964,Z1025⟩,⟨Z1273,Z2990,(R Z4061 u120 120),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u123 Z1371 123),(R (R Z3093 u28 28) u59 59),Z4125⟩,⟨Z539,(R u34 Z1813 34),Z3577,Z539⟩,⟨(R u32 Z794 32),(R u112 Z2262 112),Z3868,(R u32 Z794 32)⟩,⟨(R u18 Z1089 18),Z2700,Z3997,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1455,(R u63 Z3235 63),Z4151⟩,⟨(R Z614 u80 80),Z2064,Z3639,(R Z614 u80 80)⟩,⟨(R u82 Z909 82),(R u112 Z2358 112),(R Z3901 u72 72),(R u82 Z909 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2762,Z4020,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z340,(R u32 Z1502 32),Z3331,Z4167⟩,⟨(R u78 Z653 78),(R u98 Z2148 98),Z3784,(R u78 Z653 78)⟩,⟨Z967,Z2513,Z3929,Z967⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R (R Z2933 u59 59) u61 61),Z4045,(R (R (R Z1233 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),Z3495,(R u65 Z450 65)⟩,⟨Z726,Z2185,Z3830,Z726⟩,⟨Z1039,(R (R Z2619 u55 55) u59 59),Z3971,Z1039⟩,⟨Z1286,Z3013,Z4083,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u123 Z1387 123),(R Z3123 u128 128),(R Z4129 u120 120)⟩,⟨Z545,(R Z1874 u39 39),Z3591,Z545⟩,⟨(R u18 (R u1 Z840 1) 18),Z2294,Z3877,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2721 u55 55) u61 61),Z4006,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1471 u31 31) u61 61),(R u63 (R u32 Z3268 32) 63),Z4155⟩,⟨Z632,Z2091,Z3706,Z632⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2367 112),(R Z3911 u72 72),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2800 u102 102) u120 120),Z4028,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z344 103),(R u32 Z1515 32),Z3339,(R u103 Z344 103)⟩,⟨Z658,(R u98 Z2157 98),Z3800,Z658⟩,⟨(R u18 Z983 18),Z2541,Z3935,(R u18 Z983 18)⟩,⟨Z1239,(R u123 Z2941 123),Z4049,Z1239⟩⟩,⟨⟨Z512,(R u34 Z1719 34),Z3505,Z512⟩,⟨(R Z745 u31 31),(R Z2195 u59 59),Z3837,(R Z745 u31 31)⟩,⟨Z1048,(R Z2643 u119 119),Z3976,Z1048⟩,⟨(R u82 Z1319 82),(R u127 (R u123 Z3050 123) 127),(R Z4095 u120 120),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),(R u127 (R u123 Z3061 123) 127),Z4117⟩,⟨Z522,Z1766,Z3539,Z522⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2226,Z3858,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1064,Z2656,Z3982,Z1064⟩⟩,⟨⟨(R u65 Z126 65),(R Z1441 u96 96),(R Z3200 u61 61),Z4144⟩,⟨Z556,(R (R Z1903 u97 97) u102 102),Z3615,Z556⟩,⟨(R u18 Z890 18),(R (R Z2323 u111 111) u125 125),Z3884,(R u18 Z890 18)⟩,⟨Z1129,Z2745,Z4012,Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1490,Z3318,Z4160⟩,⟨(R u78 Z645 78),Z2109,Z3735,(R u78 Z645 78)⟩,⟨Z935,(R u63 Z2401 63),(R Z3916 u72 72),Z935⟩,⟨(R u32 Z1190 32),(R Z2881 u55 55),Z4033,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z420 1),(R u78 Z1536 78),Z3460,(R u1 Z420 1)⟩,⟨(R u78 Z704 78),Z2171,Z3810,(R u78 Z704 78)⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2577 82) 98),Z3961,(R u82 Z1009 82)⟩,⟨Z1260,Z2977,Z4058,Z1260⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z1364 u28 28) u31 31) u59 59),Z3071,Z4121⟩,⟨Z531,(R (R Z1796 u97 97) u100 100),Z3572,Z531⟩,⟨Z782,(R u112 Z2255 112),Z3862,Z782⟩,⟨Z1074,Z2671,Z3991,Z1074⟩⟩,⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),Z1447,(R (R Z3226 u125 125) u128 128),Z4148⟩,⟨(R Z588 u28 28),(R u104 (R u103 Z1985 103) 104),Z3620,(R Z588 u28 28)⟩,⟨(R u82 Z903 82),Z2329,(R Z3897 u72 72),(R u82 Z903 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2752 u119 119) u125 125),Z4016,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),Z3325,(R Z4164 u120 120)⟩,⟨(R u78 Z650 78),(R u34 Z2131 34),Z3765,(R u78 Z650 78)⟩,⟨Z960,Z2499,Z3922,Z960⟩,⟨(R u32 Z1200 32),Z2920,Z4040,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u32 (R (R Z1629 u28 28) u31 31) 32),Z3488,(R u65 Z443 65)⟩,⟨(R (R u78 Z723 78) u80 80),Z2179,Z3827,(R (R u78 Z723 78) u80 80)⟩,⟨Z1027,Z2594,Z3965,Z1027⟩,⟨Z1280,Z2997,Z4063,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1381,(R (R Z3094 u28 28) u59 59),Z4126⟩,⟨Z541,Z1852,Z3578,Z541⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2268 112),Z3873,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),Z2706,Z3998,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1464,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4152⟩,⟨Z618,Z2074,Z3641,Z618⟩,⟨(R u82 Z910 82),(R u112 (R u78 Z2359 78) 112),(R Z3902 u72 72),(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2767,Z4023,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z341 103),(R u32 Z1504 32),Z3333,(R u103 Z341 103)⟩,⟨(R u78 Z654 78),(R u98 Z2151 98),Z3786,(R u78 Z654 78)⟩,⟨Z970,(R Z2537 u97 97),Z3930,Z970⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R Z2934 u59 59) u61 61),(R Z4046 u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z489,(R u34 (R u1 Z1666 1) 34),Z3496,Z489⟩,⟨Z731,Z2188,Z3832,Z731⟩,⟨Z1043,(R (R Z2620 u55 55) u59 59),Z3973,Z1043⟩,⟨(R u18 Z1293 18),Z3015,Z4088,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1388 u95 95),Z3177,Z4130⟩,⟨Z546,(R u103 Z1892 103),Z3593,Z546⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2297 u61 61),Z3880,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),(R (R Z2722 u55 55) u61 61),Z4007,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1473 u31 31) u61 61),(R u63 Z3269 63),Z4156⟩,⟨Z633,Z2093,Z3716,Z633⟩,⟨Z917,(R u112 (R u78 Z2368 78) 112),(R Z3912 u72 72),Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2802 u102 102) u120 120),Z4029,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z345 103),(R u78 Z1532 78),Z3341,(R u103 Z345 103)⟩,⟨Z659,(R u98 Z2158 98),Z3801,Z659⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2551 18) 34),(R Z3936 u120 120),(R u82 Z997 82)⟩,⟨Z1245,(R Z2963 u125 125),Z4051,Z1245⟩⟩,⟨⟨Z513,(R u34 (R Z1729 u2 2) 34),Z3517,Z513⟩,⟨(R Z747 u31 31),(R Z2196 u59 59),Z3839,(R Z747 u31 31)⟩,⟨Z1051,Z2647,(R Z3977 u120 120),Z1051⟩,⟨(R u82 Z1322 82),(R u127 (R u123 Z3051 123) 127),Z4099,(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
