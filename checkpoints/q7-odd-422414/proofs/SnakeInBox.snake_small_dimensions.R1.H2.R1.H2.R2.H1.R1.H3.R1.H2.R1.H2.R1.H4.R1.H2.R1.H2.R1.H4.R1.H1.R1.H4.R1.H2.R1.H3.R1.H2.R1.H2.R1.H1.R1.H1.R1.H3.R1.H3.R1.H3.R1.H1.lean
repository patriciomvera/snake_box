import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906218125) (lf 136904298930389) (lf 3522875)) (node (lf 87420906365063) (lf 828762948696850582) (lf 1892455) (lf 3375473)) (node (lf 50031738707979) (lf 98531217785703672605851654) (lf 1974385) (lf 102265050841116)) (node (lf 417827) (lf 113813011087502) (lf 1056863) (lf 123157785346106))) (node (node (lf 13355786375) (lf 7583703057) (lf 14698561738) (lf 3244363)) (node (lf 5570224147) (lf 12685107371) (lf 62129454243881) (lf 3449251)) (node (lf 1286173) (lf 15638143177) (lf 64329148424243) (lf 113260301500446)) (node (lf 6912548903) (lf 63227757748243) (lf 3416479) (lf 13825253454))) (node (node (lf 5033385995) (lf 63225610002451) (lf 6376087639) (lf 3440987)) (node (lf 47830433718291) (lf 12685107357) (lf 136904835670185) (lf 100065222246416)) (node (lf 10805829787) (lf 120410416439435) (lf 13724904574675183108148) (lf 704547)) (node (lf 15637749927) (lf 7852499029) (lf 3440927) (lf 126458467762266))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 15101264032) (lf 3457383)) (node (lf 100065692762246) (lf 680003) (lf 1941613) (lf 12214255640)) (node (lf 53328528777241) (lf 129756131049612) (lf 136905641238745) (lf 16644333688)) (node (lf 129205167022219) (lf 12617996333166656798742) (lf 3408175) (lf 128658296356966)))) (node (node (node (lf 1335431) (lf 2886000655) (lf 136354006204616) (lf 3440961)) (node (lf 113810124955783) (lf 136351858475188) (lf 1612345848116297766) (lf 3359091)) (node (lf 120407194837147) (lf 127007486173319) (lf 62129454063665) (lf 123155772080156)) (node (lf 1466531) (lf 62127843434513) (lf 1056889) (lf 131953878499386))) (node (node (lf 11208417415) (lf 132503030833297) (lf 120410617757850) (lf 3490127)) (node (lf 12013723795) (lf 12550824107) (lf 66528037642313) (lf 3416479)) (node (lf 846764701413228684) (lf 58829174317131) (lf 1666395090623021106) (lf 10604027934)) (node (lf 6912532487) (lf 133605361361107) (lf 3547567) (lf 133054732320846))) (node (node (lf 10403045515) (lf 133602945179827) (lf 6376054815) (lf 3318163)) (node (lf 30238247673863) (lf 1532087) (lf 1925227) (lf 119856431841296)) (node (lf 720663361889681550) (lf 1053955576194228362) (lf 136905641320629) (lf 15033172003)) (node (lf 15637881001) (lf 14295916693) (lf 3178785) (lf 136354072559706))) (node (node (lf 43432789811215) (lf 16443187381) (lf 63229100089443) (lf 3309929)) (node (lf 17044376608779) (lf 1679561) (lf 13429734148748914294828) (lf 704536)) (node (lf 53328528744465) (lf 44535523106831) (lf 136905574121688) (lf 12214517814)) (node (lf 3288703019) (lf 66526426882133) (lf 3522863) (lf 131957099724906)))) (node (node (node (lf 89070240874630) (lf 166029074677774) (lf 51133398278171) (lf 3547567)) (node (lf 97317584773263) (lf 33539064487963) (lf 128108608643239) (lf 3506547)) (node (lf 120409073885339) (lf 5436416071) (lf 13577380161131920359472) (lf 131951865233436)) (node (lf 1417379) (lf 101553901283135817486237712) (lf 3162371) (lf 704579))) (node (node (lf 40133852274697) (lf 131953274978448) (lf 53332555767837) (lf 3359063)) (node (lf 14161436819) (lf 1548349) (lf 136905372803303) (lf 3441023)) (node (lf 18144022421519) (lf 58829979607051) (lf 134156727894194) (lf 133051511095326)) (node (lf 127005875298439) (lf 133055538430163) (lf 3490065) (lf 827478))) (node (node (lf 13624369291) (lf 133603213598867) (lf 53332555800609) (lf 3514795)) (node (lf 47832446984211) (lf 4094042145) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 53328528793629) (lf 6241755211) (lf 16712114357) (lf 15436374118)) (node (lf 7181017131) (lf 48934106587159) (lf 3195173) (lf 131956428636256))) (node (node (lf 5301723147) (lf 170427993702438) (lf 133606435250403) (lf 3441003)) (node (lf 32437539397643) (lf 1630279) (lf 15906726093) (lf 15435874328)) (node (lf 88521357631633) (lf 12322848423588720623630) (lf 1121530463204868280) (lf 126456051843126)) (node (lf 7315267629) (lf 66526426882121) (lf 3359031) (lf 136355548954736)))) (node (node (node (lf 4764852231) (lf 401449) (lf 12765570287955625001034) (lf 3342661)) (node (lf 792721505079378056) (lf 1414163272303001626) (lf 127558852591782) (lf 3342709)) (node (lf 120409073868947) (lf 7047094345) (lf 16175169712) (lf 10940039198)) (node (lf 1482925) (lf 63228026200147) (lf 3285391) (lf 16241279043))) (node (node (lf 1812062219) (lf 63225878454323) (lf 6510338139) (lf 3490135)) (node (lf 116560313360530) (lf 4094074909) (lf 136904835915945) (lf 9663873040)) (node (lf 10551960966121102983182) (lf 129206509478091) (lf 2007157) (lf 12482723875)) (node (lf 7046766631) (lf 5973385299) (lf 3424537) (lf 16241279062))) (node (node (lf 95118293082253) (lf 4094074931) (lf 106390194929471084095537184) (lf 3342691)) (node (lf 47832446984199) (lf 1441222253529661472) (lf 129758144512202) (lf 10469212184)) (node (lf 2214846481) (lf 7315628109) (lf 13872528070710125199448) (lf 16107462768)) (node (lf 7181000715) (lf 47834326425623) (lf 3326245) (lf 15704342629))) (node (node (lf 5301854223) (lf 12416639155) (lf 827491) (lf 3178861)) (node (lf 32437673615371) (lf 47834057990151) (lf 16175177901) (lf 16643981336)) (node (lf 88521290514576) (lf 13893189830) (lf 1999036) (lf 136351656640566)) (node (lf 15906218155) (lf 66526426865689) (lf 3522871) (lf 15906218155))))) (node (node (node (node (lf 9518817198302440800262) (lf 3288686631) (lf 136904298930377) (lf 3277117)) (node (lf 113809185431687) (lf 136901614297269) (lf 57731273252903) (lf 3441009)) (node (lf 85232590831888008332066826) (lf 127007486189767) (lf 62129722695761) (lf 113260167282716)) (node (lf 811043) (lf 53331750412365) (lf 25636634718) (lf 12483076154))) (node (node (lf 10134610055) (lf 7583703085) (lf 14698561690) (lf 3342667)) (node (lf 3422773267) (lf 12685107355) (lf 66527500755017) (lf 3539321)) (node (lf 103914654638235) (lf 1044953874296258696) (lf 1666395641519816786) (lf 10603905054)) (node (lf 56628540153895) (lf 63228026183699) (lf 3449251) (lf 126457662455886))) (node (node (lf 5033517067) (lf 63225878437907) (lf 6376087631) (lf 3490139)) (node (lf 17044108140551) (lf 12685058205) (lf 1080992019110232232) (lf 102264245534736)) (node (lf 10805829783) (lf 129206509461643) (lf 13724918087123332661300) (lf 1335382)) (node (lf 12416589993) (lf 6241820693) (lf 3473695) (lf 128657491050586))) (node (node (lf 1171471) (lf 12685058227) (lf 1843360) (lf 3539303)) (node (lf 10330573015638421454868) (lf 811075) (lf 62129722712141) (lf 12482723864)) (node (lf 2214830097) (lf 1695823) (lf 136905641238713) (lf 102266795671606)) (node (lf 837764100167843978) (lf 12617996332616565440534) (lf 3440943) (lf 131956831289446)))) (node (node (node (lf 1204363) (lf 166029477363750) (lf 136354476007624) (lf 3473729)) (node (lf 711647915559436422) (lf 136351858475176) (lf 1612345848116068390) (lf 3391859)) (node (lf 120407060603027) (lf 113263121064070) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 1859747) (lf 62128917192781) (lf 8657969249) (lf 133053390143546))) (node (node (lf 13355901063) (lf 132503030800529) (lf 53332555817045) (lf 3178833)) (node (lf 14161207443) (lf 12550824091) (lf 66528037642281) (lf 3359103)) (node (lf 846763051944411276) (lf 58829979623499) (lf 134706483716307) (lf 126454441230366)) (node (lf 88859811120682653817520134) (lf 120410819158163) (lf 3383707) (lf 136353267253326))) (node (node (lf 11476787339) (lf 133603213615283) (lf 6375989279) (lf 3375457)) (node (lf 47832447000599) (lf 1532063) (lf 59930564976683) (lf 123154966773776)) (node (lf 1318945) (lf 1053962173263995018) (lf 16443662549) (lf 15033720928)) (node (lf 15637749897) (lf 16443449557) (lf 3244321) (lf 15033213024))) (node (node (lf 5301739535) (lf 16443220149) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 32437673631771) (lf 1745097) (lf 16175177963) (lf 14630469656)) (node (lf 6509830169) (lf 52232104534031) (lf 136905574121656) (lf 119858981978166)) (node (lf 4094009387) (lf 53332287348809) (lf 3162419) (lf 133056611369066)))) (node (node (node (lf 1105927) (lf 1450033) (lf 51133398212635) (lf 3178821)) (node (lf 720655664502898824) (lf 33539064422427) (lf 127558852821190) (lf 3539315)) (node (lf 120407194820755) (lf 5973286983) (lf 132507057856689) (lf 133051376877596)) (node (lf 1482915) (lf 1728595) (lf 3187075) (lf 14630469699))) (node (node (lf 92918464454791) (lf 1466419) (lf 53332555702301) (lf 3408215)) (node (lf 7748434236364146507923) (lf 4094124085) (lf 132506789404873) (lf 3473791)) (node (lf 17044242358287) (lf 99739700883462732043010058) (lf 134156727763122) (lf 136350046027806)) (node (lf 819747502366670982) (lf 119860996235410) (lf 3162391) (lf 15435874390))) (node (node (lf 13624500363) (lf 6863008549520194945170) (lf 53332555735073) (lf 3162467)) (node (lf 30238650327047) (lf 175925887369248) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 18144022437905) (lf 7315497035) (lf 16443416757) (lf 15704342563)) (node (lf 58827831877675) (lf 52232775720983) (lf 3227941) (lf 133055940280416))) (node (node (lf 2080497671) (lf 170427993702422) (lf 128658297348258) (lf 3457387)) (node (lf 50031738724379) (lf 47834058006599) (lf 15906726061) (lf 15704342552)) (node (lf 123705863954589) (lf 12322848423588720590862) (lf 16443613373) (lf 128655075131446)) (node (lf 7315365933) (lf 66526426882073) (lf 3408183) (lf 136355683172466)))) (node (node (node (lf 2617434119) (lf 7583703081) (lf 12765570287955625000986) (lf 3162439)) (node (lf 1204243) (lf 1414163272302936090) (lf 127008761233574) (lf 3252619)) (node (lf 120409073868939) (lf 14564270279) (lf 16175136944) (lf 100066161770526)) (node (lf 98967590600866) (lf 63227623530515) (lf 3293443) (lf 13825130574))) (node (node (lf 2885804043) (lf 63225475784723) (lf 6510338135) (lf 3539287)) (node (lf 116560313417877) (lf 11658617006051033448476) (lf 136905372803273) (lf 85771570872336)) (node (lf 10551960966121102950414) (lf 129207314784459) (lf 66528306159701) (lf 12483584058)) (node (lf 7046832169) (lf 6241820755) (lf 3244315) (lf 16643981398))) (node (node (lf 112710479126669) (lf 7852171315) (lf 106390194929471084095471648) (lf 3359079)) (node (lf 84023517438318590189256710) (lf 175930450772000) (lf 129758144512170) (lf 10603446296)) (node (lf 6509830175) (lf 15906480331) (lf 1693423836756607080) (lf 16241279011)) (node (lf 58827831861259) (lf 12617996333166656897094) (lf 3211559) (lf 16107044965))) (node (node (lf 81605370651179753903570950) (lf 12416639143) (lf 860261) (lf 3244397)) (node (lf 50029859659787) (lf 56630151012359) (lf 132507057627309) (lf 86871887822876)) (node (lf 1335331) (lf 113813011087502) (lf 1933500) (lf 113262180548666)) (node (lf 12685025453) (lf 66526963769417) (lf 3359035) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 3288686607) (lf 123159866671304) (lf 3350935)) (node (lf 113810124972175) (lf 136901614297257) (lf 56631493189671) (lf 3457393)) (node (lf 87421711769747) (lf 113812943986823) (lf 62129722695729) (lf 10469687324)) (node (lf 1368227) (lf 53331750412361) (lf 8658034801) (lf 126456320278586))) (node (node (lf 11208351879) (lf 7583703081) (lf 14698496154) (lf 3440975)) (node (lf 5570256915) (lf 103916399648939) (lf 66527500754985) (lf 3187075)) (node (lf 720662262378037388) (lf 1663051) (lf 1666395641519816754) (lf 119857371365406)) (node (lf 3691307015) (lf 102157552558725185994768402) (lf 3482023) (lf 128656685744206))) (node (node (lf 11476770955) (lf 92487031301390908245950482) (lf 6376087583) (lf 3178845)) (node (lf 30238650343447) (lf 12684992669) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 10805829775) (lf 129207314768011) (lf 16712114419) (lf 14630469667)) (node (lf 11879653513) (lf 14564368595) (lf 3490079) (lf 131956025983066))) (node (node (lf 1140973579) (lf 16443154611) (lf 15101264032) (lf 3178857)) (node (lf 10330573015638421454856) (lf 630857) (lf 62129722712109) (lf 548888)) (node (lf 6509830173) (lf 44535523139655) (lf 136905641107641) (lf 12214362166)) (node (lf 1053936882281627786) (lf 1777753) (lf 3457327) (lf 133056342933606)))) (node (node (node (lf 1335435) (lf 166029477363726) (lf 1794139) (lf 3506497)) (node (lf 44533509398543) (lf 1531963) (lf 1612345298024710182) (lf 3424627)) (node (lf 102814874558603) (lf 126457260597382) (lf 13577380161132188991536) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 62128917192777) (lf 1056881) (lf 136351925076026))) (node (node (lf 13356032135) (lf 97318323159184) (lf 53332555817037) (lf 3293523)) (node (lf 12013756563) (lf 12550758555) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 1302559) (lf 58829979639883) (lf 134706483716275) (lf 128653464518686)) (node (lf 127005875314855) (lf 133604958691475) (lf 3162383) (lf 14630469718))) (node (node (lf 13624270987) (lf 133603213631667) (lf 1843297) (lf 3440993)) (node (lf 30238650327059) (lf 1499295) (lf 1630362445917470794) (lf 9664503824)) (node (lf 18144022470681) (lf 1679437) (lf 16443662517) (lf 1335397)) (node (lf 1400875) (lf 16443416725) (lf 3293473) (lf 126458870415456))) (node (node (lf 2080497675) (lf 16443154581) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 50029859676187) (lf 1745101) (lf 132507057873101) (lf 15033171992)) (node (lf 6509830161) (lf 52232104501263) (lf 136905573990584) (lf 123157516910646)) (node (lf 7315234859) (lf 66526963769431) (lf 3277107) (lf 136355146301546)))) (node (node (node (lf 1543626759) (lf 401453) (lf 52232909905947) (lf 3227973)) (node (lf 792713258540826760) (lf 32439015923739) (lf 127558852821158) (lf 3277173)) (node (lf 120407194820747) (lf 7047028807) (lf 16175169768) (lf 136349911810076)) (node (lf 1417385) (lf 50033618231379) (lf 3195139) (lf 15033172035))) (node (node (lf 109962438189190) (lf 32439284441139) (lf 12839352759550854397980) (lf 3424599)) (node (lf 15944596496403) (lf 4094124077) (lf 132506789404841) (lf 3506559)) (node (lf 52228882915343) (lf 99740291179273090748661770) (lf 1099011914909499570) (lf 12214255651)) (node (lf 1384489) (lf 133055135768722) (lf 3293463) (lf 15704342614))) (node (node (lf 1155085) (lf 8929061900174174208146) (lf 53332287299617) (lf 3260771)) (node (lf 47830836371463) (lf 175930450870320) (lf 130307900334283) (lf 133050571571216)) (node (lf 2214846489) (lf 6241787981) (lf 1117027414004367540) (lf 15704809578)) (node (lf 3959775243) (lf 48934106488855) (lf 3260709) (lf 136354475212896))) (node (node (lf 43432789794823) (lf 170427993604118) (lf 133056343859362) (lf 3506539)) (node (lf 32437673615379) (lf 56630687899719) (lf 130307900154029) (lf 16107044888)) (node (lf 123705863954577) (lf 12322848423038629232654) (lf 1999084) (lf 131953610063926)) (node (lf 11879686315) (lf 66526963769429) (lf 3424567) (lf 11879686315)))) (node (node (node (lf 4764917767) (lf 401425) (lf 12765570287955624935450) (lf 3211591)) (node (lf 1812127763) (lf 1414162721943142426) (lf 1908841) (lf 3375481)) (node (lf 6862900449933387776138) (lf 15638012103) (lf 132506990739632) (lf 102265185058846)) (node (lf 1368103) (lf 63228026216531) (lf 3326211) (lf 119860592590926))) (node (node (lf 5033287691) (lf 32439284424723) (lf 6510338127) (lf 3359067)) (node (lf 1237015) (lf 12685107381) (lf 136905372803241) (lf 86871082516496)) (node (lf 10551960965571011592206) (lf 120410282221707) (lf 66528306159669) (lf 13825064995)) (node (lf 11879653543) (lf 7852433491) (lf 3359007) (lf 123159932829786))) (node (node (lf 774704907479523466) (lf 4094074901) (lf 106390194929471083827036192) (lf 3408231)) (node (lf 100615985488019) (lf 581699) (lf 129758144315562) (lf 286744)) (node (lf 18143888220177) (lf 13758980237) (lf 1693423836756607064) (lf 16241680498)) (node (lf 90068884532266470469812234) (lf 12617996333166656897046) (lf 3309867) (lf 16241279077))) (node (node (lf 87420906365067) (lf 12282388647) (lf 893029) (lf 3342701)) (node (lf 50031738740763) (lf 56630687883271) (lf 15906480301) (lf 10469269532)) (node (lf 319523) (lf 13893189774) (lf 16376496316) (lf 12482953274)) (node (lf 15906250925) (lf 53332287234073) (lf 3391803) (lf 15906250925))))) (node (node (node (node (lf 1204359) (lf 3288653839) (lf 136354476007636) (lf 3375425)) (node (lf 113810124955787) (lf 101717040857256) (lf 1612345848116297798) (lf 3482023)) (node (lf 87421711769739) (lf 127007083520135) (lf 62129722499121) (lf 119857237147676)) (node (lf 1400995) (lf 62128917192783) (lf 8658034785) (lf 128655343566906))) (node (node (lf 13355835527) (lf 7583703057) (lf 120410617757850) (lf 3457359)) (node (lf 14161191059) (lf 103916399648923) (lf 57731273269289) (lf 3219847)) (node (lf 846764701413228692) (lf 50033081294923) (lf 1666395641519685682) (lf 123155906297886)) (node (lf 6912663591) (lf 102158438020455122562727954) (lf 3514795) (lf 131955220676686))) (node (node (lf 13624254603) (lf 92487031319405306755432466) (lf 6376054863) (lf 3244381)) (node (lf 47830836387863) (lf 851282596235411612) (lf 1117024664621220008) (lf 9664380944)) (node (lf 10671546511) (lf 981897982156300426) (lf 136905641320661) (lf 14631067738)) (node (lf 15637815465) (lf 16443416787) (lf 3522847) (lf 133055537627226))) (node (node (lf 2080514063) (lf 12685090997) (lf 1859683) (lf 3211625)) (node (lf 1269787) (lf 11953940565911115726914) (lf 59930564993069) (lf 13825064984)) (node (lf 2214797329) (lf 44535523139599) (lf 136904835801273) (lf 113261912113206)) (node (lf 1417261) (lf 53332287348821) (lf 3506479) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 166029477330958) (lf 51133398278219) (lf 3522881)) (node (lf 82209907429036952849072140) (lf 33539064487979) (lf 128108608643271) (lf 3473779)) (node (lf 120407060603019) (lf 1646665) (lf 13577380161132188794928) (lf 128653330300956)) (node (lf 1384611) (lf 62128917192721) (lf 1056865) (lf 13825065027))) (node (node (lf 13745036271623) (lf 131953275011216) (lf 53332555816989) (lf 3342675)) (node (lf 14161240211) (lf 846779546229620890) (lf 108807751488355205353373736) (lf 3408255)) (node (lf 18144022454287) (lf 50033081278475) (lf 134156727894226) (lf 131951999451166)) (node (lf 127004935774343) (lf 133605361344659) (lf 3211535) (lf 15033172054))) (node (node (lf 11476885643) (lf 133602945163411) (lf 53332555800657) (lf 3490145)) (node (lf 47830836371475) (lf 12483739806) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 2214846493) (lf 5436448843) (lf 16712114389) (lf 15435874339)) (node (lf 3959791659) (lf 52232775721043) (lf 3178789) (lf 128657893703776))) (node (node (lf 43432789794827) (lf 1499191) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 32437539397651) (lf 14228750536) (lf 132507057873069) (lf 827416)) (node (lf 87046200935750735069642768) (lf 12322848423588720623686) (lf 136904768684216) (lf 12214640694)) (node (lf 4094042157) (lf 53332287348761) (lf 3309875) (lf 133057014022256)))) (node (node (node (lf 2617368583) (lf 7583703085) (lf 52232909840411) (lf 3293509)) (node (lf 792721505079378060) (lf 1414163272303001642) (lf 1044962122311188646) (lf 3309941)) (node (lf 120409073901723) (lf 5973352521) (lf 132506990739632) (lf 10603487262)) (node (lf 1482921) (lf 63227757764691) (lf 3227907) (lf 16107044931))) (node (node (lf 1138699) (lf 63225610018867) (lf 12839366271999003951132) (lf 3473751)) (node (lf 46731190542357) (lf 4094124061) (lf 136904835915977) (lf 3539327)) (node (lf 10551960966121102983190) (lf 120410416455883) (lf 133605831098546) (lf 12215148598)) (node (lf 3288670247) (lf 1744981) (lf 3375385) (lf 16107044950))) (node (node (lf 86321394720907) (lf 1482805) (lf 106390194929471084095537232) (lf 3309923)) (node (lf 47832447049751) (lf 175930450870304) (lf 130307900137643) (lf 136349106503696)) (node (lf 53328528793625) (lf 7315529805) (lf 2039929) (lf 16107044899)) (node (lf 7181131819) (lf 52232641470487) (lf 3309861) (lf 15435874405))) (node (node (lf 5301723143) (lf 1396146124410372118) (lf 133056612294818) (lf 3539307)) (node (lf 50029859659795) (lf 56630687948871) (lf 16175177933) (lf 16241279000)) (node (lf 123705863938193) (lf 113813078204559) (lf 16376496316) (lf 133053121708086)) (node (lf 12684992683) (lf 53332287332377) (lf 3473719) (lf 12684992683)))) (node (node (node (lf 11208302727) (lf 925745) (lf 12765570287405265141786) (lf 3342663)) (node (lf 3422740499) (lf 12685107379) (lf 66528037642343) (lf 3424633)) (node (lf 8043618172539877081226) (lf 13490512009) (lf 1990771) (lf 10603749406)) (node (lf 3691323431) (lf 50033618214931) (lf 3350935) (lf 123159127523406))) (node (node (lf 2885902347) (lf 63225878470707) (lf 6510338079) (lf 3391835)) (node (lf 17044108140563) (lf 12685107373) (lf 132506789159081) (lf 9663963152)) (node (lf 88521357615247) (lf 129207314800843) (lf 64329148440629) (lf 13825761358)) (node (lf 12416524455) (lf 7852466261) (lf 3408159) (lf 14630559834))) (node (node (lf 918828891648401546) (lf 7852236853) (lf 1843416) (lf 3424615)) (node (lf 86871553228934) (lf 614467) (lf 129207784521898) (lf 1335320)) (node (lf 2214830105) (lf 15906480269) (lf 1693423836756508760) (lf 16643981347)) (node (lf 129204227498123) (lf 12617969311018801217558) (lf 3359023) (lf 16643981413))) (node (node (lf 113809185431691) (lf 12282290327) (lf 958565) (lf 3285391)) (node (lf 50031738707987) (lf 98530627489893313900199942) (lf 1080994218401956012) (lf 100066027552796)) (node (lf 352291) (lf 13893157006) (lf 16376496316) (lf 119859250413626)) (node (lf 15906349229) (lf 66526963769369) (lf 3473723) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd61c3843d06dd 0x1fde16e82e3090d 0x1fe60be81830911 0x196a288c21f0a21) (w 0x1ab42de465b8d5a 0x4dc3fdc6070b7b 0x1ffe35085e28ffb 0x1bd2400c6ad0c0d)) (q (w 0x200e3f887d107fe 0x56c402c0fd026d 0x1f24399878d0872 0x183e2d4860e900f) (w 0x171416d85a70c19 0x202e350869e9013 0xb6c2ad880d8c12 0x1a7c3508682901f))) (q (q (w 0x204607e87808d07 0x177a409c4710925 0x1a8432648158d5a 0x192a326c45d0d3e) (w 0x1aac2c1469f8b7a 0x1ab434e48178b56 0x206e35686aa9033 0x117440ec5830c96)) (q (w 0x17ee35685fa903f 0x1234330c5a50cc1 0x206e40d869c9043 0x20042ef48238b06) (w 0x206640c85f08bbf 0x1082412c3ff0dd1 0x7042634827867e 0x20ae2d485c69053)))) (q (q (q (w 0x82a2d8c6510b61 0x2054340482d834e 0x20c61f986ec905f 0x1c42419c21f05b5) (w 0x160a41ac7c5085e 0x16a435b46b58d6a 0x170a2e3c5c70b06 0x1c4241bc5e50d0e)) (q (w 0x31c3754839856e 0x20f6178837e9077 0x20fe21c843b0f59 0x20fc3d784410f79) (w 0x210607e8138907f 0x75c106484382b6 0x1b2a423c71d108b 0xb6a424c15b02b2))) (q (q (w 0x944008484b8c0e 0x1a942f5484d8312 0x17ae0c682450b9e 0x86e10d84ab0a19) (w 0x1a0e2af86830a19 0x94a427c8370271 0x7e42bb485184c2 0x17ec303485383ee)) (q (w 0x215e16b829710ab 0x14ca42cc4eb0a29 0x12ec2b4485b8a8a 0x217e3a1801090bb) (w 0x189a327c6510c9d 0x163c39346278d0e 0x218e2c786ec90c3 0x179c314c6510c51))))) (q (q (q (q (w 0x219e2d185f490cb 0x1c92434c69f08b5 0x1ab431e486b8882 0x17f2436c64b0c7b) (w 0x163c3c0486f8d52 0x21ce2c787bc90e3 0x423a3c7470021 0x1cec008474b8e96)) (q (w 0xb9c2cf86188e77 0x1ac42c148758bb2 0x21de19b84248d63 0x21e622184470f59) (w 0x83c43dc5a50bc9 0x21c3cf487d8c16 0x21c008487f8e96 0x21fc21d87430f36))) (q (q (w 0x10f422387ae9103 0x1e6a440c8811107 0x1c8a442c7210892 0x2216442844b088e) (w 0x181c2f8c6ad0be1 0x18d2444c275110f 0x222e2e086358d42 0x1ab4318488d87c2)) (q (w 0x1702447c69d0c63 0x1cdc008489190ce 0x179434386b28e6f 0x224e10785e58b06) (w 0x83c2f4c5a90bd1 0x1de244bc63b112b 0x1db444cc76907da 0x169e2d385c49137)))) (q (q (q (w 0x175412385990bd9 0x16663a1819a848f 0x17622e2c61305cd 0x108a2cfc18d0b3e) (w 0x15142b645d98156 0x112421d87268bdb 0x1e0421d877c8e87 0x227e27b8514913b)) (q (w 0x14c2450c86f0be5 0x11c426d48a38a8a 0x229e354863e914b 0x162439948a98c66) (w 0x22b632f848a9157 0x15a2457c5890f75 0x189c2e148b18a8a 0x168e2d188ac9167))) (q (q (w 0x22b63db84b10f65 0x1f5245ac4f70a31 0x126245bc58f0b12 0x1ffc2fa48b9896a) (w 0x22a2fac275041e 0x1ffe1bf8379009a 0x189245dc88d0275 0x21ac39146258d42)) (q (w 0x112422287ac90d7 0x2004355486b90d6 0x1eea355c58305b2 0x4ea400c7330892) (w 0x1cfc00848099012 0x1ebc21f87228e7f 0x11a439647438e86 0x11a43e748bd8e62)))))) (q (q (q (q (q (w 0x1c2407687bc917f 0x6f40e0851a9183 0x23162e3813a9187 0x1a12463c3210a35) (w 0x7fc26e48c98b4a 0x1ab433648cb83ee 0x2336184837e8cdb 0xa2614581970511)) (q (w 0xb6a145c21d05b5 0x233e2c0821d10fa 0x1a32417c82f0a19 0x1ab434448d18d42) (w 0x234e0e1822c8d5b 0x17ca46ac1a7119d 0x157a46bc68b0d52 0x215414c48d98d3a))) (q (q (w 0x5ac37448db85ae 0x233e0b688ce91bb 0x173c46fc6a50b21 0x764470c18d0006) (w 0x12742ad48e383a2 0x239e29d855c91cb 0x1a2a474c3ff0ab9 0x235c13948eb8d52)) (q (w 0xf4c13948d78a4a 0x168434e85f30aba 0x1604344868b0b56 0x9cc40c855c87a7) (w 0xf4c29383d7079e 0x75c10843cf8b02 0x1a2c354865c87a7 0x168630382d887af)))) (q (q (q (w 0x16ae10685df05b1 0x16462c985910005 0x1d2a2c9c02b06fd 0x1aa42f0465d8226) (w 0xa6a2fec5fd0d13 0x75c3c6468b90aa 0x23b608b84229033 0x1802477c1a70421)) (q (w 0x69c24645a98b52 0x11d60c584748c03 0x137a478c33f0701 0x1e6a479c04b009a) (w 0x23de3cf88f58876 0x23e6441883f067e 0x157a47dc49f11b1 0x13ac26d48fd893e))) (q (q (w 0x16962d2860a91ff 0x236a480c5390ae9 0x1a1246dc581056e 0x15e22d2c2db0b4a) (w 0x240e29c86858562 0x236a482c4eb0ae9 0x220c47b4907847e 0x20be417820c9107)) (q (w 0x9ca47bc3cb0aa9 0x2402484c2d7110e 0x15e2485c52309c2 0x464211490d8a72) (w 0x22864508296921f 0x17fc339c6870ce5 0x15ec13585748d0f 0x244e11f82989223))))) (q (q (q (q (w 0xa6a48ac1d709a1 0x245e26886878d0e 0xed248cc6a90cdd 0x13842bd491b878e) (w 0x19c248fc2b1123b 0x148c266868d0d42 0x24862d482968d1b 0x19ba491c4b30a29)) (q (w 0x1384266466f8d12 0x24962a785788d13 0x249e10f821d0da5 0xdfa47ec58111f9) (w 0x1a8432f49298606 0x24b6024837c9257 0x145428c81c70989 0x24be0b98462898b))) (q (q (w 0x1a8a498c40305dd 0x5141be46a3912a 0x24ce1f9855c912b 0x8be1188195045d) (w 0x15a2118c5f10d01 0x98414349358a72 0x24e633984d0926f 0x1a8e0d386a311f9)) (q (w 0x184a36fc6df0021 0x184e173800311be 0x2dc05a8031005e 0xbe0ae80e301ca) (w 0xc611a823d11c1 0x1a8a05ac18f0021 0x11043cd40b78442 0x632072c8790f3a)))) (q (q (q (w 0x84c28e415d90ea 0x14761e58574831f 0x1a8e36384470d89 0x21d63db84470f4d) (w 0x21e63be84410efd 0x237e3d984410f81 0x24ee37484410dd5 0x24f63db84410f89)) (q (w 0x109249fc31b0615 0xea421149418676 0x251619f83789287 0x251e2b481c90ad9) (w 0x221e139888705b5 0x6324a4c0670d81 0x31c09b4247848e 0x1aa42df494b8892))) (q (q (w 0x160c40d855c8d53 0x253640e84589037 0x184a4a7c8a70d5d 0x14ba4a8c327065e) (w 0x7fc2ba495388e2 0x1441a449558af2 0x4ea4abc4230842 0x14a24acc2731122)) (q (w 0xd24adc4d3052a 0x146a4aec021063e 0x1aa431f495f8962 0xe7c1ca86128c7f) (w 0x1aa63598582873f 0x84c359c49d0a35 0x258e16d855f12c3 0x1072498c4011261))))))) (q (q (q (q (q (q (w 0x11724b2c32d01da 0x19342af469f8d3e 0x2232326c49f07fe 0x259e4a580c707de) (w 0x25a61bf80250ffd 0x1bb2496c0511259 0x1814311496b818e 0xcd600183350b3a)) (q (w 0xce44b6c4f109b1 0x25c6042837e92df 0x4ea126c24d0a61 0x4da4b9c3dd1116) (w 0xe1c285469f8d3e 0x223644681368a17 0x25d60d684b50929 0x20124bbc38508b9))) (q (q (w 0x1abc2c149798b8e 0x186630c82e68d5f 0x4da4bdc54b0a5d 0x194431c45c78b8e) (w 0x7860f0884c8c73 0xa744bec5a90d6d 0x18442fc497f8b06 0x160c13986b70bf3)) (q (w 0x25324c0c0cb0c23 0x9c1bc498382d6 0x207422b498586fa 0x26260a58462930f) (w 0x262e1bc89850619 0x143a4c6c2850add 0x13c4177498f870e 0x264e06b81369323)))) (q (q (q (w 0x150430b86490d2d 0x6fc2b7499585ce 0x12524cbc4b9092a 0x14c24ccc4b9035a) (w 0xb9a4cdc5490492 0xe1c4c346158c2a 0x1254016830a930f 0xc2424d499d8926)) (q (w 0x124c414849a933f 0x268625885689053 0x10824d1c5450ae9 0x3f414e49a58676) (w 0x26a619c898a934f 0x10724d5c1c10985 0x185c17349ad81fa 0x185e411855e85cf))) (q (q (w 0x121c24681b9095d 0x190e32886428373 0xd1a328c97d0b05 0x35c1394823800a) (w 0x26be02f812a92fb 0xd1a328c6510531 0x26c626d84d900a6 0x197a4d9c80d05ad)) (q (w 0x152c2ba46258c4a 0x160c4a7841a8cbf 0x1fd617b87f4929f 0xa9615281f703c5) (w 0x11ca4dac4b10a29 0x62412a44738316 0x6ce0c281b284ab 0x78a23bc18b08ed))))) (q (q (q (q (w 0x61c0f241e3830e 0x94e0c4825283cb 0xa92428c18910a1 0x11ec25642a58312) (w 0x150623f8540895b 0x772199c2df0665 0x11ec25741dd82fe 0x150e23f8542895f)) (q (w 0x13a2122c1810489 0xb841d344e988fa 0xe9617083a4874f 0xc020d5c17d0355) (w 0xb7417f430185ba 0x11b60c1846c85ff 0x11ba235c18308d5 0x22043a1446f8306))) (q (q (w 0x23a62c388e89103 0x86a402c4451009 0x10fc421421b8b0a 0x17ae0c085ea9087) (w 0x238a19ac2df0669 0xb7c4a848e382fe 0x259e21f896692a3 0x1a7a1cfc2e1073d)) (q (w 0x161c326469f887e 0x26de2c4884a8c9b 0xa2cdc59b0005 0x1654001459d8b3a) (w 0xe2cb80028b2b 0x6322cbc5cf0319 0x174c0c645cf8ba2 0x174e2ea818c8ba3)))) (q (q (q (w 0x160a0c6c5d70319 0x1a842dc45838d6e 0x175635286528b73 0x16b22ebc6a50c35) (w 0x1a942d945ad8d4a 0x165635385948b67 0xa2e7c6a70b9d 0x1a6c2e840038d36)) (q (w 0x185634d86148ba3 0x174a30dc67f0ca9 0x19242da45d38cfe 0x173632485cc8b6b) (w 0x166a316c6490c59 0x1924173459b8c92 0x1676302859c85cf 0x420c2c1850021))) (q (q (w 0x62c00841938326 0x5ee0bd80108317 0x420c3c1870021 0x64400841898312) (w 0x18163a680108323 0x42324c7190021 0x1d7400846538ea2 0x19fe3ac80108cab)) (q (w 0x4234dc7610021 0x240cd40118eaa 0x36006819a8013 0x11b2007c00f0335) (w 0xb8c235419b85c6 0x11b6171846e88d7 0x11aa0cdc4790335 0x11e4236446b88f2)))))) (q (q (q (q (q (w 0x11be224899288db 0xb9a350c15712cd 0x117a1f8c3f107d2 0xde2352c5750ac2) (w 0xea44bd46a785e2 0x3400481888d6f 0x1d3615b82d68e33 0x1d461d980b10a61)) (q (w 0x13123aac4f70ae9 0x12940ae475989ee 0x205c303475d8946 0xcf619e84248ec3) (w 0x223e2ae888f07b9 0x14da4b3c3371315 0x4e24c9c531078e 0x143a459c3751166))) (q (q (w 0x1341a549b9844e 0x13fa4ddc37f06f2 0x26f62ba857903fe 0x143a4dfc1410845) (w 0x1d8416d49c1843e 0x27162ce86589387 0x167a4e3c17708c5 0x20342af49c98376)) (q (w 0x1454109849d05b6 0x167431749cb8a32 0x273e05e8148939b 0x15ea4e8c9190999) (w 0x7ec11649d386b6 0x145428c857b096a 0xe4c21149d589ee 0x227e258889e93af)))) (q (q (q (w 0xb5a447c0cb111d 0xc341bf49d98ec2 0xd2c4edc04d000a 0x15e24efc98b13bb) (w 0xb042bc49e1878e 0x279627589b093c7 0x199e2e786670959 0x18da4f3c9c508d5)) (q (w 0x11a41ed84cd0ce6 0x27a61ce832d05ee 0xc0241ec0631079 0x26f24f5c59d0c3e) (w 0x39c21249ed8a9e 0x15d24f8c32513df 0xc9421049f38a9e 0x9ac2bd49f58726))) (q (q (w 0x1556135855493ef 0x1452320c8d10c81 0x15542bd49f9893a 0x7b427445558aea) (w 0x167c33e41ed899a 0x15d41e5855493f7 0xb5a4ffc4e113fb 0xc7428a4a0182d6)) (q (w 0xf8400a83749407 0x11c426c4a0585f2 0x28260d68498940f 0x924505c54d0a61) (w 0x13ac27b8956941b 0xd541a8836e941f 0x284e17884929423 0x10d630a86470869))))) (q (q (q (q (w 0x191e276833b09b1 0x28561ac83510999 0x285e212804f09bd 0x286624d831d0929) (w 0x121a50dc2a30af5 0xc8442c49f993f2 0x15341258530943b 0x109405783b4943f)) (q (w 0xbb419d89a51443 0xd1c00583b2934b 0x289617b83da9447 0x1192513c3250849) (w 0x13dc2aa4465943a 0x2bc1a484249453 0x28ae4ab83b50016 0x183c40d890305ad))) (q (q (w 0x207422d49038b06 0x124c01681b2903b 0x15bc13d802d892a 0x145213dc495132e) (w 0x12ec1774a2d89da 0x28c625b8492945f 0x28ce249831b1339 0x15ea510ca210841)) (q (w 0x108a465c4f31196 0x12c413d4a358216 0x1544141856a946f 0x25b619d896c9473) (w 0x28ee27982bf0af5 0x154451ec2bd0af1 0x25042788a1a947f 0x1ac446885229483)))) (q (q (q (w 0x13cc162857a9487 0x145c0e1856e948b 0x29262758a47897a 0x15d2525c8eb0d5d) (w 0xe745124a4d89e2 0x293e4cb802c944b 0x9ea528c3af0a6d 0x13842bb427b88e2)) (q (w 0x2956155825294a7 0x101252bc35b0841 0x13dc4d14a5985da 0x29761d48a5b85de) (w 0x166a3a8c7510a5d 0x52c16d4a5f813a 0x1a9e19286a694c3 0x298e41383c51441))) (q (q (w 0x29961bc831b1315 0x2882533c3c5104d 0xce41774a69866e 0x187c172830094d7) (w 0x10404e859d066a 0xf6c20c841b003a 0x7e40f14a6d87ba 0x14a412d854294df)) (q (w 0xf1c4134a718a46 0x27b64f682ee94e7 0xbba534c2ed14d1 0x7418049f393e6) (w 0x29b253ac3dd07b6 0x12c1be4a6d873a 0x29de1a184df0097 0x29e625281a30911)))))))) (q (q (q (q (q (q (q (w 0x4ea53dc52104e5 0xc941be4a7d81ae 0x2a061d682ee94ff 0x108a541c49d0931) (w 0xd0c1be4a85815a 0x2a262a3852e950f 0xde2545c33906f9 0xba44d44a8d8672)) (q (w 0x2a3e28e82ee9353 0x146a548c4eb143a 0x2a562b58a938386 0x15e429a82a70845) (w 0x29b2153c54b0752 0x116432586310c7a 0x18f61d584228a6b 0x28d24cfc1b1133d))) (q (q (w 0xc2424c4a35875e 0x6f424c4a6d8362 0x124c1908828952f 0x28a61768a289053) (w 0xb3a518c3031461 0x6f40d94a998502 0x12e4142856a9537 0x157c28482da953b)) (q (w 0x193c405860708ba 0x142635a86b1102e 0x22e618481b11171 0xf7254fc30506fd) (w 0x4140a44aa1873a 0x2a961ce83da9547 0x25ce063839d12e5 0x26ea47dc81711f5)))) (q (q (q (w 0x2a9e174831b143a 0x15e2554c5510ad9 0xf2c2b54aab8aa2 0x1374022805c955b) (w 0x24c427883611196 0xd862b0857480bb 0x15e24acc0c512b1 0x16a414d4aaf8a9a)) (q (w 0x2ace2fc82749563 0x2ad627b83610a29 0x2ade17783c512ad 0x17a55cc5610a29) (w 0x2ac0c2405f86ba 0xb0437f4abb8052 0x59c3704abd885e 0x2b061138774957f))) (q (q (w 0x137a561c1610dc1 0x57c3704ac588e2 0x2b262ef820c958f 0x2b2e07a80f90b39) (w 0x2b3610a82190b2d 0xb5a1abc35709d1 0x8640c64acf8566 0x3439b4ad1842a)) (q (w 0x9454d4ad3801e 0x2b4e0048ad29537 0x2b561e583c50a5d 0x2b5256bc0c70dc1) (w 0xf141d94ad988e2 0x2b76131857895b7 0x298a56fc03d0669 0x2bc2104ae1867e))))) (q (q (q (q (w 0xb0c2bc4ae3884a 0x22ee06388ba95cb 0xf6a516ca2d1261 0x1022454c41f1152) (w 0xbac2054ae78796 0x163c35a4407880e 0x25c0e2895c8817 0x7f42bd4ae98126)) (q (w 0xc841774aeb83f6 0x2bbe0fd851895db 0x4e2070c00b01c1 0xbba578c0ed088a) (w 0x2bd643b8af38606 0x27e2480c9010a45 0x8fc46b49f98cc2 0x2bde11f852491af))) (q (q (w 0x188257cc3d70a45 0x1a2c16c4afb8ba2 0xadc2c089088d17 0x222644482da9213) (w 0x14dc297826504a5 0x221e2c0888695fb 0x124c24d81c10365 0x2c0630782da95ff)) (q (w 0x27c11f89c508d9 0x12340eb81d5002a 0x82c107827504e2 0x181c40a85f10cb6) (w 0x27160d3858105b6 0x1f422fec5fd0535 0xb62581c49d0a36 0x27120b1c2b702c6)))) (q (q (q (w 0x1972582c21d02ce 0xb343a1465d822a 0x2c2619f8424960f 0x49a585c1d70f9e) (w 0x1f4c11f82970562 0x2c3641f83af014e 0x1f3c24d846709a5 0x10a4192833f06ee)) (q (w 0x181c0b18709161a 0x178440a886f1232 0xb2c3c08b0b041a 0x224365887f043a) (w 0x1d0c2c08063010a 0x1f340ce8363107e 0x10a6583876d034e 0xc241a085d90e95))) (q (q (w 0x10a40a4837f06fa 0x69c3e6883f0e86 0x2332214cb070eda 0x10a432e887f8112) (w 0x20fc3a181a70f9a 0x2c0a214cb070eda 0x82c2458213043e 0xa6c2ff887b0cc2)) (q (w 0xcfc17887cf03ae 0x39c214898506fe 0x1e040848709056e 0x22446687cd022e) (w 0x19763a1883f0cba 0x11c417889c50f99 0x1f4c19f84df0702 0x7340eb823f0f9e)))))) (q (q (q (q (q (w 0x20542fd820b0532 0x1e542c082d90c0e 0x18c4e747958e92 0x20542f8820f04ea) (w 0xf2413680b8938b 0x49c2bc89cf814e 0xac415b87090846 0x197441f858105aa)) (q (w 0x49c4e28606824f 0x10a4583876d0e86 0x25741bf41278cba 0x146c04280990396) (w 0x87c10e87d10d96 0x1e043a181270426 0x49e44187430596 0x72e26f8a6f09b1))) (q (q (w 0x1262214c66f09a1 0x2434293465d8642 0x49c21e88f4921b 0x257610e888691eb) (w 0x22063a180891101 0x2716093843b0dd1 0x14a40eb81d513cd 0x2054356823f041a)) (q (w 0xebc0d286070f72 0x233c46a82db0726 0x22740b4821d0846 0x1d043c886c70ed2) (w 0x26c08982cd0596 0x49c21d883f0b02 0x1d0c47a808500c6 0x5a647a8881138a)))) (q (q (q (w 0x1ecc0cf82f10919 0x11c40c6838108ce 0x1ed42cd833f09be 0x7340eb81cf03aa) (w 0x181c2fd865b0536 0xb5c3dc8235047a 0x59415b890711b6 0x1da444e87050026)) (q (w 0x1d043c887b110be 0x39c08481151106 0x16040a482cd0596 0x49c21d883f0e86) (w 0x5a42c9488182d2 0x45421248cf9106 0x233c42f48db8682 0x20fc3a1888311b6))) (q (q (w 0x49e44081270876 0x522094c0570251 0x5a409381130bb2 0x2382093c83f0e86) (w 0x15aa0b4c1a90342 0x13722ecc25504ca 0x23ac293488189c2 0x23d62f4820a919f)) (q (w 0x82a483c23f04e1 0x160416b49c58bbe 0x23824f3c1270296 0x9c2171c2e308f2) (w 0xa5a470c6070be2 0x9c24d4a6f8406 0xddc0e54027804a 0x2c0e46382ee86ef))))) (q (q (q (q (w 0x4aa287c8810a1d 0x154211857d139e 0x1344047810909c2 0xadc48c85b10e0a) (w 0x16ac2f085e70562 0xcfc3da81d7041a 0x1560a58581064a 0x1ed2047c1090849)) (q (w 0x7340eb88c90a1e 0xadc0b185ab0c16 0x227402a808f0e0a 0x49c0a587430b02) (w 0x88421d883f1106 0x140704055871e 0x1d0c165805481c3 0x1ed447c837c80ab))) (q (q (w 0x160415b85ab03ae 0x87c44181270296 0x58c165877c82c7 0x1b1c04281710e0a) (w 0x220c093874300aa 0xb2c3a140558876 0x1ed447c898482c7 0x181c2fd829b03ae)) (q (w 0x1c1442f82b705b2 0x39c08481150226 0x20fc441814b0b02 0x10ec10f8163113a) (w 0x1092287c743024e 0x217a2bec83f11f2 0x1ecc4668af50756 0x1ba43638423160a)))) (q (q (q (w 0x1d0415b870502e2 0xb343b482f10f22 0x8d427282e28b63 0x67c171c0390146) (w 0xa5c26884d3002e 0x17ec336820b0536 0x16c416c8607102a 0xd041bf82cd0ed2)) (q (w 0x52c2c08425064a 0x75c3a0883f1106 0x18c287857d0f6a 0x87c0b1889d00aa) (w 0x1563a181270876 0x49c0a585811065 0x143e48e84d082c7 0x75c0b186070cda))) (q (q (w 0x23c192833f0f9e 0x220c3a182b70e12 0x58e1588055107e 0x1f3c2be80e70f29) (w 0x82c10781d700c6 0x181c40a883f1106 0x52c02a821f05b2 0x16c62c08163024e)) (q (w 0xa6c26982e309a1 0x17ec336820d052e 0x6940cf81d7102a 0x16c419287cf0c0e) (w 0x504212857d05b2 0x52c3a185810eda 0x87c3a4883f024e 0x1d0c166816300aa))))))) (q (q (q (q (q (q (w 0x154165889c80ab 0x10ec3e840558e86 0x1f3202ac0550f6e 0x52c42b4163834e) (w 0x29c4d742e3847e 0x108c2bd891b09f2 0xadc38281710af2 0x29e3dc82e30562)) (q (w 0x153427c80b9135d 0x108c2bd8a35078e 0xadc38281710af2 0x2a7c42f42e38562) (w 0x14dc4a183af05de 0xa5c269823308ce 0x279c30385fb0cda 0x15f43da81d7014e))) (q (q (w 0x109419283370682 0x22741668769028a 0x15444181410596 0x16043a18127107e) (w 0x1ed40eb80a705c6 0x10942be83370682 0x220c02a85810ed2 0x504165889d059a)) (q (w 0x29e41f8743024e 0x108a171c94305dd 0xb8c54f874b075e 0x10ec2128341066e) (w 0x49c0a08145014e 0x16c6441883f0e86 0xb6427082130a31 0x17ec339860709a2)))) (q (q (q (w 0x52c2c082970bfe 0x75c02a8425064a 0x49c0a0857d0f9e 0x16c43e9823f107e) (w 0x10ec3b682cb113a 0x1563a182cd014e 0x25722bec9e10845 0x5c437686cb0196)) (q (w 0x8fc02a82b70e12 0x10ec3b685b10fa6 0xb34165889d014e 0x156093814b0e86) (w 0x22b2053c4b10929 0x146428a8213105a 0x16040658888824f 0x1b2449d821d0877))) (q (q (w 0x21ac02a814b02ea 0x59c21d45b18882 0x17fe23180548877 0xc0c32e45b18b62) (w 0x12c4286893c8e87 0x1723cac581093a 0x151449884770672 0x17624a856b0ade)) (q (w 0x5d40b980e50f2a 0x1f1a3cac05510d6 0xf7c1c985210a66 0x14e424e849905e2) (w 0x16041f9855d0abe 0x1721efc2330882 0x1f243ca84e10d4a 0x5cc072844107be))))) (q (q (q (q (w 0x18c4065888702ea 0x2324304880b0c0e 0x160449d82db0c16 0x8740a5886b00aa) (w 0x237c2ff81750d92 0x1542d8819d034e 0x1daa02ec44110d6 0x21ac02e83df859a)) (q (w 0x8fc484405d8882 0x1a9622f80548b63 0x147c23b83391129 0x83c0ce84951262) (w 0x160416d8607102a 0x5d4364821d0296 0x17fc43580550882 0x174352856701ca))) (q (q (w 0x32c164876a8f2b 0x7640eb802f10f2 0x1e543e384710f86 0x1e4c3a287bf092a) (w 0x16e449d81730e0e 0xd342b383e50c12 0x67410686a51262 0xb6c3038815041e)) (q (w 0x87402e814b0b02 0x17fc22081750d92 0xf7a3cac86b00aa 0x83c3ca88df034e) (w 0x87416d8607102a 0x52c2c081750d92 0x110402a85ff10d6 0xbc06583de8f2b)))) (q (q (q (w 0x1d143df879500ca 0x24ec0b987070f26 0x87416d86090b72 0x52c2c081750d92) (w 0xd342ff83e510d6 0x110402a86a51262 0xbc1668288805f 0xc32017c86b00ba)) (q (w 0x24c422f405d863a 0xa2618d830c80cb 0xfcc16d880d11f9 0x1514126430d8b02) (w 0xd3625d8514849b 0xaa426d84f30e31 0x15b44a3885104c2 0x14c414f857887bf))) (q (q (w 0x2bb42b545b98a8a 0x2c41ef85b910a2 0xf7e2a285310a5e 0x1c6427982bf0aed) (w 0x15b44a3885104c2 0x16e456a83de8b73 0x14c429780b1149a 0xd6c26f43df8a8a)) (q (w 0x87c41745b989b6 0x1e435e47938b1a 0x19c362479580d6 0x2312417c7950e42) (w 0x58c3b6483f80f2 0x1c84075870282c7 0xbdc1ba48798ef6 0x142a440c7a70fc6)))))) (q (q (q (q (q (w 0x24842c1450b8b16 0x3400486549107 0x34004873a8cab 0x343244887801e) (w 0xc2a44ac00f0012 0x11c424d489d9432 0x23e6238849491bf 0x23f63e483ff0dd5)) (q (w 0x24263c0842f0e01 0xdba490c4eb0a2d 0x15142bb493b865a 0x250e2348770927b) (w 0xc9e1978327073d 0x26aa197c8e105a9 0x23862b5856d0642 0x6e24aec3ff0db5))) (q (q (w 0x2b5422f49ab85ee 0x273e24f850c935f 0x6f444a49e1843e 0x279e28a851b09f2) (w 0x27de27589f71209 0x2bba576c4b10a2d 0x13e42bd4aef89f2 0x146028811c960b)) (q (w 0x2c1e2a882bd0aed 0x2a4a4c1c58f1305 0x5ac36d4b0b897a 0x2c3e25e8a94961b) (w 0xf0c12e835502b9 0x38c22e845903de 0x16dc32582d705b6 0x32c0b588170c0e)))) (q (q (q (w 0xbbc39186db061e 0x1ca438f871709ee 0x163c226805507ca 0x1492071c5150e36) (w 0xb24071415d9496 0x2c3c2a784bd036a 0x97655a893081c7 0x15ba071c0e30e4e)) (q (w 0x12f407183c39526 0x572071ca3f112a 0x1c6c395823f117a 0x11dc0df8285092a) (w 0x14e425e8a490ade 0x38c38e85450e62 0x251c22680550b1e 0x57422f872682bb))) (q (q (w 0x1544133857882bb 0x292e27585768b6f 0x16de2a885b70ad9 0x24c20aec15d112a) (w 0x163c4ec4a938eaa 0xac416186fb02be 0x1c9c02a86db0af2 0x12f444a85611526)) (q (w 0x24642674a9382ba 0x22f42c781d70d5e 0x138439580550e4e 0x14544f384951262) (w 0x2a542a28477156a 0x225438e88590e5a 0x38e549815d01c6 0x15442bc82670ad5))))) (q (q (q (q (w 0x1072071ca9301c6 0x444211415d865a 0x1896312848693cf 0x131a549caf9090d) (w 0x7262b381c90642 0x17ec10680390535 0x133a263c1d7102a 0x58436d456783ae)) (q (w 0xc6c40941618df6 0x2c0e54a958642 0x78444a81ad04a6 0x11c429785370a92) (w 0xce42788a0695f3 0xc0c56c82ef161f 0x15244cb88949623 0x266444a4b1388e2))) (q (q (w 0x2c4c29883df0492 0x2a02588c4711622 0x77c50386490672 0xc0c1848b1103f2) (w 0xbbc1d686489503 0x2a0426f85b90686 0x2a06181830908e2 0x2be444a84b90929)) (q (w 0x16e419c8a0709ea 0x14bc2a3854905de 0xc0c18484711502 0x1bec158812a89eb) (w 0x25fc43780f3052e 0x13ac39785850d5e 0x78402780450e3a 0xd0c50384df039a)))) (q (q (q (w 0xeb4392886b0c92 0x264c11983a90792 0x2c3c177897b08e2 0xc2418184f50e66) (w 0x14c0f141e188e2 0x13d60fb857a8793 0xbba4bdc4d70792 0xaa44bd4a818d6e)) (q (w 0xc2c00383b292f7 0x2c3e177833b15f3 0xc1c4d883af0c91 0x14dc4c98b0f05d2) (w 0x11c426b805312f6 0xd14324497b83c2 0x83a511ca23075e 0x1e5410f837510ca))) (q (q (w 0xc944798047012a 0xd1c5428648961f 0x1cbc44a81bd161e 0x14dc13284eb09e6) (w 0x22140ce8a230a5e 0xbac183831f1432 0x136c0f0872105e2 0x288e238897b0b72)) (q (w 0x11c44bd85b91502 0xd1c002830a9503 0x25ec2dc8a231502 0x2362185c1e108e2) (w 0x1b6c1f983db0c62 0x1cbc29785850726 0x12744c884eb0a96 0x1c942218723133a))))))))) (q (q (q (q (q (q (q (q (w 0x78439082f108e2 0x18c61858a070e66 0xc2c50386b71321 0x252318c63108e2) (w 0x844105882f0426 0xe2428d872e8d6f 0x25435e879506e6 0x2254506802c8f2b)) (q (w 0x179c3148795037a 0xbc447980450d6e 0x73450381f90e42 0xc7c18e830b09be) (w 0x28640ce81e1110a 0x109a022c4710c62 0xc7e1d78537015a 0xe4c36d83f3111d))) (q (q (w 0x1c6c0e582510a6e 0x1cbc44a8585035a 0x281c0fc84eb0a9a 0x1d4429c847109be) (w 0x22140228649063e 0xbac1838a190e46 0x11c4399830b0c62 0x214c452404583c2)) (q (w 0x9244cc889509e6 0x11c42a283df0a62 0x2252022c04503c3 0x140ef8aff141a) (w 0x204c238849b0382 0x92c0f141df808a 0x2254125c54d0a62 0x11c424d81c103f2)))) (q (q (q (w 0x9460ef80451026 0x77c23881990495 0x7dc128857a83bf 0x126c0e081df112a) (w 0x77e022881308e2 0x167c1fc86990a81 0x86c2af855b042e 0x17c4464869d0a1a)) (q (w 0x1c5c36d82710bee 0x161424d819d0e52 0x14c411982490e36 0x1cbc44a82570a9a) (w 0x78427584f30e66 0x126c0e0849d0a3e 0x136c27080451026 0xdf2022c47103be))) (q (q (w 0x163c4e141df867e 0x208435441e182d6 0xfcc371421788d2 0xfb4418421b8f1a) (w 0x1be41f787d48497 0x20943d7424b8496 0x121c1eb852884a3 0x92c12887ba860f)) (q (w 0x94602287308497 0xdf2185c0cb0db5 0xf5e174831f8696 0xfe616482cd0e39) (w 0x212435e816d0e4d 0x18c6278857a884f 0x1ade3ba83870ecd 0x1d9a3cac04700c1))))) (q (q (q (q (w 0x2b5c3b4482180f2 0x1864036859c904b 0x21262a982ee9063 0x17a429c17508c5) (w 0x11144d6405f808e 0x1c660078718911f 0x259246cc4411541 0x111442049658886)) (q (w 0x25ee2218a249083 0x102a4c8c44914f9 0x16144f0440b887e 0x26b62c78a00933b) (w 0x28122d8c15f0b61 0xba44b349e1888e 0x261e2c5898692cf 0x25ca454c4411151))) (q (q (w 0x5f40b44973888a 0x1d7623d875c82d3 0x272a45dc4491175 0x16244b149cb8b12) (w 0x14d621c853492c7 0x20ca220c4411549 0x10f44c348338b1a 0x27a622389e8930f)) (q (w 0x472500c2b70d55 0x1222502c005000e 0x19642364a2388d2 0x136c1e484d8944b) (w 0xf361e680b88793 0x29f63f0849f0fd9 0x1a6a540c2c70af1 0x2a16004800d001e)))) (q (q (q (w 0x134a44ec89d0935 0xd7c0304aa1865a 0xd7e1ce852280c3 0x62a552c3f30db5) (w 0x2b5e004800d001e 0x180a587c00f0309 0xcdc03246038ba6 0x88611086bc9623)) (q (w 0x9ca589c2f70e41 0xa1456b4b15847e 0x18a41ba4b178506 0x21f416a4b198d6a) (w 0x3400786de90fb 0x240084b1b8012 0xb5258ec00f001a 0x61a2efc20d0bbe))) (q (q (w 0x1cfa58fc00f0012 0x1cfe007800d0012 0x2c863d181a70ecd 0x2104591c0eb0e0d) (w 0x10a44224b258272 0x12c4016442983ae 0x2ca62a2856a964f 0x1ef248bc1d7122d)) (q (w 0x2c8a595c79f065a 0x3143744b2381fa 0x75c3b94b2d81ae 0x243a54b2f8ec6) (w 0x207a598c00d001e 0x3f437d4b338b0e 0x31c3be4b3581e6 0x209259bc6e30e3a)))))) (q (q (q (q (q (w 0x3143784825965a 0x83441b8840965b 0x3c00486529673 0x3c32a4b3b801a) (w 0x83443283708cab 0x2cf619284d090cb 0x160a59cc0671671 0x69c3f348f591ea)) (q (w 0x112c4594b3f8ef2 0xbdc03c83749167 0x2d0e06b82749683 0x169610f85a51339) (w 0x82a4e2c9c505a9 0x87c16c4b45839a 0x2d260aa86ec968f 0x9da5a5c15505ad))) (q (q (w 0x2d3e04e8b4d847a 0x1e7a5a8c551116d 0x16243f84b5380f2 0x5543954b558b1a) (w 0x231c5734b578de2 0x2d6e17b837296b3 0x2d7607e80670271 0x1c8a59cc1d71671)) (q (w 0x203416a4b5f80ce 0x2d8e125855e96c3 0x1c8a4bbc3fb12ed 0x5543744b65904a) (w 0x2da603181de96cf 0x2d8e24a849d16c5 0x2dae15f82bd0b31 0x23325b6c3af121d)))) (q (q (q (w 0x18c53f4b6f8106 0x2dce33984ce96e3 0x22725bac33f15c5 0x6f40164b77804e) (w 0x2de619f8984837b 0x19b414d89f109a5 0xd041be4b7b8bf6 0x3e42c84b7d80fe)) (q (w 0x2e06258856a96ff 0x2762558cab10b05 0x137221fc43f02b6 0x2e162768b838672) (w 0x2e1e442833f10d5 0x2e2629b89930765 0x1543dd824b1665 0x34c2c84b8b8f5e))) (q (q (w 0xb0c1628598971b 0x2e4625a8920971f 0x1662472c53911c9 0x150a557cb8f155e) (w 0x14e44824b93877a 0x2e5e080897e972b 0x159a5ccc5450af1 0x22b428d4b9b88ce)) (q (w 0x75c23648ad8f6e 0x5400e8211091a 0x2b342ea85b301b6 0x9d44838235047a) (w 0x12ba5cec1a704e2 0x12be244848d062a 0x17e411e8b4f0ca1 0x214c3634b4f8b06))))) (q (q (q (q (w 0xbfe1b682fe973f 0x1ee4233853915ed 0x28b413d8a4f0ad2 0x2e7a13dc7690962) (w 0x2284138436d843a 0x293e0cf82709143 0x2dfa57bc1d70f69 0x2e862cb8b7f81ea)) (q (w 0xc25c6c0cd1719 0x73c0ea81a5033e 0x220e0eb88829747 0xc42ce8a2514f1) (w 0x163c21f4a25847a 0x26b45ce82d4974b 0x183c2f485f91256 0x2e9e2c785830d62))) (q (q (w 0x1edc5d4c4eb0a31 0xb545d5c213043e 0x2e945d34bad8b1e 0x1ebc02a87410f62) (w 0x24843db4ba78ed2 0x2e9e5d3877c975f 0x75c3da84eb1149 0x36c00a8211039a)) (q (w 0x8d43db818d0b6a 0x9d410f8219042a 0x17e44d682d504e2 0x10fc5a7860f0bd2) (w 0x1df43a087b10b06 0x1ebc2c780550ed2 0x241c2fc8582887f 0x1da43be843f0f72)))) (q (q (q (w 0x10fe3d7858f00aa 0x66c5d684d30f69 0xc456680410baa 0x80c14b829b046a) (w 0x246430782d5042a 0x147c357858310de 0x1df43a087b10f22 0x6943d7858f00aa)) (q (w 0xb525a7c769033e 0x21bc30782970406 0x1ee411f86af0b06 0x1da43be843f169e) (w 0x1ecc3d7858f00aa 0x2bb43db443f974e 0x82c2708213043e 0x11c43da81d7099e))) (q (q (w 0x13dc1774b4f88ce 0x14945c98528974f 0x175434c846b1727 0xf7a5d6c5970b3e) (w 0xf042a04bb188e2 0x2e741ff88e91306 0xc42cf806d0d32 0x84410580150432)) (q (w 0x9c413a8907051e 0x17a42fc880b1256 0x163c0d385830d62 0x258a474c2b3056a) (w 0x16cc03680db07fe 0x2b3416880310f6e 0x82c00a821f0432 0x9d411e828f0422))))))) (q (q (q (q (q (q (w 0x1d043d8879104e2 0x12522d9c2b3056a 0x2396238853111ca 0xf4274821f1089) (w 0x1ed426984cf06a6 0x8cc147803111ca 0x1ec42cf867d0f22 0x260e1598741056a)) (q (w 0x1ebc2c7847116c5 0x10452f4b638f76 0x1ed40eb84d312fe 0x66c4c1861116c6) (w 0x67c0c685970baa 0x202c2d9819d034a 0x246430785e90bf2 0x147c35785830d62))) (q (q (w 0x1ecc15982b50b1e 0x1ebc21f87bb11d2 0x1d043be876900aa 0x2e5a2d9c7910f62) (w 0x2841d2859b03aa 0x23ac29285290a76 0x1342316c62d0d5e 0x1045c5883306ae)) (q (w 0x27406d859b02d6 0x11ac0eb897f16fe 0x16d42ea867d0c5a 0x6940c685970b3e) (w 0x183c2fc8907149e 0x1abc2c186111232 0x23a42d987b9047e 0x1da43a087b10f22)))) (q (q (q (w 0xad43d7858f00aa 0x1eec3be843f0566 0x2674118827081b7 0x241c3dc4231834e) (w 0x69c2c185f91732 0xac43d7858f00aa 0x143e020850e8b67 0x143c2cd80a51219)) (q (w 0x2e4c23581d712fe 0x165c2cf85d50d32 0x241c0d2819f031a 0x160c48c88eb0bf2) (w 0x2e643dc823f0d5e 0x1d043d887910b66 0xac43d7858f00aa 0x36c2ab82b3056a))) (q (q (w 0x36e3b4877d087e 0x84c24e849f175d 0x5400e820f0916 0x122e2728566887f) (w 0x138424e850d0f6d 0x11c4452849511fe 0x11ac29e852489cb 0xc2287c657031a)) (q (w 0x1b42cd45b3802a 0x2c412945b580e6 0x18b62a5857884a7 0x196c512843f04e9) (w 0x7540e788150be2 0x2eac16a89c50c0e 0x1d043d887910f6a 0x1c8a21fc1a70b12))))) (q (q (q (q (w 0x1d043c885b510a6 0x181c4c482d691d3 0x23a44778815121b 0x271410e8ad10d8e) (w 0x8d411e843f03ae 0x69c2c487410f62 0x22845d58af6887f 0x8fc21f48a1865e)) (q (w 0x10fe0d385891142 0x874474c9c70d8d 0x181c4c482da9307 0x260c1058815144b) (w 0x1c140d38589051e 0x1eda52fc43f056e 0x15ec27084eb0462 0x8745cf87228463))) (q (q (w 0xa74477820b026a 0x160c11887b503ae 0x17cc2fc887b10de 0xac452f82710bee) (w 0x8c62c481a7087e 0x9d43db84ab0b65 0x17c440588ff0ab6 0x7340ea81cf0a72)) (q (w 0x271429886070c12 0x2eac23882d510fa 0x16243a087b10f22 0xa7611f87b90466) (w 0x8743638853059d 0xa743da81d7138a 0x1eec11887b30b12 0xa763be876901b6)))) (q (q (q (w 0x16245d58b6111c9 0x105c1b58332887f 0x66c2b384d309ce 0x166c2ce86570c46) (w 0x131c40b829b0062 0x177c30385fb0cda 0xdae11e823f05aa 0x1c142d480f10535)) (q (w 0x12d42b38aaf0cee 0x146428d84e109f2 0x1edc01885d50336 0x84c10f8215159a) (w 0x2e8c21f87b506d6 0xa740ce81a5033e 0x8cc11f82350f72 0x16243a087b10f22))) (q (q (w 0x36c3dd82310f66 0x1ee214ec77d0ed2 0x73c2cd850f09ca 0xa5c04e81cd03aa) (w 0x1ab446482730532 0x181c30585f10bf6 0x1e443da8bab05aa 0x8c43d987410f62)) (q (w 0x22840cf81a5033a 0x17ec48644178b12 0xa7420b81d7052e 0x1da406d87bb0b12) (w 0x2a5422f429d8efa 0x8c43d984f105de 0x15e42a5857b0f76 0x1ee414e82b101b6)))))) (q (q (q (q (q (w 0x105e3be8769047e 0xf9421fc14b08c1 0x202c303855d05b6 0x260c10585e3102a) (w 0x298423044c78b12 0x202c2ae83e51306 0x159c33b86710c1e 0x67c2cb85d50336)) (q (w 0x14e420b87b5098e 0xa3c2bd857909c2 0x16243a087b1047e 0xac43b487bb0462) (w 0xadc38282b3056a 0x8c606d877d053a 0x2d9220bc5f11449 0x105c139846302e6))) (q (q (w 0x260c3b487bb0b12 0xa7415b87050462 0x2e62118c0db0efa 0x2ec43da429d8562) (w 0x67c3d9836b082f 0x1e444e281a7034a 0xdae3b487410f62 0x1234253861f05fd)) (q (w 0x1ecc018859d0912 0x21f413a8b4f0192 0xdac0ea81cf1746 0x8cc11e88a308ce) (w 0x1da43a087b10f22 0x19b432d85f1102a 0x32616a8607102e 0x69c0eb84170f65)))) (q (q (q (w 0x3241978297047b 0xb5430385fb0ed2 0xbfe48284728193 0x49a1b5c545169e) (w 0x1ecc4d0893109ee 0x228c1b581a71746 0x1d043d887910466 0x9c2093c7b70a8a)) (q (w 0x19b40938297047a 0x181c40a85f10bf6 0x3242c6898905a6 0x1da43be829d0dd2) (w 0x8c406d82cf06da 0x14fc20a83a48193 0x18bc23585250a52 0x166c2ce8bad0cae))) (q (q (w 0x2740eb81d5039e 0x205c58a8913052e 0x67c2f885fb0d5a 0xcbc30381a7034a) (w 0x1c12093c23f05aa 0x1ed211ec2b7125e 0x69c0eb87b304f6 0x17ec3568907052e)) (q (w 0x262416986070be2 0x1e44093858d0f6e 0xdb42ab87410f62 0x1ee411e8769047e) (w 0x36c3be82cf0192 0x20dc10640c98462 0x1c8c16680c881b7 0x8c6238889c824f))))) (q (q (q (q (w 0x8f619f8a170395 0x9ee14182850b31 0xcbe0fa81fd09b9 0x146428d84fb145d) (w 0xdb60eb829686d7 0xe9611582290b31 0x258a20ac059012d 0x1a7430387bb0496)) (q (w 0x1543d7858f102e 0x129e32389f2882f 0x15b2263c2b10afd 0x28e42a884c30642) (w 0x13960fb8b048987 0x156c2af83bf0a81 0x139e4fd84e8877f 0x105c3db821f136d))) (q (q (w 0x1ebc2c78055102e 0xd4c27444178f76 0x24642b384d309f7 0x16ce25a851a8a7f) (w 0x1aaa2efc4b30a35 0x13ac4d145f7843e 0xac458281e28caf 0x23fc26c86ab00a6)) (q (w 0x13ac2c7865708ea 0x196e1098ba88caf 0x68427346578cae 0x159c269820b06a6) (w 0x1abc354891910f6 0xacc5cc87b908d2 0x1ec435582b1056a 0x1df40eb85010e82)))) (q (q (q (w 0x228c11988568343 0x19f427446ad8efa 0x159c269859f06a6 0x220c48c8239106f) (w 0x1ab43dc84690d5e 0x75c28087410f62 0x68410a82190efa 0x11a429f86ae8d5b)) (q (w 0x167c5cc867d0f72 0x85435682b10566 0x11cc0eb81a10432 0x1ec43d986570f6a) (w 0x14042c7877d0e82 0x14fe25888588343 0x16cc2cc46578342 0x1aac1098aed09f2))) (q (q (w 0x1d0606484b11472 0x166442bc4f91369 0xac45cc84771332 0x12c451c86570e82) (w 0x1ebc2c780550342 0x87c4e141a18192 0x105c0d087b70caf 0x6863d7858f00aa)) (q (w 0x11a4357891909a5 0x1ebc46e81a0882f 0x167c33584ae8343 0x2276166886a90fb) (w 0x23a2450c0791081 0x19c42248dd96ba 0x118c0bb86c71306 0x17ec14d80eb0e0a)))))))) (q (q (q (q (q (q (q (w 0xb6a472c1d7102a 0x16d456848e98b12 0x24361278a5091df 0x26de3dd85890ec1) (w 0x118c0bb874d0e09 0x26dc474821d0d8e 0x6843be87bb0b12 0x1e6c5458064936f)) (q (w 0x1c8c420806300f2 0x16f4064877d059a 0xa6c15b8704938b 0xb3439180fd11ba) (w 0x17ec2de80c903ae 0x1eb44e287b50efa 0x17b246ec1a1136e 0x2554278827b1262))) (q (q (w 0x1924e2c5451346 0x27ee06489c5134a 0x2882472c29d11c9 0x15ec2a784e1167a) (w 0x26645c74a178af2 0x3ac23487050f66 0x285c158829b16f6 0x75c47287b908ee)) (q (w 0xb3439189fb0f6a 0x1df42fd866d11ba 0x237606489b70342 0xb64158863100c9) (w 0x13ac1b08a2c93f7 0x27ec2c687b708be 0x1eca1b0c1a11756 0x87c3db86ad0e82)))) (q (q (q (w 0x192356c7b505b2 0x1204456474189ee 0x1ab4109821f08e6 0x2374303836105b2) (w 0x260c16d4361936e 0x6841b082b70e0a 0xd8646e86070efa 0x1d042ba8ab908bd)) (q (w 0xd842c687b70d5b 0x24521b0c1a1136e 0x227406448ad865a 0x71c2cc48dd86c2) (w 0x9ac28c851515d6 0x1552135c57b0aea 0x29cc41384d90a56 0x15564428575170e))) (q (q (w 0x75c42281350535 0xac439185550f6a 0x20542fd82cd0af6 0x1edc10f82d90c0e) (w 0x23742bd82b104d6 0xd842c080c90efa 0x155655389dc826b 0x183c4c1c80b12c5)) (q (w 0x13424dbc6770ce2 0x19b442289fb96e2 0x75c4748607102a 0x157c15889b291d3) (w 0x146c5ac849d0af2 0x117c1f288e90426 0x3243be82cd110a 0x13843dd83610b02))))) (q (q (q (q (w 0x4d427587b50342 0x25145338af29367 0x117c47487b509e2 0x16043be85a50f66) (w 0x4d427087bb06c2 0x1edc10f81a111ba 0xb3444241359366 0xd8406481350b4b)) (q (w 0x9ae3a0826a826b 0x268c3a0ca6900c9 0x26ce4b3806491d3 0x24c4571891b0ad9) (w 0x271419f882704f6 0x9ee47484f309e2 0xa7614e88e50b41 0x11dc2d0ca3113d9))) (q (q (w 0x9ec3da829d14d2 0x9ac3db821f1366 0x23741668723110a 0x1df41b08581026a) (w 0x49a09ac1a10192 0x2112093c13516ce 0x83209ac1d70bfa 0x166c56841a180d6)) (q (w 0x2b4c25e877484d7 0xb7417083e284f7 0xaee30182ba853b 0xbdc300436184b2) (w 0x12f4115851a8bfb 0x2086410871a8c07 0x4ea185c8250615 0x2376063882780f2)))) (q (q (q (w 0x1d42472c00d163d 0x13c45c148e98a8a 0x190c1e8841a9237 0x271653584d89367) (w 0x224a50bc3510669 0x1cc4184893834e 0x2bc41d183b9069e 0xc5c415841b083a)) (q (w 0x20742c1894d114e 0xc5e076842f0d5e 0x20c6114822b0e31 0x253435a89b30b8d) (w 0x18e420883dc9367 0x289635a894d0b8e 0x1f124c7c21f131d 0x19e2516c71101da))) (q (q (w 0x10c430c4a2f8b22 0x163c3d74a518866 0x106405285908f5f 0x1dc0388367083a) (w 0x26ce07e89b294bf 0x156623f847b0ab1 0x15ba530c2930419 0x35c3b54a738962)) (q (w 0x8a420a47ad8f5a 0x229c1a7841c882b 0xd3e21686af103a 0x47e0028007023d) (w 0x2ce2557c0fd0ec5 0x20643f64ab9843a 0x1f6c3cb826a9033 0xb1449e426b843e)))))) (q (q (q (q (q (w 0xb7c4594ad389e6 0x162432b42df85ba 0x2c7e11585b295ef 0x2ce611584bf0a35) (w 0x157a2fbc58d0bed 0x123259ec58f07da 0xb0c4434b4f85ee 0x3c33f4b59858a)) (q (w 0x1c0a5b0c00d0012 0xe742944b6382ca 0x5945004b71847e 0x4042cd4a018b1e) (w 0xe141cf4b7b81fe 0x13c44e24b838706 0xe5c30949c585de 0x16741a786189717))) (q (q (w 0x1b403981310266 0x2e5e251855e971f 0x25924d3c1d7134d 0xcc420f4965885e) (w 0x7d4472433181f6 0x259438041f5838e 0x69c51149658f0e 0x1cb45ae86d0973b)) (q (w 0x21a45784b9f8f0e 0x8843974869885e 0x2bc638c8b888443 0x2e8e3c481d70fd1) (w 0x2eae3bd80790e39 0x1bd25cfcb9f0f85 0x56c5864baf82d6 0xfbc0638a24961b)))) (q (q (q (w 0x3c56b8af0944b 0x34004874695e3 0x31c37c4747801e 0x55c0a886d89767) (w 0xbdc3f1416182c2 0x1b9c1ff87aa976b 0x1e2445087c4976f 0x2aa61418aa89773)) (q (w 0x2eee37388791295 0x228a5dec33f0395 0x2b543a84bbf8e32 0x2b5426084048ea3) (w 0xf22260cb290bda 0x222c4024bc189d6 0xe1c40f4bc391b2 0x1b2407e86c2978b))) (q (q (w 0x2f1e09d813700ce 0x2c3e0068009161d 0x1e45d580fd0f39 0x23825e4c13b026e) (w 0x24243bf48e18a8a 0x2f2e1c386e69213 0x2f3638080ed0efd 0x23d25e7c5b50bdd)) (q (w 0x61c26f4bd182d2 0x213e427820c830f 0x2f4e37a83ef0f6d 0x2f5637183ef0ef9) (w 0x2f5e36b806b0f55 0xc2a030c20100c1 0xb045ac420184de 0x2d662238b5a8617))))) (q (q (q (q (w 0xcc249dc4431275 0x111c5a04331888a 0x10f621e89769683 0x23724bbc585139d) (w 0x11f427348dd888e 0xc60c0803089cf 0x21a2225c44b107d 0x110c58c483f8872)) (q (w 0x273e2218a5e90d3 0x10f218bc439062d 0x110c0ae44398b0e 0x10f62a589bc82bb) (w 0x263a221c44516b9 0x162414544458b1a 0x270e2c489c2931f 0x20fa1b5c22906d5))) (q (q (w 0xb14582483f82a2 0x5460a8831694bf 0x21220fcc1f911c9 0x1caa18bc5791452) (w 0x86c3be4b139626 0x1cbc0a687108437 0x2c664fe8460829b 0x1bca14ec29d0f21)) (q (w 0x1e025adc7b507e6 0x1bd25aec77d07da 0x188c199414d829a 0x2f6607582988c47) (w 0x17ac2ed80010355 0x159a000c1810b9e 0x6dc000847908fa 0xa6c10881ef04b2)))) (q (q (q (w 0x21ec0eb8845134e 0x16fc2e1886f1232 0x211c396400181fa 0x39c2118b228bd7) (w 0x2eee5dd8720908f 0x1bd25aecb5d0f19 0x87c1054bdb818e 0x2f760b586e28417)) (q (w 0x2a1a5efc2cd1619 0x2f7c32b407f80fe 0x2f8e1f6812697c3 0x27c15a826b17a1) (w 0x2e8c4d3829b04b2 0x1f6c3cb87570fd2 0x1e2407e85830b52 0x1cc369807f04d7))) (q (q (w 0x210c03fc4430f4e 0x1e243e28bb912f2 0x110e35a85a7006e 0x1e4108848506e9) (w 0x1fa45d187a709a6 0xd1619283450682 0xadc50082051561 0x1092242c7110272)) (q (w 0xb343978443068a 0x1abc31485e91232 0x1f8c16486b50b06 0x2ee403f434597c2) (w 0xb3439785c70272 0x39c01b87890f8a 0x1fe3f186b50b4e 0x45408784850e5d))))))) (q (q (q (q (q (q (w 0x1e2435a85a700fe 0xb245f0834501ce 0x2e3c5f18b9680ff 0x132419a888f0856) (w 0x1cc036834f04d6 0x2ee44bc884301fa 0x1d5c3e282cd0e5e 0x26c3c487db0f2e)) (q (w 0x190c2d388170d3a 0x2e8c20b410f8d6a 0xbc43d389450fd2 0x49c3f783db1682) (w 0x108c1928393075e 0x1ad431c8629084a 0x43c166872f1006 0x20d2087c67f089a))) (q (q (w 0x185a135c113020a 0x164431583910946 0x19c03c807300da 0xd54135872f0272) (w 0x1ad4599894d0b4e 0x39c04d87970eae 0x1fc33f810f17c6 0x1fe5f087e30592)) (q (w 0x1fc0ad82cd0e5d 0x56c390407f97c2 0x9ae0ad8648821f 0xcd603f86570fe1) (w 0x1cca1a2c2b30489 0x1fc19a815b059a 0xcd63b0828a80ff 0xe460c081830a51)))) (q (q (q (w 0x1ac2025c0530095 0x1fc40b86071306 0x110e3ac82ee80ff 0x12e1a1804b09b9) (w 0x121634e860712c5 0x1fe1648be300fd 0x128e5e084e511fd 0xde4174835b0989)) (q (w 0x7dc5e044e59376 0x99456e462b91fe 0x1d8613382c68caf 0x2b605680af0a6d) (w 0x2be0b6816b0d71 0xbba03fcbdf00fd 0xe845c54843878a 0x280611c81689307))) (q (q (w 0x2b761be87590695 0x1d065cc874100a9 0x28143a081230bfd 0x15144aa8a808e83) (w 0x169416687409503 0x2d0623080548e83 0x47a3a0c2c90e81 0x1d063a082c9059a)) (q (w 0x2e2e39684490f69 0x10925c7c3371261 0x1a92588c0551622 0x22144b38b979262) (w 0x27b25dcc2cd00aa 0x12c45848bc190ee 0x6c41848499096e 0xb3444287411772))))) (q (q (q (q (w 0xc3436d4741913a 0x1a0a186c4490296 0x1a0e58c83e509c2 0x183c40583e512c5) (w 0x19dc338845f0296 0x2ee654f82ee9633 0x118a5e8c30d0bfd 0x200402a872b061a)) (q (w 0x2334224872f043e 0xb3409388850e82 0x118c58c84d097bf 0xc9446684c509c2) (w 0x1545ef8985153e 0x75c3a08801110a 0x11241fc82cd1716 0xc944c24b19824e))) (q (q (w 0x1cac013846709a6 0x258a5e8c44917a2 0x117c23183e50296 0x202c3038bd10e5e) (w 0x17842f188151232 0x20c35e821d0bd6 0x2e2c0eb8b1900c6 0x1d04400888500aa)) (q (w 0x49c22483f9059a 0xb24166888516f2 0x1d0619b89848bc3 0x4aa4b1c1550dcd) (w 0xcbc0f14b198222 0x227226ec51909ba 0xa2422f45e18bc2 0x154212804906f6)))) (q (q (q (w 0x49c22486490682 0x2434024c5e10592 0xdee2d282cd08e6 0xb245de8ae30315) (w 0x2f461bd833f0bc2 0x2f445efc92d0849 0x22742d2837b067e 0x217c224864886f7)) (q (w 0x1ecc224872a90bf 0x1edc224872e913b 0xc343418b4097a3 0x1542c08801093e) (w 0xb240938b97043e 0x1541bd888514d2 0xc365e8889d10d6 0x15e21bdc34117bd))) (q (q (w 0x27f40cc81ff11ee 0x1a0c57084fe8d07 0x18f247bca6913fa 0xd6c510463d8226) (w 0xb341864ae185da 0x126024886a861b 0xfe445e89b70acd 0xf9416481270892)) (q (w 0x154231814b08be 0x24344fe84e11716 0x24c4548880108e6 0x1544b3889d08be) (w 0xb34024886b061a 0x45608a833c8093 0x1a1a024c0490b49 0x1bec26980e7056e)))))) (q (q (q (q (q (w 0xebc51a84670846 0x1145c581d7121a 0x21ac57183250092 0xdec42f88f7008b) (w 0x1784093844907f2 0x117c43588850592 0x2b8c42f430d80aa 0xc34498833706f6)) (q (w 0x21ac2f0805508be 0x26dc268430d910a 0x2e2c0eb89fd09c2 0xfe41928b87008a) (w 0x49c42f844915c6 0xb242f0880106f6 0x221422f83e510d6 0x15418684630296))) (q (q (w 0x2441bd808a808b 0x24c41ad851b06fa 0x118c02289b50962 0x221443585e108be) (w 0x11602a830d0092 0x112024c087150d 0x7440c64045859a 0x21e3c787a505ce)) (q (w 0xc363be84490e39 0x11438d84490ed1 0x22145c38a62867b 0xb0c15e8a0487f3) (w 0x12cc25a8009062e 0x23341848025092e 0x22f429c88d68b4b 0x112410085790e62)))) (q (q (q (w 0x2814064830d0246 0x2ee22f0c33d008a 0x5e42bc80830796 0x22742f089e70546) (w 0x118c34184770b4a 0x29a449883f911ee 0xfe6211888500aa 0x15e443782b11225)) (q (w 0xf3c13985390be6 0x11241008731047e 0x217c48780c9061a 0x11421180e707f2) (w 0x24c41bd8801067a 0xc36442805514d2 0xf3e1bf80910ffd 0x1024003831b118e))) (q (q (w 0x118c18683c5076a 0x2214534893111ee 0xc3602a845f00aa 0xfe636384490d79) (w 0x272a186c30d10d5 0x2db416744498296 0x1d0c1bf802510be 0xdec02284090636)) (q (w 0x9ca012c30d110a 0x19dc06485f90402 0x14cc26682330556 0x9456a83cb08ce) (w 0x1142118421064a 0x217a2d2c33d061a 0x22141bd8ae3130a 0xea427085a48bc3))))) (q (q (q (q (w 0xf9418680250892 0x200402a846308be 0x18c46a83f88893 0xc6c463837f0122) (w 0x22742398ad505de 0xc342f083370892 0x117c5c5833d110a 0x112602a84630296)) (q (w 0x108c29b80ad14a9 0x2dc1fc40ad808a 0x2b41d7885f0106 0x94031889d08e6) (w 0xd045e8833d06fe 0xbbc18d89bd0a9a 0xf942f08337087a 0xc3422488851002))) (q (q (w 0x2d92012c05508be 0x2e3c2f040ad8402 0x154012888508be 0x945c385e0804b) (w 0x7c0d9402590d6 0x12cc24c83231186 0x2de11b8270803f 0x6ce17683a912ad)) (q (w 0x8060af81670d75 0xc3636981670de9 0x11401782cb0191 0x141a5402f804a) (w 0xf144df802e8647 0x15401284630812 0x21fc0c5433d8d4a 0x111c38143f988e6)))) (q (q (q (w 0x126459044498e0a 0x1d9c373843b033a 0xb2c0648447043a 0x1a8c35283210636) (w 0x94022805502ea 0x111c3d4443b867a 0x10ec23145a58f72 0x5140ef443b80aa)) (q (w 0xc6c0a2837e83bf 0x9421d833d08be 0x1d9a19ec5ff00aa 0x10ee0228769088e) (w 0x178637384470dd1 0x15b44a389370a61 0x143424e8b288be7 0x182c54088c904ce))) (q (w 0x109416b8227022e 0x13dc1ad82b110ea 0x394351893109c2 0x160422f89a31732) (w 0x940ba81730296 0x72c33d00aa 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(15,8892371093802672767158),(18,1294431),(19,127008760782983),(22,1044962122311057576),(23,1785951),(24,2028404386284037923462673126735878),(34,1499231),(36,129206509101195),(37,129758144356491),(40,7490215850328657715346),(42,1835103),(46,128108541304966),(47,111611974123661),(48,130302598029450),(50,16711950540),(63,614087779472288341232139903070),(67,318538525087338821254070603741081563889698),(71,120410080534685),(83,1121528813870399654),(86,100066161778711),(87,9664471073),(90,92918531571846),(91,1396179110094872614),(100,12483739734),(109,157783140155406),(112,12215050379),(113,1121528809910419486),(114,133604488519775),(135,927828391167115297),(138,120410281861259),(143,981886983952621703),(147,1523798),(148,6936696433977169420427),(154,3947873480190300733454),(166,1080950782457413665),(168,2596433185703174020308356240236573),(174,12765628834750780792858),(176,86871888371745),(177,1035951071812124711),(180,255045873673483131460744527882),(189,80273610948643),(194,91819019944070),(195,8670987639219748421766),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,132506990739505),(200,95117554827398),(201,99515601338502),(205,194621209362531),(208,1360130521396756497),(213,10847144912192706764806),(217,1094503367010066638),(220,7302553858654636807934968194465862),(222,8560329705972183736487),(228,131957033476281),(229,1058470170803519626),(238,10994736881380184383498),(239,1058466322848161951),(240,53332622573593),(241,102266125508746),(242,128654404575370),(246,901329760518984575619112189995),(250,128105185681579),(252,130304208887976),(256,85771570913305),(261,166033839439910),(267,38689869460746878073749542),(269,136351924822074),(272,1080950781651591198),(279,16107577488),(280,8966176092742692946054),(286,1058470171944542394),(290,11289920813158069854226),(291,2312442300355490579888528234397714),(293,16644833369),(294,1121529913046163639),(296,1058472916629209118),(297,950361788171845811),(298,1089973376486105234),(302,136905372737753),(309,5829828728713110102049),(317,75264229273503114548084790),(324,126458401448070),(325,175930450640913),(334,188022797131798),(338,103915862712458),(339,1094498968963555515),(349,247606446115881701997610811420),(367,2914887322415409610766),(369,1094495119666118810),(371,14942313105852063088706),(383,134156593709283),(384,12027736546106405347334),(387,34760454700612563551961138),(389,103915124400186),(390,131951059927073),(395,9150675064174335721653),(399,8634058125027981770890),(401,1053962173263995015),(403,2028466291749516073564784185065478),(407,129206173704365),(408,12765628834200420605963),(409,12175256455500821782538),(410,70375052673041),(414,2031711),(418,92487031332919954129707026),(422,136905372827849),(423,38689205319406831163146266),(427,1639371844329545772),(431,13651113095330339184727),(432,247606446115877198397983440924),(437,1121528812594897041),(438,1414189110893436978),(443,71032730763035317487394954),(445,14698537099),(456,203417369329699),(463,2028466291749516060052333485178886),(466,1085466478122246230),(467,12470512453668838203410),(479,113652751997893262736949300),(481,1121528813937426601),(484,1062978719843827884),(486,134702255218834),(487,7637843856559558606982),(489,1360145915297710094),(491,8634058125027780444298),(495,1121529913650462902),(504,122408203798455938494070850),(508,8634098657421608239242),(515,16644833497),(517,28723388447),(522,8892109854235006476430),(523,38689869460746878073782314),(531,123155906691105),(532,3984978645767281836046),(538,247616118703174372530829410332),(540,12987052816778052313120),(541,13825204278),(542,1094506666551582924),(543,15101263905),(544,12618090910408166268998),(545,1117025214175805640),(546,1657386792527863887),(548,113260167421980),(549,576504185160458262),(562,1085496717913694368),(565,194620672491619),(566,194621209395299),(567,10551929453568162258970),(569,15705358563),(570,16242229475),(571,16242262243),(578,1855615545748684832),(581,13355951674954057474093),(593,132506923581626),(595,75264524664632913973436616),(598,13282160193960348811304),(599,891425031574052344718489354278),(608,9187573047676655567017),(609,75264487744095128357609640),(610,1117025214578606280),(611,16376496189),(622,8892393622246237094026),(626,74962293200719308108980422),(627,33853944681719847509622818),(628,1639371844329504812),(634,15839109291),(637,1639371844329496620),(644,38690090848694061817856032),(645,13577312604388730871887),(647,549957784193497929607120731413282958934050),(648,1657395039200673872),(654,15839469781),(666,11693295535792812055505823179131254668426733699104),(671,136905372819687),(672,1675403390463148084),(673,1675405039931916340),(682,596757829582484926244163518667),(684,1693423836756484184),(691,1630362445917470779),(702,120410818969754),(705,28992077918),(712,14351864145614343323654),(713,113809588076679),(714,14499438098204019736582),(715,14315123789751604543522),(716,98967590600790),(717,14942159955973048975366),(718,15089733908562725388294),(719,15089887040847405711394),(720,75264487762135368276238540),(721,1896072624640409638),(722,133054732320863),(723,3514655),(724,3547451),(725,4722636725238385344526),(726,3186959),(728,34760122461037210118594582),(729,132506654736553),(730,14942159955973921456143),(731,16711876789),(732,129207784546474),(734,3383583),(738,14315123807345938333762),(739,4722789838828884672534),(742,3318049),(743,14499591230488700059682),(744,14647165183078376472610),(745,14794739135668052885538),(746,3187043),(747,3187015),(748,75264561540079722029277330),(751,132506654941360),(752,13825204248),(754,20335034462),(756,3547439),(757,91282533294887394091450382),(758,136905506881720),(760,3383607),(761,9187577560622266253494),(762,247724370334760974),(763,62128715694112),(764,3547447),(765,3383611),(766,13208332681419566997559),(768,1612345298024710199),(769,136905372278929),(770,80273610948709),(775,3547457),(776,576512433041326102),(777,2028448957264014187361744988487686),(778,14647165200672710262850),(779,576527279736995928),(780,15052993570294320398402),(781,3285347),(785,15052948530999511834634),(786,1508763056686776390),(787,3481935),(788,3514703),(789,1085496717980704954),(790,16309199036),(792,15772262588),(794,3449175),(796,3514711),(798,120410818732179),(799,2842911),(800,3039579),(801,3514715),(803,1085496717980950733),(804,711649014735487006),(806,299615645461932319830211559449),(807,3514721),(808,4722789854223926706202),(809,1035908187906162790),(810,1089970077414260850),(811,1482931),(813,16175161393),(814,1040450824424702118),(815,16309387477),(816,3481959),(819,2271889873848535090615370251567138),(822,3383659),(823,2973999),(825,3481963),(831,1080944184179867760),(833,136355683967149),(834,1998909),(836,1630433364417462346),(837,38687840102695747849551898),(838,35063092006408789468790858),(845,1116972981198831736),(847,316941969755170267668999782422),(848,3579060201952221806617),(851,13892149319),(852,28455207006),(853,576512433376854048),(854,16712081633),(855,27918336094),(856,28186771550),(857,16174678121),(858,28723642462),(859,8855364996965891448886),(879,80273610948632),(908,98968060395688),(923,819735405792378934),(925,837749804301860922),(927,927840490828922958),(928,120410416455815),(929,1040450824827379878),(931,981883686357368922),(933,1008886590141939808),(934,1441222253462421533),(936,1099011914909565145),(938,16376537293),(940,1117025214175748296),(942,2454431560583041301546289728946210),(944,851282596570955932),(969,508966138500431886),(970,918845935957803149),(982,981884780364947479),(983,15033442390),(1018,100949475365906288218857546),(1019,196819561537603),(1020,196819561537571),(1021,2629919),(1022,11843233051280771596310),(1025,1117024664016519257),(1026,10551947470165694996502),(1027,708176663915671796788658708502),(1028,38689094431744367366684686),(1029,3449209),(1030,3088705),(1031,4722911482203211169824),(1032,8264979067335235330075),(1033,1094503917638443206),(1034,3383599),(1035,27717009502),(1036,1117021362931564587),(1037,576527280542302296),(1038,4722803383716721328160),(1039,4722803383716452892704),(1040,927841589400092687),(1041,981897982156300423),(1042,12214067223),(1043,10551960991959693385750),(1044,9150666051479267909830),(1045,3547423),(1046,1360143716006101034),(1047,113260302041103),(1048,1085466478256726161),(1049,21475762208),(1050,8855419025868775497821),(1051,492747478663925329136632426847865212829730),(1052,1080949679992578107),(1053,981834202628743191),(1054,13892116495),(1055,38689205305889981880049678),(1056,10551947470165694996494),(1057,119311173255368),(1058,1360145915297792014),(1059,945841687614447643),(1060,134703866249397),(1061,226507985649696),(1062,1094477525801844870),(1063,28411527837543640338743310),(1064,837771247731761298),(1065,15100797073),(1066,2629947),(1067,136905372786861),(1068,16175161576),(1069,136905506832562),(1070,1121530463808848073),(1072,123155906568222),(1073,15033442328),(1074,28412708595820634847920142),(1075,3449143),(1076,4722776353871411855374),(1078,2892123),(1080,123157785616442),(1081,123159933100122),(1083,120410416455834),(1084,7600896314770914394139),(1085,3481903),(1086,487304290122605574901487157182466651111458),(1087,127007485845639),(1088,6774919088359350094984720541106190),(1089,4722848419710847377458),(1091,837768498281513018),(1092,4722614207239980056598),(1093,2810143),(1094,232759326963731751916523438102),(1095,12765561280205473407007),(1096,2547999),(1097,4722830405312002261006),(1098,810742502202261534),(1099,188569465700366),(1100,1116992769656299574),(1101,1117015865104736310),(1103,136905372786893),(1104,10551947481162623221791),(1105,136905506963634),(1106,1094504467595583658),(1107,3416411),(1108,27506309415048039130251290),(1109,136350046101534),(1110,13355929156955451023419),(1111,16644055126),(1112,136905507012824),(1113,23879015370781403396653070),(1114,16174915760),(1115,16644833409),(1116,8892371088853662244999),(1117,26599578080260235488075790),(1119,8634085096041432768608),(1120,8265123215508995563547),(1121,16174620839),(1122,4722789838828884639758),(1123,132505715417264),(1125,15772237997),(1126,127007485706375),(1127,1878064824006098994),(1128,3449203),(1129,101716705247376),(1132,12618090910408166268950),(1133,120410416078987),(1134,10551929466762301792281),(1135,1094503917571063974),(1136,9187573055373639614631),(1137,264949393987766173110248816646),(1138,98967590625448),(1139,13872528070710057959509),(1140,1121529913046417620),(1141,3416435),(1142,120410617634975),(1143,247607957051781775102520213519),(1144,1058466322848465038),(1145,129207784038539),(1146,576512432571498534),(1148,1094503917638443174),(1149,4722911480553876996184),(1150,1117012560865607769),(1151,132506923581610),(1152,1666461612217483346),(1153,576527279065858080),(1154,16376537323),(1155,1396179110363324454),(1156,8265123232005697019962),(1157,1666395091361349714),(1158,1094498968963309715),(1159,120410617634963),(1160,1933493),(1161,11585073225236054728730),(1162,1630362445917274171),(1163,3984978645767349035034),(1164,3416427),(1165,129206509478058),(1166,1540205),(1167,892989),(1168,132506923630768),(1169,132506990731465),(1170,16711852220),(1171,16107307057),(1172,127007486189710),(1173,3449191),(1174,13892804747),(1175,15100797085),(1176,136904298930380),(1177,13872528070710125060121),(1178,136904768684149),(1180,1914089222441615402),(1181,12322906976431257542726),(1182,136905507045564),(1183,119310837670022),(1184,129207314784410),(1185,8486321992267675230262),(1186,129207314800838),(1187,136905573990569),(1188,819734300642762767),(1189,10551929440923711389721),(1190,4722803383716721393696),(1191,4722789871818260496410),(1192,2028466290842674116885172300431366),(1193,1099011915513651410),(1194,1999021),(1195,1053962723422486732),(1196,28411786127989469291421710),(1197,7505387856700126030729720984199195),(1198,711635268088307742),(1199,136905372786864),(1200,16174096433),(1201,113254932422687),(1202,7018293135022669957784852675117087),(1203,126458535731405),(1204,932353985725317264),(1205,1008859098927849495),(1206,129207784661197),(1207,129207784562893),(1208,113812742332561),(1209,284753715345052483775252078606),(1210,1085494518957400233),(1211,13577348635934797389872),(1212,38689094625413994817773590),(1213,103367400792108542938767439),(1214,1396163716932059167),(1215,4722789853673566847002),(1216,4722789869067065245721),(1217,19109680895795185690677187267669344262),(1218,13893189767),(1219,508960090381549647),(1220,1843233),(1221,126457730384072),(1222,1121523865061089449),(1223,175929980878865),(1224,10551929453568162258958),(1225,133605831123122),(1226,289712427268365160154757873716),(1227,1121523315976634537),(1228,1121523315976364201),(1229,1121529913046130869),(1230,1657391190910009447),(1231,1040455772629557383),(1232,1121530463808970968),(1233,16712098028),(1234,133056679338189),(1235,11585037213481465954335),(1236,129208052998349),(1237,59822521210098784730603259450071048264),(1238,175928370495513),(1239,133605831221461),(1240,8707921672962785788108),(1241,2596388618048186549767325564010527),(1242,136905372827879),(1244,13577380161132188794897),(1245,1053962173465329862),(1246,134156526633164),(1248,1657395039200706640),(1249,66526762106912),(1250,1058470171474780360),(1251,15100780689),(1252,123616539322239865447612450),(1253,1085497260689260576),(1254,12507189738243388162054),(1255,7890714018136336801458602056630287),(1256,1878060425422848074),(1257,13758980284),(1258,132506654974096),(1259,14698102867),(1260,70375052902432),(1261,1035941727373426827),(1262,70730646931628245026169032),(1263,8634112174271026004168),(1264,103375480398456633684475911),(1265,16376094877),(1266,8892389113699881304268),(1268,284758853980834210783664201807),(1269,2068998919981883390543564107759622),(1270,1121528264315732168),(1271,14698496027),(1272,14697455643),(1273,136905037021384),(1274,14697521227),(1275,16175161525),(1276,15680817959912600256582),(1277,13356375013869389955087),(1278,136355684122841),(1279,136355683967085),(1280,19109741775205299105091097890216099850),(1281,132506990485703),(1283,1094504467595583690),(1284,1044962120432017577),(1285,133605830860978),(1286,133605830877365),(1287,1085497817022742734),(1288,12322848430735546228806),(1289,127558852821063),(1290,1630361895557636173),(1291,262471398731836522570574807046),(1292,127008761258150),(1293,15839223963),(1294,132506923507913),(1295,133605830910133),(1296,133055605539018),(1297,13208386729564038815782),(1298,316941969976580766386052390937),(1299,14698102859),(1300,136355684163789),(1301,8929278094398979686604),(1302,8855419025868774957083),(1303,13466420430076284846086),(1304,1121523315976560841),(1305,1044962122311344334),(1306,133605360902291),(1307,1121528813870399704),(1308,136904768413877),(1309,15772115117),(1310,16376094901),(1311,16711639221),(1312,129207314784443),(1313,4722888963654916227154),(1314,15772000413),(1315,1121528814205862057),(1316,1121528814138753193),(1317,134156593750204),(1318,16376488141),(1319,170427993702441),(1320,123314123386407213708361757),(1321,16376103021),(1323,130306826453197),(1324,123159866613960),(1325,1121529914053001416),(1326,9187573055922657452232),(1327,16174653597),(1328,11142108172536653242382),(1330,126458401513674),(1331,1058466323519676623),(1332,133055605498061),(1333,1058462474557808840),(1334,1044962121035997319),(1335,11584825526706189508647),(1336,112443752355270242096283730),(1337,1121528813870317752),(1338,6937391252185562137352696987500616),(1339,129207784562827),(1340,13208413748962376736809),(1341,11437508310083813433366),(1342,9150639029324163661929),(1343,13892698187),(1344,1121529910361751708),(1345,127006881923177),(1346,1116991675178483832),(1348,1121529913046376658),(1349,129206509478030),(1350,129206509478086),(1351,129756936372424),(1352,132506923507916),(1353,35063091988392191936053318),(1354,1094503917571219657),(1355,1044962120431968425),(1356,6863017555619065610390),(1357,100067437764751),(1358,1121530463137489065),(1359,113812943519879),(1360,13355924648408021327914),(1361,5903674262249538740366),(1362,711635267551420446),(1363,1085487371528036553),(1364,136903694672053),(1365,16711647413),(1366,1121523865128444088),(1367,6863008500583537827867),(1368,4722789854223926640666),(1369,238047958712342),(1370,136905372672205),(1371,8634062634125302005960),(1372,3948013091777675517969),(1373,116009685147786),(1374,57128644878783260614418486),(1375,100059182276625),(1376,1080963969751326737),(1377,819708462119526429),(1378,1094503917571096746),(1379,100059182276637),(1380,176474837827598),(1381,123615100291544634567647238),(1382,1747451634491203618),(1383,1441222253462593568),(1384,1819509228529131554),(1385,1121529913650028701),(1386,133605831155925),(1387,124806650757288),(1388,1094503917571219669),(1389,119861331779730),(1390,5030634339535196750059664454041738),(1391,262466865186225991416331493382),(1392,133056813555917),(1393,14698496147),(1394,16376045725),(1395,136355885293768),(1396,896304296508899468),(1397,1450157),(1398,1121528814205984944),(1399,16174784685),(1400,1094494568299462824),(1401,1040448076048335047),(1402,8523382166934332694682),(1403,66528037552160),(1404,8043735295270669844679),(1405,12212194965348715659298),(1406,8966135548799832473746),(1407,1040455772025569414),(1408,238052857741344),(1409,1085486821436653744),(1410,16174776493),(1411,136905036882101),(1412,129207314800794),(1413,136905372410025),(1414,10603995169),(1415,98967590600871),(1416,1121516717631291487),(1417,8486430102296889712670),(1418,1396179110363324438),(1419,1121521114201645228),(1420,8080520683829603762316),(1421,98967590600728),(1422,1053941280395296874),(1423,132506654679185),(1424,1035941176207327271),(1425,981870484633411611),(1426,708167594684214036332414230542),(1427,9187564043226314096808),(1428,136905507012792),(1429,8265123242997524987979),(1430,1035883993079472151),(1431,1053944579600334891),(1432,1008905284121591904),(1433,4464548966684519170080),(1434,711654509138894875),(1435,102265185058839),(1436,132504641413265),(1437,1035926881885814886),(1438,1693419987324903511),(1439,1117019163639873575),(1441,1396163716931960863),(1442,166037731803174),(1443,1441222257086529568),(1444,123151745032223),(1445,1441222253529522201),(1446,11437247068317056942099),(1447,13208332681419566997542),(1448,134705208270977),(1449,1008919572671356943),(1450,16644964481),(1451,126454441230369),(1452,12322888959833724805134),(1453,128650981490777),(1454,1117015865373171770),(1455,86867190095887),(1456,1080962878159519856),(1457,927827291655487521),(1459,5771632671),(1460,129207314800655),(1461,103916399558742),(1462,133605361148051),(1463,127007485730951),(1464,111829881506892948957519927),(1465,1914089222441812010),(1466,129207314800787),(1467,1040455772562309263),(1468,129207314800775),(1469,122407096840672632358789126),(1470,120410415964299),(1471,117570471193471488694116358),(1472,1121530463808970936),(1473,16617317566374386972368890591663177734),(1474,1085496716705767594),(1476,1094498968896159890),(1478,117570471175457090184601610),(1479,9187491979034602627275),(1480,1085496718316142761),(1481,112443752355270242096021554),(1482,16175161461),(1484,16712097980),(1485,1630427866926506043),(1486,13208386729564038815799),(1487,5801348568476083368658189708673056),(1488,16616688732437931716369072554770653190),(1489,1080992565912535083),(1490,6510051359),(1491,132507057684680),(1492,16175161520),(1493,927843788423381007),(1494,503637843795665278203456558679590902759458),(1495,131948912320545),(1496,1121529913650503862),(1497,1116958684124274711),(1498,8855473044873370263623),(1499,1117005963795832910),(1501,708163969013848120573620240416),(1502,8670987648569691291786),(1503,9187573047673702678696),(1504,75264487762128769931346074),(1505,284753715345052498618726211606),(1506,38689795628729638756933664),(1507,708167595791243879977809338390),(1508,5801308950768048777618012655312918),(1509,927803652155514904),(1510,8043618171433854951451),(1511,11326598117526849339407),(1513,131948912320601),(1514,102261091672122),(1515,1117005966950203407),(1516,11584825526706189361181),(1517,1080925489058799639),(1518,102261091418145),(1521,102262702350425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe454082631145 0x2e3c5888ae3022e 0x2e6401781df11b6 0x5cc19e80e508be) (w 0x28ca072c055004a 0x16c43bd41df8962 0x11406484470196 0x17842d282cb0876)) (q (w 0x15401281730892 0x2e3c510402581ca 0xcf422f8401004a 0x118c01780e500aa) (w 0xb2c3c4402580aa 0x11618488f0805f 0x156371815f0e01 0x1e7a072c02513b1))) (q (q (w 0x55c37a410f821e 0x10ee0aa86d8867b 0x2532223c16b0de5 0x3143fe4449804a) (w 0x1f3a2c0c0251696 0x15244d045a5888e 0x1bb40b386ca8b63 0x18fc0ae40af815e)) (q (w 0x69c2f2821082bb 0x56c5a445e1804a 0x8ac11487468bcb 0x182e25e898c8bff) (w 0x56431fc1550d71 0x1a8e5d787d08d0f 0x1f1221dc14f0875 0x1c9a352c79d070e)))) (q (q (q (w 0x1eaa382c7bd1142 0x16243e447478b12 0x1e3e01288168efb 0x584384814f0e4d) (w 0x2c345a4872682c3 0x1ffe10f82d48ffb 0x1aaa336c66d0acd 0x57c37d46ab804a)) (q (w 0x4e221dc43b0db6 0x221a0aec02502ba 0x1e02400c2290456 0x314413481797ba) (w 0x943ba872f0dea 0x217e06286f4904f 0x1dd2435c2131689 0xaea437c7e3034e))) (q (q (w 0x944e1487584be 0x22765b1879e910b 0x22f63ea815b0e65 0x15ea464c025129d) (w 0x2b5c5df48d589d6 0x236e25e851491af 0x4ea09bc025026d 0x941ed413b804a)) (q (w 0x1176012845c87b7 0x4e222cc02508b1 0x9409e4139804a 0x1076012841c827b) (w 0x106220dc0250835 0x9422d4419804a 0x115e012845688b7 0xf8a1f0c02507c1))))) (q (q (q (q (w 0x941ee43e3804a 0x107e012841e87bb 0xdca1b8c02506e1 0x941b74373804a) (w 0xdd6012837486df 0x2022462c0251189 0x943264809804a 0x184601286108c9b)) (q (w 0x206a478c0251301 0x942c1481b804a 0x1ac601286b08b07 0x1ad2357c0250d5d) (w 0x9435446b5804a 0x23de012897e8d53 0x28422e3c0250b8d 0x9453a4937804a))) (q (q (w 0x22060128880929b 0x85a40fc025103d 0x945214217804a 0x78601281e0929f) (w 0x219240ec0251039 0x945924865804a 0x1946012865092ff 0x220a4c0c0251665)) (q (w 0x9420b4883804a 0x23d601288f4882f 0x224a4c6c0251365 0x941a74893804a) (w 0x26ce0128ab0869f 0x2bda4dbc0251449 0x944ac49bf804a 0x17de01285f692b3)))) (q (q (q (w 0x2e7a47dc02511f5 0x9442749c3804a 0x27660128bc6909f 0x2f2230bc0250c2d) (w 0x9414e49e7804a 0x1fe012807e853b 0x2f1219ac0250669 0x942844a05804a)) (q (w 0x2236012888c8a13 0x240a4bcc02512f1 0x31c4464025804a 0x240e31c83e0911b) (w 0x2b641280ad0e35 0x5e2508cb8f14c9 0x9e44284a258596 0x69c44b83e09487))) (q (q (w 0x217452d48978196 0x18941ba485d8a8a 0xcbc28c462585ee 0x2d7c363432f89de) (w 0x15e02b812489df 0x4961fb83fd0c31 0x4e2134c269050d 0x1e41b942878ff6)) (q (w 0xe0c216845a87ef 0x1b1e075813887fb 0x4ea52ac0bf0b39 0x2c06f40db81b6) (w 0x5ac37b4a63800a 0xeec052861294eb 0x184e27c86548777 0x2682540c4bb0a35)))))) (q (q (q (q (q (w 0xacc16a4a878a9e 0x73c0ea859b031a 0x83c106819f034a 0x115a558c60f0bd2) (w 0x161c1f686b50c9e 0x2c46415858295ef 0x1f4c0aa88530e61 0x1bdc0b386d514ea)) (q (w 0x2c960eb88f694eb 0x29d4012c5890049 0x2cce1f284010fe6 0x163c37b816b01c9) (w 0x15e41588b330fa6 0x21436a4b338796 0x281440f87a9071e 0x29d41bf89b70e62))) (q (q (w 0xbba5a0c7c70b16 0x125451881bf155a 0x2ccc17741bf8972 0x2ab418d8378955b) (w 0x13c46581e2968b 0x13e48d89411482 0x2ab448dc31b1289 0xc6c5a0404f809e)) (q (w 0x1f4c29f87ef07ca 0x10343dc86f71262 0x1164436841c9483 0x1e2c389842f01e6) (w 0x6fc32a8a3f0586 0x14742bc84f309aa 0xc9452082ef0796 0x1fbc2c583e5168a)))) (q (q (q (w 0x24c43e98a750a7e 0x13e19f804e837f 0x1fbc2bd82b10bed 0x1f1c0df84f10a7e) (w 0x1092027ca75009e 0x229c20f4117822e 0x14a4320841e837f 0x18cc45384188c83)) (q (w 0x23261ce88c890db 0x107a520c6390881 0x38c3994aad873a 0x28be51784e89683) (w 0xdf404a804700c1 0x2562c78b3080c3 0x15b425e8b5115d6 0x22da5a2c45f0ade))) (q (q (w 0x2d4404a4b4988be 0x12ec5a5c4f90ad2 0x16343e84b5f869a 0x2d9622f8b638b1e) (w 0x2525c3c4f90ae9 0x2c1e5838577057e 0x1fca5c5c5890f19 0x153c2b44b978b12)) (q (w 0x2ebe2c787cc973f 0x5e25dcc58d0fdd 0x26d44d44bbf828a 0x1f3a5e2c34d05de) (w 0x12ec4ef4bc78b1e 0x14644af851b09ee 0x99c04a49df9752 0x158c2bb4bc995de))))) (q (q (q (q (w 0x15a2289c9df0a26 0x2d2c28a456396a2 0x2d245858bc90a26 0x163c3e9451388be) (w 0x2f462c7876c9697 0x15ec4888aef0129 0x277c2898b4497bb 0x252289cb651692)) (q (w 0x15b44aa826708be 0x2d162a78579128e 0xbbc25d83c316bd 0x117c42e8a21066e) (w 0x4ea5a2cb65168a 0x109c4308b5f815a 0x2d245a2851296cb 0x2d542018b628a27))) (q (q (w 0xc6c5df837e968b 0x1fb25dfc51308c6 0xb0458c4bdf8b12 0x1c05c84291716) (w 0x84c116808b032e 0x16245424b1980c6 0x24bc58c8bde97c3 0xdfc4638403177e)) (q (w 0xc6c4a284e105d6 0x13e402f8341064a 0x144c5a283210a2a 0xb244158b648683) (w 0x133443886770596 0x28c45d784690852 0x84c5cc84771696 0xc8428a84e1118e)))) (q (q (q (w 0xc945a2837f00c6 0x22dc18d8945178e 0x2f2258cc5130682 0x15ac5b2c8b71616) (w 0xd0445b8b190ae6 0x144c5a283210a2a 0xc6c5a28379154e 0x245c43843418a26)) (q (w 0x138419282a30ae7 0x39c2bc82b10a3a 0x2f1c1e583c50846 0xcdc17785130802) (w 0x5e2151c33f0682 0x118c1bf8123027e 0xf2c2bc82a3116e 0xcdc17783c50846))) (q (q (w 0x5e209fc3410a26 0x22dc23181230282 0x15ca0a0c3cb0af2 0x218a151cbc711da) (w 0xa8c2138861111a 0xbc40a084010f5e 0x108c15880e7027e 0x14741e2857909c2)) (q (w 0x144c1f282ef0796 0xcfc19b83250682 0xb1c32b8530827f 0x5e408b811507f2) (w 0x2e64526812309fa 0xbbc23189a30a8a 0x10042128ae31442 0xd042898b5516c6))))))) (q (q (q (q (q (q (w 0x29741da4115827e 0x144c2108ae3078a 0x45608a813f0682 0x64405a819317c1) (w 0x26141bd8ae30247 0x1be208ac13f022a 0x514399413f8b12 0x18c1f286f91176)) (q (w 0x16243dd85890296 0xdf41bc82f10a26 0x2e020a0c8b708c6 0x13dc17783cb11a6) (w 0x262c4ef89b510ae 0x144c1a08141022a 0xa8e44583dc8283 0x18c45d81450e5d))) (q (q (w 0x52c1bc837d05e2 0x118c2c687b70dea 0x144c1f2814116c6 0x30400e8a2e8283) (w 0x10641ac81d103b2 0x133426988d90882 0x1a4433986390c86 0x2d8a060c39d0d1e)) (q (w 0x2a441778b550802 0x5041a085130672 0x5143ac89dc828b 0x50408a834116aa) (w 0xfe412e851287f3 0x1d5c060890089fb 0x11a41ce87e90f2e 0x1f8c37a87e91772)))) (q (q (q (w 0x268c27e87b70f8a 0xf940a2893106b6 0x16340a08325022a 0xd2a060c3f90a26) (w 0x3040a289db14b2 0x50408a83410a26 0x2e045b285788183 0x26d427b82ef0796)) (q (w 0xd0428988b716c6 0x162438a43f98182 0x3cc07e88ab02e6 0x15ce1608a2489fb) (w 0x13f445446918af2 0x1a440938b8b073a 0x2e2c27e89169177 0x197c2708bdf1203))) (q (q (w 0x22ec5cb85790562 0x118c026837f05e2 0x4543be82ed0696 0xf940a08325028a) (w 0x144c1e583f90802 0x2e5c2998579053e 0xdfc23182f11176 0x5141a5877d009a)) (q (w 0xbb41e583c50802 0xc9408a851307ca 0x144a026c3f90282 0x13602683410812) (w 0x1c421a0c58d0f11 0x3cc45448bb8b1a 0x16343e2498b873a 0x28962c6872e93bb))))) (q (q (q (q (w 0x22a445d80fd125e 0x49c1a0839d1316 0x158424982f10ae6 0x15d42bd84771772) (w 0x227c1ad89dd1346 0x13423181451262 0x50419280c107f2 0x13628983e5022a)) (q (w 0x2772060c58d0de9 0x45607380ed10ee 0x2ee20a0c58d0f6d 0x18c4ee89a312e6) (w 0xde41bf833706b6 0x4540a0888d05e2 0x227c45d8a250182 0x52c22f83e51262))) (q (q (w 0x134231817702ea 0xba41768408828b 0x144e4918a8e87f3 0xc6c2b9c09106fd) (w 0x245a454c2ef0bbe 0x262e2708421064a 0x26ec178888d027d 0x49c5c588471316)) (q (w 0xf142bc82b1057a 0x13e45f088a90796 0xfe45488bdf0a26 0x5145aa88ab163e) (w 0x5d40a5845f07ca 0x4fe026846302ee 0x2f7c28e898b1715 0x39c1e585790562)))) (q (q (q (w 0x29944ed834b0846 0xbac1768a91027e 0x5165aa845f078a 0x20c019822b00c1) (w 0x243c15e812317c2 0x15e427c834b028a 0xf1428e89db1522 0x5dc17582ed0796)) (q (w 0x117c5aa8a65009a 0x231a019c13f08c6 0xcc204831b0ae6 0x134231845f16aa) (w 0x268c1ce8bb88067 0x29944b3835b13ba 0x252c2e0863507ba 0x5dc45d81150296))) (q (q (w 0x31c201840105de 0x1340ba8a250182 0xcc12e83e50282 0xce22f8463027e) (w 0x138421180e7122d 0x28e404280ac80c3 0x1014178832106fe 0xe4c1e283db07ba)) (q (w 0x1842aa411587ca 0x13343388635022a 0x13843d78a65064a 0xac451f887109ee) (w 0x11cc4518b4b08d2 0x2ebc2758bc70cae 0x2d442bc8b651702 0x180c5ee84f9012a)))))) (q (q (q (q (q (w 0xcc45b804d16c6 0x2d442bc8b650ada 0x180c5ee84f9012a 0x13401988b716c6) (w 0xd2c0f188fe8067 0xa241918a64809b 0x163c3cf40619376 0x27e431b41158066)) (q (w 0xbdc4f4897b09c2 0x90c320412388d2 0x19e4274413f8746 0x76c0e98a2e828b) (w 0xc8e2c787ca83a7 0x1eba07fc0ff027d 0x4545b183e50246 0x2d2c2a287508247))) (q (q (w 0x22dc4398123027f 0x290c190856a8247 0x228c2978a5d0162 0x2ad455b43a38a8a) (w 0xba41758a2a87f3 0x11cc09183a307f2 0x2d8c45b8033178e 0x2a42091c28d175e)) (q (w 0x22dc09183a3956a 0x1584583412396c6 0x13ac42c840391b6 0x1452289cb63116e) (w 0x100e5b188b70806 0xf9443989e9027d 0x4fe3d78115116e 0x15560e18bc90af1)))) (q (q (q (w 0x15ce5b188b70ad6 0x15cc31bc5451455 0xfe417588c70642 0x100c27084f7027e) (w 0x21c42898bc708e6 0x22dc0198baf0246 0x1554594412396c6 0x216451984770a8a)) (q (w 0xcc09184b112be 0x2142091cb63116e 0x9840588095050a 0x4fe45b88a30a5e) (w 0x18ac14d81d7178d 0x9864388b630562 0xfe6091893117bd 0x48c01989310e8d))) (q (q (w 0x144e3568b968807 0x48c2c489310fcd 0x2e2c27e82988aab 0x133433b829f0b52) (w 0xcb42318ad508ce 0x100c01989570efa 0xac432f84e107f2 0xf2c29982330af2)) (q (w 0x48c20082ed1522 0x32c3bc4573878a 0x1a42315c5890df2 0x155425a851b0456) (w 0x13e415e89e917c2 0x2e2c4fe857909c2 0x18cc453841f09fa 0xcb423183cb07ca))))) (q (q (q (q (w 0x144c1ce83f90806 0x255c3be88af0ae6 0xcc17683c51522 0x240227ec1230802) (w 0x15e427082b10592 0xcb423183cb13fa 0x13f446c862b07f2 0x144c1f288af0806)) (q (w 0x2a444ab877d0ae6 0x48c2008033078a 0xc8451943cb85da 0x27fc4f443f985de) (w 0x15544578a2b0efa 0x2f7c019874707ca 0x13f62c487788807 0x2a44201847707f1))) (q (q (w 0x144c1e580331452 0x48c49883f98246 0x110a1fcc3f9156a 0x1ab419083cb0902) (w 0x16243f344038246 0x12d45778be08a27 0x48c35684030a26 0x100e28a857b1222)) (q (w 0x17d2289c2f7112d 0x144c2aa8499033a 0xc84019874707ca 0x13f41e582ef0636) (w 0x48c35688af0c56 0x1e442988aa8643 0x13f6019874717ae 0xc84289c213118d)))) (q (q (q (w 0x13f437c83cb05de 0xbba190c1230d5a 0x2062289c3cb0a26 0x22bc06380db0592) (w 0x36e09186ad0df2 0x144c06d82cd1155 0x118c0a584fd0642 0x48c356840309ee)) (q (w 0x7ec47240db8b12 0x22944fb84b50af6 0x110c27588591752 0x1ab41e580db143a) (w 0x1f8a06dc12307f2 0xb343ba43218b1a 0x32c512858d0797 0x36c0a080c1018e))) (q (q (w 0x28940aa882687f3 0x20ac06082cb0592 0x36c0a083dd0c76 0x75c1a0858d07ca) (w 0x36c0a0839d07f2 0x13f60aa88dc8807 0x214c49381a10da5 0x100c2c684fd144a)) (q (w 0xf7431d85e91056 0x5041f2839d07f2 0xfe609180db0182 0x52c5cc82b105a5) (w 0x249c0918b5508c6 0x2374512885301b6 0x52c33b860f1056 0x13842338463099a)))))))) (q (q (q (q (q (q (q (w 0xfe45dc89a311d2 0x2d5420080c10282 0xcb4206812301b6 0x39c158813487f3) (w 0x45c2128b990682 0x100442989271442 0x100e06d812316aa 0x18a433c89e10b21)) (q (w 0x178c2f383570c6a 0x21940f380ef01e2 0xb1c09a8429108a 0x5041f283411746) (w 0x22ec3cb87570992 0x15ec16582b101b6 0xc941ad892f1222 0x2774493806b0806))) (q (q (w 0xbbc42986d307f2 0x48c5aa8401168a 0x4da077c58d01b6 0xe4c07383dd1116) (w 0x3c61ad8a57084a 0x11a409ac4930641 0x18cc49f88eb0a46 0xe4c1da83dd000e)) (q (w 0x268c23b8bb90066 0x15d42b085390992 0x304063815501e2 0xf940a080ef144a) (w 0x100417783f913ba 0x36c5aa8123168a 0xbc417b81348643 0xc8421180e7111a)))) (q (q (q (w 0x268c2ba84770ac2 0x2894063815501e2 0x3040a083e501de 0x2d145aa840105de) (w 0xfe44ee84c90246 0x16343d340ef81b6 0x1e44b940f18066 0x183c169413582aa)) (q (w 0x32c1e542d38c76 0x249c18682d311b2 0x277409a8a2510a6 0x15ec5dc89a50562) (w 0x16343f484f11346 0xbbc060814107ca 0x48c5a28b550802 0x30606d80f101de))) (q (q (w 0x9da06dc17708c1 0x30422f40ef847e 0x49a091cb6301e3 0x5cc23041358596) (w 0x4d61ce81348283 0x151429784b105fd 0x3043568b4b1162 0x5de0608b4882e7)) (q (w 0x48c1c9813502e6 0x15ec57782c6826b 0x23b40848a0f1222 0x21cc169c0330846) (w 0x48c1c9813501e2 0xb4e1698122826b 0x30445882eb0769 0x13dc1a4800b116e))))) (q (q (q (q (w 0xbba17fc03309d6 0x30427b82ff173e 0x1d842b842ff916e 0xbbc2a781170af2) (w 0x45e04788b70182 0x18dc45b80c10ad1 0xcc17f811705d6 0x13ac27b84f9116e)) (q (w 0xbdc11f8306822f 0x11a45e887af10e2 0x2ebc1668b4b147e 0x12f42588a5d012a) (w 0x2f1c08b849d0976 0x4d409184f909d6 0x280208bc2d3116e 0x122426980a30082))) (q (q (w 0x19843398261052e 0xb74349868f0b52 0x21c4549852303ae 0xac415f846903ce) (w 0x2d2c29c8bc7012a 0x1d5432389110af6 0x27cc52e8475175e 0x127425d84bd0962)) (q (w 0x145a051c323116e 0x14520f3c57b03f6 0x4d416981170146 0x153c1d840a38246) (w 0x22dc05189a30aea 0x30409f85ec822f 0xbec5bd413f916e 0x121c3fc87f7083e)))) (q (q (q (w 0x150c49586430d2e 0x133434686710cea 0x21c409f8b4b08d2 0xedc2a78257147e) (w 0xbbc04a8baf08e6 0x127425d84bd0962 0xcb445b85570246 0x24d43464261978e)) (q (w 0x22c45a5832d08d2 0xec2169c8b70182 0x22c41698baf150e 0x13dc2758bc704c2) (w 0x30408b84e109f2 0x21cc45b81350246 0x11dc51b41178146 0x7ec2bd426189d6))) (q (q (w 0x98457681c3012a 0x268425885510ade 0x45c0b9851f0182 0x2f720fdc123116e) (w 0x48c17fc8b711b6 0x121c17b87ae860f 0x133424e86711256 0x2f1c196846905a6)) (q (w 0x2ebc18384e109d6 0x21cc08b817303f6 0x4d409188b70146 0x1e443040a381e2) (w 0x2ea2078c0a301e2 0x28e4515809515d6 0xba417584bb10ba 0x3040bb860b0066)))))) (q (q (q (q (q (w 0x13e40f341178246 0x5dc3058a39012a 0x18da09ac1230182 0x12c44da885909ee) (w 0xdd20b9c9a1150e 0x18d431383e313ea 0x264406b85c10b86 0xc9407388b283cf)) (q (w 0x129a0fdc4210846 0x39c09c42d389d6 0xc9433184251056 0x2f1c2348625090e) (w 0x29745a5847505a6 0x45c09a849d03f6 0x2ebc17b81e717a2 0x48c060803302e6))) (q (q (w 0x28c43080f102ee 0x55443140338f5e 0x28c019811790c2 0x2eba019c0c108be) (w 0x2d7a09ac0c108be 0x38c060860b01e2 0x5dc09180a3032a 0x21cc1968bc682e7)) (q (w 0x189c1ba845f10b2 0x30417b81730b86 0x48c25e803301e2 0x117c3d7417382ee) (w 0x292423b41e78182 0x7ee25e88b1132e 0x7ec0f381730269 0x4d6060812302ee)))) (q (q (q (w 0x118409a80a3022d 0x4d606081350296 0x5ce0a580c108c1 0x45a0f3ca5f0129) (w 0x274208bc0a302e6 0x2d2c27085bf08d2 0x2e642bf832d1082 0x28fc1618bc710e2)) (q (w 0x2ebc04a8b5113ee 0x5dc09184b114be 0x218408b813501e2 0x5ce01988730146) (w 0x5cc0f380c10ac5 0x5ce09a81770246 0x134c50a87f903a5 0x24ac17d80ff099a))) (q (q (w 0x57445984691232 0x2d2c2df85c105be 0xcb409f897f01fa 0x28fc5e3847310e2) (w 0x14040cc8b5113ee 0x28c430811701e2 0x12740b9803310e6 0x5dc09184b1175e)) (q (w 0x25427c82fe81ff 0x3fe09a812301fe 0x1eba09fc58f1181 0x2d2c439841f073a) (w 0x5dc06080ff1162 0x4fc09c85bf114e 0x45c078803302e6 0x2f1a09fc0a310c2))))) (q (q (q (q (w 0x4fc192832d1196 0x2562019c03310e6 0x218c5e88871047e 0xcc04a8a39147e) (w 0x30407f88b11696 0x45c09a80f102ee 0x5dc35680a310c2 0x117c08a40338246)) (q (w 0x1cfa019c0c10066 0x26842a881fb10ae 0x13dc51882ee812b 0x215c4da8ad70147) (w 0x2a1c0fd8551012a 0xb2c40040959342 0x246416d856704d6 0x234c3c786af0c0e))) (q (q (w 0x212a060c2130066 0x11a406040f18f1e 0x195422f8b3b1662 0x3c0068009163a) (w 0x138427c8b0b0aa2 0x216428a856f0ad2 0x1332060c8b10a36 0x24ac48c84870d4e)) (q (w 0x195423486b10d5e 0x1c6458e8b3b1146 0x138427c84eb15ae 0x30425e849d0066) (w 0x221c031884481ff 0xbc413d82c906fe 0x24ac2448487034e 0xcc2c186b10bd2)))) (q (q (q (w 0x228c32a8469093a 0x23fc0088ad70e32 0x3400488e51676 0x12f42808ad7001e) (w 0x3fc28c82130182 0x3e0338138801b 0x3fc0068aef0af5 0x3060f086f0801b)) (q (w 0xbba006c5b70019 0x25400640ff8c7a 0x4563c7864a801b 0x39208bc78f0c0d) (w 0x1d3438441238066 0x1cfa09ac0330f02 0x4fe3058aa9170e 0x297c38182010e99))) (q (q (w 0x5763c7860706d6 0x153c0ae82c90ef5 0x182c554873f027e 0x34373800d0066) (w 0x18441ec879a827f 0x24ac2b4849d090e 0x149429485390d62 0x1ac446887a3047e)) (q (w 0x3404a813f0ece 0x291c39f415d8066 0x283c0b9c57b057e 0xe4c2a8815d0ef6) (w 0x1ea40198539129e 0xc3c0434177801a 0x1cfc177832b036a 0x13e427b84cd099e))))))) (q (q (q (q (q (q (w 0x1e741cc817309c2 0x246439e87a102ee 0x5743bd84c90d5e 0x8dc4a7854f0aa2) (w 0x1ac446885390a4a 0x4fc3b387a90066 0x2c842444087801a 0x1e8c0438569093a)) (q (w 0x25409f86b11256 0x17ca043c033001a 0x21a0aec13f0a8a 0x11cc0ae87a908d2) (w 0x25400687a30992 0x21c48287a4810f 0x236c39f415d801a 0x5742a8857b03ee))) (q (q (w 0x21c3d284eb11fe 0x268c23a415d801a 0x21c3d284eb02ba 0x2222043c095001a) (w 0x160204ac0c502aa 0xbd4243415d82aa 0x5de06386e682e7 0x79e1f980c707b9)) (q (w 0xf8a100c1551295 0xf641ba426b8c72 0x1aba13dc629027a 0x1e409e42d3919e) (w 0x2d9c165872285bf 0x24e435442f5824e 0x15a4134856e85ff 0xc1e33986a884d3)))) (q (q (q (w 0x2b22186c20704e9 0xc3e10f883300f2 0xcc190c2f501e1 0x87c0784323843e) (w 0xdfc19b8af28657 0x299c2b6434186fa 0xbb4175854f13da 0xbd4056880886af)) (q (w 0x11721b5c4ef0e46 0x6ec3334399870e 0xede31486b48763 0x2e4410983a506d5) (w 0xdae19187b7032e 0x15ea1d2ca3b08ed 0x13ac1d28599057a 0x127440743a588ee))) (q (q (w 0xdac1d243cb8426 0x32423a82cb0066 0xdae19187b708ee 0xe9628c83cb0a29) (w 0xc8628d82130641 0xf2e24b8a9b06fd 0xfe619183210f6d 0xe9429c8b6b0aed)) (q (w 0x154c2bc43a585ea 0x100e27c8599057a 0xe92214c2cb0159 0x1eec25a80c90806) (w 0xc8c3db83f90962 0xbbc27b83a48807 0x12cc25887bb0806 0xc8c3db80c9096a))))) (q (q (q (q (w 0x24ac35843a587f2 0x100e3dc87b5173a 0x17a45d4886b11fd 0xfe424e84030b06) (w 0xe943d98769034e 0xcc19187b706d6 0xbfe19682fe86d7 0xc8c3db82bf1609)) (q (w 0x12fc19040c98192 0x16642bd84f705de 0xc8c3db854d0a96 0x15e4064803306d6) (w 0xc8615881228193 0x1aa2064c2f50192 0xfac30c432390f6 0xcc355436b87ce))) (q (q (w 0xbdc48186b4874b 0xe7e1cf83da87f3 0x100e23681a90919 0x14621080510845) (w 0x1bd2236c14f0e99 0xcc357448782aa 0x11041ce886c8927 0xc1e18384d2892f)) (q (w 0x11041f087ad0e49 0x12fe01980f0894f 0x13be3e280fd0f11 0x21a289c23f11ed) (w 0xcc47a45179522 0xf8c1dc83a68a87 0x13b45e2455387c2 0x29d44df87ee8aab)))) (q (q (q (w 0x1a5435983be8ac7 0x202c16b82b30ba6 0x84c10a82190c1e 0x1f7444285830d62) (w 0xb2c3c58a750eb6 0x1d322b1c5630066 0x28c4da4117822e 0x28ca027c04f08ee)) (q (w 0x2ccc02784b108ee 0x12c442c85630fe6 0x128a027c5630fe6 0x2ad458140a38596) (w 0x1fac0eb88f50426 0x11d43f281a70146 0xb343bb8b33009e 0x1fcc01982cb0f16))) (q (q (w 0xc4138404f8ac6 0x85410c807100ee 0x160c47a85e10bf2 0x1f743cc87eb03ae) (w 0x1f9425181a70f16 0xb343bb82cb08ea 0x1fcc02780870066 0x98428a40a38ac6)) (q (w 0x1fcc02780a30962 0x29d4078404f8ac6 0x1fbc051c21f0066 0x7dc26d404f809e) (w 0x2c243e341f78af6 0x13c39880e701fa 0x9145e7884084c3 0x23dc41580cf0566)))))) (q (q (q (q (q (w 0x75c2c189791366 0x13122b1c0fd0066 0x280c28b84a3091e 0x1fac2758a8b10b2) (w 0x1e641bf87b90ac6 0xb3c13783630eb6 0x1cc43c580a30fde 0x21022b1ca75009e)) (q (w 0x158c03185699622 0x1e2c027873114ea 0x123c42c45638066 0x2df45de894508ea) (w 0x2dfc5678acc8adb 0x231410881390036 0x1e3c30381d7108a 0xcc2c1882b0bd2))) (q (q (w 0x8a448886548adf 0x134427085190456 0x15bc031837d064a 0x1fac0eb86af1232) (w 0x1e642b187c70ada 0x1cc453a875b0fba 0x1fbc019878b009e 0x19c2b745638146)) (q (w 0xa6415985968adb 0xc43088133171a 0x15c601985830b52 0x1f743cc856d0fd5) (w 0x13c3988a750eb6 0x15b62b186d50f16 0x15ce02780670e61 0x15cc2bbcb110271)))) (q (q (q (w 0x13c3988a7504c2 0x158c36a856d0066 0xac446a42618f16 0x160c32d8b008ac7) (w 0x1fbc2b6c03314ea 0x1cc403c856e8ae7 0x1f743ad8a75009e 0x28c2b987eb0f32)) (q (w 0x28e3c582610f52 0xb62130c30306f1 0x1e41ba4287850e 0x7f41a6822e8adf) (w 0x8be45f87cc83fb 0x1ac431a89d707b9 0x16061ae87948ae7 0x1f422c4c0330d69))) (q (q (w 0x240c2c4459997a6 0x170e0b58bca8b7f 0x584213810d00ad 0x249c35540578296) (w 0x3f40008138821b 0xa0c2a48b808003 0x109e06583e082c3 0x117a2a4c9630e41)) (q (w 0x11622f1c2ef118e 0x20c54f45e787da 0x17d60aa86f28be7 0x182e2a583a90a65) (w 0x10f2312c5450a5d 0x16345a3443d85da 0xe662c583988b1b 0x279a03fc58700fd))))) (q (q (q (q (w 0x11ec1d8462b825a 0x55e0ab89b68763 0xeea319c4f70af5 0xb844c143bb85c2) (w 0x14262c785088c6f 0xb620e9c17f03a5 0x155c03f42d98066 0x16162c288fa80ff)) (q (w 0x2812261c2830985 0x161c0a8458b8b16 0x19c10e828682a3 0x12e625c8472850f) (w 0xafe15f82bd15ad 0x145231dc4830601 0x16e4276851903ea 0x1e7407e877a83eb))) (q (q (w 0x2f3409c463d8e42 0x7fc38c464192fe 0x191e4518b991346 0x268a0fac1f513c9) (w 0x1c9a0ffcb9903fe 0x1e43d3465596a6 0xcc08a46638e5e 0x199e2a68ae4822b)) (q (w 0xf6a338c75d0761 0x874364467585ee 0x13640fc84de8d1b 0xc94178849683f3) (w 0x1bc224bc37d06fe 0x2ed43d344d98196 0x1dc406b872a89bf 0xf7426c87708d1f)))) (q (q (q (w 0xe1c3c444d98cea 0x195c42185328d23 0x264c17746938a9a 0x1a4e349871915ae) (w 0xfe2319c63305dd 0x1b6c39180ad07e6 0x3b459a87008d4f 0x251a076cb230efe)) (q (w 0xadc38146ad8a8a 0x9ee2d3827a8e07 0x26ca3a3c3f30909 0x2abc3b5475183ae) (w 0x1d8635688d68ebb 0x6fa3b4c4fd0de9 0xcb4249858904f6 0xe244dc41bf80f2))) (q (q (w 0x1df6552873284f7 0x26ca3cac15f0df1 0x1b5a3d6c0f3056e 0x1b5a3d7c7d502da) (w 0x17823d9c71502e2 0x2d323dac1d500e2 0x13cc0fb47b981a2 0x13ce176855483ef)) (q (w 0x235a2aaca8105dd 0x2e642f686ad04ce 0x17b64d686f884cf 0x1bb2336c66d0c0d) (w 0xb1a0b2c6d902ca 0x28340ff8b99049a 0x1e1c2348784849b 0x1eee4a187728d5b))))))))) (q (q (q (q (q (q (q (q (w 0x20b23e3c3ed103d 0x246c17747e583ae 0xcc2c147f794ce 0x200631483748ff3) (w 0x1622404c5dd03b9 0x7fc133480f8b4e 0x185c1ea827484cf 0xbba413c5830bf2)) (q (w 0x107a421cad9152a 0xcca423c39d01fa 0x11f41a981f315f6 0x212e10e8b0083e7) (w 0x1efc3ee835f0f61 0x1cba1afc47f08f2 0x1cca3d8c6d300ce 0x72a428c6f902aa))) (q (q (w 0x2dfc100485d8672 0x2b3c1668acd0e5e 0x1e5c3ed87570f12 0x169c307821f0dea) (w 0xcc2c4858301e2 0x80437a48618026 0x252a431c72f09de 0x854432cacf1742)) (q (w 0x1f6c3ab872f0432 0x17dc35586f50f2e 0x49a435c5830c1e 0x1cba430c2c910c2) (w 0x1f6c3ab878910ca 0x29b23cbc6f50f2e 0x15942bf48658962 0x1e5c004800d09f2)))) (q (q (q (w 0x20cc1588219042a 0xa0c14280e501e2 0x16242d381270026 0xd8c01985830c1e) (w 0x18e41ee42838592 0x14cc13c83568acb 0x1d0417783a90a8e 0x9e65368865096e)) (q (w 0xc2413c894508ed 0xbb44dd4279933e 0x29b425b8309080a 0xac4086435784f2) (w 0xa0412480b90256 0x9e4164811f0066 0x118c0bc814b0802 0x1c43281c9059a))) (q (q (w 0x24c44c2835d16de 0xc240d888df06ae 0x2e6466802314da 0x2cda086c2cd0ff9) (w 0x17ac09d89c303ae 0x23340318083041a 0x20cc30385bd102a 0x237c164821f10fe)) (q (w 0x9e408683090362 0x55c43f872e823f 0x47c3e886f50f8a 0x9e416481270066) (w 0x2e605c845f10ca 0xac4340891d0a19 0x1ff410f85f70f1e 0xcc536849d059a))))) (q (q (q (q (w 0xe7406382a2823f 0x1f1439786f510c6 0xb3408f85990fde 0x9e416481270172) (w 0x2a34032411f90ca 0x267c05c8477023e 0x271c4ec40b98612 0x16242e385a701da)) (q (w 0x974006411f8066 0x274c49841c986c6 0x21ac158898508be 0x4c2c485a70392) (w 0x1c720e4c1270066 0x26240e48b37023e 0x2e3c4c2411f859a 0x47e164811f08be))) (q (q (w 0x234c14084c10bb1 0x7f44b48023045a 0xc1425d8a9f0be6 0xb2400382ef0aaa) (w 0xcfc2398967023e 0x220e4c0b9130a 0x1442b582c3097a 0x153c57783c50506)) (q (w 0xb240038925001a 0x7241b1811f021a 0x8e01185928013 0x182004c2cd0011) (w 0x2a9c20282ed0a2e 0x2e40048363001a 0x47c0868861023e 0x41c03e81488013)))) (q (q (q (w 0x2c3c56b80a680a3 0x2e60de849480fb 0x2e1419c832f03c5 0x47e25e83c2820f) (w 0x1d4a028c17100a1 0x6f60bf81831542 0x27ea0e4cacf1741 0x7f635488c50ce6)) (q (w 0x5ac124c0330655 0xf0418c867084bb 0x206c30b825f03de 0x11741aa80e501e2) (w 0x1e643ad811508b2 0x9741ff816b0066 0xa3405142798dee 0x180c30985188507))) (q (q (w 0x1e2c3f98213147e 0x9e437b81e10506 0x1ddc16480a284f3 0x9e412e87ee8147) (w 0xe1430c425d8dee 0x494224881f0856 0x9e635a864f07fa 0x782141c21901e1)) (q (w 0x97437b86d5043a 0xcbe019833484bb 0xcac3f7433582ce 0xd5e019878e8673) (w 0x29d4019856d0671 0x2b3415c80e48673 0x271c38980e90b22 0x2c0409c80bf0186)))))) (q (q (q (q (q (w 0x1b5441580790896 0x1f7402787311096 0xcc2c1875b0f32 0x1bdc12e87d314ea) (w 0x231410281fc81d3 0x7f406280a283fb 0x1fbc109851909c2 0x3a43d4832b01e2)) (q (w 0xce43f5804f0e62 0x13e01986f714ea 0x3dc2e380a1083d 0x2c12051c6b50c86) (w 0xfcc21340e995de 0x7f6207836e81e3 0x162c1c383d506e5 0x49652a812484bb))) (q (q (w 0x2a5a195c3190761 0xa4430841c7838e 0x39601985c701ca 0x1d6219cc3f30049) (w 0xfcc2df435d85d2 0x1094192895a8787 0x14a21ffc4230726 0x164430a823b0736)) (q (w 0x13a427386790cf6 0x640f881bb0a0a 0x84447a8315007a 0x19842c185e91446) (w 0xd4c35788eb0d52 0x1ae211dc469060e 0xedc49d439b843a 0x100634b8a70876f)))) (q (q (q (w 0x26f2207c0eb0db1 0x14742044427878e 0x45a25ec4eb143a 0x13845cd41178066) (w 0x143646f804e89d3 0xfac22a832706dd 0xbdc1fc83e30aab 0x15ae35a86390c52)) (q (w 0x12c437a85c30a21 0x126424e8b3d0df2 0x1a0434e86f10a23 0x14422b6c78f0ad6) (w 0xf4420d45118b1e 0xbe41b9441b88a2 0x114420c895100ee 0xbe61f5845507ce))) (q (q (w 0xdce215842d0b89 0xbe41f1809d0835 0x15aa1f3c2f70cea 0x11541e88b5900ee) (w 0x18a431c864307ce 0x7f422b43e78d6a 0xcb4201832683fb 0x17142ea89cf06ea)) (q (w 0x7f41c2838308a6 0x1aa4321864f0cc2 0xbdc1ca839d0b12 0x1b9436e85890c52) (w 0x1ba4376858f0dde 0xc9c1f386e8864f 0x1bb42c786ef0dba 0x1bcc23881ca864f))))) (q (q (q (q (w 0x18a41ba8325065a 0x38402843958b12 0x15545c181fc81c3 0x1b741ca807700e2) (w 0x192c1ce804f0dde 0x163c35a86290f1e 0x14440ce827483fb 0xb2c0fe82f107b2)) (q (w 0x17e419386f106c6 0x1e3c34e86810b06 0x3842c786e90dc2 0x2bc3768b0d02ca) (w 0x2ac416889b283fb 0x40603881d50202 0xdcc20c836508ad 0xf6c00e82f30b22))) (q (q (w 0x18e432182f907ba 0x1ad4080864b0c52 0x4062c785830f1e 0x1ba217ccb99009d) (w 0x1b7436f809b0202 0x1ba2080c6ef0dca 0x2f401580290ada 0x40400980810292)) (q (w 0x1b842c786ef0dba 0x2c340a58363059a 0x1bd2014c14b0252 0x15ec27084eb088a) (w 0x190c20f832d0de6 0x163c3c786b50d02 0x1ffa014c02901ce 0xae2c785830c1e)))) (q (q (q (w 0x138427588ad0de5 0xac37a822b0a32 0xac42c786a90ce6 0xa416282c31636) (w 0xb340fe82cb102e 0x2bc3768b0d02ca 0xdfc02d8ae88053 0x16e238831e8057)) (q (w 0x1234080c2f112e1 0x13c02d86f1034e 0x214206846716e2 0x234435486610dce) (w 0xf7c027405b8d62 0x115437c84970253 0x13844e0897708a6 0x1f940e686f309b6))) (q (q (w 0x2142c7821f0416 0x7f637081a7161a 0x103420a804d06f9 0x11541f0404d8056) (w 0x13840a489c1017a 0x1b7c02c83c9020a 0x2dbc1788ae90696 0xac2c7897106fa)) (q (w 0x1bc40a58b0d010a 0x16c02686f503fa 0x205c01586e901c2 0x17a404286e10596) (w 0x18e43c786810b06 0xb3401486e70d6a 0x52c0578b0d02ca 0xa620686ed0b1e))))))) (q (q (q (q (q (q (w 0x1bc421184270681 0x1bcc280821f0fca 0x3fc36f404d9612 0x14544b88023063a) (w 0x1344270804d0dea 0x160c35485e90ce6 0xac40b81d7064a 0x52416586f3084a)) (q (w 0x4242c780851612 0x1b8407080290dd6 0x1bb45868165059a 0x1bc2011c14b015e) (w 0xf8c17882f70a22 0x2f437383931576 0x1a0434e86390846 0x4242c7878f0d6a))) (q (q (w 0x29bc483404d961a 0x28d40274059847e 0x2ac4168805900b7 0x18c04086df0136) (w 0x1342fc85a90292 0x1bbc37286dd0b06 0xb3437081090b1e 0xb2c40b814b161a)) (q (w 0x1ba407080290dd6 0x1bb45868165059a 0x1d9a011c023015e 0x1dd2014c6c100d2) (w 0x1172026c6f50196 0x12e431240698b0e 0x14dc02740819652 0x3fe1ce841881c3)))) (q (q (q (w 0x13a082c031052d 0x88425f416590b6 0x20e40a686aa83fb 0x1f2110c0330f12) (w 0x15da115c8570b62 0x8a162c03300f2 0xcc3ff431f8196 0xd9631f86bc864f)) (q (w 0xd940b381590db5 0xe5653e87e886cb 0x9521efc95d0e65 0x153402742558a3e) (w 0x100e298804e87cf 0x13a20ac52f009d 0x11c402744198a66 0x109e426804e8837))) (q (q (w 0x13a228c51f08ed 0x14ac02744538a5a 0xb6e01982da88ab 0x117216ac03305a9) (w 0xcc22c44578066 0x11762a2804e88b3 0x1572238c54b009d 0xcc2af44778066)) (q (w 0x136e019855a892f 0x13a1d4c3a9009d 0x147c1da43ad875a 0xebe1d7804e876b) (w 0x13a22dc03308b5 0x93c02745118a8e 0xb5e01982d6849f 0x11d2295c0331189))))) (q (q (q (q (w 0xcc47344758a3e 0x112601984488a5b 0x13a297c0330c21 0xcc47845319346) (w 0x14de019869e8a67 0x13a2a2c65f009d 0x204c027443d887a 0x152e019881a8a8f)) (q (w 0x1aa22a6c0330d61 0xcc47b45558066 0x15764c9804e8ab7 0x13a2afc0330b8d) (w 0x147c515456b940e 0x15de28f8a208adb 0x27f22c1c51f1349 0x147c51445878a3e))) (q (q (w 0x164e56a804e8b1f 0x13a2d8c033159d 0xcc29a42a7854e 0x16ae01985aa8a6b) (w 0x13a2e1c033103d 0xcc10b42e385c6 0x171e019894e842f 0x13a2ecc9af009d)) (q (w 0xcc40e45eb9146 0x184649e804e8be7 0x24ca309ca0b009d 0x2ca402746158066) (w 0x197e57e804e8c7f 0x13a328c0330ca1 0xcc4344671943e 0x1a7e01988828cf7)))) (q (q (q (w 0x13a354ca0d009d 0x2e2402746ab9336 0x1ac65d8804e8d5f 0x29a21dfc033077d) (w 0x2b1402746b58a3e 0x1b765b6804e8dab 0x263220bc033082d 0xcc2ac46df8066)) (q (w 0xa2e019828a8ab3 0x112a374c0331125 0xcc1a7444b8066 0x1bbe01989b2869f) (w 0x20fa0abc03302ad 0x254c02746f78066 0xc5e28f83168e27 0x13a260c4c1009d))) (q (q (w 0xcc30b473191c2 0x1d06486804e8c2f 0x2b823acc03312f1 0x147c341475b8a3e) (w 0x576019815c8d07 0x13a2f0c0330bc1 0x2b4c02741b38366 0xff601983fc8eef)) (q (w 0x23223c5c0331601 0x2bc4027478f8066 0x25601980948f2f 0x13a3ccc0331561) (w 0x189402747a991d2 0x1f4e458804e8c4b 0x11b23eeca5b009d 0xcc191446d8066)))))) (q (q (q (q (q (w 0x144e01985128647 0x13a3a6c0330e99 0xcc1fc47eb91f2 0xc1e019830687f3) (w 0x179a17fc03305fd 0xcc2b945e78066 0x5860b0804e8ae7 0x13a169c03305a5)) (q (w 0xcc143460b8c16 0x1fbe544804e850f 0x13a0ffc1ff009d 0x1d8402747f391ae) (w 0x199e333804e8ec3 0x1eb2323c647009d 0xcc35347ad8066 0x9ee019827a8d4f))) (q (q (w 0x15a23ffc0331649 0x1a4c02745698066 0x1ed601987b48d27 0xa0a316c62d009d) (w 0xcc3a842838066 0x204e421804e8ea3 0x9e21afc51f06bd 0x99c02742798066)) (q (w 0x147e019884a84cf 0x13a0e4c0330391 0xcc051424d849a 0x205601988268147) (w 0x1f1a345c0330d15 0x8c402747c78066 0x8ee019823a8463 0x13a019c033076d)))) (q (q (q (w 0x8ac02740818102 0x8ae41c8788809f 0x21221dbc4691541 0x206e2bd857909ee) (w 0x20762aa846916e5 0x207e3de83ed0f91 0xbfe3bd82ff0efd 0x209e3c382170f09)) (q (w 0x8e41b6825f05a5 0x288a41cc7f90b52 0x271c364483f893e 0x65e0cb84c29087) (w 0x1e1c3c28b9d0ec5 0x1e0448484488987 0x212e11f852e9093 0x8fc3ff484d8eea))) (q (q (w 0x106429c854a90b7 0x218e561844890c3 0x1de4432c3e50049 0x255c1e2856c90d3) (w 0xd343dd868890d7 0x15dc17783251462 0x1a2622887730d6a 0x1334109895f0f75)) (q (w 0x108427082d9064a 0x24941e2851d0562 0x155430386730d12 0x1ad43fb877306ae) (w 0x1dc43dd89aa8a3b 0x15343ad892b136a 0x1dd4064876f10d6 0xb9c33487670aae))))) (q (q (q (q (w 0x1dbc28e8767070a 0xe8c21884330eca 0xf9422b877510d2 0xe8e37f842f0ed6) (w 0x141c2bd82b10749 0x1eec19284cd09c2 0x27b41758a310aee 0x11443b986b50a02)) (q (w 0x1de2175c5550ce6 0x1ad43fb82eb0a12 0x115c1d183990ece 0x1bfc217876b07ca) (w 0x45637f8ac3022a 0x45437f83e510c5 0x18e421488d8822b 0x3241f2876b0b12))) (q (q (w 0xbac3a6876285d7 0x1bfc56383570c0e 0x10841e2857685d7 0x1de419c86e08733) (w 0x2b0416c43a38192 0x136415886c1136a 0x2b43b3857b02ea 0xe8c4988b8f0eb6)) (q (w 0xe641f284630296 0x181c08a876d05d6 0x3242c4863906ae 0xe8a214c0c907b2) (w 0xe8e37086ff02be 0xac4360808d05b1 0x52c0ba836f06ea 0x118c05687670af6)))) (q (q (q (w 0xe8c4988b8f0eb6 0x162430386290852 0xbac1cc832506ae 0x1dc2046c1150eda) (w 0xfe42b085bf1426 0x160c3b3857508a2 0xe8c4988b8f0eb6 0x1db41758399011a)) (q (w 0x23606483e5022a 0xbc4031837f0051 0x1c6c1f285bf0a56 0x54c064808d138e) (w 0x1c6c4e388250d82 0x1532014c6e1011a 0x54e46c81158c6a 0xa6046892f0051))) (q (q (w 0x3ec09c803d1559 0x112418883730b22 0x54c06780d51302 0x5d62c486430b4e) (w 0x186415a89c9097d 0xbae29d853d0246 0x1b840b588530ed9 0xdbc0aa871a86df)) (q (w 0x2afc360436f8dc2 0x1b04197836f86de 0x203c09c4375938e 0x1e5438a43a381ce) (w 0x10c60b580228853 0x10ce3c687e50fcd 0x122422bc6610aa9 0x147610c887c8a0f)))))))) (q (q (q (q (q (q (q (w 0x158626d880d05ad 0x160e3e6816b0de1 0x1d8c3b585690e35 0x1a261f685848cd3) (w 0xdba32ec31b0cb9 0xb4402c4795859a 0xa8e151813a80b3 0x10d2406c4eb0a61)) (q (w 0x1dc426c897b072e 0x11440ef87650ede 0xe1c1c287751522 0x23409083e506c6) (w 0x3241aa80290eda 0x12c422880b889b3 0x1682407ca9112be 0x40438d45a188a2))) (q (q (w 0x1fdc3b581570882 0xe3c36085a10fef 0x1b84064880f0eea 0x153431a84d90ece) (w 0xa43b684490b86 0x3222d0c36f07ca 0x13643b386e10fee 0x11242e1854d0c6a)) (q (w 0xdbc1f280290eda 0x203e20680608fef 0xe5e1cb83c10b8d 0x10d4173839d0801) (w 0x1b043fb87bb072e 0x1d943b7838d071e 0x11241aa808d0242 0x1db41f2836f0b86)))) (q (q (q (w 0x155c2a688d10052 0x5ca1c7c5a10192 0x1eec1cb84350632 0xe3c3ba8a91101e) (w 0x13643b385a10ee2 0x4843b2876f0192 0x170c2248355011a 0xa43b683e506de)) (q (w 0x5ce2a6892b0c6a 0x21d21c7c39d1299 0x6ec0f7831905d6 0xb6c4d686170a96) (w 0x10b430387790dc2 0x11241ab85c302e6 0x1cd43b783e50ed6 0x234090836f0eca))) (q (q (w 0x10d2175c0290eda 0x1dbc29686170632 0x202c04681210eca 0x11242e183550a9a) (w 0xdbc1f280290eda 0x5cc175840d0ef2 0xba40148404811b 0x132014c08d05da)) (q (w 0x236297831f0492 0xb520b9c1fb04d1 0xf720fdc7f90c1e 0x92439742eb822a) (w 0x1006124878885db 0xd9621d89c706c9 0x9ac2c444d98ffa 0x14b626a857484d7))))) (q (q (q (q (w 0x9d22d0c1d70bc1 0x27341d346c18196 0xfe413583b9014a 0x157c01c807505ee) (w 0xe4c0b240a58a56 0x14bc31c823307ba 0x1caa1d3c0cb0b12 0xbc4241849d0932)) (q (w 0x1b040788617033a 0x18e43fc85f90db6 0x155c391877d0b12 0xa7406586e48773) (w 0x158c16b429d8f22 0x144628882ee8907 0x8f2391c1af0a19 0x45414e47f78836))) (q (q (w 0x17dc15882f8822b 0x9ac06386e4853b 0xb3438f82e105ba 0x2f6208ac1150eca) (w 0x4543c842dd856e 0x16e44668346822b 0x197c13282a903f2 0x151c0e0841501c2)) (q (w 0x106c0138007000a 0x1762013c50d0362 0x1c01383b30836 0x9c20d8afe804f) (w 0x6c61d687ee804f 0x382095c3cd0255 0x706286841b04fa 0x143420d827d0ab9)))) (q (q (q (w 0x9c0e083b3004e 0x135c27a41c18016 0x106c16481cb03c6 0x117a013c1c1004e) (w 0x78e2dc81c19026 0x78a013c41b004e 0x13c40e041e38836 0x26c41748af884cb)) (q (w 0x106c01382650a8a 0xb861818a6a8553 0xaa42bd82a501c1 0x15142b5805305c2) (w 0x78c013841b04ca 0x14e25b8268804f 0x3ee03780fb0271 0x78e37382010f35))) (q (q (w 0x5661138159097d 0x89e09c87fb05b5 0x125c23b853d0761 0x9a61c1845a84cb) (w 0x4762128ae30239 0x18fa152c5f91685 0x1ea2154c4c10972 0x2343ba42e18b26)) (q (w 0x10ac4ca408d8492 0x139a1a3c115085a 0x7c60f8821f0432 0xa0c10a82590b3d) (w 0x78413c852f0246 0x1d320b5c11502d6 0x59c145415f82be 0x78612487a682cf)))))) (q (q (q (q (q (w 0x45403b80710b21 0xb1401f8b8c84f3 0xb2c397428b822a 0xa3c3c4828b075b) (w 0x96456682790422 0x9d41388885013e 0x1d5c3ba886f0fe2 0x219c0f082490fb6)) (q (w 0x48c2aa887b0a9a 0xece40180248517 0xf363ba885f0a55 0x9c45c682590b2d) (w 0xf34103806d04ea 0x221443382150432 0x1d5c3ed854d0246 0xf3608a87f10eea))) (q (q (w 0xeb2216c1711545 0xa921d6c6f502aa 0x14ac3fc84bf040e 0x644f542a581ae) (w 0x9ac1f5803901ee 0xe740a9852b0abe 0x14e4201445b822a 0x2d3c3a744b78466)) (q (w 0x1a20c1c17d0306 0x2e341b9406987da 0x11242d3838501f6 0x12e608a85890b86) (w 0x113c1b983130065 0x27dc0fa4033822a 0x9cc448813683eb 0x113e541861684e7)))) (q (q (q (w 0x1b1a260c22b0245 0x88437785a7040a 0x1c443c4872f0b12 0x464073814d0456) (w 0x1302089c10b0226 0x183c16b4221829a 0x13d6089842289af 0xda42e1450d875e)) (q (w 0x14ac2cc83698b7e 0x56c3db86f5018e 0x294c26845458fa2 0xb4c2128539064a) (w 0xac433984f50726 0x1fa45d1869f0aaa 0x14343c4823f0226 0x20f4135454796ea))) (q (q (w 0xeb41c980d70a56 0x1dd43db82cb0e5e 0x151c3ba43ad8592 0x1ec41d682cd0a8f) (w 0xc8e19188448ad7 0x249c58485d98fd2 0x15ac1d687890226 0x4e406a8b7e8ad7)) (q (w 0x271c3e8815b0276 0x1e243ab872f0442 0x4ee08a85890b4e 0x21ec1e988ef0a85) (w 0x2b3232fc1150aaa 0x197c25f82070276 0x8844e387d102b6 0x1d5c04d82cd0e5e))))) (q (q (q (q (w 0x2e8c2b587b70fb6 0x1e241c987e91072 0xeb42a3850d075a 0x251457a84748277) (w 0xeac1d6813b177a 0x13d428681130016 0x1edc3b4872e8227 0x44c3d385890b4e)) (q (w 0x1e6209dc2cb0227 0x52c0a4806300b2 0xb340894059822a 0x213402687b68227) (w 0x143409d87890226 0x106c1bb8afe8227 0x249c2ec86e90fc6 0x1dd40058007010a))) (q (q (w 0x241a09dc0630f12 0x21bc13a437790de 0x57c38843ad84de 0x13d61ab86070dea) (w 0x59c09d842d0da5 0x13414686f5109a 0x1edc16683570c0e 0x14443f8413b89ea)) (q (w 0x1b4c30a83d70056 0x59c38885390836 0x21340af841901c2 0x17e40a183ad028e) (w 0xd5c3fc86070d3a 0x2ac05487750f6e 0x2c09d80bd01ba 0x1b4a054c1130dea)))) (q (q (q (w 0x5ac19a87d1138e 0x1f6c3ab87b7009a 0x2a43d381130f8a 0x13d437a82cd0eea) (w 0x3760d386c08153 0x572017c0a9005d 0xcbc36940a98562 0xbc3978487138e)) (q (w 0xbc5ed872e8277 0x44c3978a2d0abe 0x1edc017813b029a 0xcb40f68aa08277) (w 0x17ac248863e8287 0xc541a341478e62 0x1fc430a86a1092e 0x11642e0880b0fb6))) (q (q (w 0x1edc10085bd0c96 0x51c140414d82b6 0x7fc2f580ab162e 0x1e242d8814d02ca) (w 0x8042de86070592 0x56c37a87b70b32 0x1cbc08987c5049e 0x2ae09d87d1005e)) (q (w 0x116412d8319068d 0x202c3258477092e 0x14dc13985c10b7a 0x1f443f8885f026e) (w 0x1f6c08987c50276 0x2ac3ba802f0e5e 0x1f44017872f067a 0x4de09d88030276))))))) (q (q (q (q (q (w 0x2a637a80a905f1 0x1cbc0558775026e 0x45447140ab805e 0x51e08a83f0826f) (w 0x166a001c1150005 0x4542ce414d822a 0x59e08a843482bf 0x17120b5c11505cd)) (q (w 0x45430c41ed822a 0x9ce08a85908403 0x14d2173c1150b29 0x454565433d822a) (w 0x5a608a8168868f 0x2e321d6c1150b69 0x45401843d7822a 0xfc608a8b7e8063))) (q (q (w 0x542216c11514a1 0x4545bd4151822a 0x74e08a81d2886b 0x15c2248c1150f31) (w 0x4541b54497822a 0x72608a81c886d7 0x41211dc1150475 0x4541b94105822a)) (q (w 0x49608a812486e7 0x2920bac11502e9 0x2acc3fc40a5822a 0x13d63ba886f022b) (w 0xb62076c12d01d9 0x17a409c82d994c2 0x16243fc85a70c1e 0x1cb414386d08a1b)))) (q (q (q (w 0x14461208276850f 0x62c1bd8b75030d 0xec20c3cae306f6 0x12fc1c2825f03de) (w 0x1f1c2a58617174a 0x8740d0425f82b6 0x14d622b8a228343 0x12e276804b020d)) (q (w 0x14bc2c485210ac9 0xeea083c0cb0a96 0x11da1ddc31106aa 0xda429544ed94f6) (w 0x148627e86e286d3 0x1b8a29bc07903c5 0x148438e454782aa 0xfc14c45218ef6))) (q (q (w 0x9cc2cb4565852e 0x61e19f81868ad7 0x8ec40e457196f2 0xbdc40085888477) (w 0x244c42a82d68b23 0x166e161881a8b2b 0xe0c1b883510be5 0xdca1c1c5890c52)) (q (w 0xfd40f6459d84e6 0x169c07d83d70972 0x75401845b58b12 0x16a414c86ef039e) (w 0xeb40c641d58ff2 0x17063a887ce8533 0x1e022e2c1630a85 0x1f32191c7cf0646))))) (q (w 0xd22ecc6cf02da 0xd60498097038a 0x5a2049c91f0ea1 0x181c2a182d90072) (w 0x7163fc85e906ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045341129138190),(1,1787947744971800582),(4,136903090692231),(6,1121528812863610958),(7,1288047087694594065),(8,1053922586415644778),(15,8892371093802672767158),(17,15032655896),(18,8120893472),(19,1058472921126355058),(20,119309226369078),(21,7637875372410832822414),(22,1044962122311057576),(23,131952066846832),(24,247605841542286926641138581510),(25,960673812940915499691307376719),(26,7379418285148323545222),(34,8671010166567827783815),(36,129206509101195),(37,1085496716705767610),(38,1080963973643952151),(39,9187564043225642893426),(40,716158662482206859),(41,9187518998982025461928),(42,102265050841121),(43,8264983605023549251617),(44,39555389699240286043962857525161479241204752457746),(45,120407060537458),(46,128108541304966),(47,111611974123661),(48,8634112174271697117388),(50,16711950540),(52,12987052816778589241376),(62,9187564043223227007144),(63,1035928528602734689),(64,9187532506481231732850),(67,136905372663886),(70,8855446061758512775200),(71,120410080534685),(73,59930564845594),(74,247724370334834713),(81,409868250168680467),(82,2312449737668424247267662166745110),(83,1121528813870399654),(84,75264487221637980572868634),(85,1080944732324888602),(86,12215107607),(87,15033565217),(90,92918531571846),(91,1396179110094872614),(92,1044962122311057585),(96,126450683093040),(100,1491030),(109,123709554925713),(110,1396172515172605977),(112,124258908258418),(113,1121528809910419486),(114,265742616732360726),(116,1974445),(118,981886983817388059),(119,11437499272096353927190),(120,12618117929805699014681),(125,10551947481160811274251),(127,12765664863547799822410),(128,113810124972103),(130,52174227224088951577941800193437548550),(131,4464630028179209642009),(134,15033884705),(135,1008919576832491553),(137,131956093378672),(138,3691298838),(139,3959685149),(142,8080583733674698309770),(143,136905372663977),(145,491552),(146,16617317561419300461217300369379508230),(147,1523798),(148,1121525514999611506),(149,74053643237902006667591820),(154,11806925115755695177760),(155,32342455257716895141478406),(156,1288047087694594062),(157,131956496031856),(158,1288046537603203086),(159,1121528812863414350),(160,123709554942109),(161,901329760518984575620118863948),(162,1747458235386396716),(163,14942407690241203429452),(166,1823976541990764550),(168,299616249814161661050187145245),(169,517963990832963606),(171,436899197472727065),(172,7583555601),(174,270246216292581401),(175,1841990940500246534),(176,9187564043223428407410),(177,1035951071812124711),(178,136903291977842),(179,30226576990133590396829724),(180,31133529438102815655477258),(181,1824012830304206920),(185,9187564043776405733558),(186,164715775270654772721044123433512034631711),(187,927789357228875799),(189,80273610948643),(193,1612415116274950179),(194,91819019944070),(195,129207314800774),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,132506990739505),(200,95117554827398),(201,99515601338502),(203,1121528264047124661),(205,194621209362531),(208,166031557738513),(213,10847144912192706764806),(216,1121520566324584562),(217,1053962723623813234),(220,7302553858654636807934968194465862),(222,1630431714076123171),(223,3948013107173992423450),(224,1058472921126240370),(226,17115838832783799473094385795219021842),(227,127006882013353),(228,53171148218447224378777976373722177542),(229,1058470170803519626),(233,277331515976455218006417620998),(234,30225359365397191783038982),(238,10994736881380184383498),(239,9187564043226314383566),(240,131955220398112),(241,1288142748360368154),(242,128654404575370),(243,12618117929806504124441),(246,1747451636638908488),(248,490934144315301922),(249,2211005499581924213504224828604426),(250,1085496717980942542),(251,15772434605),(252,1058470170803470504),(253,491568),(254,1080950781651451934),(255,16711524466),(256,1837523629186318408),(261,166033839439910),(267,517972787932479526),(269,136351924822074),(272,1080966175754780784),(275,216190376380416014),(277,1080966175620202557),(279,8634112177563386011744),(280,8671010159418250674290),(285,284758551601791832739608313890),(286,1058470171944542394),(290,11289920813158069854226),(291,2312442300355490579888528234397714),(292,925728),(293,16644833369),(294,1121520564311392370),(295,100617327632498),(296,1058472916629209118),(297,950361788171845811),(298,837768498751094899),(302,826978101976098343806891646990),(303,2454448891441839511367139683745823),(304,127007486197961),(306,62476170258213150600719049683936575522),(307,16711876722),(308,12986944727638216384544),(309,47834259308566),(313,1751918947952836614),(316,1751943688038268943),(317,1657386792527716369),(321,335904),(323,70727990267159723423039514),(324,126458401448070),(325,9150666050928169631776),(332,247603725516224686324409581583),(334,136896848994336),(337,26599578134303431016497166),(338,47832447057951),(339,1017933926604693618),(340,9187532514177813127282),(349,247606446115881701997610811420),(351,124807254859944),(354,43432857034778),(361,63779392602162),(362,21475328048),(363,21475328032),(364,96725207668329622987300878),(365,21475229728),(366,1414162721943052317),(367,1288072926217846806),(368,1121520566660702322),(369,986400482003206258),(371,1769933346462318598),(373,48384350765078),(374,131951998795806),(378,704545),(380,16711647346),(383,65894058065284569856688170),(384,12027736546106405347334),(387,58830449360938),(389,103915124400186),(390,1396146124343132175),(391,508950191420997663),(395,9150670538033914617971),(399,1008854148978057239),(400,1548320),(401,8634085135073625374734),(403,21475762236),(405,277330306866190676790396420130),(407,262161),(408,12765628834200420605963),(409,12175256455500821782538),(410,204817),(412,66526292213785),(414,156547503123621811077211596800599508926496),(416,1040451924674601102),(418,92487031332919954129707026),(419,15089702383366206349318),(422,136905372827849),(423,436899196801646618),(427,413),(430,136355616964813),(431,203424281813093),(432,247606446115877198397983440924),(434,15100788769),(436,29319698144468330805977110),(437,15052993577442018517068),(438,1414189110893436978),(439,12214255649),(440,1504246261309063182),(441,14315123814493904920648),(442,123707273224246),(443,767595368392434640455949836343),(445,14698537099),(449,436892599731879950),(455,6937391256114866212516770131591240),(456,203417369329699),(458,9150666053128802877545),(459,517967839459205205),(460,120411087519859),(461,9664077848),(463,465522895143708307142464802077541291606022),(465,85214298890254),(466,4026925088),(467,9186992007449227485209),(468,120410819158130),(470,1823976542863245327),(471,120410684416114),(472,277330306866150144393750085666),(473,9150666047623929921568),(474,116562393710707),(475,109412029908202684592807978),(476,86869539217438),(477,2028471242300673572443619741220870),(479,13873626949019069382708),(481,544983388365463574),(484,1062978719843827884),(485,70126220951337874474057905),(486,9150666024533581103135),(487,7637843856559558606982),(489,1360145915297710094),(491,14351814606019314769930),(493,1540279456911474758),(494,1540279456911474710),(495,1116979575516766238),(496,1540279456911376406),(497,1540278906820018198),(499,16443154546),(504,14351832620417824284678),(507,1504246261309030431),(508,463919145969901590),(510,12986944727088460570656),(511,7505387888133931411227947395670043),(512,131953878056992),(513,134155586650226),(515,16644833497),(517,28723388447),(519,702593979543412760),(522,134155586912370),(523,517972787932512298),(524,134154512908402),(525,129208120270962),(526,1558296054712582170),(527,1558295504352788506),(531,842271545871089778),(532,136349911810081),(534,15052993577442286829597),(536,15033180193),(537,747790745615525802462866235440),(538,14942272559708702466054),(540,12987052816778052313120),(541,10604478497),(542,131957100552306),(543,15101263905),(544,12618090910408166268998),(545,1117025214175805640),(546,1657386792527863887),(547,128649974784033),(548,53332488683552),(549,43432857034774),(551,1040440376714797144),(552,15705333875),(553,134705409581170),(554,134705409843314),(555,359),(556,1585320401323098144),(557,19109721485375612037220243545558081558),(558,16712114290),(562,1085496717913694368),(565,194620672491619),(566,175925820121117),(567,10551929453568162258970),(568,16443416690),(569,15705358563),(570,15436898419),(571,206716307144792),(577,175938035605536),(578,1855615545748684832),(579,131948911796255),(581,13355951674954057474093),(584,1072086299343593208859802615822),(585,416),(587,16616546745664767841152857628687286278),(593,132506923581626),(595,846816880043695580120248672326),(598,13282160193960348811304),(599,891425031574052344718489354278),(603,124252666609715),(604,16617317566374689056132723329823137815),(606,136355617005785),(607,393248),(608,1080966175620202528),(609,886435798775119776134854410298),(610,1117025214578606280),(611,16376496189),(619,29058629664),(620,1294369),(621,206716307144808),(622,8892393622246237094026),(623,8855473096552094556231),(626,74962293200719308108980422),(627,33853944681719847509622818),(628,1630433372470599739),(630,931024605758256128664122351638),(631,8855419042361449373723),(633,1121528814138679501),(634,1080990366620844054),(637,1639371844329496620),(638,1288077327485624345),(643,57181517660198),(644,544997683829080096),(645,13577312604388730871887),(646,265738768441663502),(647,549957784193497929607120731413282958934050),(648,11437499269896189689875),(649,517946396431958042),(651,1121528814138654798),(654,487304290122605574901487157185215698616354),(655,29058400273),(656,10552465453950287142970),(661,17594266599438),(662,134156191031499),(663,3691397142),(664,16712040562),(665,47832447205401),(666,517972787999858726),(667,1288142745206210575),(671,136905372819687),(672,1675403390463148084),(673,3221569574),(674,1080987063388069919),(675,102258473967647),(676,113260301500449),(677,8121122904),(678,420),(681,846853145309220564801958363154),(682,424),(684,206716307021912),(685,32438948806682),(686,124259109585010),(687,17594266632214),(688,544999333566054432),(689,16175161405),(690,1414163272303001611),(691,1630362445917470779),(692,409860003831472142),(693,247603725516224686323537100806),(694,8634062631376522936435),(695,1504245711217672223),(696,15772377295),(697,986372986695770134),(699,120410751975539),(702,120410818969754),(704,111611974221965),(705,126458870415393),(706,66528037625944),(707,136355281313907),(708,428),(709,508960090113040416),(710,175929444237344),(711,136355616759923),(712,463918595677175822),(713,124259378307186),(714,4243021385370123370522),(715,14315123789751604543522),(716,131956428636249),(717,132504574402717),(718,2028481148843671343907465085403142),(719,15089887040847405711394),(720,481941788937347086),(721,1896072624640409638),(722,128657893703713),(723,3514655),(724,3547451),(725,270242368740130830),(726,3186959),(728,175925820301344),(729,132506654736553),(730,1349331213576606419231832020547063060069867543),(731,16711876789),(732,129207784546474),(734,3383583),(735,48384350666774),(736,8634085085593186295834),(737,53332220182560),(738,8486511180284925706282),(739,63779392733266),(742,3318049),(743,14499591230488700059682),(744,14647165183078376472610),(745,14794739135668052885538),(746,3187043),(747,3187015),(748,1035951069262037025),(751,132506654941360),(752,56628540162062),(753,1085491219483164848),(754,15032655903),(755,12987052816778924843040),(756,3547439),(757,136904365719666),(758,1441288228254261308),(760,3383607),(761,53332488618016),(762,128649974259743),(763,7583793184),(764,3547447),(765,3383611),(766,13208332681419566997559),(767,8892312527214696603738),(768,1612345298024710199),(769,136905372278929),(770,80273610948709),(773,120410818887794),(775,3547457),(776,136905036890226),(777,124256962101362),(778,1693419988130127897),(779,8121024600),(781,3285347),(785,15052948530999511834634),(786,136904365981810),(787,3481935),(788,3514703),(789,86446239810705903323439126),(790,14295728242),(792,15772262588),(793,132505379864764),(794,3449175),(795,2332724718724998253256490438705158),(796,3514711),(797,98531328466168114862940166),(798,8043708259925788049435),(799,136904768422002),(800,86446239720617418101612558),(801,3514715),(803,1121520564110164082),(804,711649014735487006),(806,36574175471427284195606553),(807,3514721),(808,32989308665882),(809,1035908187906162790),(810,1008919576832638991),(811,1482931),(813,16175161393),(814,127008157278374),(816,3481959),(817,1080977170870697999),(819,12147990642),(820,65893320177534707198853134),(822,1445714861195280443),(823,2973999),(824,124257364779122),(825,3481963),(826,12618036865563303231567),(829,409871001766641678),(831,1080944184179867760),(833,136354005885043),(834,1998909),(835,9663946783),(836,544997684231807063),(837,2213875027614258954266),(838,119856431841329),(839,8486322015906839584791),(840,8855274878243026100282),(841,8006805772276635861106),(845,1116972981198831736),(847,58827899101234),(848,3579060201952221806617),(849,131956428636193),(850,8855419053355559501905),(851,6715326478098767667230),(852,124257096343666),(853,1121520564311597170),(854,8634112156672665083962),(855,1017933374499733618),(856,1121525515335155826),(857,16174678121),(858,120410416455795),(859,8855364996965891448886),(864,1396163716931960857),(867,10551803340134145040398),(874,1058472919582457970),(878,120409073803378),(879,29319845736439718850330655),(884,56628540211214),(891,3579078221848289452046),(897,927827290380279867),(898,708169410360627974136431861792),(905,1099007517198532722),(908,98968060395688),(913,8671010155020405497970),(923,819735405792378934),(925,837749804301860922),(927,927840490828922958),(928,1017933924591100018),(929,1040450824827379878),(931,15201202550773159034905),(933,1008886590141939808),(934,175925820129309),(936,58827899101210),(938,16376537293),(940,409860003831472150),(941,130306826412147),(942,8043618185727237677083),(944,1121515066552057970),(955,1121525511442636914),(958,1116979574979878942),(965,29058531360),(967,517964540790104090),(969,508966138500431886),(970,10670751777),(971,981883686357368946),(982,50031738830877),(983,1117015862554853409),(984,1080950781652107279),(985,9150310227519171952656),(986,463914196288331787),(988,11437373171306787553299),(989,8634112154473641828406),(995,544988887064903712),(1001,136904768684146),(1006,1121528812595118194),(1010,11142315362309506523184),(1013,1058473471284396146),(1017,1121495274805854322),(1018,100949475365906288218857546),(1019,8671010166567828144242),(1020,432),(1022,15033679905),(1023,58827831918618),(1025,1117024664016519257),(1026,10551947470165694996502),(1027,708176663915671796788658708502),(1028,14905446625006609326090),(1029,3449209),(1030,136905372819570),(1032,8264979067335235330075),(1033,1058472920589369458),(1034,4464580488032479010854),(1035,123157785034785),(1036,1117021362931564587),(1038,517973337956999210),(1039,9150593986729276547159),(1040,927841589400092687),(1041,981897982156300423),(1042,12214067223),(1043,70730646787462470421659686),(1044,9150666051479267909830),(1045,3547423),(1046,1360143716006101034),(1047,113260302041103),(1048,1085466478256726161),(1049,21475762208),(1050,8855419025868775497821),(1051,492747478663925329136632426847865212829730),(1052,517972786523103285),(1053,981834202628743191),(1055,108203325485551235583762470),(1056,10551947470165694996494),(1057,1013429773462618128),(1058,1360145915297792014),(1059,104576326557677776622018591),(1060,67707889516590669651984416),(1061,63225878470678),(1063,1771076599854733148174),(1064,136350046027809),(1065,15100797073),(1067,136905372786861),(1068,16175161576),(1069,517972784979566618),(1070,8670987641972487307402),(1072,945853786403782744),(1074,14563614752),(1075,3449143),(1079,1080990366620844071),(1083,120410416455834),(1084,7600896314770914394139),(1085,3481903),(1087,127007485845639),(1088,827016490278240978391219650574),(1090,8120565792),(1091,837768498281513018),(1095,12765561280205473407007),(1098,810742502202261534),(1100,1116992769656299574),(1101,1117015865104736310),(1102,1008919576698273825),(1103,136905372786893),(1104,10551947481162623221791),(1107,3416411),(1110,13355929156955451023419),(1114,16174915760),(1116,8892371088853662244999),(1118,1117015863494377505),(1121,16174620839),(1123,132505715417264),(1125,15772237997),(1126,127007485706375),(1128,3449203),(1129,101716705247376),(1130,16175161532),(1134,10551929466762301792281),(1141,3416435),(1145,129207784038539),(1150,1117012560865607769),(1151,132506923581610),(1154,16376537323),(1155,1396179110363324454),(1157,1666395091361349714),(1159,120410617634963),(1160,1933493),(1161,11585073225236054728730),(1162,1630362445917274171),(1164,3416427),(1167,892989),(1168,132506923630768),(1169,132506990731465),(1170,16711852220),(1171,16107307057),(1172,127007486189710),(1173,3449191),(1174,13892804747),(1175,15100797085),(1176,136904298930380),(1179,1504253408134668358),(1184,129207314784410),(1187,136905573990569),(1188,819734300642762767),(1189,10551929440923711389721),(1190,846849518089030855946956030024),(1194,1999021),(1195,1053962723422486732),(1199,136905372786864),(1200,16174096433),(1202,7018293135022669957784852675117087),(1204,932353985725317264),(1205,1008859098927849495),(1206,129207784661197),(1207,129207784562893),(1208,113812742332561),(1210,1085494518957400233),(1214,1396163716932059167),(1218,13893189767),(1219,508960090381549647),(1220,1843233),(1223,175929980878865),(1224,10551929453568162258958),(1228,1121523315976364201),(1230,1657391190910009447),(1231,1040455772629557383),(1235,11585037213481465954335),(1236,129208052998349),(1242,136905372827879),(1245,1053962173465329862),(1246,134156526633164),(1247,8121098272),(1250,1058470171474780360),(1251,15100780689),(1253,1085497260689260576),(1258,132506654974096),(1263,1121528812997828784),(1265,16376094877),(1270,1121528264315732168),(1271,14698496027),(1272,14697455643),(1273,136905037021384),(1275,16175161525),(1284,1044962120432017577),(1288,9187514500331408662735),(1291,262471398731836522570574807046),(1292,127008761258150),(1293,15839223963),(1299,14698102859),(1302,8855419025868774957083),(1304,1121523315976560841),(1308,136904768413877),(1310,16376094901),(1311,16711639221),(1312,15827824379233628250182),(1314,15772000413),(1316,1121528814138753193),(1317,134156593750204),(1318,16376488141),(1319,170427993702441),(1321,16376103021),(1327,16174653597),(1328,11142108172536653242382),(1329,10604437643),(1330,126458401513674),(1334,1044962121035997319),(1337,1121528813870317752),(1339,129207784562827),(1340,13208413748962376736809),(1343,13892698187),(1346,1116991675178483832),(1352,132506923507916),(1356,6863017555619065610390),(1358,1121530463137489065),(1359,113812943519879),(1360,13355924648408021327914),(1363,1085487371528036553),(1365,16711647413),(1366,12765664862997775466522),(1370,136905372672205),(1372,3948013091777675517969),(1374,57128644878783260614418486),(1382,1747451634491203618),(1384,1819509228529131554),(1387,124806650757288),(1389,119861331779730),(1390,5030634339535196750059664454041738),(1391,262466865186225991416331493382),(1393,14698496147),(1395,136355885293768),(1402,8523382166934332694682),(1403,544988887400505424),(1407,1040455772025569414),(1415,98967590600871),(1417,8486430102296889712670),(1418,1396179110363324438),(1419,1121521114201645228),(1421,98967590600728),(1422,1053941280395296874),(1423,132506654679185),(1427,9187564043226314096808),(1429,8265123242997524987979),(1430,1035883993079472151),(1431,1053944579600334891),(1432,1008905284121591904),(1435,102265185058839),(1436,132504641413265),(1437,1035926881885814886),(1438,1693419987324903511),(1439,1117019163639873575),(1440,1085462078800461854),(1441,1396163716931960863),(1451,126454441230369),(1453,128650981490777),(1454,1117015865373171770),(1456,1080962878159519856),(1460,129207314800655),(1463,127007485730951),(1464,111829881506892948957519927),(1467,1040455772562309263),(1468,129207314800775),(1481,112443752355270242096021554),(1482,16175161461),(1486,13208386729564038815799),(1489,1080992565912535083),(1490,6510051359),(1491,132507057684680),(1492,16175161520),(1493,927843788423381007),(1494,503637843795665278203456558679590902759458),(1497,1116958684124274711),(1499,1117005963795832910),(1501,708163969013848120573620240416),(1504,75264487762128769931346074),(1505,284753715345052498618726211606),(1514,102261091672122),(1521,102262702350425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168e40a85a30a99 0x192c3ac83fd0b69 0x175c180461986ae 0x1acc30b465f83da) (w 0x150412d852e8d67 0xb5a34bc16b0d2e 0xb9419946e58562 0xfc020830685cb)) (q (w 0x1d1405287c08667 0x1c7e20d81f48ddf 0x219c31a84ed07b9 0x5d452044ed9016) (w 0x1cf41dd41758816 0xda422485c30f42 0x157c29580390032 0xf842c4863907ba))) (q (q (w 0x16241fc86390f3e 0x1e8c1b487cc8777 0x175c1b943698776 0x18e42208311071e) (w 0xe3e2c484490b86 0x16fa1ddc21312bd 0x9ca1b4c3691626 0x1042c843e18662)) (q (w 0x19d431b806f0272 0x18d43138937070a 0x11242e180d51056 0xfe43fc854d0aaa) (w 0xe743bf404185ee 0x20443de406f847e 0x2ab456f8138870b 0x162432185a7069e)))) (q (q (q (w 0x3be06b80ee87f3 0x57a089c1130cfd 0xd3c1b580cf01aa 0xcc21b5c38f08b6) (w 0xcc62c4836b0c86 0xdcc06780d507c1 0x1fb43af839d0dbe 0x2d7440f88070e66)) (q (w 0xe3e09383eb07da 0xf863ab81750f89 0x842205c2730cc9 0x292a2dfc17f02fa) (w 0x1f7a2ebc3e70586 0xd9c20e45598ab2 0x10e42da43678be6 0xff43c1878d0ec6))) (q (q (w 0xca20ec5890c9e 0x1de43f684b907ae 0x16242d380fb0fbe 0x11e40a187d88067) (w 0x7433d45b58cf2 0xbfc1968257026e 0x138427c8787110e 0xd8c28c8ba90b66)) (q (w 0x1e2c10982190f06 0xb14315884101ee 0x1e42c485a706c6 0xacc2b040f78ff2) (w 0x80456684ad0a76 0x6c0af82730cd6 0x10743c0401b8432 0xcb405182728403))))) (q (q (q (q (w 0x3ec3b7877303da 0x16d217fc5890b4e 0x10e417f861907ae 0xff41b380330856) (w 0x157c07d81bd0c9e 0x16242d3813900ea 0x1d631686328067 0x179407b41bd8562)) (q (w 0x49c40f825e85ff 0x1f243a285010902 0xb1212fc2ff0f7a 0x262407b42ff81fa) (w 0x55437540f784be 0xcbc421864086cf 0xd9c2c485a700f2 0xc2a07bc25f01ee))) (q (q (w 0xcbc46a86c3163e 0x1ce43c681510e02 0x285a0a8c7810f06 0x1e3c0678aad0722) (w 0x1b40398127073a 0x1d642b4864311d6 0x54407e85890926 0x2a4422f41518992)) (q (w 0x3dc0a8825f8b1e 0xeb456884be82a3 0x16a44d382430472 0x1dec3d287f90ad2) (w 0x8e607b87a10e7a 0x1e040938b5d02e9 0x5d63c187390f1a 0x18c0938a7f1559)))) (q (q (q (w 0x3f42498569114e 0x54411c81750487 0x1e341ab848482eb 0x117c1f2824306cf) (w 0x5460a8823902ea 0xad40db81db092d 0x2214289890701a6 0x1d9c3ac85690b2a)) (q (w 0x1dec31e87ab0f4a 0x17e409687a10e7a 0x199c56b41758ff2 0xeb42f741db94be) (w 0x33c12c8239848a 0x1d642b487ff0ea2 0x1dec39e826f024e 0x1c7c3d2812d0c7a))) (q (q (w 0x49a121c0f702a2 0x1d9c122c0e501ae 0x3de07b877b0486 0x1b8a121c4b51411) (w 0x49c3c683570e8e 0x10ae20d84a2883b 0x1f3c38482b70ea1 0x1e5a24bc0fd0dbe)) (q (w 0x275428c89110452 0x8a612189bb09ee 0x1702121c0250e29 0xf44121842f056e) (w 0x229c1be8325083e 0x124c3ac849700c6 0x10be09380fd0ad2 0xadc3d682050749)))))) (q (q (q (q (q (w 0x117c1f285690486 0x3dc20e842b085e 0x75c143424382a2 0xbbc31682b10d16) (w 0x2c7c2d989d50426 0x90c2cd8a5f0f2e 0x107407e82290606 0x54407b842b025a)) (q (w 0x96404f823881ef 0x4b416741518eb2 0x1b9a07bc0f70453 0x18c1e9424382ba) (w 0xa1e24d837f033a 0x49c1ab87470dd5 0x99207bc0f70f92 0x207c59e80690632))) (q (q (w 0x1a63e487450f7a 0x3de07b812d09b1 0x1e7a132c2ff03c1 0x23f42c5441d858a) (w 0x9943ce87c50f7a 0x12e2132c0f70802 0x10021fdc61907f6 0x271c417442b81ee)) (q (w 0x183c2c68703085f 0x1e9c09687f90ad2 0x99407b842b05fe 0x138413d8842892f) (w 0xb1415880ed0af6 0x1fe430787c50b1a 0x125c3ce83570d02 0x49a132c0f704ca)))) (q (q (q (w 0x12042b4806d06d6 0x1f6c1b5c0fd06c6 0x3dc12487d10eae 0x1f1224bc42b04ca) (w 0x125c07b849b8492 0x8844e387b0892f 0x12e60968569095b 0x13e636b89c70e29)) (q (w 0x10ac24b82490971 0xcd4364453b81ee 0xadc38389c70dd6 0x1f143fc860f0b1a) (w 0x3dc21584970a76 0x1e342848780866b 0x3dc243442b96ba 0xe5c21b4487866a))) (q (q (w 0x57c322865908d6 0x4b4428415f84e6 0x641f4865e872f 0x9ac0a9813d0626) (w 0xd443fc882b05be 0xe742c48643083e 0x10c0af40198f1e 0x354067820d108a)) (q (w 0xe5c10f80190262 0x107c1af839106a2 0x1e3c2f4864311d6 0x56c3fc85890926) (w 0x1b8c07e839d029e 0xcd417a8155090e 0xcd40aa86eb0902 0x10e1fd87588033))))) (q (q (q (q (w 0x4c627782c50f4d 0x181c2fd88190535 0x1a8437a413d8b1a 0x23cc1c0812705e2) (w 0x106c4cf867f0686 0x20a7c7d10156 0x1fa43ff875102a2 0x1e243ab84ef029e)) (q (w 0x3dc124826f0902 0x1e22000c2650032 0x3dc00082490972 0x1e22000c0f70936) (w 0x226c284414f8856 0x26fc3c441518eda 0x407b83cc82a7 0x57e2a380018492))) (q (q (w 0x8c436a85b91045 0x83c106819d039a 0x87c03c87f90bd2 0x9c20d810f0fa2) (w 0x15220adc15b025a 0x3f40ad85f5037e 0x4b417a80f702be 0x55437580010032)) (q (w 0x9c3fe415b8002 0x660008019025a 0xc0c01a80470695 0x18c1bf802b06fa) (w 0x1fe42f486f3108a 0x1b8c3438b6f043e 0x52c07b80190dea 0x40aa812d0876)))) (q (q (q (w 0x196c3c5400182b6 0x5342ee40198ff2 0xd612487f08057 0x11e12480190a89) (w 0x1eac3d38bb70a11 0x1f42023c019008e 0x6402380f78492 0xcfc27584dc808f)) (q (w 0x11c000815b86f6 0xdec5bc811282bf 0x87c5b4850c837f 0x11c0af8401037e) (w 0x35c27640478002 0x4b459b844a82bf 0x97c02341bf8ef6 0x16242d381e28463))) (q (q (w 0x87c37a41e3858a 0x112c28680c704cb 0x6fc118812700f2 0x1b144e387028537) (w 0xa6c3d3832f0bee 0x6fe0238231037e 0x70620d896d0381 0x15c40df8001008e)) (q (w 0x4b43fe80478002 0xb72023c0471312 0x1e343bc8715047e 0x8c61908578837f) (w 0x163c4ab856d078e 0x4f214dc0470002 0x4f63c680eb056e 0x1eac3f88819061d))))))) (q (q (q (q (q (q (w 0x1fa400d83d285bb 0x3e407a821f0fb6 0x10e428685bf0706 0x120403c82c50896) (w 0xd5c32587f90bd2 0xb7420080f703c2 0x142a00dc29b008e 0x212a14dc47b08fa)) (q (w 0x1ff400d42df81ae 0x39c049401b825a 0xeac192842309a2 0xa1c18182ef15c6) (w 0x1e3435a88190127 0x1a6c3fc85e90fda 0x24641bd8451133e 0xa1e02380010926))) (q (q (w 0x8fc433897d024d 0x1e3414387790a9a 0xc3e5ae8024850f 0xa1c189c3ed0049) (w 0x24a19ac01b024e 0x1d2c2f486b503ae 0xcd43e7837b133e 0x1fe40008451061e)) (q (w 0x6c14384931232 0x14f41954093808e 0xb5c2a5861703de 0x1e045ae85c3110a) (w 0x49a195c4810e72 0xb7c3b643358626 0x24c1958127066a 0x140414387f90c1e)))) (q (q (q (w 0xc041f142df8036 0x15cc30f839307d6 0x5c07383470846 0x35c077846f1322) (w 0x169c3af87d50ef2 0x153443385890c72 0x57c0a8877481df 0x25f20a8c54d07da)) (q (w 0x3bc0a8876d047e 0x15344338093029e 0x424082df024e 0x146a00dc01b06c6) (w 0xbbc57a84b30796 0x24e08584230756 0x6e09687fd0035 0x134a049c58f0125))) (q (q (w 0x39c48c8819144e 0x1fb423382c50926 0x11c09688bd0f56 0x297c38a40ef8002) (w 0xb1435480eb150a 0x22f400d80ef12ea 0xb743d5878d025a 0x3be023812d117a)) (q (w 0x134c031866f07a5 0x1264192837f033a 0x42e18184b304c2 0x1384247818f0a19) (w 0xdf42b3837900c6 0xc1c24983251232 0x1fb43c684671032 0x267c34d414f808e))))) (q (q (q (q (w 0x134a0a8c37b0e82 0x19dc07c83470c46 0x1e4c271878b109e 0x29b424e88cd00c6) (w 0x87c02d869b0026 0x1fc409e87151032 0xdec0a88467029e 0x420680ef06c6)) (q (w 0x4b445e875f0036 0x3be02387ed0f1a 0x4f61ab860708d9 0x22f409380d70895) (w 0x1eac0778779025a 0xfac1808552829f 0xd1c2b9861f0c5e 0x11bc00980e701ea))) (q (q (w 0x16c093869b01ae 0x1c542c485a70c72 0x53c1b1837b027a 0x1e343ea80ef0ef2) (w 0x1204096875f117a 0x6e000801b081a 0x1bb2077c7030ea1 0xec430b414f8672)) (q (w 0x63e233840282bf 0x9862af80e70ae5 0x6c19a814f024d 0x53e28487e88037) (w 0xb760be820b0ead 0x6e09687fd0035 0x117a00fc303003d 0x112c37342df90ca)))) (q (q (q (w 0x16fc1f88acc8603 0x14da16cc13905b2 0x13f437c432b8266 0x16242d384850f56) (w 0x117c1f2812706ae 0xcac28643478036 0x169c19c830104ca 0x49c2c480350802)) (q (w 0x118c00d4265868e 0x1bca132c2650296 0xd9c48c8339122a 0xf940938493050e) (w 0x13840238399064a 0x6c132845f0b0e 0x1a0c22f42878002 0x17dc158857b09fe))) (q (q (w 0x6c35a82870226 0x11444cf800106f6 0x6c4c48265008e 0x178c0488340850f) (w 0x2dbc0c5824f0c16 0xdec08e833702f2 0x22e40c5430188c6 0xdec180805b03b6)) (q (w 0xd5c3a38b1a80b7 0x1aa44ba8151024e 0x16c3a0899f0322 0xdec143812d0036) (w 0x1d0a02dc00104ca 0x271c204830312d2 0x11541d180b282a3 0x9fc13e8063030a)))))) (q (q (q (q (q (w 0x1d0c4948b6f1052 0xf9c0bc80bb0606 0x47419b89bd05de 0x117c231843d02a2) (w 0x4b41bd801b008e 0x16c000828704ca 0x4b4167801b1312 0x1dec4b287808003)) (q (w 0xb14077401b8efe 0x1ef45958aac80b7 0x4c13986788167 0x3ec03f81430146) (w 0x1d8c35683fd065a 0x1dec3c687810f0e 0xd5c325877f0e72 0x1e9205dc5890b4e))) (q (q (w 0x16242d387c31142 0x15e41588ba481df 0xda4402881e823b 0x5462c485a7025a) (w 0x1b418883910b39 0x18e42b48441073a 0x11242a688d10b12 0x1043ce41858b86)) (q (w 0xe3c0c287450f82 0x162432185a7025a 0x3542a688d106be 0x40938151019e) (w 0x1041c280b28083 0x49c2c4864301de 0x2ec000847503ea 0x11d40fa84931232)))) (q (q (q (w 0x128a020c5010002 0x2ee00080b388ea 0x141a489ef0589 0x1e343c0876300fe) (w 0x21e402d40ef8ef6 0x2b3202dc12d0f4a 0x9cc3ef87ed1072 0x15bc002801d00fe)) (q (w 0x143421283250692 0x1e407380f901ea 0x1624314844b058a 0x5462a688d10722) (w 0x75c234890b1039 0x23440a887a50f46 0x5464ab83930a9a 0x20e41e981a905b1))) (q (q (w 0x1f3c3e587cd0caa 0x4b44ab839302a2 0x16242d383570c0e 0x2ec07787f90bd2) (w 0x3be00080410b1e 0xe4c29185390239 0x3bc3b687bb12ae 0x163c05d854d11a2)) (q (w 0x10a020c0010082 0x1c0c0bf87070e16 0x6fc4898513027a 0x9bc076801b026a) (w 0x162432183570c0e 0xd8200dc7f90b52 0xedc53c852f03d2 0x1ab4100888505ae))))) (q (q (q (q (w 0x1dec3c687870f0a 0x9bc3bf87830e72 0x153449583570c0e 0x48400084931232) (w 0x3f4019401b8036 0x1e72019c5890c86 0x1e42d0404382ea 0x9bc01987c10f86)) (q (w 0x9bc00d80430e0a 0x124c48c85890b4e 0x9a200dc001025a 0x6342cf816b085a) (w 0x96429240338572 0xfd401982bb0a7a 0x10e40128a7903de 0x1e14356888505ae))) (q (q (w 0x1ce43bd878d0f02 0xd5c32586070f06 0xce2a688d11256 0xe4c29385390461) (w 0x8fc2a688d112ae 0x6400d858f0066 0x6e28080010082 0x74a019c30f0f19)) (q (w 0x5418384cd0146 0x29fc020c7590ad2 0x124c1a780631232 0x3f42b484690087) (w 0x43e487e70fda 0x2a7c56e40ef8a02 0x1a34286411d800a 0x47403180831082)))) (q (q (q (w 0x3bc03f85890b4e 0xcc05d801b0002 0x223c1ac804081df 0x18c48c8a7f099a) (w 0x16242b484930c86 0x140411787bd0f9e 0x1eec02186688083 0x3bc3b5875d0ee6)) (q (w 0x1404000812d0082 0x91401980bb0036 0x206418340418066 0xb940dc40438fda) (w 0xe04332862105e2 0x18c01e82730006 0x157c09c80d5019e 0x1404192812713de))) (q (q (w 0x1d7c3ef840d06c6 0x153449585890b4e 0x1f9c3f684690086 0x2ec02083350002) (w 0x39c1ff401b8036 0x49c4a586ec8087 0x246402185890b4e 0x1f3c2a6849311a2)) (q (w 0xcc020801b045e 0x78200dc0010176 0x14241f04041858a 0x2344093835f07da) (w 0x9243ba40ef8a9a 0xfc43df8596827b 0x3bc01a415181fa 0x17dc48f899c81df)))))))) (q (q (q (q (q (q (q (w 0x1f343e883570d02 0x6c00080ef0faa 0xe1c32686e281df 0xd43c487850ef6) (w 0x11d411e80010036 0xb620b5c00101de 0x1fc00986630b62 0x169c1ab8607025a)) (q (w 0x1f6c3fc85e90b12 0xd412480010516 0x11d411e816b0036 0x16420b5c00101de) (w 0xe4c192826b0266 0xbdc0738423084a 0x5ac00d80f682eb 0x20e40f884be82d7))) (q (q (w 0xc941a984210726 0x2e8c2348307099e 0x24643ab87e30fd2 0x420082490926) (w 0x64612483cc830b 0x3bc00d816b0309 0x133c27d83068037 0x19f434c8b93051e)) (q (w 0x234415982b50b3e 0x6dc29a40ef8a9a 0x48c25f80ef0376 0x124c48c816b88d2) (w 0x140412f87ed030b 0x1f9c3af87df0036 0x13e20dbc78d0002 0x181c3c681590e9a)))) (q (q (q (w 0x6c0db87f106ae 0x14d4101881c82b3 0x146c28c849d09c2 0x1e143c384bf0426) (w 0x20da0dbc0010176 0x1c2c0dcc46903ae 0x6ee387870d0dfa 0x1b3c35f86cd0371)) (q (w 0x8640dd89c70da2 0xacc15a84bf043a 0x2ec280801b056e 0x6dc00084931232) (w 0x6de4e3839a8177 0x8aa05dc0bb0245 0x36c49341b99066 0x181c0dc802507ca))) (q (q (w 0x56409184bf06ae 0x249a00dc01b0176 0xd5c30381b9138e 0xca05dc123097e) (w 0xb7c3c64033889a 0x1462019c0330f02 0x175c19786c90bfe 0x135a0acc0ed09d6)) (q (w 0x4c03c82d90566 0x7b2009c5e900fe 0x4cc1eb83f50706 0x4c3ae80e5004a) (w 0x1efc3a280f90872 0xd5c32586070ff2 0x4e07e85890b4e 0x47419780830d91))))) (q (q (q (q (w 0x9c2041c7c900fe 0xa4406981510346 0xb5c07281ef0566 0x181c07e8745110a) (w 0x3962a6886706ae 0x56400980830c79 0x1f04072875d025a 0x1612009c0fd0f92)) (q (w 0x1f0400987c511fa 0x1b22009c0fd0f92 0x4c1c289c7065e 0x4076803301fa) (w 0x2ce422140138036 0x2a1419786d70107 0x712072c66714be 0x87c076c2b3056a))) (q (q (w 0xcfc3ef88190bee 0xc9407a87f50f56 0x1b5a08ec5890c52 0x4743ea89c7065e) (w 0xea409380e50fe2 0x1f9c4f787150846 0x1b2a072c0eb01ce 0x20e598832f0106)) (q (w 0x4764e3832f0d71 0x1b643338a5f0106 0xe4c1d4812703ce 0x6c00083350846) (w 0x162431c80eb01ce 0x6c009803301ca 0xf042a540838002 0xe4c1ed831102ce)))) (q (q (q (w 0x179c2ac83550846 0x103409383ed0f8e 0xd5c34e864b01d6 0xcc07285890c72) (w 0x400d801301ce 0x87c0eb80ec81d7 0x1e7c19f87cf0bee 0x1f443e687cb02ea)) (q (w 0x474073842501ea 0x49c0f38001081e 0x18e407384230726 0xcc07280eb0b12) (w 0x20c000801b0026 0x157c0968b368027 0x1a641df40838026 0x2ecc2af40e58b3e))) (q (q (w 0x1312075c013024e 0x13ac42c837f063a 0x146a08ec06301db 0x2c02e86af1062) (w 0xd741be834b000a 0x11cc35486b909ca 0x4e40078063023a 0x16242af85a7018e)) (q (w 0x6c11481e3024e 0x4c02080058002 0x13542638650801f 0x11c420c84150466) (w 0xc141ed82ef0726 0x26a44c2837f05e2 0x162431c812707da 0x1ffc0a7411d80fe)))))) (q (q (q (q (q (w 0x49c35783ed0466 0x1fc003811d08e6 0x16242d3813900c6 0x20c0758005001e) (w 0x1e00980010036 0x4e412484ad0fa1 0x1c09685890b4e 0x140c88013000a)) (q (w 0x2a7c22140058026 0x17bc1a2400788e2 0x3e1d687ff0ea2 0x4e419a875f0fda) (w 0x157c06785890b4e 0x1fe137815b024e 0x38420a80070311 0xc1422f874a800f))) (q (q (w 0xea41ed844307ca 0xdfc17880070726 0x18e409c806300fe 0x1d0409385890b4e) (w 0x78c1bd815b08e6 0x1fa2020c041000f 0x2da41248757001e 0x4e409380cf0082)) (q (w 0x1c2c4855f0b4e 0x6c000803304de 0x157a000c0050026 0x60098001104a) (w 0x4b45ab40058bca 0x44c48004800f 0x84c2b183a48003 0x425880059242)))) (q (q (q (w 0x257c4698a72801f 0x8b2009c85703be 0x6e42b895f1186 0x400784510025) (w 0x1f451c8b268067 0x1062588857163e 0x400784510066 0x70c32e8692801f)) (q (w 0x215c4af889f0036 0x6e258863f0fa6 0x2a62019c11f009d 0x3c00d404f88a6) (w 0x584167401b8002 0x4b442b8b1f00fa 0x6e00d8001001e 0x195403fc21f044d))) (q (q (w 0x20e3e88385025a 0x19541c2807f0fa1 0x9cc1b9845880ff 0x193c40280bf024a) (w 0x183403680730b7a 0x18f437382270c0e 0x20cc3d0877b0e7a 0x4b41c3838d043e)) (q (w 0x1a94098806d8716 0x1ce00d812d00fe 0x1e7431e833107f1 0xf541e883f70722) (w 0xd7c314812d0b86 0x33c06a854d11a2 0x49c2c485a70c56 0x6c039848101ee))))) (q (q (q (q (w 0x1fe348877a80e7 0x1fcc38982850101 0x99c0ff866715b6 0x2ac09386df106a) (w 0x1b4040c0fd08ba 0xbe2036c6a500fe 0x2eac37b87010616 0x1f12055c12d0efe)) (q (w 0x1b405582490102 0x1b622e8a9d0106 0xe1c17c82b10485 0x1a9403f80fd0152) (w 0x57437640818d6e 0xe143b682f90562 0x99c1f285c28107 0x1cc03680830102))) (q (q (w 0x15ba00dc0010036 0x50c33c827305f6 0x18a448c83fd01f6 0x124c051864b0b4e) (w 0x1e1c1ab8589065a 0x1ce43c2877b0d5a 0x1cf40c287a480db 0x42ab87a30f42)) (q (w 0x1b407e82c500e7 0x1b623a850103ea 0x99c482847305c1 0x400d806d08ba) (w 0x7d40b587c280db 0x1d143bf85010aae 0x24643e084750f7e 0x1b400d80010926)))) (q (q (q (w 0x49c41d86ee8103 0x3d40b440838f3a 0x20404140a381f2 0x100200dc01b00da) (w 0xad414c406d85fe 0x16342d880bf0506 0x1d642b486070dce 0x1e843d3873d06ae)) (q (w 0x126c00d840100da 0xb84133401b8036 0x6c1c2841c80db 0x20629f80008037) (w 0x4e22880410025 0x1f2020c0810002 0x58422e81ff153a 0x10600080410103))) (q (q (w 0x10403f8bd50b85 0x12c400280128083 0x237412e86f4800b 0x18a42d380790896) (w 0x4e00781270b12 0x291426a89990e7d 0x15dc2a8875b0ada 0x1c0c49285790af6)) (q (w 0xd5c303858d0562 0x400780130f4e 0x99a007c0410036 0x1aac0fc833b1026) (w 0x1012009c41b1332 0x413380130366 0x10417489bc8083 0x204000801308ba))))))) (q (q (q (q (q (q (w 0x3e00d800f0002 0x14a4266825b09cd 0x10941c983250a46 0x2ea43c386ad0846) (w 0x153446887390a02 0x39c1098219042a 0x2eac162878b0706 0x124c48c87f9025a)) (q (w 0xac449286328083 0x1f840d583d280ff 0x176c21283250b22 0x35410c818305ce) (w 0x17a407380f901ea 0xb14225850d1256 0x128c093854d0ff2 0x10423a826f00f2))) (q (q (w 0x722020c00f0036 0x8543ed86f50186 0x16fc286821f0432 0x17a403c82c50896) (w 0x10041ab87f90c0e 0x97429540418082 0x14aa041c5890c52 0x128c03940a982ee)) (q (w 0x784280877b08ea 0x2202020c00f0082 0x169c041813913e2 0x18fa039c5890c52) (w 0xb0c25d8647050a 0x11cc0d9824d0fba 0x1cc22e880d0af2 0x3c0008079024e)))) (q (q (q (w 0xaa2039c01b0082 0x1aac52f87f3050a 0x1dec406847300b6 0x3c03980410002) (w 0x1e9c14e8000801f 0x3e0208073001e 0x3c000800501ed 0x1f3c1178042800b)) (q (w 0x11d43c084a3058a 0x3dc3cf854d11a2 0x1424989190036 0x1a142d54005801e) (w 0x117432a821f03ae 0x2043e880130f9e 0x292009c781025a 0x4c3e6812712d6))) (q (q (w 0x3c3a4879f000a 0x1600d840d0002 0x6bc587400f8452 0x6e0ce844e8027) (w 0x10642284470645 0x2982021c1070dc5 0x8e409c405b825e 0x157c2d3809f04b2)) (q (w 0x1ce2c487ff0ea2 0x8dc11d82fd026d 0x9dc41384a10482 0x1ce43c181a70986) (w 0x219c3c387630f0a 0x2022041c54d1256 0x1ba401f81e9029a 0x33406981330bc2))))) (q (q (q (q (w 0x1ec17385ae807f 0x134429c8a52814b 0x2464208841305a6 0x1a9c39540ab8926) (w 0x17ac1298624817f 0x33e26f86008187 0x1e3206ac4650989 0x10e093821b0086)) (q (w 0x1b6a070c3b90e65 0x8402e40eb81ba 0x2dc420d40218132 0xfbc064405d88ce) (w 0x6e178801a8133 0x14e41ee83930831 0x14cc30a80cb0466 0xd5c34e80c916b6))) (q (q (w 0x32e37985890c72 0x1cac39783df0b09 0x3d600087270e66 0xd5c30387fd0905) (w 0x127c2d140f581ea 0xacc07240f9834e 0x48c34e82250446 0xeca072c357110a)) (q (w 0xef44a640fb937e 0x173c34a861d0a82 0xad415980fd8ba6 0x12a425583270e9e) (w 0x41e23d83ed0d12 0x10c43e680f90fa1 0xd207cc0fb05ea 0x3e607c87d50862)))) (q (q (q (w 0x3e208ec3ed1395 0x17f43cf411f8032 0x115c2fe41258f9a 0xfb45ca854a825f) (w 0x3b604280ec8263 0x3e408f80f5015e 0x4c449581248287 0x128c23381430a9a)) (q (w 0x49608f82f501f2 0x1ebc076812f0f55 0x47c17a81250fce 0x3d407c84a308ce) (w 0x52403185e081db 0x3640ea80e7052a 0x69c1388275017a 0x7ec10c87f90bf2))) (q (q (w 0xf9406d86fa81eb 0x48c2c281fd056e 0x3b439580190e5e 0x35206dc0010e3a) (w 0xf942c2872f09d6 0x36c0a5872b087e 0x50206ac00101da 0x12dc13840db90ca)) (q (w 0x36c4df84c081f3 0xd5c3038483023f 0x3b206ac0d501da 0x35606a814b08c6) (w 0xb6c092c92f0851 0x439980ed043e 0x3541ab86070fe2 0x122424e885881db)))))) (q (q (q (q (q (w 0x24ac3f384a308ce 0x3541378b3f0a9a 0x9bc16740d581da 0x4be1bb878881db) (w 0x1fe42fc826f0492 0xbc429683808263 0x1f8c33f86010112 0x119c024829d005e)) (q (w 0x3b4098845d0252 0x3542a6892b04de 0x11fc23c85248113 0x33e06787e28283) (w 0x4a423380c9053a 0x24ac13780890262 0xaa044c0d50a9a 0x5fc0f581dd013e))) (q (q (w 0x9c413a803b002a 0x69c374882d120e 0xacc0cf8bac802b 0x1d3c11f82b5120e) (w 0x87c19380150f0a 0xd5c30384c90057 0xd7c3fc85f90bd2 0x11d411e854d11a2)) (q (w 0x9bc09780d50aae 0x8a0a1c7f90bf2 0xbd43e983e5074e 0x160c0d385068047) (w 0x4a42338023093a 0x22406a826f0286 0x87c00a83268287 0xaa0a7c4c9002b)))) (q (q (q (w 0x155c264814f0fae 0x181c137812f01aa 0x1fe42fc85e906ae 0x292015c54d11a2) (w 0xec09687b902da 0x1dec3cf873d05fa 0x1804374882d021e 0x17e42f481a70bfa)) (q (w 0xbd42a6892b0ff2 0x4a4233821f0b06 0x119c06780d504de 0xbd40a1802b0252) (w 0x9bc2a6892b0112 0x24c4133403b81aa 0xec015845d149a 0x34402c402b81aa))) (q (q (w 0x16a42fc82f5017a 0xd8c4b785168077 0xd8c02585168113 0x1e142fe877a8097) (w 0x2034059802a814b 0x144a015c02b01aa 0x634104814d0072 0xacc4838a4f0922)) (q (w 0x17e406c80d1056a 0x1fe429782f503f6 0x1ca4124821f047e 0x2ce397871d0e2e) (w 0x322067c1530f19 0x33c11f826f011a 0x11c08f80b2819f 0x33e01a80cf0056))))) (q (q (q (q (w 0x144c16882090921 0x5f402c80e70ca2 0x2f406889070282 0x14bc2fc85a911a2) (w 0x8fc17a87f90a9a 0x11c059804300b3 0x64059c0cf0056 0x3640d28276819f)) (q (w 0x10a4527850e81ab 0x5342dd81030242 0x5fc0e780d50006 0xac432882970aca) (w 0x14941d085391496 0x23440a0852900ba 0x1fe42a685f90b52 0x8fc17a84810992))) (q (q (w 0xac02384a308ce 0xe02180cf0166 0x21fc02480b10169 0x14e401687130806) (w 0x2cf423b877b093a 0x3245ae880b0b16 0x1e243c088330c12 0x128c137804704a2)) (q (w 0xb601580030836 0x200c10a82b302bd 0x92444281230eae 0x1f1c18c86168087) (w 0x92402187d11006 0x1204021c26f0192 0xac001841b0946 0x128c01a402d805a)))) (q (q (q (w 0xb401580030836 0xb40e08026805b 0x3e2016c0030056 0xd63fc854b0bf2) (w 0x185c0ce849d0fd5 0xac125841b006a 0x10c43ea40038006 0x118c0168003006b)) (q (w 0x232001c02d0296 0x20cc3c4402d847e 0x9bc1ab8607005a 0xc29f826f0192) (w 0x11e218802d8056 0x2344292806f0b8d 0x1643fe40498a9a 0xb60238781005a))) (q (q (w 0x11e03284f10791 0x13c4498405d83ee 0xb1a037c5b71222 0x250431880ed0212) (w 0xc016806f00ca 0xbbc498805280cb 0x2554465854f0676 0xc0168065032a)) (q (w 0x2b5a029c26f0056 0x14e4024406580de 0x24c44a3808d8192 0x9bc016805d08ce) (w 0x322058c00300a6 0x14e402984670092 0x19405884f10aea 0xb4137800300ba))))))))) (q (q (q (q (q (q (q (q (w 0x12404689548093 0xb402e846700a6 0x152016c00304de 0x21741774049925e) (w 0xa005c00b0362 0xb4137802b0d62 0x181c41987e88007 0x69c483402b86ae)) (q (w 0x14a412d85c6805b 0x34410583d9026e 0x69c30084a101b2 0x130c3c387890106) (w 0x9bc3c187850d5a 0x234449587f90bd2 0x1f82029c0030a9a 0xd5c30387e9002a))) (q (q (w 0xc3fc85f90bd2 0x39c01d868e80ab 0x216c016884b05ba 0x8fc0a0805503ae) (w 0x9bc09882f500a6 0x23443fc85f90bd2 0x1ad44f6402d8a9a 0x52c231881680a7)) (q (w 0x1760bf82dc80ab 0x10e12480430fe1 0x26437a40658902 0x2f043e280ab0892) (w 0x20e07384511462 0x2494046c3b50845 0xcb405580fe8133 0x1e9c06480990f8a)))) (q (q (q (w 0x9243e8802f0106 0x216c34f80e70562 0x9bc032802b03ae 0xbe11f85890c86) (w 0x92415b892f0e21 0xb4017802b0d3e 0x100411f80ed0006 0x15aa016c0550057)) (q (w 0xacc15a80d1033e 0x1a7c01c884b0416 0x169402081d710b6 0x153446881410bd2) (w 0x1fe42fc823f01aa 0x118c10f82f50006 0xec397402f8296 0x212c07382d100b6))) (q (q (w 0xbc3f4885b0d3e 0x174016823f0282 0x153446887f90bd2 0x2aaa015c02b0006) (w 0xb62f580c304c6 0x1002017c02b04de 0x132c1b84039902e 0x68413d806b0712)) (q (w 0xe44c484008077 0xe5407287ec8073 0x17b2020c7d90ea6 0x10ca02ac715056e) (w 0xac4df8041043e 0xc3fc85e90072 0x10407d87f08083 0x1cac34488bc8083))))) (q (q (q (q (w 0x16e39782f50e4e 0x41c1588a530889 0xfb42a583270a72 0x87c2e28433167a) (w 0x1a04303802b04de 0x1fe42f483570d3a 0x75c17a85890c72 0xc02085a50072)) (q (w 0x3d416887e480cb 0x16c03287db0fc6 0x1040a582f50b4a 0x401c87f90bd2) (w 0x10c01c40418006 0x2bda021c0410902 0x15042b383c10a06 0x174c2ea86950336))) (q (q (w 0x152c15982b50b2e 0x2cf41f683270956 0x1c9c45e87170e52 0xd5c34e860705ea) (w 0x122a02dc4931232 0x172c2ea85d10336 0xca40b340658b92 0x1ae0eb88ad09a2)) (q (w 0x2114041c0d104f1 0x138c282869703da 0x152c25483c100d6 0x24643fc85e90c2e) (w 0x12a407e406b8926 0xfb459e85590a96 0x162431c83570d3a 0x51c1cf81f28133)))) (q (q (q (w 0x12a431d84e3007a 0x66c1df856709a6 0x63432c861f0d32 0x1a7404c87cb0b3e) (w 0x124c48c85890c72 0x6940cf821f108a 0x1fe42f481d70416 0x181c19382b50566)) (q (w 0x1ac4c3409986ae 0xd5c34083ed0536 0xc4299816e80d7 0x1c403587cb00ca) (w 0xacc15a80990076 0x21140cf81a5056e 0x17410f820b064e 0x1a0430382f50902))) (q (q (w 0x18a43fc85e906ae 0x75c24989190b12 0x2a843e4403b8b4a 0xc9401e808f00f6) (w 0x19642d6819b09a6 0xacc15a859f0b2e 0x694193875f0fbe 0x82c0b68845033e)) (q (w 0xec21487d5043e 0x17a448c81d700b6 0xd5c3fc84930c0e 0x10424080010072) (w 0xc02185a50056 0xe4c17983da8077 0x8cc11a88610762 0xbd4168821506da)))))) (q (q (q (q (q (w 0xf63fc85a90c2e 0xc42cb80830a5d 0x10c01d86a28063 0x138419086108077) (w 0x246414e87e90ace 0x119c01580390926 0x106001803b005e 0x60411a81f105a9)) (q (w 0xd4c30882b106da 0x16a448c856709c2 0x1fe424983070c0e 0x1042d281d706ae) (w 0xc01d802f08ce 0x3c2015c0390056 0xe4c175401b8036 0x2ec015402f82ca))) (q (q (w 0xe44c4802a8073 0xe627484948057 0x8628d802112e1 0x439983df0049) (w 0x9600087270ffa 0x1d3435e89c70df5 0x181c0128989131e 0x438e873306ae)) (q (w 0xaec0d380b6804b 0xee39c87830f0a 0x58c020c3130191 0x48c137803b120e) (w 0x86410a87f90bf2 0x1aca01dc121110a 0x15f4046404396ba 0x9bc06480690126)))) (q (q (q (w 0x23a02dc4810a02 0x324034858f0692 0x10d4139803700b6 0x63428980e7013a) (w 0x5f40d28203159a 0x8fc58a89070282 0xec24080430566 0x193c012850104de)) (q (w 0x17e41ab869d0b12 0x84c2a688d10ff2 0xac44428219042a 0xc228802b0246) (w 0x4d45f186b2806f 0xac1ab8607006e 0x10201bc8850426 0x214010403b84de))) (q (q (w 0xec36581710043 0x84c015832f004a 0x1ee413c403b910a 0x58c3cf8acd07a6) (w 0xc4c3a487cb0f9e 0xc137803b0192 0x1fe42fc85e9110a 0xee091830f0566)) (q (w 0x18b401d85df0c65 0x48c15888850426 0x4d201bc0370056 0xd5c30380370082) (w 0xacc082403784de 0x9e43da8077159a 0x32401087b90f56 0x2cfc3af87df02e2))))) (q (q (q (q (w 0x85410987e704de 0x15410e86d70432 0x9bc2198b3f07a6 0x1f543f6878d004a) (w 0x17a41ab86071032 0xdc3fc85a90bf2 0x2dda01dc02b0006 0x67405e8149010a)) (q (w 0x241c58a86d70f66 0x39c3fc85f9065e 0x1e34012845110b6 0xec00180370fda) (w 0x177c03a40418242 0x48c25f82b10426 0xee01d802b0082 0x1e3401d81170e29))) (q (q (w 0x4043614037806e 0x1ab40b68601014a 0xbd402c87810f0a 0x8542a1403b8006) (w 0x27c06c8247026e 0x1294138827504b6 0x2d7459e81a70a96 0x1ce43c187810f0a)) (q (w 0x1fe42fc83570d3a 0x176436680f48083 0x7ec109821d0042 0x302021c2f50296) (w 0x10c16885c50fca 0x75c3fc85e904de 0x1534495803b0082 0x169417a802b004a)))) (q (q (q (w 0x1e8a021c003006e 0x52c2ac80f5007a 0x7ec1ab869d05ea 0x1f3202ac69f0302) (w 0x1541f687cb01ea 0x1562d282f50296 0x5c038819f0061 0x1d3c3eb87a3002f)) (q (w 0xacc3f288450a86 0xbd402a82d1056a 0x16940eb87f90bd2 0x24ac01d80410086) (w 0x14042c4854d0c72 0x169417a80250056 0xda018c003006e 0x8cc0c7403b902e))) (q (q (w 0xac4270869f0ace 0x2e9a020c5790aea 0xf9424e8515003e 0x14e4238847709b6) (w 0xc541ed40438082 0x2cf443083b10726 0x1561ab869d07da 0xf42e683f302dd)) (q (w 0x1543e5879f031a 0x8640c08233046a 0x7ec34f821d042a 0x248a02ac5a505ea) (w 0x18cc0ce84b30072 0xac4168862d0a86 0x9bc090804300aa 0x24641ab869d0a02))))))) (q (q (q (q (q (q (w 0x16940eb84810926 0x1a5415983be8073 0x145430d81fb093a 0x25c270819b0426) (w 0xc942c084d1060e 0xd5c34e808506fa 0x207a021c4931232 0x177c45a803d05c6)) (q (w 0x84c0c080e701e6 0x7ec34f875100aa 0x12042d282f50a02 0x1c2c37e8016807b) (w 0xadc15988450a86 0x227401e82d1056a 0x16401c80af0086 0xc4240803b03ae))) (q (q (w 0x52c012800101d2 0x162431c85a505ea 0xdc01587f90bd2 0x5e01b80350006) (w 0x1aea018c8530d85 0xc43a680db10a6 0x941ab832f0c0e 0x24bc38a4031802e)) (q (w 0x5c0128123056e 0x32a018c0310f1a 0x124c48c826f0082 0x11841f2854b0a72) (w 0x1240a5800300b2 0x49401280170062 0x5e01280170062 0x7bc10c82370575)))) (q (q (q (w 0x17e409184bf04e2 0x85441640318ff2 0xae428e403583a2 0x1ab409184bf0062) (w 0x1ce42ab802b0a02 0x153449581a70f06 0x5c3fc85e9006a 0xb400187870f0a)) (q (w 0x5c001826f08e6 0x12c405c895e8063 0xe61dd84be806f 0xc600b802b0062) (w 0x23c01082e90691 0x1f040b8805100fe 0x144c16c843501c6 0x84c101820715a2))) (q (q (w 0x2f4367870d0566 0x12fc0be81a7034a 0x2c54197874d0246 0xd5c30380e9120e) (w 0x1fe42fc882b0bd2 0x1534468823f0282 0xc00b80310056 0xc1378473005a)) (q (w 0x5c0158039002e 0x14ba018c8170043 0xbd4018823f063e 0x840a584630042) (w 0x9bc239802d0063 0x8a001c0170006 0x11743e987551262 0x8400184b10062))))) (q (q (q (q (w 0x1b02001c02b002e 0x18e43fc85f90036 0x13cc28b40178b12 0x863a686fe8037) (w 0x432011c6c70db1 0xdbc09e402b9312 0x417640318006 0xc40158031059a)) (q (w 0x1de444c84848003 0xdd4010402b86ae 0x1d8c000802b0eda 0xb3400183570c0e) (w 0x8600187948003 0xae16680030279 0x943ca80010049 0x211c24d40018006))) (q (q (w 0xad414981c48063 0x17dc556809b0566 0x1cac3928649043e 0xc941af80310e5e) (w 0x124c0e588a711d6 0xb3c004812714ee 0x100423a823d0002 0xee14e80008063)) (q (w 0x14c403684d514c9 0x8843bb8761030e 0x65c01880090076 0x2f0a018c001059e) (w 0x1f142cc86f5018e 0x49c20082490e5e 0x41678009030e 0xd0c0c486ae807b)))) (q (q (q (w 0x28c4355800b03f2 0xf420d87f71332 0x416780090062 0x6b406f82808017) (w 0x232c0238b1716c2 0x4ec33f82550686 0xb3c004806f0492 0xf600580010062)) (q (w 0x41678009030d 0x10c01e80268087 0x1ff4005c00b0062 0x1fa2005c00b1312) (w 0x9243ed87e302d6 0x1fe448c85e900ba 0x2c00085570926 0xad405140278802))) (q (q (w 0x75c03985430566 0x5ec302821f0bee 0x44c008873b0ca6 0x24001837b0e82) (w 0x1e22008c4730002 0x156a018c001053a 0x8cc14e8ba309de 0x4401884730bd6)) (q (w 0x9c00582cf0002 0x4414e872e8023 0x14a008c001004e 0x9e00084511462) (w 0x9243ed836b0f89 0x17420080f7004e 0x44a013c7f90bd2 0x1fa403984ef06f6)))))) (q (q (q (q (q (w 0x17401380310076 0x2400187f90bd2 0xb3c00580110002 0x93c1d781648023) (w 0x62c0c48402804f 0x1174004837b004e 0x4600882ec804f 0x2ae436989c70441)) (q (w 0x1fa433f837b0f8a 0xb3c00487890276 0x924008800b0002 0x26243fe800b85da) (w 0x11d4044800b8016 0x2cdc13040118002 0x15fa018c3e5024e 0xc2c27b88870aa2))) (q (q (w 0xc4424806114be 0x4419786c30c06 0x4005800d07ca 0x31c130403186c6) (w 0xee1f281270de6 0xc9406384170de1 0xf940938a6504c2 0xd8c000800b001a)) (q (w 0x34008803b03ae 0xc41b180010016 0x3455a80608063 0xee1b180010016) (w 0x6a018c0310022 0x215c587401b86c6 0x6c22880a71332 0xc401ec4b11472)))) (q (q (q (w 0xc600582cf0002 0x10e000804b0015 0x10c23985930fb9 0xd8c0068027154e) (w 0x9e0058001059e 0x20416740438062 0xc4000800b0086 0x4600880268063)) (q (w 0xec1a686b513e5 0x4005881d09c2 0x4439681d70e56 0x4601380310e3a) (w 0x4008803d0101 0x4fa008c00b059e 0x8b2018c3631422 0xf4018403b8122))) (q (q (w 0x277c14483ce8063 0xc41b1800d08c6 0xb3c004800b0022 0x4167803d0002) (w 0x9e01380318016 0x2a740458a63009d 0x2444ba8285035a 0xd6c1be807d08c6)) (q (w 0x26d44af81611262 0xc401388570066 0x4400082cf0012 0x26243fe80098016) (w 0x2e01580098012 0x19b2008c04b0001 0x14c40de82d709c2 0xb423384730216))))) (q (q (q (q (w 0x41b180870052 0xc3b98b2f0ec6 0x24166800b0022 0x2600180090f2a) (w 0x24001800f0e35 0x2400282ec8017 0x1605d802b0016 0x2e46e80790045)) (q (w 0x12008c7fd0009 0xdbc16680111312 0x3a002c003000a 0x10bc054400f8012) (w 0x16242d380091776 0x23740db850c8023 0x16242d380790016 0x16242d385210022))) (q (q (w 0x26093800f0012 0x1404251816b0e59 0x1c5c38e8557000a 0x124c48c872b0e52) (w 0x2e004802508ea 0x14007c1ff01c5 0x2e004800b004a 0x2c002885701c5)) (q (w 0x2626c8009004a 0x134c1a981f10749 0x1dcc597856701de 0xa0c2d884a30f76) (w 0xd5c2aa86070ce6 0x842ab850108ea 0x243b787350ec6 0x2e00180050002)))) (q (q (q (w 0x400584b102e5 0xb340018029000a 0x2034000400b8012 0x102002c0050016) (w 0x1dcc2aa867308ba 0x1d8c0058001000a 0x600482cd0006 0xaf40004003851a)) (q (w 0x262138000800b 0x2005c11b0001 0x44400040118232 0x8e15780008043) (w 0x2012c2c10001 0xb2c00040278592 0xb615580008057 0x2018c2ad0001))) (q (q (w 0xa840004033853e 0x10651f8000807b 0x2021ca1b0001 0x2af40004047854e) (w 0x12e48780008093 0x2027c6710001 0x15c00040518dba 0x15615f800080a7)) (q (w 0x202bc9e30001 0xc01f4001947a 0x2843dd85288007 0x1cca01fc0cd013e) (w 0x2c0c94059910a 0x21bc5a1400b8022 0xc09c40118e5e 0x5437840038a56)))))))) (q (q (q (q (q (w 0x1caa02dc36f02aa 0x21ec433805b002a 0xd5c2aa854d0c0e 0x8cc011401586de) (w 0x219c5a180c880b7 0x21bc3ba872f0a9a 0x15ea030c4d90492 0x11d447f84eb007a)) (q (w 0x2cb4295403d80c2 0x69c442820700cb 0x9041d64069967e 0x1f64568806b84e2) (w 0xe0439e406d8ea6 0xbc423d83250476 0x11a410b8535060e 0x20b4031807900da))) (q (q (w 0x2dc2aa887b0bc2 0x4da036c54d10ce 0x34c10c853508f6 0x14ac3748003007e) (w 0x2dc46885890b4e 0xe0bf854d10ce 0xc037c205097d 0x842036c06d0007)) (q (w 0x2b440698137075a 0x22140da82750482 0x1f9c3f08b3b04e2 0x2dc036874f0fae) (w 0x155443d80e900d2 0x15ea034c54d10ce 0x181c40e84e10dca 0x80c3c5407186ae)))) (q (q (q (w 0x1cc4b0848880e7 0x155433087bb0ff2 0x1dcc038878b0ee2 0x1a63fc80690ee2) (w 0x9c415881cd00b5 0x1cb409181a700e2 0x219c034872b0e36 0xf6030803d0a9a)) (q (w 0x16e36886031639 0x16c40e84e10a31 0x178441680670426 0x155443d81a70006) (w 0x147c30186ce8007 0x1fe407480031676 0xd4c13981448007 0x84440e83070352))) (q (q (w 0x102a02dc55510f6 0x80c10b84af05f6 0xccc10c821500b6 0x112c03c84bf013a) (w 0x1eec3b98087058a 0xc39a87710052 0x155433085570a02 0xc0748b408007)) (q (w 0x18401e85570032 0x35c0d381148007 0x1c00182f506de 0x3ac17a40078006) (w 0x1cac2a6886706de 0x642001c003000e 0x1cba003c0030082 0xd5c30380071066))))) (q (q (q (w 0xf60d38542800f 0x1062aa887b0419 0x1e00389f70005 0x1aa02dc0cd0a21) (w 0x12fc5688065040e 0x1534433800304ae 0x18639587d70e9e 0x734011823304e1)) (q (w 0x69c2a68867007a 0x7409b403d800a 0x9c413a823b0482 0x1c5c394872d042e) (w 0x69c01e821900da 0x219c001825700c2 0x5a201ec0070a9a 0x14ac0ec81d1007e))) (q (w 0x155443d8041041e 0x85a020c54d11a2 0xc9417884d300e6 0x18c410837d06fe) (w 0x19cc3fc82570082 0x1c6c3b8876f0aaa 0x20c7730f76 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1999029),(1,8486322028005226135667),(2,1548469),(3,71032878224375374343462944),(4,98415552807026),(5,120408671215750),(6,1121528812863610958),(7,1121528808970534942),(8,767595368392434664095450062903),(9,1040430481513177223),(10,69519949954315978449698849),(11,8522940745993075220505),(12,16175161376),(13,136905372819663),(15,8892371093803075444918),(16,14698127515),(17,103366039781530),(18,1548445),(19,183),(20,119309226369078),(21,159),(22,1466523),(23,9187280252119097729046),(24,1400987),(25,1548467),(26,1360145918250639405),(27,1121528813870399670),(28,136905372786720),(29,797231703320174735),(30,69519949954337419060240416),(31,916146359717950851494646571027),(32,4746653354685365379582387372294176),(33,1933467),(34,8671010166567827783815),(35,124259512524914),(36,6973688968326947758134),(37,14698561683),(38,1080963973643952151),(39,15168086130),(40,14698045554),(41,1008893187882836001),(42,15235260584),(43,1999005),(44,1116979572227964958),(45,11437499269896189763603),(46,20268843043),(47,111611974123661),(52,5030634339535196587915228756574239),(54,4746653354682930161633691783397407),(55,2885943311),(74,247724370334834713),(86,12215107607),(91,1396179110094872614),(95,8486322015908114587678),(100,1491030),(110,1396172515172605977),(112,136350045495326),(116,1974445),(142,8892393559567027068960),(145,491552),(149,74053643237902006667591820),(156,1288047087694594062),(158,131953609588768),(166,1823976541990764550),(171,436899197472727065),(180,31133529438102815655477258),(195,129207314800774),(198,14905419600110310195234),(200,1117024661197291551),(227,127006882013353),(242,128654404575370),(251,15772434605),(261,166033839439910),(267,517972787932479526),(285,284758551601791832739608313890),(292,925728),(293,16644833369),(304,8080070268882895757334),(307,16711876722),(337,26599578134303431016497166),(338,47832447057951),(354,43432857034778),(365,21475229728),(369,986400482003206258),(374,131951998795806),(378,704545),(380,16711647346),(390,1396146124343132175),(393,66526963752992),(395,9150670538033914617971),(409,58830448975883),(414,156547503123621811077211596800599508926496),(427,413),(430,136355616964813),(434,15100788769),(439,12214255649),(445,14698537099),(481,544983388365463574),(493,1540279456911474758),(515,16644833497),(524,134154512908402),(525,129208120270962),(549,43432857034774),(552,15705333875),(557,19109721485375612037220243545558081558),(569,15705358563),(570,15436898419),(577,175938035605536),(595,846816880043695580120248672326),(606,136355617005785),(620,1294369),(626,74962293200719308108980422),(634,1080990366620844054),(661,17594266599438),(678,420),(682,424),(686,124259109585010),(687,17594266632214),(696,15772377295),(708,428),(723,3514655),(751,132506654941360),(753,1085491219483164848),(756,3547439),(760,3383607),(764,3547447),(773,120410818887794),(777,124256962101362),(796,3514711),(811,1482931),(816,3481959),(817,1080977170870697999),(819,12147990642),(908,98968060395688),(913,8671010155020405497970),(923,819735405792378934),(931,15201202550773159034905),(958,1116979574979878942),(984,1080950781652107279),(989,8634112154473641828406),(1020,432),(1022,15033679905),(1040,927841589400092687),(1042,12214067223),(1045,3547423),(1049,21475762208),(1055,108203325485551235583762470),(1075,3449143),(1083,120410416455834),(1085,3481903),(1098,810742502202261534),(1101,1117015865104736310),(1123,132505715417264),(1128,3449203),(1151,132506923581610),(1174,13892804747),(1188,819734300642762767),(1220,1843233),(1250,1058470171474780360),(1251,15100780689),(1253,1085497260689260576),(1275,16175161525),(1292,127008761258150),(1302,8855419025868774957083),(1316,1121528814138753193),(1330,126458401513674),(1339,129207784562827),(1365,16711647413),(1384,1819509228529131554),(1395,136355885293768),(1407,1040455772025569414),(1439,1117019163639873575),(1440,1085462078800461854),(1451,126454441230369),(1463,127007485730951),(1486,13208386729564038815799),(1492,16175161520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x5340b4801d0919 0x14ac09c803f0666 0x155433085890b4e 0x123201fc54d11a2) (w 0xfc10382050476 0x1dcc020821515a2 0x1dbc3b8871b0f76 0x1554330803d0e6a)) (q (w 0x1e0018257000e 0x9b4231805303c9 0x27dc32b80010046 0x52c0018199000a) (w 0x16c0a64001800e 0x12840c682fd0e66 0x76441f805d08f6 0x82c5ce8035042e))) (q (q (w 0x2aac0d38011002a 0x1984433800516ae 0x42aa854d10f6 0x95c00382f506de) (w 0xc447f40018006 0x35c064400388ea 0x39c008c55f000f 0x120c39740158002)) (q (w 0x541ab86071066 0x4001813c802b 0x8ec10b4003802a 0x1bc40d3806c802b) (w 0x8e073855f018a 0xc60d3806f0029 0x9d4120801d0299 0xc41078ad104e2)))) (q (q (q (w 0x1fe42fc85e9016e 0x69c10b801503b2 0x1cac38b87290e5a 0x5600180010046) (w 0xd2c18b83050015 0xd741bf837d000a 0x1dd40068069125a 0xb143b380290492)) (q (w 0x4073813900c6 0x1c6c00187f91056 0x271c3e84001802a 0xb6a001ca2d08b6) (w 0x17e40088133061a 0x161ab87f90c0e 0xd5c30388330de9 0x14aa005c52b018a))) (q (q (w 0x160028007800e 0xc5c44a400d85da 0x11440ce8495096a 0x1fe42fc80ad04ea) (w 0x84c2ef81230562 0x3a4228803700b2 0x160068001000a 0x1438d80ad0a55)) (q (w 0xe4c0258736801b 0xbc425383db06f6 0x2dbc22f837f1136 0x25240318451006e) (w 0x3242c486390e36 0xa4000800d1042 0x16002813d000a 0x56176800d8032))))) (q (q (q (q (w 0x5200ec045030d 0x198a005c00d0016 0x2e006800b0492 0xd8c24080030021) (w 0x1ec43e2875701ae 0x1c031801d0492 0x400280c90036 0x52001c00b002a)) (q (w 0x1400c80030322 0x292402a857a8007 0x9243ba84eb006e 0x40018029000a) (w 0x1d9c412844a800f 0x226a005c0030e36 0x3606482a308be 0x226c19e80490af5))) (q (q (w 0x4606487350eda 0x1dac1ce80ad0019 0x1c38d80050ae2 0xc014800b0192) (w 0x13ac22f8010801b 0x743b582490eea 0x2c1b1800d00c6 0x13240018029000e)) (q (w 0x9c0008481000a 0x43fe89890003 0xa943b340018056 0xe06480ad0896) (w 0xc4c5a040058ffa 0x324124872f01d2 0x163fe80050e4e 0xe00283650005)))) (q (q (q (w 0x2fc00780170e65 0x1cbc00787330efa 0x1c8400080c90492 0xc1b2871b0db6) (w 0xe0158027000a 0x16124804d09e9 0x2bfa003c03305f1 0x27141818a190026)) (q (w 0x106c309855d03ee 0x322005c001004e 0xc243914005800a 0x29dc0fb80090e32) (w 0x420d800b009e 0x2401380048013 0x2cfc04a40058006 0x2ea44e582130ef2))) (q (q (w 0x474399400b89d6 0x1be2006c4eb0e4e 0x92c006800b1396 0x12f422f80c909d6) (w 0x9c00480050036 0x1c01740058006 0x2b4064826707ca 0xbb2003c001004e)) (q (w 0x9c064813d054a 0x182a005c0390013 0x417782e3005a 0x13dc0218876801b) (w 0x55c3b6400d801a 0x9c15286e10ed6 0x3c070871a801f 0x101c00f800d001f)))))) (q (q (q (w 0x9c00580090192 0x71c01d400d8006 0x4618188c706fe 0xf142bc80330831) (w 0x3a4008840915ce 0x2c006846308be 0x2e00480030002 0x1ccc3a385f101b9)) (q (w 0x98436d871b0e56 0x2c00480ad0192 0x3c003824b004e 0x3601380070192) (w 0x84333812b00ad 0x2440bc805f004a 0x178c028831b06fe 0x11c532840901d2))) (q (q (w 0xd74231847308be 0xc0008005001a 0x600480070016 0x3637083c30ef1) (w 0xa9436d83c30e65 0x427282f1001a 0x2b4004800b000e 0xc01380050192)) (w 0x2b09b2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h76 h95 h96 h97 h104 h107 h110 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1121 82),Z2261,Z3596⟩,⟨Z331,(R Z1391 u123 123),Z2594,Z3826⟩,⟨Z638,Z1769,Z2859,Z3945⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),Z4056⟩⟩,⟨⟨(R u65 Z118 65),(R u23 Z1192 23),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3665⟩,⟨(R u1 Z421 1),(R u95 Z1475 95),Z2654,Z3861⟩,⟨Z671,(R u98 Z1839 98),Z2922,Z3969⟩,⟨(R u23 Z924 23),Z2080,Z3331,Z4106⟩⟩,⟨⟨(R u1 Z212 1),Z1251,(R u63 Z2394 63),Z3737⟩,⟨Z516,(R u126 Z1536 126),Z2693,Z3901⟩,⟨(R u95 Z753 95),Z1893,(R Z2990 u62 62),(R Z3995 u107 107)⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z3463,Z4127⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3789⟩,⟨(R (R Z562 u76 76) u107 107),(R u34 (R u1 Z1668 1) 34),Z2753,(R Z3923 u76 76)⟩,⟨Z790,(R (R Z1955 u104 104) u110 110),Z3111,Z4014⟩,⟨Z1069,(R Z2195 u59 59),Z3538,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u23 Z1141 23),(R (R Z2273 u76 76) u107 107),Z3616⟩,⟨Z344,(R (R Z1443 u76 76) u96 96),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨Z648,Z1791,Z2878,Z3952⟩,⟨(R u82 (R u65 Z864 65) 82),Z2021,(R u63 (R u32 Z3271 32) 63),Z4061⟩⟩,⟨⟨(R u65 Z128 65),Z1224,(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨(R u65 Z446 65),(R u95 Z1484 95),Z2664,Z3875⟩,⟨(R Z721 u110 110),Z1855,(R (R Z2938 u59 59) u61 61),Z3973⟩,⟨(R u23 Z936 23),Z2096,Z3339,Z4111⟩⟩,⟨⟨(R u65 Z231 65),Z1265,(R u63 Z2401 63),Z3756⟩,⟨Z520,(R u127 (R u95 Z1592 95) 127),Z2700,Z3908⟩,⟨(R Z772 u111 111),(R Z1901 u97 97),Z2995,Z3999⟩,⟨(R u82 Z1011 82),(R u98 Z2152 98),Z3469,Z4131⟩⟩,⟨⟨Z309,(R u82 Z1329 82),Z2499,Z3799⟩,⟨Z620,(R u98 Z1735 98),(R Z2779 u62 62),(R (R Z3929 u76 76) u107 107)⟩,⟨Z795,Z1965,(R (R Z3118 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨(R u18 Z1077 18),Z2226,Z3543,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2283,Z3620⟩,⟨Z387,Z1453,Z2624,Z3840⟩,⟨Z654,(R u34 Z1800 34),(R Z2884 u55 55),Z3957⟩,⟨(R u82 Z902 82),Z2034,Z3317,(R Z4081 u107 107)⟩⟩,⟨⟨Z159,(R (R Z1233 u87 87) u96 96),Z2342,Z3716⟩,⟨(R u65 Z452 65),Z1500,Z2678,Z3883⟩,⟨Z729,Z1872,(R (R Z2960 u123 123) u125 125),Z3978⟩,⟨Z963,(R (R Z2111 u97 97) u107 107),Z3397,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),Z1280,Z2448,Z3763⟩,⟨Z528,(R u32 Z1620 32),(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨Z781,(R u34 Z1910 34),(R u126 Z3004 126),Z4006⟩,⟨(R u23 Z1027 23),Z2174,Z3489,Z4137⟩⟩,⟨⟨(R u23 Z316 23),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2525,Z3805⟩,⟨Z626,Z1746,(R u126 Z2787 126),(R Z3934 u76 76)⟩,⟨Z805,(R Z1982 u55 55),(R Z3123 u128 128),Z4044⟩,⟨(R u18 Z1089 18),Z2231,Z3572,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 (R u23 Z1187 23) 32),(R Z2297 u61 61),Z3641⟩,⟨(R Z404 u104 104),(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3849⟩,⟨Z663,(R u34 Z1811 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3962⟩,⟨(R u82 Z910 82),Z2070,Z3324,Z4097⟩⟩,⟨⟨(R u1 Z205 1),Z1242,(R u63 Z2385 63),Z3722⟩,⟨(R (R Z509 u66 66) u76 76),(R u32 Z1512 32),Z2682,(R Z3895 u76 76)⟩,⟨(R Z748 u31 31),Z1881,Z2965,Z3985⟩,⟨(R u18 Z974 18),(R u34 Z2119 34),Z3434,(R Z4121 u107 107)⟩⟩,⟨⟨Z287,(R u18 Z1293 18),Z2458,Z3774⟩,⟨Z532,(R u32 (R Z1630 u31 31) 32),(R (R Z2747 u119 119) u125 125),(R Z3918 u76 76)⟩,⟨(R u32 Z785 32),(R u34 Z1922 34),(R Z3092 u59 59),Z4010⟩,⟨(R u23 Z1039 23),Z2185,Z3496,Z4143⟩⟩,⟨⟨(R u23 Z320 23),(R u95 Z1368 95),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z632,Z1764,(R u126 Z2794 126),(R Z3938 u76 76)⟩,⟨(R (R Z824 u76 76) u96 96),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4048⟩,⟨(R u82 Z1109 82),Z2239,Z3579,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u23 Z1130 23),Z2266,Z3602⟩,⟨Z333,Z1424,Z2604,Z3828⟩,⟨Z640,Z1778,Z2871,Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4057⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1197 32),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3670⟩,⟨(R u1 Z423 1),(R u95 Z1476 95),Z2655,Z3864⟩,⟨Z700,(R Z1850 u104 104),(R (R Z2933 u59 59) u61 61),(R Z3970 u107 107)⟩,⟨Z926,Z2083,Z3333,Z4108⟩⟩,⟨⟨(R u1 Z213 1),Z1254,(R u63 Z2396 63),Z3739⟩,⟨Z517,(R u126 Z1545 126),(R Z2696 u114 114),Z3902⟩,⟨(R u95 Z756 95),Z1894,(R Z2991 u62 62),(R Z3996 u107 107)⟩,⟨(R u82 Z1007 82),(R u34 Z2135 34),Z3464,Z4128⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3792⟩,⟨(R Z588 u28 28),(R u34 (R u1 Z1669 1) 34),Z2756,(R Z3924 u76 76)⟩,⟨(R u32 Z791 32),Z1958,Z3112,Z4034⟩,⟨(R Z1070 u87 87),(R Z2196 u59 59),Z3539,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2274 u76 76) u107 107),Z3617⟩,⟨(R Z347 u87 87),(R (R Z1445 u76 76) u96 96),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z651,(R (R Z1794 u97 97) u107 107),(R Z2880 u55 55),Z3953⟩,⟨(R u82 (R u65 Z866 65) 82),Z2025,(R u63 Z3272 63),Z4062⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2330,Z3689⟩,⟨(R u65 Z447 65),(R u95 Z1485 95),Z2665,Z3880⟩,⟨(R Z722 u110 110),Z1860,Z2946,Z3975⟩,⟨Z941,Z2097,Z3341,Z4112⟩⟩,⟨⟨(R u65 Z232 65),Z1268,(R u63 Z2402 63),Z3758⟩,⟨Z522,(R u127 (R u95 Z1595 95) 127),Z2710,Z3909⟩,⟨Z777,(R Z1903 u97 97),(R u126 Z2997 126),Z4000⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3471,Z4133⟩⟩,⟨⟨(R u23 Z310 23),(R u82 Z1332 82),Z2511,Z3800⟩,⟨Z621,(R u98 Z1736 98),(R u126 Z2781 126),(R Z3930 u76 76)⟩,⟨(R u32 Z796 32),Z1973,(R (R Z3119 u123 123) u128 128),Z4040⟩,⟨(R u18 Z1081 18),Z2228,Z3553,Z4159⟩⟩⟩,⟨⟨⟨Z88,Z1182,Z2285,Z3632⟩,⟨(R Z401 u104 104),Z1455,(R (R Z2641 u119 119) u123 123),Z3841⟩,⟨Z657,(R u34 Z1801 34),Z2898,Z3958⟩,⟨(R u82 Z903 82),Z2064,Z3318,Z4083⟩⟩,⟨⟨Z173,Z1235,Z2344,Z3718⟩,⟨Z455,(R u32 Z1501 32),Z2679,Z3884⟩,⟨Z735,Z1874,(R (R Z2961 u123 123) u125 125),Z3979⟩,⟨(R Z964 u87 87),(R (R Z2112 u97 97) u107 107),Z3422,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1282,Z2450,Z3765⟩,⟨Z529,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨Z782,(R u34 Z1911 34),(R u126 Z3010 126),Z4007⟩,⟨Z1032,Z2177,Z3491,Z4138⟩⟩,⟨⟨(R u23 Z317 23),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3806⟩,⟨Z628,Z1751,(R u126 Z2788 126),(R Z3935 u76 76)⟩,⟨Z807,(R Z1983 u55 55),(R u126 Z3221 126),Z4045⟩,⟨(R u18 Z1094 18),Z2233,Z3574,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u23 Z1189 23),(R Z2299 u61 61),Z3642⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨Z664,(R u98 Z1827 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3964⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2074,Z3325,(R Z4103 u107 107)⟩⟩,⟨⟨(R u1 Z206 1),Z1245,(R u63 Z2388 63),Z3724⟩,⟨(R (R Z511 u66 66) u76 76),(R Z1525 u62 62),Z2690,Z3896⟩,⟨(R Z749 u31 31),Z1886,Z2968,Z3986⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),Z3445,(R Z4122 u107 107)⟩⟩,⟨⟨Z288,(R u18 Z1297 18),Z2459,Z3784⟩,⟨Z534,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R Z2748 u119 119) u125 125),(R Z3919 u76 76)⟩,⟨(R u32 Z787 32),(R u98 Z1937 98),(R (R Z3093 u28 28) u59 59),Z4011⟩,⟨Z1043,(R Z2191 u59 59),Z3500,Z4145⟩⟩,⟨⟨Z322,(R u95 Z1372 95),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z633,Z1765,Z2795,Z3940⟩,⟨Z830,(R (R Z2006 u104 104) u111 111),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4053⟩,⟨(R u82 Z1113 82),Z2240,Z3589,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u23 Z1132 23),(R (R Z2271 u76 76) u107 107),Z3613⟩,⟨Z335,Z1429,Z2610,Z3829⟩,⟨Z645,Z1779,Z2872,(R Z3950 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2016,(R u63 Z3269 63),Z4059⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1200 32),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3683⟩,⟨(R u1 Z424 1),Z1478,Z2656,Z3866⟩,⟨(R Z719 u110 110),Z1852,(R (R Z2934 u59 59) u61 61),Z3971⟩,⟨(R u23 Z934 23),Z2086,Z3335,Z4109⟩⟩,⟨⟨(R u65 Z226 65),Z1259,(R u63 Z2398 63),Z3742⟩,⟨Z518,(R u126 Z1546 126),(R Z2697 u114 114),Z3906⟩,⟨(R u95 Z758 95),Z1898,(R u126 Z2992 126),Z3997⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z3465,Z4129⟩⟩,⟨⟨(R u23 Z303 23),(R u82 Z1323 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3793⟩,⟨(R Z590 u28 28),(R u34 Z1719 34),Z2757,(R Z3926 u76 76)⟩,⟨(R u32 Z793 32),Z1959,Z3113,Z4036⟩,⟨(R Z1072 u87 87),Z2223,Z3540,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R u23 Z1153 23) u31 31) u55 55),Z2276,Z3618⟩,⟨Z363,Z1447,(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z652,(R (R Z1796 u97 97) u107 107),(R Z2881 u55 55),Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),Z2028,(R u63 (R u32 Z3273 32) 63),Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1229 u87 87) u96 96),Z2331,Z3704⟩,⟨(R u65 Z449 65),(R u95 Z1487 95),Z2670,Z3881⟩,⟨Z724,Z1866,Z2947,Z3976⟩,⟨Z952,Z2100,Z3382,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),Z1274,Z2435,Z3760⟩,⟨Z524,(R u127 (R u95 Z1598 95) 127),(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨Z778,Z1905,(R u126 Z2998 126),Z4003⟩,⟨Z1023,(R u98 Z2163 98),Z3473,Z4135⟩⟩,⟨⟨(R u23 Z314 23),(R u82 Z1334 82),Z2512,Z3801⟩,⟨Z622,(R u98 Z1739 98),Z2782,(R Z3931 u76 76)⟩,⟨(R u32 Z797 32),Z1976,(R (R Z3120 u123 123) u128 128),Z4041⟩,⟨(R u18 Z1083 18),Z2229,Z3559,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 (R u23 Z1184 23) 32),Z2289,Z3635⟩,⟨(R Z402 u104 104),Z1464,(R (R Z2642 u119 119) u123 123),Z3847⟩,⟨Z659,(R u34 Z1802 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3959⟩,⟨(R u82 Z906 82),Z2065,Z3319,Z4085⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1236,(R Z2354 u62 62),Z3719⟩,⟨Z460,(R u32 Z1502 32),Z2680,Z3885⟩,⟨Z739,Z1875,(R Z2963 u125 125),Z3983⟩,⟨Z970,(R (R Z2114 u97 97) u107 107),Z3428,(R Z4119 u107 107)⟩⟩,⟨⟨Z247,Z1286,Z2453,Z3771⟩,⟨Z530,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2732,Z3915⟩,⟨(R u32 Z783 32),(R u34 Z1916 34),(R Z3015 u114 114),Z4008⟩,⟨(R u23 Z1037 23),Z2179,Z3493,Z4139⟩⟩,⟨⟨Z318,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3808⟩,⟨Z630,Z1754,Z2789,(R Z3936 u76 76)⟩,⟨Z812,(R Z1984 u55 55),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4046⟩,⟨(R u82 Z1103 82),Z2235,Z3575,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 (R u23 Z1190 23) 32),(R Z2300 u61 61),Z3644⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),Z2647,Z3858⟩,⟨Z665,(R u98 Z1828 98),(R (R Z2911 u104 104) u128 128),Z3965⟩,⟨Z917,Z2076,Z3327,Z4104⟩⟩,⟨⟨(R u1 Z207 1),Z1247,(R u63 Z2390 63),Z3733⟩,⟨Z512,(R u126 Z1533 126),Z2691,Z3897⟩,⟨(R Z750 u31 31),Z1887,Z2969,Z3993⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3460,Z4124⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1305 18),Z2460,Z3786⟩,⟨Z550,(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),(R Z3920 u76 76)⟩,⟨Z788,(R u98 Z1938 98),(R (R Z3094 u28 28) u59 59),Z4012⟩,⟨Z1048,(R Z2193 u59 59),Z3524,Z4147⟩⟩,⟨⟨Z328,(R u95 Z1378 95),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨Z634,Z1766,(R u126 Z2799 126),Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u126 (R (R Z3228 u110 110) u125 125) 126),(R Z4054 u107 107)⟩,⟨(R u82 Z1115 82),Z2241,Z3591,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u23 Z1135 23),(R (R Z2272 u76 76) u107 107),Z3614⟩,⟨Z341,(R (R Z1441 u76 76) u96 96),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z646,Z1782,Z2875,Z3951⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,(R u63 Z3270 63),Z4060⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1202 32),(R (R Z2327 u110 110) u125 125),Z3684⟩,⟨(R u65 Z441 65),Z1479,Z2657,Z3868⟩,⟨(R Z720 u110 110),Z1854,(R (R Z2935 u59 59) u61 61),Z3972⟩,⟨(R u23 Z935 23),Z2089,Z3337,Z4110⟩⟩,⟨⟨(R u65 Z227 65),Z1260,(R u63 Z2399 63),Z3745⟩,⟨Z519,(R Z1547 u96 96),(R Z2699 u114 114),(R Z3907 u107 107)⟩,⟨(R u95 Z767 95),(R Z1900 u97 97),Z2994,Z3998⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3467,Z4130⟩⟩,⟨⟨(R u23 Z308 23),(R u82 Z1325 82),Z2488,Z3794⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2763,(R Z3928 u76 76)⟩,⟨(R u32 Z794 32),Z1962,Z3117,Z4038⟩,⟨Z1076,Z2224,Z3542,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2281,Z3619⟩,⟨Z377,Z1452,Z2623,Z3839⟩,⟨Z653,Z1799,(R Z2883 u55 55),Z3956⟩,⟨(R u82 Z901 82),Z2031,(R u63 (R u32 Z3274 32) 63),Z4079⟩⟩,⟨⟨Z146,(R (R Z1232 u87 87) u96 96),Z2333,Z3706⟩,⟨(R u65 Z450 65),(R Z1498 u125 125),Z2673,Z3882⟩,⟨Z726,Z1867,(R (R Z2959 u123 123) u125 125),Z3977⟩,⟨Z953,Z2109,Z3384,(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1277,Z2446,Z3762⟩,⟨Z525,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R u32 Z780 32),(R u34 Z1906 34),(R u126 Z3003 126),Z4005⟩,⟨(R u23 Z1025 23),Z2171,Z3488,Z4136⟩⟩,⟨⟨Z315,Z1341,Z2513,Z3803⟩,⟨Z624,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,(R Z3932 u76 76)⟩,⟨Z799,(R Z1979 u55 55),(R (R Z3122 u123 123) u128 128),Z4042⟩,⟨(R u18 Z1087 18),Z2230,Z3560,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u23 Z1186 23),Z2291,Z3639⟩,⟨(R Z403 u104 104),(R (R Z1469 u31 31) u61 61),(R Z2643 u119 119),Z3848⟩,⟨Z660,(R u34 Z1810 34),(R (R Z2907 u119 119) u128 128),Z3961⟩,⟨(R u82 Z907 82),Z2067,Z3321,Z4095⟩⟩,⟨⟨Z194,Z1239,(R Z2355 u62 62),Z3721⟩,⟨Z472,(R u32 Z1503 32),Z2681,Z3886⟩,⟨(R Z747 u31 31),Z1880,(R (R Z2964 u123 123) u125 125),Z3984⟩,⟨(R u18 Z971 18),Z2117,Z3432,(R Z4120 u107 107)⟩⟩,⟨⟨Z275,Z1288,Z2456,Z3773⟩,⟨Z531,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2736,Z3916⟩,⟨Z784,(R u34 Z1917 34),Z3071,Z4009⟩,⟨(R u23 Z1038 23),Z2183,Z3495,Z4141⟩⟩,⟨⟨(R u23 Z319 23),(R (R Z1367 u31 31) u59 59),(R (R Z2539 u97 97) u114 114),Z3809⟩,⟨Z631,Z1763,(R u126 Z2793 126),(R Z3937 u76 76)⟩,⟨Z818,Z1997,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4047⟩,⟨(R u82 Z1107 82),Z2236,Z3577,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 (R u23 Z1191 23) 32),(R Z2302 u61 61),Z3651⟩,⟨(R u1 Z420 1),(R u95 Z1474 95),Z2652,Z3860⟩,⟨Z670,(R u98 Z1829 98),Z2912,Z3967⟩,⟨(R u23 Z922 23),Z2077,Z3328,Z4105⟩⟩,⟨⟨(R u1 Z211 1),Z1248,(R u63 Z2392 63),Z3735⟩,⟨Z513,(R u126 Z1535 126),Z2692,Z3898⟩,⟨Z752,Z1892,Z2975,Z3994⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3462,Z4125⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1306 18),(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3787⟩,⟨(R (R Z560 u76 76) u107 107),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),(R Z3921 u76 76)⟩,⟨(R u32 Z789 32),(R u98 Z1950 98),(R (R Z3096 u28 28) u59 59),Z4013⟩,⟨Z1059,(R Z2194 u59 59),Z3536,Z4149⟩⟩,⟨⟨Z330,(R u95 Z1384 95),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z637,Z1768,(R Z2802 u114 114),Z3944⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4055⟩,⟨(R u82 Z1120 82),Z2242,Z3594,(R u82 Z1120 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
