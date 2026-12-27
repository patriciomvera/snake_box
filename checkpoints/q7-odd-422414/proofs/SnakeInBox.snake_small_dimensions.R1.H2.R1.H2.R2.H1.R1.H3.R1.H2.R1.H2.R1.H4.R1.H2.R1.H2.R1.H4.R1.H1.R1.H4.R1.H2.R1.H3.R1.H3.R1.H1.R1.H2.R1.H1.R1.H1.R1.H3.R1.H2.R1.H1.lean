import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2087674 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15637749897) (lf 1777753) (lf 3178821)) (node (lf 711647915559436422) (lf 1089973376620322978) (lf 1843297) (lf 85771570872336)) (node (lf 48932092846101) (lf 139100906021037) (lf 15906726093) (lf 138549069316126)) (node (lf 53328528793617) (lf 15906480331) (lf 139104664527069) (lf 737358))) (node (node (lf 13355835527) (lf 4094009387) (lf 136904298930391) (lf 3293529)) (node (lf 10403094675) (lf 100617327796375) (lf 1089997568963535010) (lf 85772107743256)) (node (lf 50029859659787) (lf 1679561) (lf 15839592656) (lf 15704809578)) (node (lf 123705863938201) (lf 12396576851988690042896) (lf 3350935) (lf 136353804124246))) (node (node (lf 2885787659) (lf 15906218125) (lf 51133398278171) (lf 3309923)) (node (lf 47830433718291) (lf 101717107875993) (lf 127008828350631) (lf 133051108442136)) (node (lf 121506840682651) (lf 126457260597382) (lf 134156727763122) (lf 128655075131446)) (node (lf 1417385) (lf 133055269994707) (lf 3408159) (lf 138553498501216))) (node (node (lf 42333143965709) (lf 11879653521) (lf 105181121531399715324264476) (lf 3375481)) (node (lf 87421443301511) (lf 103366643826858) (lf 9150634525732254580904) (lf 133051376877596)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 1693419988130267224) (lf 639040)) (node (lf 8486322021408760414342) (lf 14564368533) (lf 3408183) (lf 138554169589866)))) (node (node (node (lf 1204363) (lf 11611234443) (lf 66526963769431) (lf 3342661)) (node (lf 7674638256168252850316) (lf 7852204085) (lf 1585320401054597152) (lf 102264245534736)) (node (lf 119309428007049) (lf 138551150198956) (lf 16980484301) (lf 1335360)) (node (lf 53328528777241) (lf 15906611405) (lf 139104597410012) (lf 15435874382))) (node (node (lf 7305658333200028598407) (lf 3288702989) (lf 136903762043033) (lf 3490139)) (node (lf 14161207443) (lf 100617260679318) (lf 893029) (lf 100065759117336)) (node (lf 102815008792731) (lf 1876173) (lf 15570960560) (lf 16912449571)) (node (lf 319523) (lf 14027399313) (lf 3383707) (lf 1876058))) (node (node (lf 2885902347) (lf 11879637135) (lf 1558295504352788506) (lf 3244397)) (node (lf 47830433718279) (lf 101717040758936) (lf 127008761233574) (lf 10469269532)) (node (lf 121508719730829) (lf 7047094345) (lf 66528306159701) (lf 12482773050)) (node (lf 1368103) (lf 5973385299) (lf 3178789) (lf 16241279077))) (node (node (lf 112710479126669) (lf 11879653521) (lf 123709890863261) (lf 3506553)) (node (lf 118209782161559) (lf 1548349) (lf 7315742763) (lf 100066161770526)) (node (lf 10671579279) (lf 58829979639883) (lf 136905641238745) (lf 1876032)) (node (lf 3288670217) (lf 9003002018649834406036) (lf 3359035) (lf 3288670217)))) (node (node (node (lf 1006706695) (lf 129204227498123) (lf 66526963769429) (lf 3211601)) (node (lf 1543675923) (lf 11437233557518980268054) (lf 15101272273) (lf 9664413712)) (node (lf 7969822190145161576584) (lf 1441187618913386528) (lf 9298226494919463764140) (lf 14362001443)) (node (lf 35736342700049) (lf 5436465223) (lf 1139544861982818492) (lf 16912449614))) (node (node (lf 92919001391241) (lf 12684992683) (lf 136904298930377) (lf 3318163)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 1941733) (lf 10201186328)) (node (lf 102815008776331) (lf 47834058006599) (lf 1666395641519816754) (lf 12214362166)) (node (lf 1368227) (lf 63228026200147) (lf 3424537) (lf 16643981402))) (node (node (lf 10403029131) (lf 11812552846) (lf 68725987057755) (lf 3359091)) (node (lf 47832446984211) (lf 33539064487963) (lf 15638257865) (lf 10469507100)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 139104664576213) (lf 123157785346106)) (node (lf 15503532199) (lf 5973385237) (lf 3326245) (lf 16912449637))) (node (node (lf 43432789811215) (lf 92484965266054652776169490) (lf 1135030266232471756) (lf 3375485)) (node (lf 118209782210711) (lf 68723839311931) (lf 129758144512202) (lf 117658348077086)) (node (lf 18144022470681) (lf 1679437) (lf 136905574121656) (lf 16643981376)) (node (lf 12416524455) (lf 1540279456911376406) (lf 3522875) (lf 12416524455)))) (node (node (node (lf 9597689991) (lf 129205167022219) (lf 123709622509781) (lf 3408215)) (node (lf 1812127763) (lf 1396146124410372118) (lf 1859683) (lf 128652524994576)) (node (lf 50029859676187) (lf 680003) (lf 15906709713) (lf 15033172003)) (node (lf 88521357631641) (lf 5302181903) (lf 3260675) (lf 15369683030))) (node (node (lf 900812294115631238) (lf 11879686285) (lf 9150593986187843240136) (lf 3490145)) (node (lf 117108525703317) (lf 66524816023605) (lf 7047274535) (lf 10201374744)) (node (lf 837756402512576650) (lf 127008023060679) (lf 134706483716275) (lf 123157516910646)) (node (lf 368681) (lf 102157552558725185994768402) (lf 3391773) (lf 126458870415456))) (node (node (lf 13624270987) (lf 35737416605713) (lf 68725718605853) (lf 3539315)) (node (lf 47832446984199) (lf 1414162721943142426) (lf 16712016073) (lf 123155772080156)) (node (lf 1288047087694594070) (lf 14027399305) (lf 1117027414004498644) (lf 128655343566906)) (node (lf 12282290311) (lf 14832804051) (lf 3326251) (lf 136354877866086))) (node (node (lf 9731956871) (lf 133603213631667) (lf 1843415) (lf 3506557)) (node (lf 7896026205551489900678) (lf 35738221912093) (lf 129207784521898) (lf 126454441230366)) (node (lf 18144022437905) (lf 7315628109) (lf 1711436585663037532) (lf 15033172035)) (node (lf 11879653513) (lf 14564384967) (lf 3440961) (lf 11879653513))))) (node (node (node (node (lf 1138823) (lf 1400875) (lf 53332287348821) (lf 3195205)) (node (lf 44533509398543) (lf 1089971177395601554) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 84628054252200188107210772) (lf 139100906021021) (lf 15906726061) (lf 12214255651)) (node (lf 53330676293663) (lf 14832771277) (lf 139104664527037) (lf 15033172046))) (node (node (lf 11208417415) (lf 3020251149) (lf 123709622509721) (lf 3359067)) (node (lf 12013707411) (lf 101167352135846) (lf 1089999767986790562) (lf 86871619387416)) (node (lf 50031738740763) (lf 1745097) (lf 15839592624) (lf 16241680498)) (node (lf 123705863938193) (lf 15101206733) (lf 3449251) (lf 138552827412566))) (node (node (lf 1812062219) (lf 8707709976289488486540) (lf 1558296054712647754) (lf 3342691)) (node (lf 17044108140551) (lf 136901614297257) (lf 127558852821190) (lf 136349643374616)) (node (lf 103914386186389) (lf 126458200121478) (lf 133605831098546) (lf 133053121708086)) (node (lf 1876137) (lf 117661972979858) (lf 3440927) (lf 15436914790))) (node (node (lf 86321394720907) (lf 1450153) (lf 139103322218709) (lf 3408249)) (node (lf 100615985504407) (lf 103366643826842) (lf 1925227) (lf 136349911810076)) (node (lf 10805829783) (lf 1663051) (lf 1693419988130267192) (lf 14362001472)) (node (lf 1384489) (lf 16443482325) (lf 3424567) (lf 136355683172466)))) (node (node (node (lf 1335435) (lf 15772000427) (lf 53332287348761) (lf 3342663)) (node (lf 7674638256168252850312) (lf 4094074901) (lf 15101305049) (lf 9664200720)) (node (lf 6789122479188201341064) (lf 138551150084252) (lf 16980484269) (lf 1335363)) (node (lf 35736342732817) (lf 14832738445) (lf 139104597409980) (lf 15704342606))) (node (node (lf 84122371432583) (lf 7315267629) (lf 136904298930389) (lf 3539291)) (node (lf 12013756563) (lf 1515577) (lf 958565) (lf 102264782405656)) (node (lf 102814874558611) (lf 1876181) (lf 1990771) (lf 16912769148)) (node (lf 352291) (lf 15101206673) (lf 3244303) (lf 15435874394))) (node (node (lf 5033385995) (lf 11476983951) (lf 1810525) (lf 3309933)) (node (lf 47832447000599) (lf 136351858475176) (lf 1908841) (lf 10940022812)) (node (lf 6936696433977169445004) (lf 5436416009) (lf 112434676543674628493180980) (lf 12482887738)) (node (lf 10847144904496058220550) (lf 6241820755) (lf 3227941) (lf 16242221170))) (node (node (lf 918828891648401546) (lf 1466419) (lf 139103322218653) (lf 3539321)) (node (lf 100615985488019) (lf 35738222026805) (lf 7181459531) (lf 102265185058846)) (node (lf 10671546511) (lf 50033081278475) (lf 136905641238713) (lf 15435874368)) (node (lf 7046897705) (lf 1761367) (lf 3391803) (lf 7046897705)))) (node (node (node (lf 2617319431) (lf 12550758539) (lf 66526963769417) (lf 3162451)) (node (lf 1812111379) (lf 1396146674501828646) (lf 15101206689) (lf 123154966773776)) (node (lf 7969822190145161560200) (lf 1441187618644951072) (lf 876647) (lf 14362632278)) (node (lf 53328528744465) (lf 5436465167) (lf 3162371) (lf 14362034262))) (node (node (lf 110511187435657) (lf 11611234445) (lf 123709622395033) (lf 3375457)) (node (lf 1220629) (lf 66524816023607) (lf 2007269) (lf 117657945423896)) (node (lf 711654513434574986) (lf 56630687948871) (lf 1666395641519685682) (lf 12214452278)) (node (lf 1400995) (lf 63228026216531) (lf 3490073) (lf 16912449626))) (node (node (lf 11476770955) (lf 11812520078) (lf 53332555816989) (lf 3391859)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 15638257833) (lf 10469621788)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 139104933028053) (lf 12483076154)) (node (lf 100616656707719) (lf 6241820693) (lf 3162407) (lf 16913309820))) (node (node (lf 43432789794827) (lf 92487031301390908245950482) (lf 1008927826794610844) (lf 3391869)) (node (lf 118209782145159) (lf 68723570860061) (lf 129758144512170) (lf 10603937822)) (node (lf 18144022470673) (lf 5436448843) (lf 136905573990584) (lf 16912449600)) (node (lf 11342766217) (lf 1540278906820018198) (lf 3350935) (lf 11342766217)))) (node (node (node (lf 11208302727) (lf 8633913990596238000266) (lf 136903762043093) (lf 3424599)) (node (lf 3422773267) (lf 101717107957927) (lf 106993846205060452603936802) (lf 133050571571216)) (node (lf 50031738724379) (lf 811075) (lf 15906709681) (lf 15033720928)) (node (lf 88521357631633) (lf 1712209) (lf 3285391) (lf 126458199326806))) (node (node (lf 900812294652502150) (lf 15906250925) (lf 8265118743802991411352) (lf 3514795)) (node (lf 116558702747794) (lf 35737953443865) (lf 6913024071) (lf 15369175064)) (node (lf 1286173) (lf 127008023044231) (lf 134706483585203) (lf 12214640694)) (node (lf 10773348927599370633250) (lf 102158438002440724053245970) (lf 3490077) (lf 128657893703776))) (node (node (lf 11476885643) (lf 35737416572945) (lf 68725987057749) (lf 3309941)) (node (lf 87421443301523) (lf 103916399648939) (lf 16712016041) (lf 15369207836)) (node (lf 1288047087694594062) (lf 15638143177) (lf 1135041812513980628) (lf 133053390143546)) (node (lf 15503646887) (lf 16443416787) (lf 3162419) (lf 138553901154406))) (node (node (lf 10671497359) (lf 133602945163411) (lf 1843359) (lf 3539325)) (node (lf 7896026205551422750854) (lf 68723839311917) (lf 1941613) (lf 128653464518686)) (node (lf 35736342749209) (lf 7315496973) (lf 1711436585663037500) (lf 15435874371)) (node (lf 15637815465) (lf 14430134471) (lf 3506497) (lf 15637815465))))) (node (node (node (node (lf 1204359) (lf 10994736873683535806474) (lf 48934106603545) (lf 3227973)) (node (lf 114908697059465) (lf 1089973376418857106) (lf 1585320401323098144) (lf 10939924496)) (node (lf 84628054252200188107210760) (lf 139100905906333) (lf 139104127639757) (lf 12215148598)) (node (lf 18143888220177) (lf 15906513101) (lf 139104664395965) (lf 827470))) (node (node (lf 13355901063) (lf 7315234859) (lf 136903762043081) (lf 3391835)) (node (lf 10403111059) (lf 101167352135830) (lf 827491) (lf 10200834072)) (node (lf 87421711769747) (lf 1876169) (lf 129757943038128) (lf 16643981347)) (node (lf 123705863905425) (lf 14027432081) (lf 3514795) (lf 15033172058))) (node (node (lf 2885804043) (lf 11879669927) (lf 1558296054712647706) (lf 3309929)) (node (lf 30238650343447) (lf 136901614297241) (lf 127558852821158) (lf 138548666662936)) (node (lf 121506572230805) (lf 1646665) (lf 2007157) (lf 136351656640566)) (node (lf 1876141) (lf 133055269986450) (lf 3490079) (lf 15704342629))) (node (node (lf 95118293049483) (lf 1450129) (lf 123709890928797) (lf 3424633)) (node (lf 100615582834823) (lf 103366643761306) (lf 7315742819) (lf 138548935098396)) (node (lf 10805829775) (lf 50033081294923) (lf 1693419988130136120) (lf 737344)) (node (lf 3288670247) (lf 14832803989) (lf 3506487) (lf 138555109113976)))) (node (node (node (lf 1335443) (lf 102815948431499) (lf 48934106505241) (lf 3162443)) (node (lf 7674638256168252833928) (lf 7852171285) (lf 15101305041) (lf 9664315408)) (node (lf 7969714099905612644488) (lf 1441187618913452080) (lf 15906480301) (lf 639011)) (node (lf 53328528777233) (lf 15906480269) (lf 139104597278908) (lf 16241279054))) (node (node (lf 92919001325703) (lf 7315234829) (lf 123709622493337) (lf 3178845)) (node (lf 14161240211) (lf 35737953558581) (lf 1876195) (lf 10201071640)) (node (lf 102814874558603) (lf 125358554317000) (lf 64329148424243) (lf 102266795671606)) (node (lf 417827) (lf 1008921229187940496) (lf 3277077) (lf 15704342618))) (node (node (lf 5033517067) (lf 11812552870) (lf 53332555817045) (lf 3342701)) (node (lf 30238650327059) (lf 136351858360472) (lf 13282128667113555558440) (lf 100066027552796)) (node (lf 8117288054694580748428) (lf 7047159881) (lf 139104933028083) (lf 117660227125306)) (node (lf 12282306727) (lf 6241853525) (lf 3260709) (lf 16643981413))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 139103053717661) (lf 3187075)) (node (lf 118209782145171) (lf 35738222026797) (lf 7181262891) (lf 10603724830)) (node (lf 720663361889681550) (lf 99740291179273090748661770) (lf 136905641107641) (lf 15704342592)) (node (lf 7046766601) (lf 1540279456911474758) (lf 3440955) (lf 7046766601)))) (node (node (node (lf 2617434119) (lf 15772115115) (lf 66526963769369) (lf 3342675)) (node (lf 3422724115) (lf 1396146674501828630) (lf 123709890896033) (lf 15369109520)) (node (lf 1269787) (lf 581699) (lf 876623) (lf 737315)) (node (lf 53330676293657) (lf 5302214727) (lf 3187075) (lf 123159664394326))) (node (node (lf 110512261177481) (lf 15906218155) (lf 136904298930329) (lf 3408225)) (node (lf 10182981059645284720658) (lf 66524279136281) (lf 1892455) (lf 10201284632)) (node (lf 837756402579759250) (lf 47834057990151) (lf 1666395090623021106) (lf 117659958689846)) (node (lf 1466531) (lf 50033618214931) (lf 3522841) (lf 15033213024))) (node (node (lf 10403045515) (lf 11409866894) (lf 68725718605909) (lf 3424627)) (node (lf 47830836371463) (lf 1414163272303001626) (lf 136904835915977) (lf 117658213859356)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 9298276040563618513108) (lf 15369453626)) (node (lf 127005875314855) (lf 7852433429) (lf 3309863) (lf 128658296356966))) (node (node (lf 9961593089371192508422) (lf 92487031319405306755432466) (lf 1135030266232471708) (lf 3416479)) (node (lf 7895918115861830975622) (lf 35738221977629) (lf 129758144315562) (lf 123155906297886)) (node (lf 35736342749213) (lf 6241755211) (lf 136904768684216) (lf 639043)) (node (lf 15637749927) (lf 14564384979) (lf 3375425) (lf 15637749927)))) (node (node (node (lf 10134610055) (lf 1417261) (lf 119311441764505) (lf 3490135)) (node (lf 5570453523) (lf 101717107957911) (lf 133606435250403) (lf 136349106503696)) (node (lf 32437673615379) (lf 630857) (lf 15906513073) (lf 15436374118)) (node (lf 88521357598865) (lf 53331750412361) (lf 3293443) (lf 128657222615126))) (node (node (lf 1138699) (lf 12684992653) (lf 9150593986187843240088) (lf 3539297)) (node (lf 1237015) (lf 66524816023593) (lf 128108608643239) (lf 126454038577176)) (node (lf 85837127663781805736280084) (lf 126458200129735) (lf 134156727894226) (lf 15369420854)) (node (lf 1384611) (lf 133605092925651) (lf 3522845) (lf 133055940280416))) (node (node (lf 13624369291) (lf 11879686289) (lf 68725987057741) (lf 3342709)) (node (lf 100615582834835) (lf 103916399648923) (lf 15638012073) (lf 126454307012636)) (node (lf 1288047087694561294) (lf 14564270217) (lf 1135043461982748884) (lf 136351925076026)) (node (lf 15503515783) (lf 14832836821) (lf 3277107) (lf 133056611369066))) (node (node (lf 10671480971) (lf 133603213598867) (lf 1761439) (lf 3383707)) (node (lf 1253401) (lf 68723839311901) (lf 13429720636300764741676) (lf 133051511095326)) (node (lf 53328528793625) (lf 14027432139) (lf 1711436585662906428) (lf 15704342595)) (node (lf 12416524425) (lf 14430134423) (lf 3522881) (lf 12416524425))))) (node (node (node (node (lf 1335431) (lf 12550774955) (lf 53332287348809) (lf 3293509)) (node (lf 6493974569610265067656) (lf 3825639445) (lf 1585320401323032608) (lf 100065222246416)) (node (lf 119307280490633) (lf 103916332482716) (lf 139104127639725) (lf 12483584058)) (node (lf 35736342732825) (lf 14027432077) (lf 139104127525053) (lf 1876046))) (node (node (lf 13356032135) (lf 4094042157) (lf 119311441666201) (lf 3440987)) (node (lf 12013723795) (lf 101167352037526) (lf 860261) (lf 10939990040)) (node (lf 87421711769739) (lf 1745101) (lf 15839396016) (lf 16644333688)) (node (lf 1335331) (lf 15101206729) (lf 3547567) (lf 827482))) (node (node (lf 5033287691) (lf 11879669903) (lf 1558296054712582170) (lf 3342697)) (node (lf 47830836387863) (lf 136901614182553) (lf 127558852591782) (lf 86871887822876)) (node (lf 121508719763613) (lf 5973352521) (lf 68727597867123) (lf 138550679928886)) (node (lf 125355869667490) (lf 1744981) (lf 3522847) (lf 15705350250))) (node (node (lf 95118293082253) (lf 11879686289) (lf 139103322218701) (lf 3449251)) (node (lf 118207768879239) (lf 102816283967642) (lf 7315742795) (lf 10940039198)) (node (lf 10671579287) (lf 58829979623499) (lf 1693419987324829752) (lf 15033172032)) (node (lf 3825606697) (lf 16443416725) (lf 3522871) (lf 3825606697)))) (node (node (node (lf 89070240874630) (lf 129205167038635) (lf 66526426882073) (lf 3342667)) (node (lf 1204243) (lf 1499191) (lf 15101304993) (lf 117657408552976)) (node (lf 7969822190145161576596) (lf 1441187618913452064) (lf 139104127393965) (lf 1335374)) (node (lf 53330676293661) (lf 5436465227) (lf 139104060407996) (lf 16643981390))) (node (node (lf 110511187370119) (lf 11879686315) (lf 136903762026649) (lf 3244381)) (node (lf 14161436819) (lf 35737953558569) (lf 1908965) (lf 10201096216)) (node (lf 102815008776339) (lf 1630279) (lf 1666395641519816786) (lf 12214337590)) (node (lf 811043) (lf 1728595) (lf 3375385) (lf 16241279066))) (node (node (lf 9597722763) (lf 96768433111182) (lf 53332555817037) (lf 3285391)) (node (lf 47830836371475) (lf 1531963) (lf 16712016103) (lf 102265050841116)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 136905641320661) (lf 12482986042)) (node (lf 11342766215) (lf 7852466261) (lf 3309861) (lf 16644874360))) (node (node (lf 1171471) (lf 63225878470707) (lf 139103053652125) (lf 3219847)) (node (lf 100615985488007) (lf 35738222026781) (lf 130307900334251) (lf 10603839518)) (node (lf 1318945) (lf 13691871370) (lf 136905574121688) (lf 16241279040)) (node (lf 11879653543) (lf 1540279456911474710) (lf 3506491) (lf 11879653543)))) (node (node (node (lf 4764917767) (lf 15771984011) (lf 103972048106303450790821912) (lf 3359063)) (node (lf 5570207763) (lf 1396146674501730326) (lf 1013430876934635680) (lf 126453501706256)) (node (lf 32437673631771) (lf 614467) (lf 843855) (lf 1335386)) (node (lf 53330676293649) (lf 5302214671) (lf 3227907) (lf 14362124374))) (node (node (lf 110512261243017) (lf 12685025453) (lf 136903761928345) (lf 3440993)) (node (lf 86321931657363) (lf 35737953542169) (lf 7047274595) (lf 123155503644696)) (node (lf 837756402579759242) (lf 98531217785703672605851654) (lf 134706483716307) (lf 12214550582)) (node (lf 1859747) (lf 63228026183699) (lf 3375389) (lf 15369764960))) (node (node (lf 11476787339) (lf 1450033) (lf 68725718605901) (lf 3506547)) (node (lf 47832447049751) (lf 1414163272302936090) (lf 136904835915945) (lf 10469720092)) (node (lf 1302559) (lf 15638077641) (lf 1135043461982863588) (lf 126456320278586)) (node (lf 127004935774343) (lf 14564368595) (lf 3309867) (lf 133056342933606))) (node (node (lf 9731956875) (lf 102816619585683) (lf 1135030266232406172) (lf 3441021)) (node (lf 7896026205551489900690) (lf 68723839311925) (lf 1062978719843958954) (lf 15369224222)) (node (lf 53328528793629) (lf 5436448781) (lf 2072701) (lf 14362001475)) (node (lf 12416589993) (lf 119311441748119) (lf 3408193) (lf 12416589993)))) (node (node (node (lf 11208351879) (lf 3288703019) (lf 123709622509769) (lf 3539287)) (node (lf 10134659219) (lf 101717107859607) (lf 1053968771944571042) (lf 138548129792016)) (node (lf 32437673615371) (lf 11953940565911115726914) (lf 15638077617) (lf 15704342563)) (node (lf 88521223381137) (lf 53331750412305) (lf 3326211) (lf 133055269191766))) (node (node (lf 1006739467) (lf 15906349229) (lf 9150593986187843141784) (lf 3260771)) (node (lf 17044108140563) (lf 66524816023577) (lf 128108608413863) (lf 128653061865496)) (node (lf 85837127663781805736280076) (lf 117661167575174) (lf 134156727894194) (lf 126456051843126)) (node (lf 1417379) (lf 133605092909203) (lf 3359007) (lf 136354475212896))) (node (node (lf 13624500363) (lf 1450157) (lf 68725987057693) (lf 3252619)) (node (lf 118207768879251) (lf 102816351084699) (lf 136904835670185) (lf 128653330300956)) (node (lf 1288046537603203086) (lf 15638012041) (lf 2039929) (lf 138550948364346)) (node (lf 127005875298439) (lf 16443449557) (lf 3359031) (lf 136355146301546))) (node (node (lf 10671480967) (lf 837769598262853778) (lf 15034138782) (lf 83572547584016)) (node (lf 31338296188951) (lf 103916399599773) (lf 16980484331) (lf 136350046027806)) (node (lf 35736342749201) (lf 14832738507) (lf 1711436585126035516) (lf 14362001486)) (node (lf 15637881001) (lf 972895731106496662) (lf 3547567) (lf 15637881001))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16fa3f3c3550659 0x1fa62fa85bf8cfa 0x19f42fa47eb82b2 0x1fbe3f483108fdb) (w 0x60c3f8c12302b1 0x1fce3d886ff0eba 0xc4c2fec5a70bf9 0xc4c2d285fa8feb)) (q (w 0x45417147f78b8a 0x1fee33386648ff3 0xc4c2b187fd8bf2 0x200624e84c28fff) (w 0x18da213c4270659 0x199633288038cce 0x1222402c5650912 0x16fc31948078306))) (q (q (w 0x202e33e86609013 0x17a2406c2bf0ac9 0x203e31985e98cfa 0x6ec30386310b9d) (w 0x1ff41894811863e 0x7c415248138aca 0x202c2ef48158552 0x205e15582a49017)) (q (w 0x171a40cc5a50cd1 0x85412a45c78b4e 0x3940ec82a69037 0x207e06b87f0903b) (w 0x208618782ef0dad 0x208e15580bd0549 0x60c412c12302b5 0x60c0bf8692904f)))) (q (q (q (w 0x6d413e800e9053 0x172433685da9057 0xa4a139c1bb04e6 0xbc418645db8566) (w 0x20be00d803a905b 0x20c6128805909e9 0x20ce105825f0a06 0x162a3fcc2e90ff1)) (q (w 0x17d241ac231046a 0xc3c16988378bd2 0x148241cc18305e2 0x76c262483b89fe) (w 0x20fe2a68540907b 0x210633986750c69 0xb8a421c4d90add 0x1c4c00748458606))) (q (q (w 0x21261558112908f 0x18e2425c5a90ce1 0x213e2fd884d8c76 0x168c2f14851890e) (w 0x178e40484868b47 0x214e33986750bed 0x19f431148558622 0x17ba42cc63310af)) (q (w 0x19d42f5485b8b4a 0x18a242ec5c10bd7 0x1c5c007485b90b6 0x217e42b86708e2f) (w 0x3a430c8510621 0x1c2400748638e56 0x1c6e38d800e8e13 0x1732383c707001d))))) (q (q (q (q (w 0x2d40dd85ad0c9e 0x119c231832c816b 0x107620e84268b5b 0xc42213c1db0499) (w 0x2409a4865909e 0x19f42ef4135826e 0x177e4058296826f 0x159240cc8190ac9)) (q (w 0x4dc2fa48678ffa 0x21ae13582d490d3 0xa5c436c5a50bc9 0x12cc2c4486f8b8a) (w 0x199c30d48718962 0xfc443ac5c310e7 0x185e33e861690ef 0x168c2e148798cc2))) (q (q (w 0x1c16382800e90f7 0x1e8240cc8190c39 0x21f63b187350566 0x1d1243fc1db0551) (w 0x220639c87350812 0x19ca441c6170c65 0x16942e246738cea 0x22160fa81c68b8b)) (q (w 0x1ce43b382b30f7d 0x169431c8486910f 0x9d42cd85dc8b4b 0x1c4c0e342758b9a) (w 0x180418f459b8f32 0x12c4259858a8b9b 0x1f4c39581c68c73 0x6ec2d085d08e27)))) (q (q (q (w 0x17462a685728b43 0x15cc2ba84b31109 0x12cc29f472b8362 0xb8c02d82e0910b) (w 0x6c40da82a89113 0x223610a824c9117 0x1782447c21509e9 0x153429f48918bd6)) (q (w 0x225624e84f29127 0x150a44bc6750c49 0xecc2224899893a 0x22762a6856e9137) (w 0x131a44fc4cf0f35 0x572450c1d109a6 0x76c263487790ee 0x22960ed82549147))) (q (q (w 0x229e37c85170ddd 0x22a637785150df5 0x22ae17882ef0dc9 0x22b637082ef0eb5) (w 0x22be36f82fd0fc1 0x229a458c7f702b9 0x222c00748b3899e 0xf940a280ba9117)) (q (w 0x145c3b548b58142 0x1e6a45cc761116f 0x3a45dc77f0a2e 0x12cc29e470f8e1e) (w 0x84c12848bd895a 0x148c1ab84e0917f 0x12cc2b848c18a4e 0xd6c29448c3895e)))))) (q (q (q (q (q (w 0x13d425148c586aa 0x11643d248c780ba 0x13d2464c6d90f82 0x1952465c231047e) (w 0x23362f686558cce 0x233e0298057010d 0x148a33ec67d0ca1 0x70416548d189f6)) (q (w 0x15f4429830e91a7 0x212e425865091ab 0x198a46bc4b10a21 0x17d418746638ce6) (w 0x236e41b82d491b3 0x19b42c948dd861e 0x6ec00085c911bf 0x238e265856291c3))) (q (q (w 0x15922a4c5490ac9 0x151c37f48e5882a 0x194e33a865291cf 0x2ea474c2570a4d) (w 0xd7401c48eb87c2 0x239e473870091db 0x164e2ca85930001 0x159a2cac5470a65)) (q (w 0x86a405c2971016 0x23be12a8253045e 0x23bc0d881b304a9 0xac415986c291df) (w 0xc3c41b82d691e3 0x23d6189876691e7 0x15fa2d3c5a70be1 0x151c2be45f189f6)))) (q (q (q (w 0x239615a88e491ef 0x12860db84ad0941 0x13e247cc5e90ce1 0xeb247dc05b00ba) (w 0x23f6291852706ae 0x23fe02b805909f1 0x159a480c2ef0ec1 0x13fc27949038cca)) (q (w 0x241e0138252920b 0x1632484c21504a1 0x1622485c54505d2 0xacc376490d89fe) (w 0x24461ef8558921f 0xc3c489c8690529 0x8d411d8250922b 0x8c411b8250922f))) (q (q (w 0x246e0f782509233 0x148248ec26f05a9 0x13ec290491f89a2 0x248e1f1858e9243) (w 0x184e300866d0c25 0x1832492c5450ac9 0x151c3c8460d8cda 0x24a615a8770924f)) (q (w 0x158a495c2f30da1 0xf7419645df8bbe 0x149c0fd84e0925b 0x107c196492f8a42) (w 0x8dc18344198832 0x10c6218832c9263 0xb32474c4fb11d1 0x194429749338382))))) (q (q (q (q (w 0xf6419645a98b52 0x24d62ad856e8ca3 0x151c49bc40f0ac9 0x24ee10b82549273) (w 0x1802353c6a7001d 0x180618f800111be 0x3a2c2c5850ab9 0xe9c19641bd837a)) (q (w 0x15bc259893491bf 0x24fe13c82a8927b 0x163a4a0c27905cd 0xf7c2c4494385d2) (w 0x1e4c08d86d4928b 0x127e256849e928f 0xd60e180350659 0x12124a4c351067d))) (q (q (w 0xc9c23b486590ca 0xf8c29e447588ea 0x137c212856e88ef 0x15bc0ff85729297) (w 0x9d613a81ba929b 0xf541bd822d1021 0x15f42bf82b9057a 0x19c4187813d027e)) (q (w 0x1212116c5f50b6e 0x31c0ac42bd9012 0x253e13c854287ab 0x56a4a8c6750b81) (w 0xbc40bf82d510ba 0xd941b5860092a7 0xbf408c822c92ab 0xd3c263422d82ea)))) (q (q (q (w 0x217416b495786ae 0x16224acc11707aa 0x21ec0ae495b847e 0xbf4187495d852a) (w 0x219e433830e92bf 0x1cd2288c3890a21 0x258623e87370766 0x12224b1c4cf0a51)) (q (w 0x18924b2c3f11106 0x111c3f8862592a2 0x10b419649518246 0x132c294442d8866) (w 0xafc189856704ae 0x10c6215843092cf 0x111a46fc3a311bd 0x14424b4c3690232))) (q (q (w 0x25ae29485210476 0x7440078209038d 0x1434196496d83ba 0x12224b7c8c50a46) (w 0xe7c4b8c15b1012 0x45c0ac497380e2 0x19fc0b986a092eb 0x25e6228844692ef)) (q (w 0x121248dc91b04a9 0x183a4bdc44510b2 0x41b6859f0be6 0x25fe13c853e92fb) (w 0x5b24c0c26b0a81 0x21b430e4983833a 0x26062a2898090db 0xa524c2c26b0529))))))) (q (q (q (q (q (q (w 0x261e0ac887b90f6 0x186e30d88030909 0x200e1f7887502b9 0x26260ea84d30989) (w 0xffa1cec39d0911 0x182418f498b8682 0x214e429857e8c13 0x26361788195061e)) (q (w 0x18cc4c7c39b090d 0x264e28c856e9323 0x120c4cac8410af1 0x32c0ca8964932f) (w 0x266e26d85709333 0x257a30ec63b0c39 0x179a4cec63d0bfa 0xbcc16a45e78bfe))) (q (q (w 0x26862f38298933f 0x56a4d1c4010ae9 0xcb2404c4871012 0x216424349a58a02) (w 0x35c0ac49a7888a 0x181c318865a9353 0xa9a32dc31f0a96 0x7c42ba49ab83ee)) (q (w 0x26be26b84c5135b 0xc7a4d8c1d50989 0x9c19f46058c0a 0x26d626189b3898a) (w 0x16224dbc4cf0add 0x48c22349b98a9a 0x26f644184829377 0x1582303c607063d)))) (q (q (q (w 0xe9429349bf8cca 0x184e309831e9383 0x188a314c63b0c51 0x35c14a46238fda) (w 0x270e05c83e88fdb 0x1212407c80f05a9 0x17c1b7499d933a 0xc3a02fc4f309e2)) (q (w 0x118c2c449c58ffa 0xd8c27849c78aa2 0x272e26585229393 0x26d24e6c5ad0b11) (w 0xe6c24449cf899e 0x274e267852093a3 0xa8a4eac07102b5 0xdba4ebc2a50046))) (q (q (w 0x7cc41749d980ba 0x276e05180ba905f 0xa1224fc1b7093d 0x12cc2aa4285836a) (w 0x156625985588aab 0x128a2adc4b30ab5 0x6d414144a3836e 0x86e0d9821a8507)) (q (w 0x155a0f0c1b103c1 0x6d414045578966 0x9fe0da827e8503 0x13822aec4b30ab9) (w 0x12cc48844e1895e 0x16161f185849223 0x13320d5c1ab0409 0x12ac2a54205894e))))) (q (q (q (q (w 0xdb618b836c899b 0x13f2138c1ad04e1 0xc641dc44fd8952 0xeee18c83ba8773) (w 0xcda0e5c1a90395 0x6bc24d4315862a 0xcde03e893a835f 0x25b20d6c1ad04e5)) (q (w 0xc5c4be42738366 0x152e0db88c68937 0x2662463c31712a9 0x1674000493b8816) (w 0x167e2cf80008b3b 0x22cbc5970001 0x17240dd40018b32 0x17262e581ba8b33))) (q (q (w 0xc7a0ddc5cf0375 0x19d42dc431f8c06 0x16c633385b08b73 0x16ea2d9c63b0b65) (w 0x17fc2da45bb8c76 0x16f62ff85bc8b6b 0xc7a2e5c66d0ba5 0x197c2cb431f8cde)) (q (w 0x172632f85c88b2f 0x18fa2e7c65f0c09 0x193c00045d38c9e 0x17fe31886208003) (w 0x181a2cec6310b39 0x17cc2ec46038c62 0x167e2f9859e8bb3 0x3a0d8c1b1001d)))) (q (q (q (w 0x69c00741b7836e 0x6ce0d9800e834f 0x3a0dac1b5001d 0x1c2c00741bf837e) (w 0x1816373800e8be7 0x3a303c71d001d 0x1b2c00746218e46 0x18ee393800e8c63)) (q (w 0x3a31fc721001d 0x1c0e3400f8d0a 0x2e00581c6800f 0x6ba006c00d038d) (w 0x128a0d7c4a50636 0x12cc2c241c7895a 0x128e02d854a8637 0x25ca2a5c17112b1))) (q (q (w 0x17ac16a45858302 0x197e08d899e8c9f 0x6d2333c29d04fd 0xc3a336c00b000e) (w 0xe24293466f85de 0x1a16312815a8ceb 0x1b2e2b2887907dd 0x26a2327c64f0b81)) (q (w 0x142449746e78232 0x11de1ec84768e17 0x1c7629f83db0a85 0x1484294823b11ad) (w 0x1c8e31284488e43 0x532393c12905c5 0xbec2d0405380a6 0x25662a789b692ab)))))) (q (q (q (q (q (w 0x25b607780eb036d 0xf0a429c8530621 0x2bc1e149738152 0x26662cf864292fb) (w 0x132c18987fd0acd 0x1ff6293852104ae 0x9ac4cfc3af0a81 0x9ec07582a493bb)) (q (w 0x2786267896a93bf 0x214a40bc26b102d 0x148429484fb04ae 0x10ac4ac4853899e) (w 0xede1db88c693c7 0xc3a4f2c4fb0af1 0x217c22249e78bfa 0x1b2e06586ca93d3))) (q (q (w 0x15f24f5c6250889 0x27a6179811b13d2 0x15f24f6c32f07e5 0xc0c2c6485590aa) (w 0x27c606583ee93df 0x1b2a4f9c01f0361 0xcc446346cb856a 0x31c0bc880293eb)) (q (w 0x13fc02f49f7881e 0x27ee06383ee93f3 0x1984187890b0ac9 0x27f630f86170bfa) (w 0x192e27e86030c95 0x6ba4ffc07102b9 0x5e41ea49999332 0x1fec2fa89669403)))) (q (q (q (w 0x27a2501c5c30b7e 0x140c29149e988b2 0x46422c8444940b 0x28262ac890c940f) (w 0x1482505c6550c4d 0x189c3fd85610996 0x190422a8602941b 0xe5419881af0886)) (q (w 0x185c33e83ed0a5e 0x132c25a85610cc2 0x14045068521125e 0xecc2a3837109c6) (w 0x283e2ac8588941b 0x2192508c37f09e1 0x184c1dd4865831e 0xe461c884828777))) (q (q (w 0x225c439863507da 0x220c1f64a138c4e 0x110c1c783950906 0x7ac1024a139426) (w 0x28561d98a1283d7 0x285e236846f0659 0x283c4a2c3dd1289 0x286e0ca830e9433)) (q (w 0x130a324c64909f9 0x248250ec33909a2 0x24862b085790996 0x287e08a83af0889) (w 0x2872510c3390985 0xd5c2914a1d893a 0x12742784a238a4e 0x15441de853c944b))))) (q (q (q (q (w 0x15840f58564944f 0x14bc04e83b883d7 0x2104242409d8a62 0x213c2424a298afa) (w 0x279c31e4a2b861e 0x276309809c93cf 0x1312309c4ef0985 0x21921a9c4c906a6)) (q (w 0xdfc02f486585de 0xb9a516c49d144a 0x178c0ac4a2f8506 0xd541ad883a9463) (w 0x28d609682e49467 0x11641164a378432 0x28e610782e4845b 0x1c8619084d10e41))) (q (q (w 0x248633987fb1241 0x128251dc509141d 0x13fc41d805f09a2 0x28fe13c82a2947b) (w 0x444089809f0175 0x15fc12b88d09483 0x18d42fe86730622 0x214c1cd84870c7a)) (q (w 0x14242c44853899e 0x290e14282a891a3 0xcb2522c0ef03be 0x106c1964a4789b2) (w 0x1354510441b884a 0x130c1a889b49443 0x10dc217832c9493 0x26dc1f189349497)))) (q (q (q (w 0xe0c3f34a4d899e 0x136449a47e787ba 0x14042904a4f8646 0x141c465858e94a3) (w 0x2956282832c94a7 0xc4252bc2f1061d 0xc042c74a5985e2 0x2ac1414a5b8a0e)) (q (w 0x24d252ec2e105ca 0x130a49ac32306ae 0xc142c74a5f8996 0x15d2531c50714c3) (w 0x299e26b8a658586 0x136c29181f70ae9 0x237c41d4a6989fe 0x29b61cd85a494d7))) (q (q (w 0x29421dbc3b1076d 0x83c1704a6f91be 0xbc44294a7184f2 0x29d6062815894e7) (w 0x21a53bc27905c5 0xc0c2394a7980ce 0x29ee2a689b90b16 0x14fa53ec50b0b15)) (q (w 0x28824bec53d12fa 0xc7418a4a21893a 0x2642cf849b0c16 0x110c22280170096) (w 0x204200bc3ef07da 0x18341b6431583ca 0x102c4f8460b8b9a 0x204605382e28c1b)))))))) (q (q (q (q (q (q (q (w 0x5a4f8c1f90071 0x248431b40178766 0x29fe24289218c6a 0x13fc51989450871) (w 0x16a624c85a89503 0x1212420c8410af9 0xc8c2394a838cca 0x2a1e2968294950b)) (q (w 0x24b2544c0d702b9 0x25141964a8b86fe 0x14a2546c4ff1466 0xc9c21c4a8f83ee) (w 0x6c01c4a918642 0x15fc27482d29527 0x95c52c4a9585e2 0x2a6613e82e6952f))) (q (q (w 0x5a328c37f0ca1 0x1214319861710ae 0x1a163428444802f 0x122254dc5dd04e1) (w 0x9bc48a4a9d8812 0x155c1f4491585e2 0x26fe4df8488953f 0x15d251dc3271475)) (q (w 0x1502550c4d7058e 0xecc1f74aa390d6 0xfb61d983ec954b 0xb8a433c54710cd) (w 0xecc4014aa79056 0xafc4094803818e 0x216c16b48138322 0x28262d68a089553)))) (q (q (q (w 0x1482555c0c512b9 0x1482556c32d0712 0x2abe28485890ad2 0x1112558c3df0ab5) (w 0x2a40d84ab38236 0x151c42a4ab58046 0x1d0428a873290ab 0xa1c04b80b4956f)) (q (w 0x79c114810107a2 0xc4409f813d088a 0x17f42de8857061e 0x25e177863d0c66) (w 0x267205ac1250e09 0xafc3a2410188be 0x16f610a82e6850f 0x2676228885114b1))) (q (q (w 0x13e255cc0230365 0x9941294abb893a 0x2afe179857e957b 0x1cfa560c20304a1) (w 0x2b163998ac38a2e 0xb9a05ac1270169 0xafc5154ac78432 0x9943434ac9882a)) (q (w 0x47408f859e9597 0xae417b830e823b 0xc3c144857c8b3f 0x60c397428985ee) (w 0x11a4232832c959b 0x21962298864959f 0x2b4617582b7061d 0x1cf4006800b0e09))))) (q (q (q (q (w 0x1ba40be848495a7 0x151c228847d1242 0x107c35487450e72 0x100439e841d0836) (w 0x1cfc40087430642 0x20ec3a383510a2e 0xd6c1aa85150e82 0x6bc2a3852e883f)) (q (w 0x180c21886410e8a 0x114422b84550e72 0xecc1f683950886 0x215c33e841f0e6a) (w 0x1cec398873d0c2e 0x1d0c1a283210802 0xd4428b873f1002 0x14543a0883b0e8e))) (q (q (w 0x7aa20fc35b06aa 0x10c432287450a8e 0x115c22a87390c06 0x1cec398873d08a2) (w 0x1d0c1a283210802 0xd4428b873f1002 0x14543a0883b0e8e 0x107c330835b06aa)) (q (w 0x14842a389e483d7 0x285439c84310e8a 0x1cf420f867103d6 0x20043a183210802) (w 0x1d1c1a885170e7e 0xd5428a87411076 0x1fd433d441f86b6 0x1a1c2bc82bf0322)))) (q (q (q (w 0x95c13284fb0e5e 0x1aa446285210a8e 0x1cf421884330e8a 0x1cfc40087430642) (w 0x20ec3a383510a2e 0xd6c1aa85150e82 0x120c1cf86868c8b 0x1004462892104ca)) (q (w 0x1d1c2a386450e72 0x20043a183551076 0x145c39f85150e82 0x1cda241c35b06a2) (w 0x1d142128735083e 0x7ac39b441f8906 0x29fa0f5c733083e 0x25ea20fc54708a2))) (q (q (w 0x1c569448388a6 0x1ccc50987348c8b 0x2b34374847d12c2 0x297a20fc451083e) (w 0x198429785610932 0xfbc30c86170ca6 0x1cfc21686a9018e 0x1ba41d98517141a)) (q (w 0x11e423d87350e66 0x1d142a3841f0e72 0x100439d87310e7a 0x1cfa20fcab703d6) (w 0x29bc28b8731899e 0x1cf421584310e66 0x133c528841a8e77 0x145c50a873f0e6a)))))) (q (q (q (q (q (w 0x114439984010e7a 0x2adc20f873b0e72 0x2b2a20fc7370e86 0x1ccc37481190b0a) (w 0x1ce454086cd08fa 0x100451d8a0908de 0x251439e8a8d03d6 0x2844486473b89fe)) (q (w 0x1cec26785690942 0x13fc54685270e6e 0x1cf420f87471076 0x654397441f956e) (w 0xf7c1eb853c8e77 0x25160fa824c9243 0x140429382451129 0x12742648921065a))) (q (q (w 0x7ac39e841f158a 0x1e4129441f956e 0x2826091858493cb 0x283626382450a45) (w 0x11f439b8a090dd1 0x13d450684cf0872 0x1a1c39c888f0e5a 0xe941c2837d0746)) (q (w 0x107c0f58401064e 0x1cba504c5170e7e 0x19a4374884d100e 0x151c129856100f6) (w 0x148c3a184cb097a 0x1cfc1cd84f1144a 0x184a334c2650a2e 0x145c39f86690a32)))) (q (q (q (w 0x265c22887368c27 0x13ec24e87430a8e 0xe6c30984f509f2 0x2b4a309c5170e7e) (w 0x148c0e881dd0a06 0x184c3a284cf098e 0x1ce41d6874704ca 0x1f9c2008491121a)) (q (w 0xf7c28b873f083e 0x1cf40f58a09065a 0x19a62288a148c27 0x9424cbc2650759) (w 0x12441d68a0d84ca 0x184c1b7821700b2 0x107e20f81eb1412 0x1cca309c21505c9))) (q (q (w 0x1474128441f883e 0x248228ec215111e 0x147c1294a09893a 0x97c1284a11897a) (w 0x245e48b85229427 0xf0a20fc41f156d 0x78412a4a1587ae 0x294610b8a259236)) (q (w 0x26f622889bd07d9 0x23a62bf88e90621 0x21da420c5471081 0x29bc2184877818e) (w 0x163c3a3442b8856 0x17f41888a5905d2 0x1cb40cb84890c7a 0x95c44786870e5e))))) (q (q (q (q (w 0xe6c3f3837d074a 0x100428089d30a46 0x1cfc267842b0e72 0x1ccc28a87410a2e) (w 0x2af41d64a5f8e7a 0x274c277825494df 0x26d4010802714de 0x10ac52f841b067e)) (q (w 0x107c0f5873d099e 0x145c39f85150e82 0x16143744a5f8e66 0x85417281150252) (w 0xba417e872d0d9a 0x18f42fe831114b2 0x1a1c1cf81970912 0x161612b82650e5e))) (q (q (w 0x100441d87470a52 0x29be39985150e82 0x107419f8021120d 0x151c2b282bf0d52) (w 0x107c2008a090e86 0x145c39f85150e82 0x7ac1968a5f0e8a 0x199439982650e7a)) (q (w 0x24343a38401100e 0x1cf419683dd07be 0xe6c39985150e82 0x1cbc24081eb075a) (w 0x744262466594de 0x13041fc89b4920f 0x1994374807b04a6 0x7ac53783ad04ca)))) (q (q (q (w 0x1ccc28b873f083e 0xfe44a446658902 0x161425f82530042 0xf7c48687470cca) (w 0x100439e832d07ba 0x14543a0841f03d6 0x12fe39985170e7e 0x120425f83f91521)) (q (w 0x1a25fca5f083e 0x148429384d304be 0x1cf41fc8491067e 0x145c39f841f03d6) (w 0x161639984bf0e72 0x99439788130d0d 0x9c2a3825304ae 0xcfc35487430042))) (q (q (w 0x106421687471412 0x161428084ff065a 0x297c3a284bf0e72 0x145428b87410e7e) (w 0x1cf40f5841f0e66 0xf5c4b940278802 0x121442c844283d7 0x13cc1c0836e87af)) (q (w 0xc8c21f441f89f2 0x1cf4322443d887a 0x5440508154887f 0x8dc11d858e897f) (w 0x19160fa81e08b0b 0xb82332c1d10499 0x149a409c2e50156 0x8f40354859846e))))))) (q (q (q (q (q (q (w 0x56a4b9c14d029e 0x132c2924a098232 0x9bc2984a5f84ae 0x132c0e4880a94df) (w 0x2302405c4c30992 0xeb253fc1c104be 0x8dc1854a9186fa 0x2b3605381b49597)) (q (w 0x28ba569c27f0a85 0x76c1534ad58426 0x6cc0d8825495af 0x2b6e0ca86b495b3) (w 0x2b76177818b0621 0x11ca56fc35b098d 0x2b862c6858b0712 0x1f3a571c26f0a65))) (q (q (w 0x9bc1494ae59186 0x7c01084c895cf 0x3bc075884695d3 0x2036207880c95d7) (w 0xa9c15180ef1599 0x198e331857a95db 0x1d92577c4cf0989 0x23144d24af18562)) (q (w 0x25fe2a6897e934b 0x9fa579c4d90a41 0x162c1bf84f705b6 0x25f227bc5050b12) (w 0x14f405784f70836 0x2bd6490854d0a7e 0x25f453d84230591 0x70c2588ae504fe)))) (q (q (q (w 0x13dc2af892115ea 0x153429f853d015e 0x141c180858a89ef 0x15bc13f84af0cda) (w 0x14f405784f7129a 0x13e227bc54d0a7e 0x1a2a1c0c4f30702 0x6063b386ed0302)) (q (w 0x14f449083f512f9 0x2b9628184f294f7 0x8fc27c89d905c9 0x2766107838109e6) (w 0x2bc13f894d0cda 0x29ec2b784af0a7e 0x35c4ae4a7b8a7a 0x2c003862092bb))) (q (q (w 0x1c38346218f96 0x93257ac7550016 0x2c00381b30362 0x93402a89f295ef) (w 0x3457a49f384a2 0x2be609882e495eb 0x2bda57dc81313e5 0x2bec1724af7801a)) (q (w 0x181257ec20715f7 0x3437b80070016 0x198c2b14aff8dee 0x2c00687088cc7) (w 0x27ca580c769000e 0x3941544b0384be 0x1c742ae4b0583b2 0x1fc3844b078a7e))))) (q (q (q (q (w 0x2c2e1c288d69613 0x2c22586c5230a52 0x1fc0d94b0980fa 0x97c12682530412) (w 0x2a0e5418564961f 0x2c46173823105c5 0x1322589c353067d 0x12742624b15893a)) (q (w 0x7dc0f8824c962f 0x2c6e19784c89633 0x2972492c7fb1249 0x248c2ac4b1d8602) (w 0x95410588ee9247 0x2c7e2858a7e91df 0xb92590c50709e5 0x155a591c2071232))) (q (q (w 0x114c37249239246 0x105435a4b2588a2 0x237c2944b278f62 0x1d4422986ce9653) (w 0x2cb627f85229657 0x93403f81f103c1 0x1f40074b2f84a2 0xaa2598c07f00f6)) (q (w 0x117c3d94b3383b2 0x1a72592cb250dae 0x1e3259ac78f073e 0x15342c54927924e) (w 0x186e30d8aa4966f 0x21c045838700d9 0x17c633985f09673 0x23ae08888eb0215)))) (q (q (q (w 0x267a59dc215083d 0x12bc4da499f8a8a 0x2c944644b3d864a 0x93410a8b0c9193) (w 0x2ba40ee8252967f 0x2d0e0e789e49683 0x2d1600e802304a5 0xa9c1518b47959a)) (q (w 0x98c12f8afe9693 0xe0c2d684729697 0x2b925a6c3e3142e 0x342508b4f8416) (w 0xc9c1d64b5184f6 0x8d411d824c96a7 0x94c02b821a96ab 0x7c40e08b1916af))) (q (q (w 0x9a457f4b5983ee 0x237c3904b5b84ce 0x2d342c74b5d8646 0x133c2914b4d8b16) (w 0x142c12f8a2296bf 0x2d8e25e824c96c3 0x8dc291823115ca 0x237c2a98a7f169a)) (q (w 0x142c5b085ad0b12 0x22a25b2c8a90dee 0xeb4548838314a6 0x232a529cb6116ca) (w 0x215c454844706c6 0x114c08d84870c66 0xeac37a86f3031e 0x1bac36386ed14a6)))))) (q (q (q (q (q (w 0x2d845a68301060a 0x294e28586f70736 0x2aba5b0c5130df5 0x15c2557c4310746) (w 0xda42234b65951e 0x2da61d4832c96cf 0x13123fac2570fe9 0x134c4834b6b89ae)) (q (w 0x82c24e8aff16db 0x12745728afe96df 0x2b9624e8b6f16da 0xcb2365c40f0d95) (w 0x149a5b7c50109a2 0x13541964a5394a6 0x285c182859096e3 0x1d7420786aa8b23))) (q (q (w 0x102420786b696e7 0x1b0c20587be96eb 0x10543594b7596ea 0x2bc1424b778f2a) (w 0x2ddc3d0453b8a76 0xda43f04b7796ea 0x1ac4205877e96f3 0x2df6425857a96f7)) (q (w 0x2dfe3dd840b0d7d 0xa125c0c0570499 0x2e0e15382a3014e 0x94a418c2171061) (w 0xe340354b819702 0x15c41ef89a4970b 0x94a4d2c575161a 0x2c325c3c1fb03ea)))) (q (q (q (w 0x5c453a4b8989b6 0x22fe03e88be94eb 0x2e2e200857516ed 0x12b424f81d115ed) (w 0xb941098acc971b 0x17643074acd85c6 0x1a0c0cb86f48c1f 0x63c43048299052)) (q (w 0xc9c21d486185de 0x7aa5c8c321171f 0x12c428841eb87ee 0x3c60788aea87ef) (w 0x19b20c0c8290301 0x71458f4511801a 0x20a60798b328cdb 0x293a251c4ad0945))) (q (q (w 0x12c45b74a4f864a 0xeee18c83ba95d7 0x182a522c0051489 0x7142c8460b862e) (w 0x2c7e0e08b888b23 0x3e24b7c1c512dd 0x29fa07bc0f7000a 0x2456a40f9838a)) (q (w 0x28f61908a3c94ff 0x25a564c1951591 0x16ac03a40978236 0x1d5457a4ad58b2e) (w 0xfb42a3881895eb 0x200424e89b29033 0x1e441cf869e9367 0x1a041cf86d29667))))) (q (q (q (q (w 0x2e0411a821a96df 0xdf41b74b89849a 0x2e3e5c783ac9727 0xca45cac4b100bd) (w 0x148a5ccc4ad172f 0x1f6a5cdc4af0962 0x23025cec7910666 0xaa25cfc1db039a)) (q (w 0x6fa5d0c0eb04f6 0x2e8e13d8b010412 0x5b20c4c1890da1 0x2e9603e825100b6) (w 0x6c25d3c4cf0ae1 0x345d4caed03b2 0x2eb617988f69757 0x18ea5d7c00d15b1))) (q (q (w 0x1f3c003800b001a 0x2c4e58984c89763 0x1ef43d28aa50f29 0x1e7c2a387a28f7b) (w 0x2ed610a8afa9767 0x932529c50b14a5 0x217c2be4bb78416 0x3a4152485f940e)) (q (w 0x2eee27785229773 0x163a5dec279160d 0x75424f4bbf8a16 0x2f0613c8a3f160e) (w 0x29f25e1c3b30a5d 0x10625e2c50b1246 0x340db441988d2 0x2f1e25680070016)))) (q (q (q (w 0x156a5e4c00d0361 0x11643d843db87b6 0x174099455b8dc6 0x2a9202ec81305ca) (w 0xbf43764bcb818e 0x2f3e13c82e0979b 0x9e451f80230549 0x248e491858a97a3)) (q (w 0x2f4e13582e905c1 0x131a5eac40f1549 0xa9a5ebc49f0676 0x15d25ecc01f003a) (w 0x24625edc35706aa 0x9525eec2e700aa 0x2f741704bdf83b2 0x2f8647f881a97bb))) (q (q (w 0x14425f1c1db0545 0x2f9615282a703aa 0x15f2425c84b11ed 0x12124cfc445133e) (w 0x2b9437d48419082 0x15d25f4c6fd17cf 0x76c5894ab19562 0x2fb6137829497d7)) (q (w 0x2f1a5becb7d0a61 0xb0c5e34bef9632 0x2fce164857297e3 0x1aec005800d0d4d) (w 0x16325fac6bb000e 0x1c31f495b92b6 0x18fe3e3800d0016 0x2fde16081cd054d))))))))) (q (q (q (q (q (q (q (q (w 0x6ca5fcc2071025 0x2c1a5fdc00d000e 0x1c3874bfd978e 0x2ffe3c3800d0016) (w 0x2094600c1170dad 0x15342b84c0382b6 0x30060918c00980b 0x301e0df81e11701)) (q (w 0x30260e482030499 0x302e06b80c50d65 0x2c00680070e35 0x53c028806a981b) (w 0x48c3634c0f82aa 0x4643674c118236 0x1bac063874c9827 0x31c39a4c158d56))) (q (q (w 0x3a605cc0b0d52 0x1edc6064c178016 0x340038606981b 0x1882303c7c30016) (w 0x35c14b4621801a 0x306e08b8a749833 0xc3a590c20f1641 0x6aa60ec2b102f6)) (q (w 0x307e16982d50092 0x2b8a610c4fb1129 0x11042be4ae38766 0x194c33982d50a66) (w 0x193427e44418bd6 0xde427ec1ab0bb2 0xb4c2be8049044a 0x19f42d3867105aa)))) (q (q (q (w 0xbc42988b7d0cb2 0xd640428038844b 0x12cc257856e810b 0x1af40bd86f88bb3) (w 0xbf422c885e8c9b 0x2df61638bfe90bf 0x2bb2611c2790a81 0x1ec5064c259702)) (q (w 0x30a65548446984f 0x1e74615c5150efd 0x1fc070816c985b 0x30c625a88ba985f) (w 0x180a619c5fd1435 0xbdc4aa4c3588b6 0x30de11f8afa92ab 0x30e612e82610b35))) (q (q (w 0x30d21cec4130739 0x6e40e54c3588ba 0x9bc5738015183e 0x6e62f4813717da) (w 0x211a5eec21317b9 0x2ecc5374c1f8256 0x172c0e54a6f8f3e 0x172e10b82508397)) (q (w 0x2ba45894c3b91fe 0x1e4c09186f0987b 0x3106289879a987f 0x310e5ec81d904a5) (w 0x272622c8cd05a5 0x104c228845d0cfa 0x219c46a85f50822 0x21f446c409d861e))))) (q (q (q (q (w 0xd3432548d98bd2 0x158c22a84570456 0x23dc416857b0aca 0x2e9c3d0887d1766) (w 0x1e5c3bb88bb0f26 0x17d42f687fb0aee 0x9bc16985e90ce2 0x1d8c17887350f3e)) (q (w 0x311e21a857288ab 0x12745b5c1d116d5 0x17262e486489893 0x22ec24e8c49160d) (w 0x1e7410585770b36 0x1e8424c8a6e8c93 0x11540ff82c7098a 0x17b432a857703a2))) (q (q (w 0x17a42fa8c1d0d66 0xbc43cf826f05a6 0x11562cd87350ec6 0x17c193889f0aa9) (w 0x180c1a284b5136a 0xf2c27d83790c82 0x15ec2be8499035e 0x11542a285310a66)) (q (w 0x195433888bb096a 0x9bc16985ed0bd2 0x1e5c3bb86490f3e 0x1d8c17885770e6a) (w 0x1e7410582030de2 0x11561d585268797 0xf2e3a68c2b0795 0x1556131825f0b35)))) (q (q (q (w 0x17f429482571059 0x15ec400867b069e 0x1c742a2832d15d6 0x127427d85010a7e) (w 0x22ec324c2f1112a 0x312e3b1887d0f32 0x225462485030b35 0x312e3ce8c4b1176)) (q (w 0x190a626c3ab0a51 0x29bc00a81af023a 0x19f42ed8bed05aa 0x1c443bb81370bd2) (w 0x1e7c13782f10aee 0xd341bc864a8c87 0x23dc2bd822b079a 0x19c441685650ac6))) (q (q (w 0x2ecc32185f50cc2 0x1e5c3bb87a110fa 0x1e7c3b182f10aee 0xee429a434d8e6a) (w 0x131408e84990c2a 0xb540e48015019a 0x17a433e829317da 0x116c22885f5026e)) (q (w 0xbc40c18853061e 0x89208ec4cf04de 0x293c2a289b50932 0x4743ca842b136e) (w 0x1c443cc8777099e 0x1e7c137879d0aee 0x17542eb81b8823b 0x22ea024c0490b3a)))))) (q (q (q (q (q (w 0x11443c9411d823a 0xbc40c188530373 0x10d444f8574844b 0xac435982250f2a) (w 0x12d41a6811d0556 0x47639a87631176 0xf2c6158c4b0de2 0x92c0b642258e9a)) (q (w 0x2c4c46a864902de 0x1e5400280a908a2 0x1e4c2a283c3015a 0x14fc38e854308f6) (w 0xbc43cc88bb093a 0xde65248574869b 0x22ec28b849d113e 0xd34155887d0efe))) (q (q (w 0x54024434d8ec6 0x2b9c16a82d30132 0x17d409b85e917da 0x214a00ac26f061e) (w 0x11ec3c9879508a2 0x1c443bb801510fa 0x12d43b182f10e6a 0x17b42d18ae68093)) (q (w 0x80c12982d30392 0x1a3c613807b04ca 0xbc423d8795032e 0x2d7a1dcc79f04de) (w 0x15d41328a4b0a02 0x1e540cb889f0d1e 0x21f415886b308f6 0x12d402483b90556)))) (q (q (q (w 0x1e741a6879f1176 0x30ac3b187350f32 0x36c092816c8093 0x150c38e83c2869b) (w 0x894024874c8773 0x145428b80148093 0x114442988ba802b 0xeea112c2f10f26)) (q (w 0x278c46f43cb868e 0x267a2cec96308b7 0x2b022eac673112e 0x56c16b861580de) (w 0x19265ab86648c87 0x192e2e385a70c85 0x11c1b984e70935 0x15fc06680d3072e))) (q (q (w 0x1fc44128979090e 0x1714314884d0ce2 0x48c16a85ef0bd2 0x14543ce485388a2) (w 0x29be1a7833e933f 0x472560c47b0f29 0x214c3c9411d9856 0x12413587350e22)) (q (w 0x214e3a6876305e2 0x2362625c0710efd 0x1e4c09182d50b3a 0x1e6442987951176) (w 0x1d8c178804904d6 0x244c60e48538e9a 0x1cd43598c0b0562 0x2c4c0e485da91b3))))) (q (q (q (q (w 0x17b45a087a10b46 0x30b416a849d0b3a 0x1e5445d87930246 0xbc439a87990306) (w 0x1bc42aa88530ec6 0x4743a6804904d6 0x164a08ec6f10e9a 0x30843ce459d81a6)) (q (w 0xb4c54a857f0406 0x17d42fb85e90ce6 0x89445d887d061e 0x1e4c228876305e2) (w 0x9fa112c26b1582 0x1acc347807b069a 0x63c0ca81970daa 0x474112816f0ec6))) (q (q (w 0x474560874d0092 0x166a024c0490502 0x17a4321411d860a 0x134c59642258b7e) (w 0x214e27f8c2c8c87 0x285a54ac0490f46 0x3086285858f1446 0x7443cd4c4f8f32)) (q (w 0x13fc3ce8b890a26 0x314e2a288e298a3 0x314429184d31175 0xd7c1ac852898a3) (w 0x313e627859a98ab 0x155462bcc51023a 0x1a3a62cc0490f46 0x56c37882651896)))) (q (q (q (w 0xbbc18885f50b7e 0x1bc436a81170ec6 0x312e3a68c5904ae 0x149a4b4c62512d1) (w 0x8942fa4c5b91be 0x317600f8644844b 0x13fc48683830a4d 0x133c2b9849f1496)) (q (w 0x21f4602854d1126 0xc3a62fc7990556 0x1243d18c5f044a 0x1d3436a811705de) (w 0x1bc462c8c4b0ec6 0x16fc3f88792844b 0x95c15883130bea 0x472625c6f10e6a))) (q (q (w 0x317e02487a318a2 0x1e8c62f8c51189d 0x1bc46058c4b0092 0x1d343b182250d66) (w 0x16fc2fa8c1c9897 0x1b54177811714ea 0x1d3411286b31896 0x89637887630e6a)) (q (w 0x2aca53ac0330115 0x13fc5af4c4b88a6 0x145443e8c4f8f3a 0x1ddc3bf88bb002a) (w 0x1d8c02487a30e22 0x563a6879f0e6a 0x1e8c54aca950b1d 0x314600a82e90092))))))) (q (q (q (q (q (q (w 0x142426d8a4b0ae9 0x15546284c5f858e 0x142c2cd4c51844a 0x317e3cc8c5f18c3) (w 0x176c631cc0905a5 0xc3c2fa81370bd2 0x1cd43a687a110fa 0x26e2632c26b0ec6)) (q (w 0x1e8c00a8c6518be 0x5662885550092 0x54c0cf82411709 0x2405580a3029e) (w 0x163c29c853b15a6 0xbbc36a82810b1a 0x1d34628801505d2 0x563b180490f46))) (q (q (w 0x9ac13782250f3d 0x1bc20a9c7350e9a 0x193c60d422591b2 0xba454a453b822e) (w 0x1243d18015044a 0x180200ac1530ec6 0x11c112c3c906e6 0x121424380cd01a6)) (q (w 0x1fc441289bb088a 0x17bc2e28629109a 0xd143ca812305aa 0x1ddc50b846b0f26) (w 0x1bc438887990f2e 0x45c46d464f8896 0x34c01f859291b3 0x45c4ba815b019a)))) (q (q (q (w 0x171409f82290b32 0xab416a85ef0b76 0x1ddc188830f055e 0x1d8c39a87110f2e) (w 0x2ca201fc1170896 0x236401f42ad89b2 0x1bc439a864f0daa 0x34c0228224807f)) (q (w 0x11142428487019a 0x5640ad82d91376 0x16fc2f48857109a 0x89609185f50bf6) (w 0x11c16c885b1375 0x3340698593008a 0x193e091815902b6 0x111424283b1082d))) (q (q (w 0x17042df88970c66 0x17fc2e8879f0c9e 0xabc21b85990376 0x1ddc155887d0566) (w 0x3f439a87110f2e 0x105e3b18123068a 0x1a3c0cf83a914e9 0x193c037859904b6)) (q (w 0x1c443cb877702b6 0xe822ffc2570246 0x18440d5825b06d2 0x180c18f85d70376) (w 0x121c02683c906e6 0xb644dd8445090a 0x16fc2f588970c66 0x105c18985ff0b82))))) (q (q (q (q (w 0xd143ca8123044a 0x1b5450b846b0f26 0xfc17682ef05d6 0x1c443cc87970eee) (w 0x112c37887630e6a 0xbb41e48314807f 0xdcc2228291090a 0x18cc60e8ad10626)) (q (w 0x89451888970b46 0x25442e085c30b7e 0xd143ca81230fe2 0x1ddc50b846b0f26) (w 0x112c38887990f2e 0xbbc29d41bb8562 0x1acc60581bb0daa 0x1d340a98015007e))) (q (q (w 0x1d8c02487a30e6a 0x30e462b40158de2 0x5d436a817f0d1e 0x1bc400a80490f46) (w 0x214c2c740158ec6 0x54e0cb8ac0807f 0x21820ddc5451219 0xd941dd422588a6)) (q (w 0xf241a3826d0523 0x247416a8447090e 0x1e5422988651896 0x11ec3bf8793128e) (w 0x17ec2f48857109a 0x1cd43cb83110bea 0x316436a82ef002a 0xbae12b87630e9a)))) (q (q (q (w 0x1d8c175818f1581 0xbae62c86d5002a 0x4dc2f48c6315cd 0x8c418342ed84de) (w 0xc7e2a6858c862b 0xe7413683c90521 0xb546258447090a 0x17a442b82ed109a)) (q (w 0x21f418785f50bf6 0xbbc39a87970f42 0x9b63b1818f08a6 0x9b445d8515189d) (w 0xbac36a80490f46 0x1e4c62c89470efe 0x5423d87950e9a 0x17d42f4891c802b))) (q (q (w 0x7fc5968b588093 0xa464c7852684db 0x2472175c26d18c1 0xdce31e82ed8b4e) (w 0x201c27d839b13a5 0x15d42a284010af6 0xe863cd889f174e 0x201c2a28401136d)) (q (w 0x14a427d839b0af6 0xeee3cd889f16be 0x26942ba83df12dd 0x1e6444f8b5f174e) (w 0xe2419643c98f36 0x238a20bc527118a 0x3342ce453b8ff6 0x14fc62984c48b3b)))))) (q (q (q (q (q (w 0x2bc13f45d7893a 0x180e27f85268bff 0x105a308cc0b0de1 0x16742cc441787ba) (w 0x114409185d48c9f 0x22ec0ed85d6900f 0x30f445245d7802a 0x80c45d81db093a)) (q (w 0x1fec2eb826b1072 0xbc40c1830f0bf2 0x30b400a874d0f2a 0x2d3c2cd45d78f42) (w 0x267c45d849d10a7 0x1acc0718bf70efe 0x1bc43c984511592 0x1d3417887950bae))) (q (q (w 0x175e3d180150f42 0x190427284b7035d 0x1fec61a857b0ac6 0x17dc2fc84130ce6) (w 0xc3c46a8867013a 0x654433409d8306 0x1e843ca86b316ee 0x290c03d834c896f)) (q (w 0x63c0ed868f0daa 0x235445d816f02a6 0x54071879308a2 0xbc43cf809d0de2) (w 0x1ddc3cb874d0f2a 0x175c3cf8bb3096e 0x1e843a687a305e2 0x54e24e8b12813b)))) (q (q (q (w 0x76c56b879d01ca 0x543bf88bb0a2a 0x1e8415f86b30556 0x2b5c45d44b7813a) (w 0x192a272c01501c6 0x23dc42a867b04ae 0x60c17884510246 0x1e7c3a687950f26)) (q (w 0x139437845d78f42 0xafc35984b70bae 0x1e8c3d0809d0556 0x48c4358806813b) (w 0x1e7424e883c896f 0x22ec28b8515113e 0xb0c2cd44e58efe 0x190610584f48baf))) (q (q (w 0x192e117823b09e9 0x149c294850d148d 0x201e1d28b688eef 0x13ec14848558eee) (w 0x97c2fd898d109a 0xb142eb830f0d66 0xbc43ca80150556 0x218604e874d0f46)) (q (w 0xe8244fc1271751 0x17ec339884d1862 0x97c18885d70bee 0x1e8c178879504ae) (w 0xe8600a809d0e9a 0x19cc4268c310775 0xbc43ca85f70bf6 0xaac61883c88777))))) (q (q (q (q (w 0xbc41d083bb061e 0xe8604e874d0f46 0x22ea1ddc5130791 0x345d4833703b6) (w 0x1e6412f82630bae 0x13d21e4c015013a 0x309c2938a231522 0x166a46cc20b0a06)) (q (w 0x23642eb8c25039a 0xf2600a809d0792 0x1e8c3ca81b910c1 0xf243ce85550776) (w 0x6e604e83a10de2 0xe8603782031149 0x2b5c1518b81168d 0x6e43b143bb83b6))) (q (q (w 0xd3444f816c8373 0x1a3c16280e300f6 0x65c37886d50d66 0x5bc0c1818f032a) (w 0x1d8c00a809d0372 0xe8416b409d8f2a 0x2d220dcc123104a 0x9b21d0cb9f1062)) (q (w 0x2e7c126426d84c6 0x13fc2cd825f0416 0x2e045a443c98f32 0x9b41e48c2c90c3) (w 0x15541d043c9802a 0x54616879909fe 0x256a1d0c09d0792 0x17ec42684870896)))) (q (q (q (w 0x164436a82ef061e 0x149c511856b0736 0x175c2aa82eb0a46 0xbae00a874d0556) (w 0x28c41e4c4530f25 0x2d4408b82a5017a 0x76408e88470daa 0xe6c26d8b49169a)) (q (w 0x180c59688311446 0x1e6427f85550776 0x47617580150e9a 0x1e742aa83bb1881) (w 0x4761758015023a 0x20c446c84db1755 0x1e6427f85550a46 0x4743788c2d002a))) (q (q (w 0x1d8c3ca83a105d6 0x7fc4d8409d813a 0x159c1e784cc823b 0xea429442eb8ac6) (w 0x30e412943a189a2 0x49c42381d90753 0x38c03d834d02da 0x1bc436a86b30d1e)) (q (w 0x60c0c78195032e 0x1e5400a809d02de 0x2624429409d8ec6 0xcdc07843cf893a) (w 0x6e413586f10552 0x540ed874d0882 0x17d42f485bf0bee 0x95c15583ba81e3)))))))) (q (q (q (q (q (q (q (w 0xcde1788a59061e 0x1e7c5d980f10f25 0x543d087a3079e 0xbc445d8337185a) (w 0x543b1874d0f46 0xf3e0ff852281e3 0x3c2220c47b187d 0x2c3a272c01509ca)) (q (w 0x175c19f86f1000a 0x17a452785750372 0x1e4c21588a30b7e 0x76c19b84cf0bea) (w 0xbc404e87991176 0x3c43b1874d0f46 0x3c661684e5002a 0xea20dcc4dd0659))) (q (q (w 0x1bc34788bb03b6 0x542df882513aa 0xea63a687930efe 0xaac00a83bb1175) (w 0x17d4188830f04ae 0x11ec37887630752 0xea604e874d0882 0xbbc36a846b007d)) (q (w 0x3c404e87630e9a 0x2e0a01fc3a905d2 0x217441240f1839a 0x4241dd84e08753) (w 0x994294808d0402 0x10d4216843300d2 0x1b540b780150f32 0xeac0bd86b302ea)))) (q (q (q (w 0x11ec378817f0d1e 0x42604e803f0ec6 0xcb461c83a11175 0x42424b846508d2) (w 0x5fc36a868f0756 0x1e6423d86f102ea 0x1d8c01f816f013a 0x2764d28522807f)) (q (w 0x4263ef85150f1d 0x1e32215c2b3061d 0x1db2220c7dd0a2a 0x1b32270c7610a2a) (w 0xecc2ca44e58566 0x1f9422887b08baf 0x214e1038b0c8fbb 0x14ca42ec39f0f1d))) (q (q (w 0x1c43c7489f8766 0x236e1098a3491b3 0x1c00581b10551 0x2172471c511001a) (w 0x217624284870812 0x251e10980771419 0x56a4b7c26304a5 0x72412949898fd2)) (q (w 0x15d24c6c25700de 0x96c189498f89b6 0x21ec4d442af855e 0x35c366487b81ae) (w 0x269617e86d2933f 0x14543ed849d0fc1 0x2b9445349b18a2e 0xc2c1724a319152))))) (q (q (q (q (w 0x8dc5af4a35842a 0x133c4d14a47847e 0x29d613289629347 0x2a2254ac1fb0ae9) (w 0x102434e4ac180de 0x2a7242ec85d090a 0x2a725a3c6e316de 0x2d1c22f87e51666)) (q (w 0xd7c01c485d90ba 0x26d428b87c2953b 0x12b419284af0f0e 0x2d1e26b84c68f87) (w 0x2d260a3814105c5 0x1e025a8c2350a4d 0x12142448451073e 0xf741ad843a96d3))) (q (q (w 0x9425c2c5730ae2 0x2eae1038ba984ba 0x1aa260dc07704a1 0x1ab2143c8f1050e) (w 0x1afa478c8f11252 0x32c35149298a2a 0x1a42612c3eb1816 0x7341294c31873e)) (q (w 0x2c5fd4c3584c2 0x30e62a6897c97f7 0xaf637384530579 0x30fe006800b0265) (w 0x310615282c111c5 0x13ca310c7cb0c41 0x28e23e5cbc717f6 0xe6c3014a398602)))) (q (q (q (w 0x2efe1808bbe989f 0x2c628c1b10545 0x11cc4384c53800e 0x2ea62bc3290656) (w 0x1a4262cc0a107ce 0x276a62fc69f08a2 0x2fec1734c6187ce 0x25a45044c638a22)) (q (w 0x2fec61f82e692d3 0x319628a877c987f 0x2b8a633c5111881 0x28aa466c91d119a) (w 0x1eaa515c4090566 0x46c3694c69899e 0x7545c14c6b8f02 0x12ac25385609707))) (q (q (w 0x180c5118a90894f 0x15d22b0c4ff09ea 0x35c39b4a91899e 0x99c3e54c6d8f26) (w 0x187a637c4ff0c06 0x6dc1dc49a19342 0x307a638c27917a2 0x19c0a84c1f825a)) (q (w 0x30fe2888c3e98e7 0xbfc17282330295 0x1c0068c1698eb 0x31de2df8a88982f) (w 0x4e2631c30118c5 0x31ca63cc003000a 0x143c2c74c73860a 0x314a287c30508de)))))) (q (q (q (q (q (w 0x6d46284c538a22 0x31ee0f982a698a3 0xdbc1ff80030681 0x31f626985288683) (w 0x2cda620c2791881 0xee263fc507060a 0x2c6a640c2a501ba 0x140c1214c838932)) (q (w 0x1312642c067041e 0x1a02643c1ff03e2 0x6da644c18f032e 0x3102645c49f03be) (w 0xedc2224c8d94e2 0xb1c4c743b7888e 0x270628089c0931f 0x323e15984090acd))) (q (q (w 0x180c27f83571699 0x324631c8357965a 0x2fec0058bc7083d 0x139627286e29927) (w 0x325639982b30f1d 0x18c264bc0b90225 0x32660058007001a 0x43a64dc30515e9)) (q (w 0x1b4a64ec42f0172 0xecc29a4c9f831e 0x11443d64ca184de 0x8f40a64ca38fc2) (w 0x17fc29f4ca58612 0x31ec08845ff8a7a 0x8fc2794c7b8582 0x2c6e0e48b1a994f)))) (q (q (q (w 0x1964654c5c702bd 0x32b60bb86d09957 0x2fea657c50913a5 0x32ce0fd8cb1845e) (w 0x32d6288800d0771 0x32de22985e31411 0x32d265cc5110771 0x2ff265acbc708fa)) (q (w 0x10041ff4bfd8a22 0x32f607182a69977 0x149a629c00d18a5 0x2e5c5fd45f18be2) (w 0x6c25cbcbc7083e 0xa9415189d701ba 0xaf60bb82bc997f 0x4ce17188890265))) (q (q (w 0x1ab2444cb850b19 0x1a8a660c18302fa 0x32e2661c183032a 0x1c5a65cc00d178e) (w 0x3316006800b000e 0x331e35884150f1d 0x19fa662c7a91989 0x331c1cf869d082a)) (q (w 0x305a664c485090e 0x151444f46958d2a 0x1b1420a87e4982f 0x12142288b32882b) (w 0x114420a4b338912 0x1af2665cb331992 0x18945b34ccd8816 0x14444494ccf82b6))))) (q (q (q (q (w 0x248426f843a9127 0x24fa668cc050ba2 0x2c9c5b44cd3803a 0x33246658c5f0f66) (w 0x1d7c09187b2964f 0x317e1c1847096d3 0x332607680f3036d 0x2f2600580071791)) (q (w 0x2c32595cb2b0e9d 0x4643a74ccb89a6 0x2dc0854cd58d9e 0x25d43f886d699af) (w 0x326636d8c9892eb 0x2bb25bfcb7f0f39 0xea576cc5103be 0xee043808906b2))) (q (q (w 0x3092042c0190109 0xc0c64d4359851e 0x2d761928b5c984b 0x32121a6c1990699) (w 0x2e6c4604c8584ce 0x24d619289349183 0xab2254c4a90b91 0x7143bb42ad8646)) (q (w 0x1dde0e288548b93 0x308242ac1c1180d 0x2e6c04e4c07838a 0x308624e853c813b) (w 0x24d2642c2ff1909 0x2e6c20b493586aa 0x1dde1338776882f 0x32da080c18f0201)))) (q (q (q (w 0xc14603417782ee 0x2d4e1918b52980f 0x326e07780eb0365 0x120a11ac23517f5) (w 0x46c3724cb78236 0x336e0bc868099b3 0x336a4bbc9770d45 0x2c4a66dc97702e2)) (q (w 0x1c005800d0362 0x1afa66fcbc719bb 0x25f2670c79d081e 0x2232671c4b30656) (w 0x9dc0da4ce5839a 0x1d34204875099cf 0x60008a9a8e9b 0x1e0a54dc673157d))) (q (q (w 0x1e4255fc7b90a2e 0x315401c4ce98a2e 0x1c428b869698ab 0x2e74038887699d7) (w 0x1c0434f86c50f22 0x5e434e4b9d8f46 0x33be22887aa99db 0x215c16a89dd1565)) (q (w 0x11645d64cf18bd2 0x33ce28a8788975b 0x1a0a674cce90fb5 0x336c4bb86c7030a) (w 0x25de5ab824c830b 0x1bca3a6c74d0eb9 0x2fea5abcc111802 0x1dc2e54cdb840e))))))) (q (q (q (q (q (q (w 0x944119803a8b97 0x330466186ec8077 0x64e0c9868a99eb 0x2c2658481971661) (w 0x186a598c1b71779 0x4a43184cf788a6 0x64c3564cf9825e 0x2dc0cf810a99f7)) (q (w 0x32b665686ec99fb 0x1b1a67fc3bd0a81 0x32b4680c18f0306 0x1d840c186ee995b) (w 0x1dac0c186f89a07 0x43c476810a8ed7 0x1c240c1860491db 0x4bc098863a9a0b))) (q (q (w 0x1eac28b87809a0f 0x144c28b878a9a13 0x342c67987d49a17 0x1c2e385832c99e7) (w 0x342e3ab85170e95 0x343613181cd0499 0x1b42687c50301f1 0x1b4a22fc77308be)) (q (w 0x1be2688c6dd0a2e 0x2b42a14b6196c2 0x65433f4d138156 0x2d9c3774d15832e) (w 0x60c45c4d178df6 0x11dc2384d19914e 0x1b440c6868a9a37 0x60c3b4418d9912)))) (q (q (q (w 0x145c3c74c898dee 0xbc425b4d1d8fb2 0x205c16a4d1f8bd6 0x205e2fd85ef061e) (w 0x336a690c17b0d61 0x348e129825503ee 0xb3267fc55119fd 0x6d462882a901c6)) (q (w 0x1482692c1bd0362 0x2fb2693c4af0962 0xd643084d298556 0xbf42a388d48c23) (w 0x34b605d810c9a57 0x34be3a585150eb1 0x1eca698c8f10e5d 0x2e242934cd999b2))) (q (q (w 0x1f8428a87909a67 0x5fc0ba86809a6b 0x34e628a86de9a6f 0x14543e34d3b8da6) (w 0x48c2224d3d8f0e 0x18963f886251a7f 0x317a564c2f11591 0x14543d64c5f96a6)) (q (w 0x340e68187829a83 0x350e3dd81830ed9 0x350a6a2c1830ec9 0x65c3464d478a2a) (w 0x1d926a4c7830ec2 0x1a626a5c691032e 0x35143794d4d832e 0x353e6a186fa9a8b))))) (q (q (q (q (w 0x1b5a6a8c5150f75 0x1bb26a9c6f302ea 0x355636886ad02e2 0x30a26abc17b0d41) (w 0x1d92179c11b05e6 0x188c1894adb95b6 0x30a615a880a8c47 0x307660e80c50fd5)) (q (w 0x1eaa5cac4ad1729 0x21ac2ea4d598a2e 0x356e28b87da90d7 0x3576190832308e1) (w 0x1a4a6a6cd4d0f75 0x345668a86b70322 0x1eb63d685150f01 0x18d42fe867311d1))) (q (q (w 0xbc41cf84870c7a 0x1e043d287650d22 0x357e2fb8a5691d3 0x35863c18c951a3e) (w 0x1a6468f85c113a9 0x358e09185150f76 0x76c2fb8a971a65 0x358c3c18d611a3e)) (q (w 0x28c467984e113c2 0x317c0c08d2711d2 0x11e423e82cf0896 0xe0c1ec8470952f) (w 0x151427d85270a82 0x15f42bf826504d6 0x215c2d3867105aa 0x350c0918b670c56)))) (q (q (q (w 0x1ddc586457d8896 0x357a5b3c4cf12b2 0x1d043ef8d1f0566 0x357e6b085150f76) (w 0xaac126820311e5 0x33cc6af83bb03b6 0x340a479c12305e2 0xbc451888f30afa)) (q (w 0x2d9c3d6826509c2 0x11e454b8cf304ca 0xe2468d457d88fa 0x18d254bca2d093a) (w 0x267424382570be2 0x1bd43778683073e 0x169c55145f185e2 0x11c433d83d907c6))) (q (q (w 0x112c27d83890afe 0x17dc2f4886a933b 0x149c12b8a590bea 0x317c2f88123133a) (w 0x27522f8c2f10896 0x33122f1c39f0bc6 0x19d2435c26904ce 0x18d414846758706)) (q (w 0x112c1788d1f133a 0x60c2f882650246 0x229c55f88b91a12 0x11e423e857d152e) (w 0x48c5548d3e8523 0x17dc68f87828afb 0x95c1328a591ac6 0x351c68145f191e6)))))) (q (q (q (q (q (w 0x17c651884e10be2 0x23ce1c18389125d 0x262e00280a71315 0x356a4cec4db14c9) (w 0x11e4551cd35152e 0x22a2148c2910f22 0x29c3334aa99a7e 0x199e1628bb8814f)) (q (w 0x12de2e085eb096d 0x23a25b3c1751aad 0x105c13281810be2 0x22f43f3847d0896) (w 0x17c614883f50916 0x1f9c2f88a97125d 0xe246ae83f5117a 0xa441ee848b08e2))) (q (q (w 0x127c2b4853c8be3 0xe2445e89e10a42 0x22f43f383dd08e2 0xa4424585f107ea) (w 0x1d9409186ec91d3 0x17f42d38a5905b2 0x2afc67a84850c7a 0x95c2b4854104d6)) (q (w 0x100422584170a42 0x80c45e87e70916 0x17c4214847d09ea 0x22f454588e9152e) (w 0x11c41c48d5d07ea 0x17c614883dd0916 0x17d42fc892519e1 0x22ac15f8187061e)))) (q (q (q (w 0x336437287b30896 0x10643f286c50ee6 0xa4420084210846 0x1e42148c5f10fa6) (w 0xa4614885f11546 0x1d84377817f0d19 0x1b640ba86f48833 0x1e0a211ccad0ece)) (q (w 0xf441e545f19aa2 0x25d424384850122 0x16ec2e2884d027a 0x13b41b382d70bde) (w 0x2466088aa9088e 0x300c16b82570c29 0x17f42e385a70622 0x1e2c17780910c56))) (q (q (w 0x24660887850da6 0xaac15983bb0e81 0xf8c67885f5061e 0x9941d08675065a) (w 0x1b7c3ef869905de 0x17c404885150bc6 0x14ac22584e11462 0xa4462b83eb1822)) (q (w 0x246679847d08f2 0x1d21e8c86f02b1 0x209424385ab0106 0x171c31985970626) (w 0x18ac42b803d0bfa 0xebc1df8d3f0e1e 0x2f406680d307fe 0x325439981dd07a2))))) (q (q (q (q (w 0x1bbc091870d0eea 0x134426388a30392 0x11e43c1847d0672 0x1e1c3b08a1719e6) (w 0xf604882910896 0x285c03ac2650741 0x48c2f187c70d32 0x2441488a310a2a)) (q (w 0x11e423e85f1007a 0x60201eccf30896 0x20e23e847900ea 0x432069c2651445) (w 0x33ca06fc0b701be 0x17c46448a170106 0x11f401e84230522 0x288a01ec7ad08f2))) (q (q (w 0x289c239408389fe 0xe86516849d0712 0x2afa1e8c291157e 0x1edc1e88a17143a) (w 0xf4601e829108f2 0x203a2cbc3211509 0x33fc24382e904d6 0x24bc239839b169a)) (q (w 0x165c22584ff11e6 0x12041d08c110902 0x315c23e8d090522 0x16ae24082910742) (w 0x2e542368a1d0659 0xf41e885ab08de 0x98c5e345bb8522 0x13fc041805f1a1e)))) (q (q (q (w 0x11bc5ca846d065a 0xa4401e83d10b56 0x1dc68243d18b76 0x34e27f80d28b77) (w 0x11bc2368b95065a 0x11e423e81810846 0xf6148803d07a2 0xf4668a8cfb0ecd)) (q (w 0x29e1fe80a7107d 0x19d21fec54d136d 0x11cc5708511046e 0xff424f8a270a7e) (w 0x11e42a6894d0bb2 0x11b626c8a1687fb 0x15342b785d907fa 0xd021fec291007a))) (q (q (w 0x1f2c465837f0ca2 0x165c1d084ff166e 0x11e42a6894d0bb2 0x29c1fe846d0683) (w 0x15342e885d90ade 0xf614882cf007a 0xb52053c5810a81 0x327c3b043fd9822)) (q (w 0x165c1d088f288db 0x22f414880910c2b 0x108c1ee847307ea 0x24623e803d0916) (w 0x1e043d285ab1a81 0x122c23e84230122 0x7bc5e34091807a 0x8ec29e849f098e)))))))))) (q (q (q (q (w 0x1f9c20b85210b02 0x24450b835b117a 0xf41fc83f5117a 0x24450b8a330522) (w 0xf41fa88bd0522 0xc1c11b84168123 0xa442a68ae1059e 0x10841ee84730706)) (q (w 0x11121adc03d0122 0x169c60883fd13ba 0x16ae31988570c7a 0x18aa328c11b19e1) (w 0xba422187691866 0x18e41d782ab06d2 0x22f446187c70d76 0x285c3db87a90f0e))) (q (q (w 0x1084148844b06b6 0xf404884250852 0x11bc5ca8a168f6f 0x24421287b706b6) (w 0x11d201ec291007a 0x61c363409188f2 0xa466aa8b670d46 0xcb21adc9a50f21)) (q (w 0x11a45ae84951a4e 0x81c288442588ca 0x51c5a482e508eb 0x51e69781418282) (w 0x317c693896b09a6 0x1ede0e08cca892b 0x12541328b9b028e 0x236c5534147884a)))) (q (q (q (w 0x24401e8146884b 0x125601e8d2e828f 0x1e3c5938cc71205 0x111412b8622901f) (w 0xffc00c83af04a6 0xcec0ee80e7021a 0x4b409581450e1e 0xb8a00cc44b022a)) (q (w 0x2ffa073c2e508ea 0x203c00c80e705fe 0x57200cc4cb09a6 0x179c14b8313131a) (w 0x18f406285fd0b8e 0x25aa0a2cb270d62 0x11e462f8c950032 0x193a00ccd3d0122))) (q (w 0xabc189815d04b2 0x17f42e386730512 0x121c090863d0c6a 0xacc1cf80710bc6) (w 0x1f143ef86990e82 0xabe28a8c650e3e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,125355869667463),(5,125355869667467),(6,125355869667475),(7,657604719695413264),(10,117660227911766),(11,1282437145588709876344517400990511179273355296),(12,12656157509236778441396608821915422685580092930038479005949984),(19,14564114486),(26,954875282531164297),(29,435807186068978857755702050950),(30,133605495595067),(31,14362820694),(36,11843327642267988451354),(41,66497229585940075653529739),(46,7490224873471770607772),(47,129758144512204),(58,15503794321),(65,139103993143472),(66,114910240563337),(72,138553297920156),(75,58654213782778251633642296189116481565),(78,9298280537012527562924),(83,9335147006313444819122),(90,6715331001493094449206),(105,139103993143441),(111,65289927079803932852248712),(115,1026924081684218010),(120,1089973376754573481),(123,963870386419859607),(124,136355281420461),(128,4612122915974116999197),(132,16644915320),(142,1040455771153162409),(153,6936818042712249041042),(154,102265185861787),(155,3383607),(160,8412710695944817221789),(162,343045835007458119368838826764266163666975),(163,76171292807310782079099041),(169,8966176092743229816966),(187,3579078221848289452046),(192,123155906691105),(194,711654513233231905),(196,702614872478982169),(198,85771571437601),(201,648571676950536217),(211,80273610948643),(213,1342130966025822218),(214,282280554095039643588122443794),(215,194620672491619),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,1049464071731642537),(221,139103993299061),(222,92918531571846),(223,95117554827398),(227,16242262243),(229,1751956332824813574),(240,1035927981128999046),(245,14564352151),(258,1621353597059530792),(269,1053944578930204810),(274,29319808793399880902377501),(278,560806112327559904653583697038207839625245),(282,130307430113448),(310,139100704678057),(312,11289668611578937106450),(313,1040456869725134994),(314,2312442300355490579888528234397714),(319,102266796662930),(320,133053390700723),(321,133053122240658),(322,133053390676114),(323,1116992773347090489),(324,114859759342597481028821024),(328,86871888822305),(342,1121521666641961136),(343,2765610939156093148556322400625116033338048543),(350,29319808829440772280672285),(373,931043344219167655751412285492),(374,15975398314778928013338),(377,37782326473734976247775261),(394,103916332474524),(397,136355885326525),(399,1139547611231649980),(411,96722588789159843437436960),(416,5132066197314351243353199526248598),(422,716158662683549838),(425,127008761258150),(427,1139539913643360432),(428,711652309847171095),(429,1134992873239355453),(438,12175328513094859710474),(441,13023919262985399754778),(444,9187523510829668024504),(448,129207784546474),(456,12986944727638820380743),(462,12987052816778052313120),(464,626471110792954177138867232924),(468,11621858626440848990222),(475,57491443542417847953778846112267059206),(476,1094498968627724434),(477,127005942538416),(484,963823652813062173),(485,2312442309725920209139147519655954),(487,129754788659369),(488,123155504037921),(490,10551929440923711389721),(491,29319845736440270149992480),(493,138554908754131),(502,12618090910408166268998),(507,1135037413930541228),(510,94906506713487256108621874),(522,9298275989428407902297),(523,121510599196848),(524,86871082909729),(525,1121521666105204940),(526,1026940026482163865),(527,129207784259722),(529,123155906789409),(530,8965964399367662289030),(531,127005875372202),(533,11806461178467179749408),(534,1026944424662892697),(536,1121521666642092236),(542,1117015867454570648),(543,100067102228534),(544,16242262130),(554,129757473013905),(557,9187573050425703407825),(559,1134992874514653248),(566,85768417165345),(571,133605831188693),(577,29319808829438021958082586),(586,1094503367144300730),(589,262466865186225991416331452422),(591,15705358563),(592,16242229475),(593,1090000867430719627),(595,206716307021912),(596,32947139636544433371283490),(603,710651029405472784137509625887),(607,8117414157133615882380),(614,13724936101522781667380),(624,1916992),(626,9150404801458388541468),(635,9335174031210683580598),(638,4021867631413578522634),(647,139101979648157),(648,125356339462312),(654,1058460824954691726),(669,1896143544348737592),(676,13872496542212319518776),(677,26296350451642499535708185),(682,14362746966),(683,138555110105330),(684,136355885498580),(685,1116978477884440669),(686,138555110105300),(688,9335110970366580048016),(702,27808651527886044909617183),(706,139102986313901),(712,9335151509361906786461),(713,14351864145614343323654),(714,13651153631026661179442),(715,123160135016604),(716,14315123789751604543522),(717,117659288272982),(718,117570471175457090184601610),(719,11806479223652350337056),(720,15089887040847405711394),(721,3449143),(722,1932097572630560800),(723,3547451),(724,1860111448459337810),(725,7160294778276284340555670570369083),(726,1139536065151606984),(728,3449113),(729,3514649),(730,3547417),(732,3416349),(733,47757956977147945633456161),(734,129205167079578),(735,3383583),(738,3514655),(739,3547423),(740,1121512869407883437),(741,129204428611723),(742,14315123807345938333762),(743,14647165200672710262850),(744,1139547611231617208),(745,3285347),(746,1032515441575152628765896966170),(747,111830250545370408986271794),(748,16711983320),(749,11437526296992653131814),(751,36574286156372784414244886),(753,29319845682366284873023505),(755,3547447),(756,3383611),(757,3416379),(760,15705309280),(761,80273610948675),(766,3547457),(767,1099011914909302966),(768,2028448957264014187361744988487686),(769,139103993200816),(770,711649014735487006),(771,126455381295206),(772,15052993570294320398402),(773,262473514573395310948597170186),(774,12618009843415447429145),(775,2711851),(776,7896026205551489114135),(777,129205234262170),(778,42041866005989561992169435703224672412),(779,3383639),(781,284755528881373903497283764246),(782,3514711),(784,133052451061874),(786,27808651527885493341773846),(788,3514715),(792,702641815480746012),(796,16980418748),(797,1116972981198831736),(799,128654404550762),(800,129758144315565),(801,1139539913844588713),(802,1049465169229701254),(804,70730683680984159791423654),(805,129206173704365),(806,8486213926217247629345),(808,1022612225890252600466699935773),(809,3416435),(810,3449203),(813,2515308503280075497729613917339700),(815,11585118278274758623261),(817,37783396497499936803749944),(818,127005405561001),(819,1121514516997619865),(820,37783175050993312446734415),(822,139104865796269),(823,11806208973589243494429),(825,3416445),(826,14832738480),(830,3383667),(834,27808651527870649867649038),(842,94569275457552),(851,684627416971264024),(869,4464634531228745654297),(883,86441553801710807428620317),(898,819735405792378934),(899,837749804301860922),(900,80273610948672),(901,76473708711639128087331016),(903,80273610948686),(905,138550009200764),(907,80273610948698),(909,1008886590141939808),(910,133605831123122),(912,1135035764461666505),(913,1292583126337929242),(915,846779546229530781),(917,1121515066820493479),(920,1121524412534538294),(925,819708462119526425),(934,9150593984536695742522),(949,1035914782559707169),(955,136903426154641),(982,1917018),(987,1135035764461404329),(990,103372086810106440578695190),(993,1876182),(997,1062978719977930920),(1006,1135043453593067613),(1011,125359158403281),(1012,2629919),(1013,1445673074652561430),(1014,11437373169657520209951),(1015,1292568831210160160),(1016,10551947470165694996502),(1017,708176662734954054389416337430),(1018,1950155949793017888),(1019,1292568830941724704),(1020,102816283074587),(1021,3449209),(1022,71334297747781722267123744),(1023,36574286156377732283760672),(1024,1094503917638443206),(1025,284753715345052483775252078606),(1026,36574286124865180886564896),(1027,125358554357905),(1028,29319845686869884500393998),(1029,571996609764109550677930729494),(1030,13872496542762008059929),(1032,846779544618852499),(1033,103366643761299),(1034,100617260703894),(1035,1059731987518848873676346228762),(1036,309521584070549424160954171448),(1037,129205166981262),(1038,101167351931015),(1039,86441553801713007995387935),(1040,96719821358681035907727392),(1041,100617259786263),(1042,10551947470165694996494),(1043,86441775180659589822799886),(1044,118209782366343),(1045,1094477525801844870),(1046,11806479192865622130736),(1047,109962371203209),(1048,129758144102539),(1049,15772000395),(1050,139104596893867),(1051,2629947),(1052,309514328670813196232205615135),(1053,139103993397456),(1054,127558852821175),(1055,1139547611231568050),(1056,309521584070576447957808676896),(1057,136905573990601),(1058,1139513522008596634),(1059,963850593868234838),(1060,7969714099905478328377),(1061,13688047119174080364604),(1062,3514721),(1063,2892097),(1064,1445708812874547232),(1065,9298212983018318332075),(1066,8486322025807209447558),(1067,3383643),(1068,129756332269741),(1069,2842939),(1070,871585959133831136440144814112),(1071,37783211917454912755327005),(1072,101167352119462),(1073,1134987379708313724),(1074,29319808829428677921341469),(1075,309521584070535900715876286496),(1076,2629943),(1077,11879456858),(1078,2810167),(1080,16980418780),(1081,3449175),(1082,2810143),(1083,26599578080260235488075790),(1084,3088727),(1085,26296202859679909463449626),(1086,1117010367546572857),(1087,127005875388566),(1088,9150593984536427307062),(1089,2892119),(1090,133606032556210),(1091,1117015865104793657),(1092,626472924513693461712236642456),(1093,824241204979908742),(1094,129205167063206),(1095,129758144315579),(1096,2580791),(1097,76473745663674071601479848),(1098,1094504467595583658),(1099,3416411),(1100,1094503917571162290),(1101,12765664863547799822362),(1102,1139547611231748312),(1103,13651113095329869389874),(1104,15503769769),(1105,127558852591799),(1106,127005875323022),(1107,15436333086),(1108,15704768542),(1109,1134992872366907451),(1110,8929061886975671803965),(1111,9298212941231439749181),(1112,19647110820264355939139598),(1113,136904835317790),(1114,14832328853),(1115,15435685952),(1116,1884224),(1117,15436791894),(1119,102816149659787),(1120,1117022465396441256),(1121,16711983288),(1122,14564270256),(1123,2028466290842674116885172300431366),(1124,138553498763357),(1125,129206173802669),(1126,287236849089221411937397956634),(1127,6494024117452704669832),(1128,139104597278925),(1129,136351858475181),(1130,37783211921949166198521888),(1131,1135037413930401964),(1132,1116958680366063631),(1133,103366643654795),(1134,19647258443769736931311642),(1135,125359426797777),(1136,2028404384168011861222355525255174),(1137,1026921331898515606),(1138,13872496542762679066649),(1139,9298275992726473170974),(1141,55616491363022193669849224),(1142,455612715245090992391564951686),(1143,837764649587949706),(1144,136349642858551),(1146,11806925066270960648224),(1147,14020088512500852293692),(1148,3121467),(1149,129207784136843),(1150,1062972671053398160),(1151,129207784038539),(1152,42885047607325),(1154,139103993348266),(1155,127558852821161),(1156,129205167063182),(1157,139102985822269),(1158,139104597401820),(1159,711635265403674654),(1160,136355885498585),(1161,1445686270402904086),(1162,309519768837001462063827255318),(1163,127555161399438),(1164,12684992654),(1165,11409891470),(1166,11585073225236054728730),(1167,129757875929289),(1168,133605831155925),(1169,1139547061408858300),(1171,1135040155125456974),(1172,128653061644312),(1173,702630265642000443),(1174,1026942225639637192),(1175,9150648036531136757960),(1176,103916332523676),(1177,136351858401432),(1178,1135044011537080521),(1179,13872496542762007986201),(1180,113643639274792352479641625),(1181,29319661219450040407744537),(1182,9298280542513307254996),(1183,1094477526070509718),(1184,1094477526070542490),(1185,139104060407869),(1186,128104917188777),(1187,12550545547),(1188,119311374540934),(1189,1121530462063894697),(1190,136905573990569),(1191,1094498968359362743),(1192,27808651491856696322809878),(1193,309504657042854804172140847118),(1194,123617277192009961460531234),(1195,127007620407462),(1196,1121529913381945557),(1197,139104597278893),(1198,26296202859679909463449614),(1199,11806479192865420607517),(1200,819742551074037814),(1201,136904701509808),(1202,29319698144468883111936022),(1203,931027631282565655659077173273),(1204,264946977058585738679398146062),(1206,1022417731398590602),(1207,11342758030),(1208,29319698112917294823981070),(1209,544755278406032920444406988938),(1210,10552240204141474078742),(1211,1053944579198648486),(1212,12765709902292852490266),(1213,29319845736440270149648410),(1214,1099011914909532372),(1215,9335174031210079281335),(1216,133604756594739),(1217,5866758253904959512718),(1218,1396214294534086678),(1219,16926990841650492131721238),(1220,1445673074652561422),(1221,69521204589670402100715667),(1223,136903694557337),(1224,1855597951952060448),(1225,1121530463540412625),(1226,1589839395724034140),(1227,1008921229187940529),(1228,262474119589653374185372729350),(1229,136905573728425),(1230,136903694672041),(1231,6715317452202982998039),(1232,1544764912113598486),(1233,136904701313113),(1235,29319845736436971480547354),(1236,10551929453568162258970),(1237,824256049930616982),(1238,1121523865060974759),(1239,1121523315976634537),(1240,1135040711994867791),(1241,8966176093294126874824),(1242,1044962122311319752),(1243,136905574113496),(1244,1139547611231781084),(1245,12765561280205473407007),(1246,309519770017737215563648335942),(1247,36574286156395326617550880),(1248,129206375022737),(1249,73752592536779443454320793),(1250,1697892797673570336),(1251,1139544312227045589),(1252,129758144512075),(1253,15839133801),(1254,9335151509363786260680),(1255,1121523315976618184),(1256,1585381974309797920),(1257,136905037242576),(1258,10551893412126692425745),(1259,101167352135815),(1260,129207784399021),(1261,116560246309013),(1263,1094475876803010707),(1264,76171514168239667063529680),(1265,1121529913382019285),(1266,96768164503687),(1267,1589806406616678432),(1268,4612208486017445355549),(1269,1292583676697788442),(1270,1540340479806816278),(1271,1139544860908806301),(1272,900817241917956230),(1273,96768433021074),(1274,16617195862012337906097615151594356742),(1275,36573216146123571549315086),(1276,139103993348300),(1277,12617969311018800898073),(1278,849303339624973870246088081440),(1279,10551893412126692392977),(1280,10551929440373620023313),(1281,86748101947868244244430873),(1282,129208186962093),(1283,12765709898993713274909),(1284,10551947455322220896270),(1285,3039579),(1286,11409694862),(1287,9335169527061367455956),(1288,1049465722005758094),(1289,11611226254),(1290,119311374639250),(1291,1139536064882999453),(1292,9335169527061367455961),(1293,11806353092076122865689),(1294,1094503917571203273),(1295,1558361479949549659),(1296,9187573052624927908041),(1297,15839338672),(1298,1035927981263011974),(1299,1139544311555875029),(1300,37783211944482009621430304),(1301,299610809352780439751368302624),(1302,1094504467595583709),(1303,8929066404872709161106),(1304,16308748318),(1306,9298217461877927280794),(1307,1058449279075721355),(1308,1139539910891774106),(1309,1139547061408727245),(1310,1139543762403983561),(1311,1094477526137757862),(1312,65289816507427531120648328),(1313,8929061901822569136274),(1314,8929264565456209174663),(1315,136904701354157),(1316,1044962122311344342),(1317,1121521666105114777),(1318,76171514204268464082493656),(1319,1135044011537137865),(1320,8671005642622873198726),(1321,1139507474359107614),(1322,9335119983616638746824),(1323,11806479192865622130720),(1325,1139539913106481325),(1326,1089974476467519658),(1327,129756331581489),(1328,1139540462862180509),(1329,1139539913106366621),(1330,1121523865061089449),(1331,1121523315305275561),(1332,1139547610694746281),(1333,9335110974768116670676),(1334,1932159145617358880),(1335,117661771554950),(1336,8966176069101918019757),(1337,616563959642325039907743424544),(1338,136904701509777),(1339,1094478076094898330),(1340,53199119357155448965939336),(1341,9187577560622870315190),(1342,139104597016749),(1343,1089973926375932043),(1344,9335169523212271427798),(1345,36574286124867380446691360),(1347,93696068076206599713513494),(1348,10551929453568162258958),(1350,1139539913643598028),(1351,127557308981417),(1352,136904701575352),(1353,900812295659192457),(1354,1121515066820534441),(1355,9298253517067185291485),(1356,1094477525197996179),(1357,15385147566806989758493),(1358,1049431081818857606),(1359,623996742129862807912986591380),(1360,1121523315305160857),(1362,12618090910408166268950),(1365,16926990841650492131713038),(1366,8560316192426536075464),(1367,9335174022963675234521),(1368,9298280544163245916344),(1369,12765561280206010277917),(1370,116009685147786),(1371,15704965174),(1372,770207355635908746),(1373,1094503917571096746),(1374,11141259406),(1375,15436873824),(1376,10552181672741024563231),(1377,126456051654710),(1378,15436529718),(1379,1058448728715903115),(1380,37783396411922745173434393),(1381,138551150125212),(1382,846779544618852486),(1383,1026944424931295389),(1384,11806208973589042167833),(1385,8966135548799832473746),(1386,193138594659002634868287946758),(1387,127005942538390),(1388,80273879416966),(1389,83569394008097),(1390,11806208973588706598929),(1391,1040450824424702118),(1392,9335151502765642449052),(1393,111829918476942290041921591),(1394,1094503917570736158),(1395,11437499272096421175334),(1396,127008760782983),(1397,1067482319941329108),(1398,8523224525001234464906),(1399,136904701657254),(1400,49481848905753),(1401,136905037054153),(1402,102266125484090),(1403,125356138135720),(1404,846779545692659851),(1405,103366643810474),(1406,103366643810477),(1407,94569275572254),(1408,11544100928),(1409,95119165579410),(1410,100617260572807),(1411,1135043461848514738),(1412,716152614698098721),(1413,1135037413930442924),(1414,1135035764528513196),(1415,95118897176722),(1416,102816283992218),(1417,1040455773099180166),(1418,1094503917571063974),(1419,1094503917638443174),(1420,12416532649),(1421,127008760193063),(1422,9335142475223409205418),(1423,1135044010999939241),(1424,1139539913509134509),(1425,102815948292238),(1426,138548934877277),(1428,1044960472976752816),(1429,1008908581582118970),(1430,139103993397424),(1431,8486335539904827965599),(1432,623996742166607659126263726214),(1433,106394769933672195751084064),(1434,1116971880478941265),(1435,1139547611231781052),(1436,435806883542358030672054009992),(1437,129207784398986),(1438,127008962789590),(1439,9298203951079313735846),(1440,127008761053319),(1441,96768365830279),(1442,11812397191),(1443,1121523314097201318),(1445,11879563294),(1446,9335115476167445512380),(1447,15772434605),(1448,114361021866155),(1449,123159598211216),(1450,15906218150),(1451,86871888060443),(1452,128655344214185),(1453,97317383446558),(1454,1135035764461805769),(1455,136905037242544),(1456,128658296782878),(1457,1049465722005487786),(1458,1121530463204802729),(1460,1135009369000501275),(1461,136904701657257),(1462,15503999145),(1463,702640713217220636),(1464,9187528014429429596364),(1465,9150422813659485626426),(1466,1117015863091470423),(1467,1117015867252736089),(1468,9298212923638247186507),(1469,963853889651286094),(1470,1121498023584800846),(1471,8634085150470546735193),(1472,11812520075),(1473,8929264565456276480169),(1474,75264635291046463315312792),(1475,15637749902),(1476,1067481767030948006),(1477,8560298174177856389209),(1478,1053967119187017895),(1479,67707852749232456374354064),(1480,1008925627905581208),(1481,14027415690),(1482,15772459212),(1483,129204160364682),(1484,1925349),(1485,1876144),(1486,5111736737221653426897430506045472),(1487,9150648035428604969127),(1488,1094475325906346131),(1489,73448995856158052878172224),(1490,792721506018967691),(1491,136905574113464),(1492,95119165497486),(1493,102815948218510),(1494,114852565094406981922807837),(1495,8412490009115970584710),(1496,136350985945208),(1497,9298249001915302977622),(1498,129205234262192),(1499,129204428841126),(1501,1058473471016042667),(1502,9298276039463032807607),(1503,139102986395821),(1504,623996742166819330510323900585),(1505,13651113095330339184727),(1506,1139547061408465069),(1507,15235121320),(1508,125355869667495),(1509,103367400738063698075312153),(1510,711637464695160861),(1511,1094478076094898346),(1512,1094477526137757831),(1513,102815746203699),(1514,103367622207080622914215958),(1515,8634121186418619629703),(1516,101167351849095),(1517,136903225057464),(1518,102816283992203),(1519,100616723611783),(1520,1058470169796722827),(1521,127005942538418),(1522,8523422683936205406358),(1523,1094501713648107550),(1524,1040418382992457758),(1525,1040455773099319430),(1526,11437499272096421175318),(1527,124806986301610),(1528,1121521114201645228),(1529,9187577545775906095256),(1530,94569275523096),(1531,100616656593046),(1532,103366643785875),(1533,125355869692072),(1534,9298276039463166902440),(1535,11544100942),(1536,85765866643483),(1537,10552240204141474078734),(1538,1139547611231748280),(1539,139100033491101),(1540,11811512359),(1541,963870386016215063),(1542,123156846411872),(1543,544755279439118145865691332752),(1544,711654509138894875),(1545,6862891406993494630427),(1546,7896044219949998620695),(1547,13651694059681800183858),(1548,11437373169657520111647),(1549,96768432939147),(1550,19647258425742143007178777),(1551,7896048723000072126550),(1552,1099011915513651410),(1553,1099011913835569335),(1554,1139514620849135674),(1555,11409809553),(1556,571996609764109550677863374870),(1557,14362173526),(1558,15705227350),(1559,720663361889706119),(1560,648571678695759951),(1561,15975317252734481530905),(1562,100616656527502),(1563,1067455927836582058),(1564,9335174031210079502548),(1565,129207784308875),(1566,1040455773099180175),(1567,8412557565311149392028),(1568,73450656099160081095139478),(1569,101167352119431),(1570,1670868451063119914),(1571,1121530462734844057),(1572,1121529913650503849),(1573,12765583798204147130397),(1574,127558449758353),(1575,139103992938577),(1576,828762946549137542),(1577,1026921882392559784),(1578,792725903058739334),(1579,139103590678684),(1580,134700644655253),(1581,1062974871486234800),(1582,1049465169229701263),(1583,1135030266232447120),(1584,134702188167317),(1585,9335079425928473149594),(1587,8412539550912639869078),(1588,136904834859098),(1589,85767141941275),(1590,963870381855465495),(1591,9335110972567750770833),(1592,73450139590326567721648266),(1593,76472675437228434505547921),(1594,6899861494274374975636),(1595,15237402448290388369422),(1596,102265185853575),(1597,7969817691493806317718),(1598,127007553093801),(1599,9335174031210683146397),(1600,73450582433781526690152601),(1601,127004733890631),(1602,1058448728380383377),(1603,127008761127081),(1604,125904685375521),(1605,8634098644228005576842),(1606,601709891897159250223108923542),(1607,113643491624268673533354039),(1608,139103993036976),(1609,129207918493864),(1610,1116992768381034553),(1611,65289853400915678606860424),(1612,94569275555868),(1613,824252750724522122),(1614,75263491412736369298186390),(1616,111829881506892948957519927),(1617,1135035756072149085),(1618,623988277693617480518136447124),(1619,1058470169930997930),(1620,1950075682826665998),(1621,1670852505929695246),(1622,86871888371745),(1623,1139547610426245325),(1624,125356205236392),(1625,128108406907051),(1626,1094500065320698015),(1627,29319808829438023770046493),(1628,1094500068139303080),(1629,968389381894357081),(1630,828762947891486873),(1631,828762948696744074),(1632,83569393541151),(1633,711652310518341665),(1634,11544100954),(1635,1116976276981882958),(1636,1022435325195247754),(1638,8486186877131357364311),(1639,264946977058585738679398121486),(1640,5132066197314019215469570044534936),(1641,8965959893569615552647),(1642,837755296490446875),(1643,55616491367525793297227912),(1645,125356876325032),(1646,8523422707028029964456),(1647,1040456872610857128),(1648,8634040080387332194393),(1649,133606032556246),(1650,1058448729051627689),(1651,842273747645841542),(1652,16913318012),(1653,1035907084434268175),(1654,9150233644879191466009),(1655,1035896640617848925),(1657,1917158),(1658,86871619936289),(1659,284755528844466903997535723542),(1660,6899798441129537486876),(1662,55616380669045303061651592),(1663,1139544310817661106),(1664,711654509541597217),(1665,123155906150433),(1666,5829828728713110102049),(1667,9150427321111833264248),(1668,1884250),(1669,15436562490),(1670,12282314921),(1671,136355214311597),(1672,15436316700),(1673,133605830647955),(1674,1008889889078911009),(1675,104580717184511244448808986),(1676,126454441189409),(1678,16644882552),(1680,684590028676145183),(1681,1026923531794169998),(1682,9150409306712719835270),(1683,1876176),(1684,11437814554856864014358),(1685,309521584070553915114117136413),(1686,534854175943384603354314457224),(1687,15704997946),(1688,1116992773347082297),(1689,1053956674497675430),(1690,16913350780),(1691,702640711069343775),(1692,128653330079772),(1693,15704752156),(1694,1917157),(1695,12765561280206010277919),(1697,1053965465220816927),(1698,86867928891425),(1700,123154966626337),(1701,79171347496993),(1702,8634085111984552419361),(1703,1053965468711075873),(1705,711654509071835169),(1708,15435776079),(1710,138553499295945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087674,get4 s2087674 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087674 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fec1898a5f0acd 0xe2431e86370bfa 0x514200841d1666 0x1e3c64a87330032) (w 0x28c42f88d3d055e 0x125423e844b09c2 0x6623c8c5f028e 0x2cc4499821317dd)) (q (w 0x28fc07680e9177a 0x9e40ed88290552 0x51400c8d34828b 0x349c4f04019892a) (w 0x6623c8c5f0032 0x27ca0a2c1dd13c9 0x51e096812b0366 0xb6c0d983bf0a81))) (q (q (w 0xabe0e886651702 0x2ffc23ac5150c7d 0xbfc18d82af0c47 0xfdc5af8147084a) (w 0x5140a3842505fe 0x24424a801904ca 0x2bdc6448c0c8033 0xfdc5af831b055e)) (q (w 0x5140a3842505fe 0x11f400c818104ca 0x1eb40488479092a 0x77c079893e8033) (w 0x16c09581b2855f 0x33ca18dcbcf14ee 0x4ac0db40198032 0x193e0e88b4687ef)))) (q (q (q (w 0x203e19d81dd0991 0x20ac09581b305c1 0xfda212c8db084a 0x75415143f7825a) (w 0x1c3a437c27917e2 0x6ca45ec12d0256 0x2a5c68548e98426 0x23ce01e801908f2)) (q (w 0xc3c12b82e915f5 0xe241bf888e9207 0x1dc62f8528924b 0x9440e781b10c8a) (w 0x343c2888263049a 0xf8c611854104fa 0x24942388b9507b2 0x6410a8479152e))) (q (q (w 0xcac23848f391e6 0xf8c611496b8652 0x2c0c63a498d87b2 0x253413e8141178e) (w 0xf941f184770a82 0x2494238841b07b2 0x2fca0a0c96b042a 0x242238c3e3129a)) (q (w 0x11e454b8d0b0282 0x6601e801911e6 0x18f417482b11865 0x10a42428ae10d56) (w 0x63c225840107ba 0x1852048c7510d9e 0x50601e80190eaa 0x33fc1ee898b04fd))))) (q (q (q (q (w 0xe840a0847307b2 0x125423c80190b2e 0xe7c06986888283 0xc4c2fd884d090e) (w 0x60c3a8808304ae 0x50450b847d0dd6 0x6422587490566 0x1cb424a874b0eaa)) (q (w 0xf423c87510eba 0x17ec536860281a7 0xba4183830f046e 0x174415584ff166e) (w 0x112c3678091031e 0x2463a4854d0ea2 0x285c0a0c41b1085 0x1cb43aa809108de))) (q (q (w 0x11e424a80d30a9a 0x1db2048c019007a 0x2ffa069c6d112d2 0x19d412f884384c6) (w 0x3341b383ca91e7 0x11142238487090a 0x16fc42b884d02b2 0x20aa066c5f50bf6)) (q (w 0x84c13984d317ae 0xba42c58afb046a 0x334189830f04ae 0xf8c23b8cff04fa) (w 0x4644798473078e 0x1b4c3c58c950dde 0x1e0c3c287810ec2 0x112c69e852b07d6)))) (q (q (q (w 0x24400c847d0846 0x251c41540cd88f2 0x51433a847319fe 0x4642f1869904ca) (w 0x28c42f885150dbe 0x108c00c847d0896 0x33423c809108fa 0xe7c435869086cf)) (q (w 0xc4c2fd884d090e 0xf2e225867504ae 0xcec4358b811055 0x2f41cf83ff0d22) (w 0x176c14a84870392 0x17d42fd8137109a 0x9ac3d882b30f4a 0x1fec10282ea87ff))) (q (q (w 0x121c40286370826 0x191c32e839b099a 0x78c26985a10a52 0xbe417a8a7d198a) (w 0xc4c187825705d2 0xf8c67f83dd07fe 0xf2c23983c707b2 0x1ec43b287a50566)) (q (w 0xd9c3d387150dae 0x112c23e8423019a 0x24400c85770a56 0x33cc55b84b508f2) (w 0x6423c83a0819b 0x1b1c0c58682840b 0xdbc13285ca85d7 0x13fc497888f16a6)))))) (q (q (q (q (q (w 0x315c2cb861508e6 0x240c18942f58032 0x81417a809085f3 0x1e0a066c479019a) (w 0x60c37f420588da 0x60c37442f58f7e 0x13445eb43678e72 0xc0c21281dd101e)) (q (w 0xc0c31c8a1719e6 0xf2e00c80cd0122 0xdbc1ffc4ff111d 0xc0c23783cb146e) (w 0x33600c80cd0122 0x11cc1bf838909e1 0xf7423843cb944e 0x11c65e3889288db))) (q (q (w 0xfe429e864f093d 0xc0461f894d07ea 0x11f42a6846d15c2 0x2bea1fcc47918ae) (w 0xc041038b370476 0xfe4214894d187e 0x24423c847d18ae 0xfe600c80cd0a9a)) (q (w 0xb6c4a683f5107d 0xc041bf84f5187e 0x153457084730b0e 0x29f21bfc47d08f2) (w 0xf744a68c3f0602 0x13dc256847d06fe 0x3342a6809107f2 0x11bc0a0437f8032)))) (q (q (q (w 0xc0c31c8a170a9a 0x6404880cd06fe 0x29dc02d8bce8123 0x134c12f8c3e819b) (w 0x263433a870b0a42 0x11cc1c4838308fa 0x6423c8c570b2e 0x5060488495131a)) (q (w 0x50418188290635 0x24400c849504f2 0x641d08d0a8283 0xdfe01e84790282) (w 0xdfc50b8a1d1a15 0x50400c803d0eaa 0xe861808a7086ff 0x2444c6892508e5))) (q (q (w 0x74c16643f988f2 0x3cc5e8893f191a 0x11bc1818b950636 0x640a0837f07f2) (w 0x252c57a40f38122 0x1d542a68c7f142e 0x1f9c66483408283 0x24413286031062)) (q (w 0x13fc23c83cb01e6 0x3cc0a087550032 0x178c344803d0032 0x1d443758d010232) (w 0x504367847908fa 0x1d3c3a58749092a 0x64079803d0896 0xc044378bc6807b))))) (q (q (q (q (w 0x25fc15781b7019a 0x5062a68c23077e 0x2fc42e881eb0549 0x308c0a0849f0742) (w 0xf42a6897f04f2 0x6600c809101e6 0x1e3a01ecd3705d5 0x23e432f4091924e)) (q (w 0xe3c40440f3975a 0xe4c2434141872e 0x215c2e3863302b6 0x5060a084470c56) (w 0xaa441480ed0365 0xaac13588dc81db 0x7ae0ed8ad70552 0x2e9c267850b1561))) (q (q (w 0x2c6415342eb96be 0x2f7a1a0c8e3039a 0x1844374437f803a 0x12b446f43939816) (w 0xbce22c82f28743 0x8ec2ba81f71971 0x17641568af309b2 0xf2e43a83f2855b)) (q (w 0xe842d684310559 0x118c233897d095a 0x13642d642ad8a9a 0xab421085d90ade) (w 0x25a436742ad8a9a 0xfe63a7874b0eb2 0x17a0f0c01f03c1 0x2aca210c3a30a32)))) (q (q (q (w 0x3174128442990b6 0x1fc4609446d849a 0x17427c446f82b2 0x7dc594405d842a) (w 0x32ba24ac5530592 0x1fa452b43a38746 0x71a27bc825099b 0x5141268b130416)) (q (w 0x262456e459784ba 0x2407a4117822e 0x24c30045e38006 0x142c42c43d387a6) (w 0x18462a989b68c03 0x18564e9823b12c5 0x562323c50316bd 0x24e05f81030126))) (q (q (w 0x284a05fc8c50219 0x4c4563465d80fa 0x534083808c8ceb 0x10b424b410780d2) (w 0x7944aa41a5834a 0xdba0f2c313061e 0x28e444789250946 0x128e2838a5b1642)) (q (w 0x308a385caa50ec9 0x2941734805875e 0xa6c5ee427784ee 0x151c43c89368537) (w 0x246c005480997aa 0x201242cc2131646 0x76c26448058a8a 0x2cec46d805c90d7))))))) (q (q (q (q (q (q (w 0x2c6c1f9405d88f6 0x21be2d188730532 0x148c29384a10841 0x98c291487996be) (w 0x136c5b2488f89b6 0x2376525898e9127 0x29942b784950ae9 0x122c557449589b6)) (q (w 0x6e45354495892a 0x23ce1d9844891c7 0x125624a8435131d 0x2eba47ccc61021d) (w 0x284a481c00b000e 0x245a492c9030416 0xb1c5fd491784be 0x1ab4065872e924f))) (q (q (w 0x252e1438d30928f 0x11124aac00906dd 0x9ac08a85331416 0x274c25988de8a67) (w 0x25a62858a608967 0x22744d78a69038d 0x1844259496b89b6 0x97c5af44b3936e)) (q (w 0x25ac5ff86118a16 0x1ee428987ba92ff 0x1d4433786d89313 0x11bc3a7498d8ece) (w 0xdf402f446f92ea 0xddc305437d89e2 0x4fc1d8804d0a26 0xb5c62584470f1a)))) (q (q (q (w 0x1b4c3c28c6b0ca2 0x1e0442b85e90e96 0x21342438485068e 0x17d42fb85fb0b72) (w 0x112c2d68783061e 0x29f42c482e90602 0x164435886d3030e 0x15cc26c82ab058a)) (q (w 0x142c3c487870ade 0x33ca1a3c99d17fe 0x97c57e4377969e 0x26741bb8bfe8763) (w 0x1d841a3854d0942 0x16ac243434792fe 0x814597874b0736 0x20d411b83010c02))) (q (q (w 0x2f1c2c887810f06 0x1364174844b055a 0x22742a68b371372 0xd1c2508a690ba2) (w 0xd1e4bf8cf309fe 0x2ffc26d82631659 0x25fc679834706ee 0x144e0bd8c1c868f)) (q (w 0xb0c2c8c1cd10c1 0x182e10a82f88b57 0x25d64da834f0985 0xd3c19f80211035) (w 0x16044be44c18982 0x127423c8a2d08c6 0x1ac4620873292ff 0x1e1c05e80c701ae))))) (q (q (q (q (w 0x26be64a8760934b 0x2a4e9c40f13f5 0x1645f0891903a2 0x127455d841f00ba) (w 0x9ac170405d842a 0xdb430781aa93bb 0x1124110804d06ea 0x18a416c82d51a7e)) (q (w 0x14d432c86570b4e 0x11642ea404d8246 0x8861058ba88357 0x1fe41b6c17b07a9) (w 0x5ec2fe85c7061e 0x1fe60ba86d28c1f 0x2d8a4f0c20b194d 0x121c3ca49e58a3e))) (q (q (w 0x12f4502859a93f7 0x8542aa824d0cca 0x1e4015808a940b 0xc40ff8cfc9417) (w 0xec4566884717f6 0x14a43cc88db15f6 0x5bc1328a0b183e 0x236e23d86f0908f)) (q (w 0x63c0ba8a1d8f2a 0x1d8c42386d5144f 0xe3410a88d6908f 0xc40fa808d049a) (w 0x289c36a83030b36 0x5bc423823f0ec6 0xe3613285290a4e 0xd341298ab902d9)))) (q (q (q (w 0x4a4613807b117e 0x63c0c186d50de2 0xe341d587950ec6 0xe36132816f007e) (w 0x1d8c0ca817b1439 0x1d8a1c6c38d0d66 0xe343478795032e 0x1d8c0bf88da908f)) (q (w 0xe361c6868f108e 0x166a423c4510909 0xe9404648bf85fe 0xf9405d43a580d2) (w 0x81c50284f28177 0x22ec28a879d0a06 0x10044e843e58efe 0x15342cd889d1126))) (q (q (w 0xcfa46bc38d177e 0x265442348db8042 0x27461648574932b 0x93250eca470761) (w 0x24120f0c25103c2 0x13445944905842a 0x30b2268c5ad08c6 0x26da482c015120a)) (q (w 0x289e3d084cf1492 0x1e842b68a4f139d 0x133c4828a2706f2 0x2f4c2bd43798f42) (w 0x17dc09b86730526 0x1d8c43e83130bea 0x131429481c904ae 0x13cc27d8735071a)))))) (q (q (q (q (q (w 0x198a149c015042a 0x146c57d82e910fa 0x13ec2af80150996 0x15ec4ba82928af7) (w 0x157c00a821509e6 0x148c61b8b0c8527 0x1e8c1498c2c8af7 0x22ec48283791766)) (q (w 0x71c50284a08527 0x1ffa149c0150526 0x149c29082570996 0x248c3f3896a86f3) (w 0x134c41d84ff0b1e 0x17e239ac1c70942 0x854616453b8a76 0x542aa87ff95f6))) (q (q (w 0x25343f38892920b 0x1e544f388d6940b 0x301424a8a050556 0x1d8c3cc838d09b6) (w 0xe341e48486892b 0xcb416d871c8793 0x31f426e846d093e 0x4644ea42db8a52)) (q (w 0x1dfc34787930de2 0xf243ca83ab08f6 0xa4c3cc82db0736 0x542aa83030daa) (w 0x17ec42685f50b7e 0xe34174887d061e 0x125448688d10ec6 0xb6e17480150526)))) (q (q (q (w 0x288c1cd89cd13f5 0xb6c22585870a4e 0x21f418785fb109a 0xa4c3cc838d092a) (w 0x542aa82e90ec6 0x148c29d830e85b7 0x15342c187a110fa 0x166c2aa82db0a8a)) (q (w 0xa4c1c6890505d2 0xc041d842db8ec6 0xb6e00a82db0793 0x111a24ac5d30bb9) (w 0x78229dc57f09ce 0x1e7410a82db1596 0x166e00a88bf1856 0x166c24e89e10615))) (q (q (w 0x5416d8293117e 0x25122cdcc2b0f3a 0x1e7410a859b04c6 0x522cdc0151856) (w 0x166e2aa859b0ffe 0x15ea2e9c49d12e9 0x174c45d457b90a6 0x166c2aa85290af6)) (q (w 0x5600a829305b6 0x2284129895711b5 0x2bda149caf7171a 0x20843b242db85fe) (w 0x17d433089668aab 0x174e20584888b37 0x177624488831549 0x151c4f4471d8816))))) (q (q (q (q (w 0x89c14588e08fff 0x24c08181e90022 0x24e0ae81050626 0x19ba0f4c49d083d) (w 0x24c187422782ea 0xa2e3f5830e8127 0x76c55a849f129d 0x1fae1098215147e)) (q (w 0x1b7a410cd530ec9 0x1d22429c7e108b2 0x1b7a43ec75d0566 0x20842aa48bf8232) (w 0x33043b345558e9e 0x70428588c091a3 0x236e131866491af 0x32c1f8886d17d9))) (q (q (w 0x32c38e48e1881e 0x1d44355875b120b 0x122447a49458e9e 0x179409b884d0bea) (w 0x259e1d7844891eb 0x1b24e6c39907e1 0x294408404f809e 0x180c0fd883a80db)) (q (w 0x9440f7881a8c07 0xd744964811842a 0x2e4a1aec10b021e 0xc0c393492d80b2) (w 0x278610c8af88e4f 0x2a224f3c6170c19 0x105a4f4c0d70796 0x97c28844178fce)))) (q (q (q (w 0x2816686824d13f7 0x32c2298c6550a61 0x339c621837f04c6 0x23421bfc29d1186) (w 0x33d435b86f502f6 0x1dbc385876291a3 0x230c1098a048e17 0xa86150837f053a)) (q (w 0x25f21bfc21509e5 0x11f43bf4a2788ee 0x80c1b182f2945b 0xb22179c4f309e2) (w 0x153c4ac8ba7085e 0x18523bbc1c10eee 0x2fea22dc1c508b6 0x7545e3495983e2))) (q (q (w 0xb1421a857483ab 0xc57488ee9467 0x10ea51bc1db1626 0x258c1ef88c511be) (w 0x293e5cd8ba71522 0xaac12b80fd07d6 0xfac1dd874487d7 0xac415f82ab04ae)) (q (w 0x296606583f087d7 0xe6c0bb4a5b8816 0x1b4c293817780de 0x298626d809c94bf) (w 0xa9a534ca9b0b81 0x7c66942a18542 0x2a1669086ee94db 0x2564442cbc71109)))))))) (q (q (q (q (q (q (q (w 0x7c413c89410462 0x1b1c0d587009517 0x17dc2df815b0de6 0x6ac2e04a978bea) (w 0x1b443b2877302b6 0x2a5e54b830f0dda 0x2a6e5e7806d0365 0xa941548a8b14ed)) (q (w 0x1fdc1b64a8b84f2 0x6e60dc8b288fef 0xa8a551c4090909 0x136c29442a18542) (w 0x74c16182a0954f 0x8d6258823483a7 0x187a442c88517f5 0x5cc3454aa99952))) (q (q (w 0x5ce01e86d10dda 0x289a558c13119f1 0x82432e4a278032 0x2a6e0668a9a8cbb) (w 0x237255cc4ad19c5 0x2e6c20b48dd8386 0x24be693892e882f 0x31ba55dc6391699)) (q (w 0x70c4714ac78c06 0x2be057898a91c7 0x238208bc175022d 0x4c442c48e1856a) (w 0x41e0cf810690b3 0xea0cfc4ad0e69 0x6a40f2403b8382 0x79603e88588353)))) (q (q (q (w 0x56a01dc25d0075 0x1ddc58547358fde 0x127a3bbcb5f12c6 0x27f41f747ef89ae) (w 0x262e2048a8290b3 0x2cda566c301178d 0x2b34196858d0712 0xe262a684d709aa)) (q (w 0x9d226ac90f0dd1 0x46c36c4095812a 0x1a540388afe921f 0x144407a82a895c3) (w 0x2ba60068bc9000e 0x2bce5cb8b990015 0x175e37985d70dfd 0x284a57cc2570775))) (q (q (w 0x13d411b8527125a 0x22fa581c231047e 0x22fe3d681410a2a 0xe02585c1190281) (w 0x31241968af30416 0x153c5cc8a21093a 0x23fe47f88109443 0x14e417f8b3b0a22)) (q (w 0x1b7468585bd0c26 0x14e65cc85171442 0x29ec2888bef1335 0x16f4309894105fe) (w 0x145c36e8d0b042a 0xfec4358a7a9337 0x14e44cd8c21093a 0x2bac44a45399732))))) (q (q (q (q (w 0x203c40081b5042e 0xefc1fd83bd0a7e 0x2cea1decc21093a 0x1dac3dc43bf91fe) (w 0x176c434860a87f7 0x1cfc45c81c90566 0x16f413c824d04d6 0x4540918d0b042a)) (q (w 0x28c413183fb0282 0x50229fc5170f72 0x14fc30348018ed6 0x343c29fc7db08a2) (w 0x1f643d587b9121a 0x11f400c8479077a 0x2d1465d46078a2e 0x20429b89bf0042))) (q (q (w 0xdf440384cb170e 0xfec59688310736 0x154457982630c06 0x15145cc847d09fe) (w 0x343c29f84790f72 0x11e43ec87ab0f72 0x14de303851708fa 0x12745a78b6d15e5)) (q (w 0xef229bc5370a7f 0x253457943bd9442 0xfd629e8b4f07ea 0x15c429184ef1631) (w 0x13d229ec26309b6 0x97c29386079726 0x203e281820b1066 0x203c1fa853d15e5)))) (q (q (q (w 0x48c29c43f58a6e 0x11440a08b0b022a 0xfd42a687db07f6 0x14dc1de87ab0f72) (w 0x145c23e8a3108f2 0x1d6417f8afc877b 0x1eb40a088bf0246 0x1b7a1fac25f0a2a)) (q (w 0xfd46518453180e 0x14543d6825f1a86 0x33fc19643f58be2 0x2e245c085091056) (w 0x148c3db83390676 0x134c13188a103a2 0x1f1c1fa863f0673 0x11e428a83bd19e6))) (q (q (w 0x2ffa1dec47d1462 0xef43c38cf30672 0x149c0bb89188673 0x301c28586d30b1e) (w 0x2d44128417784be 0x2094243806f0736 0xfee12f85c10c6a 0x139c16c89810af1)) (q (w 0x34fc4dd83af09da 0xfec2f588970ce6 0x297a1fdc4510246 0x2bf412882ff047e) (w 0xfea29bc25f040e 0x34d429b874b1a06 0x643c5833902ee 0x1e0c3c0847d1462)))))) (q (q (q (q (q (w 0xb5a0bbc479077a 0xba41018d490752 0x15442c784f5100e 0x48c3c3890d09fe) (w 0xbc425b88268673 0xce43c883a98ec2 0x1bc3c18781125a 0x1e0c1d487808673)) (q (w 0x1e443018af28753 0x203c03783390752 0xc8c49080ae8673 0x2740d8855d160e) (w 0x7440f881cf0bfe 0x2cb410b84ef039a 0x2e1c12882530a46 0xce44078af304c6))) (q (q (w 0x28c41de81770e96 0x2be23e84790032 0x15fc33c8d030b49 0x13ec1cd879108a2) (w 0xba42918529165a 0x339446d8bb508da 0x2bc10a8af304c6 0x1e0c3c0847d101e)) (q (w 0x2be0bb8479077a 0xdf42938cb30a41 0x1d1a0bbc3810a02 0x1f043f286c511ca) (w 0x4d402881548673 0x32940a740518272 0x1aac15f875c8703 0xef618184248753)))) (q (q (q (w 0x1bbc3c081230e95 0x2bcc10581e087f7 0x300c66a815a896f 0x14e60f789aa8a6f) (w 0x14f600280090101 0x2fda2d2cb790f65 0xbd43b8467981d2 0x135626a86fe85eb)) (q (w 0x27e23dbc87d0e59 0xf7c2ae417782ee 0xc7c11f89b887bf 0x20961308b428f8f) (w 0x149c29484ef08d9 0x37e20e80de88db 0x343443084ef079d 0x182a1e7c263039a))) (q (q (w 0x7ec290441d8bea 0x11443c848618a4e 0x127c5c6864890d3 0xbf43af46498382) (w 0x53a43ec8ab0d9e 0x21a43c0405180a2 0x22ae13189fa90d3 0x13c6278823509f1)) (q (w 0x9bc224885b05b1 0x21b41f944f98766 0x9ac43f485b8532 0x14ac24c84a10a6a) (w 0x1cfc06b86f890db 0xf743f38aac917f 0x1d9c0c5869287bb 0x15d20c5c18d0db2))))) (q (q (q (q (w 0x21f43a4418d8862 0x141c4658b3691cb 0x23fe1318aa68a0f 0x24b6070807f0051) (w 0x260605680ab107d 0x15fc144822b0b31 0x8ae188830f03ce 0x166635182bf0dfd)) (q (w 0x266e36382ef07f9 0x29e22c8c2630b21 0x6e24d5c0790056 0xeac1d281a508ca) (w 0x299457f49b98062 0x133c22d83dd1377 0xf7452649bf8dee 0x16b44df83dd899e))) (q (q (w 0x125413849bf8dee 0x14bc04d84eb035e 0x175c3ff84450886 0x26e37f86f30766) (w 0xae404d84790de1 0x19f442b828f096a 0xbf437f88f70ce2 0x313401e409b8dda)) (q (w 0xc3418784cb04ae 0x1fec04d803d8ac6 0x23dc33d86770bfa 0x1b1c37682fd11ce) (w 0x1bf204dc6ff0e02 0x26fc04d81af9462 0x112c37b85ad159e 0x9c657288a88137)))) (q (q (q (w 0x1bb2079c26f01e5 0x17f456788e7007a 0x23dc33b87fb0cf6 0xf7437f844b0dfa) (w 0x1bdc2d6870104e2 0xae61d986ca807b 0xf7426a8bcd0079 0x16b4380809b04e2)) (q (w 0x229c37b8acf0d8e 0xab46878bc6807b 0x33cc4fc84a111c6 0x1da204dc46708c6) (w 0x9c637b86db02ea 0x119c23181c516e1 0xab62c2809b0b0a 0x11ec3b287f70de5))) (q (q (w 0x1d941728187022a 0x8bc12b874f0d6a 0x15d41558a33046e 0xb94375430d855a) (w 0x1d221eec1150232 0x1954189889f13ba 0x111431586270bfa 0xecc23d829107ba)) (q (w 0x112c1178257061a 0x16142c5854508d6 0xaac51982370476 0x14ca156c2ad0aea) (w 0x1b5c17282e10766 0x112c11782ad0d9e 0x16142c5854508d6 0x2f142e482370476))))))) (q (q (q (q (q (q (w 0x2a2c6318c670f5e 0x2f4636811518f6 0x14dc601815d02b6 0x123c246846308d6) (w 0x1e4c23d86f30916 0x1eb2156c7a908f2 0xaac520835f1076 0x1d9441082570626)) (q (w 0xc34268809a861b 0x1c415685bf0bea 0x122c247848d08c6 0x11ac41087810de6) (w 0xc363d485ad08f6 0x22c046850b009d 0xaac520404f88aa 0x17d402782570626))) (q (q (w 0x119c23182ad0b7e 0x1d94245848f091a 0xcc23d846b1042 0x1ea42d6830d0d22) (w 0x1bc132808a855b 0xc343488033055a 0x123c24687a90b5a 0x80c05384f4855b)) (q (w 0xb5c13583630dfa 0x111c1d783b31a2e 0x2acc08d82ef1336 0x112c36386eb0dda) (w 0x26a053c8570bd2 0x28f42d6430d92fe 0xd8e23c87c3091a 0x28241d983970f19)))) (q (q (q (w 0x4640ba8445088e 0x34e21eec8570b7e 0x112c1ee86d306c6 0x11ac69d436388d6) (w 0x11ac132804e88ab 0x13e247848d08ce 0x4ca24aca3d1151 0x974580413380da)) (q (w 0x14be3e185ac89ab 0x1c4069830d1479 0x1234225868b0ec2 0x16b4235847b02e6) (w 0x98c12f890281a7 0x2b72186c48d1a4e 0x1b1c37580a70bea 0x22d417145338dda))) (q (q (w 0x3ea2c2c10d13b6 0x1b4099829d168a 0x149a036ca410b0a 0x2122036c06d0b0e) (w 0x16dc09e830f0166 0x29c08d82ef0bea 0x1b1c376806d0dd6 0x118c22584790de2)) (q (w 0xab4245848f091a 0x11ac23d804f02e6 0x118c520406d861a 0x29e235848b091e) (w 0x9440f88b511791 0xc5431c848d04a6 0xc34053846b04a2 0x28245708bfe8167))))) (q (q (q (q (w 0x24240b985bf08aa 0x944103825303e2 0x118c247848b1482 0x1b4059847b08d6) (w 0x1b6156804f061a 0x4ce520863912b1 0x4cc174830f1601 0x7c4103806d0bea)) (q (w 0x2904155825304a2 0x123c231830d0166 0x11ec02781730916 0x2bcc311406d88d6) (w 0x932099c2c10167 0xa7c099813d84be 0x3ec0408057014e 0x1b429e8d2d003a))) (q (q (w 0x118c2358479009e 0x13e23d848b091e 0xfe202bc25718a9 0x1b3a036c07114d6) (w 0x16b2053c1191822 0x1b6c2d641338ed2 0x1d542d6429d88d6 0xcc0368688853f)) (q (w 0x1d2c375829f06be 0x118c235844b0eaa 0x1b7a036c04f08f6 0x14a441d8257022e) (w 0x1a6a08bc071199e 0x1a641d9809b12fe 0x30442258ccf0d0a 0x1a1a14fc46b08f6)))) (q (q (q (w 0x18a405e80d7102e 0xa7c1cb844712a2 0x112c08b868105de 0x11ec1568c11091a) (w 0x13c019835f08d6 0x17d43288362822f 0x148412b858115ba 0x1b4c34682ef0a52)) (q (w 0x1234235844b022e 0x13c019835f055a 0x1a0c02b8532822f 0xdc019802f022e) (w 0x13c156846b08f6 0x14bc0368479007e 0xcc069405788f2 0x15c3b486ed0266))) (q (q (w 0x15e02782ad08f6 0xf409981750539 0x1b623581730066 0x16b4069c4790f85) (w 0x4ce0df8c3e822f 0x4cc61f830117f1 0x45c1928037005e 0x11ac027806d00ae)) (q (w 0x2f3c5e2413388f6 0xd742ba80fb053b 0xc0405d835f0916 0xbc0048c3f041a) (w 0xdc23c8467091e 0x15c08b832508d6 0xbe23d804f00da 0x30fc18082c50539)))))) (q (q (q (q (q (w 0x45c192846b006e 0x13c23d806d00ae 0x2c7444e82ca8177 0x30fc106802f0176) (w 0x15c245846b0266 0xdc192847b00da 0xbe027811706be 0xde60080a70e9d)) (q (w 0xc42027c87513a5 0x1d6c33788ad07d6 0xecc3b786c10dc2 0x225c2fa809b088a) (w 0x29c23785c10b7e 0xa442258479007e 0x15e235802f08f6 0x1b631084a30881))) (q (q (w 0x1b7a053c9eb02b1 0x1b4c64c85151472 0xecc05381150232 0xf9461f406d80da) (w 0x11e402b806d0f32 0xbc23d82910896 0x1bc5d5405788d6 0x171c4ea815b0d1e)) (q (w 0x30c1a283b70c56 0x1e7c35985ad0232 0x1c443bf803f187e 0x11e43cc86d50f2e) (w 0xbc23d82910896 0x1afa036c05708d6 0x1ac42d68515147a 0x15c03680c70d76)))) (q (q (q (w 0xf2017c02f091a 0x11ec246802f092a 0x16b451e87ac805f 0xbe246802f0f52) (w 0x16b41a988e3038d 0x119c231809b03a2 0x247a017c02f0386 0x97c293403d8a16)) (q (w 0x32e4246850b00af 0x1b623c802f1572 0x119c23182630371 0x11e4036802f1572) (w 0x1b62a6894c805f 0x6b44eb808f18a1 0xff410f85e304d6 0xbbc2a588170622))) (q (q (w 0xea43e687b10dc6 0x17042f585c51296 0xfc1ea85bf0bea 0xac41558291006e) (w 0x29e15f82bb056e 0x23c41f87c90359 0x275c15180f5156a 0xff410f85e304d6)) (q (w 0xbbc2a588170622 0x17d42e085eb0b8a 0x23e01f83d50b7e 0x1d6c05dcaaf0ba1) (w 0x1b82061c02f10e2 0x21c4061808f0176 0xac41488037005e 0x11e405382bb056e))))) (q (q (q (q (w 0x1d0a047c2ab08f6 0x2ee01788710176 0x1ebc3e38307063d 0xac405380bb011e) (w 0x11ec23c802f0556 0x1b8c113875c811f 0x163418f8545126e 0x23c18782e9115a)) (q (w 0x17d42e187fb005e 0x11e401f83d50b7e 0x23e23d8291006e 0x10041ca83470f1d) (w 0x2a945ea844907e6 0x2be439b40a78766 0xaac15887ab0622 0x1d3c2aa851705de))) (q (q (w 0x23c05387810dae 0x21cc2e08897018e 0xf542df85f50b86 0xa4401b8479007e) (w 0x31c053408f88f6 0x170c43985c1112e 0x2ee23c803f07aa 0x22e4270849d02ed)) (q (w 0x23c3b280bb0ede 0xa4401b802f10e2 0xc1c2c7408f88f6 0x1afc061c80f09fe) (w 0xbc04786b10a2a 0x33cc5b6863e811f 0x3d628a84ff038e 0x1cca07dc02f0b1e)))) (q (q (q (w 0x23345ac8cf31706 0x1e043c68bff09fe 0x151423c803f01f6 0x3ee017858f0b1a) (w 0x3d408bc9010da5 0xbc2c7803701f6 0x13fc3ac40f588f6 0x163c07a874b0a2a)) (q (w 0xbc2c7850b005e 0x114276849a81eb 0x11241ba80d5019e 0xf74237853705ae) (w 0x1c342df85e910ae 0x1e341d986d302ea 0x12840bb40458f02 0x2a4207dc87119e6))) (q (q (w 0x95c1dd8c95086a 0x89c07d83110556 0x1b4c0ba80450bea 0xdc23c803f005e) (w 0x203c183404588f6 0x9bc43785ec8267 0x2c4a0d6c0d7123a 0x1d040ed81eb01ca)) (q (w 0xecc36f81ad02ea 0x4cc0e387ad0882 0x1454174803f01f6 0xdc23c802f008a) (w 0x3d4174808f08f6 0x14540998758808b 0x11607a80450e96 0x3d4022813309c1))))))))) (q (q (q (q (q (q (q (q (w 0x57c0ba899e808b 0xa4c294408f8a6e 0x33cc269890704c6 0x163c27f80f58382) (w 0xbc43881c1060e 0xeac0d2413388f2 0x21c42858cb8834b 0x4cc0228479005e)) (q (w 0x271c4988c5a8267 0x21c402281330b1e 0x30c4544045805e 0x116022802f08f6) (w 0x2182061c40f0b35 0x242c571413391be 0x6e632985eb123a 0xfc22080a70f59))) (q (q (w 0x21cc2e0889708f2 0xf3c31041c38b86 0x3312106c87102ee 0x29c10fc177079e) (w 0x11e401f8871041a 0x170c43985c1112e 0x836022802f14c6 0x83439b80a70e85)) (q (w 0x170444b8479007e 0x29e0e185c310e6 0x1cdc3d68a63043d 0xbc43880a70246) (w 0x31cc66240a7808a 0x1a4403781a3186a 0x1d940bd89ff02ba 0x4541fd81230e6e)))) (q (q (q (w 0x68e022847b005e 0x1a2a0e1ca6309c1 0x2c04037872f186a 0xdb40af8a010386) (w 0xfc01780a70346 0xea053c04508f2 0x30d45fa8c7318f2 0x5bc0bf806f0cfe)) (q (w 0x1ad409187f102be 0xe541f941a38d5a 0x225c43984490387 0xecc0d185c10b86) (w 0x1ad435486c10246 0x11ec01780a70d62 0x29e23c803f008a 0x145435f886d02ed))) (q (q (w 0x68e35888710cae 0xf34106c39507d9 0xdac2c9862d08c2 0x18a42248d3f06ca) (w 0x48c1d981a30c3a 0x1ad435286af0d82 0x35406380cf0d62 0x15dc05380bd0726)) (q (w 0x4ec23d802f0902 0x29e23c803f008a 0x5dc4b483cf15e5 0x29c37488711152) (w 0x29e022847b005e 0x15440bb83a10c05 0x3d40178871121a 0x4ee017887108f2))))) (q (q (q (q (w 0x68e09d89691971 0xbc4388479014e 0x271c47140a7808a 0x4ec65c421f89fe) (w 0xbc43881a28277 0x2b1a113c479008a 0x5e4270868b0756 0xa4e017887102f6)) (q (w 0x48c5f681b90bc1 0x1ec20dcc6b50d82 0x2aac091839911c2 0x144a14ec26f10f6) (w 0x110409184ff1286 0xa4c14e87af0ede 0x5ec05d4293805e 0x1e043b083fb0f1a))) (q (q (w 0x23c401781b90526 0x11e401f8359044e 0xae205dc47b014e 0x1bf437f88a90376) (w 0xbc05d86f30d46 0x11ec23c803f014e 0x9b416440bb844e 0x21c452a41b9851e)) (q (w 0xbc2c780bb0aa6 0xa7657886b48527 0xa7e0e389cf19e5 0x2ec11384790526) (w 0xc8426c818c8527 0xbc43881b90526 0x12ca0c6c0bb014e 0x160c07d83a30862)))) (q (q (q (w 0x89c0178871031a 0x2e9c07d418d8176 0x2ec017818d0372 0x12ca053c0a7044e) (w 0x1d641d184ff151a 0xbc4388d0b0a2a 0x1d6205dc0a70e96 0x1d5c3a585150a7e)) (q (w 0x2a941f8875b0666 0x2dcc3ae83a913fa 0xbc3a4817b0176 0x1d3c37586ab007e) (w 0x11e40538c150e96 0xc400640a788f6 0x294120806b021a 0x1440a781550012))) (q (q (w 0x156448883270172 0x14423c81a280a3 0x11405381a10b1e 0xbc2c6847b10e2) (w 0xbc438813a80a3 0x114028830508f2 0x1cbc0bf8686814b 0x1d940bf86908177)) (q (w 0x63657984748277 0x28640fb81f9192d 0x134c27f864314d6 0x11e407d80b301ea) (w 0x29c0d0802f10e2 0x2940228051060a 0xfa405483c480a3 0x532052c0b9021a)))))) (q (q (q (q (q (w 0x53614280ab0146 0x10d424b887111bd 0x154c02280a70342 0x68e028802f0b1a) (w 0x1c2a980390149 0x263c46f83ab074e 0x10d424b887108f2 0x29c0d0802f00a2)) (q (w 0xe602281a3060a 0xc1401c806d08e1 0x29c02884350346 0xe60178871008a) (w 0x14445fd8c2505c1 0x1161678871187e 0x2cc07a82630c85 0xbc438847901f6))) (q (q (w 0x1ec440686b480a3 0x3d2052c7930eca 0x1444388479043e 0x11ec01c802f008a) (w 0xc9c284813280a3 0xe4022887100a2 0x1b9a022c47b005e 0x2f9c36f874102ea)) (q (w 0xe45df804480a3 0x103c351402f805e 0x2a143b040398dfe 0x8f41198bce808b) (w 0x149c4f284f2814f 0x65c34e40fb8a46 0x2fdc63341338f7e 0x4dc54383ee8347)))) (q (q (q (w 0x6a414b41b98c2e 0x2d7c1c289628353 0x1b42ec8470843f 0x8f60c386d8844f) (w 0x89a120c82b0b79 0x80454e42278f8e 0x2ee05d86e8850b 0x2b8a149c0b70219)) (q (w 0x2e7c12942ad8a8e 0x1bec1b686be856f 0xbf436e430d8f3a 0x2f0c3cb43158fb6) (w 0x12ac25287a70f92 0xd4e2fe860a868b 0x144209dc13b0de5 0x12bc15382a903fe))) (q (q (w 0x1bfa153c2a71266 0x1f8c3d886c31796 0x5ec37f43598f42 0x1fa43f8435d8d86) (w 0x2da41ea435f94ae 0x1f2a1b1c6c50e02 0x2a45454365879e 0x9e44a783b9015a)) (q (w 0x764103813c8743 0xe8e28184f4827b 0x18ea1d4c4570c11 0x295a1dbc127024a) (w 0x2f1c57743cd909e 0x2a3c2ba43dd9792 0x33343dc43eb89b6 0xff629c8cb087f3))))) (q (q (q (q (w 0x206a218c303179d 0xa5a011c023003a 0x13a427e4297856a 0x15fc111804100c2) (w 0x17dc2dc8673027e 0x80c12882570622 0x1862078a588083 0x7d44bb42238732)) (q (w 0xb1415244458382 0x1f5c28180fa8893 0x1e3422085170416 0x134c5dd40fb84be) (w 0x25d222acb6d11b6 0x115222bc615099e 0x38c56b446384c6 0x1f5c231862088cf))) (q (q (w 0x3ec3c684410a2e 0x1106174835681f7 0x13da235c4bd0a49 0x8dc5f7446f80e2) (w 0x236c12f8b0088e3 0xb82245c1db049a 0x76c1268be308e2 0x122e10a848a88e3)) (q (w 0x76c126864b1601 0x229402c8be31632 0x48c55440598e12 0x202247c7650e16) (w 0x16400480eb04ca 0x21fc0ed88a5049a 0x1dc45f88c3c8013 0x1663b181db081e)))) (q (q (q (w 0x1d2402c8899091d 0x82c05e8be30916 0x1bb405481db01da 0x1c2406e86ad1936) (w 0x1bc43f8009042e 0x94c0fb8bfa80b3 0x1da4004820b00b2 0x572004cbe303b6)) (q (w 0x9941cc868b02f2 0x19842e3861707e2 0x1dc420785670cd6 0x1d8c2658bf10ec2) (w 0x131c26486ed0d5a 0x74072882911de 0xc5a2802501de 0x2f8c05e82ab0012))) (q (q (w 0x2624581db10fe 0x16600487691155 0x144408e84ef06c9 0x1641dd824d0416) (w 0x260ed87690012 0x5e44ff405989c2 0x6fc06e89328153 0x22ac1dd40eb8436)) (q (w 0x46c36840ef97c6 0xf8c1ec8540823b 0x1464508805e86cb 0xe645dd89b48733) (w 0x2af44e0882f0116 0x1ec03a8c2704ca 0x145428b86bf0d7a 0x2dd21ccc47d0d62))))))) (q (q (q (q (q (q (w 0x17321f8c40113a2 0x330a245c44d089e 0x5bc68a86b70732 0x1a72247c6ad0733) (w 0x32c3de449591b2 0x150c07d449b8d6e 0x149c5118aba8947 0x48c6558ca0894b)) (q (w 0x20fc07d44ab81ae 0xd761ae87708967 0x20c41bf8b9308d5 0x8fc12681091196) (w 0x180a1bfc2e5046e 0xc2c1ff8acd1726 0xffe1328bb5101e 0x85468e837f1761))) (q (q (w 0xdfe10a8d1d11b6 0x2c5452e87cf1409 0x9240108d1d042a 0xb740558bb50c76) (w 0x1cd2010c37f00aa 0x27cc12b877102fe 0x1fc68342dd8a7a 0x51c1ff8b3a88d7)) (q (w 0xdfc02a807904ca 0x51c16e869c828f 0xb84174811500de 0x11ac37f82150042) (w 0x51e084802186fe 0x3ea16eca9901f5 0x11e421143ff815e 0x2bac23b81a488d7)))) (q (q (q (w 0x9944da85271382 0x138445c849d00ea 0x5cc138846b0756 0x1dc2235c4230522) (w 0x1644b1872f01e6 0xbc3b988b904ca 0x108c0b987650756 0x3ce23580fb0da2)) (q (w 0x1d82235c61507b9 0x9944e044d98ff2 0x69423b832c89d3 0x1b7403a849d09d2) (w 0x136428a85170dbe 0xa442118a3102ea 0x22e2148c27102e6 0x1d2423bc4e100ba))) (q (q (w 0x9c4211829101e6 0x207c27d8a6881e7 0x243a4805f0e5e 0x1da445c8477093a) (w 0x1d9422c80af0ec6 0x1bb4270802f0ee6 0x2a845a78b0084e3 0x102420587710d5a)) (q (w 0xa4624e80af0ec6 0x171c30b89cd1511 0x136606b863d0c66 0xe6c1cf8ac70d15) (w 0x1364242848908be 0x22e222fc7690ec2 0x1cbc22f84010522 0xa4605787670ec6))))) (q (q (q (q (w 0x138414880091171 0x1bb407982710523 0x3cc14842718da2 0x2bac17942918dda) (w 0x22e43a4849d1366 0x1d943b480af08ee 0xa44270802f0ee6 0x1b441388321064e)) (q (w 0x76c55e869884e3 0x282402889d500de 0x12a2028c6df0232 0x257c188822903ce) (w 0x17d409f82890afe 0x17042df85b90ce6 0x22bc429811900a2 0xa4628a871f0dbe))) (q (q (w 0xbce44b86730a75 0x1ccc22fc0bd15ad 0x257c37381590556 0x46417985f70b82) (w 0xd6c369878b08b2 0x34d43d68c2d0522 0x2bc079837119e6 0x32521b8c02f04e2)) (q (w 0x257c0ac82ab08be 0x46417985f70b82 0xd6c369878b08b2 0x8b2179cd3519e6) (w 0x1b7c028831d0b7e 0xa443e2871f0efa 0x278c08482f30a2a 0x1eb46168b5d065a)))) (q (q (q (w 0xdc43e18cf31a6a 0xbc13880af01e6 0x164438140519462 0x13ec1bd88c10952) (w 0x79c15982570452 0x167c09f857f0556 0x16dc338895f0622 0x1d2a09fc2fd0bea)) (q (w 0x2b544d2804105ae 0xc641cb80470e1a 0x111c03780d5019e 0x215c5048159140e) (w 0x343c09f85bf0bd2 0x46417e84e31a3a 0x10605788bb08b2 0x3422023c2151281))) (q (q (w 0x14413880f30082 0x16aa020cd111462 0x203c5cc8af31156 0x257c4118158819f) (w 0x33c2ea85f70b82 0x344468482fd08b2 0x28c4028827101e6 0x263c28840cf8082)) (q (w 0x1af40d5843501ab 0x46437385130b82 0x1eac18a873f101e 0x3cc02085170dba) (w 0x1445cc802f04e2 0x33a405780151462 0x203c06a413f805e 0x170435881ab086a)))))) (q (q (q (q (q (w 0x10408c86e70a26 0x1e443c086d30e66 0x3cc00a813f06b6 0x2e640178271015e) (w 0xda020ca3100a2 0x28c40288115008e 0x33c67440478082 0x1060238041005e)) (q (w 0xf0c193851b00bd 0x2d040ee8ad3162e 0x11e24e80af000a 0x106028853f0081) (w 0x2b342c5823b15f9 0x654270405f978e 0xeea067c481091e 0x33c1628b6116b6))) (q (q (w 0xb142338cf281ab 0x2e8c60d8d04827f 0x2bc2d58c8104f6 0x16424f82c5103a) (w 0x2bc13084d4815f 0x33c09f80d50306 0x1c240cb800e815f 0x277c584816d024e)) (q (w 0x2bc0c0818b01c6 0x12040b782c5103a 0x14546a440af819e 0x33e27084811a9a) (w 0x33a06ac77719e5 0x2bc06780d504ca 0x98412e8902815f 0xc8c23c829e819f)))) (q (q (q (w 0x4fe4f18cf281ab 0x203c57940d581aa 0x12444c780d50357 0x12442ec88de81ab) (w 0x4e206ac0d503cf 0x12fc12181510422 0x8cc03286068273 0x2c0c0208a710272)) (q (w 0x11ec28f85030592 0x15bc06a8493091a 0x176423c894d1972 0xbfc02040658922) (w 0x153c0f3413988f6 0x1960f3813f00ca 0x33ca09fc47919bd 0x264c28f815190f2))) (q (q (w 0x194248856f136e 0x33cc281837c8423 0x71a114c0650942 0x15ac1148975101e) (w 0x84623c80650422 0x11e423d8ae90591 0x8b65c081bc8453 0x229c2df8037011d)) (q (w 0x22e443e830f0bea 0xbc19e802900de 0x118c23c803f08f6 0x61409a80b1045a) (w 0xf9c07b8281181e 0x25345328b1f07b6 0x7fc0f881f703fa 0xc9c10883090452))))) (q (q (q (q (w 0x123423d847903ce 0x35424885d90926 0xbc03289350556 0x7c40fb8b3e8053) (w 0xa401781c103fe 0x93414d8080806f 0x11ec09e825f1426 0xdc1648229040e)) (q (w 0x35424885d90052 0x153c0a840298756 0x1464548857303ce 0xa424885750a3e) (w 0x1a0c0bd867e8053 0x6440bf86a2806f 0x34c46f4037806e 0x118c4078afe80cb))) (q (q (w 0x11ec040c8a71152 0x1a5c1378952811f 0x115445c873f19d6 0x145c23c826301ea) (w 0x1d0417881ac81ab 0x203c67984e1038e 0x3ec28a80d5031a 0x23c09180650656)) (q (w 0x11e401f80fb0766 0x5fc159846e81ab 0x4243a0869901ef 0x4d628a880f09c2) (w 0xa401780f517f9 0x4f6032832b08f2 0x118c39f80f71171 0x4f41958bfd0a2e)))) (q (q (q (w 0xbc0148065026a 0x26ca07bc08f01aa 0x1a5a0a8c49d0842 0x4f40a88d1d01ee) (w 0x11e428b80d5026a 0x23c03283230052 0x1d84266815881ab 0x1ccc06b8419135e)) (q (w 0xa423d812301aa 0x3560478479007e 0x1eac40784631989 0x4d63d6851701ef) (w 0x35606a813d8f02 0x9bc255849910dd 0x57c07d85c30766 0x2da40a880d700e2))) (q (q (w 0x1e4434f8d350f66 0xbc06a8ce90e8e 0x1941918479007e 0x118c57a40d5811e) (w 0x57e28a8759101e 0x23ca0c2c74b1a16 0x170c44b88730386 0x118c05941918b82)) (q (w 0x314a0e1c80f035b 0x5fc23782ab0b22 0x70c0f3c6971172 0x23c032832b101e) (w 0x84628b818501aa 0x3d40e38a370165 0xcac23c821119e6 0x8460c280d500ca)))))))) (q (q (q (q (q (q (w 0x3bc0bf82ab08dd 0x1454679869909c2 0x54440781e68453 0xc8c23c82110452) (w 0x35404780650656 0x1eb2032c517030a 0x145c03280f781ee 0xaac03784f680cb)) (q (w 0x98c2c881cd04a6 0x8245a280ea82a3 0x33cc1dd842703d6 0x544059880f04be) (w 0xfec20c876105e2 0xa423d80650f02 0x1960c280d5011e 0x356231880f0319))) (q (q (w 0x33a4075c7911a6a 0xaa2032c02f00ca 0x43663d810d1526 0x1a64231880f0d29) (w 0x1a3428b85150d2e 0xc2c0f98c9682a3 0x2c6457d824d0d7a 0x203c059826308c6)) (q (w 0x124c248802f11be 0x61610a84790f86 0x11e400a89f700ca 0x6a41d441e782a2) (w 0x225c2d185f50886 0x170c2df83950662 0xacc54489e90b82 0x35c1e3876d02fe)))) (q (q (q (w 0x1d043e2877d11be 0x1c400a81e71a6a 0x145c23c87c302a2 0x9d20d4c02f0a2a) (w 0x96412d85f50b3e 0x2a24458895d0b7e 0x35c3b6817f0566 0x34d43a0871f0f8a)) (q (w 0x11e400a82cf005e 0x7ae2df841c83cf 0x11dc0bc80a90562 0x17445f873f030a) (w 0xecc1da80fb03ce 0x1c400a80650352 0x145c23c87c302a2 0x2492054c47b0a2a))) (q (q (w 0x1f640a387df08c6 0x1f0c28b85150152 0x4d4032802908f2 0x54628b81848153) (w 0x28c407d88e70572 0xbc37980290dfe 0x11e400a806508f6 0x22a423d80a90dd2)) (q (w 0x2ffa054c47b0152 0xbc07a857b04be 0x194054878708f2 0x19466d824c8353) (w 0x134c28f84bd0f0e 0x2bf20d4c0a90352 0x94a09ccbff0272 0x26bc2ef81c9187a))))) (q (q (q (q (w 0x5439980d70f1e 0x24423d86ef08f2 0x132c269851f0272 0x19401781a912ea) (w 0x33cc054802908f2 0x17d40378c768273 0x1d845ff82f91022 0x8544078419135e)) (q (w 0x11e400a80650052 0x2a4399847b0dde 0xb042c840a98272 0x6a60548bff0273) (w 0x19ac4e98805126d 0x3ec13c860f0c3e 0x31c15f880903cf 0x2441d9885e8423))) (q (q (w 0x1bbc02086d301f6 0x1e04017879108f6 0x8a63b084790efe 0x4ac05383c5153d) (w 0x2e417f814f02aa 0x84435882290352 0x1dfc3c7876111be 0x1e1c37787910f02)) (q (w 0x123423c802f08f6 0x19401484930922 0x2b41e240a78152 0x237c05c89c3029e) (w 0x124c248848d05fe 0xa42ab847900ca 0x203c36f40ad805e 0x464342414f90be)))) (q (q (q (w 0x55624a86e30ab6 0x2b40b9814f0a8e 0x14541d980d30052 0x2b6053847b01f6) (w 0x53e053815100c9 0x5542a3885f0dbe 0x14541d9802902e6 0x556053847b01f6)) (q (w 0xfa463d80dd0789 0xbc05c818d0aae 0x124c248848d08f2 0x237c05380a90052) (w 0x2b406980fd02aa 0x14540a787e0815b 0x3f4053802f015a 0xfdc0298940815b))) (q (q (w 0x43407280dd036e 0x12341d388df0172 0x11ec02084930922 0x1941d084ad04f2) (w 0x4d2029c0a908f2 0x14e02980a7015a 0x14c28a814f0f39 0x14e23c80fd014e)) (q (w 0x14c056c0591171 0x61435f40538152 0x29c02980650a2a 0x131c26081c681bb) (w 0x11e449f82a7107a 0x2a40ed80650052 0x1f7c0a3851c821b 0x145406e8b930422)))))) (q (q (q (q (w 0x19425a810d0bc6 0x11e401480a9015a 0x376053805308f6 0x145c68e82110d79) (w 0x2a4056806501ba 0x37605380530052 0x145407d805d0fc1 0x1b142078803173a)) (q (w 0x19406e87d30fca 0xa405480ad006e 0x14c23d802f08f2 0x1e7202ec0a700e2) (w 0x2f428a89ff03d6 0x1acc15f88bb021a 0xdc032805d0f42 0xa405480a7015a))) (q (q (w 0x176029847b08f2 0x1a7434f82110cfd 0x17423c802f0d1e 0xa405480ad00ca) (w 0x14f438b405d80a6 0x4345c08253168a 0xccc12b87ab03b6 0x1c406388771162)) (q (w 0x1a4435a840f057e 0xdc02e87930f62 0x11ec23c8053015a 0x14e05380a90052) (w 0x24e433583531151 0x1a8c2cc8037035e 0x1bc401787010dfe 0x17623d86ed08f2)))) (q (q (w 0x3f423d81511151 0x194053805300ba 0xe8400a40298052 0xeac0144053807e) (w 0x17612f8bb68053 0x2a0a032c89501f5 0xb62038c09110d2 0x150407d40a79122)) (q (w 0x37624e80fa8153 0x71a086c52b0ab1 0x14ac14141358a56 0x53e2a680fa828f) (w 0x3ea0a8c52b0781 0x14ac140415584f2 0x6162a780fa82e7 0xc6c27d01f5)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,125355869667463),(4,129208119910464),(5,125355869667467),(6,125355869667475),(7,657604719695413264),(10,14362787926),(11,1282437145588709876344517400990511179273355296),(12,16309264599),(16,1117021912754675832),(17,129205166858375),(19,14564114486),(20,1843409),(23,2072801),(26,954875282531164297),(27,711652313672458273),(28,9150296712869919252510),(29,6383294109016499798150),(30,1139537713278034093),(31,14362820694),(32,133605763563676),(34,86871619780641),(35,8966176092741350899847),(36,11843327642267988451354),(38,2332739577330310856690096788619295),(39,10588976081698453446681),(40,1094503367412269212),(41,133605831131222),(43,15839396013),(44,15503646784),(46,15772000422),(47,1139544861378568360),(48,12618117929805699014681),(50,1062978720179241074),(54,1139547611231617193),(56,5111781311524183131099507672416288),(58,15503794321),(64,1294366),(65,139103993143472),(66,114910240563337),(71,1843230),(72,1135043461780512846),(73,239478555724302879372056982676053456799775627191435274),(74,2312442300355490579888528234397717),(75,58654213782778251633642296189116481565),(77,139103657795805),(78,9298280537012527562924),(82,13873068553795116367962),(83,1400651923061030938),(84,134154512908402),(86,1499200),(87,9298280543063196311585),(89,1409192),(90,6715331001493094449206),(93,819742003264143393),(95,60755016410209124877500552),(97,124527033810824856198184985),(102,1094478076094898315),(103,125356205023374),(105,1876193),(106,15772475471),(110,129208120270962),(111,564565645203929936007949082760),(115,1026924081684218010),(117,16913326204),(118,7932924208294927843466),(119,127008895336631),(120,1089973376754573481),(121,133601267253281),(122,128658163024041),(123,835674),(124,136355281420461),(125,1982578),(128,4612122915974116999197),(131,4462667441652123926058495919726737),(132,16644915320),(134,136355885252723),(139,85767141957691),(142,702611573944311835),(153,9150593946049359388705),(154,15705333875),(155,3383607),(156,12282306713),(157,86871083008033),(158,90),(159,1040456873349054632),(160,29319845736435318991872026),(162,127005405356167),(163,100067571810419),(166,73148129491845444992737420),(167,139104933027954),(168,117661972979827),(169,8966176092743229816966),(170,102816619585650),(175,127006075904058),(185,102266796662899),(187,139103993364706),(192,123155906691105),(194,136905641074802),(196,702614872478982169),(197,123155772473377),(198,102816350888050),(200,710612342524821478048868286486),(201,648571676950536217),(207,1139543761866948777),(209,1026921331898392726),(210,8412728728487684415633),(211,80273610948643),(213,1925288),(214,15772475564),(215,10604134430),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,1022573837773095336522956595222),(221,139103993299061),(222,92918531571846),(223,95117554827398),(225,1925351),(229,1751956332824813574),(233,1121499123834757255),(234,1040456320774668455),(240,1035927981665894568),(242,125356876226699),(243,3793263718511453111298992850067481),(244,1094503917570834570),(258,123155771932705),(262,103367400738063698075705419),(269,1053944578930204810),(271,136904701485232),(272,129204227285134),(273,103367622080973234130591759),(274,29319808793399880902377501),(275,1139547611231650008),(277,64475265903537215234865257122017591328),(282,15906201768),(286,8264843959344669401113),(288,8966176068549947244678),(310,139100704678057),(313,1040456869725134994),(315,842273747041968275),(319,102266796662930),(322,128102769434758),(323,1116992773347090489),(324,114859759342597481028821024),(325,19647258430245742634549270),(329,65287897924442826694877320),(331,11437526291493953937430),(334,83568923975735),(336,1121499123901980838),(342,916113412467674390415538610231),(343,8966158069546815512711),(347,9150648035428604969102),(348,36574286205931623916429337),(350,29319808829440772280672285),(365,8412566580757278294173),(366,842266599142613106),(373,9187568546823122845869),(374,15975398314778928013338),(378,1117015863494377505),(380,11806758473767282212896),(390,708172432527603088907829780506),(397,8965964399369407144070),(399,1139547611231649980),(411,96722588789159843437436960),(412,931007081019835655304376189044),(416,1026921331898531990),(418,203425893236837),(419,139104932790350),(422,716158662683549838),(425,15975938816553603498016),(427,1139539913643360432),(428,846825949201204203907133145176),(429,1134992873239355453),(430,1116979579208007713),(431,309512515282083774287235506198),(433,708177871660773686612589207584),(434,133605495578802),(435,8264961087019841667105),(438,10551929459065653248025),(441,13023919262985399754778),(443,15436890285),(444,71334297747797115429912608),(447,1117021912754765944),(448,76170444040871572367687828),(452,5132066197314277501419498837278907),(454,14362001441),(456,12986944727638820380743),(457,963870386419859479),(460,1008889883777048600),(462,12987052816778052313120),(464,1094498968627798199),(465,129206173671594),(466,7563957791726800871560),(472,12617998509),(475,9150301219222755262584),(476,1094498968627724434),(477,127005942538416),(478,1139544308938154118),(479,129207784399017),(484,16980074669),(485,1292580927314640918),(486,13023964301730452537376),(487,129207851475113),(488,123155504037921),(489,16617236399593237087901235419493253126),(490,10551929440923711389721),(491,29319845736440270149992480),(494,1121523316110491816),(495,138555110105305),(498,117660294946902),(501,136903694876841),(502,12618090910408166268998),(504,70125962498741015371522135),(506,1053965469717487647),(507,1022419930287661190),(508,8486511163792654278743),(509,102265185222683),(510,1026921332234084502),(511,1761394),(522,9298275989428407902297),(523,14832836784),(524,86871082909729),(525,1121521666105204940),(527,129207784259722),(529,123155906789409),(530,1094478076094685318),(531,127005875372202),(532,11621863147636018077725),(533,11806461178467179749408),(534,1026944424662892697),(536,9335146978823103660189),(542,1117015867454570648),(543,100067102228534),(544,1139539913643262013),(546,1053970418393022633),(548,1121496924475826326),(554,129208119853225),(555,1121523315976618157),(557,1121529913382019245),(561,15772475561),(563,1040432681274564761),(565,1121523316110786728),(566,8671005667366314361008),(568,8523418181985845526698),(570,128654404550735),(571,1094500068877623360),(577,29319808829438021958082586),(581,117269494288334069109948482),(583,123155503128600),(589,6937183315135627198525718412320823),(591,15705358563),(592,16242229475),(593,124258908258418),(594,139104060145840),(595,206716307021912),(601,1139547609016713330),(603,1058472368484516008),(616,9335092958170382573744),(624,1916992),(626,9150404801458388541468),(632,129207784521896),(636,284753715308100463677694885914),(643,9335174031210683383981),(647,139101979648157),(648,125356339462312),(664,1896079222515712050),(668,100617193595030),(670,86871284777103),(671,16309379303),(676,13872496542212319518776),(686,138555110105300),(688,9335110970366580048016),(701,1135035764528603312),(702,27808651527886044909617183),(713,14351864145614343323654),(714,13651153631026661179442),(715,8929264580848700932241),(716,9150296712868308394014),(717,124527033810825405953998873),(718,117570471175457090184601610),(720,15089887040847405711394),(721,3449143),(722,1135035757279961163),(723,3547451),(724,1860111448459337810),(725,136901480022185),(726,1139536065151606984),(728,3449113),(729,3514649),(730,3547417),(733,47757956977147945633456161),(734,129205167079578),(735,3383583),(738,3514655),(739,3547423),(740,1121512869407883437),(741,129204428611723),(742,14315123807345938333762),(743,14647165200672710262850),(744,1139547611231617208),(745,12986944724889504055321),(746,1032515441575152628765896966170),(749,11437526296992653131814),(750,284755528844466904000756973590),(751,36574286156372784414244886),(755,3547447),(756,3383611),(760,15705309280),(761,80273610948675),(766,3547457),(767,1099011914909302966),(768,139102181105837),(770,711649014735487006),(772,15052993570294320398402),(773,11806974655895244832800),(774,12618009843415447429145),(776,139104932913325),(777,129205234262170),(778,136904701509805),(779,3383639),(781,284755528881373903497283764246),(782,3514711),(785,15704883368),(786,27808651527885493341773846),(792,702641815480746012),(796,16980418748),(799,128654404550762),(800,129758144315565),(801,1139539913844588713),(802,1049465169229701254),(803,1121525515335106733),(804,1053967119858139305),(806,8486213926217247629345),(807,136904701427881),(808,1022612225890252600466699935773),(809,3416435),(810,3449203),(813,2515308503280075497729613917339700),(814,11611136139),(815,11585118278274758623261),(817,37783396497499936803749944),(818,127005405561001),(819,1121514516997619865),(820,37783175050993312446734415),(822,139104865796269),(823,11806208973589243494429),(825,3416445),(826,1058448728715944075),(828,118209782292633),(830,3383667),(851,684627416971264024),(898,819735405792378934),(899,837749804301860922),(900,80273610948672),(903,80273610948686),(905,138550009200764),(907,80273610948698),(909,1008886590141939808),(910,284755528844462396549617623062),(912,1135035764461666505),(913,1292583126337929242),(915,1139513522008613021),(917,1121515066820493479),(920,1121524412534538294),(925,819708462119526425),(934,9150593984536695742522),(949,1035914782559707169),(982,1917018),(987,1116994974383554617),(995,1139547611231649965),(1006,1135043453593067613),(1011,125359158403281),(1013,8965959894120512446615),(1014,11437373169657520209951),(1015,1121524965713928361),(1016,10551947470165694996502),(1017,708176662734954054389416337430),(1018,1950155949793017888),(1021,3449209),(1022,71334297747781722267123744),(1024,4665345428723485860579278326063130),(1027,125358554357905),(1028,309521584070549423609117614102),(1029,571996609764109550677930729494),(1031,1925293),(1032,129205167005838),(1033,103366643761299),(1034,100617260703894),(1035,1059731987518848873676346228762),(1036,309521584070549424160954171448),(1037,129205166981262),(1040,86871888314401),(1042,11342585991),(1043,86441775180659589822799886),(1046,11806479192865622130736),(1049,15772000395),(1050,139104596893867),(1051,2629947),(1052,309514328670813196232205615135),(1056,309521584070576447957808676896),(1057,11879678030),(1058,1139513522008596634),(1059,12987070831177367224352),(1061,13688047119174080364604),(1062,3514721),(1064,1445708812874547232),(1066,8486322025807209447558),(1067,3383643),(1068,42041297796418856933272514776873041942),(1069,26297162157928486757777430),(1070,871585959133831136440144814112),(1073,1134987379708313724),(1074,29319808829428677921341469),(1075,309521584070535900715876286496),(1076,138544975421518),(1077,127008761233591),(1078,13651613032275862511698),(1081,3449175),(1086,1135009371148263485),(1087,127005875388566),(1088,9150593984536427307062),(1089,2892119),(1090,1094472577530028200),(1091,1117015865104793657),(1092,626472924513693461712236642456),(1093,824241204979908742),(1094,129205167063206),(1095,16712040617),(1097,136905573925033),(1099,3416411),(1101,12765664863547799822362),(1102,1139547611231748312),(1104,15503769769),(1105,127558852591799),(1106,127005875323022),(1107,15436333086),(1108,15704768542),(1109,15302287537),(1113,136904835317790),(1115,15435685952),(1116,1884224),(1117,15436791894),(1118,842259452384034894),(1120,1117022465396441256),(1121,16711983288),(1122,14564270256),(1123,2028466290842674116885172300431366),(1124,138553498763357),(1126,287236849089221411937397956634),(1127,6494024117452704669832),(1128,123155906756641),(1129,136351858475181),(1130,37783211921949166198521888),(1131,1139547060603060397),(1134,136902889250969),(1135,125359426797777),(1138,1135009371148230714),(1140,102815814008966),(1141,55616491363022193669849224),(1142,455612715245090992391564951686),(1145,12765664862997775466522),(1146,94002247012743191644733472),(1148,606655908033303576105819775126),(1149,129207784136843),(1150,1062972671053398160),(1151,16711811241),(1153,125355869667470),(1154,284755528844462396551161184281),(1155,127558852821161),(1156,129205167063182),(1159,8264843959346414444571),(1161,1445686270402904086),(1162,309519768837001462063827255318),(1163,15570673806),(1164,12684992654),(1165,11409891470),(1166,11585073225236054728730),(1167,129757875929289),(1168,133605831155925),(1169,1139547061408858300),(1170,129207918461070),(1171,9187505471138766872729),(1172,128653061644312),(1173,702630265642000443),(1174,7305658338148569120903),(1175,1117022465396703432),(1177,136351858401432),(1179,13872496542762007986201),(1180,113643639274792352479641625),(1181,29319661219450040407744537),(1182,9298280542513307254996),(1183,1094477526070509718),(1184,1094477526070542490),(1186,4908897777441962907094205885505568),(1187,819738700904136727),(1188,119311374540934),(1189,136351656902713),(1190,136905573990569),(1194,13691871379),(1195,127007620407462),(1197,139104597278893),(1200,819742551074037814),(1201,136904701509808),(1202,29319698144468883111936022),(1203,1558361475654434842),(1205,1139547610426310825),(1206,1022417731398590602),(1207,11342758030),(1208,29319698112917294823981070),(1209,544755278406032920444406988938),(1210,1044962122311319761),(1211,1053944579198648486),(1212,12765709902292852490266),(1213,29319845736440270149648410),(1214,1099011914909532372),(1216,1139547611231117459),(1217,5866758253904959512718),(1218,1396214294534086678),(1219,16926990841650492131721238),(1220,128658297323616),(1221,36574286124867380379582496),(1222,96722330548270654896406560),(1223,136903694557337),(1224,1855597951952060448),(1226,309520072655047512639608127520),(1227,1008921229187940529),(1228,262474119589653374185372729350),(1230,136903694672041),(1232,1544764912113598486),(1233,136904701313113),(1235,29319845736436971480547354),(1236,10551929453568162258970),(1237,53199119357155449502834823),(1238,1121523865060974759),(1239,136351656296505),(1240,1135040711994867791),(1242,1044962122311319752),(1243,136905574113496),(1244,564568666485501838499333218449),(1245,75264192533139003727396894),(1246,309519770017737215563648335942),(1248,129206375022737),(1250,1697892797673570336),(1251,1139544312227045589),(1252,129758144512075),(1253,15839133801),(1254,12617969311018599497743),(1256,9187523502580377649304),(1260,129207784399021),(1263,1094475876803010707),(1264,1058449279075737739),(1267,15237447501882203758617),(1270,1540340479806816278),(1271,1139544860908806301),(1272,900817241917956230),(1273,96768433021074),(1274,16617195862012337906097615151594356742),(1276,139103993348300),(1281,86748101947868244244430873),(1282,1026921332368294054),(1285,7674638256168789745799),(1286,11409694862),(1287,9335169527061367455956),(1288,1049465722005758094),(1289,11611226254),(1290,119311374639250),(1291,1139536064882999453),(1293,11806353092076122865689),(1294,136904701337773),(1295,1558361479949549659),(1298,1035927981263011974),(1299,134156727894237),(1300,37783211944482009621430304),(1301,299610809352780439751368302624),(1302,10671013966),(1303,8929066404872709161106),(1305,1121523865665069209),(1306,9298217461877927280794),(1309,1139547061408727245),(1311,1094477526137757862),(1313,8929061901822569136274),(1314,8929264565456209174663),(1315,136904701354157),(1316,1044962122311344342),(1317,1121521666105114777),(1318,76171514204268464082493656),(1319,9187518997881372934296),(1320,8671005642622873198726),(1321,1139507474359107614),(1323,11806479192865622130720),(1325,12618009843414642122777),(1326,1089974476467519658),(1328,9298280510623711592617),(1330,1121523865061089449),(1331,1121523315305275561),(1334,1094477526070321287),(1335,117661771554950),(1336,8966176069101918019757),(1337,616563959642325039907743424544),(1338,136904701509777),(1339,1094478076094898330),(1341,9187577560622870315190),(1342,139104597016749),(1343,1089973926375932043),(1344,9335169523212271427798),(1348,10551929453568162258958),(1349,1094477526070411414),(1350,1139539913643598028),(1352,136904701575352),(1354,1121515066820534441),(1355,41875610933512949663507495060878082062),(1357,8965964399369407094918),(1361,12987052816778924843040),(1362,12618090910408166268950),(1365,16926990841650492131713038),(1368,842260551895662620),(1371,15704965174),(1374,11141259406),(1375,15436873824),(1376,10552181672741024563231),(1377,126456051654710),(1378,15436529718),(1380,37783396411922745173434393),(1381,138551150125212),(1382,1139535512979595432),(1383,1026944424931295389),(1384,11806208973589042167833),(1387,127005942538390),(1388,80273879416966),(1389,83569394008097),(1390,11806208973588706598929),(1391,1040450824424702118),(1393,111829918476942290041921591),(1395,11437499272096421175334),(1398,8523224525001234464906),(1399,136904701657254),(1401,15771992232),(1402,102266125484090),(1403,125356138135720),(1406,103366643810477),(1407,94569275572254),(1410,100617260572807),(1411,1135043461848514738),(1412,716152614698098721),(1415,95118897176722),(1416,102816283992218),(1417,1040455773099180166),(1419,1094503917638443174),(1420,12416532649),(1422,9335142475223409205418),(1423,1135044010999939241),(1425,102815948292238),(1426,138548934877277),(1429,1008908581582118970),(1430,139103993397424),(1432,623996742166607659126263726214),(1434,1116971880478941265),(1435,1139547611231781052),(1436,435806883542358030672054009992),(1437,129207784398986),(1438,127008962789590),(1445,11879563294),(1447,15772434605),(1449,123159598211216),(1450,15906218150),(1451,86871888060443),(1452,128655344214185),(1454,1135035764461805769),(1455,136905037242544),(1460,1135009369000501275),(1461,136904701657257),(1462,15503999145),(1463,702640713217220636),(1467,1117015867252736089),(1469,963853889651286094),(1470,1121498023584800846),(1471,8634085150470546735193),(1472,11812520075),(1474,75264635291046463315312792),(1475,15637749902),(1477,8560298174177856389209),(1478,1053967119187017895),(1479,67707852749232456374354064),(1480,1008925627905581208),(1481,14027415690),(1484,1925349),(1485,1876144),(1488,1094475325906346131),(1490,792721506018967691),(1493,102815948218510),(1498,129205234262192),(1502,9298276039463032807607),(1504,623996742166819330510323900585),(1506,1139547061408465069),(1507,15235121320),(1508,125355869667495),(1511,1094478076094898346),(1512,1094477526137757831),(1516,101167351849095),(1517,136903225057464),(1521,127005942538418),(1522,8523422683936205406358),(1524,1040418382992457758),(1525,1040455773099319430),(1526,11437499272096421175318),(1527,124806986301610),(1528,1121521114201645228),(1530,94569275523096),(1531,100616656593046),(1533,125355869692072),(1535,11544100942),(1536,85765866643483),(1538,1139547611231748280),(1539,139100033491101),(1540,11811512359),(1542,123156846411872),(1547,13651694059681800183858),(1548,11437373169657520111647),(1553,1099011913835569335),(1554,1139514620849135674),(1555,11409809553),(1556,571996609764109550677863374870),(1558,15705227350),(1559,720663361889706119),(1560,648571678695759951),(1564,9335174031210079502548),(1565,129207784308875),(1566,1040455773099180175),(1570,1670868451063119914),(1571,1121530462734844057),(1572,1121529913650503849),(1573,12765583798204147130397),(1575,139103992938577),(1577,1026921882392559784),(1578,792725903058739334),(1579,139103590678684),(1580,134700644655253),(1581,1062974871486234800),(1585,9335079425928473149594),(1588,136904834859098),(1592,73450139590326567721648266),(1598,127007553093801),(1601,127004733890631),(1602,1058448728380383377),(1603,127008761127081),(1605,8634098644228005576842),(1607,113643491624268673533354039),(1608,139103993036976),(1609,129207918493864),(1613,824252750724522122),(1614,75263491412736369298186390),(1616,111829881506892948957519927),(1617,1135035756072149085),(1622,86871888371745),(1624,125356205236392),(1626,1094500065320698015),(1627,29319808829438023770046493),(1628,1094500068139303080),(1630,828762947891486873),(1631,828762948696744074),(1635,1116976276981882958),(1640,5132066197314019215469570044534936),(1643,55616491367525793297227912),(1646,8523422707028029964456),(1648,8634040080387332194393),(1652,16913318012),(1654,9150233644879191466009),(1655,1035896640617848925),(1657,1917158),(1658,86871619936289),(1659,284755528844466903997535723542),(1665,123155906150433),(1666,5829828728713110102049),(1668,1884250),(1669,15436562490),(1671,136355214311597),(1673,133605830647955),(1674,1008889889078911009),(1676,126454441189409),(1678,16644882552),(1681,1026923531794169998),(1682,9150409306712719835270),(1684,11437814554856864014358),(1685,309521584070553915114117136413),(1687,15704997946),(1689,1053956674497675430),(1690,16913350780),(1692,128653330079772),(1693,15704752156),(1698,86867928891425),(1700,123154966626337),(1701,79171347496993),(1703,1053965468711075873),(1708,15435776079),(1710,138553499295945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087674 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12820d4c27b01f5 0x14ac49e41c78a56 0x84649f80fa83d7 0x283a114c9c701f5) (w 0x277c07d422d8a56 0x90e2958a4c8467 0x3ea12cc52b1489 0x14ac51d425b92fa)) (q (w 0x9d649080fa84e3 0x3ea13cc52b1485 0x14ac53f427b94f6 0xa065de80fa84fb) (w 0x2f12141cb0701f5 0x2f4407d42918a56 0xa7e5e780fa8537 0x3ea153ca3f01f5))) (q (q (w 0x2cdc07d42f39782 0xc662958922862b 0x3ea18ecc2301f5 0x29c407d432b980a) (w 0xc7e18f80fa8663 0x3ea199c5d101f5 0x175407d43718772 0xdf662480fa86f7)) (q (w 0x3ea1cbcc7101f5 0x14ac52e43a79362 0xeae2ff80fa8753 0x3ea1daccb501f5) (w 0x14ac07843b999a2 0xf0659880fa81e3 0x3ea1e1cd1301f5 0xabc07d40198032)))) (q (q (q (w 0xf1621280fa855f 0x3ea066c0cd01f5 0x194407d431b8636 0x2462958090878f) (w 0x3ea175c52b05d5 0x32e407d43db9282 0xfa661c80fa87cf 0x165a20ec89d01f5)) (q (w 0x7a407d44218a56 0x10963f580fa83d3 0x3ea223c52b1289 0x29dc07d4459962e) (w 0x67e295819e88bf 0x3ea237ca2701f5 0xe2407d445b88b6 0x123644280fa8713))) (q (q (w 0x3ea248ca8b01f5 0x14ac51744939536 0x127654b80fa892b 0x2c72250ca6d01f5) (w 0x1f1c07d44a98a56 0x12fe4c080fa8957 0x3ea1dec3bd01f5 0x14fc07d44c18a0e)) (q (w 0x1b603680fa899b 0x3ea0a6c52b0299 0x14ac1a244318862 0xd662958358868b) (w 0x3ea113c22701f5 0xe8407d42418482 0x13565d080fa8743 0x3ea0a9c15301f5))))) (q (q (q (q (w 0x14ac24d436586ca 0x11de23b80fa8937 0x3ea079c0f301f5 0x11c07d405180a2) (w 0x10602080fa808f 0x3ea057c0af01f5 0x14ac038405380a6 0x2f1c25784c480e3)) (q (w 0x76c02e40fb8a22 0xb4c42e875080bb 0x17d42fd85e9109a 0x35744b9887d061e) (w 0xfc19f8d150642 0x14f423e847b02ca 0x6540c942d38406 0xc8620a87c08327))) (q (q (w 0x33ca20ac2b31a55 0x10a432f44c5899e 0xc03e8a508853 0xbbc69c811689b3) (w 0x13b6139825089d3 0x13d610b81351625 0x13de13f8b8d06e1 0x114c65b8097090d)) (q (w 0x1c943df87710dc6 0xfb204bc75d0f9a 0x114c2048aa31106 0xe660ca839889fb) (w 0x13e1ea83b3009d 0x131a254c2070951 0x94a0ebc33b03ae 0xcee0e8826100f6)))) (q (q (q (w 0x1ba2283c17b0e5d 0x1ce40ba850988f6 0x5d6366872f031e 0x144e5678027092d) (w 0x94c128827310a9 0x146648180cf1356 0x1ec1a6816f0e7a 0xd9c39c81970d0e)) (q (w 0x1c1228ec1750e5e 0x209448d8261119e 0x1ec1a6851d0062 0x1cbc0cb83670d0e) (w 0xd9e0ba816f0e72 0x5d41b382691371 0x11ec05d873d02de 0x11ec05d451d86ce))) (q (q (w 0x147e13280bb86ce 0x19c04680330a25 0x147405d851f087e 0x5bc39e83670052) (w 0x7dc54a403382ea 0xcc28386a880cf 0x1cec39c40bb8a12 0xce01986a90176)) (q (w 0x1d0205dca0b0789 0x2b1439985150386 0x1eb42298d3a82eb 0x62c613842286cf) (w 0x141e18083188847 0xbc18282310845 0x142c13384a4860b 0x143c12f88fc8847)))))) (q (q (q (q (q (w 0xbc18284230316 0x4cc3b843058a16 0x1b3c0c787508267 0x97c60344238e92) (w 0x70410381e08a13 0x144e0e383768a1f 0x1d4208ec11d0ec9 0x162422584d1090e)) (q (w 0x1fec42685630a8a 0x1d2418785f90bf6 0x148c265875d0f6e 0x147e48787a48a3b) (w 0x17a4426891d090e 0xdca295c5f50bf6 0x1d9436884870236 0xdce295830f131a))) (q (q (w 0x1394159811b0f61 0x18f42d3891d023a 0xa3c1b98887090e 0xe6c28e844b09a2) (w 0xa4417482370c02 0x144c28486110a0e 0xa3c0e2850b060a 0x13464e2856286e7)) (q (w 0x13964d7878f0ec2 0x27e42f684990a61 0x294c5ab83f5123a 0x9bc1188b53184e) (w 0x8dc300839b0a3a 0xc14283829105d2 0x9c4285822d038a 0xa3c28485130c22)))) (q (q (q (w 0xbc1b9895b0a8a 0xdcc4ad854509ca 0xba411b85230996 0xa3c28986110522) (w 0x1342116c3050a16 0x145c1a342718566 0x1382148c4ab082e 0x132c182810904e2)) (q (w 0x129411880650a46 0xd1e116850b11ae 0xdce28586010629 0xd94260895504fd) (w 0xe0c1d58473093e 0x2d7c255814f06e6 0x1424285828f068e 0xd1e12f82cf045a))) (q (q (w 0x1d74138825f1395 0xd1c182850b0792 0xd941e4874886cb 0xa443ab4365868e) (w 0xf265238301046e 0x142c1a38365062a 0xe6c4284315845a 0xf243db8527061e)) (q (w 0xc0428587490ea2 0x323c08e4347846e 0x4242d387fb05aa 0xd1c243863d0c6e) (w 0x9ac1cd83050896 0x148c26583d90152 0x6400a883500ca 0x149c1c1847311ae))))) (q (q (q (q (w 0x162453e82370a12 0x8b418a85450a16 0x235c03285f1051e 0x29f42858237106a) (w 0x6611683150a8a 0x1f9c4c682ab0665 0x1b641e383730bea 0x112c1a381c50f4a)) (q (w 0x29f4180850b0b12 0x18041e38990823b 0x47414886dd0f56 0x8dc1a38019148e) (w 0x15142c48a7d0896 0xc14285828f062a 0x26c00cc22d0a12 0x71401e85ac823b))) (q (q (w 0x71446f8019023a 0x8b400c850b0452 0x163c11b8c5a807b 0x142c11481c5007a) (w 0x26a00cc22d0032 0x7142d688df123e 0xba42c7858b07c6 0x15a01ec50b0032)) (q (w 0xf8c01e84730706 0x64174858f0b16 0x60200cc50b0a12 0xd4456f403d84ca) (w 0x26e0ca823c80af 0x123c04d81890ecd 0x47662c810e8137 0x6c20c4c0dd1585)))) (q (q (q (w 0x2af4505808900c6 0x2e1c48141c584ca 0x1fc584871a8453 0xd3428c423d80fa) (w 0xa462ba807b170e 0xb5607188f90891 0x4760ce811d1305 0x2af42ba8a910c89)) (q (w 0x15cc16a811d01c2 0x1b3208ec19d00f6 0x1cdc4b08739196e 0x1d440658bec85ab) (w 0x57c3a543058e72 0x18cc1c883ec82bf 0xc56313885710e6 0x110c1c783951379))) (q (q (w 0x2b6218ac3b3062a 0x1ec0a285cb069a 0x295c416813304ae 0x34406c88c68267) (w 0x4dc42b8bed0886 0x4cc3e685f50766 0x9bc21486e30fbe 0x101c20188810e4a)) (q (w 0x11ec23e83150812 0xc52099c3b30a2a 0x4ce09987710812 0xcce40784631819) (w 0x17409a43478f76 0x76c43f8b1301f6 0x11f412c82c101c6 0x11ec099834680bb))))))) (q (q (q (q (q (q (w 0x115c31f41338a2a 0x11f428a81ab026a 0xaac02e8133058e 0x17c2099c47d007e) (w 0x4cc22882598666 0x324a075c0eb08f6 0x1ea43d6880f08c6 0xab2075c0eb0267)) (q (w 0x97427642ad9096 0x11f403d834d0842 0x9746a48a7284bb 0x1b4c156878f16fa) (w 0xecc178826f0852 0x1d84399879110d2 0x3ac3c387810f06 0x11f401f847b00ba))) (q (q (w 0xc545398b7680bb 0x1adc35886b508a2 0x17424786ad0d8a 0x57c23e803f08f6) (w 0x203c1368af280bb 0x25d2075c5150d7e 0x133c1ab8963026a 0x30f41058134855b)) (q (w 0xf72199c253049a 0xab65cd82ad148e 0x97c1ee8bc71679 0x11f407582c7055a) (w 0x97c059434780ba 0xccc57b435183ee 0xd96160835783b6 0x19945ac84ef0631)))) (q (q (q (w 0x18e41b282cb190e 0x6cc4a4829286cb 0x2e04263807f02d6 0x7f4332819904a6) (w 0xb2c18381f103fe 0x3ea0fec47d11a6 0x38c0ed887f0666 0x11f41b281fd0582)) (q (w 0xd1c075835103fb 0xb4429a40eb80ba 0x13ac2fe867d061e 0x5c1eb863d0c66) (w 0x10241d98aa312f6 0xcec12e8902802f 0x5c6a4820500f6 0x1e1c15584b50896))) (q (q (w 0x1e0c3ba870d0f02 0x53212ec47b0ec2 0x8e4071887f0332 0x21945ff82cb0da6) (w 0x9740fe825703ee 0x11f401f878f0812 0x11ec3b087830f02 0xb141168732829b)) (q (w 0x3ac358814d16fa 0x1e3a02ec15f00ba 0x121c551839b0c2a 0x81c17c85fb109a) (w 0x199410a813481d7 0x3aa0a6c1f7190e 0xbfc180820510d2 0x2292075c7610f06))))) (q (q (q (q (w 0x3ac1d482e502d2 0x28b423d8bff040e 0x174155814d01d7 0x21fc16f88a482bf) (w 0x81c10a847483fb 0x94456583a8840b 0x12a44814205840a 0x5a40fe820518ae)) (q (w 0x11ec0a6812902ce 0x81662b8c6283fb 0xb941028a1d0615 0x7f423d814d0596) (w 0x2f1c59e800c840b 0x11f40a3820505fe 0x7f417282e7029a 0x109c11b80fa801b))) (q (q (w 0xb9c172800d03b6 0x2fea006c1fd029a 0x341038bc7167a 0xe8a006c47d029a) (w 0x4d44f0820f1726 0x11f430a8457148e 0x174006815e81f7 0x1b145928840801b)) (q (w 0xec4174830105fe 0x123c07d8b770d86 0x17623e847b0d6e 0x19a42008a9116ed) (w 0x1acc35a86b70d8a 0x51e26b8bf481f7 0x51c2ba415f9716 0x2fd40cf8a48828f)))) (q (q (q (w 0x67e0a388890ad2 0x27841d4881315d9 0xc8c4da813509de 0x43623e8319021a) (w 0x1c9c08a84830d41 0x13fc35f41fd85c6 0x8161d983d706d2 0x163428884d30219)) (q (w 0x7f418c82050896 0x1aec35b819f16ee 0x17435986b50766 0x3424786b101f6) (w 0x1522086c47d08f6 0x2f943fd89f51296 0x2f404c8637066a 0x25ec24283d709fa))) (q (q (w 0x123c5bb86c319ee 0xecc35c86a50d76 0x26635b84530d66 0x292431985450b51) (w 0x51c26b84850ae2 0x2fd4229809902be 0x3ec08683030d42 0x1ad435983b300ba)) (q (w 0x11f424786b70d62 0x83202ec00d08f6 0x12141eb86330c2e 0xa4408e40998766) (w 0x2db207dc8c3033a 0x476231810d826a 0x2c3a075c9af01d6 0x51e002800703ba)))))) (q (q (q (q (q (w 0x2c4424a80a30215 0x31540b4816502d6 0x81c12f8c271426 0x2cf40a38b131792) (w 0x11f408e8467026a 0x3402e811d0356 0x1c6c0cb870882bf 0x774125834d001e)) (q (w 0x3640688998833f 0x187432a83f31942 0x17bc2f6836b072a 0x9bc1d982d909f2) (w 0x1ce428f80d18a2a 0x1c643bc87830ea2 0x9bc177872e81b3 0x18ac2d382d905ae))) (q (q (w 0x1b7a08dc11b1896 0x7f636985150386 0x34bc105811d15e9 0xfc1d981fd0236) (w 0x80c102c0d90406 0x3423d8467096a 0x3f40af803f0266 0x8e60cc820d88fa)) (q (w 0x32dc1eb83950e95 0x114c1d984fd0812 0xa4659a809684bb 0x100465b80990e95) (w 0xecc12e82911522 0xfc00681fd08a6 0x4cc23e80fd02be 0x11ec0cc816f03fb)))) (q (q (q (w 0xbbc0248adc8523 0x1ce434986d90a3e 0x95c14887670ea2 0x5940cc823904a2) (w 0x3423d846702be 0x11ec12c404981fa 0x18744d18aa48473 0xa4605e82990bca)) (q (w 0x7740d8812702da 0x3412a834d0392 0x11f407e815f007e 0x542149c0490266) (w 0x36c05b80b1193a 0x6dc58940b188fa 0x11f403f807d0492 0x5b40e4829082a3))) (q (q (w 0xfc058815104aa 0x5cc024813308fa 0x3f4006815f08ce 0x2c40b482928163) (w 0x62c0fe82388163 0x15c4f8417388f6 0x54405b810f0216 0x54603f816b0492)) (q (w 0x176c0cb839f11e9 0x1c3c38484090566 0x7f609383b7001e 0x424261851b09e5) (w 0x2a9465084090932 0x1784197861d0ca6 0x2f414c885b0bca 0x7240ee81fd02da))))) (q (q (q (q (w 0x2c40a88255069a 0x3423d826f02e6 0x57c01f81330766 0x95c024847d01fa) (w 0x22042ee40b18472 0x2f454881738066 0x9540ee80b502da 0x11f40af803f02a2)) (q (w 0xe7c01380490266 0x11ec23386870e66 0x7f611c80fd001a 0xe7c0fe82250d99) (w 0x2c4399872f0d0e 0x4cc07e800d08ce 0x262058c23904ae 0x97404b8a910802))) (q (q (w 0xe7c1d986cf1656 0x1d2434481970e96 0x1004548874c812f 0x1a240cb803f0c36) (w 0x8ec5e441fd8e92 0x11443af8c250b1e 0x5b405e81fd0896 0xd340ee81b1024e)) (q (w 0x25c0a882551236 0xfc11c80b10eaa 0x57c006847b08fa 0x2c6024813301fa) (w 0x42a093c4f515b1 0x163c6588143005a 0x112c228875f09fe 0x8bc001821b0eaa)))) (q (q (q (w 0x3840b68115134e 0xe7c0cb834d024e 0x1d2c3a88689012e 0x4cc1d9800d0e92) (w 0x11f407e815f007e 0x2c412382450092 0xb4658409788f6 0x320c29a402d8222)) (q (w 0x169c30f865907da 0x1004013826f05b2 0xb409341438766 0x2e640a1810f0142) (w 0x5b408a805b0436 0x57c01f800d08ce 0x80c099847d01fa 0xb61178247048a))) (q (q (w 0xb406d80e1024d 0x2c41228247012e 0x2a016c04908fa 0x38406d81b10412) (w 0xb40b5825303a2 0x2a9413789a08017 0x2cf204bc401004e 0x85c69c40b1895a)) (q (w 0x36408d86d30c62 0x4220a1c2030766 0x2bca0a8c5f10812 0x187455281510416) (w 0x54613782990bca 0x1ce40b9839b0389 0x50c00580fb02a2 0xfc05884b5012e)))))))) (q (q (q (q (q (q (q (w 0x57c0b180bd0266 0x72407e800d08ce 0x5ac070812703a2 0x2e23d847d01b6) (w 0x2c38382171a5d 0x3f40af80db01c2 0x67401581108017 0x1fc0ee8253005a)) (q (w 0x812015c0fd001a 0x43c5d281b3016e 0x119c25a8049005a 0x57c01f800d08f6) (w 0x80c099847d01fa 0x6ca04bc00b0056 0x260c087805b0142 0xac04b819d00f6))) (q (q (w 0xae00580fd001a 0x1c3c0d385f301a1 0x1b2406840978e0e 0x13e408d83170da6) (w 0x2cac4bd40a18766 0x49406c80a10846 0xecc08a805b012e 0xa14263405b8406)) (q (w 0x2dc03d824b0216 0x262050c199069a 0x1d2c3a884231656 0x34603d89828133) (w 0x8345d280a1036d 0xb40b6824b187a 0x252402d80d10092 0x11f40af803f096a)))) (q (q (q (w 0x9c200800b0266 0x3423d84670056 0x33c016400b81fa 0x2c03f81dd04a6) (w 0x952005c47d0162 0xb2013c07f03ba 0xae005825104ca 0x12621c821f0659)) (q (w 0x16e05883e1118a 0x23b402d8c550221 0x5940b5802d0cca 0x2c013802b00f6) (w 0x11f423d80fd001a 0xbbc4898a1a8017 0xa7436b826f0196 0x3639b87650d6a))) (q (q (w 0x1a843668b6f1209 0x3600683b3196e 0x147c17782ed0c3d 0x1d9c39c849b0db2) (w 0x3600a83d1001a 0xfc45a9896b03d5 0x545bb84cf12c6 0x1a241cf84468057)) (q (w 0x343a587510e5a 0x3600a83d10056 0x2dbc67b8c310f01 0xa741a987ac805b) (w 0x122438e863d0eca 0x1582016c0cb005a 0x14543a38741042a 0xb439b87330cd2))))) (q (q (q (q (w 0xd4c30f402d87a2 0x1ce424d85f10562 0x28600a83d10ece 0x1740158015005a) (w 0x11ec005847d001a 0x2d4c15681ea801b 0xb653384cf12c6 0xd5a02ecb7b0f05)) (q (w 0xc6416940d98162 0x9ac05188a3060e 0x4d427781ff029a 0x30f457b88151a4a) (w 0xaac64d807f02d2 0x109c5c082530666 0x11f405881db0776 0xb400680590016))) (q (q (w 0x3623d800d08fa 0xb608e847d01b1 0x94c10a81351879 0x184c26240d9849a) (w 0x3640e889d105b6 0x3400580b10252 0x2742006c02d08fa 0x2d7a07dc1d1099e)) (q (w 0x94c10d8c3d09de 0x3ec1998b81049a 0xb423e800b001a 0x1b141168bf4801b) (w 0x1ad43548669023a 0x110418740fb802a 0x18343a389470e82 0x14541d986690e3a)))) (q (q (q (w 0x18cc30b863d0bfa 0x6e208dc39f0912 0x5439b80a50196 0x18dc3fd86331296) (w 0x252c1cf84890236 0x112c42c40a5802a 0x32c34f861b0237 0x1a1c34583b30cd2)) (q (w 0x3ec05286910d3a 0x2964a580150162 0x32c00b811b00e1 0x3ac3c7874b0766) (w 0x1dd43b086b10e66 0x252c05287810e1a 0xf4425a802b001a 0x11f400a847b0016))) (q (q (w 0x179c182400d805a 0xac424d861f0142 0x1adc00a87390ece 0x11ec005800d0056) (w 0x122006c47d005a 0x2c4462896316a6 0x2c23e800d087a 0x97c1ee400d88f6)) (q (w 0x98c059401784c6 0x34016c25f0057 0x1c5a024c265001b 0x4a409280b5012e) (w 0x66c0b68ba5022a 0x944101847d002a 0x121424d409780f6 0x1d3a050c61d109a)))))) (q (q (q (q (q (w 0x313c1b340998132 0x28424d84891192 0x2b9c2f2861d109a 0x545bb894b0132) (w 0x8d45af40a18136 0xb5404c40a584a2 0x72400a8b770142 0x11ec04d807b04a6)) (q (w 0x340248145012e 0x25e25a847d0016 0x29404b8bab17f5 0x11f4058804904a2) (w 0x25e006833b00f6 0x514128803b17f5 0xcec04b81630092 0x2c23e80b100f6))) (q (q (w 0x1f743df403b801a 0x25e1338a4e8093 0x2c41618bf119b9 0x76c03d8abc8133) (w 0x188a006c03b001a 0x2db4311403b84c6 0x21f449587728137 0x14844cb8b9a8143)) (q (w 0x12c42578329064a 0x48c39140a581a6 0x28447240b18fe2 0x2d63f987708143) (w 0xcb2069c2ab0545 0x29413940eb814a 0x46e052842c81f7 0x90a003c0a5000d)))) (q (q (q (w 0x29420d4125814a 0x4ce0528a8c824f 0x292a0a1c0a50fcd 0x29450b4145814a) (w 0x57e0528af682a3 0x2fea0b1c0a50a21 0x294629416d814a 0x66e05283b482e7)) (q (w 0x39a0d3c0a51a45 0x29456740e7814a 0x7ae0528924838b 0x201a0fec0a5124d) (w 0x2941a04205814a 0x83605289028413 0x69210dc0a507cd 0x2940f241a5814a))) (q (q (w 0x89605282da83cb 0x2f22116c0a51961 0x2945024239814a 0x91605283888487) (w 0x26e20d1c0a50345 0x2944554247814a 0x3d605280f48493 0xf720bbc0a502ed)) (q (w 0x29415b425d814a 0xa4605283fc84e7 0x33a09fc0a5027d 0x29407740cf814a) (w 0xa4e052846a81df 0x37a14cc0a508ed 0x29411440df814a 0x51e05281468453))))) (q (q (q (q (w 0xa5a00bc0a5002d 0x2b0412940a58196 0x12342fa82630b7e 0xb8c10382e90856) (w 0x306413581c905ce 0x91424f42978fda 0xa8e28a8774848b 0x1df2156c2251769)) (q (w 0x3242151c2a30386 0xc4c215825705d2 0x6ec13842b18566 0x20c26582e902a2) (w 0x20e27f85231922 0xa8c3bd85170ee9 0x6ee30b80c282a3 0xa02138c5030c81))) (q (q (w 0x9d412d42a397de 0x53c099849f056f 0x5c4b142d3883a 0xb5e23d804085ab) (w 0x1ce039812102b5 0x1a16dc1d112dd 0xffc23f400783a6 0xa6c00382a283a7)) (q (w 0x34c05e828a800f 0x1a9c0d8888b02f6 0x1c241e083710cce 0x4ac08a83f70c0a) (w 0x1c0aa8129025a 0xa7c21882e905fe 0x34e0c18772800f 0x832096c17b0ee5)))) (q (q (q (w 0x252106c8111646 0x1ecc17882f705f6 0xb4c50d8103052a 0x193c2fe85b50bce) (w 0x32c244832f0c7a 0x1ad414e840b1276 0xa41c287a511ba 0x23fc29187370736)) (q (w 0x136c3b282630b56 0x1e4c3d3871503c6 0x10bc102409587fe 0x1e9456d8d4b131e) (w 0x11ec37941e38052 0x1ad456d817b0f4a 0x137c0e2429d8eca 0x10421a8575092e))) (q (q (w 0x22a169c2c708f6 0x352c130803100f6 0x78c16987a51a8a 0x25604a816f053a) (w 0x1bb20f1c02905a5 0xdc356868b02f2 0x2f6c0c2843a806f 0x7cc0f8808b0ae2)) (q (w 0x98403d8b8704a6 0x5bc1ff88d107a2 0x22dc28b864c82f3 0x20944a4864f05bf) (w 0x5e423d8037008a 0xf14324417987fe 0xd0c0a4837d16d6 0xd426f8361011a))))))) (q (q (q (q (q (q (w 0xdc23481c5104a 0xa4020849700ce 0x6140b783ff08f6 0x26b41294035929a) (w 0xf44130807b170e 0xd60bc803511a2 0x78c129823d08fd 0x7ec0898111013e)) (q (w 0xffc39585750402 0xd4163816f0382 0x21c1c3814480cf 0x74c018807b0116) (w 0xd4033843502de 0x8f40b58cd6810f 0x85c27b408b82de 0xd340e788e915b2))) (q (q (w 0x7041ff82531236 0xe041c5814a811b 0x17c204fc1c10612 0x27c4468149815e) (w 0x2dc14281f30656 0x8f403f81690116 0x62c07585ab011a 0x74c21b82c7010e)) (q (w 0x19c217843502de 0x38c29c4087806a 0xcf449681bc82f3 0x5e40a4837d09b2) (w 0x62c045832b069a 0x7bc13081f903f6 0x10dc21a81d3010e 0xffc01a82c700ce)))) (q (q (q (w 0x19e0b48240806b 0x1fc0b482dd0361 0x21e484888d042a 0x1ec0ce808d1671) (w 0x442045c1c10062 0x526100816b02ca 0x98c16381c114c1 0x6760e68cbc82f3)) (q (w 0x42c2c580b7060d 0x5ac0b28505037a 0xcf40a28087125a 0x8040fd81f5170e) (w 0x1b40a7832b086e 0xffc1be84d902f2 0x21e163819d0382 0x96c0fd82450889))) (q (q (w 0x1b40a7832b085e 0x21c58f82c707fe 0x74c0e080870076 0x1040d082d28077) (w 0xee01d847b0052 0xcaa020c02911fd 0xeb2043c3b90fde 0x15c449847f0676)) (q (w 0x7c40a7806d1722 0xffc01d8041010e 0xffc13a83e880af 0x21c02b849e810f) (w 0x1b45c8813300da 0x15e020803b07fe 0x9ec29184ef0499 0x15b40fb81f103fe))))) (q (q (q (q (w 0x21e1ff82b680db 0x1b61ff806d01e9 0x70426d82630139 0x127a036c05700da) (w 0xe840aa83970cea 0x23fa099c23307fe 0xec0c2843b06aa 0xb0c2b8804107fe)) (q (w 0x2674036c4db00da 0xfac1c2888e82f3 0x2afc2288994833b 0x17428b83f88363) (w 0x255c67480150362 0x223c07581f109f6 0x136c1f5819d0aea 0x25340c2854507fe))) (q (q (w 0x10402b806d02f2 0xd604a80350076 0x544227844d0cb5 0x15e03f80668077) (w 0xffc4ec83bf0435 0x1b6096870080cf 0x40c1a4828d0075 0xce424284890ace)) (q (w 0x3f43e887c10642 0x61c33740958abe 0x4ac06e8c8a825b 0x33422f83a10422) (w 0x136c0b640cd81ca 0x107c10581fd0aea 0x1af43ea87d909b2 0x100428b800d038e)))) (q (q (q (w 0x5428a840b0812 0x133408440e588fa 0x11f400a84090fb2 0x1d62095c51701ca) (w 0x34d4651857b14e6 0x145420e8017015e 0x4ac2708401098a 0x66a0c2ccf301ca)) (q (w 0xd40c28187901e 0x2afa072c0e50256 0x149a095c47b099a 0x61612f8a13046a) (w 0x4ae23d812b0be1 0x11ec0cec259157d 0x3455f40e581ca 0x73600685128363))) (q (q (w 0xbc43a5812901cd 0x78e3c882e906b6 0x133425b807b019d 0x78c46a80af1a92) (w 0x73420e879110d2 0x151415582c716fa 0x1e0c3b0856f0aea 0x203c67940af88f6)) (q (w 0x2ffc0f1c4cf019f 0x7be3c780af006a 0x1e3c02e837716f9 0x5423d87830812) (w 0x7e600681c708fa 0x9bc57182f11889 0x2cec20f874b0406 0x1ccc3c88cf309b2)))))) (q (q (q (q (q (w 0x340e3847d002a 0x2ffc0a4822883f7 0x2bc0f781f9039a 0x1743c184090f1e) (w 0x5423d840101ca 0xbfc10d40af88fa 0xc32072c3ff0636 0x139c17e86df0252)) (q (w 0xffc08a897906f6 0x18f42e3863508a2 0xc720a4c63310ae 0x1514697845f143e) (w 0x15fc2bc82e905e2 0x18d4339863310ae 0xc3c1558be2839b 0x5540a4845f05d2))) (q (q (w 0xe640e6863d0bfa 0x526228848100b2 0xe640a483371a5d 0x18f42fe848100b2) (w 0x73601a82928293 0x12142438b770736 0xffc02c83990292 0x1e6a0a4c4510902)) (q (w 0x23ec13e41ef87f2 0x7d415041f99676 0x33ca0fac2c314ca 0xc520fec1c703f2) (w 0x114423e879b015e 0x71c679817719d2 0x48c40042018f56 0x33a422882010df2)))) (q (q (q (w 0x33cc0fe875702ee 0x832100c7ab038e 0x2a244d4806f022a 0x8360ed84d48417) (w 0x173a114c1350991 0x5442e6423382a2 0x9060a88608847b 0x1672122c1510b25)) (q (w 0x5441e9424d82a2 0x24e0a8809284b7 0x122a000c1510001 0x1c1ed415182a2) (w 0x9861f2803e800f 0x127a13ac00d0999 0x126c3ca427b88da 0x26e04d8cf284fb))) (q (q (w 0xa1606b83cb1351 0xa92069c0d30e01 0xa860038155084a 0x127c18d82af0199) (w 0xa0c389820f0462 0x1c15082c50582 0x55c0bd80f30d8a 0x2422066c77302aa)) (q (w 0x17d42df815b00de 0xcc41748237061e 0x7c415587730e26 0x1d7c24881150422) (w 0x4bc0ec886281e7 0x55407987010cea 0x3ce3af84910422 0x45448c806f0939))))) (q (q (q (q (w 0x16f400382a305d2 0x5540ab821505c2 0x7c669a82ab0ebe 0x3ca118c47b0f81) (w 0x7c4380867512da 0x1d7c0aa82811a6a 0x8fc0328ce881e7 0xa92032c20f0662)) (q (w 0x7c60aa829b0926 0x127c2d289670945 0x17d418882571212 0x17042df87b3112e) (w 0x454431815900aa 0x109417483db04ee 0xa940f88be3017a 0x1563b981550536))) (q (q (w 0xa2c06383ff0f45 0xb841ed82e9022a 0xb0c38986c5040e 0x15415580f3058a) (w 0x1e443b98155059e 0x59c58881d480ab 0x55415382a50266 0x842099c3ff0742)) (q (w 0x4c409781671916 0x3cc5f88b1100ca 0xb3c1ff83a10266 0x15602a870102aa) (w 0x1b1423d81950f81 0x1c043b9849101c6 0x8c2032c055019a 0x19409486e5031e)))) (q (q (q (w 0x1dcc02a80cd0e02 0x76c1328d3280ab 0xa412f8d3280cb 0x14a2066c80f003e) (w 0x33410d81f703fe 0x7c00e8bd904f2 0x7623c8029000a 0x95412982630459)) (q (w 0x82200ec01d03b2 0x30b41308023042a 0x940118228803f 0x924154402383be) (w 0x7423c80d90046 0x12840d3402383be 0x8c00e81df054e 0x1282012ccf30047))) (q (q (w 0x9459d881b038e 0xc00e802303b2 0x44227825a8007 0x40c24284890696) (w 0x17942d9884d020a 0x2aac14a89870086 0x7aa008c0c502fa 0x65427088b90676)) (q (w 0x1204468819300f6 0x92c0a9401d81fa 0xd3423e800b03d2 0x20cc0d6400f801e) (w 0x206c14880468047 0x9c070800b04a6 0x8c007807f03ba 0x145428b86990d2e))))))))) (q (q (q (q (q (q (q (q (w 0x123c0c581811a92 0x372007c481003a 0x11a012c181001a 0x7a40cf8b130012) (w 0x8c59d847d0016 0x1384012818b0302 0x123c00781971172 0x16ea004c01d0902)) (q (w 0x514089400b80f2 0x18c682400f858e 0x33d40b780891416 0x12040c0800b195a) (w 0x9c45e384f08047 0x6f410b824e804b 0x134c06f81d70016 0x5bc012803103a2))) (q (q (w 0x9941938cad19ea 0x3512005c4810302 0x11642048d030cd2 0x190c269838d01a6) (w 0x3c17a800b03a2 0x32b401883a50172 0x5bc67a818104c6 0x145c681400b8902)) (q (w 0xdbc0058d18801f 0x32b401883a500ee 0x5bc67a818104c6 0xb6c68c400b8902) (w 0x814011400b8016 0x2db2011c4810302 0x44c1a18b1909de 0x98c26e852506c2)))) (q (q (q (w 0x228428b876a804b 0x3ac68180251292 0x1405b80df040a 0xc41d2800b0046) (w 0x98c0c08cf5195a 0x3aa002c48102de 0x2e06d80b7017e 0xd3410b81cf0365)) (q (w 0x8e131891b04a6 0x22a2012c47d1695 0x49c4db4027901e 0x115457f4031843e) (w 0x9445388a9004e 0xbac04e402588fa 0x11e423e81d3099e 0x136c05940438aee))) (q (q (w 0x10c679880f013a 0x49c54840438aee 0x5dc6744063843e 0x10c0318cf3038e) (w 0x10e23c847d03a6 0x20e4296857d1a11 0x80c68582f111aa 0x30ec20f8b3b1172)) (q (w 0x33cc0e3817719d2 0x115412e40638556 0x142c11c40778c8e 0x4d469a8aef190e) (w 0x18d4339857900ee 0xe6c27d8545090e 0x18c4b18b5f0062 0x11f40e980250086))))) (q (q (q (q (w 0x71c1df403188f2 0x241c679404388aa 0x145c6774063826a 0x2cb403bc86919d2) (w 0x2cc26d806308aa 0xc423c847d03a6 0xfd4603886880c7 0xc4031880f06ce)) (q (w 0xc6016802508f2 0x18e117823705c9 0x203c00b84551819 0x11e401885f1157e) (w 0x1e622a80b28063 0x11e42f8880f157e 0x11e42f8880f0056 0x209c1cd8a028057))) (q (q (w 0x13fc679409d92e2 0x1bc129827303b6 0x331c15f8071013a 0x2763b0878f0d62) (w 0x2e6139823504a1 0x45c3c88c070165 0x209c2e2881705e2 0x3a433c80b900de)) (q (w 0x74c3c08761013a 0x94018802b005a 0x25da04ec47d08f2 0x2e667983f503b6) (w 0x27405c86790355 0x11e401282cf005a 0x5dc03b8140817f 0x31628b81c70f56)))) (q (q (q (w 0x24cc066c45502d9 0x2fc06283bb084e 0xb3c0e9809d0172 0x94018802b005a) (w 0x109a04ec47d08f2 0x145c40787ab019a 0x27409183fb0f5a 0x11f4012802d059e)) (q (w 0x104422e823c813b 0x219c46a824d0826 0x2da42a382f1122a 0x1cdc3b282b30106) (w 0x1eb43d387150f62 0xb3c0918c01023e 0x247441b842a8107 0xbc464887b28173))) (q (q (w 0x1cdc3b280b905d2 0x1e205fc7ad0f62 0x3162708079901e 0xfd44bb81d10165) (w 0x9340a840cd88f2 0x17144268073073a 0x1ce22887290fa2 0x17bc2ed8c0905b1)) (q (w 0x324403940d38bca 0x261c17480cd01a6 0x9bc06282b30172 0x50428b8201059e) (w 0xb404e8083017e 0x11f40e980250062 0x10fa039c02b08f2 0x2fe3a0880f08aa)))))) (q (q (q (q (q (w 0x2fc03980790211 0x27428a85170402 0x74c018802b005a 0x2b9a039c47d08f2) (w 0x9440e48203014e 0x17140ad806f04a6 0x1e3c4d7876101a6 0x20c039873304de)) (q (w 0x11f40e9802d013a 0xac018802508f2 0x74410380b280e7 0x2424129825119e6) (w 0x942e2815b00de 0x432037c0730e96 0x1d82041c665042a 0x27610389af05f2))) (q (q (w 0x10e041804319e5 0x1bc2fd809d0165 0x1cc3a580430062 0xa3c23c847d03a6) (w 0x89457e80b280df 0x10c3c081190da6 0x20e23c847d03a6 0x81c109816301d9)) (q (w 0x2cea04ec42703b6 0x29e67981c71876 0x20c0378733013a 0x11e423e81d30086) (w 0x1be039874b004a 0x50408a880f1469 0x10543d94083855a 0x20c39b86d70eca)))) (q (q (q (w 0xab40fc8acd1192 0x10c5da89090042 0x841fa80b28043 0xac0188025013a) (w 0x11f40e9806f0086 0x11f40e980a708f2 0x1e4697402188f2 0xb403980211a16)) (q (w 0x9611d88428043 0xb63b281230e91 0x8423e84790079 0x14407815e8063) (w 0xc468185151a9e 0xac010847908fa 0x8667686fe800b 0xae5f4817f0d31))) (q (q (w 0xc61cd884d0ba5 0x15142f389850151 0xf6242898b0c7a 0x7b40a884b90395) (w 0x2a8c2b3834b0026 0x18cc3308105014a 0x187c30b85b50bce 0xad4065806112ca)) (q (w 0x99c134821a8027 0x942944043800a 0x26d2012c0290a42 0x1409a8cf316ba) (w 0x8d414f406f805e 0x53c02f846e80e7 0x4b4230405f844e 0x168431782bb14ae))))) (q (q (q (q (w 0x17d4120823315a2 0x1fc431285bf06ea 0x57a03cc0c70162 0x2dfc23180170c8e) (w 0x17428b851503de 0x2ca00bc00516ee 0x1413088bb023a 0x1e3c06a8d1c80bb)) (q (w 0x35467040838212 0x1ac428b85150d7a 0x1740028083081e 0xfac30a8af28107) (w 0x2760918d2f1a16 0x31c04e819107a9 0x874059409d8766 0x1d2c3b0807907d6))) (q (q (w 0xecc04e87850e1a 0x1eaa03cc0290902 0xfac28b8af30c2a 0xa403c87810f5a) (w 0x22cc01389ba80f3 0x131403740a788f6 0x2cc058c80f0153 0x1004053807903ea)) (q (w 0x10142068083002e 0x133c685407980ba 0x225c47940a78246 0xf5414285c1072a) (w 0x1cc463483b3014e 0x12ec02640a78a2e 0xecc1378789050a 0x1e043a58733099e)))) (q (q (q (w 0x131427180a707f6 0x27407b404d88f6 0xa402680250a2e 0x229c1f5825c804b) (w 0x534164404d804e 0x940fe84cf0aea 0x1e4014847b009a 0x100400b808300ba)) (q (w 0x145c16a86bc804b 0xa404180250d62 0x1d40e24025802e 0x347401081710dc6) (w 0x22e2010c40f0072 0x84026817b024a 0x141c6847b005e 0xa4012816f092e))) (q (q (w 0x1afa010c0170802 0x145c28a86bd01aa 0x8601080258d62 0xe608484cd1a39) (w 0x13661684cd1175 0xa4c679880f0435 0xa420780390082 0x1afa020c005009a)) (q (w 0x145c28a86bd099a 0x8400b80410d62 0x8623d835c802f 0x1061ea811506fd) (w 0x2c4a03cc00508fd 0x7c10a824308e2 0xfc61688bb03b6 0x3468e401f800a))))))) (q (q (q (q (q (q (w 0x27bc1358c168107 0x112c02486e3108a 0x186c67b80b5022a 0x31c2e383d50ca6) (w 0xd6437f861f0c32 0x143df87b10106 0x24a04ec017003e 0x29e2fe85c70b6a)) (q (w 0x2d603b8ac919d1 0x33cc68588b902ee 0x27403c800d038e 0x2cec0b18674817f) (w 0x71c67989d9077e 0x2fe05f8079001a 0xfbc09080a70c3d 0xecc063804f057e))) (q (q (w 0x1e940d886f50ece 0x27405f87190f6a 0x4200fc017003e 0x1d74422826b1296) (w 0x1244d487f1022a 0xaf430d85c70dc6 0xd6437f80cb0c3e 0x1f3439287450106)) (q (w 0x7c00a80170f62 0xb40274011800a 0x145c100402d8eca 0x5dc15a80710093) (w 0x340e38cf3158a 0x7c00b801100f2 0x171c04987668023 0x6e430f85f50b5e)))) (q (q (q (w 0xe4c15a827d0242 0x1efc39c804f0572 0x1ed43d281b10dea 0x5400b80110e32) (w 0x17ea008c005003e 0x13fc15887fd0062 0xd3c0dd8a5a803f 0x6c44684031865e)) (q (w 0x211a008c011003a 0x440e9404f879a 0x24e15f81e68107 0xf3c31e87f51181) (w 0x3743fe839b0ba6 0x27615f817709fe 0x3d467982cd01dd 0x27600b8005013a))) (q (q (w 0x1d2c3c888691591 0x2d605a8d0a814f 0x1eb405fc1491a69 0xfc04e80b5099a) (w 0x1402640c5800a 0x12440ec8ab0819b 0x55433a896d0422 0x33cc0a487ac81a7)) (q (w 0x27402a810101a6 0xafc06283a1019a 0x1401c8083015a 0x17c202ac011002e) (w 0x4404ecabf099a 0x65404e405580aa 0x1560088055015a 0x5da04ec0dd1015))))) (q (q (q (q (w 0x1f940848d1d01ba 0x5c3d8875d009e 0x31602a82870022 0x4e614832f0025) (w 0x1d4c68580cb01ba 0x33600280150e5a 0x7c399818902ed 0x7e00b8005002a)) (q (w 0xe9c3e880cb0025 0x7c3a380a7016a 0x5400b80cd009e 0xc419f4013800a) (w 0x1eac02380dd1852 0x1e0439b85170196 0x5400880170026 0x31402a8287000a))) (q (q (w 0x18cc1d789e68027 0x86a018c485007a 0x13c69a8ab70032 0x4c3d680f51a5e) (w 0x1540088017050e 0x1544a54013800a 0xa341a5803a8033 0x121442384a7126e)) (q (w 0x18cc3308103020a 0x259430f86170b6a 0x22e201dc0cb14b6 0xf601d832f013a) (w 0x1d9400280150196 0x5c3b880190e5e 0x138400980550022 0x211c04a40138026)))) (q (q (q (w 0x17ec3fd85b1109a 0x37403340198bf2 0x1cfa04acd1d009f 0x29e3998517009e) (w 0x5c00f80190c15 0x29c0658095050e 0x15400a80110026 0x13c3d54019800a)) (q (w 0x4400c87810a2e 0x2b3407340198026 0x114440581291a6a 0x32c018832f06ce) (w 0x33cc07a8ab70076 0x6404187ad0212 0x540088017050e 0x4e009800500aa))) (q (q (w 0x6600980550e5d 0x6406582b50079 0x5400880170ee2 0x1384009800500aa) (w 0x4e00987650026 0x29402381c902a5 0xcbc030861f0bce 0x540658abf013a)) (q (w 0x17c439c82b5000a 0x17c40278abe8033 0x5c00987bf0032 0x39a008c0550022) (w 0x665e3801385fe 0x460ce801d0021 0x7e002805d0099 0x171c3f880410eb9)))))) (q (q (q (q (q (w 0xd6437f861f018e 0xb437640318f62 0xafc056894a805b 0x2a9449c87b28077) (w 0x1d3a01ec61f0cd6 0xc3c1b182f11012 0x182c056402d805a 0xf42fe85c7005a)) (q (w 0x7c018802f0076 0x1400b801108f6 0x17f430586ea8083 0x24e4433866b05e2) (w 0x31c38086ed0b32 0x1401881750082 0x4400f847b005e 0x27341fd4041802e))) (q (q (w 0x24c1ea815d0c2e 0x22e40d78a030b36 0x11ec0148017158a 0x31c0d74047899a) (w 0x1042668d1d008e 0x106008801f08f6 0xb4305820b0dd9 0x17f42e382b50196)) (q (w 0x1401882b5007a 0x104065847b005e 0xb600b8011003e 0x185c105822307f5) (w 0x280c2cd83d502ba 0x11ec0148017035e 0x133468e88b90196 0x4400f8041005a)))) (q (q (q (w 0x860108010803f 0x21aa016c03b1011 0x1984197867d10da 0x24e440c86f90063) (w 0xb405e80ff018e 0x1141d9851700da 0x11ec0178017053a 0x840088005071a)) (q (w 0xa74016806c807b 0xe4c010838d005e 0x4423d8005007a 0x133416f80448043) (w 0x4423d801f0042 0x860028c2c803f 0x4243d6802d1a69 0xf606388a8805b))) (q (q (w 0x8423d802f005a 0xe4016c011003e 0x3941af8d2e8083 0x1407a8d3509c2) (w 0xbc00187ad1152 0xa5a022c47b00a2 0xdb409b8d2f022a 0x138450180c306be)) (q (w 0x5d43d68d35035e 0xbc014803b008a 0xb400b80210082 0xee00f801108f6) (w 0xec0d7817b09c1 0x4400f802d08f6 0x11ec00f8021007a 0x2f8c14340118022))))) (q (q (q (q (w 0x16542b2826b0556 0x186430b86530cc2 0x13341d98aa50a8e 0x1ad436185170d7a) (w 0x20640188564803f 0x151c35e8ad70556 0x1b0c00b83b30a2e 0x4436280050d66)) (q (w 0x133428b86bc8043 0x2f41c98021005b 0xbc36286b1003e 0x1acc00b86b500f2) (w 0x7e00886ad000a 0x1ac428b800d0d79 0x8401686b08043 0x444948011003e))) (q (q (w 0x4fa008c0110d62 0x12fc50a401f82f2 0x86002805f0966 0xb6002809902e5) (w 0x25c5488bdb171d 0xc600880050c2a 0x33a01dc15700f1 0xd410d803b08b6)) (q (w 0x4447f80b2807b 0x4401d80b10052 0x10601481cc8077 0x44002803b0079) (w 0x2d2c3238afe8077 0x3400888a9023a 0x19a43d5403d8076 0xb4411540458a2e)))) (q (q (q (w 0x12c29a82450002 0x183406080c90976 0x2a941f683d71136 0x1c343c087890766) (w 0x19cc1448345008a 0x17f430b88570cfa 0x121431e86330c6a 0x6c40bb807719d2)) (q (w 0x22ec67988b908f6 0x71c01d8017114e 0x1e8a000c005007a 0x37458881490042) (w 0x14c3ca802d02aa 0x1400a803f0f26 0x29f200ac011006a 0x18f42fe830f05d2))) (q (q (w 0x112c5c284850556 0x5c002814f0956 0x2d7a00bc7a50022 0x295c12b874f00e6) (w 0x174c31e85fd0626 0xc4523839b0556 0x5400880350c2a 0x11ec00b87b30f4a)) (q (w 0xb40028456802b 0x50c18f4017806a 0x291c2f880bf083a 0x5c06e84cf0c2a) (w 0x11ec02c802d002a 0x5600881af006a 0x5405982c90061 0x440d7847b006a)))))))) (q (q (q (q (q (q (w 0x61a00ac0010076 0x544538cf3006a 0x6000803b0022 0x7446882750be1) (w 0x29d401b40158002 0x4400a802908f6 0x5ec45c40118002 0x7455f847b114e)) (q (w 0x601280010022 0x57a006c00d00f1 0x2ffa008c0010272 0x2bca00ac00111ba) (w 0x2d3c23f80e317ee 0x4002800d038e 0x1e3c4d78070802f 0x11fc05781770092))) (q (q (w 0x340e38017000a 0x2bca00ec00d157e 0x45a782c501e2 0x27241eb4021838e) (w 0x5443483b30a02 0x71c0bb80490f02 0x2bc55f8005007e 0x71c5a7847f0042)) (q (w 0x7600e8005001a 0x11fc0fc80e30345 0x2d3c00e8001000a 0x3c200ec00d038e) (w 0x33ca010c0010582 0x143a00ec01d001a 0x2d3c579402584be 0x38c5fb800d038e)))) (q (q (q (w 0x22e40c188a70002 0xb600e800d19e6 0x3401680171311 0x3e007876a802f) (w 0x7ec04889c10029 0x1e04110817704ca 0x3c03d88b90092 0x7400681c70012)) (q (w 0x2afc0068cf3002e 0x23ec2de4009801a 0x3659d83bf02c6 0x692007c2650021) (w 0x99403a89c1038a 0x118c09f40118002 0x5e004880f002b 0x76002800317d5))) (q (q (w 0x34bc28d81c901b1 0xacc48a83790bbe 0x132c00e8ab701ae 0x1384084806f0a8e) (w 0x5c09a80a91a6a 0x240178029000a 0x84579402d80ba 0x33cc40781c7001a)) (q (w 0x2e40ba400d805a 0x23fc579402185e2 0x342c09180211a3a 0x22e4407800d03f2) (w 0xb40e38cf319d2 0x4f4004802f0052 0x203c2318bc6801b 0x72010c009003a))))) (q (q (q (q (w 0x760048021026a 0x1062010c00f0d2d 0x203c0108517001e 0x7467988b902fe) (w 0x76006800908f6 0x72430b89ed0991 0x132c2b185df0cc2 0x42403785470566)) (q (w 0x4d40548d3509c2 0x35c004802f002e 0xecc006801d0066 0x34a4623401780ba) (w 0x151c2f68d1d0b46 0xbc4466891d0a8a 0x22e40fc8d0b0246 0x5c0e38cf319d2))) (q (q (w 0x35c004802f0002 0x174006801d0066 0x145c00887aa802f 0x208409d87ad0f02) (w 0x2423d800d002e 0x9c00a88a8801b 0x2423d800d114e 0x3609c80008013)) (q (w 0x341068b0f0435 0x46004800503b6 0x4241b384e91455 0xfc2708ab71a5e) (w 0x1e40e18011000a 0xf0c068401584b2 0x245c07d8a1101b6 0x28340cd8abd030a)))) (q (q (q (w 0x540c5833b00f6 0x56004800100f2 0x5e131864916d9 0xd3405b807b11d9) (w 0x51c32e81bf01b6 0x70c00b819b0596 0x2400880150332 0x2b1200ac0790002)) (q (w 0x62c45c8d1d1456 0x324404588c90142 0xc1c006826309b2 0x4004880f15e6) (w 0x1400a8079007e 0x6a40ec81b4802f 0x19b407c828316aa 0x24006819b0cba))) (q (q (w 0x5400b8cf2803b 0x25da00bc015157e 0x42c08781f31502 0x1f40b581bd016e) (w 0x98c136808d00fe 0x14336821b001a 0x403c81990012 0x52c04f806a8043)) (q (w 0x5a403d81bd016e 0x8c184807f00fa 0x40cc880f15e6 0x28c1f183808047) (w 0xa0c2ae827f0156 0x8c24f801d0756 0x2400b81990042 0x5600a80790002)))))) (q (q (q (w 0x2840958a291a69 0x2c2a2818b1192 0x142c0a28b53136e 0x21410f816500f6) (w 0x245c29180af037e 0x19740a3861504be 0x426780110386 0x5401a80790336)) (q (w 0x1e40cd80cf0012 0x2e0048015006a 0x5ac088805b0215 0x309c5098c5502ca) (w 0x86c0a3820704be 0x2c00480050596 0x29ba008c0010022 0x98c4508c7d00fe))) (q (q (w 0x1e4002801105b6 0xd450e821a8023 0x1400580110012 0xf6c09781b68023) (w 0x141d08155160a 0x23aa00ac0090002 0x58451282550036 0x18c097816902ce)) (w 0x81c00a82cb03c2 0x2400080050436 0x1783ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,152),(1,15100993671),(2,215),(3,842273747042017394),(4,115),(5,1835194),(6,1499305),(7,12282331281),(8,1892576),(9,842268249349660826),(10,842273747042033802),(11,9150620991289845604508),(12,1022419931025875098),(15,9187519003928619745394),(18,126456388042925),(20,1843409),(21,579425759681460421805465935905),(23,2072801),(26,16711491698),(28,16643981426),(31,14362820694),(32,136904701649010),(33,11879456882),(43,8670811975194579648626),(50,8634116672371685777553),(51,129207784398962),(60,1835166),(64,1294366),(67,134155586969714),(71,1843230),(77,15705325740),(89,1409192),(93,4219206719538094792724512328786034),(103,1884333),(114,6899906534668695027826),(122,15705227433),(131,4462667441652123926058495919726737),(132,16644915320),(141,123709622419609),(159,127008693911720),(170,102816619585650),(186,1490998),(198,102816350888050),(210,1013430876128878737),(213,1925288),(222,92918531571846),(226,123709890822301),(230,136904701509746),(241,16712016045),(242,12550660235),(269,117659288273010),(274,851283145722757277),(291,68008571368433145332572305),(317,1035952722825101488),(321,1135043460707270770),(325,19647258430245742634549270),(329,136904701509800),(332,123707608416320),(363,15100772466),(377,623996741834566266351730892914),(431,309512515282083774287235506198),(464,1017931176080760946),(478,1139513520599122034),(481,124255217016946),(495,138555110105305),(507,1022419930287661190),(509,102265185222683),(524,86871082909729),(567,134155587002482),(591,15705358563),(614,15772475506),(624,1916992),(686,138555110105300),(740,1121512869407883437),(817,37783396497499936803749944),(912,1135035764461666505),(982,1917018),(1022,71334297747781722267123744),(1032,129205167005838),(1116,1884224),(1118,842259452384034894),(1175,1117022465396703432),(1239,136351656296505),(1273,96768433021074),(1285,7674638256168789745799),(1305,1121523865665069209),(1416,102816283992218),(1559,720663361889706119),(1602,1058448728380383377),(1631,828762948696744074),(1652,16913318012),(1657,1917158),(1669,15436562490),(1671,136355214311597),(1678,16644882552),(1687,15704997946),(1689,1053956674497675430),(1690,16913350780),(1708,15435776079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087674 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2424f80571021 0x6c033809a8037 0x5c0e0800903ca 0x5e005801100f2) (w 0x1e40f280150049 0x5c01a821b040e 0x440058009000a 0x6341de8282802b)) (q (w 0x14009821a802f 0x30bc00040138012 0x7400b81bc803b 0x79400980350036) (w 0x5403c81990252 0x2c00080090022 0x3e687800e8017 0x3d4699825f027d))) (q (q (w 0x2c2668029000a 0x2a008c1db0012 0xacc1af4013811e 0x1eb427081091a6a) (w 0x5d400980d71a5e 0x1401f802f0022 0x734004800b099a 0x5600580090052)) (q (w 0x54679800d0355 0xd7c6ac83fa801b 0x33a417882b30516 0x35c45c8d0b1a3a) (w 0xbc00681750026 0x1401f800b08f6 0x54067400d802a 0x3401a80050436)))) (q (q (q (w 0xb04179400d8012 0xfdc58880e5003e 0x1400183a102aa 0x2c266802f0002) (w 0xb0465f40138012 0x1c24f821901ca 0x1400183a102aa 0xe00580090002)) (q (w 0x9413d82630435 0x2c0148009000a 0xe0098002800f 0x46c3fe850d0435) (w 0x71415984970802 0x1c8402080f50212 0xa640178029099a 0xc0ba80010342))) (q (q (w 0x24005800d05ae 0x1c0334013800a 0xb5c001801319e6 0x36006800b0012) (w 0x46c0148501125d 0x4e000800b0866 0x24232855d08dd 0x21a00ac00b005e)) (q (w 0x5600a849707be 0x33cc0bf800f0d2d 0x3428b80111172 0xa426680648023) (w 0x33ca00bc00b0012 0x4420c8017001e 0x3e005800d08f6 0xd451981e30165))))) (q (q (q (q (w 0x2c0048001001e 0x92c1e189f2801f 0x34cc0838089097a 0x69413280690a52) (w 0x7140158011892e 0x4266872109c2 0x5bc23d802f0052 0x2c00482d7001a)) (q (w 0x151433140178a2a 0x9ec26584fb08de 0x125c13285290a4e 0x4c17886970037) (w 0x342c674817f0566 0x145c00b88b919e6 0xbc006816f0052 0x2401c800f02ea))) (q (q (w 0x71400840178016 0xa400084cd0e42 0x24006816f005e 0x4c00d40118016) (w 0x1064178801119e6 0x1d843a58791135e 0x11ec0148039002e 0xbc16b800d02de)) (q (w 0x3e004800f0016 0xd414980cf0165 0x2c0148009001e 0x10c123821a801f) (w 0x2c0048001000a 0x46642800d02de 0xbc01480090029 0x4e006816f0016)))) (q (q (q (w 0x3d413282250175 0x400284cd0056 0x340b7847b0052 0x1c28a800b0012) (w 0x2ca003c0030026 0x1c01a8041004a 0xe00580090006 0x641328a0b1179)) (q (w 0xa4000800501ea 0x44005800d02de 0x11942e440058026 0xd424b80b30086) (w 0xc20c8005086a 0xa4000800f0532 0xb5c006816f08f6 0x11ec04080090016))) (w 0x16 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h87 h90 h95 h96 h97 h103 h109 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2087674 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1012 82),Z2223,Z3632⟩,⟨(R Z348 u103 103),(R Z1283 u90 90),Z2435,Z3896⟩,⟨Z581,Z1535,(R u120 Z2782 120),Z3980⟩,⟨Z786,(R u98 Z1937 98),Z3220,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1081 18),Z2255,Z3730⟩,⟨(R u65 Z437 65),Z1381,(R Z2538 u97 97),Z3918⟩,⟨Z633,(R u98 Z1735 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4008⟩,⟨Z816,(R Z2034 u56 56),Z3328,Z4122⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1121 82),Z2283,Z3773⟩,⟨Z516,Z1428,Z2636,Z3937⟩,⟨Z701,(R (R Z1795 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z4045⟩,⟨(R u82 Z906 82),(R (R Z2111 u97 97) u109 109),Z3462,Z4140⟩⟩,⟨⟨Z262,(R u87 Z1214 87),Z2355,Z3858⟩,⟨Z543,(R (R Z1495 u95 95) u125 125),Z2697,Z3958⟩,⟨(R u111 Z754 111),Z1850,(R (R Z3092 u59 59) u64 64),(R (R Z4067 u96 96) u103 103)⟩,⟨Z967,(R u98 Z2158 98),Z3574,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u87 Z1052 87),Z2229,Z3641⟩,⟨Z403,(R u18 Z1303 18),(R (R Z2460 u47 47) u64 64),Z3902⟩,⟨Z611,(R (R Z1548 u90 90) u96 96),(R u120 Z2793 120),(R Z3988 u96 96)⟩,⟨Z790,(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),(R Z4108 u103 103)⟩⟩,⟨⟨Z139,(R u18 Z1088 18),Z2259,Z3739⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z647,(R u98 Z1740 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4015⟩,⟨(R u18 (R u1 Z833 1) 18),(R u120 Z2056 120),Z3341,(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),(R u87 Z1161 87),(R (R Z2302 u47 47) u61 61),Z3813⟩,⟨Z521,(R (R Z1441 u90 90) u96 96),(R (R Z2646 u119 119) u123 123),Z3941⟩,⟨Z717,(R u34 Z1811 34),Z2968,(R Z4050 u96 96)⟩,⟨Z917,(R u34 Z2119 34),Z3488,Z4147⟩⟩,⟨⟨Z288,(R u120 Z1227 120),Z2370,Z3863⟩,⟨Z548,Z1500,(R u55 Z2704 55),Z3964⟩,⟨(R u111 Z765 111),Z1866,Z3111,(R Z4072 u96 96)⟩,⟨(R u18 Z982 18),Z2166,Z3589,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1059,Z2235,Z3690⟩,⟨(R u1 Z408 1),(R Z1362 u31 31),(R u111 Z2466 111),(R Z3908 u109 109)⟩,⟨Z616,(R (R Z1630 u31 31) u64 64),Z2804,Z3995⟩,⟨Z794,(R u55 Z1964 55),(R Z3229 u128 128),(R Z4113 u103 103)⟩⟩,⟨⟨Z184,(R u82 Z1107 82),Z2266,Z3756⟩,⟨Z455,Z1400,(R u98 (R u82 Z2586 82) 98),(R Z3928 u103 103)⟩,⟨Z658,Z1751,(R (R Z2934 u59 59) u61 61),Z4036⟩,⟨(R u82 (R u65 Z859 65) 82),Z2070,Z3434,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R u87 Z1179 87) u95 95) u119 119),Z2332,Z3833⟩,⟨Z528,Z1453,(R u120 Z2679 120),(R Z3946 u96 96)⟩,⟨Z721,(R u98 Z1827 98),Z2997,Z4056⟩,⟨(R u87 Z950 87),(R u34 Z2132 34),Z3496,Z4151⟩⟩,⟨⟨Z309,Z1256,(R Z2376 u109 109),Z3873⟩,⟨Z557,Z1504,(R (R Z2747 u119 119) u125 125),Z3970⟩,⟨Z778,Z1905,(R (R Z3119 u123 123) u128 128),(R Z4077 u96 96)⟩,⟨(R u82 Z998 82),(R (R Z2195 u47 47) u59 59),Z3596,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1069,Z2250,Z3718⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),Z2488,Z3913⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),(R u120 Z2897 120),Z3999⟩,⟨Z804,(R u55 Z1977 55),Z3323,Z4117⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1114 82),Z2270,Z3762⟩,⟨Z498,Z1407,(R u55 Z2601 55),Z3932⟩,⟨(R Z670 u109 109),Z1780,Z2947,Z4041⟩,⟨(R u18 Z890 18),Z2086,Z3452,Z4135⟩⟩,⟨⟨(R u65 Z233 65),Z1196,Z2339,Z3841⟩,⟨Z532,(R (R Z1473 u31 31) u61 61),(R u120 Z2690 120),Z3952⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1838 98),(R Z3015 u90 90),Z4060⟩,⟨(R u87 Z960 87),(R u98 Z2148 98),Z3525,Z4156⟩⟩,⟨⟨(R u87 Z332 87),Z1274,(R u127 (R u111 Z2414 111) 127),Z3878⟩,⟨Z563,Z1514,(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨Z782,(R u34 Z1922 34),(R (R Z3198 u61 61) u64 64),Z4085⟩,⟨(R u82 Z1008 82),(R u111 Z2201 111),Z3616,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1023,Z2224,Z3633⟩,⟨Z363,(R Z1285 u90 90),(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨Z588,Z1536,(R u120 Z2783 120),Z3983⟩,⟨Z787,(R u98 Z1942 98),Z3221,(R Z4105 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1082 18),Z2256,Z3733⟩,⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),(R Z2539 u97 97),Z3919⟩,⟨Z634,(R u98 Z1736 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4012⟩,⟨Z818,(R u120 Z2051 120),Z3333,Z4123⟩⟩,⟨⟨(R u1 Z205 1),Z1126,(R (R Z2297 u47 47) u61 61),Z3774⟩,⟨Z517,Z1429,(R (R Z2641 u119 119) u123 123),Z3938⟩,⟨Z703,(R (R Z1798 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z4047⟩,⟨(R u82 Z909 82),(R (R Z2112 u97 97) u109 109),Z3463,Z4142⟩⟩,⟨⟨Z275,(R u120 (R u87 Z1215 87) 120),Z2367,Z3859⟩,⟨Z544,(R (R Z1496 u95 95) u125 125),Z2700,Z3959⟩,⟨(R u111 Z757 111),Z1852,(R (R Z3093 u59 59) u64 64),(R Z4068 u96 96)⟩,⟨Z970,(R u98 Z2160 98),Z3575,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u87 Z1053 87),Z2230,Z3651⟩,⟨Z404,(R u18 Z1305 18),(R u111 Z2462 111),(R Z3903 u96 96)⟩,⟨Z612,(R (R Z1552 u90 90) u96 96),(R u120 Z2794 120),Z3991⟩,⟨Z791,(R u98 Z1949 98),(R (R Z3225 u125 125) u128 128),(R Z4109 u103 103)⟩⟩,⟨⟨Z172,(R u18 Z1089 18),Z2261,Z3741⟩,⟨(R u65 Z449 65),Z1394,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z650,(R u98 Z1742 98),Z2912,Z4016⟩,⟨(R u18 (R u1 Z836 1) 18),(R u120 Z2057 120),Z3385,(R Z4127 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),(R u87 Z1167 87),Z2329,Z3816⟩,⟨Z522,(R (R Z1442 u90 90) u96 96),Z2647,Z3942⟩,⟨Z718,(R u34 Z1812 34),Z2990,(R Z4053 u103 103)⟩,⟨(R Z940 u23 23),(R u34 Z2122 34),Z3491,Z4148⟩⟩,⟨⟨(R Z296 u66 66),Z1235,Z2371,Z3864⟩,⟨Z550,Z1501,(R u55 Z2712 55),Z3965⟩,⟨(R u111 Z768 111),Z1867,Z3112,(R Z4073 u96 96)⟩,⟨(R u18 Z985 18),Z2170,Z3591,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u87 Z1063 87),Z2240,Z3697⟩,⟨(R u1 Z411 1),(R (R Z1363 u31 31) u59 59),(R u111 Z2470 111),Z3909⟩,⟨Z617,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2817 55) 63),Z3996⟩,⟨Z795,(R u55 Z1968 55),Z3317,(R Z4114 u109 109)⟩⟩,⟨⟨Z185,(R u82 Z1108 82),Z2267,Z3758⟩,⟨Z459,Z1401,(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨(R Z666 u109 109),Z1763,(R (R Z2935 u59 59) u61 61),(R Z4038 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,Z3437,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R u87 Z1180 87) u95 95) u119 119),Z2333,Z3835⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),(R u120 Z2680 120),(R Z3949 u103 103)⟩,⟨Z722,(R u98 Z1828 98),Z3003,Z4057⟩,⟨Z951,(R u34 Z2135 34),Z3498,Z4152⟩⟩,⟨⟨Z315,Z1259,(R Z2377 u109 109),Z3874⟩,⟨Z558,Z1510,(R (R Z2748 u119 119) u125 125),(R Z3971 u109 109)⟩,⟨Z779,(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),(R Z4078 u96 96)⟩,⟨(R u82 Z999 82),(R (R Z2196 u47 47) u59 59),Z3613,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1074,Z2252,Z3719⟩,⟨(R u1 Z423 1),Z1369,Z2511,Z3915⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R u120 Z2898 120),Z4000⟩,⟨Z805,Z2011,Z3324,Z4118⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1115 82),Z2271,Z3763⟩,⟨(R (R Z510 u66 66) u90 90),Z1411,(R u55 Z2606 55),Z3933⟩,⟨Z671,Z1792,Z2948,Z4042⟩,⟨(R u18 (R Z900 u2 2) 18),Z2088,Z3456,Z4136⟩⟩,⟨⟨(R u65 Z237 65),Z1199,Z2341,Z3848⟩,⟨Z539,Z1478,(R u120 Z2691 120),Z3954⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1839 98),(R Z3016 u90 90),Z4062⟩,⟨(R u87 Z961 87),(R u98 Z2151 98),Z3553,Z4157⟩⟩,⟨⟨(R u87 Z334 87),Z1277,(R u127 (R u111 Z2418 111) 127),Z3879⟩,⟨Z564,Z1515,Z2753,Z3976⟩,⟨Z783,(R u34 Z1924 34),(R (R Z3199 u61 61) u64 64),Z4091⟩,⟨(R u82 Z1009 82),(R u111 Z2207 111),Z3618,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1046 u23 23),Z2227,Z3635⟩,⟨Z386,(R Z1286 u90 90),(R (R Z2458 u47 47) u64 64),Z3899⟩,⟨Z590,Z1546,Z2787,Z3984⟩,⟨Z788,(R u98 Z1943 98),Z3222,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1083 18),Z2257,Z3735⟩,⟨(R u65 Z443 65),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3920⟩,⟨Z645,(R u98 Z1737 98),(R u120 (R Z2908 u119 119) 120),Z4013⟩,⟨Z821,(R u120 Z2053 120),Z3337,(R Z4124 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),(R u87 Z1156 87),(R (R Z2299 u47 47) u61 61),Z3799⟩,⟨Z518,Z1430,(R (R Z2642 u119 119) u123 123),Z3939⟩,⟨Z704,Z1799,Z2965,Z4048⟩,⟨(R u82 Z912 82),(R (R Z2116 u97 97) u109 109),Z3465,Z4143⟩⟩,⟨⟨Z281,(R u120 (R u87 Z1218 87) 120),Z2368,Z3860⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),(R u55 Z2701 55),Z3960⟩,⟨(R u111 Z759 111),Z1854,(R (R Z3094 u59 59) u64 64),(R (R Z4069 u96 96) u109 109)⟩,⟨(R u18 Z971 18),(R u98 Z2161 98),Z3578,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1057,Z2232,Z3661⟩,⟨Z405,(R u18 Z1308 18),(R u111 Z2463 111),(R Z3906 u103 103)⟩,⟨Z613,(R (R Z1628 u31 31) u64 64),(R u120 Z2795 120),(R Z3993 u103 103)⟩,⟨Z792,(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),(R Z4111 u103 103)⟩⟩,⟨⟨Z175,(R u18 Z1095 18),Z2262,Z3742⟩,⟨(R u65 Z450 65),Z1395,(R u98 (R u82 Z2577 82) 98),(R Z3925 u96 96)⟩,⟨Z652,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z4034⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2059 u103 103),Z3417,(R Z4128 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R u87 Z1177 87) u95 95) u119 119),Z2330,Z3817⟩,⟨Z524,(R (R Z1446 u90 90) u96 96),(R Z2670 u56 56),Z3944⟩,⟨Z719,(R u34 Z1813 34),Z2992,Z4054⟩,⟨(R u87 Z948 87),(R u34 Z2128 34),Z3493,Z4149⟩⟩,⟨⟨(R Z298 u66 66),Z1247,Z2374,Z3866⟩,⟨Z554,Z1502,(R u55 Z2716 55),(R Z3966 u96 96)⟩,⟨(R Z771 u95 95),Z1875,Z3113,(R Z4074 u96 96)⟩,⟨(R u18 Z986 18),(R (R Z2191 u47 47) u59 59),Z3593,(R u18 Z986 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u87 Z1064 87),Z2242,Z3706⟩,⟨(R u1 Z414 1),(R (R Z1364 u31 31) u59 59),Z2476,Z3911⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2820 55) 63),(R Z3997 u109 109)⟩,⟨Z796,(R u55 Z1970 55),Z3318,Z4115⟩⟩,⟨⟨Z186,(R u82 Z1109 82),Z2268,Z3759⟩,⟨(R Z483 u2 2),Z1404,Z2594,(R Z3930 u109 109)⟩,⟨(R Z667 u109 109),Z1764,(R (R Z2938 u59 59) u61 61),Z4039⟩,⟨(R u82 (R u65 Z864 65) 82),Z2077,Z3439,Z4133⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2335,Z3837⟩,⟨Z530,(R (R Z1470 u31 31) u61 61),Z2681,Z3950⟩,⟨Z723,(R u98 Z1836 98),Z3012,Z4058⟩,⟨Z952,(R u34 Z2137 34),Z3505,Z4153⟩⟩,⟨⟨(R Z323 u23 23),Z1260,(R Z2378 u109 109),Z3875⟩,⟨Z560,Z1512,(R (R Z2750 u119 119) u125 125),Z3972⟩,⟨Z780,(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),(R Z4079 u103 103)⟩,⟨(R u82 Z1000 82),(R u111 Z2197 111),Z3614,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1076,Z2253,Z3722⟩,⟨(R u1 Z426 1),Z1370,Z2525,Z3916⟩,⟨Z630,(R u34 Z1719 34),(R u120 Z2901 120),Z4006⟩,⟨Z808,Z2016,Z3325,Z4119⟩⟩,⟨⟨Z194,(R u82 Z1119 82),Z2272,Z3764⟩,⟨Z512,Z1412,Z2624,Z3934⟩,⟨Z694,(R (R Z1793 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z4043⟩,⟨(R u82 Z901 82),Z2093,Z3458,Z4138⟩⟩,⟨⟨(R u65 Z238 65),(R u87 Z1211 87),Z2343,Z3849⟩,⟨Z541,Z1479,(R u120 Z2692 120),Z3955⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1840 98),(R Z3017 u90 90),Z4063⟩,⟨(R u87 Z962 87),(R u98 Z2154 98),Z3559,Z4159⟩⟩,⟨⟨(R u87 Z340 87),Z1280,(R u127 (R u111 Z2427 111) 127),Z3881⟩,⟨Z565,Z1516,(R Z2776 u56 56),Z3978⟩,⟨Z784,(R u98 Z1932 98),(R (R Z3200 u61 61) u64 64),Z4093⟩,⟨(R u82 Z1010 82),(R u111 Z2209 111),Z3619,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u87 Z1051 87),Z2228,Z3639⟩,⟨Z400,(R u18 Z1302 18),(R (R Z2459 u47 47) u64 64),Z3901⟩,⟨Z606,(R (R Z1547 u90 90) u96 96),Z2788,Z3986⟩,⟨Z789,(R u98 Z1944 98),Z3223,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z2258,Z3737⟩,⟨(R u65 Z446 65),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3921⟩,⟨Z646,(R u98 Z1739 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4014⟩,⟨Z830,(R u120 Z2054 120),Z3339,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),(R u87 Z1158 87),(R (R Z2300 u47 47) u61 61),Z3800⟩,⟨Z519,Z1440,(R (R Z2645 u119 119) u123 123),Z3940⟩,⟨Z713,(R u34 Z1810 34),Z2966,Z4049⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2117,Z3467,Z4144⟩⟩,⟨⟨Z287,(R u120 Z1224 120),Z2369,Z3861⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),(R u55 Z2703 55),Z3962⟩,⟨(R u111 Z763 111),Z1860,(R (R Z3096 u59 59) u64 64),(R Z4070 u96 96)⟩,⟨(R u18 Z981 18),(R u98 Z2163 98),Z3579,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1058,Z2233,Z3670⟩,⟨Z406,Z1341,(R u111 Z2465 111),Z3907⟩,⟨Z614,(R (R Z1629 u31 31) u64 64),Z2799,(R Z3994 u103 103)⟩,⟨Z793,(R u55 Z1961 55),(R (R Z3227 u125 125) u128 128),(R Z4112 u103 103)⟩⟩,⟨⟨Z176,(R u82 Z1103 82),Z2265,Z3745⟩,⟨(R u65 Z452 65),Z1399,(R u98 (R u82 Z2583 82) 98),Z3926⟩,⟨Z656,Z1746,(R (R Z2933 u59 59) u61 61),(R Z4035 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3432,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R (R u87 Z1178 87) u119 119),Z2331,Z3823⟩,⟨Z525,Z1447,(R u120 Z2678 120),Z3945⟩,⟨Z720,(R u98 Z1826 98),Z2994,(R Z4055 u109 109)⟩,⟨(R u87 Z949 87),(R u34 Z2131 34),Z3495,Z4150⟩⟩,⟨⟨Z300,Z1248,Z2375,Z3868⟩,⟨Z555,Z1503,Z2733,(R Z3969 u103 103)⟩,⟨Z777,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z3118 u123 123) u128 128),(R Z4076 u96 96)⟩,⟨(R u82 Z997 82),(R (R Z2193 u47 47) u59 59),Z3595,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u87 Z1065 87),Z2247,Z3716⟩,⟨(R u1 Z415 1),(R (R Z1366 u31 31) u59 59),(R Z2487 u128 128),Z3912⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2823 55) 63),(R Z3998 u109 109)⟩,⟨Z797,(R u55 Z1974 55),Z3321,Z4116⟩⟩,⟨⟨Z187,(R u82 Z1113 82),Z2269,Z3760⟩,⟨Z486,Z1406,(R u55 Z2595 55),Z3931⟩,⟨(R Z668 u109 109),Z1769,Z2946,(R Z4040 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2083,Z3451,Z4134⟩⟩,⟨⟨(R u65 Z232 65),Z1182,Z2337,Z3840⟩,⟨Z531,(R (R Z1471 u31 31) u61 61),Z2682,(R Z3951 u109 109)⟩,⟨Z724,(R u98 Z1837 98),(R Z3013 u90 90),Z4059⟩,⟨Z953,(R u98 Z2145 98),Z3524,Z4155⟩⟩,⟨⟨(R u87 Z329 87),Z1273,(R Z2379 u109 109),Z3876⟩,⟨Z561,Z1513,(R Z2751 u125 125),Z3974⟩,⟨Z781,(R u34 Z1918 34),Z3177,Z4081⟩,⟨(R u82 Z1007 82),Z2200,Z3615,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1077 18),Z2254,Z3724⟩,⟨(R u65 Z434 65),Z1375,(R Z2537 u97 97),Z3917⟩,⟨Z632,(R u34 (R Z1729 u2 2) 34),(R u120 Z2904 120),Z4007⟩,⟨Z814,Z2020,Z3327,Z4121⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1120 82),Z2274,Z3771⟩,⟨Z513,Z1413,Z2630,Z3935⟩,⟨Z695,(R (R Z1794 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z4044⟩,⟨(R u82 Z902 82),Z2106,Z3460,Z4139⟩⟩,⟨⟨(R u65 Z239 65),(R u120 (R u87 Z1212 87) 120),Z2345,Z3854⟩,⟨Z542,Z1490,Z2693,Z3956⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1841 98),Z3071,Z4064⟩,⟨Z963,(R u98 Z2157 98),Z3572,Z4160⟩⟩,⟨⟨(R u87 Z343 87),(R Z1282 u90 90),(R u111 (R (R Z2430 u103 103) u109 109) 111),Z3895⟩,⟨Z571,Z1534,(R u120 Z2781 120),Z3979⟩,⟨Z785,(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64),(R Z4103 u103 103)⟩,⟨(R u82 Z1011 82),(R Z2220 u123 123),Z3620,(R u82 Z1011 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
