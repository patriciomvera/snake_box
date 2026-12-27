import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2512264 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685058197) (lf 14020102025498824900668) (lf 141838208024582)) (node (lf 810733705035423890) (lf 13423403142) (lf 3227973) (lf 810733705035423890)) (node (lf 87971601793174) (lf 14228807826) (lf 102264245534736) (lf 87971601793174)) (node (lf 1053944578930204810) (lf 16175145129) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 92919001391241) (lf 33539064487979) (lf 3187075) (lf 92919001391241)) (node (lf 86871553228934) (lf 58829979639883) (lf 3473755) (lf 86871553228934)) (node (lf 88521290514576) (lf 6376022039) (lf 131951865233436) (lf 88521290514576)) (node (lf 26941189349415) (lf 139104396091627) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 918828891648401546) (lf 8389107771) (lf 3408159) (lf 918828891648401546)) (node (lf 32437673615371) (lf 14832738507) (lf 3506539) (lf 32437673615371)) (node (lf 7046766631) (lf 121510733439179) (lf 131955220676686) (lf 7046766631)) (node (lf 7583703085) (lf 13577380161131920359472) (lf 7583703085) (lf 7583703085))) (node (node (lf 936845489248239752) (lf 3825606689) (lf 3359031) (lf 936845489248239752)) (node (lf 120409073901723) (lf 114912858316945) (lf 3449251) (lf 120409073901723)) (node (lf 32438747488267) (lf 995415378645057692) (lf 32438747488267) (lf 32438747488267)) (node (lf 434227) (lf 2007157) (lf 434227) (lf 434227)))) (node (node (node (lf 9799024774) (lf 3422871575) (lf 139104664395965) (lf 9799024774)) (node (lf 2080579607) (lf 7047094345) (lf 3440975) (lf 2080579607)) (node (lf 10671571094) (lf 7852433491) (lf 131951059927056) (lf 10671571094)) (node (lf 7315267629) (lf 1630362445917470762) (lf 7315267629) (lf 7315267629))) (node (node (lf 1138699) (lf 1414162721943142426) (lf 3326211) (lf 1138699)) (node (lf 6789122479188201341064) (lf 129206509478091) (lf 3408231) (lf 6789122479188201341064)) (node (lf 1417385) (lf 1540282755513466902) (lf 1294366) (lf 1417385)) (node (lf 96768768688294) (lf 139104127639725) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 3154370577) (lf 8389107741) (lf 3195173) (lf 3154370577)) (node (lf 85232590831888008332066826) (lf 15906611405) (lf 3342701) (lf 85232590831888008332066826)) (node (lf 11879653543) (lf 120960977617098) (lf 138553095848026) (lf 11879653543)) (node (lf 97318524526737) (lf 132506789224625) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 5570224147) (lf 1441222253529661472) (lf 3506487) (lf 5570224147)) (node (lf 1286173) (lf 132505178579089) (lf 3416479) (lf 1286173)) (node (lf 10994520702001000833034) (lf 6376087583) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 417811) (lf 16980549813) (lf 417811) (lf 417811)))) (node (node (node (lf 4764917767) (lf 170427658059798) (lf 139104597278908) (lf 4764917767)) (node (lf 2080563207) (lf 13490512009) (lf 3408215) (lf 2080563207)) (node (lf 2214846481) (lf 16443416787) (lf 1245208) (lf 2214846481)) (node (lf 15906218155) (lf 15839617226) (lf 15906218155) (lf 15906218155))) (node (node (lf 2885902347) (lf 103366643826842) (lf 3482023) (lf 2885902347)) (node (lf 7969822190145161576584) (lf 129206509461643) (lf 3211625) (lf 7969822190145161576584)) (node (lf 1368103) (lf 1549287205720621080) (lf 1425454) (lf 1368103)) (node (lf 11812593830) (lf 1135039063399416012) (lf 11812593830) (lf 11812593830))) (node (node (lf 5301854219) (lf 139100906021021) (lf 3326245) (lf 5301854219)) (node (lf 102815008792731) (lf 114363102478534) (lf 3482023) (lf 102815008792731)) (node (lf 11879653513) (lf 120410617757850) (lf 131957099724906) (lf 11879653513)) (node (lf 132503030849681) (lf 132506722107568) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 12013723795) (lf 1679561) (lf 3473723) (lf 12013723795)) (node (lf 8117414157133615939732) (lf 1728595) (lf 3441023) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 876643) (lf 129204361732267) (lf 129204361732267)) (node (lf 4094107701) (lf 1908953) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 13355901063) (lf 466969) (lf 8658067569) (lf 13355901063)) (node (lf 87421443301511) (lf 14564270217) (lf 3539287) (lf 87421443301511)) (node (lf 88521357631641) (lf 16443482325) (lf 102265050841116) (lf 88521357631641)) (node (lf 15906349229) (lf 1941613) (lf 15906349229) (lf 15906349229))) (node (node (lf 13624500363) (lf 1548349) (lf 3244315) (lf 13624500363)) (node (lf 50029859676187) (lf 1053962173263995018) (lf 3359083) (lf 50029859676187)) (node (lf 11275657350) (lf 12765570287955625001034) (lf 128655343566906) (lf 11275657350)) (node (lf 3288719401) (lf 1974385) (lf 3288719401) (lf 3288719401))) (node (node (lf 5301985287) (lf 1135011022429913260) (lf 3408175) (lf 5301985287)) (node (lf 102815008776339) (lf 1712209) (lf 3277173) (lf 102815008776339)) (node (lf 1400875) (lf 139103053766861) (lf 1400875) (lf 1400875)) (node (lf 1080961229026328744) (lf 203417436569682) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 14161436819) (lf 1630279) (lf 3375425) (lf 14161436819)) (node (lf 18144022454295) (lf 745555) (lf 83572547584016) (lf 18144022454295)) (node (lf 129204361715851) (lf 1908841) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443154611) (lf 134155989614776) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 14020102025498287898684) (lf 1138823)) (node (lf 954862087519248530) (lf 1646665) (lf 3293509) (lf 954862087519248530)) (node (lf 87971601793174) (lf 119860996235410) (lf 119856431841296) (lf 87971601793174)) (node (lf 3288703019) (lf 131957033337000) (lf 3288703019) (lf 3288703019))) (node (node (lf 110511187435657) (lf 1414163272303001642) (lf 3227907) (lf 110511187435657)) (node (lf 1253401) (lf 50033081278475) (lf 3490139) (lf 1253401)) (node (lf 88521290481808) (lf 5570617367) (lf 138548935098396) (lf 88521290481808)) (node (lf 3288719403) (lf 132507057873101) (lf 3288719403) (lf 3288719403))) (node (node (lf 918828892453707914) (lf 68723570860061) (lf 3440927) (lf 918828892453707914)) (node (lf 50029859659787) (lf 15906480331) (lf 3539307) (lf 50029859659787)) (node (lf 3825606697) (lf 121510733439131) (lf 138552290541646) (lf 3825606697)) (node (lf 3288670225) (lf 132507057856721) (lf 3288670225) (lf 3288670225))) (node (node (lf 936845490254913676) (lf 1441184869865881632) (lf 3408183) (lf 936845490254913676)) (node (lf 120409073868947) (lf 132505178595529) (lf 3187075) (lf 120409073868947)) (node (lf 58827831894059) (lf 1135028616360984732) (lf 58827831894059) (lf 58827831894059)) (node (lf 3557187603) (lf 8389566517) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 188423) (lf 170428060811302) (lf 139104127525053) (lf 188423)) (node (lf 204823) (lf 14027399367) (lf 3457359) (lf 204823)) (node (lf 1318945) (lf 7852499029) (lf 85772107743256) (lf 1318945)) (node (lf 11879686315) (lf 1630362445917274154) (lf 11879686315) (lf 11879686315))) (node (node (lf 221195) (lf 103916399648939) (lf 3350935) (lf 221195)) (node (lf 7969714099905612644488) (lf 129207314784459) (lf 3424615) (lf 7969714099905612644488)) (node (lf 1482921) (lf 1540282755513368598) (lf 128653464518686) (lf 1482921)) (node (lf 96768768688294) (lf 139104396091597) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 5301854225) (lf 103916399665309) (lf 3227941) (lf 5301854225)) (node (lf 85232590957988797898440714) (lf 15906480269) (lf 3285391) (lf 85232590957988797898440714)) (node (lf 12416524455) (lf 120960977617050) (lf 1917034) (lf 12416524455)) (node (lf 132503030849709) (lf 132506990739664) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10134659219) (lf 1441222253261226016) (lf 3522871) (lf 10134659219)) (node (lf 121508719763613) (lf 132505178546321) (lf 3359103) (lf 121508719763613)) (node (lf 10994736874783114616842) (lf 778319) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12081062034) (lf 2007273) (lf 12081062034) (lf 12081062034)))) (node (node (node (lf 11208302727) (lf 1515577) (lf 139104060407996) (lf 11208302727)) (node (lf 253975) (lf 14564335817) (lf 3424599) (lf 253975)) (node (lf 2214830105) (lf 14295916693) (lf 128653061865496) (lf 2214830105)) (node (lf 12685025453) (lf 15839617194) (lf 12685025453) (lf 12685025453))) (node (node (lf 13624254603) (lf 103366643761306) (lf 3514795) (lf 13624254603)) (node (lf 7969822190145161560200) (lf 129207314768011) (lf 3260777) (lf 7969822190145161560200)) (node (lf 385063) (lf 14564368537) (lf 131953073193006) (lf 385063)) (node (lf 11745444006) (lf 1080994218401956012) (lf 11745444006) (lf 11745444006))) (node (node (lf 5301985291) (lf 139100905971869) (lf 3162411) (lf 5301985291)) (node (lf 120407194837147) (lf 13960339658) (lf 3391859) (lf 120407194837147)) (node (lf 15637815465) (lf 1810525) (lf 138554169589866) (lf 15637815465)) (node (lf 132503030833297) (lf 1085497268139327664) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 14161207443) (lf 1745097) (lf 3506491) (lf 14161207443)) (node (lf 8117414157133615939724) (lf 6107603027) (lf 3473791) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 196819561496646) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852204085) (lf 1908921) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 13356032135) (lf 12416622745) (lf 1056893) (lf 13356032135)) (node (lf 86871620378770) (lf 8560262142083443769480) (lf 3178841) (lf 86871620378770)) (node (lf 88521357631633) (lf 14832803989) (lf 119857237147676) (lf 88521357631633)) (node (lf 15906218125) (lf 68727060930667) (lf 15906218125) (lf 15906218125))) (node (node (lf 909820593553113227) (lf 4094124085) (lf 3277083) (lf 909820593553113227)) (node (lf 50031738724379) (lf 7315497035) (lf 3391851) (lf 50031738724379)) (node (lf 1384489) (lf 12765570287955625000986) (lf 131953878499386) (lf 1384489)) (node (lf 3288719377) (lf 62129722695729) (lf 3288719377) (lf 3288719377))) (node (node (lf 5301985311) (lf 1135011022027194524) (lf 3440943) (lf 5301985311)) (node (lf 120407194820755) (lf 62127843434573) (lf 3309941) (lf 120407194820755)) (node (lf 32438747504683) (lf 139103053766813) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080961228892078224) (lf 203417436569650) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 7748434236364146507923) (lf 647239) (lf 3522881) (lf 7748434236364146507923)) (node (lf 2214846491) (lf 6107586579) (lf 85771570872336) (lf 2214846491)) (node (lf 129205167022219) (lf 7584161833) (lf 129205167022219) (lf 129205167022219)) (node (lf 12685090997) (lf 2072701) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 3825623079) (lf 139104664527069) (lf 1204359)) (node (lf 1237015) (lf 7047028807) (lf 3359055) (lf 1237015)) (node (lf 10738720922) (lf 14631461010) (lf 1179664) (lf 10738720922)) (node (lf 4094009387) (lf 1925227) (lf 4094009387) (lf 4094009387))) (node (node (lf 900812294115631238) (lf 1414163272303001626) (lf 3260675) (lf 900812294115631238)) (node (lf 101715631349911) (lf 58829174300683) (lf 3318163) (lf 101715631349911)) (node (lf 88521156264080) (lf 6375923735) (lf 102265185058846) (lf 88521156264080)) (node (lf 3288719399) (lf 132507057873069) (lf 3288719399) (lf 3288719399))) (node (node (lf 918828892453732493) (lf 8389107765) (lf 3522847) (lf 918828892453732493)) (node (lf 50031738740763) (lf 14832771277) (lf 3178861) (lf 50031738740763)) (node (lf 7046832169) (lf 121510733373595) (lf 1785946) (lf 7046832169)) (node (lf 7583703081) (lf 132507057856689) (lf 7583703081) (lf 7583703081))) (node (node (lf 1812127763) (lf 1441222253529727024) (lf 3424567) (lf 1812127763)) (node (lf 120409073868939) (lf 114912858284177) (lf 3219847) (lf 120409073868939)) (node (lf 58827026554891) (lf 778331) (lf 58827026554891) (lf 58827026554891)) (node (lf 3959840787) (lf 1675407238955171892) (lf 3959840787) (lf 3959840787)))) (node (node (node (lf 319495) (lf 170428060811286) (lf 139104597410012) (lf 319495)) (node (lf 2080563219) (lf 14564270279) (lf 3490127) (lf 2080563219)) (node (lf 2214846493) (lf 14564368595) (lf 86871619387416) (lf 2214846493)) (node (lf 12684992683) (lf 1630361895557480490) (lf 12684992683) (lf 12684992683))) (node (node (lf 352267) (lf 103916399583387) (lf 3416479) (lf 352267)) (node (lf 7969822190145161576596) (lf 129207314800843) (lf 3457383) (lf 7969822190145161576596)) (node (lf 1482925) (lf 1540282755110715414) (lf 131951999451166) (lf 1482925)) (node (lf 96768768688294) (lf 139104396091565) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 5301985297) (lf 139100906021045) (lf 3260709) (lf 5301985297)) (node (lf 87421711769747) (lf 1695823) (lf 3375473) (lf 87421711769747)) (node (lf 15637749927) (lf 120960977551514) (lf 1966192) (lf 15637749927)) (node (lf 97318524493969) (lf 132506990739632) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 14161191059) (lf 11806492700915523780640) (lf 3359035) (lf 14161191059)) (node (lf 6936696433977169445004) (lf 941365585509941392) (lf 3383707) (lf 6936696433977169445004)) (node (lf 10994736881380184383498) (lf 778271) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1482805) (lf 2007257) (lf 1482805) (lf 1482805)))) (node (node (node (lf 13355786375) (lf 466997) (lf 1056863) (lf 13355786375)) (node (lf 188423) (lf 15638077641) (lf 3473751) (lf 188423)) (node (lf 2214830097) (lf 14832836821) (lf 138548666662936) (lf 2214830097)) (node (lf 15906250925) (lf 129758144315562) (lf 15906250925) (lf 15906250925))) (node (node (lf 11476885643) (lf 846779546229620890) (lf 3547567) (lf 11476885643)) (node (lf 1269787) (lf 981897982156300426) (lf 3309929) (lf 1269787)) (node (lf 319495) (lf 14564270233) (lf 119859250413626) (lf 319495)) (node (lf 1450033) (lf 1135037413930401964) (lf 1450033) (lf 1450033))) (node (node (lf 3154370567) (lf 139100905906333) (lf 3244331) (lf 3154370567)) (node (lf 120407060603027) (lf 13960339654) (lf 3424627) (lf 120407060603027)) (node (lf 15637881001) (lf 68725718605853) (lf 138554572243056) (lf 15637881001)) (node (lf 132503030800529) (lf 7852548147) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 12013756563) (lf 1745101) (lf 3522875) (lf 12013756563)) (node (lf 8117414155484147122316) (lf 696403) (lf 3506559) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 196819561496614) (lf 102816082649227) (lf 102816082649227)) (node (lf 12416622771) (lf 16443580633) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 84122371432583) (lf 12416524441) (lf 1056881) (lf 84122371432583)) (node (lf 83573018345606) (lf 1663051) (lf 3391835) (lf 83573018345606)) (node (lf 88521357598865) (lf 9003002018649834406036) (lf 1277980) (lf 88521357598865)) (node (lf 8707709976289488486540) (lf 68726792478765) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 4094124077) (lf 3293467) (lf 95118293082253)) (node (lf 32437673615379) (lf 6241787981) (lf 3441003) (lf 32437673615379)) (node (lf 3288670247) (lf 12765570287955624935450) (lf 138550948364346) (lf 3288670247)) (node (lf 7583703087) (lf 13577380161132188991536) (lf 7583703087) (lf 7583703087))) (node (node (lf 114910844690577) (lf 4094107697) (lf 3457327) (lf 114910844690577)) (node (lf 102815008776331) (lf 62127843434513) (lf 3342709) (lf 102815008776331)) (node (lf 58827026571307) (lf 139103053717661) (lf 58827026571307) (lf 58827026571307)) (node (lf 1466419) (lf 203417436438578) (lf 1466419) (lf 1466419))) (node (node (lf 86321931657363) (lf 581639) (lf 3547567) (lf 86321931657363)) (node (lf 2080595991) (lf 679955) (lf 86871082516496) (lf 2080595991)) (node (lf 837765199746654346) (lf 1621357445551554600) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12416622741) (lf 70926889558077) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 1204363) (lf 3825623063) (lf 139104664527037) (lf 1204363)) (node (lf 1677910035) (lf 5973352521) (lf 3408207) (lf 1677910035)) (node (lf 10738720918) (lf 1744981) (lf 128652524994576) (lf 10738720918)) (node (lf 7315234859) (lf 1630362445917470794) (lf 7315234859) (lf 7315234859))) (node (node (lf 900812294652502150) (lf 1414163272302936090) (lf 3293443) (lf 900812294652502150)) (node (lf 119307817394327) (lf 120410416455883) (lf 3514795) (lf 119307817394327)) (node (lf 160532187676712) (lf 1540282755513466950) (lf 113260301500446) (lf 160532187676712)) (node (lf 1360113478899417126) (lf 139104127639757) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 2080514059) (lf 8389107757) (lf 3178789) (lf 2080514059)) (node (lf 50031738707979) (lf 15906513101) (lf 3244397) (lf 50031738707979)) (node (lf 7046897705) (lf 120410684874907) (lf 131956025983066) (lf 7046897705)) (node (lf 7583703057) (lf 132507057660081) (lf 7583703057) (lf 7583703057))) (node (node (lf 3422740499) (lf 1441222253529727008) (lf 3473719) (lf 3422740499)) (node (lf 8043618171440365453450) (lf 132505178595473) (lf 3375485) (lf 8043618171440365453450)) (node (lf 58827831861259) (lf 6376087631) (lf 58827831861259) (lf 58827831861259)) (node (lf 483379) (lf 16980549845) (lf 483379) (lf 483379)))) (node (node (node (lf 581639) (lf 170428060712982) (lf 139104597409980) (lf 581639)) (node (lf 188435) (lf 15638012103) (lf 3359063) (lf 188435)) (node (lf 2214846489) (lf 14832804051) (lf 119856968712216) (lf 2214846489)) (node (lf 11611234445) (lf 130307900137643) (lf 11611234445) (lf 11611234445))) (node (node (lf 614411) (lf 103366643826858) (lf 3449251) (lf 614411)) (node (lf 7969822186296669536392) (lf 120410416439435) (lf 3506535) (lf 7969822186296669536392)) (node (lf 12081004712) (lf 1777753) (lf 138549069316126) (lf 12081004712)) (node (lf 11812593834) (lf 132507057627309) (lf 11812593834) (lf 11812593834))) (node (node (lf 3154370571) (lf 139100906021037) (lf 3309861) (lf 3154370571)) (node (lf 87421711769739) (lf 12322848423588720623686) (lf 3457393) (lf 87421711769739)) (node (lf 12416589993) (lf 990912328639266970) (lf 2064508) (lf 12416589993)) (node (lf 132503030849705) (lf 132506990543024) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 10403111059) (lf 178126521466952) (lf 3391803) (lf 10403111059)) (node (lf 8117288054694580748428) (lf 1080978823225868432) (lf 3408255) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 6375989279) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852171315) (lf 2007225) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 11208417415) (lf 466985) (lf 25636634718) (lf 11208417415)) (node (lf 87421443301523) (lf 15638143177) (lf 3490135) (lf 87421443301523)) (node (lf 2214797329) (lf 16443449557) (lf 86871887822876) (lf 2214797329)) (node (lf 12684992653) (lf 15772237994) (lf 12684992653) (lf 12684992653))) (node (node (lf 13624369291) (lf 102816283967642) (lf 3383707) (lf 13624369291)) (node (lf 32437673631771) (lf 1053955576194228362) (lf 3342697) (lf 32437673631771)) (node (lf 96218610196615) (lf 51133398278171) (lf 1523770) (lf 96218610196615)) (node (lf 3288719405) (lf 1135039063399170220) (lf 3288719405) (lf 3288719405))) (node (node (lf 5301854215) (lf 851282596235411612) (lf 3309867) (lf 5301854215)) (node (lf 120409073885339) (lf 13893189830) (lf 3195253) (lf 120409073885339)) (node (lf 8560118009301034123400) (lf 139103053766869) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 797232803100295312) (lf 6644457523) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 14161240211) (lf 14228750536) (lf 3350935) (lf 14161240211)) (node (lf 1302559) (lf 5704933395) (lf 3539327) (lf 1302559)) (node (lf 129205167055019) (lf 196819158614054) (lf 129205167055019) (lf 129205167055019)) (node (lf 12685058227) (lf 16443580601) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 110511187370119) (lf 1531963) (lf 3162371) (lf 110511187370119)) (node (lf 86871620378758) (lf 50033081294923) (lf 3440987) (lf 86871620378758)) (node (lf 88521223381137) (lf 6376022087) (lf 128653330300956) (lf 88521223381137)) (node (lf 1433647) (lf 13429788193594314162220) (lf 1433647) (lf 1433647))) (node (node (lf 112710479126669) (lf 4094124061) (lf 3359007) (lf 112710479126669)) (node (lf 50029859659795) (lf 14027432139) (lf 3457387) (lf 50029859659795)) (node (lf 3825541159) (lf 12765570287405265141786) (lf 1687630) (lf 3825541159)) (node (lf 3288702993) (lf 13577380161132188794928) (lf 3288702993) (lf 3288702993))) (node (node (lf 936836693155217544) (lf 4094107681) (lf 3522863) (lf 936836693155217544)) (node (lf 120407194820747) (lf 132505178595533) (lf 3252619) (lf 120407194820747)) (node (lf 58827831877675) (lf 139103053652125) (lf 58827831877675) (lf 58827831877675)) (node (lf 3959857203) (lf 203416228479026) (lf 3959857203) (lf 3959857203))) (node (node (lf 99516339658901) (lf 113812943986823) (lf 3178821) (lf 99516339658901)) (node (lf 10551960966121102983190) (lf 120410819158163) (lf 95667175669776) (lf 10551960966121102983190)) (node (lf 1053937981860438154) (lf 16175145161) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443187381) (lf 68727329235005) (lf 16443187381) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71e0e381bd09fd 0xb4a27fc29304ed 0x10fa2abc2d70516 0x156623c843f89da) (w 0x3fa2adc4ed08f1 0xb84169455d818a 0x11ee21a847a8abf 0x105a2b0c0c50a6d)) (q (w 0x11b22b1c43709d6 0x1294227456589da 0x159e13781270906 0xddc2b4c4310959) (w 0x15b615f84fe8ad7 0xafc16a456f85aa 0x13ac27684cc8ae3 0xb8417282768ae7))) (q (q (w 0x15d621a844485c3 0x69a2bbc1770365 0x6f413545798266 0x15f627a84168af7) (w 0x15fe20b843509ed 0x1bc0824445888a 0x2640834581820e 0x16161b285448b07)) (q (w 0x14122b7c56f05ad 0x90413241118222 0x16260e581ae8b0f 0x162e0c68191081d) (w 0xf2a2b2c56508f1 0xe841c8458d8742 0x164612882308b1f 0x1232245c4d10915)))) (q (q (q (w 0x10bc232448d894e 0x10ce2198472885f 0x1104232c4e908dd 0x10ce21984a288df) (w 0x11ce29b82510a9d 0x105a2c9c41b0a9d 0x15fc23544f189e2 0x1176218845c8aff)) (q (w 0x14fc00482af0075 0x165e06f80088b2b 0x166623c84ed08c1 0x1384249459b841e) (w 0x167619584430927 0x117a221c42f0885 0xd6413b445f886a 0x123e2ad848e8b3f))) (q (q (w 0x11422d0c0dd0209 0xd2a215c1270856 0x25c081445180e6 0x168e1b685288207) (w 0x222d2c0e10211 0x9b22d3c0dd01b2 0x13b4242426d8b36 0x13b6274849c890b)) (q (w 0x8fc29145a98922 0x156c27545238482 0x924275c41704d2 0x16ae1b8852a8ab7) (w 0x15122d6c3710a95 0x6ba05cc51d0172 0x129c27a45af82ea 0xa4c14b83d089eb))))) (q (q (q (q (w 0x133e21884ce8b63 0x14742a783550a89 0x16ce16383b686ab 0x41404c80970b2d) (w 0x58c1134597820e 0x34c29b851d0486 0x14da121c0b501c2 0x16d60ee81e70462)) (q (w 0x6c22dbc1bb04d5 0x138426a45b9836a 0x134c27484628b77 0x7d40fd82308b7b) (w 0x17060d885308b7f 0x4122e1c1310266 0x42c29b85c581c2 0x171e20a826b0b0e))) (q (q (w 0x12b41ef831f06ed 0x119c216843109a6 0x6340bf431f88c6 0x107a216c231046e) (w 0x422384ad89c6 0x5740b285c9824e 0x172e27484d282cb 0x16f61ed85bd0421)) (q (w 0x12a626984e90951 0xc8419283df06ee 0xc7e18f82108643 0x2012c2990049) (w 0xa02192c421083e 0x1c04e441f8516 0x173608484218006 0x4222e7c01905a9)))) (q (q (q (w 0x1732228c0db08a2 0x11740d345d181be 0x6ec2e045d388e2 0x46c0048505002e) (w 0x924118851d00e2 0x11e42e382670472 0x17441078461086e 0x21420a80a30432)) (q (w 0x384082810b0212 0xb4a051c5a30b0a 0xabc08dc2d7083e 0x107e04b80990012) (w 0x38408480a30a22 0xdac29f85a30b0a 0x90c2b282688147 0xe322b2c4150376))) (q (q (w 0x11c421884bf06e2 0x56416b8227053a 0x14c40d881af0036 0x37c06d80090aca) (w 0x141420f8109016a 0x16142cb811d0216 0x9041b5853f0b46 0x15962e180a30a6e)) (q (w 0x44c08280d30a39 0x10dc23c82670216 0x864045820f08c2 0x14dc12085650a22) (w 0x161420a85c30146 0x62c0c040a38b46 0x11b40f382248acb 0x42c1348479086e)))))) (q (q (q (q (q (w 0x2d420a8017020e 0x11b606f80db0012 0x90a2cbc4e908b1 0x14c409981630ba6) (w 0x37c2b2846d0366 0x90410f81b50a96 0x11b60d985308487 0x159413681310266)) (q (w 0x42c28885d10432 0x4240828085083e 0x105410f82410486 0xdac29f85a30b0a) (w 0x73c0974243836a 0x4941cd824b0a9a 0xb5414e805d0716 0x3ac1b1426d85ae))) (q (q (w 0x24138827308a2 0x56413680190502 0x14c411b823102de 0x83c106813303ba) (w 0x11e421b84610972 0x14442e882190b8e 0x4240828085083e 0x6d4121853701c2)) (q (w 0x153c2d185850146 0x28e1b5853f0a96 0x3ae0d985650361 0x9da121c0e10695) (w 0x10d423a426d85c6 0x1056099837686c7 0x10d601a8037072d 0x5f42d983c70361)))) (q (q (q (w 0xab416b44378322 0xe5c21b839088c3 0xab416b82d30036 0x1614051836b0a7e) (w 0x38406d80df0012 0xc0221bc5a30b0a 0xd34187810900e6 0x168c2c2843706a2)) (q (w 0x11d61b5853e886f 0x28c2c28437055a 0x1614156853e8147 0xe841c9443786d6) (w 0x16ce1f083da8973 0x6c22e1c3e10819 0x5dc0d745c78036 0x17561d0840c8ba7))) (q (q (w 0x5f22ebc0730211 0x174407080090b8e 0x47402e834d08a2 0xe9c13b82ef06ae) (w 0xe5c1c883a90742 0x174616b82d30516 0xd242cfc3570b3d 0x10dc2e880a28bb3)) (q (w 0x17462d184750b0a 0x11d22edc0190011 0x37c06d85db05ae 0x10dc2d18105020e) (w 0x134a21bc5d10b0a 0xe642e144d38b2e 0x38c1a5459787b2 0x174615783508b87))))) (q (q (q (q (w 0x11c4268c4d1097d 0x10322efc38d0bbb 0x6ba2f0c4130406 0x6ba2f1c191032a) (w 0x104c2f2c18d0326 0x5240d745e38bc6 0x52400b81388bcf 0x6ca0a4c1af0366)) (q (w 0x14c42f4c0eb006a 0x89a2f5c1310266 0x17b60b1838b0bba 0x118c25dc4e90975) (w 0x89c2ee83888bdf 0x17a4298837102c6 0x103400d82390732 0xc4400485370822))) (q (q (w 0xc0405a80df01c2 0x167c1a48451069a 0xb5c169828b0a96 0x16142d184370146) (w 0x8fc11345dd88ea 0xe3425f843108e2 0x2d42ee829d06e2 0x14c40b180d30a3a)) (q (w 0x14dc21b854b0bd2 0x16142d1810901c2 0x114400485db0036 0x161423a82af0b46) (w 0xb9c09245e98bba 0x1034239824f0766 0x26418083110822 0x38408281090696)))) (q (q (q (w 0x11ce22883fb043e 0x10c423881e70445 0x14c40b1838b097e 0x6041d983c7035e) (w 0x103411c83990332 0xa9c14e80a30822 0x152c2c285dd055e 0x11d42f482d5086e)) (q (w 0xc44180438b8a6e 0xdc419085bc8863 0x10c41a581e70bd6 0x11cc29b838b07c2) (w 0x114400485e905aa 0xabc15385a30146 0x152c2c284750bba 0x3ac2984321886e))) (q (q (w 0xdc418f81310266 0x10dc2a582af03ce 0xc841a28109010a 0x11d42c285a30bba) (w 0xb8c16a431f8a6e 0x6442ed83b30717 0x102c118823300e2 0x11d415782a7086e)) (q (w 0xd1408480a30b3e 0x168c2c285dd0642 0xb940924471863e 0x16542ed809905aa) (w 0x167c1b5822b00e2 0x168c1a28109020a 0xa9c18f824f0086 0xd6c23a85dd055e))))))) (q (q (q (q (q (q (w 0x8ae2c280a30642 0x107e172841f0249 0x25c09281cd00c1 0x107c16a85db0522) (w 0x10c097822b085a 0x10dc207824f049a 0xd6c23a82af054e 0x42408280a30b3e)) (q (w 0x16142ee8321068a 0x8ae238831f0b46 0x1c420fc1f903d5 0xc7c11584090462) (w 0x28c19083450212 0x28e2ee85850b46 0x12f2115c3c70765 0xf641c384d509c2))) (q (q (w 0xc861b18222863f 0x142221bc3e70821 0x71e0e385330376 0x422238c39b0805) (w 0x13842554473868e 0x12ae18a827688eb 0xe1a25fc28d04ed 0xdc16944d58b2e)) (q (w 0x14ce14682d489c3 0x9bc00084ad08fd 0x77c0f285c888ff 0x12b618b840c83bf) (w 0x16161a882c10695 0x13ba274c4e90881 0x105c19c859589da 0xa7c151847e8b2f)))) (q (q (q (w 0xa8e0cc840c853f 0xd2c1a48037056d 0x16f61cd83868b47 0xcf42ae84e90939) (w 0xbcc23f449d818a 0x80c11742f385f6 0x2dc07f42fb83f2 0x13a62f381b288ff)) (q (w 0xe9e15483a70721 0x4122edc11d020d 0x15fc10645dd81a2 0x179e22280fe8aff) (w 0x3fa221c4430419 0x214080459d8b3a 0x105c27a84968203 0x1116222855c89eb))) (q (q (w 0x125a277c4ef082d 0xd8c27b4497894e 0x8a620b82290bd3 0xb5a235c47d08d5) (w 0x3fa23ec1090032 0x15cc20b45eb8126 0x1206240826e8ae7 0x105a137c48304dd)) (q (w 0xb7c169448389e6 0x5041be44f38552 0x9da2f8c37306ee 0x129c25145f389e6) (w 0x129e07283508947 0x8322f4c5e9082d 0x17a411245f58126 0x105c2ca833a8bd3))))) (q (q (q (q (w 0x17de1bc83cc8b2b 0x9aa2fcc27b059d 0xda42ae45fb8432 0x156e20d855a8abb) (w 0x2213c4270001 0x108c00044298852 0x621280008847 0x49a212c447024d)) (q (w 0x112c09344478892 0x112e22681268893 0x105a093c44f024d 0x138c229441789ee) (w 0x113e27284d6889b 0x108a223c4e5088d 0x137c224442389be 0x114e26f84808893))) (q (q (w 0x2240c4cb0965 0x132c22540018996 0x10f6252843c8897 0x9ba213c4a5084d) (w 0x11dc214426f894a 0x8ae163822a8853 0x17aa23bc41b0b0d 0xda424e436d86da)) (q (w 0xcfc07e832c86d3 0x13bc27884ed0926 0x129615085f8893b 0x99a259c4ed090d) (w 0xa842cb44cb847e 0x137e01a817e89af 0xb4a271c573077d 0x2d408244e5854e)))) (q (q (q (w 0xf440ca83b489ef 0x6641d945738796 0x91c21545878822 0x17ae00c81068b2f) (w 0xb4a067c0cf0209 0x2d408045f98582 0x17f600280e68203 0x138a2b3c15f0acd)) (q (w 0x16ec24444e38736 0x128c25745ff87b2 0x9ec1b98339095f 0xa0416a46018542) (w 0x181615c86038006 0xc44208460785a6 0xe5c0c883b68623 0x9bc25a46098722))) (q (q (w 0x182e21484b684df 0xc9c1c384d10929 0xbe4150827b06e2 0x183e070834c8c1b) (w 0xf9c2c3c5870819 0x184e1f3840c8c23 0x1856178829d0691 0x13aa30bc2ad0c11)) (q (w 0x80c20946198482 0x186e1bc83ca8407 0x9da30ec2c10721 0x13221aec35d06be) (w 0xc54256435f8856 0xa3c14583ca895b 0xf3c14a83cc8c3f 0x18860158324852b)))))) (q (q (q (q (q (w 0x188e1d182ab0721 0x189611b824f02fd 0xf2a30dc61b06e5 0x7dc0f5462785b2) (w 0x8dc315c2330c53 0xa4c14b858c8c5b 0xd3403b8300852f 0xbce02b82f28c5f)) (q (w 0xd32318c27b064d 0x1c03b8633856e 0x20a31ac5a30602 0x1ae05880b300d6) (w 0x20e224845502d5 0x13520b5c3ab0819 0xd2c1a682f1053a 0x13561bf82768893))) (q (q (w 0x18de19a833304ed 0x13fe18a82c509fd 0x99a317c62f0691 0x90413446398482) (w 0xfa412684108c77 0x8cc03a81ea8c7b 0x16ec1ec463f845e 0x42c083464189e2)) (q (w 0x40608581008c87 0x13d4318c2f90c61 0xb24161834889eb 0x191e16282768c8b) (w 0xb4a324c3ad081d 0xa9c317464b855a 0x193e0c8817c8c9b 0xf92328c29d05ad)))) (q (q (q (w 0x194e1ec83df03de 0x1932308c61104ed 0x184c13b464d84ea 0x5405746138b3e) (w 0xb5432ac2810032 0x7040e2842a8caf 0x12ae16084aa8383 0x9b22afc2a90abd)) (q (w 0xdfc2b9426d85be 0x196613b857385c6 0xe8414b84ad04ed 0x196e146856e852f) (w 0x197616b80370209 0xd2a32fc2e705a9 0x59c1c6466185fe 0x198e17c832882cf))) (q (q (w 0xcb2332c2f9064d 0x89a2d4c3390b52 0xf0c20644338866 0x9dc16483ca8ccf) (w 0xf2c1fa840c8cd3 0xc342d1466b8756 0x1e4180466d84ee 0x136e21384da8cdf)) (q (w 0xcea338c195081d 0x11340b6433b8176 0xd40044673884a 0x19de0bd82368ceb) (w 0x19e60db81b90849 0x30e05f80c3084d 0x19ee0db81b9024d 0x19f611981f7046d))))) (q (q (q (q (w 0x6ba33fc0d70465 0xf240d8468183a2 0x13a409c81b28d07 0x7de0fb84108d0b) (w 0xd22343c01b0365 0xb4a344c34d00ee 0xc341a5468b8572 0xafc15c468d862a)) (q (w 0xad2347c2d505ae 0x1a461cb83930586 0x12fa349c1d10b61 0x12fe16982d50582) (w 0x8ba34ac14d0271 0xf3a03ac23300ea 0x65c02046978326 0x186a34cc0ef01e2))) (q (q (w 0x167c1a5461b8ad2 0x1a7625483d88d37 0x153a34fc15d0855 0xafc17646a18b7a) (w 0x1a9603880088d47 0xd441a6830f0c8d 0x1a9e0c285c88c8f 0x1412354c1750c59)) (q (w 0x6f40dd854d05ce 0xe5c32783908d57 0xb4c14586468c9f 0x1134212428b85ae) (w 0xf762e583dc8d5b 0x82a357c45f034d 0x6f42fd46b183ce 0x13602685048bf7)))) (q (q (q (w 0x175a057c151015d 0xd6c1a646b381b6 0x189411846b581a6 0xc04187834c8c4b) (w 0xc3c18044a7894e 0xe2e13f838a8d6f 0x9cc1ab83110d35 0x58c1b883888623)) (q (w 0x13fc18a84be8d73 0xa3e1478280897f 0xf2a146c28d0501 0xb0c1cb46bb86fe) (w 0x16c29446bd8726 0x153c124851c8d7f 0xe961d283928d83 0x105a361c41d0aa9))) (q (q (w 0x1b1612083218642 0x5a422bc42708ad 0x1b1e11681ae82d3 0xc0e1a1830f0605) (w 0xf341e882c70769 0x53c0a581b08687 0x17962f282328d93 0x6aa365c1fb045d)) (q (w 0x18fa0d5c14f0296 0xea41c946cd849e 0x5bc2f246cf82e2 0x1b2e0fa86ca8bcb) (w 0xb3a368c3a10799 0x161415b46d38542 0x1a94084458586a2 0x1b5e0f582368dab)))))))) (q (q (q (q (q (q (q (w 0x1a42164c2c90765 0x5dc1cb46d982ee 0x1b7600b85768db7 0xb2620782c90821) (w 0x4de0e681370351 0xd820d4c0170361 0xc641ae82c50b3e 0xd860a783cc839b)) (q (w 0x175233fc2510cfd 0x104a101c3a10406 0x103a0e6c40f039a 0x103a36fc3e9049a) (w 0xbac13b46e18742 0x1b9606b834a8dc7 0xe2234ec69d06e5 0x15ac24146e782c6))) (q (q (w 0xbe42d4456b86e2 0xdcc25483de8dd3 0x54c0a681b08953 0x15ce1388572829b) (w 0x1bae13882b90aad 0x1a921a1c3810685 0x1bb6118823302ea 0x2ca088c1110a51)) (q (w 0x1bbe31b821b00fe 0xc0a115c1950455 0x6c09c407780ee 0x18ee20d863a8607) (w 0x11c2378c2e30d75 0xd9433144718832 0x1bce04c85da8cc7 0x18c2252c3670949)))) (q (q (q (w 0xa4c299463186ce 0x13d61b384f48a67 0x16a21a1c1290685 0xdac30045a986ca) (w 0xdbe1b7849c8c03 0x26e04d8005013d 0xe441c980390569 0x12761b28664813f)) (q (w 0x17ea332c0070d51 0xd9c26b45fb883a 0x186620d861889af 0x1ba2354c41b0d89) (w 0xdac306436586ca 0x1b160c883b28c1b 0x1ba601b83450571 0x17f237ac37106e9))) (q (q (w 0xab414545fd8006 0x1be600d86948def 0xa0237dc181035d 0x46a37ec68f0dd6) (w 0xf403146ff8072 0xe4401c817c8e03 0xb7429f47038726 0x1af41db42dd8a0a)) (q (w 0xac408d47058726 0x198c2a242b18006 0x1c26150838c8e0f 0x10a2c4c16f0b11) (w 0x1bc11840438596 0x1c2e0bb839280df 0x171e08d85c705ad 0xe4a386c0d70699))))) (q (q (q (q (w 0x1802387c705032a 0xa741a8460185f2 0x1c4e01c82d28e23 0x83238ac27b0a4d) (w 0x934118420d83ce 0x1c6625582d28e2f 0x146a151c2a30821 0xdc4300471b816e)) (q (w 0xf6c26981a68c03 0x84419183de89a7 0xc08d471d86ee 0x14fc15085448e3f) (w 0x1c6e062871a8e43 0x4cc37385ef0415 0x9ba2f7c1e706e2 0x5141be82bb0612))) (q (q (w 0xe341ef83db050a 0x17bc0d3837506ee 0x15a422e837102c6 0x118c2e5846709a2) (w 0x9be09981e70416 0x1bea231c1390361 0x12429245ef8006 0x1abc20b45258a02)) (q (w 0x1bee17383d08d5f 0x83a391c4190905 0xb435347258126 0xb5c29f46a7834e) (w 0x1ca60bb84e88e4f 0x14fa395c04d0a7d 0x6f413446bf8d7e 0x1cbe04c81088e5b)))) (q (q (q (w 0x6ba0f2c1e50421 0xb2c1db470f8e1e 0x4fc0f981268597 0x7ce1f48592827f) (w 0x7621dbc4970e0d 0x18e031805f02a2 0x165a0ecc4330679 0xb40b6433d848a)) (q (w 0xacc1cb4597834e 0x33606681028567 0xb4a081c4d10711 0x3041924707855e) (w 0x1aa605186a88e63 0x1aa21c7c38f05a5 0x564354473383ce 0xe8c15583948e6b))) (q (q (w 0xe5632d82768557 0x11e432dc0a30ac5 0x1a3a39cc2670e6f 0x1a14001873b8036) (w 0x28c2f4473d8366 0x192e163864a8e7f 0x282048c0910649 0x4c012474180fa)) (q (w 0x7ec10080ad0152 0x2a614a859e804b 0x13ba184c30907c9 0x28c20b43e58146) (w 0x1d0e39b826a882f 0x79c2f44745836a 0x1d1e0de86188bd3 0xdd41bb828506f9)))))) (q (q (q (q (q (w 0x2f605e873086fb 0xc82048c08d0121 0xf9c136432182c6 0xf6c18483de8e63) (w 0x15402784268613 0x1d2e0ad81a68e93 0xa2a3a6c3a1079d 0x135201ac397006a)) (q (w 0xa2e1e783d1075e 0xa2c1d7c2e90dc5 0x13560b182228517 0x7fe0ff81fb081d) (w 0xe7a371c37107bd 0xaec1cf435f86be 0x1d4626e83088e9f 0xdc427784bb0719))) (q (q (w 0x10ac25b837c89df 0x1d563a4867a8ea7 0x96a3abc5330c09 0x1d661188237031a) (w 0x32e21184390195 0x9aa21cc5f70a99 0xdb20e1c2170386 0x6ba221c0930886)) (q (w 0x9ec20a41c98392 0x1d6e10a84248bef 0x16da27dc04909f5 0xf422b1c56308f2) (w 0x1d76173838103aa 0x1d7e049808b0a19 0x4ba3b0c1bd09d5 0x15aa3b1c24f049a)))) (q (q (q (w 0x14b23b2c13304f6 0x9242aa476780b6 0x12428045218a42 0x1a8e14a86a28ed3) (w 0x3ca380c1d30e01 0x15ec290403d807a 0x95401e452184ce 0x1fc12980f0807b)) (q (w 0x2b603f80ac8ed7 0xf7a3b0c41d0ec1 0x3ba3b6c1e705f2 0xd3a077c259032e) (w 0x62c097419786a6 0x1bd21a7c15304b3 0x1d9c2a0476f8266 0x1c0e1d087028ecf))) (q (q (w 0x1b9411883110cdd 0x1402337c0d706b6 0x3fc0248503018a 0x140e33882c88a03) (w 0x193a168c2c305a1 0x157428d464f855a 0xdc4224447f88fe 0x112605a80b70a3e)) (q (w 0x1ba201bc0370235 0x66c021451f8582 0x66e0cd82ca8087 0x1ba165c3670da5) (w 0x10742bd406f80e2 0x96095802486cf 0x19ba1b5c36b0ec9 0x1064271425184a2))))) (q (q (q (q (w 0xa2e0e9828a89c7 0xc0418782750c65 0xe6c2a5430f8b0a 0xf4e1bc83d28abb) (w 0x1c122bdc0b70ed1 0x5bc09746338332 0x19c60de81a68cdf 0xaca369c1770e1d)) (q (w 0x47c07642b382f2 0x1b961ad834a81db 0x1c0a371c2f90dc5 0x2a2374c4b9031a) (w 0x7e40fb40a98816 0x7e613682d483ef 0x180a382c1fb04ad 0xb9c16a805f0522))) (q (q (w 0xa46173870680bf 0x6c40d9814f0cdd 0x1c07284a68cdf 0x129e06d866081cb) (w 0x75a330c28d05a9 0x13841a6470f82ee 0xabc0724765855e 0xae427085cc8ed3)) (q (w 0x1ace35983008b9b 0xf2c0a9818b0e1d 0x1a120a9c3cf0726 0x84c1fc470f82ea) (w 0x1dce1d0809e8ee3 0x18623bac10f0a21 0x43c28546198146 0x144408b85048a17)))) (q (q (q (w 0x142e086850a8eef 0x1d1a2aec55d0a99 0x43429447478146 0xe8414a410d8a3a) (w 0x9960de82648ef3 0x145a275c0a309d5 0x142e285850d0226 0x1b0a286c55d0a9d)) (q (w 0x28c27845178836 0x1576051859489e3 0x3fa2cac3810795 0x28c19340ff8146) (w 0xce60518338864f 0xcb2195c0a30655 0x28c194432d8146 0xcfe051833e8653))) (q (q (w 0x156a167c0a3059d 0x28c2bf455b8146 0x15f6051857c8aff 0x8a2241c0a30905) (w 0x28c2f342298146 0xcee051833a8bcf 0x19022b5c0a30ad5 0x28c0ec46418146)) (q (w 0x1b0e051872283b3 0x138a190c0a30641 0x28c27744e38146 0x1abe05186ae89df) (w 0x17a2391c0a30ec1 0x28c23f45e98146 0x1406051850088ff 0x16722b1c0a30ac5))))))) (q (q (q (q (q (q (w 0x28c222459d8146 0x226044859c8147 0xcaa222c1af0a61 0x2ec0ec459d892e) (w 0x6760b7819c8ec3 0x3d2238c35308e1 0xeb434b40f580da 0x1dee2ba84168d2f)) (q (w 0x139a33bc0dd0ced 0x100e201877d8cb6 0x1cb2013c299004d 0x8e423842998492) (w 0x1dfe0bb868488e3 0x184a2aec2f90ab9 0x110a3c0c2eb05d2 0xbe419f444383ce))) (q (q (w 0xad616082b48f07 0x4e400983030535 0xb3c30a832c8273 0x119c234848b092e) (w 0x184019804288cf 0x744030446985a6 0x122e11f851c80c3 0x153230ac193025d)) (q (w 0x9bc2a54785883a 0x15ba3c3c53104df 0x93c097456f84f2 0x1e262c986df081e) (w 0x4ba3c5c7130d15 0xf9c1fc814f03fe 0x62c1e483c704da 0x1e342fc878a8f1b)))) (q (q (q (w 0x5aa2fcc5930f0a 0xeac1e5878f87d6 0x1e462c9878b0f0a 0x1e143c9c78d0b25) (w 0xcea3c8c5f90f22 0xbe411f80bb0866 0xf9c2c5433b8a3a 0xc37f44338b26)) (q (w 0x1e223cac1810dff 0x1e661e687978702 0x171a37fc6ff02fd 0x1e5437f85af0572) (w 0x1e4413682df0866 0xeac34544338f0a 0x10cc3c283cf0e26 0x17ca219c5930f22))) (q (q (w 0x1e4c3cc45af8de2 0xa743b0853702a6 0x8e428e85450722 0x1754207835306ba) (w 0x1bc40ac85af07ce 0x10cc2c987850742 0x7fc30a81cc82a7 0x8ac1e483f9029e)) (q (w 0x58c19d44338b26 0x152c2a281af0a62 0x10342c9835d06a6 0x164c1f387990a6e) (w 0x9dc1f3843302a6 0xcee171859305be 0x98c099808b0b35 0x14c43bb86ab0a22))))) (q (q (q (q (w 0x7ec09781ab043a 0xeb41e183f90426 0xf9c0a982390676 0x164c17182df04ee) (w 0xcee365863e8357 0x166e109826f0a6e 0x16be1fc83c30399 0x17ce1dc859b0889)) (q (w 0x54c21981ab0b5e 0xb8c16f827707ce 0x54c2c984b90b26 0xe040a783d08357) (w 0xeac1bf86068867 0x181e3a683cf07a2 0x164c34b81fb025d 0xf141fb840e8c2b))) (q (q (w 0xc0c0d943f78c0e 0xf2c1d681d705aa 0x181c0a9861507ee 0xfde0d584330b26) (w 0x1a2e29b86b90a95 0x1ae6261845f0af1 0x73c29881630d16 0x18fc29b812f0a96)) (q (w 0xf141fc83e9080e 0x6d41cc83ad0742 0x1a5c09747618b26 0x1e462c984130bc2) (w 0x180c25c82b90582 0x1bc41e582d30702 0x6ac30383f70ec2 0x54e3c281530b26)))) (q (q (q (w 0xe240f7869f09b9 0xdc41ec865307be 0x3fc22084bb0b96 0x444294875f0a62) (w 0xfec116860f035e 0x1e1a0d5c0b50b26 0xf6610985370d92 0x176432382f10355)) (q (w 0x20418e41ab8b26 0x18a2040c0e3068e 0x20434d842d05fe 0x9443b481ab0362) (w 0x4ec10e814b07b2 0xf1c1fc81fb025e 0x104418383b90786 0x9cc30983990546))) (q (q (w 0xf9c2ea854b04ea 0x2062c981530f0a 0x4ee1c0843307f1 0x9e40d5c75f0659) (w 0x4941fbc2d5020a 0x1a2c25e84930cae 0x6bc17883470a62 0x94c1e28795063a)) (q (w 0x4bc1fc863d0402 0x204169813b0c2a 0x104415185d50732 0x9cc13a83e70c26) (w 0x2062c981530f0a 0x7cc151c21b07f1 0x4bc21980ae8c53 0xe1a057c3d10c52)))))) (q (q (q (q (q (w 0x1254268862986e2 0x2bc359812307ee 0xbc4180806d00e6 0x152c14e826d0696) (w 0xeb41cc837f055a 0x18bc15382770de2 0x1e142c981530102 0x1d84109844280db)) (q (w 0x14dc2b281110a52 0x2be05a85c301b6 0xd1c057838b0011 0x1bc41bf83d100da) (w 0xa9c15782ad04ee 0x1e14040862f04da 0x1c4c01d406d82a6 0x167a01dc2af09c2))) (q (q (w 0x164c0a9806d0aae 0xd142df80ea8103 0x4e40eb803b0102 0x11409d83f9025e) (w 0xeb420283a107a2 0xd6c37882e306fe 0x1e14036859f06b2 0xd2a01dc59302a6)) (q (w 0x1852022c0d501ea 0x14cc01d406d8866 0x1e542f684448103 0x2d414e82430a6e) (w 0x3fa057c2ad0a96 0x2bc08885290ebe 0xeb41cc82d5078e 0x2d42088239095a)))) (q (q (q (w 0x167c18686370d36 0xa9c13b83170b26 0x18a2057c03b0102 0x152c05784410976) (w 0x12b41cc82ad053a 0xec04082a704ee 0x17b423640af8b26 0x152c12185370302)) (q (w 0x14a4044851081ab 0xa3400d80d50222 0x2d405782790c6e 0xe641d6869b0472) (w 0xc5c256830d0822 0xec197859f04ee 0xa9c14e85930102 0x2263c282ad055e))) (q (q (w 0x1764344830d0601 0x164c040803b0b3e 0x4426d40898112 0xca424782628023) (w 0x1aac288808b0432 0xbe401d832f0eee 0x2be11c80890a8a 0xf1c05785c70a61)) (q (w 0x18dc27f8411095a 0xb4c136831705be 0x2be3c285930076 0x164c15482970f09) (w 0xae206ac0af0076 0x4207ac6030cd6 0x198c24e8653010e 0x4617c84930b76))))) (q (q (q (q (w 0x12f41c383990959 0x144401483710022 0xb7c18383330572 0xcbc2c983fb0ada) (w 0x2242a28785053a 0x3542a5803b015e 0x1e1425580d501ea 0x224040803b0b26)) (q (w 0x1842984011815e 0xd24021829d0bda 0x6b2014c3990522 0x14c4013801303a2) (w 0xd2c05a85ed0052 0x15bc19340138732 0x9e19782f1061a 0x124c01380130ead))) (q (q (w 0x1e5414e8387097a 0xeac1cc863705a6 0x94c11c863d0a6e 0x10441d0854b06e2) (w 0x1e441d6812f03e6 0x443c2875d0b26 0x11a400a82d48027 0xc7430182ff0012)) (q (w 0xdfc1e282770c0e 0x94c100801307f2 0x4bc0f9841100da 0x1d743c883ad0756) (w 0x4e2c980110f0a 0x5600882e70f09 0xfe429886ff0b35 0x1634205840503a2)))) (q (q (q (w 0xdfc378828b07a2 0x442c9859f06ae 0x9e3c283b9002a 0xf142fc859b07f1) (w 0x14c41dc83a10816 0x74c09781f303a2 0x164c00a80270c0e 0xa63c280110eba)) (q (w 0xb0415c817d0971 0x1bc436f82d30c06 0x74c0e8812f0052 0x4c2c980270c0e) (w 0x443c2875d002a 0x164c1d583948023 0x540098011062a 0x1bc438c40278f0a))) (q (q (w 0x4c3c28011004e 0x4e29f8011802a 0x18c41cc861b0929 0x561b8827b0c1a) (w 0xcdc329830b063d 0x9e1c384bd0b76 0x4c3c2832f0029 0x19ac33640158a8a)) (q (w 0x11d42fb40298b3e 0x73c298868b097a 0xdc410f80130f0a 0xbf4305403b8a96) (w 0xc9c2f88053001a 0x117c2498475034e 0x58c34584c3097a 0xdc410f87850772))))))))) (q (q (q (q (q (q (q (q (w 0x186009827b0a96 0x1b604281070ebd 0x504258815f088d 0xdcc1bb85f10712) (w 0xcac24a856909a2 0x7b4349812500da 0x1e141dc803b025e 0x9ec19a854b06e2)) (q (w 0x4431a835b0026 0x14c42c9827304e2 0xcbc14181b500c2 0x16c435d8399075a) (w 0x164c2a580150052 0x163200ac7850022 0x1e142c9801507e2 0x16541fa8788802b))) (q (q (w 0x1e142c983a10b1a 0xf2c1fa87968077 0x18342a240618f0a 0x111a040c013065e) (w 0xe240a084b102ba 0x13441b983770be2 0x16943af40878ad2 0x21c24a832b010a)) (q (w 0x77418440878a62 0x12c40ac844f045e 0x13442e585f10712 0xcac24a84910ad2) (w 0x21c349812500da 0xee419783fb03da 0xa0c009827b0f0a 0x152c1b8859304a2)))) (q (q (q (w 0x5fc01c80e480db 0x1b4097863f039e 0xe6400886350816 0x1e141d58637075a) (w 0xa42d882730b26 0x152c03083990102 0x164c00a85370076 0x134a00ac7850022)) (q (w 0x4a014c13303ce 0xe64306403b809a 0x15142a58013065e 0x13fc17482970b46) (w 0x541d7830d0022 0xebc25685930f0a 0x1363c28593002a 0x178409740618076))) (q (q (w 0x1e142c981cb039e 0xf341fa816a80db 0x13417682c700da 0x13fc14980610a62) (w 0x442c98785002a 0x12941b885fe802b 0x12cc19c404d85f2 0x18613d82f9059e)) (q (w 0x1a5c0c9828b0d45 0x178420983e704ae 0x2060088593081a 0x2041d583a10b45) (w 0xd241a5824301a6 0xfe2040c5930022 0x542c981f303fe 0xee01d8530810f))))) (q (q (q (q (w 0xa2044c785039e 0x14c42a5816306e2 0x4bc0e5803a8053 0xa54057c2eb0112) (w 0x167c1bf80870d76 0x164c2a280d58102 0x3963c282f105f2 0x3d600380390dad)) (q (w 0x166c08481490a61 0x441a282b70072 0x6ca091c59306b2 0x17cc29883c70272) (w 0x14dc1ec818104de 0x48c1a880e101be 0x102c20283f90426 0xdfc07283ad0742))) (q (q (w 0xbe42a280810b3e 0xee400a859305e2 0x4e407540e58f0a 0x17cc1ec8531078e) (w 0x10140c083f90b36 0xdfc1dc83ad0816 0xa2092c593002a 0x64c0e5840f07c2)) (q (w 0xbac0da8089025e 0x49404386bb052a 0x1e14040859f06fe 0x38429b80df0b26) (w 0x164c3c283510b1e 0x1de404380ae8053 0x167c1bf83a10b1a 0x21e2c987850102)))) (q (q (q (w 0x2262c980d50f09 0x102c202812307f1 0xdfc01480870112 0x542c980810b3e) (w 0xc02014c7850772 0xeac15b800704e6 0x20600885930742 0x7ec09780f507b1)) (q (w 0x9dc1f3831107f2 0x441a382b70102 0xe841d583ad0772 0xfe2040c593002a) (w 0xf9c30784110e0a 0x1ad400a82770b3e 0x1dc2eb40878b26 0xe8400886350602))) (q (q (w 0xeb41d5808704e6 0x12a203bc0810b26 0xdc429b827b03ce 0xe042cf812f0c7a) (w 0x152c03b837906fe 0x3943c283ad0742 0x1e3a03bc0290b26 0x164c1bf86130b3e)) (q (w 0xebc036803a8103 0xf9c3c283cb079a 0x1e140408593081a 0xd5c359403b80ee) (w 0xa62c980290076 0x129424082870be1 0x9c26c860d04f6 0x1234251833f0672)))))) (q (q (q (q (q (w 0xe1c25e84c108ea 0x1e141dc83fb06e2 0x1e42013c5930542 0x1dcc15f82c10b2a) (w 0xee00885930722 0x9ec0c983d30d39 0x10342f083e1025e 0xdc407285930826)) (q (w 0x1e14014803b0a96 0x10341f0804c80db 0x164c03682d9009b 0xa401d854b0a8a) (w 0x1342c9406d8f0a 0xa401d854b0a8a 0x1b41c086270f0a 0x8241ef404d8f0a))) (q (q (w 0x16a42b485bb06ee 0xce4250849f04f6 0xa841b8804d06a6 0x1514072803b0a96) (w 0x152a01dc7850052 0xec1cc83a1004e 0x1e142c980290a8a 0x12bc19f402781ca)) (q (w 0x3f4196402986e6 0x12242768493067e 0xa8413d84a5090e 0x152c15080608077) (w 0x164c16c82c50ee6 0xd4c3c285450022 0xde4300854a8023 0xd4c00883d10e9a)))) (q (q (q (w 0x1e140e885450b26 0xbe41b880288023 0xa8431e8537018a 0xeb42a5827b025e) (w 0xf3c3a683790702 0x14a43c2859307a2 0xbe401d4029804e 0xebc1f385d50a96)) (q (w 0x744008802905b2 0x16c02585310a0a 0x1e142c985290a8a 0x1dc43924011804e) (w 0xebc23383c307ce 0xa604982d90f02 0x1a54097863d0bdd 0xa41e8874d0702))) (q (q (w 0x178c0d8813104f6 0x14c4025850503a2 0x54008852900b6 0x563c280270b26) (w 0xebc014c37f07a1 0x74400a83570b3e 0x16c02585310a0a 0x1e142c980110a52)) (q (w 0x5c3a04011804e 0x840ab80b30162 0x561c081d5043a 0x4a013c66707f1) (w 0x167c20840118022 0xee1b285348027 0x1c6c23f846f044d 0x14a43af850b0076))))) (q (q (q (q (w 0x6432a85fd0212 0x1b7c16a8279051e 0x12e418d8159025e 0x8e434b82b904ee) (w 0x180c160835306ba 0xb4c206840f053a 0xe041f583f3078a 0x1d0a01dc60706fe)) (q (w 0x75c02f804b8216 0x4415c80330366 0xc0c1d682d3036a 0x1e2c10982d50256) (w 0x181c2c683cb0756 0xce1f4803b07f2 0x1402026c5cd05a5 0x1d7411b85310ef6))) (q (q (w 0x4bc270868503d6 0xb4c15c8003000e 0x18617c832c80bf 0x14a43af877500bd) (w 0x1e2c1d68011009a 0xec2c683cb0756 0x24c02f404d8066 0x10cc0a880b10216)) (q (w 0xc003812f0142 0x4429482d30572 0x181c1d5878b075a 0xcb417c854480bf) (w 0x42404284f10926 0x17c16982b909c2 0xb5413c8033009a 0xec2c683cb0756)))) (q (q (q (w 0x101409d40338022 0x4ea01dc12f08a2 0xe2c097827707ce 0xb4c157803b0012) (w 0x129a01dc03309ca 0x412026c2770b3e 0xfe40da82130096 0x36c026837f07a2)) (q (w 0xcc27280110012 0xc72025c03b07d2 0xb54100801908e6 0xb4c13b859f0026) (w 0xec1f4804b0716 0xee019870709ca 0x6aa025c6f10c25 0x124c16a82790caa))) (q (q (w 0x80418e82f109e2 0x1044008812f03f6 0x167c1d683e70276 0x136272804b04ee) (w 0xeb4203813b025d 0x12ec22485e680bf 0xf943af85250b76 0x18fc090806b09e2)) (q (w 0x44437f8531008a 0x1d740e781510082 0x10441f78009025e 0x1394008876500be) (w 0xf441d685290742 0xfe410987428083 0x1041ad8405021a 0x1061e881b50022))))))) (q (q (q (q (q (q (w 0xb4c1a0851f00f5 0xc0427085d0808b 0x104404d80450012 0x7d40fe81fb0436) (w 0xe2c02083e907f2 0xec026827306fe 0x139402583ad0742 0xeb409740338066)) (q (w 0x184c38d85e88077 0x1d8c294853704aa 0x4411c803b025e 0xee01982df05c6) (w 0x4429b84cb0a39 0xb8c1d681cc8083 0xd7421b4045825e 0x112025c2e304da))) (q (q (w 0x10201dc0330076 0x11610980110e6e 0x11431f81b10dfd 0x4a417381110096) (w 0xfe40a786d10296 0x11613683e70702 0x8e4026c0110e71 0xf9c1fc8213008a)) (q (w 0x44401d838104da 0x14c201dc03305ce 0x1e5413481af0d56 0x179a022c3c90e6e) (w 0xda42a2405f8172 0x5c012875f0a6e 0x1ba414e81b10d2a 0xf0c30980450722)))) (q (q (q (w 0x9341fc81210792 0x4411c81fb04a6 0xb9c08882df05c6 0x96096852907d2) (w 0x16bc10d875f00bd 0x14a4012804b0026 0xb8c008803b07d2 0x4e01982e70222)) (q (w 0x8e417381110099 0x1cc420880270426 0x4e019801306a6 0x961c0836107f1) (w 0x2ec0ac829d03b1 0x1142a284b90722 0x147429b859f022a 0x94c12683f90a0a))) (q (q (w 0xb8c008812f03f6 0x1024012823905ce 0x2ec2f440258816 0x147429b859f0a8a) (w 0x9412a824f0022 0x11f2012c2e30472 0xee15c800901ce 0x42408280a50841)) (q (w 0x46a01bc003006e 0xdc15c803b000a 0x167c1ae85af0676 0x12e416f82e30e62) (w 0xe840e6403b804a 0x52c181868e808b 0x1e342d781b1006e 0xb8c02287310b3e))))) (q (q (q (q (w 0x1cc432486fe806f 0x9401d8045006e 0x1cc4208402585c6 0x8743bb804c806f) (w 0x7ec1098239025e 0x10341d68037004e 0x9417380278e62 0x941a98026804b)) (q (w 0x96019801305ce 0x9e1c882bf013d 0x722012c0250a7d 0x125c196403382e2) (w 0xee3be8400806f 0x1d0a025c0110af9 0xf741f2405f837a 0x1b617383ce80d7))) (q (q (w 0xea03bc4d10905 0x7aa01dc39b0832 0x107402f407b80f2 0x206008865a80bf) (w 0x21e09683e90591 0x6ba044c1770971 0x8141be409f878a 0x2ee246857c815f)) (q (w 0x8ba06ac47509e1 0xdd206dc23109be 0x4420b40d581aa 0xb4c160860481bf) (w 0x39e05d84a481cb 0x13aa02ec05d03b5 0x48611f80f58022 0x48e13d859d0af9)))) (q (q (q (w 0x100a092c01109e1 0x441f241298482 0x1de03b838c8257 0x4a209cc0110e85) (w 0x5ec315413b86a6 0x6437e41418cee 0x1dbc2de84388293 0x13c4241847509a2)) (q (w 0x153c1b881af0a62 0x152c14e824f0022 0x52e0c681990326 0x14c40b185df09a9) (w 0x14dc1b881af03ce 0x8e40c9818d0296 0x145a0a5c29d0a96 0x1dbc03b8379079a))) (q (q (w 0xe3425e84750a62 0xff41ed414f86e2 0x14dc0f380770446 0xd8c2a7814f033a) (w 0xe3425e85bb0986 0x16d41ed414f86e2 0x162c20983e10a3e 0xe3425e85bb029e)) (q (w 0xa740ac8191031e 0x53e2a583710296 0x58c0a8c01100ed 0x6bc31f85310a6e) (w 0xa740a78371025a 0x14c20a7c14b0a96 0xe1c0b1850d0396 0xf9425d854b00ee)))))) (q (q (q (q (q (w 0x140c2e585b282a7 0x72c008815307ca 0x79c2a58371053a 0x62c096863f0a6e) (w 0xe320a9c14f0296 0x54c29881630d72 0x62c31f853706e2 0xa740a5814f036a)) (q (w 0x18fa0a5c54b025a 0x11d438e414f825a 0x116422d85cb085e 0x58c0f385790266) (w 0x6d42a5814f0a6e 0x1c9a0a9c18b0326 0xdc40a9415784f2 0x53a0a9c54b0a62))) (q (q (w 0x4ea0a7c1930316 0x103c1a4854f0a1a 0xf7c2a283e105e2 0x172c0f3876d07b6) (w 0x53c29b83e506e2 0x6540a981cb0022 0x4ee0a5854b0326 0x4aa0a7c1630e65)) (q (w 0x54e1f083db0b96 0x53c2988735035d 0x53e0f3840f0a9e 0x14c437384bb0255) (w 0x53c1cc8191035e 0x4ec0f3837102a6 0x44190414f8a96 0x6bc0f3853102a7)))) (q (q (q (w 0x152c0a78239031a 0x55c2b5414f8276 0x55e298813306d6 0x6bc0ab416f82de) (w 0x53c29b801102de 0x4ee2a5814b0276 0x920a5c1e70451 0x166431c414f852e)) (q (w 0x8ec2124157841a 0x5be07e8091044a 0x179c2bf80bd0eb5 0x105c1b181df02de) (w 0x85c02880570022 0x11e4134826b047a 0xd205ec0110cb6 0x43c2944035855a))) (q (q (w 0x9ec030410f8a22 0x5be16e854c80c3 0xf020b8c5e70a51 0xe0a0bec011037a) (w 0x15c416b414d829a 0x6361ac864c8303 0xecc0c7c12d0d99 0x1bc08441918d8a)) (q (w 0x656372810c8327 0x18e20b9c1730749 0x107439641998836 0x69e20e8298833b) (w 0xec20abc41b02ad 0x47c00a41918322 0x47e0038140802b 0x4a20a0c01104d1))))) (q (q (q (q (w 0xac06541298836 0x32e2d680d48057 0x9c1e7834f0795 0x3c2013c6bd0746) (w 0x3cc08640d581de 0x9c3b940ef8216 0x1464124853c81e3 0x1adc1a840f38a46)) (q (w 0x440a541ab869a 0x36400d80088297 0x13fc334401b8aee 0x45428241ad862a) (w 0x71c27541158a3a 0xc40c18082835f 0xb52041c2250446 0x442ae41838df2))) (q (q (w 0x72600884828367 0x179a0e5c0110c81 0x14417941d38126 0x75e10c850e83ab) (w 0x13e20ecc1bd077d 0x1d2c21241db8432 0x77e10a82170cf2 0xa20f2c08f03c9)) (q (w 0x9a014c27704da 0x44c28e40278c46 0xdc429c41138a22 0x58e0b1857883e7) (w 0x1a042c180970ce9 0x1dca0fac5db020a 0x2aa0fdc3a10c3a 0x16b435041fd861a)))) (q (q (q (w 0x15f20ffc54d0a96 0x71c3a14201876e 0x15343a3854e838f 0xc4c0fe421d8a6e) (w 0x9fc00f829a83fb 0x89e001870e803f 0x1aa2114c6330725 0x13441cd838907aa)) (q (w 0x8fe120803b0d86 0xaf411f82890acd 0x11dc27183bd042e 0x105c23d86c3099e) (w 0x4a4120803b0616 0xd4327403b8736 0x8fe1ad870c806b 0x2fc2f38069067d))) (q (q (w 0x11205fc57d0946 0xe434740458ef2 0xe4375424385ae 0x6c208dc2810236) (w 0x1d320c1c3d10306 0xa742ab4045808a 0xd3423882328493 0x16f41c4829d02b2)) (q (w 0xbdc1ef42338736 0x131c192845303c6 0xeec1cf835f098a 0xbc0078189028a) (w 0x15a437a86af050a 0xaec1f285cb0906 0x3fa017c37100ee 0x2ec165402b8056)))))))) (q (q (q (q (q (q (q (w 0x1ac40d0822280ef 0x15ec2f340bb83ce 0x11ac06f40ff89f6 0x22c28841898422) (w 0x93e008826483c7 0x50c0f382150105 0x50e008826a8107 0x99a128c0110779)) (q (w 0x442bf42538022 0x95e008836e84ab 0x13d2131c01109ad 0x442b542658022) (w 0x9a6008873e84cf 0x1aba135c01109dd 0x442db426f8022 0x70e00881c284ff))) (q (q (w 0x17a2141c01106d5 0x442b142858022 0x28e00880a28513 0x39a091c0110245) (w 0x440b840e78022 0x32e00880ca82e3 0x1482035c01100d5 0x440e9428b8022)) (q (w 0x6be00881ae83a7 0x71a146c0110e89 0x4401d41c78022 0x76600881d88077) (w 0x2fa100c0110401 0x4401740bf8022 0x1de0088076805f 0x7fa008c01101fd)))) (q (q (q (w 0x86402640ff8e42 0xc0bc8684851f 0xa460f3825482f3 0x40e0e483710205) (w 0x1d42149c2670a71 0x1dbc29c41c18382 0xa5e26c8308852b 0x3d214cc1590c59)) (q (w 0xb441da429b8472 0xb9c37d806d0df2 0x15a40e441b18362 0x144410c828c8553) (w 0x12dc0578308851b 0x85c225842b09b2 0x6e43a940af842a 0xaee16f84e4856f))) (q (q (w 0xaf617a830b0395 0x1992063c0c70295 0xdc02542bf81ba 0xb160da80f4806f) (w 0xa140d983ff00d5 0x40a035c1e705f2 0x9e401b42c78736 0xb2e3b785068593)) (q (w 0xb2c024876f0a55 0x4414484fc8597 0x2940f586990eb2 0xde41fc82a30426) (w 0xc04d80850596 0x4609284750142 0xfe4151866f01d5 0x4429886830513))))) (q (q (q (q (w 0x5c001809b0222 0xd1c16680250142 0x26c31b82d70682 0xbbc18984610862) (w 0x6042e7830104e6 0x4603980a10032 0x536001814d0511 0x10b40bf812d03d5)) (q (w 0x43414542898c5a 0xa8c10980a501aa 0x1dbc2a840a587f2 0xa24052837902fa) (w 0x133423a814d0a62 0x37c040812508f6 0xc4c00882e70c22 0xc180843104e6))) (q (q (w 0x173c16c8461002e 0x18dc16b8341068e 0x28400c81810136 0x46039830500e6) (w 0x5e1788085006d 0xab418680250b0d 0xc14180818d0682 0x1cc2a78431059a)) (q (w 0x14dc14c826a8137 0xd1c156854b02ae 0x26c14e8073010a 0x144410c8073060a) (w 0x28603983048137 0x26405082af0011 0x26e008809b00e6 0x26c16b8279002d)))) (q (q (q (w 0x1ce0398008802f 0xb5c05083470209 0x42c00880730032 0x42c32e4073802e) (w 0x1cc17880850592 0x9a008c0170022 0x4cc137401789e6 0x1ce1788584804f)) (q (w 0x9040cc80830c75 0x2860c286728137 0xab430b864b0721 0x3560fb81ea814b) (w 0x1ca42f2867d025d 0x45c13f414d82ee 0x1640298324822f 0x1660fd820280a7))) (q (q (w 0x126a0abc17b0971 0xa7c198833f0c42 0x16602c80f082f7 0x3c61b680b50299) (w 0x109a01fc03f01d9 0x17d4108813f026a 0x82419640ed8126 0x4c40c4417d84ce)) (q (w 0xdc42a840eb81d6 0x45e10c81168303 0x5320fbc5b90a61 0xabc38f401b8036) (w 0x80e05a81d283f7 0x5a2104c1e90421 0xa843848387030e 0x61e15486f482d3)))))) (q (q (q (q (q (w 0x8920b3c2a502cd 0x22018c2230062 0x89606785830b02 0x160c00480970c85) (w 0x454088810b019e 0xbe0178102819f 0x14c2137c5d30a61 0x4cc0c440338066)) (q (w 0x9fe07982848313 0xa42144c6810a61 0x14c2145c28504be 0x814111429183a2) (w 0x14c21281df02b6 0x117c10b821504be 0x3400782668533 0xa7e0f38210801b))) (q (q (w 0x14c2150c7290a61 0xf5c10842a38bca 0x1472152c1330bee 0x3c429842a986b6) (w 0x5360a6853081e3 0x14c2157c1230a7d 0x15842a242c98db6 0x20e12e80828597)) (q (w 0x86c05642d1841a 0x86e049829e815b 0x14dc04982d10179 0x11ac09584650a7e) (w 0x11e404d40bd81be 0x26e09584650102 0x6c214fc1b50889 0x6c617381d10e02)))) (q (q (q (w 0x1e0a0e8c15f0445 0xb462a585450e42 0x1b9417880fd006d 0x9ec05a80b70a3a) (w 0x57c1ce8388816f 0xe243a7815081fb 0x132426e83090442 0x16ec11d823d0856)) (q (w 0x4f40c3415f824a 0x13409c815f028a 0x7c004413d86e2 0x1f40aa82e104ee) (w 0xcbc05580b103fa 0xca401081fb0022 0xbc4097853f054e 0x1dac01e80b7069a))) (q (q (w 0x125c08582a9032a 0x444086810f0096 0x4607c80b501ee 0x50a010c0930401) (w 0x28a01ec217038a 0x28e29b85450126 0x12e4381818b0089 0x1e043a640458dd2)) (q (w 0x26c2a940ab8742 0x161c322840c8163 0xf6c1ef83e105e2 0x3de1ad810c816f) (w 0x65a07cc3990399 0x1a1c342414385e2 0x4cc108414585ae 0x60e173818282ab))))) (q (q (q (q (w 0x5920c3c2c7005d 0x84402a81e903c2 0x5920c5c125085e 0x7a40f0818704fa) (w 0xa54108829306f6 0x11d421785390266 0x5e40044187824a 0x1c440a841958b02)) (q (w 0x4942dd83df05e2 0x65e0f380b682a3 0x14c20bbc1770a61 0x67c0bf41c5839e) (w 0x5d60ba853082ff 0x14c20e7c4e90a61 0x67c31241fd8cca 0x4de09b85308403))) (q (q (w 0x14c211dc6d90a61 0x6a4298423d8dda 0x18e0cf80628353 0x11201ac19f0069) (w 0xacc2984045833e 0xa4e0cf842c84fb 0x36a153c4630a61 0x1c2c29840db833e)) (q (w 0xb5e36785308567 0x14c2044c0890a61 0x67c0d742dd8d8e 0x6e00d8530835f) (w 0x14c20cfc19f038d 0x7d429841c78e7a 0x89e113853083eb 0x14c216fc6d30a61)))) (q (q (q (w 0x27c29842e18dba 0xb8e2c48530813f 0x14c20bcc1790a61 0x1dfc29842bf857e) (w 0x3ae075853085d3 0x14c20c1c1830a61 0x5142984195832a 0x6c60d88530828b)) (q (w 0xa12175c1590d21 0x4c40fb42ed89ee 0x37c23586b10272 0x89608c822483ef) (w 0xbbe0ca85830eed 0x109a14fc159053d 0x79414c42f3812a 0x2406681148533))) (q (q (w 0x336085858303ea 0xdb405a86f70595 0x7d606f85750a52 0x7d41c280bd0a51) (w 0xa2c00882ca817b 0x3a429b85290126 0x122a008c0bd021a 0x20c28880f5044a)) (q (w 0xd8c29b81f70432 0x2f61c2801101be 0x2d4042828b0a6d 0x42c0088105020e) (w 0x8641064011817a 0x2f628881e30a6e 0x8440f280950d4d 0x83611081e38266))))))) (q (q (q (q (q (q (w 0x2862bc802d0141 0x7c405081e703c5 0x6f4391803d00be 0x11ac22f808108f2) (w 0x441c2854d01be 0x78e04a83248143 0x6140b6806708ad 0x82c107802d0016)) (q (w 0x93c09985790d62 0x1f4004400b837a 0x8c00f80430166 0xf9c067827700c6) (w 0x94416c837907f2 0xe4c1cc83a903b2 0x6f4085857902b2 0x86428883a70c6e))) (q (q (w 0x11e41c2800b0426 0x11ac22f8081099a 0x4405082b101be 0x78c212401f8a9a) (w 0x79c0f2815b0422 0x2c10b82150a6e 0xe140998579005a 0xa643584023837a)) (q (w 0x14ec09985410087 0x117c04084790046 0x4406f836308d6 0x842008c01f0142) (w 0x109409981e503c6 0x854018822302b6 0x79c005825f042e 0x7e04d854e8017)))) (q (q (q (w 0x8e29b8011070a 0x145407a822501e5 0x7dc04d80830432 0x8c008821c80c7) (w 0x1ac06285288047 0x3ba033c54f0a8a 0xe640cd812906a6 0x56405a83930452)) (q (w 0x153c12086a9050a 0x8c008853703ce 0x153c12082ec80d7 0x42c008806b0a6e) (w 0xc419240118046 0x77c10881e5012a 0xb341d3814e8047 0x37c1b1806280d7))) (q (q (w 0xc940b080c680c7 0x8440ef81e5012a 0x117c2a481330d62 0x1f60f380df08d6) (w 0x1094108806503c5 0x85414280310342 0x90435481b70372 0xd403e86190332)) (q (w 0x7d429b81e700c6 0x11e4008838500d6 0x37c1b1846b0102 0x7c410b820c80c7) (w 0x117c07a81390af2 0x442032c0df08d6 0x60a041c10b05de 0x20e041809b8522))))) (q (q (q (q (w 0x1bba033c0670a6d 0x4040c4401d803a 0x79c03e8241050a 0x1ac01a80670a6e) (w 0xd600880630106 0x96411c83e90dc1 0x5643bc8223038a 0x188c1d084b90c26)) (q (w 0xe1406f8363003e 0x18e008853703ce 0x90414280fb0a51 0x44414880ab0a9e) (w 0x1f600880630a6e 0x4403e805900cd 0x7c29b4067806a 0xd41c2806300b2))) (q (q (w 0x33405e401f8022 0x5e400f80df08d6 0x10ea00fc01100ce 0x23c04a80c90002) (w 0xd8c12a82690062 0x24c0aa400181be 0x79402981de80b3 0x18e2a181330d62)) (q (w 0x19ec0f282f30421 0x186410a81610342 0x79c03181990d52 0x11ac22f808108f2) (w 0x11401a853701be 0x10a008c01f0022 0x4429b853f0266 0x7c06f836308d6)))) (q (q (q (w 0x2ec23b4011806a 0x90423d846b06c6 0x42408e8420803f 0x4404980ea806b) (w 0x6ac01c846c8087 0x10c05a8131000e 0x79c294836d0436 0x37c23585750a6e)) (q (w 0xe405185288073 0x3b4060828a8073 0x79c06f846b0126 0xec13080008087) (w 0xf8c021852d0482 0x1db409584bb01fa 0xdc41ef82fd07b6 0xee0f381250b76))) (q (q (w 0xec2a780f7016d 0x79c074876d0a8a 0x152c29b810d06e2 0x4409285bb0072) (w 0x42400c811a8073 0x564121814b016a 0x16ec0cb403b838e 0x8540e04045824a)) (q (w 0xd6c15480410242 0x11e42a685ad008a 0x4942dd81e70102 0x10629b83fb0022) (w 0x1042a586e30a89 0x79c00881250b76 0x34c13f40418a6e 0xa740a14045816a)))))) (q (q (q (q (q (w 0x16b40ff812907be 0x16ec022850d0a9e 0x4409584bb024a 0x10429b81e70072) (w 0xe4008803a808b 0x2c201dc0450a6e 0x104022803b01fe 0x4409584bb0a6e)) (q (w 0x2d4042828a8077 0x1160858107020a 0xe401d80638a6e 0x112c0f482968073) (w 0x974358403b82ca 0x79c0a9813302c6 0xf7c0f781ca80cf 0x23c338832302ca))) (q (q (w 0x4cc20a837b012a 0xa5429c853b030e 0x11d406f845f03e6 0xe400881250b76) (w 0x11e4005855080fb 0xd8c235845f0102 0x1f401c801101be 0x117c03e80670082)) (q (w 0x2e01c80df08d6 0x7c12081330045 0x1f40f380670aa6 0x11ac1b180390016) (w 0x2e00880df08be 0x8e0c6859f0c21 0xe630c829f0d51 0x1060ae81b70af1)))) (q (q (q (w 0x2ba03ec0110a95 0xd8c1b8815f03a2 0x4ac25d847501be 0x85c09285bb03ce) (w 0x2c1fd83b90107 0x1f629b807d03ee 0x11ac35881a50271 0x28629b807d01be)) (q (w 0x194192825d0061 0x8440ef809503ca 0xd8c235845f0266 0x284018c1e701be) (w 0x14a2032c07d0a6e 0x37c23585f5008a 0x20c29b81e700ca 0xfec00583b90a6e))) (q (q (w 0x5aa022c0110a96 0x952032c271035a 0x4d4213809103d2 0x49c21284b706fa) (w 0x94c1228247067a 0x49423a808108f2 0x3b40df855a80fb 0x24c17e800d0056)) (q (w 0x15d41ed83df0dc6 0x4942dd80df08d6 0xe4041402b808e 0x11e40cc813c8073) (w 0xe409584bb0102 0xee429b81e70162 0xe600880450016 0x94c09c8245056d))))) (w 0x49423a808108f2 0x107 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27203044816361169273208860),(5,1966266),(6,876551),(8,1925306),(9,1139543211373093022),(10,72845750386416459283898513),(11,132506923409588),(13,8670866033784344625198),(14,61661895242363033078603911),(15,1950127362088042543),(16,14630453279),(17,9335133493865161023688),(18,139104395919438),(19,3221610538),(20,1085484072322039984),(21,309517352202842834770602483729),(23,4575274454475914690598),(24,32439418609696),(25,129204227285038),(26,725166961517011083),(27,5503500310),(28,12482625568),(29,61479310088792000937258660280739889158),(30,175929444081696),(31,61964384938171274156474513),(32,166033436827693),(33,4316803849817520594962),(34,2072762),(37,428),(38,4026990624),(41,213860313587730),(44,170427658133535),(46,8855378505021028368545),(47,62126165450784),(48,188022595903510),(49,12483551265),(50,9335151512112833700045),(51,1396281917921779759),(53,139104396075215),(54,1085497266461343889),(55,103366643605651),(57,8634062628074497851475),(58,103366643761299),(59,481935193277063238),(61,14161445043),(62,309518863360108340360257986570),(64,413),(65,309518863360108344209354047520),(67,1139542662825083061),(68,1139543212647997486),(77,132505043869742),(79,1085497817961938990),(82,1135039063265075407),(84,9335137990317962666160),(86,7969808679346547925142),(92,119857236664347),(95,409868250168680467),(97,1824007878944710662),(101,15704326182),(106,139102986330258),(109,8633923006042299793455),(111,432),(114,8634071641874446803144),(115,58829979648079),(120,10552596058881720057887),(122,4026925088),(124,1139525618113151085),(126,13356005718149585920045),(129,7248633898),(134,10604478497),(135,10604445729),(136,10604380193),(137,10470228001),(138,10470162465),(139,175925014765585),(143,1058448727440834699),(145,5906227222),(146,420),(149,416),(155,765704855117422638),(156,3758489632),(157,1917101),(159,1819518574713471015),(160,175925887369248),(162,113813010858030),(164,8634058125027646300298),(166,129205166882862),(168,8080367517457847828522),(171,1139543212647997579),(178,32340684347767820887670790),(179,13355924648407215857675),(180,60149737269758787654810196241998233606),(183,131955220938833),(184,86863566290966),(185,132506923262125),(186,102815813951534),(187,129205167022126),(189,57490956737350261265729682744662966278),(190,1540289901936295987),(191,1053936882281431087),(192,131957099724899),(197,32340499862311035881119766),(198,139102919450829),(199,139100771688618),(200,1080994218401956027),(201,846779544954421395),(202,1058433884033695790),(206,1441214007192444960),(207,1080943079164600352),(211,11806479219253095694365),(212,96767157788718),(215,1080943079433035808),(216,623994626214471999547338006574),(217,6174760986),(225,175924612169745),(226,132503030800430),(227,1053962173465051182),(228,424),(230,1139540462124204220),(231,11409891374),(233,2147737626),(234,3357681263620020305951),(235,119856968712249),(236,1657386792527724591),(237,83572547854352),(249,128655343509562),(252,132505379922118),(253,14698537099),(254,102814673100846),(255,1630441619681263690),(256,76473192009122788559372335),(257,10402136095),(260,170426852622355),(275,12550496302),(277,130307833077937),(281,7708211984171665776226566818062434),(285,8670951612624504176686),(286,6936818029517639565358),(287,1139531115805499549),(292,13893181515),(299,3357676760020258701343),(305,481935743771099215),(306,6107627599),(307,7181221926),(309,7181254698),(310,132505379938511),(311,129205167063086),(318,129207314243630),(321,7181295663),(322,4027015194),(324,132502560841774),(326,11879514144),(327,4026794009),(328,132503030603822),(329,8633918497493259206703),(333,12683968544),(336,129205167005742),(337,102815948292142),(338,13209264918295558348822),(339,96768298631214),(341,1085496717511073962),(343,13825146902),(345,129758144192558),(346,995415378242396298),(349,132505849684173),(350,6577430613),(351,102815008645166),(354,11878760480),(355,68727060914218),(356,129206173786158),(359,1504246261309063238),(360,1558374128562061338),(363,139103992913966),(366,851283145722650670),(367,1135039063264813102),(368,1058448726903808046),(369,132503701921838),(372,129205166719022),(373,1058465773025050667),(381,134702725243050),(391,8634062628074497917066),(402,213856219643910),(405,188022394503190),(406,188021991850006),(413,103366643884202),(415,1558295504352788506),(417,1135039612953428137),(426,138553096110173),(435,1441214006924009504),(438,157232310509594),(446,13283268083316703952934),(453,132505044328583),(455,1067482318263410859),(527,16443138194),(528,10201784459),(529,218254266155014),(530,213308745809960),(532,224851335921670),(535,3449143),(538,15771852939),(542,3318043),(543,3383583),(546,11812552750),(550,3186987),(558,3481903),(559,3547439),(565,3547447),(570,3449191),(573,3547457),(578,3383631),(587,3514711),(593,3514715),(604,139104396075178),(605,3416427),(607,14832836815),(616,3481963),(626,120410483581133),(633,132506923425997),(646,138554573144173),(684,2629919),(685,68722698223645),(687,129206509478033),(692,3481959),(697,1135039612953682121),(698,3547423),(700,166029477404714),(705,87971601784967),(706,8634062630277010899082),(711,139104396075210),(712,1139513522008596634),(715,747805852612901954708832616486),(720,102815075917963),(723,102815008776326),(725,128653464461342),(726,1917027),(733,3449203),(734,13356005721448725102666),(736,11812519982),(737,990912328639144083),(738,120409073909919),(740,1918659564040838266886),(750,102815075917981),(757,109412145684615),(765,1441214006319906841),(772,1135039063264952522),(783,132506990485703),(790,102815746965650),(794,8634067138824843673804),(795,14564294809),(808,13893156939),(812,9298244509316899528908),(815,132505044304017),(816,119310971953286),(824,1360149213027319846),(828,213308745850927),(829,222104838873135),(830,102816485294234),(831,1139531114798727325),(836,120960977551507),(838,120411087610010),(839,1053962173465280650),(850,98416425255046),(851,6125438744705404038538038238920710),(853,114912857038895),(854,164380478373928),(863,13825720367),(864,16912711741),(869,102816753819818),(874,806231754809622662),(879,139104060137653),(881,203416832532530),(885,1053962173465305226),(889,87421443252359),(894,1053962173464789126),(906,113260301443102),(907,1139513522210095258),(912,119860592730187),(913,62126433886240),(914,170428060712991),(917,13825605679),(919,87421510426759),(925,8634058125025498710151),(932,222654258995218),(937,108202993367563175813513254),(938,234214121812516882),(943,10604445719),(947,1080977170870698031),(951,196819762872367),(961,190221619118106)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2512264,get4 s2512264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2512264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x854048c2170ea5 0x14f409980410106 0x2c1dc853903e6 0x49423a80df08be) (w 0x7a050c011008a 0x28403385530062 0x37c22f846b0072 0x32200fc011008a)) (q (w 0x99c142813f087a 0x9ec12080430002 0xf7c29f82fd02ce 0x3a40d880fd07b6) (w 0x43408883710dc6 0x42c00580630a9e 0x4942dd801f0a96 0x44022812b0976))) (q (q (w 0x14dc033853703ce 0x152c06f845f08d6 0xaec32c40018022 0x4610f80008017) (w 0x35200fc2e90001 0xab41644031868a 0x3c429340398002 0xc431640438002)) (q (w 0x102c2e140318002 0x4018807500f2 0x2409b812e8063 0x40bb82cf02de) (w 0x10fc242804304f6 0x38c0da814108f2 0x8dc11c824d05ba 0xa740868031045e)))) (q (q (q (w 0x9f41cb82d70cfe 0xe40bb82b305be 0x53400040318002 0x11628681028087) (w 0x8dc0fe807b0b09 0x9aa031c0010cfa 0xc4011854b0492 0x1142a5402382b2)) (q (w 0x5640188023008b 0x19e12680008047 0x203ac24b0001 0x38c000407b82ee) (w 0x28e06b80008143 0x2055c0e10001 0x34400040af81ba 0x2ce06c80008163))) (q (q (w 0x205bc22f0001 0x8c400040bb846a 0x30611b8000817b 0x2062c01102d9) (w 0x8b400040c782ea 0x3362d380008193 0x2067c2fb0001 0x80400040d183fa)) (q (w 0x3562d0800081a7 0x206bc23b0001 0x1b7c00040d98546 0x38633f800081bb) (w 0x2071c6cb0001 0x442cb40e9847a 0x3b638b800081d7 0x2077c5dd0001))))) (q (q (q (q (w 0xcec00040f38526 0x3ee2e2800081ef 0x206dc0db0001 0x9bc00040898112) (w 0x3fe150800081fb 0x2037c06f0001 0x6440004101823e 0x46e0c980008207)) (q (w 0x208ec62d0001 0x63c000411f82e6 0x6e00d80008243 0x2093c2270001) (w 0x8cc000412985c2 0x4d633e80008257 0x209bc2e30001 0x8fc000413d857e))) (q (q (w 0x50e0ab8000827f 0x5a2078c0f10001 0x1644000414b8022 0x46008802a8003) (w 0x9ec05a80730659 0x14a429f836d0126 0x12c24b80df0aea 0x8e01180c70062)) (q (w 0xb1c14e813f0a9d 0x15342a5810d04d6 0x8e01881590046 0x374015c1cf025d) (w 0x1ce090818d0206 0x1cc063c20300c5 0x1ce29480e1021a 0x2d409a80d90055)))) (q (q (q (w 0x8c06f857506da 0x37614e814481b3 0x14bc29583710b7a 0x72426880d90a5a) (w 0x366018802300e6 0x8c06c80c70a51 0xdc409540c78062 0x152c086854f0146)) (q (w 0x8c03980c70a9a 0x2040e484e709a2 0x139413b40238062 0x542018c26d0716) (w 0x502039c54b0b5a 0x4d401540c788f6 0xa2408840d9826e 0x40e011807b01c3))) (q (q (w 0x1c540a0855901e1 0xcbc31b875f0656 0x33c071849907f2 0x1ec11c825b018e) (w 0x18dc3af82ae818f 0x2dc20f83f9065e 0x11140da80c701ee 0x27c02180a30142)) (q (w 0xaac1c981030112 0x8c09b807b0072 0xc413686608073 0x1ca009c0130d1a) (w 0x32a018c0bd03ba 0xf341bc85c10262 0x6d414d803080e7 0x2c13a83b500e6)))))) (q (q (q (q (q (w 0x4dc06c81590026 0x14a2005c0230072 0x2c009c0b503a6 0x2e011809b0222) (w 0xf3434482c30c69 0x4bc0e283810152 0xa9a018c0bd01da 0xbfc01880050686)) (q (w 0x344187858500f2 0x8e41628031826e 0x16141878079017a 0xe4005802301a2) (w 0xa4401840138026 0x4c08681110146 0x2e01180390016 0x35a009c73b0b81))) (q (q (w 0x6140a04023886a 0x8c06880d68063 0xe60ac80dc8047 0x157c00f801d0055) (w 0x3c200ec03300f6 0x7e29480df0aea 0x2d405c81dd0001 0x62a2836d0dc6)) (q (w 0x4022803903fd 0x13442ba854b0a52 0x37c09285bb0392 0x52a000c00b003e) (w 0x14402b80bf0b5a 0x1344000853f0e42 0x14a400f854b0392 0x442000c00b0a8a)))) (q (q (q (w 0x42c087810d003a 0x600580230002 0x1a3c13c82f9006d 0xb6c0ea401d824e) (w 0x39c0918257050e 0x7429f872104f6 0x151404980010a96 0x6005854d0a52)) (q (w 0x1ec00080e1003d 0x941978020803b 0x400582cd0a52 0x12d400780c2803f) (w 0x81c1be837702e2 0x11c03e8011040a 0x11ec2b481c30b5a 0x152c28280df0392))) (q (q (w 0x7c29485450a9e 0x7404d83b90016 0x404d81110002 0x24c24b80608003) (w 0x151429f85290096 0x1bf2000c00b0002 0x2e093868f0bd6 0x39415c82c30825)) (q (w 0x732007c6eb05a6 0x4c375800f0456 0x160c066400f8dfa 0x42c0778113020a) (w 0x2c09481948023 0x2ac021400b820e 0xa3c28840138002 0x2407480970472))))) (q (q (q (q (w 0x1cbc14681a8803b 0x2ac0fd8109003a 0xbc40be401d8002 0x4f40ac81510b0a) (w 0x152c05580630b5a 0x12c24b853f04f6 0x4e000801d0026 0x42402181490d1d)) (q (w 0x2bc007401d824e 0x17416a400f8002 0x3fc07e806b05ae 0x324007401b8036) (w 0x2c093801b038e 0x6ca007c001003a 0x2d42a2800f06aa 0x4009801d0162))) (q (q (w 0xa1c15e817a801f 0x128c04a808b011e 0x16b401b807704c6 0xbe4132854b0096) (w 0x14fc13d85450046 0x3e009800f0037 0x3c08580fb0001 0x42c005801a8027)) (q (w 0x6000800f0026 0x3aa005c1bd0af1 0x15e401e81850d5a 0x4e35380f4801f) (w 0x6e0e4845d0015 0x82a00ec44d0189 0x3aa00fc1e1042a 0x115433d80f5048e)))) (q (q (q (w 0xa7405f84230e92 0x2942af85470c12 0xe143b38055009e 0x14b402485090aaa) (w 0x20a010c1c908ba 0x6042a880410122 0xae0ac80c08047 0xaa019c1330001)) (q (w 0xcc108867103ba 0x10bc0e4845d0126 0x15342948001024a 0xbe01782668057) (w 0x4092842f00b1 0xdf40a387248067 0x4a01cc13306ea 0x15419282170cf2))) (q (q (w 0x7840f4845d009e 0x724049820f0066 0x40998125085e 0x197c29f40138a52) (w 0xf5c01b82790222 0x16c3a484b50072 0x15a4217821103d2 0x409981c9024a)) (q (w 0xac00980930772 0x43c31b8014807b 0x4bc00b8111021a 0xb9c0884015823e) (w 0x99c293827905aa 0x4cc00a852b0506 0xac0008013007a 0x5e0ac8134802b))))))) (q (q (q (q (q (q (w 0x5401981dd01d9 0x6c09980208057 0x7b4015813502b2 0x1092010c001002a) (w 0x3c391401d803a 0x14b4007c133037a 0x11e400a81ed0042 0x40e4845d0102)) (q (w 0x19c0434021870a 0xdec049818a8057 0x4cc0e485690ede 0xf4027801c807b) (w 0xd9c10b8671030a 0x117404084790e46 0x155200ec1330392 0x4cc015801d0046))) (q (q (w 0x7242b4845d03da 0x84403483de803b 0x19c4006816503d2 0x16ac099876f06f6) (w 0x7b400e852d0a56 0x10bc0e4856908ba 0x401081250b76 0x8e40a0401d802a)) (q (w 0x56401981dd0176 0x40408479004e 0xcc0f485c88043 0x13c02a801503da) (w 0x401081b70372 0x8e04682088043 0x5e0008017004d 0xce03682e7071d)))) (q (q (q (w 0x14c0f4808f0421 0x13f409a80330a4e 0x5c0da81bb0cf2 0x4cc00e801503da) (w 0x840008125085e 0xce30f81f88043 0xe41b880310189 0x108c2148455096e)) (q (w 0x4cc1dc802300aa 0x11e40138529005a 0x10bc0e485690102 0x9e00e8001024a) (w 0x10bc0f680230ea9 0x1d4a011c133024a 0x8c2d581b9036e 0xee400a81ed004e))) (q (q (w 0x840e48569003a 0x5200ec0010266 0x9843924017802e 0x40998125085e) (w 0x18dc0564021803a 0x43403a807f007e 0x10bc10780850ebe 0x6ec130812509fa)) (q (w 0x5400080210266 0x5600b801d0216 0x9da00bc2a50659 0xb0415a83190066) (w 0x324209840f068a 0x12e41d081430b1e 0x4e40a3803a803b 0x1dbc2dd800d0346))))) (q (q (q (q (w 0xbc0ae812508ea 0x37c2358133003e 0x7e35f8000801b 0x12c2518651067d) (w 0x151417c803704f2 0x5404980b50146 0x14a4009810d003e 0x5636a80d28027)) (q (w 0x37c23d85fb0a21 0x140f580d2803f 0xd400440218006 0x1c00a4023820a) (w 0x8400980010046 0x7c2a640158002 0x400a80cd0de6 0x2c2a640158026))) (q (q (w 0x117c000811d02b2 0x8e408d400b81be 0x11ec005854d033a 0x2e009800101be) (w 0x6a00ac02b0029 0x2bc055854d05d6 0x4c00080150016 0x5fa00ac0010e56)) (q (w 0x3cc08e81eb025a 0x153436087228037 0x4c000800b0162 0x3e40ec4015802a) (w 0x7e00082d905ca 0xb4c14e878303ad 0x1c8c02f8239003e 0x4c00086f30a9a)))) (q (q (q (w 0x204266804b0946 0x117c23d800e803f 0x4ec06d400f81be 0x3c1c2802b03d6) (w 0x67c0d781f10472 0x3340598015003e 0x2d400980ab0a9a 0x146a007c0010016)) (q (w 0xd540d98549034e 0x37c23d854d001e 0x2c05a80ab0162 0x4a005c0130002) (w 0x3e005810b020a 0x45408986f30199 0x2c009800f0162 0x4c08080088017))) (q (q (w 0x42404280168013 0x49424b846b08ea 0x413d804b01be 0x76a007c53f0026) (w 0xa413982810cbe 0x1340a081b50376 0x404b806f0472 0x11ec005800f0026)) (q (w 0x24279810901be 0x26009800b001e 0x11ec28281170a21 0x26400c865f01be) (w 0x4c00080090212 0x34a004c00b001e 0x9200ac0010d4a 0x5406a8421014e)))))) (q (q (q (w 0x2c00782cd0026 0x5600981090012 0x153c28e86ab0ab5 0x15cc08c828105aa) (w 0x3ca00bc09d020a 0x400b800700e2 0x3c004800b002a 0x1e00981090026)) (q (w 0x1c00180050035 0x1512001c0010012 0x74002c3550366 0x2ac05880b50016) (w 0x32003c0130006 0xb42004c51306e2 0x2d4003804b0946 0x1e00980030156))) (q (w 0x18dc11c828f0011 0xfb425f80650822 0xfec00e802507e2 0x2c00282cd0002) (w 0xc05580b1016a 0x4c00880070026 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h31 h32 h48 h55 h59 h60 h61 h95 h96 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u124 := (R (R (R Z4139 u48 48) u60 60) u112 112)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u51 := (R (R (R Z4135 u48 48) u112 112) u115 115)
  have u57 := (R (R (R Z4138 u48 48) u112 112) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2512264 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1331 82),(R Z3199 u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z506 u66 66),(R (R (R Z1796 u97 97) u107 107) u115 115),Z3635,(R Z506 u66 66)⟩,⟨(R (R Z771 u71 71) u95 95),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3902,(R (R Z771 u71 71) u95 95)⟩,⟨(R Z1074 u81 81),(R u124 Z2691 124),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z184,Z1452,Z3318,Z184⟩,⟨(R (R Z564 u91 91) u107 107),Z1866,Z3738,(R (R Z564 u91 91) u107 107)⟩,⟨(R (R Z827 u96 96) u112 112),(R u43 Z2183 43),Z3957,(R (R Z827 u96 96) u112 112)⟩,⟨Z1130,Z2781,Z1130,Z1130⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1504 32),Z3462,(R Z296 u66 66)⟩,⟨Z632,(R u98 Z1936 98),Z3808,Z632⟩,⟨(R u18 Z974 18),Z2307,Z4110,(R u18 Z974 18)⟩,⟨(R u32 Z1197 32),(R Z2884 u55 55),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R Z402 u71 71),(R u32 Z1623 32),Z3572,(R Z402 u71 71)⟩,⟨Z660,Z2041,Z3861,Z660⟩,⟨Z1037,(R Z2377 u112 112),Z1037,Z1037⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2965,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u27 Z1355 27),Z3222,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u43 Z519 43),(R u34 Z1811 34),Z3683,(R u43 Z519 43)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z2125 34),Z3914,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1089 18),(R (R Z2722 u55 55) u61 61),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u61 61),Z3327,Z194⟩,⟨Z612,Z1881,Z3786,Z612⟩,⟨(R u82 Z906 82),(R (R u43 Z2193 43) u59 59),(R (R Z3972 u48 48) u112 112),(R u82 Z906 82)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2788,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u7 Z308 7),(R u32 Z1516 32),Z3489,(R u7 Z308 7)⟩,⟨Z640,(R u98 Z1948 98),Z3817,Z640⟩,⟨(R u82 Z997 82),(R (R Z2323 u111 111) u125 125),Z4132,(R u82 Z997 82)⟩,⟨Z1211,Z2904,Z1211,Z1211⟩⟩,⟨⟨(R u1 Z421 1),(R u32 (R Z1630 u31 31) 32),Z3578,(R u1 Z421 1)⟩,⟨Z671,Z2053,Z3875,Z671⟩,⟨(R Z1044 u17 17),(R u63 Z2398 63),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u124 Z3004 124),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z3226 u125 125) u128 128),(R u1 Z103 1)⟩,⟨(R u27 Z529 27),(R u98 Z1829 98),Z3718,(R u27 Z529 27)⟩,⟨(R u32 Z785 32),(R u98 Z2151 98),(R (R Z3931 u48 48) u112 112),(R u32 Z785 32)⟩,⟨(R u82 Z1109 82),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1496 u95 95) u125 125),Z3335,(R u1 Z211 1)⟩,⟨Z616,Z1894,Z3794,Z616⟩,⟨Z917,(R (R Z2249 u48 48) u60 60),(R (R Z4025 u48 48) u112 112),Z917⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2800 u114 114),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z315 7),Z1536,Z3496,(R u7 Z315 7)⟩,⟨Z647,(R (R Z2006 u71 71) u111 111),Z3830,Z647⟩,⟨(R u82 Z1008 82),(R (R Z2328 u111 111) u125 125),Z4158,(R u82 Z1008 82)⟩,⟨Z1218,(R (R Z2910 u119 119) u128 128),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1735 98),Z3594,(R u65 Z446 65)⟩,⟨Z720,Z2064,Z3883,Z720⟩,⟨Z1053,(R u57 (R u51 Z2499 51) 57),Z1053,Z1053⟩,⟨(R u18 Z1299 18),(R u124 (R u123 Z3105 123) 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u32 (R u27 Z1400 27) 32),(R u63 Z3266 63),(R u65 Z129 65)⟩,⟨Z543,(R u98 Z1840 98),Z3724,Z543⟩,⟨Z804,(R u98 Z2160 98),Z3945,Z804⟩,⟨(R u82 Z1120 82),Z2753,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,Z3445,(R u65 Z239 65)⟩,⟨Z622,(R Z1903 u97 97),Z3801,Z622⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R Z2297 u61 61),Z4060,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R u32 Z1187 32),Z2859,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u7 Z319 7),(R Z1548 u96 96),Z3538,(R u7 Z319 7)⟩,⟨Z656,Z2011,Z3847,Z656⟩,⟨Z1023,Z2363,Z1023,Z1023⟩,⟨(R Z1230 u96 96),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z452 65),Z1746,Z3614,(R u65 Z452 65)⟩,⟨Z725,(R u57 (R u43 Z2076 43) 57),Z3895,Z725⟩,⟨Z1065,Z2647,Z1065,Z1065⟩,⟨(R u82 Z1323 82),(R (R u124 Z3123 124) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R Z3201 u61 61),(R u65 Z24 65)⟩,⟨(R Z510 u66 66),Z1799,Z3639,(R Z510 u66 66)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2115 u97 97) u121 121),Z3908,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R Z2696 u114 114) u115 115),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨Z185,(R (R Z1469 u31 31) u61 61),Z3321,Z185⟩,⟨Z565,Z1867,Z3739,Z565⟩,⟨(R (R Z828 u96 96) u112 112),(R u43 Z2185 43),Z3960,(R (R Z828 u96 96) u112 112)⟩,⟨(R u7 Z1132 7),Z2782,(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨(R Z298 u66 66),Z1510,Z3463,(R Z298 u66 66)⟩,⟨Z633,(R u98 Z1937 98),Z3809,Z633⟩,⟨(R u18 Z981 18),Z2309,Z4113,(R u18 Z981 18)⟩,⟨(R u32 Z1199 32),Z2897,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R Z403 u71 71),(R u32 (R Z1627 u31 31) 32),Z3574,(R Z403 u71 71)⟩,⟨Z663,Z2043,Z3866,Z663⟩,⟨Z1038,(R Z2381 u112 112),Z1038,Z1038⟩,⟨(R u57 Z1245 57),(R u57 Z2972 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u27 Z1363 27) u31 31) u59 59),Z3223,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u98 Z1826 98),Z3684,(R u43 (R u27 Z522 27) 43)⟩,⟨Z777,(R u34 Z2134 34),Z3918,Z777⟩,⟨(R u82 Z1103 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1478,Z3328,(R u7 (R u1 Z205 1) 7)⟩,⟨Z613,Z1886,Z3787,Z613⟩,⟨(R u82 Z907 82),(R (R u43 Z2195 43) u59 59),Z3976,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2793,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z309 7),Z1532,Z3491,(R u7 Z309 7)⟩,⟨Z643,(R u98 Z1950 98),Z3823,Z643⟩,⟨(R u82 Z998 82),(R (R Z2325 u111 111) u125 125),(R (R Z4136 u48 48) u112 112),(R u82 Z998 82)⟩,⟨Z1212,(R (R Z2906 u119 119) u128 128),Z1212,Z1212⟩⟩,⟨⟨(R u65 Z434 65),(R u32 (R Z1631 u31 31) 32),Z3579,(R u65 Z434 65)⟩,⟨Z713,Z2056,Z3880,Z713⟩,⟨(R Z1046 u17 17),(R u63 (R u43 Z2399 43) 63),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),(R u124 (R u123 Z3099 123) 124),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1394,(R (R Z3227 u125 125) u128 128),(R u65 Z117 65)⟩,⟨(R u43 (R u27 Z531 27) 43),(R u98 Z1836 98),Z3719,(R u43 (R u27 Z531 27) 43)⟩,⟨(R u32 Z789 32),(R u98 Z2152 98),Z3935,(R u32 Z789 32)⟩,⟨(R u82 Z1113 82),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1497 u95 95) u125 125),Z3337,(R u65 Z227 65)⟩,⟨Z617,Z1898,Z3797,Z617⟩,⟨(R u51 (R u27 Z935 27) 51),(R u124 Z2265 124),Z4030,(R u51 (R u27 Z935 27) 51)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2802 u114 114),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z316 7),Z1545,Z3517,(R u7 Z316 7)⟩,⟨Z648,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3835,Z648⟩,⟨(R u82 Z1009 82),Z2329,Z4161,(R u82 Z1009 82)⟩,⟨Z1224,(R Z2911 u128 128),Z1224,Z1224⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1736 98),Z3595,(R u65 Z447 65)⟩,⟨Z721,(R u43 Z2065 43),Z3884,Z721⟩,⟨Z1058,(R (R (R u51 Z2615 51) u55 55) u59 59),Z1058,Z1058⟩,⟨(R u18 Z1303 18),(R u124 (R u123 Z3106 123) 124),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 Z1436 124),(R u63 (R u32 Z3268 32) 63),(R u65 Z130 65)⟩,⟨(R (R Z561 u91 91) u107 107),Z1850,Z3725,(R (R Z561 u91 91) u107 107)⟩,⟨Z805,(R u98 Z2161 98),Z3951,Z805⟩,⟨(R u82 Z1121 82),Z2755,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z244 u71 71),(R u32 Z1501 32),Z3446,(R Z244 u71 71)⟩,⟨Z628,(R u34 Z1911 34),Z3803,Z628⟩,⟨Z970,(R Z2299 u61 61),Z4061,Z970⟩,⟨(R u32 Z1190 32),Z2872,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u7 Z320 7),(R Z1552 u96 96),Z3539,(R u7 Z320 7)⟩,⟨Z657,Z2014,Z3848,Z657⟩,⟨Z1025,Z2365,Z1025,Z1025⟩,⟨(R Z1234 u96 96),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z455,(R u51 (R u43 Z1763 43) 51),Z3619,Z455⟩,⟨(R u7 Z726 7),(R u43 Z2077 43),Z3896,(R u7 Z726 7)⟩,⟨Z1069,(R u51 Z2654 51),Z1069,Z1069⟩,⟨(R u82 Z1325 82),Z3177,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u27 Z1343 27),Z3220,(R u65 Z25 65)⟩,⟨Z512,(R u34 Z1802 34),Z3680,Z512⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z2116 u97 97) u107 107) u121 121),(R (R Z3909 u48 48) u112 112),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2700,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1470 u31 31) u61 61),Z3323,(R Z190 u66 66)⟩,⟨Z597,Z1868,Z3756,Z597⟩,⟨(R (R Z829 u96 96) u112 112),(R u43 Z2188 43),Z3965,(R (R Z829 u96 96) u112 112)⟩,⟨(R u7 Z1135 7),Z2783,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z299 u66 66),(R u32 Z1513 32),Z3467,(R Z299 u66 66)⟩,⟨Z634,(R u98 Z1942 98),Z3810,Z634⟩,⟨(R u18 Z983 18),Z2311,(R (R Z4124 u48 48) u112 112),(R u18 Z983 18)⟩,⟨(R u32 Z1200 32),Z2898,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 (R Z1628 u31 31) 32),Z3575,(R u1 Z417 1)⟩,⟨Z664,Z2044,Z3868,Z664⟩,⟨Z1039,(R u63 (R u43 Z2394 43) 63),Z1039,Z1039⟩,⟨(R u27 Z1247 27),(R (R Z2991 u50 50) u60 60),(R u27 Z1247 27),(R u27 Z1247 27)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z3224 u125 125) u128 128),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z524 27),(R u98 Z1827 98),Z3686,(R u27 Z524 27)⟩,⟨(R u32 Z780 32),(R u98 Z2145 98),Z3919,(R u32 Z780 32)⟩,⟨(R u82 Z1107 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1481,Z3331,(R u7 (R u1 Z206 1) 7)⟩,⟨Z614,Z1892,Z3789,Z614⟩,⟨(R u82 Z910 82),(R (R u43 Z2196 43) u59 59),Z3977,(R u82 Z910 82)⟩,⟨(R (R Z1178 u71 71) u119 119),Z2794,(R (R Z1178 u71 71) u119 119),(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u7 Z310 7),Z1533,Z3493,(R u7 Z310 7)⟩,⟨Z645,Z1958,Z3826,Z645⟩,⟨(R u82 Z1000 82),(R (R Z2326 u111 111) u125 125),(R (R Z4137 u48 48) u112 112),(R u82 Z1000 82)⟩,⟨Z1214,(R (R Z2907 u119 119) u128 128),Z1214,Z1214⟩⟩,⟨⟨(R u65 Z441 65),(R u32 Z1632 32),Z3589,(R u65 Z441 65)⟩,⟨Z718,(R Z2059 u112 112),Z3881,Z718⟩,⟨(R Z1048 u17 17),(R u63 (R u43 Z2401 43) 63),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1288,(R u124 (R u123 Z3100 123) 124),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 (R u27 Z1395 27) 32),(R u63 Z3235 63),(R u65 Z118 65)⟩,⟨(R u43 (R u27 Z532 27) 43),(R u98 Z1837 98),Z3721,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u32 Z791 32),(R u98 Z2154 98),Z3939,(R u32 Z791 32)⟩,⟨(R u82 Z1115 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1498 u125 125),Z3339,(R u65 Z237 65)⟩,⟨Z618,(R Z1900 u97 97),Z3799,Z618⟩,⟨(R u51 (R u27 Z937 27) 51),(R u124 Z2269 124),Z4055,(R u51 (R u27 Z937 27) 51)⟩,⟨Z1182,(R Z2804 u114 114),Z1182,Z1182⟩⟩,⟨⟨(R u7 Z317 7),Z1546,Z3521,(R u7 Z317 7)⟩,⟨Z651,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3837,Z651⟩,⟨(R u82 Z1011 82),Z2339,Z4164,(R u82 Z1011 82)⟩,⟨Z1227,(R u57 Z2921 57),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1739 98),Z3596,(R u65 Z449 65)⟩,⟨Z722,(R u57 (R u43 Z2067 43) 57),Z3885,Z722⟩,⟨Z1063,(R (R (R u51 Z2616 51) u55 55) u59 59),Z1063,Z1063⟩,⟨(R u82 Z1316 82),(R u124 Z3111 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z172,(R u124 Z1440 124),(R u63 (R u32 Z3273 32) 63),Z172⟩,⟨(R (R Z562 u91 91) u107 107),Z1852,Z3735,(R (R Z562 u91 91) u107 107)⟩,⟨Z808,Z2166,(R (R Z3952 u48 48) u112 112),Z808⟩,⟨Z1126,Z2762,Z1126,Z1126⟩⟩,⟨⟨Z287,(R u32 Z1502 32),Z3447,Z287⟩,⟨Z630,(R u34 Z1916 34),Z3805,Z630⟩,⟨(R u18 Z971 18),(R Z2300 u61 61),Z4064,(R u18 Z971 18)⟩,⟨(R u32 Z1191 32),(R Z2881 u55 55),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z399,(R u32 Z1617 32),Z3540,Z399⟩,⟨Z658,Z2021,Z3849,Z658⟩,⟨Z1027,Z2374,Z1027,Z1027⟩,⟨Z1235,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1235,Z1235⟩⟩,⟨⟨Z486,(R u51 (R u43 Z1766 43) 51),Z3620,Z486⟩,⟨(R u7 Z735 7),(R u57 (R u43 Z2080 43) 57),Z3897,(R u7 Z735 7)⟩,⟨(R Z1070 u81 81),(R (R Z2673 u50 50) u60 60),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u82 Z1328 82),Z3190,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u27 Z1344 27),Z3221,(R u65 Z28 65)⟩,⟨(R u43 Z516 43),(R u34 Z1810 34),Z3682,(R u43 Z516 43)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z2117,Z3913,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),(R (R Z2721 u55 55) u61 61),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1471 u31 31) u61 61),Z3325,(R Z191 u66 66)⟩,⟨Z598,Z1880,Z3763,Z598⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u43 Z2191 43) u59 59),Z3969,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2787,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z302 7),(R u32 Z1515 32),Z3488,(R u7 Z302 7)⟩,⟨Z638,(R u98 Z1943 98),Z3813,Z638⟩,⟨(R u18 Z985 18),Z2320,Z4129,(R u18 Z985 18)⟩,⟨(R u32 Z1202 32),Z2901,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 (R Z1629 u31 31) 32),Z3577,(R u1 Z420 1)⟩,⟨Z669,Z2047,Z3873,Z669⟩,⟨Z1043,(R u63 Z2396 63),Z1043,Z1043⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u124 Z3003 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z3225 u125 125) u128 128),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u43 (R u27 Z528 27) 43),(R u98 Z1828 98),Z3716,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u32 Z783 32),(R u98 Z2148 98),Z3930,(R u32 Z783 32)⟩,⟨(R u82 Z1108 82),Z2736,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1495 u95 95) u125 125),Z3333,(R u7 (R u1 Z207 1) 7)⟩,⟨Z615,Z1893,Z3791,Z615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2223,Z3980,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2795,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z314 7),Z1535,Z3495,(R u7 Z314 7)⟩,⟨Z646,(R Z1979 u55 55),Z3829,Z646⟩,⟨(R u82 Z1007 82),(R Z2327 u125 125),(R (R Z4140 u48 48) u112 112),(R u82 Z1007 82)⟩,⟨Z1215,(R (R Z2909 u119 119) u128 128),Z1215,Z1215⟩⟩,⟨⟨(R u65 Z443 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3591,(R u65 Z443 65)⟩,⟨Z719,(R Z2063 u112 112),Z3882,Z719⟩,⟨Z1051,(R u63 Z2402 63),Z1051,Z1051⟩,⟨(R u18 Z1297 18),(R u124 (R u123 Z3101 123) 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 (R u27 Z1399 27) 32),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z128 65)⟩,⟨Z539,(R u98 Z1839 98),Z3722,Z539⟩,⟨(R u32 Z794 32),(R u98 Z2157 98),Z3940,(R u32 Z794 32)⟩,⟨(R u82 Z1119 82),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),Z3341,(R u65 Z238 65)⟩,⟨Z621,(R Z1901 u97 97),Z3800,Z621⟩,⟨Z949,Z2283,(R (R Z4056 u48 48) u112 112),Z949⟩,⟨(R u32 Z1184 32),(R Z2805 u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u7 Z318 7),(R Z1547 u96 96),Z3524,(R u7 Z318 7)⟩,⟨Z654,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3843,Z654⟩,⟨Z1021,Z2361,Z1021,Z1021⟩,⟨(R Z1229 u96 96),(R u57 Z2932 57),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3613,(R u65 Z450 65)⟩,⟨Z724,(R u57 Z2074 57),Z3886,Z724⟩,⟨Z1064,(R (R (R u51 Z2620 51) u55 55) u59 59),Z1064,Z1064⟩,⟨(R u82 Z1319 82),(R u124 Z3112 124),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z176,Z1447,Z3317,Z176⟩,⟨(R (R Z563 u91 91) u107 107),Z1854,Z3737,(R (R Z563 u91 91) u107 107)⟩,⟨Z814,(R u43 Z2181 43),Z3956,Z814⟩,⟨Z1129,(R Z2779 u50 50),Z1129,Z1129⟩⟩,⟨⟨Z288,(R u32 Z1503 32),Z3460,Z288⟩,⟨Z631,(R u98 Z1932 98),Z3806,Z631⟩,⟨(R u18 Z972 18),(R Z2302 u61 61),(R (R Z4105 u48 48) u112 112),(R u18 Z972 18)⟩,⟨(R u32 Z1196 32),(R Z2883 u55 55),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R Z401 u71 71),(R u32 Z1618 32),Z3543,(R Z401 u71 71)⟩,⟨Z659,Z2040,Z3854,Z659⟩,⟨Z1032,Z2375,Z1032,Z1032⟩,⟨(R u27 Z1236 27),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u27 Z1236 27),(R u27 Z1236 27)⟩⟩,⟨⟨Z497,Z1779,Z3632,Z497⟩,⟨(R Z747 u31 31),Z2097,Z3900,(R Z747 u31 31)⟩,⟨(R Z1072 u81 81),(R u124 Z2690 124),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u82 Z1329 82),Z3196,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
