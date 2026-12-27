import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (lf 90119) (lf 15637749897) (lf 63228026216531) (lf 3342661)) (node (lf 43432789794823) (lf 8855234388183685070992) (lf 68725718491165) (lf 3416479)) (node (lf 47832447000599) (lf 68723570745373) (lf 1630362445917470762) (lf 113260301500446)) (node (lf 17044242358287) (lf 1663051) (lf 14020102025498287898684) (lf 13825163342))) (node (node (lf 4765048839) (lf 12684992683) (lf 14832804051) (lf 3473751)) (node (lf 6420178585566483398790) (lf 12685058227) (lf 63229100089443) (lf 100065222246416)) (node (lf 963857191810515078) (lf 1540280) (lf 13577380161132188991536) (lf 14362001443)) (node (lf 1335331) (lf 14832738507) (lf 3350935) (lf 827482))) (node (node (lf 2885804043) (lf 11142112669538808283150) (lf 118211661586583) (lf 3506535)) (node (lf 936845489248239752) (lf 101717107957927) (lf 127558852821190) (lf 548888)) (node (lf 50029725442059) (lf 56630687948871) (lf 1666395641519685682) (lf 11677491246)) (node (lf 98967590600866) (lf 114912858267791) (lf 3490079) (lf 15436054630))) (node (node (lf 86321394720907) (lf 62125695639569) (lf 14564384969) (lf 3359091)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 136905372803303) (lf 10469531676)) (node (lf 33537051025421) (lf 1035945575462789254) (lf 13872528070710125068344) (lf 126456051843126)) (node (lf 6715398561535624495238) (lf 114912858316945) (lf 3522863) (lf 6715398561535624495238)))) (node (node (node (lf 1138823) (lf 58827026554891) (lf 102157552558725185994768402) (lf 3359055)) (node (lf 87420906365063) (lf 11289650596080848748562) (lf 6376087639) (lf 3383707)) (node (lf 30238650327047) (lf 1548445) (lf 68727060930667) (lf 126454441230366)) (node (lf 86441664369572614550765582) (lf 58829979607051) (lf 210015311609918) (lf 131955220676686))) (node (node (lf 10134610055) (lf 15906250925) (lf 14564368533) (lf 3391835)) (node (lf 82208726765350394861289480) (lf 12416622741) (lf 827491) (lf 126453501706256)) (node (lf 31338296188951) (lf 614467) (lf 132507057856689) (lf 15435874339)) (node (lf 811043) (lf 14027432077) (lf 3547567) (lf 933978))) (node (node (lf 5033517067) (lf 96218744414351) (lf 118761685827734) (lf 3342697)) (node (lf 5570224147) (lf 101167352135830) (lf 127008761233574) (lf 827416)) (node (lf 87421711769747) (lf 98530627489893313900199942) (lf 66528306159701) (lf 11677769774)) (node (lf 56628540153895) (lf 114363102478478) (lf 3260709) (lf 1015914))) (node (node (lf 918828892453707914) (lf 11879702697) (lf 16711885001) (lf 3178869)) (node (lf 99516339626131) (lf 16711622825) (lf 136905372803273) (lf 10469810204)) (node (lf 103914386186381) (lf 7047028807) (lf 136905574121688) (lf 136351656640566)) (node (lf 3825541159) (lf 14027448465) (lf 3424567) (lf 3825541159)))) (node (node (node (lf 1335435) (lf 11745452171) (lf 14228807826) (lf 3490127)) (node (lf 113811198713999) (lf 12282388627) (lf 6376054815) (lf 3506559)) (node (lf 100615985488019) (lf 12684992669) (lf 68727060930637) (lf 136350046027806)) (node (lf 10671571094) (lf 1679437) (lf 3162371) (lf 14362034262))) (node (node (lf 13355901063) (lf 1433647) (lf 1761367) (lf 3539291)) (node (lf 114908697059469) (lf 1499191) (lf 1892455) (lf 136349106503696)) (node (lf 31337759285257) (lf 1679561) (lf 132506990543024) (lf 16107044899)) (node (lf 1859747) (lf 1695823) (lf 3522833) (lf 16107044965))) (node (node (lf 10403045515) (lf 96768768655502) (lf 48934106603545) (lf 3285391)) (node (lf 10134659219) (lf 31339772813337) (lf 62129454243881) (lf 933912)) (node (lf 10537361547) (lf 113812943986823) (lf 68727597867061) (lf 11677876270)) (node (lf 88859811120682653817520134) (lf 62127843434573) (lf 3162411) (lf 16643981426))) (node (node (lf 25839664226311) (lf 132503030849681) (lf 12765570287955625000986) (lf 3424633)) (node (lf 17044108140563) (lf 1548459) (lf 1080992019110232232) (lf 10469916700)) (node (lf 846763051944411276) (lf 14564270279) (lf 136904768684216) (lf 737347)) (node (lf 11879653543) (lf 16174948553) (lf 3326269) (lf 11879653543)))) (node (node (node (lf 2617319431) (lf 4094009387) (lf 7852433491) (lf 3375445)) (node (lf 96217938911367) (lf 4094074931) (lf 1802456) (lf 86871082516496)) (node (lf 118208171532423) (lf 1432179319744348190) (lf 15906472108) (lf 12214255651)) (node (lf 18144022470681) (lf 6241787981) (lf 3260675) (lf 131955757547606))) (node (node (lf 40133852274697) (lf 25841409253391) (lf 12617996332616565440534) (lf 3359079)) (node (lf 936828446616682632) (lf 11437260579666835947558) (lf 1612345848116297766) (lf 286744)) (node (lf 17044376608787) (lf 1630279) (lf 64329148424243) (lf 16643981347)) (node (lf 1482915) (lf 12322848423588720623686) (lf 3522845) (lf 15435907174))) (node (node (lf 13624369291) (lf 62125695688749) (lf 66526426865689) (lf 3457393)) (node (lf 14161207443) (lf 66524279136281) (lf 66528037642281) (lf 10469269532)) (node (lf 1286173) (lf 127007486173319) (lf 2039929) (lf 113261912113206)) (node (lf 100617059360903) (lf 62127843434513) (lf 3408175) (lf 100617059360903))) (node (node (lf 43433863553039) (lf 11879653521) (lf 68725718605909) (lf 3187075)) (node (lf 30238650343447) (lf 1400987) (lf 59930565173291) (lf 10940039198)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 68726792364093) (lf 933955)) (node (lf 11879653513) (lf 1728595) (lf 3178821) (lf 11879653513))))) (node (node (node (node (lf 286727) (lf 1400875) (lf 50033618214931) (lf 3211591)) (node (lf 43433863667727) (lf 1466419) (lf 14832803997) (lf 3441021)) (node (lf 30238650327059) (lf 1423171020843745308) (lf 1630362445917274154) (lf 117658348077086)) (node (lf 34636696870927) (lf 50033081294923) (lf 1056863) (lf 13825253454))) (node (node (lf 9597689991) (lf 15906218155) (lf 16443416787) (lf 3490135)) (node (lf 7600770206283894702214) (lf 12148170901) (lf 106993846205060452603936802) (lf 113259361976336)) (node (lf 963870386419851410) (lf 1540272) (lf 13577312604388730732592) (lf 14362632278)) (node (lf 319523) (lf 15906480331) (lf 3449251) (lf 15435874394))) (node (node (lf 5033287691) (lf 97318524510375) (lf 118761685926086) (lf 3178857)) (node (lf 1204243) (lf 101717107859607) (lf 127558852821158) (lf 13825064984)) (node (lf 50029859659795) (lf 47834057990151) (lf 1666395090623021106) (lf 113261375242286)) (node (lf 1368103) (lf 113813078204559) (lf 3522847) (lf 16107044970))) (node (node (lf 112710479093899) (lf 11879702701) (lf 16711885015) (lf 3391859)) (node (lf 15944596496403) (lf 12416639145) (lf 132506789404873) (lf 113260167282716)) (node (lf 51131384569883) (lf 1646665) (lf 13872528070709319761976) (lf 12214681654)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 3277107) (lf 8486285992611741450374)))) (node (node (node (lf 1204359) (lf 10994466657705893576714) (lf 102158438002440724053245970) (lf 3408207)) (node (lf 113809185431687) (lf 11289920812058490978322) (lf 6376087631) (lf 3408255)) (node (lf 47830836371463) (lf 12685058205) (lf 62129722712141) (lf 10604068894)) (node (lf 86441664369572064459407374) (lf 99740291179273090748661770) (lf 8658067577) (lf 13825359950))) (node (node (lf 11208351879) (lf 12684992653) (lf 16443482325) (lf 3440987)) (node (lf 82209907429036952849072140) (lf 16443187381) (lf 860261) (lf 9664544784)) (node (lf 48930482233367) (lf 680003) (lf 132506789224625) (lf 15436374118)) (node (lf 1368227) (lf 15906611405) (lf 3383707) (lf 16643981402))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 118211594469526) (lf 3359083)) (node (lf 3422773267) (lf 101167352037526) (lf 1908841) (lf 15435874328)) (node (lf 87421711769739) (lf 98531217821732469624815622) (lf 66528306159669) (lf 126455514972206)) (node (lf 30239724199943) (lf 114363102445710) (lf 3309861) (lf 16107061360))) (node (node (lf 1171471) (lf 132503030849705) (lf 1117012018962530504) (lf 3252619)) (node (lf 117108525670547) (lf 1116994424628740264) (lf 136905372803241) (lf 126454307012636)) (node (lf 121506572230797) (lf 7047094345) (lf 136905574121656) (lf 12214829110)) (node (lf 7046766631) (lf 132505178595473) (lf 3473719) (lf 7046766631)))) (node (node (node (lf 1335443) (lf 783720904639398026) (lf 1744981) (lf 3539279)) (node (lf 96217938911371) (lf 819754100241744018) (lf 6375989279) (lf 3539327)) (node (lf 118208171532435) (lf 4228309039) (lf 68727060930605) (lf 10604216350)) (node (lf 10671571086) (lf 5436448843) (lf 3187075) (lf 14362124374))) (node (node (lf 13356032135) (lf 26941189349415) (lf 12617996333166656897094) (lf 3318163)) (node (lf 114910844559503) (lf 34638441930803) (lf 57731273482311) (lf 9664692240)) (node (lf 84628054252200188107210772) (lf 1745097) (lf 132506722107568) (lf 16107462768)) (node (lf 10773348927599370633250) (lf 44535523139599) (lf 3375385) (lf 933989))) (node (node (lf 11476787339) (lf 96218677297294) (lf 66526426882121) (lf 3375473)) (node (lf 10403094675) (lf 66524279136309) (lf 66527500755017) (lf 16643981336)) (node (lf 10671579283) (lf 127008023060679) (lf 112434528969722038816768052) (lf 136351119769646)) (node (lf 127005338443943) (lf 44535523155985) (lf 3195179) (lf 1015922))) (node (node (lf 43431850270727) (lf 11879686289) (lf 12765570287955624935450) (lf 3449251)) (node (lf 30238247673875) (lf 1548443) (lf 1117020816129196200) (lf 136349911810076)) (node (lf 990878240020267148) (lf 15638012103) (lf 1121530463204868280) (lf 15435874371)) (node (lf 12416524455) (lf 14027399313) (lf 3309887) (lf 12416524455)))) (node (node (node (lf 2617368583) (lf 7315234859) (lf 7852499029) (lf 3359063)) (node (lf 113810124955783) (lf 7852171315) (lf 1802448) (lf 9663963152)) (node (lf 118209782210711) (lf 12685090993) (lf 1974385) (lf 12215148598)) (node (lf 18144022470673) (lf 7315529805) (lf 3285391) (lf 14362230870))) (node (node (lf 109962438189190) (lf 11142112670088899674150) (lf 119311441748167) (lf 3408231)) (node (lf 7674638247921714299016) (lf 11437260579666835947542) (lf 1612345848116068390) (lf 1335320)) (node (lf 17044376608779) (lf 47834058006599) (lf 63228563054643) (lf 16644333688)) (node (lf 1417385) (lf 12322848423588720623630) (lf 3408159) (lf 131956831289446))) (node (node (lf 13624500363) (lf 62125695688745) (lf 66526426767385) (lf 3482023)) (node (lf 12013756563) (lf 66524279119897) (lf 108807456308923179341512744) (lf 10940022812)) (node (lf 33537319477275) (lf 127008023044231) (lf 66528306077753) (lf 117659958689846)) (node (lf 127005875364007) (lf 62127843418129) (lf 3440943) (lf 127005875364007))) (node (node (lf 25840603750411) (lf 16174686377) (lf 68725718605901) (lf 3219847)) (node (lf 47830836387863) (lf 103366039781530) (lf 59930564976683) (lf 95668115193886)) (node (lf 990895282651824268) (lf 15638143177) (lf 14020102025498824900700) (lf 16643981379)) (node (lf 15637815465) (lf 50033618231379) (lf 3195205) (lf 15637815465))))) (node (node (node (node (lf 548871) (lf 25841543503883) (lf 63227757748243) (lf 3342663)) (node (lf 87420906365067) (lf 63225610018867) (lf 14832738461) (lf 3473789)) (node (lf 47830836371475) (lf 1548469) (lf 1630361895557480490) (lf 10603937822)) (node (lf 86441664369572614550798358) (lf 58829979639883) (lf 1056831) (lf 126457662455886))) (node (node (lf 10134560903) (lf 12685025453) (lf 14832836821) (lf 3539287)) (node (lf 7600842263877932630150) (lf 16443154611) (lf 106994141352965631956762658) (lf 117657408552976)) (node (lf 963870385950048390) (lf 1507504) (lf 13577380161132188794928) (lf 1335386)) (node (lf 352291) (lf 14832771277) (lf 3482023) (lf 868442))) (node (node (lf 2885902347) (lf 97318524510351) (lf 972895731106496662) (lf 3211625)) (node (lf 3422724115) (lf 100617327796375) (lf 1044962122311188646) (lf 14362001432)) (node (lf 50029859659787) (lf 56630151012359) (lf 2007157) (lf 117659421818926)) (node (lf 30239724216359) (lf 114363102478534) (lf 3178789) (lf 933994))) (node (node (lf 95118293082253) (lf 97318524526737) (lf 136903762043081) (lf 3424627)) (node (lf 29139004497941) (lf 16711622839) (lf 132506789404841) (lf 117658213859356)) (node (lf 85837127663781805736280084) (lf 5436416071) (lf 136905641238745) (lf 131953610063926)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 3309875) (lf 8486322021408760414342)))) (node (node (node (lf 1335431) (lf 10994736873683535806474) (lf 118211795902611) (lf 3440975)) (node (lf 96217938927759) (lf 12282405043) (lf 6376087583) (lf 3441023)) (node (lf 47832447049751) (lf 12684992669) (lf 68726792478797) (lf 131951999451166)) (node (lf 87421577519247) (lf 113813212455051) (lf 8658067569) (lf 136353267253326))) (node (node (lf 13355835527) (lf 15906349229) (lf 14832803989) (lf 3473755)) (node (lf 82209907429036952849072136) (lf 12685058197) (lf 893029) (lf 131951059927056)) (node (lf 31337759301641) (lf 811075) (lf 132506990739664) (lf 868387)) (node (lf 1400995) (lf 14832738445) (lf 3375377) (lf 1015898))) (node (node (lf 10403029131) (lf 96768768688294) (lf 1777753) (lf 3391851)) (node (lf 5570256915) (lf 100617260679318) (lf 66528037642343) (lf 868376)) (node (lf 10671595675) (lf 118211393167559) (lf 68727329415221) (lf 11677810734)) (node (lf 56628540203047) (lf 113813011087502) (lf 3326245) (lf 136355548954736))) (node (node (lf 43431850270731) (lf 11879702673) (lf 51133398278171) (lf 3375481)) (node (lf 116560313360530) (lf 1548467) (lf 132506789159081) (lf 10469851164)) (node (lf 121506572181645) (lf 7047159881) (lf 136905573990584) (lf 13825065027)) (node (lf 7046832169) (lf 16174948557) (lf 3506487) (lf 7046832169)))) (node (node (node (lf 89070240874630) (lf 1417261) (lf 5973385299) (lf 3162451)) (node (lf 113810124955787) (lf 1482805) (lf 14832836817) (lf 9663873040)) (node (lf 118209782145171) (lf 4228309023) (lf 132507057627309) (lf 11677319203)) (node (lf 10671538318) (lf 6241755211) (lf 3195139) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 26941189349391) (lf 12617996333166656897046) (lf 3514795)) (node (lf 114910844559501) (lf 31339772698647) (lf 57731273252903) (lf 10469212184)) (node (lf 84628054252200188107210760) (lf 1745101) (lf 1085497268139327664) (lf 933923)) (node (lf 1384611) (lf 44535523106831) (lf 3522841) (lf 16643981413))) (node (node (lf 13624270987) (lf 1450033) (lf 48934106505241) (lf 3408241)) (node (lf 10403111059) (lf 31339772715033) (lf 66527500754985) (lf 1015832)) (node (lf 10671579275) (lf 127008023109831) (lf 136905641074869) (lf 11677958190)) (node (lf 100616656707719) (lf 62127843434569) (lf 3244331) (lf 16644014200))) (node (node (lf 25840603766799) (lf 16174686381) (lf 12765570287405265141786) (lf 3473785)) (node (lf 47830433718291) (lf 1466539) (lf 1117024664621220008) (lf 10469998620)) (node (lf 990895282651873428) (lf 13490512009) (lf 70926889558125) (lf 868419)) (node (lf 15637749927) (lf 16174948497) (lf 3350935) (lf 15637749927)))) (node (node (node (lf 4764852231) (lf 7315267629) (lf 102762974726248130400632852) (lf 3408215)) (node (lf 113811198697607) (lf 4094107701) (lf 1769680) (lf 10939924496)) (node (lf 118209782145159) (lf 12617973936) (lf 62129722695761) (lf 13825064995)) (node (lf 18144022437905) (lf 7315628109) (lf 3293443) (lf 136353804124246))) (node (node (lf 109962438246537) (lf 11142112670088899674126) (lf 119311441748119) (lf 3424615)) (node (lf 936845489248256140) (lf 11437260579666835849238) (lf 1612345298024710182) (lf 11677319192)) (node (lf 50029859676187) (lf 56630151028807) (lf 1666395641519816786) (lf 1335420)) (node (lf 1482921) (lf 12322848423588720590862) (lf 3440927) (lf 15435972710))) (node (node (lf 15944059559947) (lf 62125695688721) (lf 14564384981) (lf 3506545)) (node (lf 14161240211) (lf 66524279021593) (lf 108807751456828358694338600) (lf 95667980976156)) (node (lf 51129505521691) (lf 963883583378350214) (lf 13872528070710125199448) (lf 12214550582)) (node (lf 127005338427527) (lf 14027448525) (lf 3457327) (lf 127005338427527))) (node (node (lf 43432789794827) (lf 132503030800529) (lf 68725718605853) (lf 3375485)) (node (lf 30238247673863) (lf 1548349) (lf 58830516477995) (lf 100066161770526)) (node (lf 1302559) (lf 14564270217) (lf 14020102025498824900668) (lf 1015875)) (node (lf 12416524425) (lf 47834460741651) (lf 3227973) (lf 12416524425))))) (node (node (node (node (lf 9518817198302440800262) (lf 58827026571307) (lf 63228026183699) (lf 3162443)) (node (lf 96216999387275) (lf 63225610002451) (lf 121510263619740) (lf 3359103)) (node (lf 47832446984211) (lf 1548461) (lf 1941613) (lf 10604027934)) (node (lf 86441664369572614550798350) (lf 50033081278475) (lf 778303) (lf 13825294414))) (node (node (lf 13355786375) (lf 11879686285) (lf 16443449557) (lf 3359067)) (node (lf 1187857) (lf 12685090997) (lf 1859746) (lf 9664413712)) (node (lf 963870386419851398) (lf 581699) (lf 13577380161131920359472) (lf 1335397)) (node (lf 417827) (lf 15906513101) (lf 3514795) (lf 16107044954))) (node (node (lf 5033385995) (lf 97318524477583) (lf 118761685926038) (lf 3309929)) (node (lf 3422740499) (lf 101167352135846) (lf 127558852591782) (lf 737304)) (node (lf 10404098780955983101962) (lf 56630687883271) (lf 68727597867123) (lf 11677679662)) (node (lf 56628003282983) (lf 936862535504150670) (lf 3195173) (lf 16643981418))) (node (node (lf 918828891648401546) (lf 132503030849709) (lf 16711885013) (lf 3506547)) (node (lf 46731190542357) (lf 16711622837) (lf 136904835915945) (lf 10469720092)) (node (lf 85837127663781805736280076) (lf 5973286983) (lf 136904835801273) (lf 12214747190)) (node (lf 1384489) (lf 16174948559) (lf 3359031) (lf 1384489)))) (node (node (node (lf 1204363) (lf 11745468587) (lf 14363033811) (lf 3457359)) (node (lf 113810124972175) (lf 12148170899) (lf 6376054863) (lf 3473791)) (node (lf 47832446984199) (lf 12685058205) (lf 68726792478765) (lf 10604134430)) (node (lf 87421510402190) (lf 13691871370) (lf 8658034801) (lf 13825441870))) (node (node (lf 11208417415) (lf 15906218125) (lf 16443416725) (lf 3490139)) (node (lf 97316511015053) (lf 16443220149) (lf 958565) (lf 9664610320)) (node (lf 48929945346057) (lf 11953940565911115726914) (lf 132506990739632) (lf 1335402)) (node (lf 1466531) (lf 15906480269) (lf 3490065) (lf 15435874405))) (node (node (lf 11476770955) (lf 96768768688270) (lf 66526426882133) (lf 3457387)) (node (lf 5570453523) (lf 1515577) (lf 62129454243913) (lf 16107044888)) (node (lf 10537361555) (lf 127007486189767) (lf 68727597867093) (lf 131953073193006)) (node (lf 56628003266567) (lf 1712209) (lf 3211559) (lf 16107143280))) (node (node (lf 17043571204103) (lf 16174686383) (lf 12765570287955625001034) (lf 3408249)) (node (lf 1237015) (lf 12684976283) (lf 1117024664621465768) (lf 131951865233436)) (node (lf 121508719730829) (lf 14027399367) (lf 1121530463204868280) (lf 14362001475)) (node (lf 7046897705) (lf 14027432081) (lf 3522871) (lf 7046897705)))) (node (node (node (lf 1105927) (lf 3288703019) (lf 6241820755) (lf 3342675)) (node (lf 113811198697611) (lf 3825639475) (lf 14765719760) (lf 85771570872336)) (node (lf 100615985488007) (lf 4228243487) (lf 16108069036) (lf 11678277678)) (node (lf 87421510402190) (lf 7315497035) (lf 3227907) (lf 14362165334))) (node (node (lf 13745036271623) (lf 34637770743847) (lf 12617996333166656798742) (lf 3309923)) (node (lf 792713258540826760) (lf 30239992635415) (lf 1612345848116297798) (lf 10603446296)) (node (lf 1269787) (lf 14228750536) (lf 64329148555347) (lf 1335410)) (node (lf 1417379) (lf 43435743043599) (lf 3244315) (lf 1015909))) (node (node (lf 11476885643) (lf 26941189365777) (lf 66526426882073) (lf 3441009)) (node (lf 12013723795) (lf 66524279136297) (lf 66528037642313) (lf 86871887822876)) (node (lf 711654513434574986) (lf 118211393151111) (lf 16443408564) (lf 12214362166)) (node (lf 127005875314855) (lf 44535523123217) (lf 3309867) (lf 127005875314855))) (node (node (lf 43432789811215) (lf 132503030833297) (lf 1810525) (lf 3539321)) (node (lf 17044108140551) (lf 1466523) (lf 59930565173323) (lf 10603487262)) (node (lf 990895282651873420) (lf 14564335817) (lf 68727329366109) (lf 16107044931)) (node (lf 12416589993) (lf 8855378520966094717072) (lf 3547567) (lf 12416589993)))) (node (node (node (lf 4764917767) (lf 11879686315) (lf 14564368595) (lf 3424599)) (node (lf 113811198828687) (lf 12416622771) (lf 1859683) (lf 95667175669776)) (node (lf 819742003734659206) (lf 12617973936) (lf 13577380161132188991568) (lf 13825761358)) (node (lf 18143888220177) (lf 14027432139) (lf 3326211) (lf 14362312790))) (node (node (lf 1812062219) (lf 11142112670088899641358) (lf 119311441649815) (lf 3457383)) (node (lf 936845489248256136) (lf 11437260579116744491030) (lf 128108608413863) (lf 12214255640)) (node (lf 50029725442067) (lf 43435608825863) (lf 1666395641519816754) (lf 100067235512366)) (node (lf 1482925) (lf 12322848423038629232654) (lf 3473695) (lf 136354877866086))) (node (node (lf 24740957921293) (lf 62125695672337) (lf 136903762043093) (lf 3539313)) (node (lf 14161436819) (lf 12416639157) (lf 108807751488355205353373736) (lf 100066027552796)) (node (lf 33537051025429) (lf 1035941177416278150) (lf 13872528070710125199416) (lf 12214640694)) (node (lf 127005875298439) (lf 132505178595533) (lf 3506479) (lf 127005875298439))) (node (node (lf 25840603750407) (lf 16174686353) (lf 68725718556701) (lf 3391869)) (node (lf 47830433718279) (lf 68723570810909) (lf 1630362445917470794) (lf 10603749406)) (node (lf 18144022454287) (lf 15638012041) (lf 14020102025498824769596) (lf 117661569302606)) (node (lf 15637881001) (lf 63228026200147) (lf 3293509) (lf 15637881001))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf223ebc377066d 0x12da3ecc3cd06de 0x1d411e47db8672 0x1f7e34486388fbb) (w 0x19c23f0c6730bb5 0x19cc32b47e38ce6 0x1f9e29387e58ce2 0x16223f4c4cd0ab9)) (q (w 0x19b23f5c5ab0d0e 0x19c42b047ed8d12 0x1a2434347ef8b46 0x1fce2d2863e8fe3) (w 0x1fc433647f5897a 0x1fa43fbc5890fe3 0x1fb63f685e68ff3 0xf2a3fdc1f509e9))) (q (q (w 0xe7c3eb47fd8052 0x194a400c3cb0fff 0x1a1e34388038d12 0x170a402c5890a4e) (w 0x18d42d745c38b52 0x201e0e6823a8b5f 0x169c404c6910b11 0x196c2df480b8b82)) (q (w 0x20041e6480d8bba 0x1e441aa87a29003 0x20461f483ca901f 0x204e29983a70a5d) (w 0x96e12d84d90a41 0x20561b783770891 0x18e628f88030c71 0x13342b187e50a41)))) (q (q (q (w 0x14ba40bc58b0a12 0xf9c296481989c2 0x1ffe20f87fe9037 0x5240ec3e70939) (w 0x24c00a481f8e46 0x19f2410c73d0eaa 0x196c30748238b56 0x209e13d8324904b)) (q (w 0x1842414c3f10939 0x20ae2ef86118c6a 0x1c12416c5a30bd1 0x1a24313482f8912) (w 0x1c9639280148c4f 0x19f2418c14f02a2 0x12243cf48338c4e 0x1cf400a48358f5a))) (q (q (w 0xcbc2d08600906f 0xd541e248398b9a 0x1a3634685889077 0x20f63a3809f0f01) (w 0x20fe245848f0f21 0x210639280950f01 0xcda421c5a50bb9 0x12243ae484587ba)) (q (w 0x1a242f348478eb6 0x1fb63f682bc9093 0x170415e85a70bd9 0x187e339861e9097) (w 0x1a2430d484d8b7a 0x16f2427c66d0c37 0x1c6c00a4851905a 0x177432d868e90a7))))) (q (q (q (q (w 0x215611f85dd8b12 0x8fc2d4c5a90bc1 0x187c30645e18c4a 0x215e13183228c1b) (w 0x19fa42cc1db0599 0x169c2e0485b8d02 0xc1413481c08b4f 0x89438d873f10bb)) (q (w 0x1c8c42e874490bf 0x2540c9485d844a 0x98c0e0486182aa 0x93a431c73d0eaa) (w 0x218400a4865813e 0x178a38dc71b0eb2 0x166e2e4828b0b36 0x172643182690ea9))) (q (q (w 0xcba391c7230381 0x1cf40e048638bf2 0x1dac18985c88e7b 0x6cc2d085cc90cf) (w 0x173604981928b43 0x21a60d581af0599 0x21ae0aa81530e49 0x21b60aa8093032d)) (q (w 0xc7a437c09f032d 0x9bc367487184de 0x21d6411860890e7 0x18a243bc6890c11) (w 0x21ee30e88798d02 0xf2a43ec58b0e25 0xf9c3e7487f86aa 0x20942df48818f1e)))) (q (q (q (w 0x1e6427087948b7f 0x1c3c20087049107 0x74c27284c6910b 0x22263f98620910f) (w 0xc8a3f0c7e10bd1 0xe8419b488b84ea 0x22361ee849b078a 0x1e42417c82f0e05)) (q (w 0x20be4178491091a 0x1e8a447c1db04a5 0x1eaa448c7bd0802 0x52449c711091a) (w 0x21a400a47178e2e 0x1c7e38f801490d3 0x1c3c44ac4a10e15 0x2266108824e912f))) (q (q (w 0x13ca0f1c1ab03c5 0x226e298852f06f2 0x1704348c6350d21 0x227640581888b83) (w 0x227e1bb837b0a65 0x192a32cc5a50cb1 0x1f942b1464b8d12 0xd641e548a18a3e)) (q (w 0x6ec0df82ea9147 0x19963398664914b 0xf34453c39f071d 0x1a2433048a98796) (w 0x14bc1d385188d13 0x22b60ff88ab8a66 0x22be3ae81cd0f45 0xbaa330c8230cc1)))))) (q (q (q (q (q (w 0x208e00a81b50372 0x1a0a458c66d0ac5 0x19c6338857f0b46 0x160c28484cd1141) (w 0x22ce42d866e9143 0x171445ac6790b21 0x82445bc1b3000e 0x151c38848b9840e)) (q (w 0x198e34086629177 0x1c4a45ec2fd0af9 0x164400348bb9176 0xdbc1b045918b26) (w 0x1fbe3f786828b27 0xf2a45fc85b0ca9 0x151c2a048c18062 0xf342c983c89187))) (q (q (w 0x231616c86b68b27 0x15fa463c3e5066d 0x73425e48c98a8e 0x233604d81949197) (w 0x22c2467c5a50bd5 0x13342b148b1899a 0x1826401860891a3 0x1b12401c2d90d85)) (q (w 0x196c32748d385b2 0x884112824e8c9f 0x235e0f8824e91ab 0x1932467c8cf0c7d) (w 0x9e405b464d8d02 0x236e1f283ca91b3 0x17e430ac6790c29 0x181e33c860691bb)))) (q (q (q (w 0x125a46fc5470f1d 0xdf406048e187ce 0x23462c188d091c7 0xcda472c5090b01) (w 0x112c223834d08ba 0x23a61b8835e91cf 0x1122475c44b088e 0x1492476c461069a)) (q (w 0x19cc31e48ef8a12 0x78c0f982c88c7b 0x23c61aa83cc8ce7 0x23ce01780330895) (w 0x111c47ac425066d 0xf2247bc3a5102a 0x1ffc22448f9813e 0x12e427c85208fff))) (q (q (w 0x7ec27944f98476 0xe3a47dc52d0a62 0x118419b48fd80b2 0xd5c22548ff88ba) (w 0x1f863f0823a9203 0xcda481c3e70a61 0x23fc224490588d2 0x24262108336920f)) (q (w 0x15a42b882ab0aad 0x242e22b85608557 0x233c15e490d8a8e 0x176c31f84f8919f) (w 0x16ac2d185a50ca6 0xaf42f385e90bd6 0x161c2c182d9099a 0x7fc27844f9839a))))) (q (q (q (q (w 0x15c22d1c5690ada 0x193c28145a583f6 0x179e1f188448b57 0x17a61f4808f078d) (w 0xf1231fc09f0799 0x122440f484587ce 0x19cc166490f8e4a 0x4440c880db1223)) (q (w 0x1aee35d80149227 0xc8a48ac2550649 0xa0448bc325054e 0x1e9248cc1bd037e) (w 0xec05c48a19142 0x246e04280bd04f2 0xcbc00388b50bf1 0x38c01c80370bf3))) (q (q (w 0x67c099813501ce 0x1e3424587aa81cf 0x24762108498916b 0x1c7a0dac1b50029) (w 0xbaa48fc7250916 0xc8c190892183ee 0x24961f883369247 0x1d62493c0850325)) (q (w 0x1b1a494c75d0916 0x1262495c6c30916 0x11ac496c49d074a 0x1dfa497c331066a) (w 0x24c641f87810912 0x24ce0c980d50329 0xc8241cc8390365 0x126249ac325044a)))) (q (q (q (w 0xa0249bc49b06ee 0x1d1249cc93503f6 0x1eaa49dc743091e 0x1e8c3d387a509f2) (w 0x1e8a27cc7470d8e 0x1d1a49ec7950912 0x1b1a49fc7450912 0x1e9a4a0c6c50912)) (q (w 0x4924a1c7990912 0xdc41ae494581b2 0x252604a8194928f 0x252e2b481ff0ad9) (w 0x1cfc4a6c0750d41 0x166e2cd81b2929f 0x254624880fb0309 0x126a4a9c6810b75))) (q (q (w 0x1fc42b0495587de 0x255e2a387f18b12 0x11bc4acc8790d15 0xe1c2fc495b8b12) (w 0x118c223495d8706 0xaec428818892bf 0x25861d5851890a3 0x13fa4b1c27b0a5d)) (q (w 0xdd401d49658a12 0x13842994027804e 0x18a64a9862886eb 0x254e20183fb0bf1) (w 0x2492482c4671209 0x4f4239492587da 0x8a44b04967870a 0x1ad24b4c5330a5a))))))) (q (q (q (q (q (q (w 0xea4b5c6950336 0x8e06080bd0046 0x94a4b6c3550895 0x1441e448d791ae) (w 0x17040c3496f80b2 0x18d433345c18b12 0x622333c62f0a7a 0x612426c435109a)) (q (w 0x9e4192480b9016 0x1624348862292e3 0x25ce34585888d23 0x19fe33f86810d15) (w 0x1a2e2bd86818b12 0x1af2300c601065d 0xc5439f497588ae 0x25e61e7849692ef))) (q (q (w 0x188a31cc639096d 0x17dc2f746238c6a 0x162415d86930bdf 0x25f608082d912f7) (w 0x25fe2218031088d 0x260619c83cf0789 0x260e1e4802d0789 0x19fe2c4867f0af9)) (q (w 0x16224c2c1ff0649 0x196e32d868f8d1e 0x261e4bf835f0885 0xd824c4c44d0885) (w 0x168a4c5c3c51306 0x118c24b498d88c6 0x26462268496931f 0xb1c164802f03c5)))) (q (q (q (w 0x265608681849327 0x265e1d583a7092d 0x12da343c6870b11 0x17f41974999899a) (w 0x266e45f857a8bfb 0xcc1ae499d8a3e 0x13224cfc4c10986 0x1fec26449a186b2)) (q (w 0x13842b447fb8982 0x26960fa84f09347 0x137a2ffc5ff065d 0x7ae25b84bd03d6) (w 0xcba4d3c463130d 0x18d431748dd91ba 0x18d608682ba8c5f 0x26a63a587f90e9d))) (q (q (w 0x24ec4d5c45d130d 0x25de4bb86fa9277 0x183a4d6c2fd063d 0xf3c293460f8cb6) (w 0x16244ac84708cb7 0x126c212849c92b3 0x26c61a083b8935f 0x14b24d9c3550885)) (q (w 0x1dc44e49b589c2 0x26e603b8186936f 0x15b24ddc0770d3d 0x6ac0f049bd85ca) (w 0x129e0d884a683c3 0x84a149c1af0525 0x6ac0f24213835a 0x1fa62c787e883cb))))) (q (q (q (q (w 0xd2a26dc4ab09b5 0xca41c5434b864e 0x8360d2820c8717 0x137a26ec4ab09b9) (w 0x12bc2a944df8956 0xa2e0d3828a8aa7 0x1022144c1a70511 0xcac20544098656)) (q (w 0x82e0d2820a8817 0xd220e8c1a303a1 0x6a42524349864e 0x128e0d484a2894b) (w 0x1e7212dc58f04b5 0xc544ca48d391a6 0x22e60d288b8932b 0x2572428c31510a1))) (q (q (w 0xcac4a9495d8652 0x2236198888c92a7 0x1a2cec59d000d 0x1654003459f8b3e) (w 0x165e2cb80068b2b 0x6ca003c599000d 0x171c0d945998b8a 0x6ce2e581b28b8b)) (q (w 0xcba18cc5f30631 0x186420e432f8bf6 0x16263498588883b 0x16d22d8c5f70b61) (w 0x17dc2dc45b58bee 0x171e33c85d08b73 0x16522e5c67b0ba5 0x19ec2e245958cf6)))) (q (q (q (w 0xcbe33d832e8b8b 0x17f22cbc66b0b2d 0x194400345d18cd6 0x1676319859c800f) (w 0x17c22e9c6330bfd 0x17d42cf45f18bea 0x6ae0d580148b3f 0x520dcc1b90029)) (q (w 0x68400a41b18362 0x6b60d680148343 0x520d7c1af0029 0x1c9c00a41b7836e) (w 0x17d637c80148be7 0x522fbc72b0029 0x1ccc00a45fb8e6e 0x17fe36d80148bfb))) (q (q (w 0x5230cc73b0029 0x1a7400a46338e5e 0x3600681c0802b 0x702008c0110381) (w 0xcb425240138026 0x128e19684a28383 0x128a0e0c4a90381 0x12444ca44a38952)) (q (w 0x19461d08496894b 0xefa335c3390789 0x209423a84390302 0x1a3434788790c3e) (w 0xe144d8467992e6 0x21e4305467b8e86 0xf3c1f3867a8d27 0x6ec27985328cf7)))))) (q (q (q (q (q (w 0x23ec34ec5190452 0x4400681ae8db7 0x1c9e43c89728df3 0x14c2395c38512b5) (w 0x135441c472f8756 0x364488473389a6 0x1a1c29247378016 0x256e31481868e77)) (q (w 0x10d24cac59d0bc9 0x5d2427c561109e 0x12924d8c309029a 0x16fc0c349bf827a) (w 0x64a4e0c3bf0b7f 0x11cc03586fb026e 0x209431783bb12ce 0x270e1c2868f1012))) (q (q (w 0xf144e2c055071d 0x26cc3a149c78796 0x14cc11485189393 0x193c34749cb8a5a) (w 0x27363a6874f12ca 0x5ca4e7c3390ff5 0x27460a581930096 0x254a4e9c3110645)) (q (w 0x2756239847508f6 0x1b437d8193026e 0xd0c19d806b00ee 0xfd41dc83bb0d3e) (w 0x1c543a4849b079e 0xbf423d858093af 0x97c2d083230c02 0x1a7c26c84d704aa)))) (q (q (q (w 0xf3c1f4851f0a4a 0x1c543a087490936 0x1f40c189d484bf 0xee41dd83430676) (w 0x1a1e343851e8307 0xf3c1fa89bb0775 0x275623e89669377 0x3b24ecc33508d5)) (q (w 0x5cc0bb80d1055a 0x183c1dd49db8322 0x277624289548c1f 0x15f24efc0530425) (w 0x3438b49e1917e 0x279600889e38026 0xeea4f3c1c3098d 0x16fe03b83d90b7e))) (q (q (w 0x24ba4f4c13d12a1 0x13844b449eb8236 0x1cee284873a93db 0x112a4ecc9d9092d) (w 0xf9c24d49ef86b6 0x27ce17e832293e3 0x44c0d649f584aa 0x27e6349846e93ef)) (q (w 0xe1424584010cf6 0x18ea33dc3e70e86 0x20cc238463b90b6 0x11c443d84349067) (w 0x100422b80fb13f7 0x15ec43a83b893fb 0x10e243ac509070a 0x1fec0c8833901de))))) (q (q (q (q (w 0x4dc09e849f0df6 0x27fe20084710a7a 0x1d1c49f848b1391 0x213e080884e9393) (w 0x190232ec62f0cb9 0xd0425b846f0c5e 0xba44f24641870a 0x141c2984a0185ce)) (q (w 0x2816284874c9407 0x151c3a584cd133a 0x273c43a499d8e9e 0x1d4c2a3874d094e) (w 0x27fa43ac74f0ea2 0x19f430d86270d12 0x151c3a685090af6 0x1d0a4e7c74f0ea6))) (q (q (w 0x273c3a289b310ea 0x1d4c23b83cf133a 0x28142bd49cf8ea2 0x273e4e7849c93ff) (w 0x1af439f82d90abd 0x1bec3a5811b099a 0x12344e4893b11ce 0x1a0c3f189cf127e)) (q (w 0x109423b874f13fe 0x1d1c24186dd0842 0x1d543a887530a8e 0x1a0c2bd49cf866e) (w 0x14f447d86650a0e 0x10043a684a10cf6 0x1d2c3a887530a8e 0x25840dd84f2940b)))) (q (q (q (w 0x281e1f388fb1396 0x11dc5028745130e 0x1d543a38421084a 0xc62502c9cf066e) (w 0xcec159850d0ba6 0x26ec2a0855f0af6 0x19943f1867d0772 0x18b43158627104a)) (q (w 0xe144e184cb08de 0xf3c1f38743133e 0x1d1420087410e92 0xace3a884770a8e) (w 0x11bc29e84f70af5 0x189c344831990b6 0x151c27bc66d0cde 0x26ec4ba855c9377))) (q (q (w 0x129c15989cb0996 0x104c3a284010e9a 0x1d1c24186dd08ee 0x1d543a887530a8e) (w 0xace50289cf066e 0x2ae03582550155 0x58417e81930646 0x15fc37d813702b6)) (q (w 0x21e442d89d508e6 0xee4309860b0b62 0x11dc1e783f50d3e 0xce43a6849d070a) (w 0xacc4d984430e86 0x1b742108425140a 0x1d4c2a387470906 0x273c19b87550ea2)))))))) (q (q (q (q (q (q (q (w 0x2724503893a8567 0x108421289cf0566 0x2ac34f42b3866e 0x1bec1f481930646) (w 0x56c0b082fd0e86 0x16041c28137027a 0x189c42d846f08e2 0x197c32986550b62)) (q (w 0x142423b83cf0a3e 0x1d543a7874d093a 0xf2a055c4010dba 0xe3c02a800906c2) (w 0x19ec32087431316 0x268c3a5874d0942 0x11dc3a284010156 0x132c3a887470906))) (q (q (w 0x109421582b30ad2 0x18241dc40ab866e 0xf3c24e41618a3e 0x1d34284838502c2) (w 0x1d3c2d189b30e86 0x110c19c85690996 0x268c40e89a682c3 0x1d5421080ab02c2)) (q (w 0x109421582b30e8e 0x20742d140ab866e 0xacc05589c91276 0xcdc21284210856) (w 0x5dc05a83228157 0x1fec3a541618612 0x182e07784488567 0x132c309c99f0e95)))) (q (q (q (w 0x19ee01581aa8c83 0x1582427c2d9109d 0xcec4ae46718ce2 0x14f24bac3431277) (w 0x1dc2e049a78a8a 0x171432284da8b83 0x13fc32786208b8b 0xe141a084a10866)) (q (w 0x2240ca46458802 0xc9412a80ac9387 0xaca4e4c2cf025a 0x19fa159c3390682) (w 0xf3c24d467f8a12 0x28160ce8950939f 0x12624c2c1fb1309 0x21e40c14a078156))) (q (q (w 0x188430e8385104a 0x3ec21a874d0eaa 0x60e38a87490df6 0x8944f1c30f13c5) (w 0x2826192832104f2 0x10cc29e849f0565 0x1584336861b0d12 0x1d4c1fb8a09059e)) (q (w 0x9ec4f142b38e86 0x278e192832104ea 0xd0c19d80f512b9 0x189c219843513ae) (w 0x158433688770c36 0x274415989e3059e 0x10a420987150e92 0xf3c20087430306))))) (q (q (q (q (w 0x1d1435e80ab0936 0x281c226833708ba 0x60e3a987510a8e 0x19f419082fd0afd) (w 0x11bc2b08627059e 0x11f43a683851376 0x1d4c2a381830dba 0x11743a28401089a)) (q (w 0x1d0c3a88337140e 0x1ac07781948307 0x209430f83bb086a 0x1d52159c62d0c56) (w 0xacc23a41838306 0x1bec4ae8191026e 0xcec07780fb01ea 0x1d2421984350686))) (q (q (w 0x1d0c3a284010e2a 0xacc0c186908567 0xf3c35e844d0826 0x281c22e80ab0936) (w 0x15820c1c751066e 0x19b412f8541052e 0x142432c866310b6 0x1d34310861d0c36)) (q (w 0x100437d80fb086a 0x151c24d83e70e9e 0x144c28888388567 0xb7426b825f0c3b) (w 0x19f42b0855d05b6 0x1d043a486530cda 0x126c1f3874f0e2a 0x26c17181e284bf)))) (q (q (q (w 0x6543fd82c9059a 0xce4077849f0506 0x10cc21a853d0a82 0xacc12f861b0d12) (w 0x104c2a3884f0e7e 0x100435e844d0ea6 0xcdc503845d0e8a 0x126c0c183e70ea2)) (q (w 0x95429341838156 0x97e167855b064a 0xc9419082250501 0x19b412f85628567) (w 0x97e336855d0ca6 0xc820c1c1830ea9 0x60c3a3449f85fa 0x156e22e84988307))) (q (q (w 0x60c0558337127e 0x60e18383228157 0x3ec44e462184ea 0x275e270899e93a3) (w 0x281a4f1c3f9088d 0x2ae055833708ce 0x15c2503c4670931 0x11f42384a0985ca)) (q (w 0x24b40554a0b827a 0x1cde06f8736941b 0x1902333c66708dd 0x26ec333855d0942) (w 0x10043a684a7070a 0x1d442a387430e8a 0x132c4b4874e8c83 0x1f8c33e855d13fe)))))) (q (q (q (q (q (w 0x199e23b862b0c4e 0x1a7c33b85b501cd 0x1c5c16c891b0ac2 0x27ac08c81130e7e) (w 0x4dc0a0819101de 0x199c4b384730df6 0x190435e874d070a 0x12141d283ad0dba)) (q (w 0x1c543a0874908ee 0x1d1c3a180ab0722 0x1d442a38a0d089a 0x21d44ce46418ea6) (w 0x1d4c3a8874308fa 0x34c15480ec8ccf 0xc240bd81770642 0x19de0a689da81a7))) (q (q (w 0xfb433380d30db9 0x190424d83cf0752 0x1d543a380ab066a 0x1906265852c81a7) (w 0x199e19786030695 0x15ea205c8dd0815 0x36420847158a12 0xc8a43ac4490886)) (q (w 0xe541dc48dd84fe 0x9fc19243958732 0x246e08e89ee8733 0x1c522d0c5a10c91) (w 0xdcc26149678a8e 0x190425b499d8992 0x26ee1ad84488c83 0x126a4f5c2a10525)))) (q (q (q (w 0xfb44ec49ef924a 0x100439549d98156 0x1d344ec84770e8e 0x27ba4ecc7510e8a) (w 0x1d1c200872b08ee 0x1d144ec83330e9a 0xd0421949d98ea2 0xcd42358a0c93ff)) (q (w 0x259c3a64a0d8156 0x216c506893708ee 0x1d444ec874f12e6 0x27ba4ecc7530eaa) (w 0xdbc43a455b8ab6 0xd4c43a4a0d8666 0x138c4e54a0f8666 0x3bc4f14a118662))) (q (q (w 0x34e1d880d293c7 0x34c2308a0d0939 0x5044a940d393b2 0x284e08c844893b3) (w 0x78250ac2e5063d 0x285e26184c10066 0x117e232845f066d 0x267e2608371133d)) (q (w 0x268c50cc42b0555 0xe943eb4a1b89c2 0x13a415547d7884a 0x4bc0c44a1d8666) (w 0xde4155412f815a 0x171c1054a1f8666 0x199429e45c78b32 0xa441664a218d1a))))) (q (q (q (q (w 0x12ea512c1151447 0x28a62b48a278996 0x2aa515c2af0aad 0x155a516c333066a) (w 0x25e2517c4f1037a 0x14dc2bd4a3188ee 0x19f428f8a310e56 0x1d443f589cd0ca6)) (q (w 0x1d3c2848747070a 0xaac26584e10e9a 0x28c63aa8a2d01a6 0xce41a088750e89) (w 0x249427f85070c82 0x25cc4e6863d0c9a 0x28c43a584a10d1a 0x1d341c287510eaa))) (q (q (w 0x2572320ca2d0e8e 0x27fa083c33b020e 0x4dc0c849cd8802 0x28c634889cc93ff) (w 0x3ec09b81910df5 0x18bc21a847501de 0x1d341c288090c46 0x118c3a286bd0802)) (q (w 0x1d443a38641089a 0x3e40c240d381a6 0x1bee1fc89868c83 0x19aa519c307063d) (w 0x189c219846f0702 0xd542604a358c36 0x28e60478192946f 0x28ee1e283711315)))) (q (q (q (w 0x15b251ec4a1096d 0x1ff42244a3f8aaa 0x181c1c547fd86ae 0xa1429f438b90c6) (w 0xd3443a46078a9a 0xcbc3014a418666 0x13540e484b8865f 0x290e086818889ab)) (q (w 0xf2251ac4011469 0xac0f04a458702 0x132c12a8520948f 0xc82524c56b063e) (w 0xe8447a4a4b85ca 0x293626584c691eb 0x231a527c3a30a59 0x27141e548c787be))) (q (q (w 0x64a4e2c3551076 0x1a72528c3cd00b2 0x293c4e5469d8746 0x1a7634e88fa949f) (w 0x258a529c3810799 0xe844844a5589ca 0x1fde3fb856294af 0x12da52cc5e30511)) (q (w 0xd641e6436b86d6 0x297620f841094b7 0xd5422480d91365 0x37406a896c94bf) (w 0x13041bd87fa94c3 0x29960f881e094c7 0x296a533c4010869 0x10042194a69871e))))))) (q (q (q (q (q (q (w 0x26a62a389a894d7 0x2132536c371138d 0x126a426c0fb0802 0x1d0c5168a6f8bce) (w 0x4440c84a7181a6 0x151c200884e94e7 0x22c63f588b094eb 0x28b42f38a6d0939)) (q (w 0x121405580d30e86 0x1a445354a7194e2 0x1d4c47d89a88d23 0x28b42f3846306aa) (w 0x26a622680d30e86 0xce44d486910e89 0x121c198888d0756 0x179c24e849b089a))) (q (q (w 0x1d1c0698743145a 0x34e3a88a710eaa 0xc82348c283058d 0x279450089a9860a) (w 0x1d3c2c5875309d6 0x9d4538c0d30b1a 0x34c2c6874f0a62 0x241428a8a7094ef)) (q (w 0x162c3a9858d0e9e 0x145653b849d01a6 0x1d3425386450c25 0x11a423187450ea2) (w 0x9d45008571089a 0x145429685330a0e 0x16343a787430e8e 0x1d54069858b0ea6)))) (q (q (q (w 0x184e1838a008a2b 0x1d4c2958323064a 0x16343a785150b16 0x1262322c0d30eaa) (w 0x1d4c23385690856 0x249432280d30b16 0x1d542c6874f0a2a 0x3e4428451581a6)) (q (w 0x21464ad89d48c8b 0x256e19b83ab0a59 0x29c61d589b51475 0x2414231849b0742) (w 0x1d3c1f3858b0ea6 0x127428a80d30b1a 0x1d542c6874f07ce 0x2412069c0d30a2a))) (q (q (w 0xba42b8451587ba 0xc842158a2a94ef 0x109c2ab4a798ada 0x15aa53ec56b14f7) (w 0x155c2b54a7f855e 0x2a0e18088389503 0x19c62c285470ce1 0x1872542c5470ea1)) (q (w 0xb1a543c5510a9e 0x3640d54a8985da 0x52442940d9805e 0x1da422b86be9517) (w 0x15c01781ac951b 0xf341f0838e951f 0x112420f880087c3 0x1872548c90106ae))))) (q (q (q (q (w 0x2a2a549c4d709b2 0x5142ce4a8b8296 0x120c19b4a958286 0x2a6624b8a97890a) (w 0x2a6e009801110a5 0x299254ec5470a79 0x2a6a532c02b048e 0x3ec35f4a9b801a)) (q (w 0x9c6138824e953f 0x93a529c06b14a5 0x25c1e64aa184ce 0x235c0f282529547) (w 0x2a9e0e984c2954b 0xf2a554c14d0325 0x54c4294aab813e 0xfa424d4aad82aa))) (q (q (w 0x274e13989d2955f 0xc82558c14f02e9 0x7e40134ab3861e 0x2a6a013c0b9017a) (w 0x2ac205ec311061e 0xdfc01141f981d2 0x792558c0c10402 0x74c1264ab583ea)) (q (w 0xc1c1828a9a956f 0x2aee00781249573 0x19a55ec3ab11f5 0x2afe0b981750456) (w 0x2b0609e848d030d 0x8fa4d3c665134d 0x1fb44684ac38386 0x28642b447ed839a)))) (q (q (q (w 0xaac51785a291a3 0x15be2a2856e8557 0x112250cc5a91585 0x6ba06cc44301b2) (w 0x1122517c0d70052 0x35c0d74ac594ba 0x18fc45383ca958f 0x1ffe3ff83ca8c7f)) (q (w 0x94a453c1db0595 0x2942564c1ad0356 0x44c3924a51812a 0x7d40f04acb8232) (w 0x1122566c4c10992 0x2b3e1ab8901083e 0x228a52dc09b14b5 0x44c0c84ad18136))) (q (q (w 0x2b561bd84c695a7 0x2b3256bc3550991 0x71c45b4ad986aa 0x128429e41c7839e) (w 0xc9c197834895b7 0x2b763318540865f 0x25b256fc5a90475 0x1ffe1aa88f10ffe)) (q (w 0x10ee20f843b1001 0x23a2478c2751465 0x23a62258447005a 0x2b86015802d0991) (w 0x2b8e08b8111103d 0x2b1a55dc0091575 0x2b9616582c7022e 0x1322459c8b30af9)))))) (q (q (q (q (q (w 0xd4446d4ae7894e 0x272c1b983ca86a3 0x138426143e587ca 0x127424185e691b7) (w 0x2bae06a890e95d3 0x6540c983cb0062 0x24e2576c82f1262 0x24e6192856b136a)) (q (w 0xdc41b08337125e 0x23c24e84250462 0x141c4988aed0136 0xbf42bf85450b02) (w 0x160c41783210f5a 0x271a577c49b08ee 0x176442d8aef111a 0x1094576806b047e))) (q (q (w 0x24c42c3849d0936 0xaf2577c32504aa 0x40416c825f1092 0x14543d58941099a) (w 0x12242c38583089a 0x24c41f38943079e 0x115c16c88a084bf 0x15c43d687ab1282)) (q (w 0x250c24483cf04be 0x64a12fc93107ce 0xf041ac819515d6 0x97c49e84c71143) (w 0xfa415981f103f6 0x20bc1928aef07ce 0x97e11884891262 0x2b9c49888a1105d)))) (q (q (q (w 0x97c0e181cd127a 0x2bae47a849a9143 0xf241e5834f093a 0x130c2b2893895df) (w 0xcdc1d5846b094e 0x2bbc04782310386 0x24c412f81cd127a 0x228424d8425105e)) (q (w 0x24e41a78ad49273 0x97c0e6893d0386 0x97e450849d1262 0x228608882910591) (w 0xbc0ca4939905e 0x2b9449c87250136 0x24c4417825f0eba 0x161c3f6425f8912))) (q (q (w 0x45c088890e8fdb 0x151c3d64117905e 0x21ac0c849398f52 0x45c0ca809b0912) (w 0x2bb256ac82f1262 0x24c4417808f07d2 0xc41c783cc95cb 0x2bb406a83dd0e4a)) (q (w 0x122449881950326 0x129c3fd4aed905e 0x1eac08087ed127a 0xb3c22685151282) (w 0x250c1f18489108e 0x22e23f6c93107ce 0x16040e581c505fe 0x16a442d823f047a))))) (q (q (q (q (w 0x23bc284865f0caa 0x1b9c3d285870b06 0x12643d684770906 0xf044a1825d0fda) (w 0x1e841e783e70bce 0x30c03588470ee2 0x26c244883f1082 0x285a3f6c82f1262)) (q (w 0x8c41748567094e 0xcc44468361125e 0x1094498809b090e 0x2bb43f6849d0936) (w 0x2b544178ae50d4e 0x13e249ec48904be 0xcdc4e380ef069e 0x5242428191120a))) (q (q (w 0x8c428d825d127a 0x24c404d883f1082 0x1fb424e849b084a 0x122457286a715da) (w 0x97c56a8847105e 0x159c1bd846a869f 0x10941a7894312d2 0x2bb43f6849d0936)) (q (w 0x2b542448ae50d4e 0x1fbc4b3425f84be 0x13e628a849a869f 0xe841c747ed8932) (w 0x21061b983608fdf 0x64a423c5090af9 0x97c04a800910d6 0x97e41784891262)))) (q (q (q (w 0xd8249ec0270bd1 0x52c0c94ad586e2 0x2aec447836095cb 0x6540048a5100ae) (w 0xc431f488f8326 0x64c06a888f0e4a 0x97c41e893f032a 0xf8c244883f105e)) (q (w 0xc4392488f9262 0x35444783cb12de 0x122441e81950326 0x24c412f882f107e) (w 0x20f617c825284bf 0x17602e805f116d 0x1a6202fc4a10a7d 0x1a8a41fc0790106))) (q (q (w 0x223e41f870100ea 0x149a4b7c3410779 0x17741204aed87b2 0xc5c18986fc8bbb) (w 0x2bc6041889c95df 0x64242ac1cd10a9 0x16742eb4af3829a 0x9b43574af58416)) (q (w 0x4400685fa95ef 0x9a4131800c95f3 0x2bf604c819495f7 0x11cc57fc6930775) (w 0x2c061c283d90b0e 0x6b4581c1ab0499 0x19ea582c011001a 0x19ee127824d00a2))))))))) (q (q (q (q (q (q (q (q (w 0x2ae4183831313c9 0x27c580871e960f 0x11f4564863300d6 0x21ac2fe80150bfe) (w 0x2c060a68155026e 0xbea4bbcaef12ed 0x4c5824aef8526 0x2c262108410960b)) (q (w 0x2c2e00680110be9 0xe1447786090775 0x4c585460987b2 0x1614459855e9617) (w 0x161c2c286089167 0x142426688b28c13 0x2c36178824c9167 0x2c3e04980990371))) (q (q (w 0xd72588c0990359 0x7cc1264b13933a 0xce42644b1583ee 0x2c6606d82cc962f) (w 0x65258dc91b11d1 0x24942994b1d8236 0x2c860f981e4963f 0x2c8e127824d0132)) (q (w 0xee2592c0fd01cd 0xe141dd43b9870a 0x2ca60a48ad2964f 0x121424d83a902f5) (w 0x9b40d6824e9657 0x44c08c8155002a 0x2b4a596c1950326 0x24c00a4ad382a6)))) (q (q (q (w 0x2b4c5968099011a 0x2cbe08d8868965b 0x320ecc1d90599 0x2c42598c2e705d2) (w 0x6b2588c21115a6 0x2b4c58881950232 0x5545644b118422 0x2b4c0ca81930232)) (q (w 0xc8c1378b009667 0x2cb405382f3106e 0x2b4c59980930132 0x9bc30485fc9603) (w 0x18cc5658b0304aa 0x1ac5888b2d106e 0x24c04c809f0e3e 0x2c040c88ad31666))) (q (q (w 0xbec14f8aee9603 0x297c2b38a369607 0x2cb620683369623 0x46c042808910d1) (w 0x2cd617a82cc9667 0xb9454d83131401 0x112a500c2e905ce 0x2cde0168ac5958a)) (q (w 0x2ce65698119032a 0x2ce455683130e2d 0xc8c10f8aef02aa 0xc1c17382e515a6) (w 0xefa59dcb011402 0x1d724fcc58713f2 0x214a59ec7470626 0x1e2a38bc7170626))))) (q (q (q (q (w 0x151c3e24b3f91be 0x1acc2a386ae9683 0x2cbe59787169687 0x1d445a2c47d0ce1) (w 0x2d1e36e87550ea6 0x2d2624c892d090d 0x2d143b34b4b945a 0xc4c36f87690ed6)) (q (w 0x25844b14b45968e 0x151c45987650932 0x1dac3b387630ec2 0x2d2a459c44d0ed2) (w 0x2d1422688b30626 0xbac0ff81f30986 0x161417e82a70612 0x129c59d88a5059e))) (q (q (w 0x5540c8811b167a 0x2c045698b39165e 0x2cee14f82fa9167 0x46c02988b31605) (w 0x2cbc0aa81910326 0x22ce5808ad31672 0xa7c0df821305f5 0x161c2c28a749607)) (q (w 0x161c4fd4a7588ae 0x1d94189874e93f7 0x1d6c1898744965f 0x11f420089fa9697) (w 0x1da43b5876708ae 0x1d425a6c6bf0dbe 0x1af43a9875514ea 0x53459e8b4d0626)))) (q (q (q (w 0x2d2c1738b03026e 0x2c0e4598abb01de 0x2d2423e844d13f5 0x1d5409b814d0dba) (w 0xbea36ec585145a 0x1b74517c193145e 0x7dc20089e5043e 0x2d2c07783230ea2)) (q (w 0x2cf458188b31576 0x132c32d849c969b 0x113431685690cb2 0x161c2c289fb08e2) (w 0x12844d3862a8ad3 0x10043b084710ad2 0x1d8c3b3847d0992 0xc4017876b094e))) (q (q (w 0x4dc0a68aad0dbe 0x87c5978b3d145e 0x7dc1758a9b0c42 0x2d34189832304aa) (w 0x3bc5a585871606 0x2bba2b4c8b31576 0x1d82316c2fb01ae 0xd044fc465b8942)) (q (w 0xe14200847d0ec2 0x1d8c3b3876b0992 0xac0168759094e 0x15a40ca88cd00d6) (w 0x1b7c55688b31696 0x269e4bb875d029a 0x2dc05f83a900d1 0x269e17989a693f3)))))) (q (q (q (q (q (w 0xc2417e82cf1689 0xc1c500876908ae 0x1afc4d381910ad2 0x2cf44bb88b31696) (w 0x1d4420086dc934f 0x2d2c18986bd0202 0x269c59e89771166 0x1d4c22b8b468dbb)) (q (w 0x15a417e86130612 0x22cc5a582cf0322 0x269c18986bd12ee 0x269c18987470dba) (w 0x184e1828b068ad3 0x14f41a3854d1171 0x192c34484390a02 0x1004250867d0c36))) (q (q (w 0x1d8423e850911ca 0x1d7c36f87630ece 0x161c2c2873f0eae 0x1d4c515856a8dbb) (w 0x1af43a88a75145a 0x2cbc26186dd0626 0x219c0f3827b03f6 0xbf418483050c26)) (q (w 0xc9419084a714ca 0x2cf42b4858501de 0x1c5c5698b4b0186 0x1b764bb819112ee) (w 0x1b7636e819312ed 0x64a38bc19112ed 0x1c5e4bb87170052 0x1a843ac86090ec5)))) (q (q (q (w 0x64c04a806b165e 0x219c309827b04f2 0x15a41928255060a 0x25dc38b86dd167a) (w 0x1d0c304874c8e7f 0x25439f83130d3e 0x9e4597819300d6 0xc9412a886704f6)) (q (w 0x1b7459e856912ee 0xc8430983050e2e 0x67c35046138ad2 0xc8417986128d3f) (w 0xbbc12545698ad2 0xe0c4a9424b8646 0x19742924383870e 0xe1428483d908e6))) (q (q (w 0x1a5431f86cd0d86 0x92c12a826d10e6 0x1b54018802f08fa 0x65409b86c70d6a) (w 0x242c385850326 0xc92125c5690132 0x1ada1c3c32110be 0x92c309c6bf062a)) (q (w 0x19760aa81928497 0x4c182828f05f5 0x1b76122826304d2 0x4c38bc2f11629) (w 0xc9419182a7060e 0x24c35d81530dba 0x1cfe12586130ad2 0x92c309865d0d75))))) (q (q (q (q (w 0x184c39f89330e7e 0x1aec36e83228497 0xc240c980990126 0x1afc18a86b7029a) (w 0x2a6a125c24b0ad2 0x19a309cb0b062a 0x5c40ba865d875a 0x64458081248e7f)) (q (w 0x1d0e0c985690132 0x1d1e0ca802f1079 0x1d1a42fc44d0939 0x5542b486330132) (w 0x1d1c3a148678e86 0x20823a3c5690132 0x1ac04f871f0c12 0x9bc00a85fd1592))) (q (q (w 0x15a4118825504da 0x5543a3872510ce 0x2c5458246098e86 0xc8c1778307060a) (w 0x15a43a18609064a 0xc940f9801285df 0x24cc1774609860a 0xcc419984868e87)) (q (w 0x208612283228e8f 0x932433c747126d 0x28bc18386dd0c12 0x6442b48743001e) (w 0x2082177c2ef02a6 0x15a43a182ef05e2 0x1d9418a870c85df 0x1d0e17483248c13)))) (q (q (q (w 0x184c2b487170649 0xbbc1918307060a 0x3c0a7873e9043 0x1c1423e896690e7) (w 0x269e337885b0e16 0x12744968a0d07ed 0x1334381870914be 0x15842af844d08ae)) (q (w 0x22ec43986d7134e 0xb9c15487110e1e 0x9bc131826d059e 0x1c2a4d3c713060a) (w 0x269c19049fb8a12 0x9bc304824b0b0a 0x98c1348613060a 0x269e17785691042))) (q (q (w 0x133422689b30ec1 0x14842b083f90eb2 0x19643f18a0b13aa 0x19f434286830c4e) (w 0x11f44fe857b0eb6 0x1d8c3ae8509027a 0x21cc3b386df0a8e 0xb3c17382a90ed2)) (q (w 0x95412585870b0a 0xc543b583050c12 0x9bc1348613134e 0xbbc410826d04c6) (w 0x269c18a83870ad2 0xe1a342c5690462 0x208618a85690462 0x126c2268477069d))))))) (q (q (q (q (q (q (w 0xd3e2a38585093a 0x21ce23b844d0931 0x216c3f189670ac2 0xf3c29286550cae) (w 0x1d9c2848547069e 0x1da416785850ec6 0x9bc304825505ce 0xc543b582ef0ad2)) (q (w 0x208618283231042 0x15a419187171571 0x15a41188387062a 0x9a43094387862a) (w 0x15a4410838704c6 0x1f942b0438785de 0x12641e7844d0a4a 0x1f962848585069e))) (q (q (w 0x2086223897f023d 0x1f9424a87031612 0x1c3c45d834f14ea 0x1a14125870b0e0a) (w 0x1c4c30482550dfa 0xb9c38882cf04de 0x9a430983050642 0xe1c177856904c6)) (q (w 0x2b840ee82508497 0xc1438b8b0a8c13 0x92c1918325060e 0x92e2b482ef070e) (w 0xcda177c4a70985 0x9422b4c3ef07e6 0x2692309c029005e 0x1a162b5856d06f6)))) (q (q (q (w 0x109c19989a50ae1 0x14824d2c6850aae 0x9f458549a7899a 0x249450849fd84ee) (w 0xe143074a018666 0xe14382460f8916 0x28be1c284729457 0x29d624c842b1691)) (q (w 0x104443a800b06bd 0x163428486869603 0x2c0e1bd84f48d0f 0x130a583c56703fe) (w 0x20ac11f4b2f89ce 0x213e22b884e967b 0x271a5a2c2e51465 0x2d1e4c583610742))) (q (q (w 0x1a3a5a6c2e5058d 0xfda3fac4a10fea 0x13d25a7c09f011a 0xb8c1924b5186f2) (w 0x44458c8a7296a7 0xccc19a83f68223 0x2d561c287c89633 0x12e2330c6610af9)) (q (w 0x14c126463b8c76 0xc441878b0a96af 0x2d5e5ab825096b3 0x2d6e13d82751615) (w 0x2d761f383f5111d 0x2d7e17482e71615 0x9425b0c1010d6d 0xf925b1c1fb03ea))))) (q (q (q (q (w 0xe3c3ec43e58662 0x13ac45547d98662 0x19060cc864096cb 0x2cc400880130c65) (w 0x2262598c2e905ce 0x23d45384b678126 0x9ec13a8a9a94e3 0x9cc13c8a9a96d3)) (q (w 0x126c22e85e696d7 0x2dbe47f849c96db 0x1d6a5b8c0830eb1 0x10c412f4a9f953e) (w 0x2c2606e8b0884bf 0x23ba571c11b15c5 0xc2c0fc48ef8b1a 0x1be600986f883f3))) (q (q (w 0x2392464c58b1191 0x122453348e58b1a 0x76608e81d894cf 0x26e2505c48d1415) (w 0x122c4ea49b98926 0x28361bb8a0c93ab 0x27a24e6c48b1399 0x124452149e98332)) (q (w 0x223619a888c8923 0xe2a205c32b0815 0x122c518438b8652 0x290e0d28af49463) (w 0x2d9257ac0291635 0x163c3fc4b1b8376 0x255e2c589568ff3 0x18722dfc4930b7d)))) (q (q (q (w 0x12ac549461d895a 0x12b62568a869527 0x71a426c48d1099 0x12ac39941c78346) (w 0x4a609489c88e67 0x49a33cc4930cf1 0x29aa091c1230016 0x119452041278912)) (q (w 0x124618a849088cb 0x1caa4b3c58f12cd 0x27c31f472b8916 0x27262448a348c7f) (w 0x1cfa51ac47d1191 0x3c18780e90292 0xb9c53f83208e7f 0x29fe25084b894d7))) (q (q (w 0xc7a285c50b1071 0xb7c18f4a87914a 0xb8c16f8b0496cb 0x2dd648289bc96e7) (w 0x9425bbc3310a31 0x27925bcc06b0386 0x1f025bdc2e305be 0x11225bec78f0682)) (q (w 0xa41654b7f86be 0x2dde5bb84f29703 0xd825c1c14914e5 0x16c2c94b858fb2) (w 0x130c4ce84f4970f 0x1f0426687d49713 0x10841fb84969717 0x23925c6c333066a)))))) (q (q (q (q (q (w 0x1cc0564b8f88fa 0x13762d084dc9723 0xd425c9c1f11511 0xa9416443518136) (w 0x2d641904b958ad6 0x1ef426687d096b3 0x2e660098ac8972f 0x98c1348afb0022)) (q (w 0x4400985f69737 0x2bee134826315f6 0x4c30c4b9d85be 0xb945cfc00d0022) (w 0x2e860fb826305be 0x1602589cb130991 0x1e7a5d1c57f095a 0x2e9e3cd8ba58a8e))) (q (q (w 0x21c25d4c3850a09 0x18845b94bab961a 0x2eb6137824b064a 0xea5d7c0d502ad) (w 0xc14582403b86fe 0xc5c4f2437f860e 0xb7c1904bb196b6 0x2eb418289771767)) (q (w 0x9d413d8bb0976b 0x2c2a5d8cbb5175a 0x18841718b7b062e 0x2ed45d68977064a) (w 0x100429e4bad9762 0x1c2418b874a9763 0x1c4c18b8754976b 0x2ee622b86b6976f)))) (q (q (q (w 0x2eee1a783cf11dd 0x1d425dec48511fd 0x19d432c874d1776 0xc8c12a8bad0e9e) (w 0x2efe4bb8b7b060e 0x2ac40a82c305dd 0x1d143a5849d125a 0x113422b84cb099a)) (q (w 0x16145df85610abe 0x25dc5db8bad0e9e 0xc145c989e4977f 0xc941908bc1844a) (w 0x2efe35e8bbf12ee 0x2a025e1c2e51269 0x2792540c1bd03f6 0x28b45e18a811352))) (q (q (w 0x2a225e1c2e50b0a 0x28b42ab856b03ea 0x279418282e50b0a 0x2f0c50a8b45060a) (w 0x128431d857c9787 0x1d3431dc5850a12 0x70c0eb8bb5099a 0x1d4c4bb8bb70e9e)) (q (w 0x2794544875105fa 0xb3c18f8a33060a 0x25dc5e18753177e 0x2f044bb4bb5975a) (w 0xc040d94bc18642 0xb3c5e08bb4978b 0x25dc5e18753177e 0x27945bd89a8976b))))) (q (q (q (q (w 0x2f0613c8273177f 0xc94191830716f5 0x1d4a5e0cbc11787 0x2f1e1728a85950a) (w 0x2f1c1598a811509 0x16145168bc11786 0x2eb44bb8bb7176a 0x20dc2a38af892ef)) (q (w 0x3400880130c32 0x2a061318182945b 0xb8c17282df145a 0x2a044bb4a8592ee) (w 0x2ede5d08b72976b 0xb7c5b982471735 0x113458484429783 0x1f941e0812105f6))) (q (q (w 0x18cc0d68817069e 0x2bec1668af90bfa 0x9542e4831b1736 0x3437c80110026) (w 0xb3c5d68bc116e6 0x2edc17182df150a 0x2e6a1a7c977176a 0x34008826d0146)) (q (w 0xd3c17182df16e6 0x6c21a7cbb512ee 0x1f9600680110026 0x2eb41a781db1711) (w 0x2ed43f282e512ee 0x1be21a7c2df05c6 0x4c0d54977851a 0x2dce1318a32950b)))) (q (q (q (w 0x1e2a5cdc4230aad 0x1f2a5dac6af07b2 0x1eaa5dbc7cf0a8e 0x1ea25e0c6f308fa) (w 0x171a5e1c6f108fa 0x151c3b445c78432 0xba4134831e978f 0x2f2e07d8a669793)) (q (w 0x2662546ca8d0eb5 0x10ac1554bcd8942 0x2f46266855e979f 0x59407180e500b9) (w 0x4e42cf40e382ce 0x9e458540e58276 0xc841928307060a 0x59645f88ee8273))) (q (q (w 0x53c17d416791ca 0x25dc16448bf8612 0xb1a0eac02f03aa 0xb86585897705c2) (w 0x4825e9c9a91615 0xbec06a8bd588c6 0x2f4c1838b45043e 0x15ac0fa89bd0592)) (q (w 0x2d165d6868503be 0x7d45a2893512ed 0x10fc0904b458ad6 0x13c425384c90062) (w 0xb2c14881fb175a 0xc7c163856d06f6 0x17d2278c30705ca 0x11342244bd780a2)))))))) (q (q (q (q (q (q (q (w 0x9545dd4bd9805a 0x1c3433a86590646 0x2c2424c4bbb975a 0xb0416182fb088e) (w 0x133438187091712 0x15842af844d08ae 0x129c38988bb1776 0xb3c2c2870f0e16)) (q (w 0x1c445d6870d0d6e 0xb7c585830705ca 0xb0410f83228583 0xb0616f8b0b060e) (w 0xb025ddc45714cd 0x2e02160c24b05c6 0x2e5453d4b818056 0x486231856b0242))) (q (q (w 0x92a5cac28d0aad 0xb1a090c2c10242 0x29ec5ca81bf03aa 0xb04090856b084e) (w 0x2eb434241218496 0x2a2418f41d583be 0xa342788b0b03f6 0xb042b281d5058e)) (q (w 0xb2a0eac1210496 0x75412582c117aa 0x92c1608b4483ab 0x48609081d50aca) (w 0x7d40fd8a891429 0x4841258a090582 0x148423e899a83ab 0x1c140bc85090dae)))) (q (q (q (w 0x95411382f70e16 0x28cc183842b085e 0x161416382e1172a 0x2eb438687130582) (w 0x282426589bd0a8a 0xb860ea81210496 0x1c0c34488850a81 0xa0c16284450ca6)) (q (w 0xbec21184bf0a42 0xc1c2ab89a504aa 0xb042c281bf1466 0x26f42a28bad0e1a) (w 0x4841258a090996 0xc1417d44278e1e 0x92c2138b0b12ee 0x11f42bd41d583aa))) (q (q (w 0x19540a8885b0dae 0x95401785210bea 0xbcc17b831f0592 0x1c2c382850903aa) (w 0x1c3438982c10b0a 0x132c4de8545175a 0xb84090824b1412 0x26940eb8b0a8243)) (q (w 0xb045d68307060a 0xb2406a82fb0496 0xb040908291058e 0x20cc46441218496) (w 0x756200858708fa 0x18ea170c02917ad 0x75c3848427899a 0xc1c182870d1616))))) (q (q (q (q (w 0x70c17e824b175a 0x151c213442f8a8e 0x1c4c217870e884f 0xb0417682c70e16) (w 0x48609087110496 0xc82217c25d0d31 0x22aa090c1210582 0x16c1e444bf96ee)) (q (w 0x75c4bb44f180a6 0xc822abc2c90596 0x48609082c105e2 0xb062c586811191) (w 0x240a2b2c3e70a65 0x29f4504458784f6 0x1a061348ab68c77 0x15c2342c3410e01))) (q (q (w 0x139c419c56b14f6 0x198429f490385d2 0x202430883be8cc3 0x25456986ba9337) (w 0x123435b89830792 0x24ac4a0846111ea 0x1b1a4d2c4950d8e 0x26cc4a049bd891a)) (q (w 0x28562f387d70842 0x25447f8a5f0d75 0xd5441d83cb0742 0x26f435b8a1515a2) (w 0x269424e49bd9282 0x28560b386cc934b 0xb3c2af85470da1 0x1f8c50a82fd0642)))) (q (q (q (w 0x28562c185270cae 0x6540c98933151d 0x1af404f824f04a2 0x133450a825504ba) (w 0x263424686d30d6e 0x1a5436389410daa 0x179c1f486cf0856 0x26941e783e307ce)) (q (w 0x24ac23b89bd0d96 0x4400986ba9283 0x3431949a5801a 0x6b24dec0130022) (w 0x1c7a50ac013001a 0x29ee0098011001a 0x1e8a547c4e1142d 0x24244bf4b458942))) (q (q (w 0x25fe03c878a9213 0x2dde08680f90d89 0x5ec0ba804d00cd 0x122c2468700809b) (w 0x2a7e5bb8a9e972b 0x7345eac0f90d95 0x1d8c593875897af 0x2f6e0088014964f)) (q (w 0x44009800d0bed 0x1f1c16c86cc97bb 0x2be60098af897bf 0x20ae11e882b0775) (w 0x1efa56fcadf0b11 0x14ca5f0c769039a 0x124c4e04be387d6 0x2f9608682bc9383)))))) (q (q (q (q (q (w 0x6423f0c7e10571 0x7343f04be78052 0x139e2738a768fc3 0x4825f4c6291415) (w 0xe143dc4beb862e 0x2fb61de83bb0682 0x111a5f7c26d0645 0x9cc1914bf181ae)) (q (w 0x16341ec873a97e7 0x2fde0e18b8897eb 0x1c0a5fcc075030d 0x11dc4c84bfb80ea) (w 0x26860ee89a097fb 0x2d8e2618b631711 0x157a5ffca9f0e05 0x53c40f4c01974e))) (q (q (w 0x22e04588a29807 0x64a451c06b1489 0x21c44c4a45811a 0x22663278500810f) (w 0x249a602c097049d 0x26440f4c078296 0x2cbe0e98b2e9813 0x22aa605c4cb0985)) (q (w 0x1272606c8190446 0x120c2b44c0f87d2 0x304e24e8c118932 0x1c8a4e7c9cf11dd) (w 0xaa40264c158622 0xdd260bcab3125e 0xc3c60a4c1987ce 0x306e0ce86c4982b)))) (q (q (q (w 0x127260ec2e71565 0x4242c84c1f8ad2 0xa8414f88709843 0x2ad60158ab48543) (w 0x2c7a611c5e7092d 0x281c4f744e989d2 0x3096214817a940f 0x137a613c58f17a1)) (q (w 0x30a625c84bd06d2 0x14c444f83ab066d 0x30ae5588534913f 0x14825f1c27f17c5) (w 0x40c6104c2d8a12 0x30be17383209843 0xa6c2bf4c318e46 0x30d6482849c9867))) (q (q (w 0x30de24184850bce 0x126c24e84851209 0x4dc07781909873 0x128c2a5853e9877) (w 0x1672251c6370366 0x126a61ec07f00f6 0x109444f4c3f87ea 0x310613a8798913f)) (q (w 0x2b1a621c80d0479 0x229c1638b570c26 0x12842a148a783b6 0x2016266880496af) (w 0xcda622c6491851 0x228c28144ed89da 0x311e48284989147 0x30e2624c49b07de))))) (q (q (q (q (w 0x230a625c483124a 0x26541454c4d8802 0x280e50187cc932b 0x20360c4880d0481) (w 0x313e54d84eb0ec9 0x26560d380cb1329 0x235a628c339078d 0x13c0bc4c53812e)) (q (w 0x31561a088ca809f 0x315e11682251031 0x282a62cc09d04a5 0x1fc54a4c5b8802) (w 0x13ac13e853298bb 0x994127427d87d6 0x2dc437e4265841e 0x10c454f8b6096e3))) (q (q (w 0x317e041818896c3 0x180250ac0111429 0x440ab4c6181ca 0x4f43d34c638026) (w 0x28641654c658dde 0x28662e18ac08597 0x2cf60e68b3d12dd 0x22742c480ef0595)) (q (w 0x12bc255855c8597 0x1e44086875c98cf 0x31ae0a185f898d3 0x264a636c5a71581) (w 0x544601499392ee 0x340098bda9807 0x31be549852697b7 0x51e2cb85b7028d)))) (q (q (q (w 0x165e3c385090f11 0x4400680130bfd 0x3400985fc8b6f 0x1ddc41c4c718022) (w 0x171241cc7310f62 0x8b445545c5838a 0xce45664c738a5e 0x31de116852e98eb)) (q (w 0xe260a2838908e9 0x29fa63cc21f1429 0x27343dc4c7b839a 0x286431849cd8f0e) (w 0xe1409e85be9433 0x1f0c5e887c68b7f 0x10bc3864c7d8f72 0x170c11f8187085f))) (q (q (w 0x28644ea4c7f8b52 0x6f40df82809433 0x320e03c86a49903 0x22725f9c30717e5) (w 0x2e7a642c6a500ea 0xc84139827905be 0x343924c878646 0x1b4a644c0130022)) (q (w 0x2bc43c44c8b81f6 0x170c2d8812e991b 0x16c603a8188825f 0x323e139827f18e1) (w 0x1a522d8c0fb0b61 0x25460c3895100ea 0x2fe63528bf90e05 0x18ea648c2790e85))))))) (q (q (q (q (q (q (w 0x324e17181bd03f6 0x1b543cf89e90de9 0x209e1718826992b 0x325e3c080790d4d) (w 0x2be264cc5970f1d 0x325c1dd4c9b92ae 0x15fa64bc4730f02 0x32763cf879d174e)) (q (w 0x5c40bb842d01d9 0xc76139831c82ef 0x31dc18f442d8622 0x11042644c9f84ea) (w 0xe8c29844418586 0x2e7a650c9c51076 0x1f2a64dc73d1936 0x1fea651c7cf12ae))) (q (q (w 0x298e1aa8a63141e 0x2a22651cca30f99 0xb8c13d831f03ae 0x26cc21188749513) (w 0xd542244ca586aa 0x440068a84994f 0x20061aa8800950b 0x9ec654c4e51155)) (q (w 0x10fc4a34cab8376 0x31bc29249478062 0x1f0c5db805e98df 0x14245a04cad8f96) (w 0x1ee42a388469683 0x211e3dd87c10f7a 0x1a2a657c2790b6d 0x1d41654cb18a12)))) (q (q (q (w 0xc76183831c8597 0xc941828307195d 0x2ccc58e4caf8642 0x9d463b8322963b) (w 0x294530886898ef 0x78c0884cb380a2 0xc4444541118016 0x1ac403c878c83c7)) (q (w 0x25fe4bf86ae996b 0x2b8416682f7032d 0xe8447e41df83be 0xee100803a996f) (w 0x2d82100c18d05c1 0x9e464742e18562 0x123e247896e96c3 0xe221dcc48b0771))) (q (q (w 0xc543204389891a 0x1cfe0df873e8c83 0x269a0dec1bd1205 0x2fac1a749038b1e) (w 0x137625584dc869f 0x171a4b7c41f1719 0xccc27445c7834a 0x2156189885489d3)) (q (w 0x2fb22dfc19b0b7d 0x124c57844898912 0x18ee172863a934f 0x17024cdc48b1335) (w 0x67409745c18926 0x2bc65f58c7e825f 0x38a5c6c58b18dd 0x35410040e3833e))))) (q (q (q (q (w 0x2f9618a8be48403 0x28ba31ac3150c69 0xddc50f4a2f8916 0x1cee2c6873a943f) (w 0x21a259ec3131679 0x2b4c0c881df02aa 0xe9429a41df8236 0x32b43dd4bed8756)) (q (w 0x2540d74c6f8f9a 0x1e645db890a98ff 0xaca5dbc6cf0f9a 0x2e4e19083251726) (w 0x89c1404c8f8462 0xc245c181770646 0x32b616f82e3029a 0x84a65cc2231429))) (q (q (w 0x9e45a94cbb843e 0x22845c0886896a7 0x46c0c8819500a2 0x21e433183189143) (w 0x1574259853c8633 0x186c34487e3024e 0x12ce200867d0d06 0x3bc2f28c3d0311)) (q (w 0xa0c14b82c90512 0xac4510853f080a 0x1a3433285890b86 0xbfc14442c9859e) (w 0x1d44e886d48513 0x2fac45d8b430a8e 0x1ab42d8870c880b 0x2a0a2d8cbeb0d9e)))) (q (q (q (w 0xb6c2be848108fe 0x1c4c36b850912ce 0x1bdc37f870b0d6e 0x274603a89d09507) (w 0x15f25c0c6970d6a 0x32f6284896702c6 0x32fe35589d10d99 0x4f465f8cbd0f59)) (q (w 0x135c54189511702 0x1fc42ae81ef0b62 0x19f42e18c67080a 0x2fac3f585890cda) (w 0x1aa44e886ca8b63 0x1abc4e886d09507 0x2fac2d88b818e1e 0xb7402e80a88b63))) (q (q (w 0x4b407b80f105b6 0x1fac64289570b5a 0x1a943cc807504ba 0x1dbc37287030f36) (w 0x1b143cf87210f26 0x1e722d8cbeb0b62 0x1c4435886d313a2 0x16c62d889d197d6)) (q (w 0x16242e18ac10d8d 0x1ad435b869500ea 0x330e5f58cc188ae 0x3dc1ed8c6117f1) (w 0x1624642812f0b86 0x116422d807504ba 0x1b9438186a50f32 0x1b1439087930ede)))))) (q (q (q (q (q (w 0x2fac4e885b11986 0x225c4428a20825f 0x22e21edcbeb0e12 0x95456f80f501fe) (w 0x70c19c88ab086e 0xf6c26184c1193e 0x1a3430f84a70e16 0x7bc26582cf18ce)) (q (w 0x1bfc3f5866d0aba 0x1adc5f587f105b6 0xcac0d382c881ff 0x1a343328a210a7e) (w 0x9540c0823e8593 0x70c19c88ab086e 0x2a0c26184c1193e 0x210c2538cbf0942))) (q (q (w 0x2544346861f0d1e 0xb3c16485890b86 0x1fc42ae84cb01fe 0x2fac3f584050cda) (w 0x33045f58b81025e 0x4ec45b40ff97d6 0x1740548bf904ae 0x3c409685af0b4e)) (q (w 0x202416d82dd01ee 0x1c845f58957113a 0x1a9403a876f0f26 0xa2464e405d8e06) (w 0x179420484810a82 0x3942ce86170c02 0x116c5fc8ac10276 0x169c33e866508b2)))) (q (q (q (w 0x1a3402e80f701e2 0x1d444e88090fd6 0x1b94381879b0d4a 0x1c843c9876f174e) (w 0xac407f86c50f3e 0x1a14384405d97d6 0x140411b84b88153 0x132c61640e58942)) (q (w 0x192c07287ea81e3 0x142448186530fbe 0x3de16f89a881cb 0x216c3768a350f49) (w 0x1fa4266866f01ca 0x12cc46440ff8a8e 0x3fc37787a708fa 0x27243c240ff8a8e))) (q (q (w 0x19f40b383cf07b2 0x1ee43d1884708fa 0x3fc35486eb0f76 0x1b3426680e481ff) (w 0x115c36586cf025b 0xf3c4e440ff81fe 0x149c3d289cd0af2 0x186c26688171206)) (q (w 0x1e8c23e89668277 0x196409d86eb0f72 0x19b4337867510b6 0x1b2a09dc5470ac2) (w 0x4b609d8457025a 0x2edc200847d09ed 0x4b43e186ef0f4e 0xbea07fc54701fe))))) (q (q (q (q (w 0x150c096c1370506 0x194c313868908e2 0x12844d783cf0a4a 0x1f1c19b84010a12) (w 0x1f343d58bc10f7e 0x954140821f01fe 0x219c167892f0646 0x8c464782e3195a)) (q (w 0x11f4338895681ff 0x16dc5cf8c8908ae 0x4ee17e8307134a 0xb7c17182cf01fe) (w 0x3fe1188c8f195a 0x26bc2b183cf0fcd 0xcdc12e8457046f 0x1acc36a87cf1716))) (q (q (w 0x2e5c11b42578faa 0x1f2c19b845704ba 0x3fc36887d10d5e 0xb3c656886704ae) (w 0x3fe4978231191e 0x97426680e50f2d 0x1e6c35287950f32 0x39607f879f0f3a)) (q (w 0x3fe24e89af08d5 0x130416183c10329 0x13d407f83f70986 0x2e4c1718cad10ce) (w 0x8c449780e5094e 0x5960b2896681cb 0x75211bc47d0581 0x2cc1608193026e)))) (q (q (q (w 0x322439180ff08fa 0x32bc57c873d173e 0xbf4184830510ce 0x2ce18e8321064a) (w 0xc2439e813b0e45 0x11dc4e7413b860e 0xc8c18c865904aa 0x4ec3378675137a)) (q (w 0x3224391890b0802 0x26946388a2d173e 0xb3c16f8af90e7a 0x3945f98b530166) (w 0x39632c8b8c8167 0x534238847d0b6d 0x2eec0778191026e 0x1004336861b0c4e))) (q (q (w 0x2e7c64487231216 0x2be439e89a5145a 0x11c209dc2cf05be 0x186c3138bbb1876) (w 0x11f420088c90cfa 0x26945cf8c890e46 0xc142db8af90e7a 0x4ec19082fd0612)) (q (w 0x29209dc8270c42 0x4ec05941d580a2 0x4ee14888be8167 0x95e3fb89571715) (w 0x1b4c388819d13a1 0x281436a42898d62 0x1c3a161c9571176 0x2d0c16186d1140a)))))))))) (q (q (q (w 0x5dc09b87f1174e 0x26bc22684870276 0xb3c497849d0936 0x20242d3832105be) (w 0x1c4c64a87ac8587 0x1b340ce86aa8593 0x4bc164873b0e16 0x254216dc3cf17d6)) (q (w 0x17d435d8015033a 0x54409b8beb1806 0x120c612849885bb 0x173c2e5820c87b7) (w 0x325c0e8804909f6 0x223c23b823d047e 0xf6c19b85e7126e 0x5dc09b82dd002e))) (q (q (w 0x136426682db0276 0xb0c1e785270a4a 0x854113821f0512 0x24bc15882310502) (w 0xc8c12a82df05c6 0x210c4b988790ca6 0x20242d3868f104a 0x2fac3f5866d176e)) (w 0x7460598321059e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(17,7674746351356946292876),(19,936858133631975564),(29,15637487750),(38,66498447197157976588845200),(39,66497856824778177679360139),(46,337595668546530395929357858951436903505952),(47,13651113095330943262770),(67,96768768483467),(69,1040445877024596103),(84,8486430102296889712670),(85,918844286824349742),(89,74961296846816708093788207),(94,851280396406726710),(105,95663820357678),(108,972895730300936330),(113,3166841946425577600608726120151796729356886022),(114,70617772876889756967697211924345651234),(115,3122240455364105195389349438561857214248787978),(120,111229772163813712088358960),(123,1499317),(127,136353804845256),(131,136128068501605072126751663333406916403206),(136,8486326528306989752467),(139,963870935705796703),(144,10603716638),(145,117659959279767),(147,12618090910408166268998),(148,82209907469565501607387150),(150,103365501935643),(151,41210936177523363600970041436999639072),(156,101165674143774),(157,100616723734675),(163,163418362162067680691423887366),(176,990906827523965073),(178,309521584070648513798452412464),(179,37783101309053563100954672),(187,6936786505969716838540),(193,1441965),(208,80273610948643),(213,91819019944070),(214,94018043199622),(215,98416089710726),(216,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(222,16711999657),(224,194621209362531),(227,2089335797133173826439968242941962),(232,5030631857608939397063150773452847),(234,7600842269925313732742),(236,968374537145409671),(239,1040455773166428319),(240,819750800968704134),(241,16174653597),(242,1035927981128999046),(245,7302553858654636807934968194465862),(252,120958427046035),(256,85222285762590),(261,1342097980676988938),(262,1342130966025822218),(265,95669055742090),(283,309521584070562936607425921053),(293,1491007),(299,41210733140490456250576315037239459896),(301,13577348635934796931113),(303,778327),(306,96218878451854),(312,1085463728873414798),(318,1121528812259319953),(324,614082942846717715026170069039),(325,1378164161628233746),(329,100067639189650),(336,132503299317935),(341,9187559539076260069576),(345,1080965077316993168),(352,37783396492988639789695036),(356,10552501467354009403454),(357,30575955900951595433905902655983837201),(368,86867257516055),(375,15571148966),(396,69288605738238080202272175032671887442),(398,12349448337),(407,247614002861602096447494873094),(420,12027664488512367419398),(421,12027736550504451858438),(423,101717107785791),(424,1085481323139948679),(437,13208332681419164295238),(442,1121528813870252208),(447,103915661418664),(449,2028466291749516073564784185065478),(451,12214329375),(452,12765628834200420605963),(453,262473514573395310948597170186),(458,12322848430735546228806),(460,16174743697),(476,12322906976431257542726),(493,117110606110860),(496,7711671376794841366666),(498,132505044328590),(516,12470404365078758055954),(517,282280555275775397087943393298),(526,124523639479311455545344020),(531,2535600816706752625042968336105510),(534,101166680875153),(535,8855148803289835233310),(541,977399330801049742),(544,69823804979456082334638231),(559,136903762043084),(562,136903627759817),(580,100953791849970842697588750),(583,12322888959833724805134),(584,10551929453568162258958),(591,1507389),(593,549957784193497929607120731413282958934050),(594,10551929453568162258970),(595,227),(598,2535600817311215543840439949131810),(607,74962293214230104172232872),(618,13208413748962376736809),(621,13282160193960348811304),(622,297137347494716228791800496162),(623,13282196226605859799080),(627,136904701575337),(628,136905372541104),(630,1085495617529675945),(632,114363102224523),(636,136903963386063),(645,153825742750172195952898288667683769876514),(650,136903761993935),(681,13724918087124272185396),(683,1040432681274671254),(685,16175038679),(690,132506722099376),(692,14228791441),(695,1121523865061097589),(707,132506990534825),(708,237503102304318),(712,14351864145614343323654),(713,8486466158039661658246),(714,14499438098204019736582),(715,1080977168656080974),(716,14315123789751604543522),(717,282280554021248159845097685010),(718,14942159955973048975366),(719,15089733908562725388294),(720,13318999609771288756258),(721,9187577558973267247304),(722,1121515066820534441),(723,3514655),(724,3547439),(725,1914089222441615402),(730,3547417),(731,810742502202245148),(732,3547421),(735,279806791001833873330267201553),(736,38688541092472550863355921),(737,3547423),(738,152463948567078497995445275019153089290274),(739,30225396227355194209665034),(740,98967925784622),(742,96217939001483),(744,14647165200672710262850),(745,14942313105852063088706),(750,38689094494803009225408526),(752,12654745684133082873870),(755,14228791503),(756,932356186828955793),(759,3547447),(760,3350845),(761,80273610948709),(762,711649014735487006),(763,1035908187906162790),(764,2028448957264014187361744988487686),(765,80273610948722),(766,1080944184179867760),(767,702641815480746012),(768,15052993570294320398402),(771,13651153627726985224245),(772,1040455770549117063),(773,118761685827607),(774,2810191),(775,38689574240771459292577806),(776,3514703),(777,96768768532615),(778,3187027),(780,1116972981198831736),(782,2535581007851665260734022372622370),(783,3449175),(784,1974445),(785,3514711),(788,2842911),(790,6936795525814429106327),(791,3514715),(793,80273610948714),(794,11437373169657520209951),(796,316946806196426614562297086022),(797,136904768413876),(798,3449191),(799,932353986262196362),(800,86441664338046867269173273),(802,232749654376493142173167067150),(805,3383659),(806,3416427),(807,3481963),(808,118761216123083),(812,3481969),(813,8486321992267675230262),(814,995390085313699978),(816,316950433269082905973854011442),(817,3416435),(818,3449203),(819,2069053393575331976329668780900358),(821,114363102478407),(825,69519986937908557633470598),(827,990908476925649036),(828,2596373760651725951946609912168479),(829,792729753094414482),(831,316950433269073898224575037500),(832,127005338452137),(835,37783101309060161110409278),(836,3383667),(837,38690238436163497690366014),(838,230906032537662),(839,233105055793214),(840,101167352037427),(841,2842959),(846,9150670554527931392200),(847,6715263390865646919705),(877,9150670554527931400392),(878,797233351647977615),(892,98968060395688),(893,8486475169637231820883),(906,114852675792886373922201692),(907,103916265398441),(909,6715330995444370751542),(911,927821796849270862),(913,963869287847886934),(914,80273610948698),(915,190773858123838),(917,38689574245281106435366974),(919,1085489020191482032),(921,2454431560583041301546289728946210),(923,1035943925054292115),(925,37783101309054662612598832),(926,98967590600828),(927,815238954265763984),(929,16711549097),(931,14832705692),(1003,14832836817),(1004,113812943519882),(1005,1612398074985767010),(1006,91276186993368266130579473),(1007,3383655),(1008,255034388509275425107414999082),(1009,3449209),(1010,124806650757288),(1012,13872496542763753201752),(1013,227057741840446),(1014,16711909583),(1015,14832722058),(1016,38690090862203211029659704),(1017,3481959),(1018,316947410622438425180156444710),(1019,38690090808160015501213752),(1020,36574286196931022201487422),(1021,9150666051479267770566),(1022,972895730972352647),(1023,1040449725315334286),(1024,8523373161384681005198),(1025,927808048926761015),(1026,316949224232528776009104212016),(1027,91277699689437103546294314),(1028,235304079048766),(1029,38689094494794762149904406),(1030,1906700021514556485133593624100878),(1031,932354531118497878),(1032,113812742217870),(1033,132506722082992),(1034,118211527385238),(1035,309521583996834513706558095408),(1036,1121528814205984944),(1037,132506990739663),(1038,16175005903),(1039,963850593868234838),(1040,7969961829223346978962),(1041,9150418326556358295686),(1042,3481935),(1043,16174735529),(1044,16175005897),(1045,1906744597028558015456429025345550),(1046,3449143),(1047,14362591327),(1048,86322065752154),(1049,136904768422068),(1050,14362312799),(1051,80273610948732),(1052,594245071879327059109264850984),(1053,1040449725382910154),(1054,96218408771726),(1055,711647911263723535),(1056,1049465171377447046),(1057,3481903),(1058,132505044336838),(1059,114856808336443443342262332),(1060,3383607),(1061,10588710352276196474902),(1062,2332702436106670082195404007612430),(1063,316949224343168704206558650393),(1064,170158963791684686690466828982687254134798),(1065,819735405792378934),(1066,38689426680315922522431502),(1067,12617900205),(1068,1040432131183337622),(1069,3416445),(1070,963874235985084462),(1071,1704025),(1072,13892837515),(1073,14315123807345938333762),(1074,932341891634380959),(1075,1646748),(1076,824241204979908742),(1077,87421577379930),(1078,96217938968715),(1079,932341340804694166),(1080,132503769120943),(1081,761945),(1082,118761685942470),(1083,3383631),(1084,3416411),(1085,2842967),(1086,86870076629022),(1087,1040449725382910094),(1088,114907287519310),(1089,9187528005075795230806),(1090,86867257745438),(1091,1085494517078286505),(1092,2941271),(1093,16174776493),(1094,13893214406),(1095,927828394320977935),(1096,126450683011155),(1097,136350046027871),(1098,711631969956159518),(1099,86868331618334),(1100,1914089222441812010),(1101,9150670557827942449320),(1102,38689094494794762149871630),(1103,1085489020795486384),(1104,118209849516191),(1105,109415461452963107158966287),(1106,136351858475181),(1107,1040432681274704047),(1108,113812742193290),(1109,132506721845420),(1110,1085469226834428073),(1111,1035927975893524519),(1112,316949224232528776009641082936),(1113,118209916428351),(1114,136353267253343),(1116,2170465435547780508135207559380998),(1117,1116979576859156510),(1118,14020376746725965987948),(1119,97867944665235),(1120,936862532081139847),(1121,13651153631026661179442),(1122,711635265403674654),(1123,132505379938511),(1124,14020088512500852293692),(1125,13208332681418425950255),(1126,113810125013127),(1127,13245041498890371907606),(1128,136904768725208),(1129,1117010361103884343),(1130,103915594293390),(1131,96218677321870),(1132,761188061149233288),(1133,1121528813870399654),(1134,16174776465),(1135,927808051544481870),(1136,132505916866767),(1137,8006823787225169404044),(1138,14020088508102268911676),(1139,968389382498779286),(1140,8486470663288824971407),(1141,8486470663288824971398),(1142,118211393167510),(1143,13577366650333239574576),(1144,16174743725),(1145,118211594215559),(1146,121510599155912),(1147,995413729243439254),(1148,936862535503962271),(1149,9150670557827942711496),(1150,13691871387),(1151,14564384972),(1152,968389382498336903),(1153,13577348635934797389872),(1154,16711885004),(1155,118211191816342),(1156,8154433776310325674119),(1157,113643749955257344492765209),(1158,930969599781064652067789275161),(1159,963850593868234847),(1160,8486326530506415587462),(1161,8486326528306385674374),(1162,1507377),(1163,1482928),(1164,131953543463056),(1165,1040449725516931207),(1166,14497259731),(1167,927821796849270879),(1168,1116994424628740273),(1169,136352059801780),(1170,16174973137),(1171,87421510361227),(1172,113261912252470),(1173,13825204248),(1174,1769677),(1175,16644751565),(1176,14362984543),(1177,10671513742),(1178,1507501),(1179,1802441),(1180,8121131098),(1181,16617195862012337906097615151594356742),(1182,62871780481821778474287244),(1183,117659421892654),(1184,14831837208),(1185,131955757547615),(1186,963886330949066886),(1187,119310837670039),(1188,113810125013131),(1189,136905573990569),(1190,6715263390866586460175),(1191,6715398548333900587023),(1193,2028466291749516060052333485178886),(1194,14765629585),(1195,37783396492988639521259576),(1196,38689094629935189986885658),(1197,8892375600151817486536),(1198,2028466290842674116885172300431366),(1199,136903627784342),(1200,15906611372),(1201,132506990739625),(1202,13356005721448725102666),(1203,114852565094406983399596124),(1204,132506722214096),(1205,702640708921843736),(1206,1040449725517127830),(1207,1080981022718935184),(1208,12349415569),(1209,228707009282110),(1210,2028466291749552967052931537059858),(1211,100617327837352),(1212,14765719633),(1213,38689094494807957900247062),(1214,316949223531480426020239458329),(1215,927820695726317583),(1216,113813010128967),(1217,114363102478471),(1218,1908905),(1219,8486475169637500305608),(1220,118211594469465),(1221,8486466158589753508040),(1222,9187577558973267239112),(1223,136903963369680),(1224,14765654105),(1225,8486331036854822207656),(1226,34456821063449881121734662),(1227,15906570445),(1228,13208413754460270772294),(1229,38688983890914605919617038),(1230,127008761258150),(1231,8560329705974532849870),(1232,1040455772629491847),(1233,1121530463808970968),(1234,98967590600728),(1235,38688541092480797267714070),(1236,1507509),(1237,8486470664938361307336),(1238,12349472829),(1239,1745104),(1240,120956950651028),(1241,1040450275608510671),(1242,1121528814205984976),(1243,316941062728683098577054122001),(1244,86441110967250403264249873),(1245,1040450275608019079),(1246,98967590600810),(1247,86441553801710807428620317),(1248,195616893917576365164294520846),(1249,87421241925767),(1250,1040449725382910156),(1251,114363102494918),(1253,132506722107596),(1257,11611119761),(1258,104576695564619044209549341),(1259,75264524642109967228846280),(1260,16617195862012035563948715911860674566),(1261,8117522242974917017740),(1262,13758603409),(1263,95669055742095),(1264,13614273655877214765116),(1265,118761684885527),(1266,810743601982406702),(1267,127558852591655),(1268,86441553801714655652192281),(1269,103916064104594),(1270,1121528813870358736),(1271,16175038676),(1272,16175038671),(1273,1441853),(1274,499761),(1275,7932870154652696526982),(1276,53199082445646305766228104),(1277,711637468185468958),(1278,8892141388778314014750),(1279,10671538203),(1280,16175128777),(1281,9150521906047507890285),(1282,86441406115155032525709329),(1283,16712081628),(1284,136904768684215),(1285,12765709898993713274909),(1286,14430118089),(1287,127008090284233),(1288,132506654998729),(1289,972895730300870791),(1290,98967590625448),(1291,8560329705972183711912),(1292,2535566147130843135409465820684302),(1293,1121528813870358744),(1294,136905372664009),(1295,16711819465),(1296,38689906390261073732845630),(1297,100616455241875),(1298,118209782268051),(1299,1612416766616059942),(1300,108208048433055081739894822),(1301,711627570298839070),(1302,1116991675178483829),(1303,12765628834750780792858),(1304,316947410474810426097557692478),(1305,12349472941),(1307,1044962122311327951),(1308,113810125045905),(1309,8486479672687237652682),(1310,13208386729564038815814),(1311,1121515068766748853),(1312,118761685901513),(1313,19948973322278186973741062),(1314,96217939001489),(1315,819750800968704143),(1316,911199133549168778855748345964),(1317,16711647415),(1318,127006881923177),(1319,132506722107595),(1320,113812742332555),(1321,113812741644303),(1322,132506990731433),(1323,121510196502728),(1324,1801469541252227090),(1325,1040445326933352583),(1326,14564352146),(1327,1040450275608486035),(1328,1040449725315375251),(1329,9150666051479267893455),(1330,100067437764751),(1331,12618090910408166268950),(1332,8523328119336395161735),(1333,16712007861),(1334,977395482241892553),(1335,14765686991),(1336,5050916745209359873376302155800776),(1337,100615985512595),(1338,16443441308),(1339,136904768684201),(1340,136904030486712),(1341,927840490828922958),(1342,1121523865128206516),(1343,13208386729564038815782),(1344,1433773),(1346,98967590600871),(1347,1116996073896149165),(1348,132506654793897),(1349,6715331001493094449206),(1350,1117010367546597430),(1351,75264524642109965081100456),(1352,968387729405624455),(1353,2535600816102142132265419658395682),(1354,122407096840658888262115334),(1355,14832697501),(1356,118761216082077),(1357,819754099772031030),(1358,13651153631026661310546),(1359,117659958239255),(1360,1085463729074946190),(1361,932356186829086859),(1362,8486322025257252274310),(1363,1044962122311000233),(1364,10671595662),(1365,936862535235526815),(1366,819742553758810166),(1367,14765645969),(1368,1049453074198962316),(1369,12349513885),(1370,1049465169229701263),(1371,1040428282691272873),(1372,103916064014390),(1373,117659959222411),(1374,74962293182699961126068424),(1375,66498447057536491931697290),(1376,86441553689108172293513230),(1377,11142585555746422120462),(1378,118210788769938),(1379,98416425255046),(1380,788210208669253766),(1381,968361341193633882),(1382,8523413684433464967302),(1383,968391031765778567),(1384,1040445877024710791),(1385,14429708435),(1386,1035947225669755014),(1387,1040455773166624934),(1388,69823804979453883109982342),(1389,13651113095330943262802),(1390,1878064824006098994),(1391,38689094494803559316799526),(1392,127008760782983),(1393,824246153117778006),(1394,87421711663243),(1395,15503769766),(1396,121510532079773),(1397,119310971920584),(1398,111225898279992691517685777),(1399,6936795525814429106322),(1400,71949333441396025233706173929145712654),(1401,10671595670),(1402,7933045820878834753671),(1403,97318524043280),(1404,98967590600818),(1405,1035926882221416550),(1406,96217938968711),(1407,12802463769505168965646),(1408,69521204589671502350762184),(1409,1117024664621359272),(1410,810744701695393960),(1411,131957033476281),(1412,14832787611),(1413,810742502202261534),(1414,103915661418662),(1415,815247750492995727),(1416,75264155684704447117074579),(1417,8523413693231168536710),(1418,101716571013289),(1419,127008760971335),(1420,1080981022584717456),(1421,136905372336297),(1422,968374535870103697),(1423,132506722140336),(1424,1035929631335964806),(1425,69520060742900351029821599),(1426,25577393810342749760629556947743772732714110763015),(1427,827006212637382408263510179854),(1428,118208171581587),(1429,112712559599764),(1430,968389932053233811),(1431,1121523315976298665),(1432,136901614207082),(1433,7932924197847889485967),(1434,100616790917270),(1435,968356393055805575),(1436,14429708423),(1437,846778446919319706),(1438,2089320948200596116642836349575182),(1439,113257818792014),(1440,563016481727455341),(1441,79172958330896),(1442,1035891143395270746),(1443,69521389052606440527167622),(1444,14497251484),(1445,963870387493060671),(1446,136901480038566),(1447,72543260834744847966658703),(1448,1117024664621293736),(1449,12282306705),(1450,68175828475979),(1451,13651108587333000773682),(1452,828754701017391134),(1453,1085466478122352670),(1454,1085482419764977679),(1455,1121498023584841758),(1456,98967925956720),(1457,74962256293718159898493070),(1458,103366375415984),(1459,96768768598155),(1460,1085467577835462710),(1461,819754100107386934),(1462,120960843440335),(1463,14430109900),(1464,7600878300365559554063),(1465,12349464749),(1466,136905573892279),(1467,117651435413527),(1468,96768767614991),(1469,833266548055834670),(1470,1035941172315086919),(1471,69521204589668203077222534),(1473,100615985537171),(1474,69521130766659259036942470),(1475,69521130766643865874161798),(1476,9150666051479267508390),(1477,1117019159747502185),(1478,61147023406922231373257586619848196130),(1479,114852565058373786857340957),(1480,673463562802440916150167601159),(1481,1080965077921022096),(1482,113260301639771),(1483,1117019159076413545),(1484,54408119017795615619891334),(1485,16443400372),(1486,8486335540454650929254),(1487,1116991675178483832),(1488,833266548257185912),(1489,517250467903359839219810658547481989939234),(1490,963836848563445846),(1491,117655865303126),(1492,13355924648408021327914),(1493,1085468677078638758),(1494,16174530623),(1495,711654513434615946),(1496,13651113095330339184727),(1497,12617965749),(1498,927820695726858321),(1500,711635267551420446),(1501,103367622207080622914215958),(1502,121510599254173),(1503,824254400864518190),(1504,1116978477884440669),(1505,85770296508509),(1506,1000293334364073782189368819741),(1507,9150404784419448447030),(1508,136901815558313),(1509,103367400738063698075312153),(1510,108203325485551235583762502),(1511,75264672256597153044693192),(1512,113643749955257346237980728),(1513,828756900711743518),(1514,1035883993079472151),(1515,8485749997727039873047),(1516,968356392854413401),(1517,810742502202146832),(1518,1035926881885814886),(1519,136346555850807),(1520,9150620988537844391975),(1521,132506722099345),(1522,11437373169657520111647),(1523,87421510344839),(1524,10588994098295986184221),(1525,10603716655),(1526,1085495068377850032),(1527,12617900177),(1528,972895731106341011),(1529,1417361),(1530,309519165923775795572653817873),(1531,9150666051479267508263),(1533,7895918079570966880271),(1534,13959405657),(1535,963870386419318807),(1536,113646922826765969847402552),(1537,963856642323038294),(1538,932341891634380939),(1539,87421711687819),(1540,64683988425961073888280662),(1541,127008760971369),(1542,9187564043776405405867),(1543,14497210513),(1544,118761282838673),(1545,14496800913),(1546,963874235381686358),(1547,614084758301680660749554524304),(1548,1121528813870244016),(1549,963817601472126993),(1550,16711590045),(1551,14497251473),(1552,117570471175457090184601610),(1553,120960776306895),(1555,13872496542763753201720),(1556,891425031574052344718489354278),(1557,8892393607401084952716),(1559,16711647413),(1560,9187442422393251102806),(1561,114852675792873176225456179),(1562,16711811276),(1563,136904030412957),(1564,16711811229),(1566,122406174417886809864421391),(1567,16175038609),(1568,963867638647095382),(1569,10588710347877613125646),(1570,1010267275345448851108805279782),(1571,16711909580),(1572,16711909521),(1573,136905372704925),(1574,111830250545370408986271794),(1575,75264229273503114548084790),(1576,936862535503691847),(1577,932341341543014539),(1578,108202661326189092844003375),(1579,1121528813870096557),(1580,932341341542989959),(1581,104576695600647841765384221),(1582,1002758937318736161087940681743),(1583,708130115142863273691581767702),(1585,6641602578040927518875),(1586,1080949679992332315),(1588,963870381855465495),(1589,136128068440738034159215693611858126782470),(1590,129660651740331165289259022),(1591,13651707639209487368242),(1592,1080962878159519856),(1593,132506721951920),(1594,8523413675636834746439),(1595,16175136941),(1596,98967926169768),(1597,108203104088588605979025455),(1598,931005871798895127404382863416),(1599,7637758278270027161734),(1600,1080963428250927248),(1601,7895855029178331422735),(1603,1116996073963004024),(1604,98967590600794),(1605,1116958684124274711),(1606,39881018366872331879495239808206495766),(1608,16711491729),(1609,136901480030377),(1612,131955220652110),(1613,614072667493867892439263985720),(1614,114857103412291026710872124),(1616,8892371093253386789040),(1617,74962255757717230634647608),(1618,1103508916796055759),(1619,1040450275608486038),(1620,1085494515601866921),(1621,16175128745),(1622,72542375296439423008481424),(1624,316950433269073898224575283262),(1625,4685768987975204993897372616614022),(1626,9150512881256066572303),(1627,14832722075),(1628,130304208887976),(1629,97318457401482),(1630,63140926257734355484296113056148332571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7c39180fb1775 0x2c2c6448af9134a 0x1a3430f81d104e6 0xb7c171832317d6) (w 0x1b1a0e8c0b30642 0xb0e38286a7033a 0x1e6c38789e90de1 0x67434b42db8da2)) (q (w 0x11f436b86b505bb 0x4bc16182db0582 0x20242d382c90512 0x27a42db412f97d6) (w 0x2c2c64489a50e46 0xc24182812f16a6 0x7442d382fd060e 0x4be0598beb1012))) (q (q (w 0x1d40e8c19b1581 0x1acc3d686f50513 0x1bc2164cbeb0e26 0x1c3c35787a90512) (w 0x25ac35b428997d6 0x1c4c0cc86f485b7 0x1c340cc86ee880b 0x269422b87228967)) (q (w 0xc145cf44f59936 0xc1457c44f7860e 0x13d45cf4541860e 0x17227ac2cf05be) (w 0x2e7c4d2819904fe 0xc2418285b716b6 0x188427a8321064a 0x2cc5f5812f104e)))) (q (q (q (w 0xb6c0cc82dc80bb 0x4c0d58b4c8167 0x324c37c800d0022 0xc94097c225060a) (w 0x17416ec2e51496 0x299c1a087a280bb 0x7540c844f5886e 0x29b407f41d5832a)) (q (w 0x14244814563893a 0x16c61ec848e8b5f 0x8a2b1c92f0ac5 0x1982011c49d11c6) (w 0x142425081c30d22 0x1d543a584270a8e 0x1d3c06987530e9a 0x1c52c44278ea2))) (q (q (w 0x1fdc12b8b968b97 0x1e5422b86ca84af 0x1f8c3f48bdc8b9f 0x142422b857d0d06) (w 0x28b439e8c71134a 0xc1418389bd0e46 0xc1c4f2461785fa 0x12fc44d461b860a)) (q (w 0x189e30b84f6897f 0x129c17789851711 0x219c055466183b6 0x19c6497805d0157) (w 0x31c43918457102d 0x2e744de85c9134a 0xc8416782df1742 0x1a16131826904aa))))) (q (q (q (q (w 0x17433882690c4e 0x189c33080aa8c4f 0x240a055c05d125e 0x2bec4de850913c2) (w 0x9a463882fd04aa 0x32b2313c225060a 0x34c4f2834f04e6 0x1a12338c1f705be)) (q (w 0xc2419086710cc2 0x185a055c05d0156 0xb8c5bd8b9f0cc2 0x245c1918325060e) (w 0x328a055c05d0156 0x245c582425784ae 0x185e4138bbf04de 0x17405586718c42))) (q (q (w 0x2ae188885680bb 0x2fac35882cb0e21 0x1c3416586ac8d0b 0xb2e12a8b6117d6) (w 0x2d041e7885f0ff1 0x1a4626689030a4e 0x1b52259c4b30d9d 0x2fac2598691080a)) (q (w 0x1cf45a98b928d77 0x211c35d82cb0d22 0xc1c18282fd04aa 0x1fac33e86530642) (w 0x66434242cb97d6 0x13dc379871116a6 0x228419082cb0da6 0x1262165c25500ba)))) (q (q (q (w 0x219c0db892d1212 0x95c1408155089a 0x46c4598b1d0322 0x1cca342c2cf0222) (w 0x1ddc63787bb0532 0x15ec39d850d0e62 0x151c160855f18fa 0xa041648289042a)) (q (w 0x104c2108987181e 0xf3c23b88671692 0x169c226849d0932 0x95c336867d0cc6) (w 0xd3c3f589731012 0xb3c12a805d0d0a 0x26c0db428985c6 0x6445fa81550f1a))) (q (q (w 0x44408d88b3032a 0x169c56087aa8d0b 0xd3c388880900ea 0x321c358819f0d0a) (w 0x1b4c3e386f3173e 0xc6c14487d50f9a 0x95416582df05c6 0xa742e3428980ba)) (q (w 0x15f42af81e90092 0x1f8c25c84ff0a02 0x195c3ef864b10b6 0x151c29086530caa) (w 0x1d3426685090942 0x1d4c3aa874b0ea2 0x2aa2024c74f0e92 0xb8c65681111666)))))) (q (q (q (q (q (w 0x120c50683368223 0xb2e496849d0932 0xcdc09d80ed1655 0x11742308c9b043e) (w 0x4441a782cb089a 0xc8416782df05c6 0x95402482890612 0x84197404980ba)) (q (w 0x22cc5f540ed8972 0x15f433e87eb0223 0x1cf44de8a2d0a12 0xbf418382e318e2) (w 0x17448b8323064a 0x26b421342898092 0x109e459834e865f 0x12414480d3065e))) (q (q (w 0x674358404980ba 0xcbe4b784108513 0x6545698b3311d2 0x12622e3c05d0236) (w 0x27c2e3464b88ee 0x12402e811b032a 0x13dc51686268b8f 0xc9418282690b92)) (q (w 0x1241188b730642 0xd3e2e3834f0c4f 0x28b42af84cd17b9 0xce430545c798e2) (w 0x12454085c68c17 0xb3c1a787eb0cda 0xd3e31382e305be 0xd3c5d084f70645)))) (q (q (q (w 0x126024862705c6 0x1c021a7c3f70939 0x1c2c217869917ea 0x2d0c65e86968b8f) (w 0x8fa313c6af0d56 0x189c12e865597ee 0x170c33e85c7030e 0x129c2c487eb0b52)) (q (w 0x109c0694627911e 0xd3e496834e884f 0x155c2628353087e 0x89415981d703f6) (w 0x19fa0ebc321064a 0x75c5a989bd145a 0x89417e88a117d6 0x298c1908305064a))) (q (q (w 0xd4e02e8049094e 0x186c262c27903ad 0x75a30dc3250642 0xc84182832516c2) (w 0xd4c262873c8caf 0x129c531861b0cae 0x89402e8049060a 0x1bc21a9c321064a)) (q (w 0x1c12262c6d10332 0x1c4c38786d7046e 0x2bd452e89ba846f 0x6440ca8b1d1966) (w 0x1c4a30dc11b15a6 0x189a2e3c70d0b8e 0xfda313c5c70166 0x3bc496849d102a))))) (q (q (q (q (w 0x195e6518c8d089a 0x1e3c35985bf0f59 0x195c31387c90dea 0xb8c16785c70166) (w 0x186c1a984270222 0x17402484a714c6 0x11dc658873c8c4f 0x28b44de844d0932)) (q (w 0x189c5f98c9b18e2 0xb3c02e84270222 0x19841a982e305be 0x2fd42fe43538092) (w 0x246c00a871f0c66 0x1702313c3db0822 0x1e3c36a86b3033a 0x5dc09b81510c4e))) (q (q (w 0x171c113821f0276 0x95417182df0502 0x109c30d8beb0646 0xb2a09dc3090642) (w 0x4ec4e98c9b089a 0xb7c171842717d6 0x298c190861b059e 0x12402e8309094e)) (q (w 0x1984024413b86a6 0x16a432a413b8276 0xf6417188ef0cbe 0x1f1c35881d704ba) (w 0x1e343a980830f9a 0x321c5a984f683af 0x186c3888beb03ae 0x1f543a984a714c6)))) (q (q (q (w 0x4ee09d805d0092 0x4ea0ebc1990da5 0x21a2024c0490cc2 0x4440aa8c9b17b2) (w 0x6440ca82cf05be 0x44608d88a115a6 0x288440e88290df5 0x28b45ee844d0942)) (q (w 0xb7c64d89bd15f2 0x4445d68993059e 0x17441386210c2e 0x2ecc5cf41118092) (w 0x4ee413862109ee 0x1ac5ae887f111d 0xb1c12a8ac28597 0x2c2c4bb82fd16ca))) (q (q (w 0x3bc2ab4237846e 0x16a44788237113a 0x129c0ef42378b12 0x16dc5608c8883bf) (w 0x8dc2d382df1616 0xb2a11bcbad1012 0xb0411b82fd11ba 0x2c2c4d28199175a)) (q (w 0x16dc39e8c8908fa 0x2a2431080f715f2 0x12402e811103be 0x70c605855e846f) (w 0x1fac2d4823f0cda 0x162416582cf04aa 0x28b446e83210646 0x17407b8309094e))))))) (q (q (q (q (q (q (w 0x1240f18bad1512 0x17408881df046e 0x8dc09d8048846f 0x4440ef8bad01a6) (w 0x12202ec04900ba 0x12602e82310ce2 0xb6c36b819f0d31 0xf3c628405d8166)) (q (w 0xa4408a89108167 0xa443398a228223 0x54c0a685fe8277 0x54c0aa861883bf) (w 0xb1e1a0878a846f 0x1044199841f16fd 0x69c0d485428597 0xd4e2008b5685b7))) (q (q (w 0x299c21b82c70f79 0xb2e16588ea858f 0xf1419883a311f5 0x231c1e24427938e) (w 0x16402885928aaf 0x1c2c51787008b27 0x171e2508ba88b83 0x185e19c83eb0795)) (q (w 0x1e0230dc0331151 0x124e5ca87050926 0x2408b88cd1261 0x12343844627905e) (w 0x123438946558f46 0x104448046578f5a 0x4742498acf0016 0x2c59b465f8c4e)))) (q (q (q (w 0x189c08e81950cc3 0x122c3c4411d8cbe 0x122c49c46278f4e 0x27c564465f967e) (w 0x1e9c246870c8ce3 0x23b459688e68ce7 0xce41fc89888cff 0x1f8c4cc8adb0aba)) (q (w 0x19f434187df0d12 0x1a1626684a10b06 0x1a463d2848d0e15 0x1a162a3868512cd) (w 0x1c3a35dc4611481 0x124a246c7a9091a 0x1264417845d14de 0x195c34286908df7))) (q (q (w 0x19cc32a86fb08ee 0x18ea37fc82f091a 0x128428486390996 0x110c1e783390d22) (w 0x10ac2118555131e 0x118c4c686570556 0x123435d86ff1126 0x20bc32a84930ce6)) (q (w 0x287c1fb42ab8b06 0x2542c981928aab 0x244a2c9c2ab023a 0x47431cc195013e) (w 0x47431c881e8c77 0xaac12f859315c6 0x47431d88688b27 0x252415585930236))))) (q (q (q (q (w 0x164e15585930236 0x23ac16580dd0321 0xaac2c989310236 0xeac36d42ab823a) (w 0xb2e213834d11f6 0x118447d83ab0935 0xaac47f846307ce 0xd36155881d105e)) (q (w 0x21041b083311395 0xaac1f3811d084e 0x243c08b813a8b27 0x28ec56a838d1556) (w 0xaac1f3811d120a 0x2d1a08bc593069a 0x47408b88e1143a 0x45e2c982ab07ce))) (q (q (w 0x244404a8111035d 0x23ec1d188f90792 0xf9c08e846311fe 0x45c1a6811b11da) (w 0x1cdc63f41118556 0x295c47c83c91222 0x23b408888e1088e 0xf9c1a681170236)) (q (w 0x24c4088c2ab023a 0x4ee0888492822f 0x6be3d6848b0f1d 0x118c2308abd11fd) (w 0x45c155849b093a 0x4ec08d8906869b 0xd341f883ed06be 0x4741558111022e)))) (q (q (q (w 0x243c0a98a728223 0x23d41e48095022f 0x127424d856308d2 0x4ee498882f023a) (w 0x297c06c81b115ad 0x156c3fd42ab86aa 0x118c23088f5094e 0xd541e580550556)) (q (w 0x4ec088811d1076 0x1445698868869b 0x46c08e8191032a 0x4ec1a684930237) (w 0x4ec1f384928277 0x298c220856c869b 0x329422484a71366 0x4441a6835511fe))) (q (q (w 0x20bc09d849307ba 0x24c408dc11b0223 0x4ec43081108277 0x44408d811d022e) (w 0xe8c53285308223 0x20ec56b8801138a 0x2ffa08bc4a714c6 0xe844e2411b85c2)) (q (w 0x4ee165811d9076 0x124c41786fb07ce 0x298c34286548597 0x1a4425382cb0ce6) (w 0x195c246889308ee 0xb2e37d882f0926 0x168a1a6c26f0a61 0x118c24e435f979e)))))) (q (q (q (q (q (w 0xfb641782cb071b 0x108421589b30b45 0xf9c1f185e707e3 0x124c165846307da) (w 0x2c92165c6fb105e 0x4644e143ed8002 0x123608889288883 0x19841ad88f30069)) (q (w 0x124e16580358232 0x124c566843f03a9 0x23ec46e826f007a 0x7dc47f83ab0222) (w 0x15fc17e83210646 0x11342b0866f10b6 0x6bc23b894105b2 0x160c24688b50cbe))) (q (q (w 0x1e92249c2cb0936 0x165c284848b8916 0x15ec24985938c4e 0x2b4c337841110b6) (w 0x160c32f84a70ac2 0xb6423b845d089a 0x12340d78941116a 0x1e1a246c2cb0936)) (q (w 0x123424e448b8916 0x115c361448d9262 0x17a404780268927 0x1a1431940278596) (w 0x17ec2fb88370bfa 0xf244c1809515a6 0x45c23b813b11ea 0x44424e89af0936)))) (q (q (q (w 0x186208bc48d0596 0x2b4c1e48983012a 0x45c24e849b11ea 0x22e208bc48d0596) (w 0x44c33f413b89a2 0x45c07f448d8596 0x6ac0da8b88822f 0x2b440d88ad10b2f)) (q (w 0x18e6230849c8bd3 0x45a31dc1171262 0x45e31d85630c72 0x18e616583571425) (w 0x130c31dc1f11635 0x285a32aca8f09c2 0x27b40de82b30ace 0x23e4088898b094e))) (q (q (w 0x24141d680270596 0x126c498846911ea 0x9e08b849d08c6 0x44c48f81550b99) (w 0xb2c19b842111ee 0xe9424a89311212 0x14ac48b4117804e 0x18846558011142e)) (q (w 0x247c0888987094e 0xcdc21088f70226 0x125449889090596 0x45e08b8027074a) (w 0xfdc32bc155124d 0x23dc089891f022e 0x242416583370842 0x9c1d284951262))))) (q (q (q (q (w 0x45e0138931141a 0x23ba339c55b1261 0x216c32c857d13ea 0x11342b0866f0cea) (w 0xf3c2c182d90932 0x24ac0888929004e 0x22d40d785930cbe 0x122c08b86730c4e)) (q (w 0x6bc2318498835f 0xc8208bc1171262 0x64c17981551046 0x123421084430782) (w 0xf7416581110bce 0x45c01384950c72 0xf7447f8498835f 0x6be08b81af004e))) (q (q (w 0xc8c49f82f110c9 0xf9c4a1825504ba 0x97c01383e90d4a 0x10a44d8448b8596) (w 0x11f424c86e5091b 0x1e6c245816508ee 0x1e5c4a185e7106a 0xb2c0d7879d0f22)) (q (w 0x45c1f3825f079e 0x5542fe4165804e 0x2a5c24c41af82a6 0xfc623183f08b07) (w 0xf9c1f185e70932 0x5942318117004e 0x189e1088aa48b27 0x18e61f18a970fd9)))) (q (q (q (w 0x4940ca465f804e 0x44456683c11266 0x29a2088c2cb004e 0x129c08880090136) (w 0x10ac1f183dd0b46 0x98c2f385150932 0xc8417382e90e46 0x122c0b382fd0646)) (q (w 0x1b94165847d079e 0xf9c4a181650cbe 0x1e443cb8027022e 0x164c3cf825f0b26) (w 0xdbc221402784be 0x45e01387ea8223 0x5962c7858b0f9d 0x1f243c78a2f0f59))) (q (q (w 0x162c2c687cc82cf 0x1c04395870a84bf 0x20a454b42cb8e0a 0x164e4fa88e48917) (w 0x197e51780270e4d 0x2b1a2c9c59311dd 0x9ec3a146738232 0x9c0e685dc8ceb)) (q (w 0x19fe1d2872e8bbb 0xaf2342c3f30939 0x2ac20e4c2d70392 0x1c32348c3a5075a) (w 0x3e436f46db93f6 0xba42d287428df7 0x1bfe0b287d48b4b 0xc82393c2690e85)))))))) (q (q (q (q (q (q (q (w 0xe144b2472f853e 0x9c42581848e6f 0x1bee37d86b48e93 0x1bfa3a5c4211355) (w 0x4f4320425f84be 0x1b4c37987110ed2 0x282c38046ff804e 0x3194428474d8dc6)) (q (w 0x1d4e01387c30e1a 0x32a23aacbf11041 0x19410947df8376 0x774264406580c2) (w 0x1cdc386435b86b6 0x1c7a3f3c7130e16 0x6b23f4c151029e 0x246449047eb8422))) (q (q (w 0x1c223f6c3230642 0x1d9240ac1cd17ae 0x168a40bc7bb039a 0x9c34648238856) (w 0x20be01389588d1b 0x38a41aca2b0e15 0x2bfc23740e38b72 0x2c022dcc027070a)) (q (w 0x1e323a5c9870e96 0x2ef45074841967e 0x4540d64847952e 0x61208ac2cd03b2) (w 0x9c0c44185804e 0x76601384328313 0x62a0c3c027030d 0x9c239418b804e)))) (q (q (q (w 0x10ce0138470859b 0x10da237c02708dd 0x9c21c4437804e 0x10d601384348873) (w 0xeea238c02708e9 0x9c1de43bb804e 0xefe01383be877b 0x255a239c0271139)) (q (w 0x9c4bd4475804e 0x2146013897c9097 0x16223f8c0270fe1 0x9c4b94589804e) (w 0x2026013880890af 0x213a347c0270d1d 0x9c405484f804e 0xe5601383949017))) (q (q (w 0x1a1a069c02701a5 0x9c3fa4687804e 0x21a60138a208feb 0x19023fcc0270ff1) (w 0x9c5934641804e 0x20ae013882a90ff 0xb02345c0270d15 0x9c5fa42c1804e)) (q (w 0x1cee013873a9127 0x215244ec02715bd 0x9c59e4855804e 0x22ce01389b69143) (w 0x191245ac02715e1 0x9c12b4645804e 0x22c601388b084af 0x203245bc0271961))))) (q (q (q (q (w 0x9c27a480d804e 0x1fde01387f689eb 0x12218cc0270631 0x9c1634049804e) (w 0x20160138804858f 0x2022013c02718bd 0x29c448248e398da 0x126c1f3881d08c6)) (q (w 0x11a450e48e787ce 0x286c3a548e791ce 0x2be42b389a891d7 0xeac13d82750a5a) (w 0x127424d8905113e 0x78c60e8af891db 0x93c06948f78cea 0x29da47cc06b00f2))) (q (q (w 0xb9c51f490189d6 0x240c1838af89207 0x23b449284671202 0x240c4458af8920f) (w 0x241c49284671202 0x188c21b488b91da 0x2a7c08d86fc91db 0x7342f084368237)) (q (w 0x1fba2f0c5850202 0x1fbe5a3898b0012 0x22820f2c02b03c9 0x1e42f0490180f2) (w 0xb9c58249078682 0x2ad4127490985d2 0x10043a6490f849a 0x1d363bf878f0f02)))) (q (q (q (w 0x12261c284890f2d 0x123e3d1848f0f21 0x1cf2488cbfb0d49 0xb9c489cc710b1a) (w 0x16343e9491985d2 0x247e03b81889237 0x1b42490c0750311 0xa43304929833a)) (q (w 0x182e30583bc9257 0x65408c81130bf5 0x18ec177493195ca 0xfc42f3463b89c2) (w 0x89457c43f187c6 0xb945a98a4b064a 0x20c408878a844b 0x227c24e481180d6))) (q (q (w 0x1d462181889273 0x105c06685f8927f 0x26d41148374819b 0x13760f784dc8453) (w 0x21604480850bf5 0x2be24a0c1bd0f79 0xc44187816911b2 0x236613c8af882d3)) (q (w 0x6540c881490109 0x236646c83249287 0x5c24a4c9d31566 0xc8a057c0af0636) (w 0x34405789518612 0x2aa44a4818d010a 0x2e2068c70f1286 0x5ea0b5c49502d6)))))) (q (q (q (q (q (w 0x5aa05ac49b016a 0xc8a0b5ca9706fa 0x126c2b48429016a 0x7f457c417b9826) (w 0x5ac0bd830f02d2 0x58424d41699826 0x5c0a2899482c3 0x3842d385fb0316)) (q (w 0xa5414f88091096 0x9e43a88af91022 0x2fc030816d04da 0xdc43d4840f0172) (w 0x125454b848306fa 0xe1c452816902c2 0x163c02487670246 0x1e6c07d817d0ef2))) (q (q (w 0x1f4436880d111fe 0xb3c4ee8c13120a 0x2fc1be80fe80c3 0x1843e5827f07ea) (w 0x2774609890511fe 0x2e644f849a80c3 0xc8a05fc27f07ea 0x62a0b0c0c102de)) (q (w 0x202405785a7026e 0x58413c8af90552 0x3ec07f849b06fa 0x3441c386d10f36) (w 0x124452806100d6 0x23fc05f87cb0b1e 0x277460989050fa2 0x5ae2e1858882d3)))) (q (q (q (w 0x5cc09b816d8316 0x15a405887d70852 0x3ec030806b02d2 0x1241c386d10f36) (w 0x23fc05f87cb0b1e 0x277460989050fa2 0x2454292406181a2 0x1fdc329829b1526)) (q (w 0x1de408b884b0fe2 0x1f443e5858f0e6a 0x1241c387670fa6 0x104c3e887cb0b1e) (w 0x241422683cf0ad2 0x2be20b4c9dd1826 0xdf40b082791566 0x10b40b480ff0936))) (q (q (w 0x1243b3806105b2 0x1f4405f87cb0b1e 0x23fc3cd890501f6 0x1b444ee80d11826) (w 0x1cfc5878aa880c3 0xc2419189231902 0x1f4428d81650092 0x1abc0ce870f1872)) (q (w 0x2be205fc6d100c2 0x3460558c1d0e4e 0x52c10086610bf5 0x11741d489db0292) (w 0x674387893111fe 0x1abc05f87d70da2 0xea433b414980c2 0x674387890508ce))))) (q (q (q (q (w 0x1abc05f87d70da2 0x1234235414b80c2 0x1f5c1bb81490296 0x1abc0ce870f017e) (w 0x27ba05fc6d100c2 0x1c3c05f87cb091a 0x1b4403086af033a 0x52e13d889e8293)) (q (w 0x8fc2c082190b89 0x1fdc2d4867d047a 0x25fc42a8589022e 0xc4c2c587350f66) (w 0xd4452885fa82c3 0x1d44296850702c2 0x1cfc48b825504de 0xb640a58af9052a))) (q (q (w 0xdec2c580490ece 0x2a5c3e9836306e2 0x1f440a48477092a 0x2fc3e588f703c6) (w 0x1abc0ce870f089a 0x1ef205fc6d100c2 0xef40e184b5098e 0x9744bf823f15da)) (q (w 0x1e6a0a4c78b0d5e 0x2e5c25688471216 0x1de42928aed09b2 0x163454b83630e6a) (w 0x2e8a0b0c7d10fa6 0x954130832305fa 0x1243b382d902c2 0x52406980d10fa2)))) (q (q (q (w 0x16a4329866d0cfa 0x20242c481170c22 0x11dc35787350ef2 0x1f4c2c68a9706c6) (w 0x282402440d18f16 0x1f2c2c680d10496 0x1f4c1f1836f06f2 0x127454b848b079e)) (q (w 0x1b4403080bf0932 0x19f42c987c480c3 0x2fe12581170ca6 0x11dc1f783cf16ea) (w 0x1abc2b484990856 0x1b4403086f1033e 0x116c0e484ac81a3 0x95c2af851f0256))) (q (q (w 0x1cd43bc87bd172e 0x17bc3e882d90a36 0x45c33686530b12 0x34402480be8257) (w 0x2fe1e7849908ee 0x132c15e81c305dd 0x162409587f70bde 0x1243b382d90496)) (q (w 0x1d9c08087d10da2 0x119c22e80490f36 0xf3c2b480bf089a 0x184378819f0d5e) (w 0xf4429240bf8da2 0xc8c0d982550ba6 0x18742c082fd0602 0x136426b85510a9e))))))) (q (q (q (q (q (q (w 0x1fdc3f886530cfa 0x1d9c12582d9022e 0x1de43d987d10092 0xb9c4d440d18e6a) (w 0x254c0a082cc8257 0x10d419d83430706 0x2024311862f086e 0x8943b3824b0202)) (q (w 0x1e6c1c887a90256 0x11dc0688463120a 0x2fc24e849b089a 0x67c35787350f66) (w 0x1e2c03086d10de2 0x2aec2f440bf8fa6 0xb6445887bd1002 0x1f4402487670496))) (q (q (w 0x346226851b0da2 0x24141d083ad1279 0x24cc0ca89af01a2 0x23c1f48c0f155e) (w 0x1314387891b017e 0x184378819f0d5e 0x8ac01140bf8da2 0x245c24e814b15f2)) (q (w 0x9fc1fa8c3f11ba 0x67c35780bf0f96 0x8e36880610de2 0x1f72030c85b10ad) (w 0x2fe0be8beb04ba 0xeea068c0f90da1 0x92445441498d26 0x5a60ed84c882c3)))) (q (q (q (w 0x20ba0b7c83d032d 0x1004238417b8802 0x78e25087c68393 0x28f2100c62908e1) (w 0x345cc42258fe6 0x245c342618022 0x34a180c21313be 0x19441c74351849a)) (q (w 0x4f410089be86c7 0x12e444484348403 0x28ba1b7c1cd0202 0xdec4cf43778c5e) (w 0x17821bcc33711fe 0x15a424d437d8682 0xe1e580840e8707 0x10ca1d6c075030d))) (q (q (w 0x100421c43ef8802 0x10b608b86528857 0x16343c7448d8a4e 0x147e3118438895b) (w 0x202a296c0610af9 0x12241dd454f821a 0x15a656e88568913 0x11e4238838918d5)) (q (w 0xd0c19d887908f6 0xe1433c88570e56 0x12bc25488688713 0x6940d485048b8b) (w 0x171419383888bc3 0x19342f084010cf2 0x62a1c4c38510ae 0xedc21c45c58106))))) (q (q (q (q (w 0x19020c5c4710316 0xc245f745e1827a 0x1876412868e8bd3 0x2392314c1531811) (w 0x18619182fd00c2 0x95439d46518b1a 0xf3c3cf87970ca2 0x1b12328c79908ee)) (q (w 0x52c24e4661833e 0x245c39183f5187e 0x1c8a0a5c27f17e6 0x3de5f98b5301ee) (w 0x1a3c1e7841301c9 0x1c8443380ff066e 0x24bc3ce858f0ede 0x92c0a587990f3e))) (q (q (w 0xb9c48b8255052a 0x39618280f70642 0x394554814d015d 0xc1419082a9122e) (w 0x1e7c23b88b6815f 0x163c05a8797174e 0x2bc38181990dca 0x1e6448b82a90496)) (q (w 0xb9c3ce86c50296 0x2be07b83050642 0x126422684750f35 0x249c03480c10ca2) (w 0x7f416780f70496 0x24bc3cf814b0f3a 0x1b943a181990e06 0xc9436283230612)))) (q (q (q (w 0x2fcc057872304f2 0x207c04480b6816b 0x2d40aa815300d2 0x1b140cc8703125e) (w 0xc9418481fd0dca 0x1c8c13c87430646 0x1a3a034cbf3015e 0x2f9c55440898b56)) (q (w 0x163c62040af829a 0x2d63ce80490e46 0x1b940ce80af0e05 0x1a435286c5033e) (w 0x125458c89da816f 0x2540248c390ae2 0x163457280510096 0x1b945c1879f103e))) (q (q (w 0x1a435286c5033e 0x7ec4138799016e 0x1c0a028c2e3064a 0x1a435280511836) (w 0x30633086e480a3 0x1a43528051182a 0xb8c16f80b480a3 0x14419183211496)) (q (w 0x2d62c6879e80a3 0x534072c62d0321 0x67c0ce86e50e06 0x1a9417386c518f2) (w 0xc840fb805100d2 0x14449140f78646 0x1cfc09240f781ee 0x67460187030322)))))) (q (q (q (q (q (w 0x3dc33086c50dca 0x14405b80690d4a 0x14418480c080a3 0x1c8a028c0690d4a) (w 0xc7a034c305060e 0x193c34740b785ce 0x14242c6852c8183 0x93c0f2824c81ef)) (q (w 0x7963f9868e8297 0xc9413c80690641 0x11f4071858885bf 0x1e44362879f0b1a) (w 0x4dc37282fd03ce 0x64c55483210566 0xb7c352891100e2 0x146c3b787210f26))) (q (q (w 0x1c65a5806b0e8a 0x1a9412e80b510a9 0x1d143ad807105be 0x19f424f8c9c80e3) (w 0xb7c15940e3822e 0x126c23b80e3037a 0x1cec3cb40e39696 0xb7c35242e384ba)) (q (w 0x146c07183cf05c6 0x1d145a580710f2a 0xa4a038c79f016a 0x95419140df81be) (w 0x129c0f98a1681c7 0x38c44e42df85de 0x1e7c2c687451696 0xb7c078879685c7)))) (q (q (q (w 0x2d2c347865900e2 0x38c078c79f0b1a 0x1d143ad81cd0f2a 0x4ea171c2e30a5b) (w 0x1484142828701fa 0x14243ca82b9057a 0x1e6c07885ef0cb2 0xb8c2c4868f0f2e)) (q (w 0x2d2c3ad876f0f26 0x163403882cf0e8a 0x38c29686c50f3e 0xb04439847481e3) (w 0x1a43a1879d0f36 0x2d2c07882fd0636 0x1c63cf8071059e 0x3162078c3390fe9))) (q (q (w 0x18a40c840fd83ba 0x3bc08d886d032a 0x20b4038875b057a 0x2174190413b8d1a) (w 0x4ec16783250462 0x4ee05a824b00e2 0x17a40558c171245 0x259c23b847d0dca)) (q (w 0x1e6c3cb80710f3a 0x45c33e87910f3e 0x30c2171c0b50496 0x2f2423e86e50156) (w 0x83c131824c8637 0x151452482e70e46 0xb8c5e4831b116e 0x1e7c3c886530a12))))) (q (q (q (q (w 0x1c412580b5022e 0x2d63cb813b0386 0x217409d81c31619 0x1c60388231016a) (w 0x2d6038826f0f31 0x9bc55b80690645 0x1c8a09dc0710f32 0x83c05a87df122e)) (q (w 0x2d603887990276 0x7fc0fa8b0d063d 0x156410784bf1156 0x6ec455413b84de) (w 0xb8e137814b121e 0x2d403887990276 0x2424034831e8277 0xb8c137820f1636))) (q (q (w 0x1c43cc813b0f3a 0xb643f840b5816a 0x1c41fa87988277 0x1e441c2879685c7) (w 0x184435280790776 0xb8c3bf83cf1012 0xf9c05a87451696 0x8f2171c0710f32)) (q (w 0xc6e12a827f1906 0xb9c296cc010f39 0x1c8c034831f059e 0xc7c5d388bc8b57) (w 0x16ac27581ff0f3a 0x141c294879f0996 0x230c20387908b57 0x22e454782870f3a)))) (q (q (q (w 0x21540e281cb0f2a 0x1c8c03c8295047e 0x9fc13d831b0d4a 0x1dbc3c9825504ea) (w 0x1e6c03887990eb6 0x19942c485a9094e 0x2d43a28b4b0d1a 0x1284441852c8637)) (q (w 0xb3c3c8838509fe 0x132c28385ab1466 0x1e7c18d85330a62 0xb8c3cd80710f32) (w 0x45c33e866d0f2e 0x1dfc5a5868f0c9e 0x2994177431b816a 0x293c19883c91316))) (q (q (w 0x1e64299831b1396 0x19b2171c2e300e2 0x234c2af431b822e 0x2e9c3ce81170cda) (w 0x132c05a8b4b0eb6 0x1e6417184e10f3a 0x79463d452d80e2 0x14b43ca879b0f2e)) (q (w 0x2d2c3ad82e30996 0x30c205ac0b50e8a 0x1e74310867500d2 0x1e6405a879f0b16) (w 0xe14044406980e2 0x2260b5818680e3 0x215205ac309063d 0x21f4388416b80f2))))))))) (q (q (q (q (q (q (q (q (w 0x10041c2847083cb 0x1c04382870b0e1e 0xf161d083c485c7 0xc8c19081f718f1) (w 0x16ae47688088a5b 0x151c34546298682 0xdc61b888f48ca3 0x10da330c3c90796)) (q (w 0xb343cc862b0c3e 0x11dc12f87a708c6 0x1e241da83b3089a 0x127407781370cc2) (w 0xf3c0ca81930936 0x7cc50a43b380d6 0x944192891711aa 0x1d3c1368bef049e))) (q (q (w 0x1ac03b80830d5a 0x126c1b8849c83e7 0x1e241b8c3c90796 0xecc386806b03e6) (w 0x118c12f41f3879e 0xdf43c443b3893a 0xbbc1bec7bb1476 0x954097874f0eca)) (q (w 0x7c413481fb0642 0x11343cc82e90e86 0x11341be8798825f 0x954131874f05be) (w 0xb940c18765160e 0xecc0978c71126a 0x127448283a10d9e 0xf3c12f812b0936)))) (q (q (q (w 0x118c3a5412f83e6 0x11a424e41f3931e 0xdf6250886885cb 0x1e9a1d9c25f0091) (w 0x11f4376462b8712 0x30428246778f92 0x10dc63487048183 0x8c2484693824e)) (q (w 0x2582362c7670e1e 0x2fa42f04721845a 0x1d162c688088e47 0x3bc08687ff0f35) (w 0x1f2c44587d08e9f 0x4823adc58d0b16 0x9ec57c476f862a 0x1d3c3de477f84ea))) (q (q (w 0x1e5604183be8e9f 0x1be23eec7d7113d 0x1d4c3d3481184ce 0x2a5c4ee8c468ea7) (w 0x1c4c36d8520903f 0xd04215485d8e1a 0x18a4448843490fb 0x222627a87809107)) (q (w 0x622448c4630ad9 0x20c3a940fb81f6 0x1e243e786ef0e1a 0x227e1ec83bc8ea7) (w 0x22f63ac85e71871 0x5b2461c26d0649 0x10da0b6c17d0ede 0xb74024417d8202))))) (q (q (q (q (w 0x15c23b7c24b0b0a 0x10fc56a48d3920a 0xf341cf83ca91db 0x2abc3308c0e873f) (w 0x1d407d48f787d2 0x1b5c34b86b50dca 0xc940f882b281f7 0x12b625687889217)) (q (w 0x2e7c488c58b0e79 0x1d6e3ad87d29263 0xeca49ec58b0f19 0x244427b43b385ba) (w 0x24c45d98911860a 0xecc02488270c42 0x13b458f404985ba 0xece275853285bb))) (q (q (w 0x77a275c2cf10e1 0xf8c17241df82aa 0x9e18b802685cb 0x2432276c313100d) (w 0xc5c40648078b16 0xc5618a8748901b 0x22da18bc317127d 0x163c40247498b1a)) (q (w 0xb2e09082ca900b 0x1a4a066c32b0199 0x17407d46938862 0xe00183ec81f7) (w 0xf220b2c16504ad 0x23b212bc3e9011e 0x246412f43ed8062 0x22c62c788b0904f)))) (q (q (q (w 0x19422eec3130bb9 0x2fac07d46518b16 0xe002800281f7 0x34a002c55902c9) (w 0xce421c41658106 0x226e111889a916f 0x1bcc3d589d50f8d 0x162c3d648ed8faa)) (q (w 0x162c358490d8f56 0x122424749198d66 0x8ac1168c2a8913 0x5260a482cc891f) (w 0x1b9a0bbc04b02ed 0x1634377493f8336 0x183421b49438dea 0x1f0403c8b7d0b62))) (q (q (w 0xec42c686b30f3e 0x255e07c86c29293 0x1f7a4acc3091245 0x2ada0f0c1e103e2) (w 0x28a4b5caa703f6 0x1eb24b7c00b001e 0x3e4239497396aa 0x1c245e8871092ef)) (q (w 0x20424bec31b12f7 0xa745e2481184d6 0x95c5758c0e930b 0x125a12bc86707d2) (w 0x1f4a1f4c8fb08c2 0x1f5c4ad49899786 0x1094411495b884a 0x9ae13583b29047)))))) (q (q (q (q (q (w 0xece3c488a10f75 0x1c2c07b88bb0e1d 0x22ac38687130242 0x230c58582e903fe) (w 0xbf4182830704da 0x46c22b86289327 0xfcc40f499f8e06 0x264c5f743f39872)) (q (w 0x1adc090899e903f 0x2dbc47f8c109327 0x256c50d499f93ba 0x14dc39b49ab89c2) (w 0x163438287010596 0x2c4441049ad8e16 0xfe4200806908c6 0x1a1c4c084389043))) (q (q (w 0x26cc26587030236 0x2606389812111a2 0x1134231811b0265 0x104452f840e9363) (w 0xe044d889810842 0x10cc237815b02be 0x1adc16789ad1042 0x188c47282fd1492)) (q (w 0x194c33e88790c9a 0x20242a288bb0b66 0x1b6c3a4811710ae 0x11dc090870b094e) (w 0x1c3c54b86d70e0a 0x1c4c386858d0092 0x1c3c09082c082bf 0x57c4d5871108ee)))) (q (q (q (w 0x231437e44118e26 0x132c16f48218e22 0x9bc08b866d0abe 0x1c4409083210646) (w 0x22ec20882fd1042 0x1c3c0af89ab03ca 0x141c47d415f8092 0xbf416044118ca2)) (q (w 0x208638881210646 0x10440698b5d10a9 0x484410825504de 0x1c4c0af870908ee) (w 0x1bf4387871103ca 0x10444be870c8823 0x57c09086b705b2 0x1c3c45d81e50e22))) (q (q (w 0x1c2a0f2c0490dfa 0x163408b867d11ca 0xd4a208c1210e1a 0x2634381817b025a) (w 0x1d2428085450406 0xbf438586db112e 0x215c32686630822 0x11dc090870d0b1a)) (q (w 0x1c2438787130e0a 0x2f4a096c1e502be 0x57e33a862116be 0x1d8a096c12d03ca) (w 0x1d9436f86a10b7e 0x1dec28587c68823 0x133426884cf0e72 0x133e29385250956))))) (q (q (q (q (w 0x2f32285c3850775 0x66c37645bf8682 0x2a421548218d56 0x13fa215c7050e1e) (w 0x124436f48978c9e 0x16fc3d1497d9582 0x16fe3d587a50f22 0x1e465818b510939)) (q (w 0xaaa4c0cbb90e21 0x1ff441d83cb00aa 0x3b607684b680ab 0xaae16c80490dbd) (w 0x18a2070c12301c1 0xaac35a46298202 0xe4c1cd84fe8557 0x7bc0f484b88727))) (q (q (w 0x20641d3837483d3 0x196e32d87628ffb 0x126a4d5c06b0c89 0x192426f49ad952e) (w 0x13f431e8c549363 0x18741df85dd0d1a 0x175c10644fd8682 0x1141a285f8841b)) (q (w 0xd9420383ff1752 0x128451783bf0726 0x20941c2850b0e56 0x2024317868f0c9e) (w 0x20640f88a8e8727 0x132c3ed45d791b6 0x13cc1bd881c8fb7 0x1e4a277c4ef09e7)))) (q (q (q (w 0x12a43d087b31762 0x313435944a9895e 0x25ea257c6a70d62 0xd4c38547939176) (w 0x1c321a9c7090e0a 0x1c423d0c6ad00ea 0x1f443d586d31796 0x188c21a48198f3a)) (q (w 0x230601488c092f7 0x189e00480970c4d 0x26de57081dd16c5 0x26ee26181ff1711) (w 0x136454982990945 0x151c2c7855f17a2 0xa7418144a38a26 0x18042e985f10946))) (q (q (w 0x194433285130a22 0x1b64374868d0582 0x151c3a4858f0dc2 0x163c15585608607) (w 0x1bcc2c7831b0a8e 0x116e22d86b48637 0x116c18184590d69 0x163c18d81170cda)) (q (w 0x11d4226864b0de6 0x10ca155c6f30556 0x1a1c386430390f6 0x1e4285431b8e26) (w 0x1f9446d445987b2 0xbc548445b950a 0x128e56b8ad9148e 0x261a289c0f90da5))))))) (q (q (q (q (q (q (w 0xc459a41118222 0x15862538ae71626 0xc410889f71625 0x2e422f8c4c904a6) (w 0x2ea43964037806e 0xc6235ac1a50352 0x1c2c442870f1176 0x2b5c1aa81608633)) (q (w 0x18840ff8b0482c3 0x243a36cc325122e 0x6a428046e19136 0x1d440641a9834a) (w 0x4640aa85fa8dd3 0x17ea396c1950326 0x1cb40c881551256 0x118455e480d95a6))) (q (q (w 0x126c3e58acd08c6 0x2ed419c849d16de 0x184428583bf079e 0x1ea43ad83851012) (w 0x25425387c50f16 0x203401485fb0126 0x2b4c396806b010a 0xefa042c0490496)) (q (w 0xe1430887bd18ea 0x1d443c5880909fa 0x24c04a84a70f8a 0x1ea403580490ece) (w 0xcec1a189d889fb 0xefc51785810736 0x1844317885b0a16 0x1cac1c2880910ae)))) (q (q (q (w 0x1ea43d987350f16 0x1f2a1cdc7c50f36 0x160447285070b0e 0x1f141cd81170cfa) (w 0x1bc44c482fd0a82 0x17ec56388bf05f6 0xa43e9875b09fa 0x1ac024824b0322)) (q (w 0x1bc21cdc0850f36 0xe443958a2f13b2 0x1ef41bc8477090a 0xd0c24e849b135e) (w 0xefc1e7833b0682 0x2024308862f0a16 0x1ecc39a878b070a 0xcee3e284a70f52))) (q (q (w 0xe6c65d82f10645 0x25404d85fb02a6 0x92c3ad833b013e 0x2143cd806b0092) (w 0x1d6c4c4865e812b 0x10b45c643798f52 0x126c08e85628737 0x21543de89ed023b)) (q (w 0x207424d866100d6 0x1d9c12a875b07ce 0x2a5423c8a2e885b 0xd040e086370ba6) (w 0x1ecc3bc87350686 0x13f64a986788687 0x13f42c3c99f0f35 0x1cd403e8081076a))))) (q (q (q (q (w 0xf541e883850f66 0x275437883b1176a 0x1d6c3b788090c5e 0x161a1dac7d30f96) (w 0x1bc41da83bf0686 0x2024317861113aa 0x1a3c3278737070a 0xf443e9875b0ede)) (q (w 0x1f2c1d88bb507aa 0x301c59485fa8687 0x106420543b58882 0xde43958749027e) (w 0x10c41da86f11312 0x1f4c3b7875b0f66 0x11e41fd872a827f 0x2ff451743b58ede))) (q (q (w 0x64c07781371106 0xd041df806b032a 0x174c31b81c10962 0x1c3c09f879b076a) (w 0xf441ea8343176a 0x1de41d883850e6e 0x184428d83cf0f66 0x193c404862f0c46)) (q (w 0x1f4c3ad876f0d1e 0x26404985fa827f 0x54c06b81908687 0x1cba1dac0490526) (w 0xbba1dac3b5060a 0x21543a743d18996 0xc5a1eac76f08e6 0x246c1ea431781f2)))) (q (q (q (w 0x97403a80490ece 0xb3c32286d087ab 0xf543e5877f064a 0x8c03a80490ece) (w 0x15040e6894087ab 0x16f44168321057e 0xb6401382cf0fa2 0x1d9c3b780f90c8a)) (q (w 0x1e2c49486d10092 0x1abc050807507aa 0xed438782830ea2 0x9e147800f0016) (w 0x27e2050c31d11b1 0x256436884c51356 0x2be413c82e903fa 0x2fcc0248767059e))) (q (q (w 0x3c14780270142 0x9e1da870f0506 0xa4c14f89eb0641 0x25da013c049004e) (w 0x1b4402487670ede 0x8f410280068143 0x166c14582590bc6 0x4d415e80c50032)) (q (w 0x17bc14d84d90266 0x4ec3fb85a90b6a 0x1e6c22b858910a2 0x1ecc3bc8735010a) (w 0x1d44050870f0ede 0x1243b387d105b2 0x4fc28540078da2 0x1ea412b878b0f8a)))))) (q (q (q (q (q (w 0xfcc3b788090c22 0x132c16f88d28033 0xf3c42a848d0f7a 0x1d9c3b7892d093a) (w 0x3163a887cb0092 0x131c0de8b070565 0x1ef419c823f0386 0x162442a85ab0b52)) (q (w 0x97402487670ede 0x11343e587510d5e 0x64357825d018a 0x1c3c00380850f36) (w 0x1e3a887cb0142 0x1c08080850f35 0x1243b380a10e1e 0x30bc29640078da2))) (q (q (w 0x1f2c48d80068033 0xbfc61940078046 0x154c2bf40a18516 0x214416882d5130a) (w 0x19a42f280a11096 0x100c02185910b3a 0x216c21982cd07f6 0x1cd440488570c5e)) (q (w 0x1d6c3b787b30ef2 0x1ea400b89890fa6 0x17ec07786f10f36 0x2aa4042813702aa) (w 0x1d9c0c98933032a 0x1c03586d10092 0x19415481708143 0x4dc17d852d0642)))) (q (q (q (w 0x178437883091016 0x9c3b785890b86 0x1abc024876701f2 0x284387802300ea) (w 0x1ea43688751000e 0x2372003c7cb1236 0x10b43ee40278612 0x1d441f3849b093a)) (q (w 0x269a032c0070092 0xf443fb40a181f2 0x1f443de81c308ae 0xb3c1738855047e) (w 0xc8c19082550efe 0x16242d480490ece 0x295444140c58ede 0x16043e8850708ae))) (q (q (w 0x15043e989890cea 0x4043b782fd0612 0x312099c0490ece 0x1e6c09988dd12fe) (w 0x216c346861f010a 0x1c3c3b7878b10ae 0x1943c580230142 0x1243b387510ede)) (q (w 0x1e3ad80070da2 0x1a3c239864f1145 0x21649c849a80cb 0x32423840a187ea) (w 0x202431781431016 0x4ce2a082fa818b 0x94c0f8802f158e 0x11cc09b806b049e))))) (q (q (q (q (w 0x3bc003876f1016 0x4fe12188aa826b 0x554387875b1015 0x3bc011876f026e) (w 0x1e2c48f870e83fb 0x21c6028b670d5e 0x21e00382110ede 0x1d9a102c5cd000d)) (q (w 0x1dbc14182c5057e 0x7c409981c301de 0x1c3c239806b04a6 0x169c2f78087040a) (w 0x3bc3b788090b12 0x7f43ad80070422 0x2540c940878046 0x1d6c06a81350e1e))) (q (q (w 0x25604385fb0046 0xfb421f84e108d5 0x293c19a83a11846 0x1f641f383c9071e) (w 0xf3c07185248267 0x142428183810792 0x1f1445481330f96 0x2541788203010e)) (q (w 0x193c08b86530fa6 0x38e3b7875b0d1e 0x218c31b833d0381 0x1b403985910b3a) (w 0x142c1dc86af0826 0x1cd41e783f5124a 0x1f2c1a687b30ef2 0x1c428385090a1a)))) (q (q (q (w 0x1c071878b1752 0x21c2fd80c30f8a 0x1ea43e980950406 0x1a3c32788090c22) (w 0x1e6a036c76f0eb6 0x1c3c089809f0676 0x1d6c036806b08e6 0x3bc01180070ede)) (q (w 0x1e2a036c0870bf6 0x64c09b83790c7e 0x1f14003876f1552 0x21e01480310012) (w 0x2bdc2f48bf313f1 0x1f4a04ac0070d5e 0xf9c12a87cb11de 0x1e2c4608613079e))) (q (q (w 0x202432985a7123e 0x3bc003876f022e 0x8c043870f0f8a 0x240128029012a) (w 0x1c3a012c75b00da 0x1dbc035809f08e6 0xb6415e406d800e 0x25609b8378810f)) (q (w 0x1dc38781971552 0x1ea43b7850b00d6 0x4ce453876681c7 0x1de44ca81450f51) (w 0x5f622b817c826b 0x62a0cbc6610939 0x22a2082c403020a 0x303202dc3cd00b6)))))))) (q (q (q (q (q (q (w 0x245c57c418b89c2 0x13841e084c08383 0x91c56b41fd86ea 0x9bc00342058ffe) (w 0x224c102878a84b3 0x1dbc57b84a70f8a 0x1f4c3e58255000e 0x8163cd8259004a)) (q (w 0x1fdc16782d90265 0x1b4440987d10996 0x1dbc22688ff08c6 0x1c3cd875b040a) (w 0x1f1401280e28267 0x1dbc3ad868f104a 0x1e2c1e783f50d5e 0x38e09988e1092e))) (q (q (w 0xcdc2108025088d 0x38c33f87dd141e 0x1f12071c2050f36 0x8143b7847700c2) (w 0x38c3e5875b0fa6 0x1c5c17540618932 0x1241918917064a 0x1842318205000e)) (q (w 0x27c58940618f36 0x940a9819081c7 0x9600382510686 0xaf407780950321) (w 0x1d6c3c585890bde 0x2be4110831110ca 0xb3c01281c303a6 0x1dbc1918325122e)))) (q (q (q (w 0x1243b387c5000e 0x25609e87a8804b 0x25437880ab0381 0x74c19282cf062a) (w 0x43400380230386 0x1d9c03080250e1e 0x83c0e040958092 0x4ce0038095049a)) (q (w 0x163c19c88870f95 0x1b4422b8473086e 0x8c3b78b2f0fa2 0x1d9c387810d094e) (w 0x1ac36285bd0c3e 0x124003809504a2 0x96099802500c2 0x1c13485410641))) (q (q (w 0xdc204ac2cf004a 0x1cec3c583cf013e 0x1f143b787d31126 0x9bc3e58af704aa) (w 0x4d2099c007004a 0x202c425847300de 0x1d9c011876f0eb6 0x18408682950092)) (q (w 0x2be4024876715ee 0x94003826904c6 0x4cc3874025812a 0x1cec3e94025804a) (w 0x1dbc12a826f0f96 0x1861e787c5000e 0x1fdc00284cb18e5 0x1e6c314878a80df))))) (q (q (q (q (w 0x1f4423185150da2 0x1ef43b7844d00de 0xc941678323004a 0x1b64297406f8eb6) (w 0x11dc39088e50f96 0x45c33e806f0932 0xc8c17e87d30eb6 0x1843e280070ede)) (q (w 0x1b4068870e80c3 0x8e0118007013e 0x184003826f0171 0x1b44b0849680db) (w 0x14cc298890f0446 0xac4012800704de 0x18424e406d80c2 0x2ed401183c880df))) (q (q (w 0x239417e8bef0b26 0x1d6c08b86530cfa 0x1dbc23b88f50fa6 0x1f2c03087c5000e) (w 0x18424d806f00da 0xb7437084be8047 0x249413789cb09d2 0x22c2030c3330662)) (q (w 0x1ef43b782d910be 0x1843e587d1004a 0x1b4400380250562 0x8c1988c350046) (w 0x1a1c50f8b9680db 0x1843e5806d079e 0xac401280070fa6 0x1e3b780230f8a)))) (q (q (q (w 0x1e00380490ecd 0x2322011c1770325 0x2662012c15d02b6 0x163c34787f30cd6) (w 0x117436185e70ede 0x1cca030c4630da6 0x15f4280829d0432 0x19b433e864f0aba)) (q (w 0x21a408b868f082e 0x151c2c584750ca2 0x1ae447d86d50a0e 0x128436983910d82) (w 0x8cc1a8406d8d96 0x70c1b284cf04aa 0x266427f82030436 0x193c07680c10972))) (q (q (w 0x15241c086530fe6 0x18408b868f0a96 0x1b3c2c784cd0ff2 0x1b2c00384a100da) (w 0x118422684310d92 0x23fc1c884630da6 0x117436185e70ede 0x12453240618d9a)) (q (w 0x129c5318ad71942 0x179c030880108c6 0x1ada030c6c308ba 0x1b60358795032a) (w 0x65434a80770d6d 0x1ac03680d31186 0x130419c89471336 0x19b4412855d0996)))))) (q (q (q (q (q (w 0xe1408b868f059e 0x1b1c2a384750b16 0x113400384a70daa 0x1b341d884630da6) (w 0x3da036c76f00c2 0x151c36a406f8a8e 0x1b3c226876f0ff2 0x1b2c00384630da6)) (q (w 0xe1444b409580da 0x1b1c34785070942 0x1b2c3b788fb000e 0x1b4c36a858b0d9a) (w 0x9bc0b586bc8173 0x34602486bf04aa 0x1b403084610171 0x118c22e8095124a))) (q (q (w 0x1b4c2a3800680c3 0x1a54068832480db 0x207436140958732 0x1b542c58061012a) (w 0x25616786d30d96 0x9bc6398a871155 0x3c400340b98092 0x73415e80ef0892)) (q (w 0x157c26580b90d7a 0x45c2f7866d012a 0x12435f876f0b12 0x1b34369858b00c2) (w 0x1b636a806d0d96 0x126204ac2550ac9 0x28743a540d180c2 0x2074036806101a2)))) (q (q (q (w 0xd5402a406d80c2 0x18424e405587ce 0x4ce30e83b881e3 0x108422183390d9a) (w 0x1b0c369858b0ab6 0xf3c030806d00aa 0x1b543b780f1124a 0x15450d849880ab)) (q (w 0x156363806100da 0x1a036c4a10e6d 0x34423b85090ca2 0x15436786cd0daa) (w 0x2692068c6d30ede 0x29e42aa82e717e6 0x127449685a507e2 0x156068805500c2))) (q (q (w 0x34603b860b123d 0x15603080550931 0x1d62078c3a50aa9 0x1fb209ac6a100ee) (w 0x4043b2416b8092 0x115c3d541778d9e 0x10dc21c84010d8e 0x26f459889a88383)) (q (w 0x1f1c33a8621040b 0x8663e187c90b16 0x86610c858d0f91 0x64c55d80290149) (w 0x16e2119c0490322 0x3cc45c42598802 0x8fc0738003038a 0x18c403c85a90b6a))))) (q (q (w 0x1dac0b3878f0dea 0x1242c287b70efa 0xe10c8209034a 0x28640f28035046d) (w 0x1bcc65a878d033e 0x2c2408e80030b16 0xa7c17d88fb026e 0xf414a8321059e)) (q (w 0x9fc49889111232 0x2434298825504f6 0xe4424283ab08ee 0x188447f89250ab6) (w 0x184230845d04be 0x864101858508c6 0x3889a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,977399325296812075),(2,8855473049821239558200),(3,114),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(12,16711647403),(17,56826155065912769400422539),(18,114852565094406978030247963),(19,16174522513),(27,673463562802440916150704545799),(29,15637487750),(36,183),(38,66498447197157976588845200),(39,66497856824778177679360139),(40,14362001441),(42,1761304),(45,113812742430862),(46,86871888756769),(47,13651113095330943262770),(50,34564126666141063593346164052830969878),(52,14362787926),(54,896306371617738378730550288463),(55,37783396492999086156791868),(56,38689611206323248063561770),(66,16174940336),(67,93696215411453014768295958),(68,4722645723640808816654),(69,1040445877024596103),(74,132506722099249),(80,16174678161),(84,8486430102296889712670),(85,11745468573),(87,10671595655),(89,932356183070220359),(90,12349472925),(91,136901815607472),(92,136355616981167),(94,851280396406726710),(95,11142342353119804121105),(96,4722848421910810181674),(98,38688983868390008162607123),(102,2028471242300489109506482273075206),(104,55501070128021961757398629006233034769),(105,11677450286),(108,972895730300936330),(111,116010692018355),(112,529901812135089096124200550547),(113,571996610354648598304380805254),(114,6936795525814429147290),(115,3122240455364105195389349438561857214248787978),(118,59485062437019639940397353020015870024),(120,9187559534127987933328),(123,4612208498113751007292),(125,86446092020564046375149596),(126,1040445325121503367),(127,136353804845256),(130,57496048109911269118097682656053641235),(131,136128068501605072126751663333406916403206),(136,8486475169637500330190),(138,64986515114354248252702858),(139,27717009470),(141,117659959279639),(144,10603716638),(145,117659959279767),(147,12618090910408166268998),(148,82209907469565501607387150),(149,2039989),(150,121509457936414),(151,131950053294161),(153,38689574240771459292643390),(154,7600878292668978028559),(156,101165674143774),(157,38690090862199910749888537),(159,8892375574860365389991),(163,163418362162067680691423887366),(164,27808651518889292021841934),(165,8486322025807343861928),(175,136905372188702),(176,69823804979453882640195722),(178,783669770032766991),(180,1040455772025577647),(181,1117024661601108112),(182,4722614197893325832206),(183,788221204926480526),(187,1080963973643952151),(189,38689869393186286123597850),(190,12618117929805699014681),(193,1441965),(194,10551816850933027127318),(195,10551816850933027127310),(196,10551816850933027094542),(197,1121528813869990059),(203,121509995208846),(208,80273610948643),(212,199018853261347),(213,91819019944070),(214,94018043199622),(215,1080951332146298992),(216,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(222,16711999657),(224,12618689902352678830102),(227,2089335797133173826439968242941962),(228,12765664862997775466522),(232,86441553689107622403383310),(234,7600842272124739649670),(235,1116958680500396061),(236,1540279456911474758),(239,87421577379868),(240,8892371075109162901638),(241,1116958686003912803),(244,1612345298024603689),(245,7302553858654636807934968194465862),(249,9187514494833112236232),(252,120958427046035),(254,75264524642109966758838415),(256,225331384312115152915699851293),(258,136900741759082),(261,1342097980676988938),(262,1819512526527094794),(265,95669055742090),(268,1056874),(274,15680250435441118732358),(276,1121528813870252205),(281,7896134300739109601424),(283,1116980129165262968),(293,1491007),(299,113810125062289),(300,284758551195922939519995338766),(301,13577348635934796931113),(303,16644964481),(304,810744151738220686),(306,96218878451854),(309,1121528812326477993),(312,1085463728873414798),(318,1121528812259319953),(324,9150233644879191466009),(329,100067639189650),(336,132503299317935),(341,74959156763271189135605788),(345,1080965077316993168),(352,4612231017210392854588),(353,86871083008033),(355,103371644007116257754800150),(356,10552249264674559721519),(357,7600770197484378669086),(365,203417369329699),(367,1044962119559594158),(368,86867257516055),(369,12766074727397505351706),(370,16711803081),(375,15571148966),(384,8486466158037782855851),(385,1544785255830536218),(395,136187913165410317496314175505),(396,8458378870739524919663612861800478),(397,72541378829947382803185694),(407,1080979922871271568),(420,12027664488512367419398),(421,12027736550504451858438),(423,1080982671650783376),(425,111834124528259073936080926),(429,1040455773166362759),(431,9187559539076595646664),(433,118761216106634),(437,13208332681419164295238),(439,2109625644049796111800782264066073),(442,1121528813870252208),(443,15827788350986566361114),(446,38689906390266022139150398),(447,103915661418664),(449,14765686929),(451,8486475167988299972808),(452,2596457949037800486361735711146015),(453,262473514573395310948597170186),(454,16711868624),(457,1427404240375257292179721552501433272480579598),(458,1504253408134668358),(460,16174743697),(461,174245343505405994484886526460796766388258),(463,113813212414094),(470,86440483710397902728937489),(473,39881505337821465389931389586980069390),(477,1504246261309063182),(478,1504246261309030414),(479,1504245711217672206),(482,995409880751382726),(493,117110606110860),(496,7711671376794841366666),(498,132505044328590),(500,74962293209726507498004688),(503,12765664863547799822362),(504,9187559534128390611151),(505,16711393425),(514,711654511353274393),(516,12470404365078758055954),(520,4868228962204120817302170715471903),(526,124523639479311455545344020),(531,9150670554527931424966),(533,103371644007153091326754838),(535,8855148803289835233310),(537,1558296054712647706),(538,1540279456911474710),(540,1540278906820018198),(541,977399330801049742),(544,118208171483271),(556,100949475383917387656323089),(557,9187564043223227007144),(559,136903762043084),(562,136903627759817),(567,1558296054712647754),(568,1558295504352788506),(569,4722645723640808783886),(570,4612231017210124419128),(580,12323460986805389221902),(581,132505983975581),(582,4722875446807511941168),(583,8892267496166158344337),(584,10551929453568162258958),(585,927808049665204302),(591,1507389),(593,69823804979453883109982376),(594,10551929453568162258970),(595,227),(596,24832032869),(598,131955220815950),(599,111834788547995332696752144),(601,1080950782457413665),(618,13208413748962376736809),(621,13282160193960348811304),(622,297137347494716231541116469282),(623,13282196226605859799080),(627,136904701575337),(629,132503769047097),(630,11142297321521979711530),(631,1117020816129253544),(632,114363102224523),(633,9150670556178675261608),(634,103371643597287042329468950),(635,136352126795896),(636,136903963386063),(645,12322906976431257542670),(649,1116958681976791063),(650,136903761993935),(655,1932092074401251350),(662,12617941163),(679,38688836240390374667051034),(682,9187559527530716823696),(683,1085484072322023622),(685,16175038679),(688,8523359645636050116774),(689,136353804845263),(692,4722888963653842223154),(695,1121523865061097589),(705,14497153181),(708,28992077886),(712,14351864145614343323654),(713,114861530230040104836759632),(714,14499438098204019736582),(715,74962256293718157952106630),(716,14315123789751604543522),(718,14942159955973048975366),(719,15089733908562725388294),(720,13318999609771288756258),(721,9187577558973267247304),(722,16711876777),(723,3514655),(724,3547439),(725,4722762847470307754006),(727,111225787635561995961163824),(728,100949475365900790123339790),(731,810742502202245148),(735,886440030015614491292758392911),(736,104579684166843116713918490),(737,3547423),(738,86441110967258649601458198),(739,109412029908202684592807978),(740,98967925784622),(741,163424407602926079720237907974),(743,1035945570160394329),(744,14647165200672710262850),(745,14942313105852063088706),(747,75264524664630714949877934),(750,4722830383870988599310),(752,10551947467966604615705),(755,14228791503),(756,11745337489),(759,3547447),(760,571996610059500693125028044942),(761,80273610948709),(762,711649014735487006),(763,1035908187906162790),(764,2028448957264014187361744988487686),(766,1080944184179867760),(767,702641815480746012),(768,15052993570294320398402),(771,13651153627726985224245),(772,1040455770549117063),(774,2810191),(775,38689574240771459292577806),(776,3514703),(778,3187027),(779,1085481319381712967),(780,1116972981198831736),(781,932336941617201287),(783,3449175),(784,1974445),(785,3514711),(787,1035941725963935883),(789,39879436331496514172140071875254927391),(790,6936795525814429106327),(791,3514715),(793,80273610948714),(794,11437373169657520209951),(796,136903225106589),(797,136905372786857),(798,3449191),(799,932353986262196362),(800,10551785325185745502233),(805,1769565),(806,3416427),(807,3481963),(808,4612231017211466842174),(810,9187564043226314096814),(811,10671497355),(812,3481969),(813,1035927977571672118),(814,995390085313699978),(817,3416435),(818,3449203),(819,2069053393575331976329668780900358),(824,7637740263871517638790),(825,968372336846889098),(826,16712081577),(827,85769021268059),(829,792729753094414482),(832,127005338452137),(834,14497161361),(835,4612194984016132833342),(836,3383667),(837,4722929496601989447742),(838,28186771518),(839,28455206974),(840,1049460222970953873),(841,103369872903525593663594566),(846,9150670554527931392200),(847,6715263390865646919705),(858,199017712181283),(861,14430101705),(876,132506788954287),(877,1080950780377014302),(878,797233351647977615),(884,14206428078128464511811601),(892,98968060395688),(893,819740896169000983),(895,86447346507248549999083611),(906,114852675792886373922201692),(907,103916265398441),(909,6715330995444370751542),(911,927821796849270862),(912,15906611389),(913,37782289539703984942719001),(914,80273610948698),(915,16711540905),(917,38689574245281106435366974),(919,12617949363),(923,109412398870107956041179215),(925,4612194984014522073136),(926,98967590600828),(927,815238954265763984),(929,16711549097),(930,235303877877822),(931,14832705692),(932,4612208498113751253054),(933,8486497688185728516296),(934,104579979530957366427017294),(937,594273484366566435764977393696),(938,7969961829223347151006),(951,63),(968,136355549880488),(969,7626800098751578003512968018853918),(976,8855148803294063091727),(1003,14832836817),(1004,113812943519882),(1005,1612416773058781282),(1006,132505983983792),(1007,132506654736553),(1008,255034388509275425107414999082),(1009,3449209),(1010,124806650757288),(1011,109416641823901944197537822),(1012,927827845304074318),(1013,96218744242310),(1015,8486497687085747134664),(1016,4722911482202137542712),(1017,3481959),(1018,38689869460746876463071270),(1019,4722911475605067776056),(1021,9150666051479267770566),(1022,1121528813870227632),(1023,1040449725315334286),(1025,927808048926761015),(1026,4464621029225822404656),(1027,113643639274792352479641625),(1028,28723642430),(1029,4722645723640808816662),(1031,932354531118497878),(1032,1085466478256726191),(1034,8486213872887242481687),(1035,8855473083357954695207),(1036,12618689956783269544024),(1037,132506990739663),(1038,16175005903),(1039,96217871818782),(1040,702640713820807199),(1041,9187559539076595622088),(1042,3481935),(1043,131953811882113),(1044,16175005897),(1045,198094285300995605387404460046),(1046,3449143),(1047,4722780864068645797914),(1048,86322065752154),(1049,136904768422068),(1050,86866720808990),(1051,80273610948732),(1052,594245071879327059109264850984),(1053,1040449725382910154),(1054,96218408771726),(1055,711647911263723535),(1056,136353267228750),(1057,3481903),(1058,132505044336838),(1059,127008425828509),(1060,3383607),(1061,4722645736836559159318),(1062,2332702436106670082195404007612430),(1063,38690090862199362336251929),(1065,819735405792378934),(1066,4722830383871055749134),(1067,27918336062),(1068,1040432131183337622),(1069,3416445),(1070,111230030553340381506175006),(1072,13892837515),(1073,14315123807345938333762),(1075,1646748),(1076,4722888963654916128830),(1077,87421577379930),(1078,96217938968715),(1079,932341340804694166),(1080,132503769120943),(1081,761945),(1082,118761685942470),(1083,3383631),(1084,3416411),(1086,103367400792108542871592982),(1087,100952906816085069752877070),(1088,114907287519310),(1090,86867257745438),(1092,846820507706404471017958989846),(1093,16712081522),(1094,13893214406),(1095,927828394320977935),(1096,136905573982392),(1097,37783101309046415067316241),(1098,711631969956159518),(1100,1914089222441812010),(1102,4722645732437975711782),(1103,12322933991431280402446),(1104,255041945181199821217651351566),(1106,136351858475181),(1108,113812742193290),(1109,132506721845420),(1110,1085469226834428073),(1111,1035927975893524519),(1112,4464621029226359275576),(1113,38688541092472550863323153),(1114,8782877617357913024862267493269518),(1115,1540340479806816278),(1116,2170465435547780508135207559380998),(1117,1116979576859156510),(1118,9187433411894454108214),(1119,97867944665235),(1120,114363102060679),(1121,12349464721),(1122,711635265403674654),(1123,132505379938511),(1124,14020088512500852293692),(1125,13208332681418425950255),(1126,113810125013127),(1127,13245041498890371907606),(1128,136904768725208),(1129,136904768585912),(1130,103915594293390),(1131,96218677321870),(1133,1121528813870399654),(1134,16174776465),(1135,927808051544481870),(1137,38688983814330319892619278),(1138,14020088508102268911676),(1139,16712081615),(1140,8486470663288824971407),(1141,75264524597068473464111304),(1142,12766263877484558278687),(1144,16174743725),(1145,118211594215559),(1146,121510599155912),(1147,13892722830),(1148,6494019569317285339151),(1150,13691871387),(1151,14564384972),(1152,255041945181199821217651351569),(1153,136903694917813),(1154,16711885004),(1155,21435890738124688538264389997746659345),(1156,1121498023853416620),(1157,1080965077316984976),(1158,16644055130),(1159,8597218666330316988586),(1160,1116996622980808833),(1161,1080962878159519873),(1162,1507377),(1163,1482928),(1164,136349106577424),(1166,14497259731),(1167,86441110967250403264217105),(1168,86440483710397902728904721),(1169,136352059801780),(1170,16174973137),(1171,87421510361227),(1173,14429577351),(1174,1769677),(1175,16644751565),(1176,1116991675178483841),(1177,10671513742),(1178,1507501),(1179,1802441),(1181,16617195862012337906097615151594356742),(1182,1117005965943611470),(1183,702611022107893777),(1185,131951865372700),(1186,963886330949066886),(1187,119310837670039),(1188,4665484090702787615318333681164310),(1189,136905573990569),(1190,6715263390866586460175),(1191,6715398548333900587023),(1192,1441949),(1194,14765629585),(1195,927784407883046935),(1197,1085495068377948360),(1198,2028466290842674116885172300431366),(1199,136903627784342),(1200,15906611372),(1201,132506990739625),(1202,13356005721448725102666),(1203,114852565094406983399596124),(1204,132506722214096),(1205,1040455770481967273),(1206,1040449725517127830),(1207,927828394523099279),(1208,12349415569),(1209,8322146379),(1210,2028466291749552967052931537059858),(1212,14765719633),(1213,1932092624492707862),(1214,5801219803970142283908184690384910),(1216,1116979574979878942),(1217,114363102478471),(1218,1000293334364073784938147889181),(1219,8486475169637500305608),(1221,8486466158589753508040),(1222,9187577558973267239112),(1223,136903963369680),(1224,14765654105),(1225,529893348768682877856162373662),(1227,15906570445),(1229,38688983890914605919617038),(1230,127008761258150),(1231,14429692049),(1232,1040455772629491847),(1233,1121530463808970968),(1234,98967590600728),(1236,1507509),(1238,13960282269),(1239,1745104),(1240,15053083657681976754216),(1241,1040450275608510671),(1242,1121528814205984976),(1243,9150666051479267565703),(1244,86441110967250403264249873),(1245,9150666051479267647654),(1246,98967590600810),(1248,195616893917576365164294520846),(1251,114363102494918),(1257,11611119761),(1258,104576695564619044209549341),(1259,75264524642109967228846280),(1261,8117522242974917017740),(1265,118761684885527),(1267,127558852591655),(1271,16175038676),(1272,16175038671),(1273,1441853),(1278,8892141388778314014750),(1279,10671538203),(1280,16175128777),(1281,9150521906047507890285),(1282,86441406115155032525709329),(1283,16712081628),(1286,14430118089),(1288,132506654998729),(1290,98967590625448),(1291,8560329705972183711912),(1292,2535566147130843135409465820684302),(1295,16711819465),(1298,118209782268051),(1299,1612416766616059942),(1300,108208048433055081739894822),(1303,12765628834750780792858),(1304,316947410474810426097557692478),(1307,1044962122311327951),(1308,113810125045905),(1309,8486479672687237652682),(1313,19948973322278186973741062),(1314,96217939001489),(1318,127006881923177),(1319,132506722107595),(1321,113812741644303),(1323,121510196502728),(1325,1040445326933352583),(1326,14564352146),(1328,1040449725315375251),(1329,9150666051479267893455),(1331,12618090910408166268950),(1333,16712007861),(1338,16443441308),(1340,136904030486712),(1341,927840490828922958),(1342,1121523865128206516),(1343,13208386729564038815782),(1346,98967590600871),(1349,6715331001493094449206),(1350,1117010367546597430),(1351,75264524642109965081100456),(1353,2535600816102142132265419658395682),(1354,122407096840658888262115334),(1355,14832697501),(1356,118761216082077),(1357,819754099772031030),(1358,13651153631026661310546),(1359,117659958239255),(1360,1085463729074946190),(1361,932356186829086859),(1362,8486322025257252274310),(1364,10671595662),(1366,819742553758810166),(1367,14765645969),(1369,12349513885),(1372,103916064014390),(1373,117659959222411),(1375,66498447057536491931697290),(1376,86441553689108172293513230),(1378,118210788769938),(1379,98416425255046),(1380,788210208669253766),(1381,968361341193633882),(1382,8523413684433464967302),(1385,14429708435),(1387,1040455773166624934),(1388,69823804979453883109982342),(1389,13651113095330943262802),(1392,127008760782983),(1396,121510532079773),(1398,111225898279992691517685777),(1399,6936795525814429106322),(1401,10671595670),(1406,96217938968711),(1410,810744701695393960),(1411,131957033476281),(1412,14832787611),(1413,810742502202261534),(1417,8523413693231168536710),(1418,101716571013289),(1419,127008760971335),(1421,136905372336297),(1424,1035929631335964806),(1425,69520060742900351029821599),(1429,112712559599764),(1431,1121523315976298665),(1432,136901614207082),(1436,14429708423),(1437,846778446919319706),(1439,113257818792014),(1441,79172958330896),(1442,1035891143395270746),(1444,14497251484),(1447,72543260834744847966658703),(1448,1117024664621293736),(1452,828754701017391134),(1453,1085466478122352670),(1454,1085482419764977679),(1455,1121498023584841758),(1456,98967925956720),(1457,74962256293718159898493070),(1460,1085467577835462710),(1461,819754100107386934),(1462,120960843440335),(1463,14430109900),(1464,7600878300365559554063),(1465,12349464749),(1467,117651435413527),(1468,96768767614991),(1470,1035941172315086919),(1474,69521130766659259036942470),(1476,9150666051479267508390),(1477,1117019159747502185),(1479,114852565058373786857340957),(1485,16443400372),(1487,1116991675178483832),(1490,963836848563445846),(1492,13355924648408021327914),(1493,1085468677078638758),(1495,711654513434615946),(1501,103367622207080622914215958),(1502,121510599254173),(1504,1116978477884440669),(1507,9150404784419448447030),(1514,1035883993079472151),(1517,810742502202146832),(1518,1035926881885814886),(1519,136346555850807),(1520,9150620988537844391975),(1521,132506722099345),(1522,11437373169657520111647),(1526,1085495068377850032),(1527,12617900177),(1529,1417361),(1534,13959405657),(1538,932341891634380939),(1543,14497210513),(1545,14496800913),(1548,1121528813870244016),(1551,14497251473),(1552,117570471175457090184601610),(1553,120960776306895),(1555,13872496542763753201720),(1556,891425031574052344718489354278),(1563,136904030412957),(1564,16711811229),(1566,122406174417886809864421391),(1567,16175038609),(1570,1010267275345448851108805279782),(1572,16711909521),(1573,136905372704925),(1575,75264229273503114548084790),(1577,932341341543014539),(1578,108202661326189092844003375),(1579,1121528813870096557),(1580,932341341542989959),(1581,104576695600647841765384221),(1582,1002758937318736161087940681743),(1585,6641602578040927518875),(1586,1080949679992332315),(1588,963870381855465495),(1592,1080962878159519856),(1593,132506721951920),(1595,16175136941),(1597,108203104088588605979025455),(1604,98967590600794),(1605,1116958684124274711),(1608,16711491729),(1612,131955220652110),(1619,1040450275608486038),(1621,16175128745),(1626,9150512881256066572303),(1627,14832722075),(1628,130304208887976),(1629,97318457401482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1094235837b12d1 0xdba01ac25f092a 0x25a464484cb0802 0x26d44d28bdd0942) (w 0x124445867516d2 0x8cc09b8148807b 0x12b43a9838500f2 0x1b3c0cf82310b0a)) (q (w 0x1863d386ad1286 0x4bc03082ef0fdd 0x125423b82190b1a 0xc24001803508d2) (w 0x262c25640618642 0x1a408087cf1292 0xbbc079c0490ed6 0x9e447a80610daa))) (q (q (w 0xf448981f103f6 0x864192893512c2 0x12540248069089a 0x186001803508d2) (w 0x159c08ec04905bd 0x18400180350462 0xaf442485b28293 0x5dc40b894301ce)) (q (w 0x1ddc3b286cf0d5a 0x59e02485850f62 0xeac0b386210079 0x8240d28391090a) (w 0x124034844d0432 0xb3c0018035092a 0x109419b8b6100c2 0xf6001803508d2)))) (q (q (q (w 0x1b545f988f501e5 0xf428d858d1226 0x11a424a844d0292 0xc01a806105d2) (w 0x1c8429a8826807b 0x159c01e8323060e 0xc01a849500c2 0xd600180350256)) (q (w 0x1e3465a88a10f7d 0x24043e0403d8ed2 0xf42c5876b1102 0x14ac28d891905be) (w 0x209c1e783e707ea 0xc8412a849b05ce 0x1240df8305122e 0x9ec456403d8462))) (q (q (w 0x18612f86211262 0x17b43118a671911 0x4045ee81cd057a 0x1f944d28a9b0caa) (w 0x1242c2888b0c42 0x12b2079c44d0462 0x1e41d9414989f2 0x59e1d887650d5a)) (q (w 0x25243b581010da9 0x79602480690b1a 0x1a40f2812f02cd 0x52408e81678092) (w 0xc1c5f9832304aa 0x159c17480f31226 0x113411882cf00c2 0xc0348035007a))))) (q (q (q (q (w 0x142c3d640f38092 0x183421a411d90ee 0x174c27d83fd0776 0x13740d988b90a46) (w 0x2b4073803905a2 0x16b42d98653006e 0xf640cf8391023a 0x1acc469810100f2)) (q (w 0x1edc3be876b0daa 0x81c0d280490b1a 0x107208ec5590412 0xe441c847f07fa) (w 0xdc05688b90262 0x1ddc3d882070b5a 0x1e9a01bc19f00f2 0x1ab403c88770a16))) (q (q (w 0x39c16880368073 0x5dc1c880390b66 0x1d94367812f0d5a 0x1f3c19b87b10eee) (w 0x12c42b58545023a 0x7ec13c814902ce 0x694489894303ce 0x124034844d0412)) (q (w 0xde233846904aa 0x2f7448389f114f5 0x1f944d28bdb0caa 0xdc33a839916d2) (w 0xf422682190462 0x1240018069006a 0xc241928255126a 0x24c201bc0f30642)))) (q (q (q (w 0x24d401b825f04f6 0xd401e80f3064a 0xe024800300d2 0xc9201ac93d0f1d) (w 0x1a01bc27b115a 0xf3c03c890d04b2 0x237424e84771232 0x24c44888035007a)) (q (w 0x315201cc81d0c42 0x12840e68101119e 0xb9c54d8bdd134a 0xf60248585059e) (w 0x1e453c89791141 0xc1455c8bdb17ba 0xc94190839904aa 0x222c3108049007a))) (q (q (w 0x2b40958a7a815b 0xdc01c84a70caa 0x188410c82310092 0x44201bc003103a) (w 0x245c190852b05be 0x188402489311222 0xe4655874a8073 0x20a447589250842)) (q (w 0xdc034849d0932 0xc1188049103a 0x29e45f98826806f 0x12641f880398aaa) (w 0x124034849d125a 0xe412f40ad84be 0x1ab201cc49d074a 0x22e2073c6b30b1a)))))) (q (q (q (q (q (w 0x7140e58287050a 0x3ce2c282bd0576 0x18bc219813701c9 0x1c8c38680f30bda) (w 0x1b3c0bb87a70802 0x1242c687b10eee 0x13ec237411d8406 0x17b432c862f0a46)) (q (w 0x40420080f30bd6 0x1df436a88810f5a 0x3ce1e7811d0f6e 0x1243b5858d0ec9) (w 0x3cc61b8942823b 0x1274183832304aa 0x132c16782e7104e 0xe44688a790762))) (q (q (w 0x97c003849908ee 0xc01b811d015a 0x163438640038432 0x3e402a40378e26) (w 0x2f72079c11b015b 0x1f9449886550fc2 0x1614167829f16d2 0xa0c00182310092)) (q (w 0x4be13a827b04aa 0x4c63b5858b0ed1 0x1a2097c12f0641 0x20b431a82bb015a) (w 0x161403a823d0bb6 0x12407241778092 0x87c14f82f701cb 0x9cc0738177006e)))) (q (q (q (w 0x47419082cf104e 0x4bc001828304aa 0x5de0248922825f 0x1952097c12f0645) (w 0xbb409741e5894e 0x4c60248130825f 0x281a0f2c04903c9 0x3cc37441e78fba)) (q (w 0x257a079c0491616 0x40429e806907f2 0x140415e857501de 0x176c3268663105a) (w 0x7c602485850bb2 0x90403582f30325 0x7340cf80f303e2 0x16dc5ed89a50942))) (q (q (w 0xba45988ab90e7a 0xc2402485851116 0xc941678305060e 0x22b448840f38006) (w 0x3ce183832501e6 0x7c63e0858b0f7d 0x86618389111956 0x19d45ee87e50ca9)) (q (w 0x12418383050432 0x79e0f3881c8433 0x3ce11880f30431 0x29ec01e838d00d1) (w 0x222c0f38375064a 0xfd40248931137a 0x3cc48b83f5091e 0xc9433a8060807b))))) (q (q (q (q (w 0xf6191803d122e 0x2f72030c3e70791 0x195413a827b0256 0xf41188049094e) (w 0x7340958b6881e7 0x3ce024803d01e6 0x4ac53d8ba91911 0x12f41c08339108a)) (q (w 0x193444584a10a0a 0x8ec2ed863d0bb2 0x86419041e78b0a 0x8140f38bdd05ce) (w 0x124253865501e6 0x95413a827b0462 0x2b32079c003007a 0xbec19c8cbb0012))) (q (q (w 0x28bc1c28137077e 0x162c3e341e78092 0x18440f342058f92 0x8f42ec85df10f2) (w 0x11dc251803500f2 0xb7c295849b01fe 0x246402485851402 0x9fc12a8321040a)) (q (w 0x244448684a70006 0x8c401e827504f6 0x109a097c0f3025e 0x12f401a833907ce) (w 0x176c326863d1752 0x73427684a10bb2 0x1c486812f03e2 0x4c401e82550006)))) (q (q (q (w 0x1f0a01ac0f3040a 0x244a01ec7c90b1a 0xc1c182882712e2 0x25cc2c687a681e7) (w 0x244a01ec03d070a 0x244a097c8271352 0x245c3a18323060e 0x79e01a813184be)) (q (w 0x9cc07988270641 0x66c18b86d481e7 0x47400180f301ce 0x7c60f38255006a) (w 0x39c0cd83170d9d 0xc0f8858d01e6 0x79c12a8035023a 0x7c60ce831681e7))) (q (q (w 0xd408e80030d9e 0x39a102c1e704aa 0x250c12f820507e6 0x244a102c03501e6) (w 0x324413988271566 0x7c436a421984be 0x8142c6821901ce 0x79c12a80f31286)) (q (w 0x3ce01a811d0006 0x1e401ec03d1055 0x169424a8149023b 0xc9412a8c39079e) (w 0xc11885850566 0x79e01a825f014e 0xf6c2f3811d0959 0xc8c1e78255044e))))))) (q (q (q (q (q (q (w 0x79c41383111872 0xd412f80030b0a 0x161412a803c823b 0x1e40c180350006) (w 0x126424d8149079e 0xe01a882704be 0xf601a8307104d 0x97c01c8a5b06bd)) (q (w 0xb7c0b384ac8073 0x118c24a85671306 0x5540db8039089a 0x3940a98867196e) (w 0xf4191801904aa 0x12441382e70006 0x3cc01b825f0462 0xe08e80a7006a))) (q (q (w 0x3cc01b82f30465 0x29c11880030642 0xde01a825f08c6 0x23d401b82ef1315) (w 0x242c12f8463092a 0xc159832503f6 0x16940538231006a 0xd400182b304be)) (q (w 0x4743a380a70462 0x126c28a80368007 0xd412f80030932 0x2fcc01a812e8007) (w 0x324401a800301ce 0xd412f800301ce 0xd630f81c08007 0x12449882eb1269)))) (q (q (q (w 0xe613f80a0806f 0x1a201ec0ad16ed 0x286226846314ce 0x16c2053c4010401) (w 0x1b6463940e780ee 0x2e412f40f38646 0x4762c2800301a6 0x4740ff81f51755)) (q (w 0xc069825f04de 0x245c01b411d8b0a 0xc069825f04de 0x4ba01bc11d0b0a) (w 0x52a08ec26904c6 0xc8c33a890918ae 0x34c024826f064a 0x4be01b85850006))) (q (q (w 0xc069811d0262 0x242208ec12f0b0a 0xdc19283230442 0x4742c2800301a6) (w 0x28541828018825f 0x474097826904c6 0x161400180d3006e 0xde01888a88007)) (q (w 0xd5430c80591545 0x84430c411d94c2 0x1f1a097ca2504a6 0x112c098c3390fea) (w 0x2a8a0a4c00301ba 0x52430c80590262 0x1dbc003812f0386 0xd84001811d0f7e))))) (q (q (q (q (w 0x1ac55288a90fb2 0x4dc40485a7030e 0x354007800b0ede 0xc25881530e22) (w 0x4760eb86f280b3 0x53c0a9871100b2 0x1e742a7876880b3 0x1643df8a6110b2)) (q (w 0x54c0a78711023a 0x1dbc09b80d501b6 0x186c62c40598006 0xc2c440db813a) (w 0x186402c86dc823b 0x93446b8c53013a 0x4c60ce86d2825f 0x169c0e880b50de5))) (q (q (w 0x4bc12387ab1012 0x27c04887110d62 0x1dbc58a88d700d6 0x4be27b80b58006) (w 0xbec1478b73173d 0x4be02c80b5025e 0x526148828f05d5 0x4bc0a484f705f5)) (q (w 0x186202cc059016a 0x25943e640db81b6 0x2a8c1e583e70702 0x1fd434783390c9e) (w 0x25c3b787bf0942 0x14ac5a8412f8006 0x1f320a4c4c10796 0x1dbc1e7873b07ce)))) (q (q (q (w 0x16406d8c0504aa 0x11ba0b3c7d50f8e 0x188c31781d917fa 0x59c1e483811012) (w 0xce41aa879d0802 0x94c0e1812f0292 0x129c06d8097180a 0x1f543d580070f8e)) (q (w 0xc3b780b500b2 0x1f1c30787aa80b3 0x15dc43440b58006 0x1a3c32784ff0e56) (w 0x36e00183850ede 0xd142e8836b0265 0x3041058a430baa 0xc346863d070a))) (q (q (w 0x11dc1e783e8825f 0x1140208a2f016a 0x10041ff879d025e 0x143428780db080e) (w 0x1b427f87cd0a0e 0x1a3c060862f0c9e 0x1eac3b783851012 0x1c3e384a10faa)) (q (w 0x8c43da877b0f7e 0x52600180590f1a 0x2d41df83650ccd 0x1ed43bd80010082) (w 0x1ac2000c7ab070a 0xefc1eb806b04e2 0x17542e8833f0266 0x1f34000820b1486)))))) (q (q (q (q (q (w 0x1ed43bd87370a1a 0x86c40486110462 0x193c5d4838509fe 0x59e00187ab0d1e) (w 0x2f04186830b173d 0x60e00182fd0afe 0x23e40ebc3cf0169 0x1f3428388110a62)) (q (w 0x45c33e80f70afa 0xcfc1df41e78006 0x290c2ea80730ba2 0x15e403880010416) (w 0x11ec4cf86b103ce 0x8c43da877b1782 0xe143ce88090c22 0x25ac5cf82150f56))) (q (q (w 0x75a000c0030962 0x2044550853100d6 0x1c5434587cd0a0e 0x45c33e8b9f0002) (w 0x1f32000c00312d6 0x1ce3ea85090542 0x18c55488ff0ea9 0x11dc5e081790096)) (q (w 0xa8c30c80730d16 0xbec000828d051e 0x1f540b385370306 0x1e34253896b06b6) (w 0xfe408b867d00b2 0x10043ce83ff080e 0xc0a484b10f56 0x18e04c82368003)))) (q (q (q (w 0x1c41e783d91405 0xc3e387ab016a 0x1ac12282030f1a 0x234358809f0ede) (w 0x28444d68bc080e7 0xf3c1ec87cd0faa 0x1eac00080b50e56 0x1ac0398149000e)) (q (w 0x1e34031876f0f8e 0xc04686b1013e 0x1efc20d837c8003 0x129c1ff81690e56) (w 0x218c01e8769000e 0xce400f81450b22 0x20942d383bf1372 0x22cc06283d707a6))) (q (q (w 0x1dec05a868f1012 0x1eac1c287390f6a 0x1ac09880030f8e 0x1e3400087110ede) (w 0x1242f486fe80c7 0x43b788090b4e 0xc03186b10f56 0x2894289876880c7)) (q (w 0x43888c8b0f3a 0x27430c80590492 0x1c42039c063012e 0x1c4423986b10262) (w 0x18c04880730006 0x6035876f0002 0x3a40b8865d03f1 0x1740df814f0616))))) (q (q (q (q (w 0xc041808880c7 0x22663b88aa80e7 0x1f3a05ac0031011 0x1dbc38687c30c56) (w 0xc24641318006 0x5a600188b282cf 0xc200854710d1 0x11ec288868a82e3)) (q (w 0x50c08241838006 0x50e4ba83ba820b 0x75e2318903183d 0x157a0f3c0030ab9) (w 0xc29241f18006 0x806001857a83f3 0x1482102c0030b01 0xc2be420b8006))) (q (q (w 0x87e001857e8433 0x11ca113c0030a4d 0xc42542378006 0x45e00181168477) (w 0x1a32124c0030fe1 0xc42b42598006 0x9ce001868e84bf 0x202a13ac003109d)) (q (w 0xc518428b8006 0xa46001860e851b 0x21a214dc0030fe9 0xc576429d8006) (w 0xa8e001899a8543 0x2152162c0031139 0xc3fb42cd8006 0xb5600185dc85a3)))) (q (q (q (w 0xb2a16ec003105d 0xc0bd42cb8006 0xbbe001838882f7 0x302179c00311c5) (w 0xc03840c18006 0x5b6001816c80e3 0x217217bc0030b55 0xc2b442ff8006)) (q (w 0xc5600189928623 0x4ea18bc0030e29 0xc1c9413b8006 0xcee001839a863b) (w 0xc6219ec0030f25 0xc03243198006 0x31600180c480cb 0x2b12001c0030265))) (q (q (w 0x464005816f0066 0x9bc07941338132 0x5be0dd88ac81e7 0xf64308850b0e49) (w 0x18cc38f85fd016a 0x27c1258ad3002a 0x64c522806b0126 0x24e07980490266)) (q (w 0x2d219fc1170cf9 0xd0e3b7847d06ee 0x21ac0ef8137106e 0x19c41a6c71f0c66) (w 0x24c0a9813302aa 0x4ce43c825e8127 0x1582027c057009d 0x128444c435183b6)))))))) (q (q (q (q (q (q (q (w 0x1e143c3836584e6 0x2d14280436b8ede 0xdbe139864f00e2 0xdba1b8c44d132d) (w 0x80c283836f8ede 0xdde283820306d6 0x4ea1bcc387130d 0x151c02a8497089a)) (q (w 0x1f1a1bdc7c90ede 0x1243b1837b03e6 0xe9c198837712c2 0xa321bec2230a32) (w 0x1e941be879706e2 0xdac11185190ede 0xddc3dc85070406 0x1f1c1bd8b1286e3))) (q (q (w 0x129c3b1865503c2 0x145c10883a70092 0x88c00489610a32 0x4541a8437786e2) (w 0x3a40bc411583b6 0x24c4aa80a281d3 0x14a430482511626 0x145c4b084a70986)) (q (w 0xddc11182130a32 0x13ac0f8417986e2 0x19dc10086830fc6 0x1f1c265854701d2) (w 0x6ac0c588ab1972 0x5e412181d303ba 0x146428b87c9075e 0x84c17c82f112c2)))) (q (q (q (w 0x88c28387a506ee 0x90c0c5417986e2 0x4fc261418b91b6 0x1e344768710827f) (w 0x125c0c9844d05a2 0xc7c16782a9009e 0x1dbc65c80b50c5e 0x130c26584e50a52)) (q (w 0xdc4253865503c2 0xbc402980570012 0x14641d389610422 0x34a027c2230a2e) (w 0x12402740578ede 0x2cfc2a38972809f 0x1c43d541db83e2 0x193c28181db0f1a))) (q (q (w 0xb3c12c82730fc6 0x5e41018507063e 0x4fc29484cb0316 0x145c1b884a70426) (w 0x92c111804f05e2 0x13c10982f5022a 0x13e003822306e2 0x1e94407822504e5)) (q (w 0x1c2208ac3390ede 0x1bb209fc6eb1582 0x12dc250889505e6 0x9cc2e187f3027e) (w 0x32e40748063023a 0xebc4b0876f04d6 0x6b4048806b0672 0x45404f82f105f2))))) (q (q (q (q (w 0xcc44c183610862 0xf2412288ab0996 0xf7c27880070426 0x146419a83a30aae) (w 0xc7a08ac04f0446 0xbc408a84f303fe 0xe8c1e482451156 0x14641ef84f10426)) (q (w 0x25f208ac223009e 0x62437280ef10b2 0x2644093413f9582 0x2e9423e820082f3) (w 0x187c0bc86e50f3e 0x4fc2dd85bd10b6 0x19bc4c881e6827f 0x1b5c381847d0632))) (q (q (w 0x1c09f87131176 0x3bc42c8c68827f 0x62401a85bc82f3 0x4fc407870502f2) (w 0x465c80e900c6 0x12c40b0818b0fbe 0x22ac25384cb022a 0x1c17882f5013e)) (q (w 0x24412281ad05f2 0x260c109833900d6 0xebc27885570792 0x146419a83df0746) (w 0x1dbc111850712c2 0xd61118517009e 0x127a027c4cd14fd 0x1dac23a82c1059e)))) (q (q (q (w 0x11dc23180638ed2 0x174c4c240e9889a 0x1bc26b848108fe 0x22aa08ac1ef062e) (w 0x4543b2826f11e2 0x1d5c38c875f0ec6 0x79c26582cf0ed6 0x11d408b866d0cfa)) (q (w 0x1b7c226876b178e 0x45623187690496 0x4fe0cf89550d41 0xf3c38d82910ec5) (w 0x126c569806b0eba 0x1d720b0caad0326 0x1bf40bcc94f05e6 0x1bf20b0c95502c2))) (q (q (w 0x25540b081791672 0x1b7c47f8055027e 0x3a608a824b01d2 0x1d7208ac69f0d7d) (w 0x4fe05a862314ce 0x3a4034824b089a 0x11f44ff817a82c3 0x584077811b0eba)) (q (w 0x3a4034876b0dbe 0x4a40c440e98496 0x1a844a7851d033a 0x2da45b582690eca) (w 0xc3c05e8219064a 0x79c35f832105fa 0x16b4336867d0b4e 0x11d408b80b5059e)))))) (q (q (q (q (q (w 0x1bf4074844d0a8e 0x2a7c09f40bd8496 0x2f43b4846300d2 0x1dac37e844d0496) (w 0xcdc1d489da817b 0x12c05880668253 0x5cc0ba818f0456 0x24ec46687588097)) (q (w 0x12c09b8a8b0392 0x10d400f80ef01ea 0x1004311862f03b2 0x11742148069016a) (w 0x1c643af83350826 0x1d7435f824b089a 0x12e05e80e90936 0x19e533861f04b1))) (q (q (w 0x2c6077811900d2 0xa340b38a4d0ec1 0x34c12e892b00d2 0x65404c802b005a) (w 0x1d941c186a1079e 0x12c2f3875913de 0x1d7454580b10936 0x113405e80e90496)) (q (w 0x24dc24d804b0252 0x18a015c0e9017a 0xac23b87d71872 0xae074824b089a) (w 0x154433e8a930409 0x11f4124811705a2 0xc8c16782fd0eba 0x92c3ab8719064a)))) (q (q (q (w 0x30fc3b284130ed6 0x12641c18769089a 0xcea025c6df1892 0x12c12a8b6b052a) (w 0x104c3b283cf0ed2 0xe0c61f849b1892 0x1dac12587570e32 0x1a025c6df022a)) (q (w 0x2c649680638056 0x2f619187431571 0x1dac12582c1000d 0xc8c17e804b08ee) (w 0xcea05ec0bd0ed2 0x121c20989af079e 0x1dac12587570e32 0x1d9412a80b10096))) (q (q (w 0x2f45b5829504fe 0x2f45b5812b0ed2 0x1d8a025c6df022a 0x19f4329876b0b26) (w 0x127423b83cf022e 0x2c6031824b0932 0x12c05ec48b0931 0x12c05887648097)) (q (w 0x18c609404b80c6 0x3a603380068163 0x2a34034811b0ede 0x64407780e881eb) (w 0x1a407a876f029a 0x1262074c75d151a 0xf8c5b740f596da 0x3d607a8a97090a))))) (q (q (q (q (w 0x1ac55440e981d2 0x2d4308887e822b 0xf8c3ae83cf0496 0x45424e8499152e) (w 0xce443a406380c6 0x39c1ec83bd00d2 0x120c61b88bd026a 0x1bf405884990d42)) (q (w 0x39e3b2802b00c6 0x4563b289150541 0x1d64094cae90931 0xb3c2668653022a) (w 0x92c08b866d184e 0x2c435041158eca 0x39c3b48bc7022a 0x92c3a286110056))) (q (q (w 0x39e3b587610eca 0x34624b83cf01a1 0x2f601580bd01cd 0x247c08d884701a1) (w 0x1bf402580b10d42 0x169c3ac80bd0056 0x18c12580b50c22 0x2a5c015849880c7)) (q (w 0x3a2058c06307c6 0x2c40158a9905ca 0x18e461c406380c6 0x18e03180068163) (w 0xb3205eca0d06f1 0x1fcc13940d180ea 0x6ec107814a81cf 0x1b9c0cf86c681d3)))) (q (q (q (w 0xc0c53341158d4e 0x107c207413f8802 0x59e1a1863282c3 0x11d20b9c54704e9) (w 0x19c3d687ab05b2 0x77412941758202 0x38c5b141798132 0x18cc1c2871e81c7)) (q (w 0x4dc0a9886b0392 0x147c05a41338266 0x6ee55d886c831f 0x19c20ecc4a71341) (w 0x1240dd81d91266 0x7742f841d9813e 0x1a40dd84a70266 0x64c0ca80490496))) (q (q (w 0x9bc191413383b2 0x76c655837e83b7 0x129c07141db84de 0x2c1404c81bd03a6) (w 0x26f2071c30503b6 0x31c412583d90e76 0x9a42e48a7b17b6 0x76418280e304aa)) (q (w 0x4cc0ed808d0092 0x2c4c1238322811b 0x4cc0468099094e 0xfba046c05703b2) (w 0x9bc1ba409988fa 0x4ce19f88e481c7 0x3420e9c50906c9 0x248435540d184ba))))))) (q (q (q (q (q (q (w 0x107c48e41d98e16 0x10f424e41db8bce 0x1240ed88c1128a 0x786024862c83b7) (w 0xcd41988a9713dd 0x21e080808683ff 0x1c220a1c1430779 0xce425a84cb098e)) (q (w 0x21c0be82d10386 0x4742f786b705b2 0x260409080b50c46 0x2a72090c5590e06) (w 0x1c0bec32b065a 0x80618982590cca 0xb3c0f884cb0171 0x9bc1bf88710cda))) (q (q (w 0x151c0be87410d12 0x1c3be8cab0402 0xc3b640b98ab2 0x9bc3b783cf1832) (w 0x129c547877101c6 0x1dec65582b1064e 0x76c65340038172 0x38e22f80b99366)) (q (w 0x12f2001c0030ee9 0xefa073c1cd01ce 0x18f441284bd16f2 0xca4193825904e6) (w 0xc3b9876f065a 0x132c40d417d84de 0xc9c12c863d096e 0x9cc32784ff0a0e)))) (q (q (q (w 0x1dcc3ba832d0ede 0x5f43b683290006 0x1d0418980e682fb 0xc9c001877302fa) (w 0x25943be4003865a 0x2e2073c2730c9e 0x39c3ba417d88c6 0xc3bb832d0652)) (q (w 0x1243ab40038ede 0x5140c340038006 0x44c41b407d80fa 0x2b240b240e78232) (w 0x516035871f0bea 0x28520b2c45f0ae1 0x255447f41db8442 0x6744cf86b28403))) (q (q (w 0x1ffa110c713080a 0x612111c06901de 0x616001818918ba 0x134c25b836703cd) (w 0x24e0498056844b 0x11c401f83950bf1 0x113c4ae82a308de 0x1dbc001840108a6)) (q (w 0x8ae3b780b4807f 0x1b3a123c76f0239 0x1dbc08b42498c82 0x8ee3b7823a8497) (w 0x167c27d80210481 0x1dbc1cb86010716 0x640f040218006 0x34c010820505fa))))) (q (q (q (q (w 0x4ac1e78b4f0286 0x63c237849d125a 0x114422a81410f9a 0x2645dd8401089a) (w 0x188c317800714ce 0x2d433e85a90c22 0x1e6423e8117023a 0x1ac56980ef0f9e)) (q (w 0x30c0c9819110ce 0x1b3c3d387b10e62 0x663b786ef02a6 0xf3c61b81430f11) (w 0x11443e6849d0932 0x30c0338bbb089a 0x1b3c3d387b10e62 0x1e64554806b01de))) (q (q (w 0x188c3088af30226 0x1c3b78019016a 0x860b487888033 0x23fc5de849b07ba) (w 0x8205ac76f033a 0x1d9401e80b50252 0x1b3c356819d0092 0x2d63b780190e1a)) (q (w 0x5cc3e68c370041 0x1243b2803d0f9e 0x1c3436786ad033a 0x2d43cc84010032) (w 0x863b787a7000e 0x179c09b80eb157d 0x170c24d8a0507ba 0x299c03b86250f12)))) (q (q (q (w 0x8424c844d109a 0x1ab40ce80b50f32 0x1b3c00387a7001e 0x1d9400c870d007a) (w 0x19a010c76f0092 0x64386803d089a 0x1e9c00380490eca 0x1de0108c130ede)) (q (w 0x8403b899f0f31 0x84632828a8043 0x12cc3b780190e1a 0x1c3401e80190042) (w 0x1243b240198032 0xce444640198032 0x1de3b7828a8043 0x1dbc11f40b5807a))) (q (q (w 0x3ae3b7823c81a7 0x62208bc76f0481 0x1dbc0c3411d8ede 0x50e3b782ba8283) (w 0xae20b4c76f0579 0x1dbc15f41738ede 0x6263b78236830f 0x11d211bc0031171)) (q (w 0x1dbc12c423d8ede 0x9063b7825e847f 0x167212cc76f04e5 0xc2cf425f8006) (w 0x9ce001886284d7 0x165213ac0030b21 0x1dbc146428b8006 0xa8e0018a94851b)))))) (q (q (q (q (q (w 0x71a158c0031485 0x1dbc14841c78006 0xae63b786868523 0xa7214dc76f0535) (w 0x1dbc160429d8ede 0xaf63b789c08577 0x1cea15fc76f1125 0xc61e42c18ede)) (q (w 0xc3e0018c208607 0x51a162c76f0589 0x1dbc00241478006 0xc4e3b788b0800b) (w 0xb4218bc76f0e91 0x1dbc40242d18ede 0xb763b782dc8633 0x247a0bdc76f02f5))) (q (q (w 0x1dbc32843278ede 0xbbe3b782ee8653 0x3da179c76f05e5 0x1dbc06040f78ede) (w 0x1c63b780708183 0x286217bc76f05ed 0x1dbc188432b8ede 0xcb63b784108623)) (q (w 0x74209dc76f0275 0xc18e41d18ede 0x1dbc1d6431d8ede 0xc6e3b7831a8663) (w 0x172a155c76f0555 0x1dbc032433b8006 0x3163b780c480cb 0x1ca0c1c76f0305)))) (q (q (q (w 0x1dbc09740738ede 0x1dbc0b840038006 0x4163b78104825f 0x74a037c76f00dd) (w 0x1dbc0c741718ede 0x19e3b78066831f 0x4ca0e9c76f0b89 0x1dbc1b241338ede)) (q (w 0x7663b781d8867f 0x21a0bac76f02e9 0x1dbc03e40878ede 0x5163b7814480fb) (w 0x6420c2c76f0309 0x1245b443518232 0xd9e1f383f086cb 0x6ea1b8cc4b140d))) (q (q (w 0x3c01141bb8092 0x2e452e896c801f 0xb061e782c08047 0x1ac1bac10d0311) (w 0xde6143818686ef 0xac21bdc10d00ed 0xe145d484ff0436 0x29fc3f9825886fb)) (q (w 0x8ac29c897a8707 0xb64080813b0476 0xe1e21587028277 0x16621c4c8030f19) (w 0x1f8c11f438b84ea 0x230c5908250871f 0x268a1c8c04904da 0x2d621c9c7fd08be))))) (q (q (q (q (w 0xe564e98b5f1922 0x175a1cbc6730321 0x17dc2fe86190a0e 0xc7409988c9040a) (w 0x92c319847d0cfa 0x1c17e83090bfe 0x20dc38f839705f6 0x1240c9806b011e)) (q (w 0x1c940d881a10be6 0x11045698231035a 0x95c0b3871e811f 0x4dc5698725106e) (w 0x110404781df029a 0x20ec277408f8cae 0x118c4ad88f504f6 0x20742ad808508c2))) (q (q (w 0x67c377408587ce 0x67c37a41678d5a 0x11f415541a18d66 0x1c0d6c5590576) (w 0x6840b382fd022a 0x8c42ac816b0612 0x68208ac055011e 0xbec17e83090576)) (q (w 0x11dc029823b0506 0x156c003819301de 0x24430815503aa 0x12402582d90462) (w 0xd44052819282cf 0x1114226823c83ab 0x8c4052818d005a 0x540cf81de805b)))) (q (q (q (w 0x68401681950232 0x8c40ea814d1612 0x12402582d915a6 0x59c042855b000e) (w 0x560478055022a 0xb6379819f0d61 0xd9c3a388eb07ed 0x118c24c892d093a)) (q (w 0x540478055005a 0x14c59d800e802b 0x2bc07a8321014a 0x54554814d0612) (w 0x3e049808f0462 0x2fcc0cc87170b6d 0xa9c0078055103e 0x564cf88c317de))) (q (q (w 0xf3c42383190d51 0x1ac45958b6f009a 0x2f6c35682e70552 0xc8412a826904de) (w 0x2ac0ce83090646 0x3c00a805d00aa 0x211c1c7833c805b 0xaa4595804d000e)) (q (w 0xb3c5af8b0b0e1a 0xc8c190826904de 0x17401683090156 0x6ca00ac00f002a) (w 0x151410c402d8606 0x23fc0968954811f 0x1a1409640af88c2 0x1a057c0af0932))))))))) (q (q (q (q (q (q (q (q (w 0x2bc0cc82210556 0x4564cf8055001e 0x12620b3c4610d09 0x2fcc2db418d8402) (w 0x75c607874b09ce 0x4540b3818d08c6 0x1544cf80af0332 0x1a445f64115801e)) (q (w 0x12cc13f83f516de 0x3c4cf818d022a 0x12145068b6e822b 0x3c08a805d152e) (w 0x636144871082cf 0x11c0cac28b0c05 0xc4c26b81cb0696 0x5a406583bd0776))) (q (q (w 0x1a6c35186ad0286 0xb440ce80f902da 0x17bc115861105b2 0x279c3844143848e) (w 0x227c18980d30672 0x1a64386842f0e02 0x132c30885a90286 0x10c4168822b048e)) (q (w 0xf3c0c682d9111e 0x126c2ad844d08c6 0x17407a81670932 0x3c00a8057022a) (w 0x3e024804b00aa 0x5637a82ab0ddd 0xf8208ac09100ad 0x22e004808b06b2)))) (q (q (q (w 0x50e03b89e305b9 0x6e00d801d0535 0x11e02280470181 0x15a0b3c10d030d) (w 0x83c02b418d84ce 0x1d741468760833b 0x26dc02b419f8eb2 0x72e03388888343)) (q (w 0x67c11f81010c3e 0x67e1db89648203 0x3a20eacaa100ad 0x100406d40e984ce) (w 0x225438287130e16 0xbbc3ae40db8e06 0x316c36f41d78ec6 0x45a100c0630eba))) (q (q (w 0x19a0d1c1a50346 0x18c36f4205889a 0x8861278056841f 0x1662127c3c5138d) (w 0x42408e4267861e 0xa261b7836a84d3 0xf2a129c25300ad 0x1a74030428b918e)) (q (w 0xb461f383e50557 0x41443e810b007d 0x18442d3828d0682 0xfe115862f0c46) (w 0x4163df887d0f55 0x14c2040c08104d1 0x2e6c2234035806a 0x42e3fe839308be))))) (q (q (q (q (w 0x1e32134c11b0239 0xf9c2b1428d8926 0x24604888f685bb 0xb9e35380b1127d) (w 0x42408181950691 0x97c1064195821a 0xb541668045042e 0x83608181090302)) (q (w 0xb7210bc87100ad 0x28ea189c37101ea 0x126c12781970786 0x65e1f38085103a) (w 0x1eac45780870d8d 0x1c4c0f286da810f 0x486090871083cb 0x138463b8a6b08b5))) (q (q (w 0x237c02f424f8cea 0xc9202fc7850f1a 0xc66024826f1646 0xc6448b81db0645) (w 0x73406941db84de 0x1a5c375807904ba 0x4ea03cc6e30dde 0x4dc0bd413b88ae)) (q (w 0x1a64057831484bb 0x1c04266831b07b2 0x1c3438487110e16 0x9b402b43158092) (w 0xe34078849884db 0x6c42cb40f188c6 0x27604e80568363 0x2920eec1dd00ad)))) (q (q (q (w 0x93402b40a58462 0x9461288056849b 0x84a137c26f00ad 0x84402b42138462) (w 0x25e04b80568423 0x15a04fc09f00ad 0x90c02b4245848a 0x98e13180568487)) (q (w 0x15a140c2310501 0x235c02b431991aa 0xace11882b28637 0x15a18ec231142d) (w 0x18fc02b433d954a 0xd4656480568697 0x2b621acc2311599 0x20f402b43678462))) (q (q (w 0xdc633d805686df 0x15a1c7cb1500ad 0x2dcc02b43938dba 0xe664378056872f) (w 0x15a138c27100ad 0x316402b437f86fe 0x99613280568737 0x1952055c0ab00ad)) (q (w 0x2cbc02b43a18462 0xd6e1ad80568747 0xc021d2c90f00ad 0x98402b43018462) (w 0xe9e484805684c3 0xb7a0a5c14b00ad 0x3f402b42df8462 0xea64b5805681fb)))))) (q (q (q (q (q (w 0x15a1d5c2310945 0x189c02b43ad8c12 0x5ae118816a875f 0x15a0a4c14900ad) (w 0x16402b40018002 0x8ce118823280b3 0x15a1d9c7eb00ad 0x3a402b43b59342)) (q (w 0x62e0c5805681d3 0x15a0bcc17900ad 0x3cc02b41bb8376 0xe461c8805681e7) (w 0x15a1dcc68100ad 0x8c40f243bb95fa 0x246048805683cb 0x15a0edc1db00ad))) (q (q (w 0x3c02840578e4e 0x8c623e813280a3 0x12ec18884cb0add 0x1124223833907f2) (w 0x91c2f7818701de 0xd7a1dec23f0c7a 0xe3424c835f943e 0x11dc12e438d88c6)) (q (w 0xd541cf80e284bb 0xd562d084de81c7 0xf2419c8a27149d 0x3fa145c8c70516) (w 0x2e1445440ff87ce 0xf0e52783c8877f 0xb1e3c0828d058d 0xd0408285cf09e9)))) (q (q (q (w 0x1aaa1e2c1c1058e 0x173a1e8c70b064e 0xb1c0e084f50682 0x1b1c43e86ca858f) (w 0x188c0e543418d86 0x5c438941cb8456 0x98618d826087a7 0x31c064865b0a85)) (q (w 0x2f1c29e40c78206 0x1c2a064c65b0ed6 0x78c3df431b95b6 0x36452e88f283c7) (w 0x2c49582510066 0x1d840b8876a81b3 0x1e9c2e3878884a3 0x16fc3d343d58f76))) (q (q (w 0x190c0f543d78f02 0xdf20cac30f032a 0x32641b540c5818a 0x3a41d288aa83d7) (w 0xe9c1bf821686d7 0x31210bc26f1636 0x1f043e489730942 0x170c03e82590c9e)) (q (w 0x53c0dc407d848e 0x45413240c582a2 0xf0c3ed83ca84cb 0xe621d2c4a106fb) (w 0xefc019803106de 0x24c04f83af0696 0x21ac1a1871e8063 0x54c0aa813703be))))) (q (q (q (q (w 0x1c241e9870a813f 0x308c52b83c883bf 0xd2e206843b0bce 0x1e8c3d681710f49) (w 0xf4015844686df 0x1ac03b834b01de 0x1aec00a82f3027a 0x124406440f581ea)) (q (w 0x1a41df840100d6 0x8fc332822b0b4e 0x6407a836e8697 0x77c1b7834b0406) (w 0x84410183b30032 0x1a408d81c081eb 0xd2e100876a8383 0x16c19c83570381))) (q (q (w 0x8ac31180f5013a 0xb44122803480b7 0x1aa201ac05b07ce 0xf44193807d00da) (w 0x8ac2d3803d0102 0xcb202dc2590c9e 0xe4402d808180c6 0xdbc0ef803503d6)) (q (w 0x3d610183b30032 0x474179899f0df5 0x169c07a806b12de 0xdbc0ef80350456) (w 0x3d610183b30032 0x4340828bbb0681 0x3d403484010192 0x8fc332822b0c46)))) (q (q (q (w 0xdbc0ef803503d6 0x3cc10183b30032 0x4161b787a681eb 0xf5206cc21101b1) (w 0x20401e83d100b6 0x8ac2d380d904da 0x4140f582590c9e 0x1ee202dc3150406)) (q (w 0x12a417787c7007e 0xc5403e805b00d2 0x1ad400b823f0cca 0x193c10181eb020a) (w 0x171c382403f84b2 0x16e384870b0e02 0xd407a80f3007d 0x52c1c78324806b))) (q (q (w 0x17f42d78836807f 0x9541c985f70c66 0x92c329833d007e 0x186c1cd407d875e) (w 0xebc03e809d0103 0xcbc474811a80fb 0x3bc01f839304da 0x169c19e806b023a)) (q (w 0x46c163403f8456 0xbc0198ac500d2 0x9a2017c00b04a6 0xfc017806b1256) (w 0xd40a4807d062a 0xbe11586230b4e 0xbc019c26f06d5 0x1b6c038402f806a))))))) (q (q (q (q (q (q (w 0x1c2c38987010e0a 0x31a409e820e806b 0x1a40c481410922 0x1d62038c22b0b4e) (w 0x1d8c36f876b13aa 0x1a03ec75d00c6 0x9443b2402f805e 0x77c38640d98ec6)) (q (w 0x47606c80b501eb 0x1aa20e0c2f9005d 0x1d920b8c6ab02e2 0x1da43b1876b00de) (w 0xebc040833c83bf 0x4bc23c80ec8103 0x13344b38183044a 0x22ec3868705112a))) (q (q (w 0x1c1c384870b0e26 0x19f42d387f30282 0x92c11582590cda 0x20403580590762) (w 0x70401781370066 0x1f605a807c81db 0x8ac317802f026e 0x4be076831501da)) (q (w 0x9c409ac03d0269 0x4dc03b814100d6 0xa42128c22b0b4e 0x10406d83e9079e) (w 0x101c283821b0006 0x13fc23b839d07fe 0x16c2e0889508e2 0x1c2c3808705106a)))) (q (q (q (w 0x4bc12887070e12 0x8ac12c862f0c9e 0xbc09b81c101da 0xdec0344003800e) (w 0x10e419c88a8805f 0xc8c0868401048a 0x80c17880f5020a 0x16e079822b0c46)) (q (w 0x960cd80250d65 0x5409482050585 0x144086816d004a 0x96125867d0122) (w 0x1c2445d88850635 0x164040806b004a 0x3cc11f866500b6 0xc1d7804b00a2))) (q (q (w 0x5fc0bd4025800e 0x3c0f581050912 0xb1c0a4405b80a2 0x11dc1e7805b0406) (w 0x72c2268499093a 0x1440798315021a 0x1844001800f0096 0xe012822b0c46)) (q (w 0x1a012c2ef0f81 0x9b411040038006 0x4ac02b8a1480b7 0x17d2076c003033a) (w 0x1ac04e839300e2 0x2761d780810296 0x34097c30715dd 0x36c38041498016))))) (q (q (q (q (w 0x2740a4803f0e12 0xcc1c6812b00ae 0x1c1444a87e6807f 0xfa04ec7090e02) (w 0xfe003800301da 0x80c0ce82170239 0x36e01f81370006 0x1a2074c0e9042d)) (q (w 0x1c1438986d70132 0x1ac06e814112be 0x2c40408157175e 0x18bc2d38137075e) (w 0xc01f80db0456 0x8ac317807c8103 0x9643278081013a 0xc074803f026e))) (q (q (w 0x108c4c6403f800e 0x118c5068111017a 0x23441b9887480fb 0x1f40f9898f0666) (w 0x943dc407d88c6 0x9608281eb10fa 0x3a424c835f0939 0x8417b40818006)) (q (w 0x1134482811b0396 0x3c02880030102 0x2001c007007e 0x6440c980ef058e) (w 0x126412e80018126 0x27c0a986328043 0x3bc5be81910776 0x842268435024e)))) (q (q (q (w 0x6ec01883d70802 0x1fcc115862300d2 0x86001809304b2 0x8ac311800100d1) (w 0xca000c0930062 0xc010800105f2 0x1b439e4001800e 0x2f744de8c7114f6)) (q (w 0x98c19140219912 0x193c0038021060e 0x15c0ed803104b2 0x600080030256) (w 0x5ec0e483850ced 0x8625786a48007 0x2018c47d0575 0x90c4dd40018092))) (q (q (w 0x417883210646 0xc1c5424033894e 0xea45c4803f860a 0x401982fb094e) (w 0xe5a02bc2f50067 0x1b61478013114a 0xbb4036872f0525 0x15c00083b90066)) (q (w 0x75c3ac403381e6 0x4f41a140578ed6 0x1dac3ac875d0dbe 0x5ea036c6fd0ec6) (w 0x206382871308fa 0x17d204ec2f90065 0x3f45318853005e 0x4dc0a78151094e)))))) (q (q (q (q (q (w 0x142423e8328805f 0x1d943b1876b0eba 0xbc00a808106f6 0x402c8a6300d2) (w 0x129c04e8033026e 0x27e1368134805f 0x40a781510361 0x1ac04f8220817b)) (q (w 0xcc09b80770282 0xbc11585a7013a 0xd6c05e86d6813f 0xb8c38980690686) (w 0x27c38587050e02 0x129c017822b0c5e 0xbe01981370002 0xba04fc0a306a1))) (q (q (w 0x11f418b402f81e6 0x2d0c41086ad0d66 0x2040cd80910d4e 0x14409b80bd002a) (w 0x27400080fd00b2 0x2f202cc033005e 0x16a048c0010342 0xc0b686a700d6)) (q (w 0xb8c3a6810d0336 0x12c028800f026e 0x24400a822b0c5e 0xbc02c84a7013a) (w 0x12400380f30066 0xbe0b080e08007 0xe8c50a82f1016d 0xc0ce8001094e)))) (q (q (q (w 0xf3c1b183c88067 0x194c3498227089a 0x64115824b0c46 0x132c12a83b30422) (w 0x90c26483390986 0xc0718069094e 0x1660008033048a 0x15434b85e10d4d)) (q (w 0x82c64c82a104da 0xd403685a70ca6 0x160c12a822b0496 0x164589801908c6) (w 0x90c261899d0996 0x129c10183b30066 0x82a019c0010006 0x1e943d687a70a12))) (q (q (w 0x15c086818f0802 0xce412580350ca6 0x132403482550996 0xed41ad83ad0986) (w 0x129c101800103ba 0x47c01140338066 0xc6404b81b68047 0x322411885b680b3)) (q (w 0x16463889bd0e7a 0xea457782fd0612 0x4ac0008033094e 0x5f400140598006) (w 0x8ec37e405b8002 0xe5c167811b00e2 0x1ac01f82fb0506 0x16c131824d0442))))) (q (q (q (q (w 0x425383a90026 0xba01fc0590066 0xa9c157856d00b6 0xfc14782fb055a) (w 0xbe019800300b2 0xa01fc30915dd 0x59c02b405992be 0x114087814680af)) (q (w 0x1bf401a82e3030e 0x18bc2f780570dee 0x2c4c0e1822b048e 0xa0c06f805900d2) (w 0x4c18682fb0c5a 0x129c1d4803f0186 0xbc019800102b2 0xc1c008809e807f))) (q (q (w 0x4a02cc37f04da 0x129c1d48059060e 0x37c4af40138002 0xc00982fb0c5a) (w 0xbea009c02f0066 0x4c5898a85060e 0x425383a9005e 0x11415840598066)) (q (w 0x30c087803505c6 0xa0c149818700ae 0x70c542821500b2 0x18bc2f780691626) (w 0x1b411582470026 0x401f84a70752 0xa009c02f0066 0x46c0c340359122)))) (q (q (q (w 0xd401fcb130386 0x15b401582470bde 0xbec14182a5053e 0x129c00080030616) (w 0xd601780330026 0xa7c2b68463007d 0xc1417d8283054a 0x129c03682470bde)) (q (w 0xc0178013006a 0x1a2009c0330002 0x214c1a885f506ee 0x40a781510046) (w 0x2984011402f8026 0xd6252834a8047 0x18bc01a80810dad 0x8c034822b0b4e))) (q (q (w 0x4c09b8001005e 0xe1458b82bc8047 0x6ac2fa8633028a 0x53c0a888310fd2) (w 0x882017c1370002 0x169c0a0806b04c6 0x11f42e040358456 0xfe38987050dae)) (q (w 0x318c115862f006a 0x425383a9005e 0xcc0098023026e 0x4dc0568076805f) (w 0x18bc01f84a500d2 0x4dc036822b0b4e 0x4c011802f018a 0x94c2538ae08027)))))))) (q (q (q (q (q (q (w 0x454130402383ba 0x2c402e402f84ca 0x172017c003005e 0x2c4c54280ab17e6) (w 0x3c25383a9005e 0x401980230026 0x4e00380030256 0x42c31680d506e1)) (q (w 0x75450f81fd13ae 0x116c1148c57031a 0x4253818b0c76 0x8c0df82168047) (w 0xe02480030026 0x40ce8179036d 0x4e001815302aa 0x674009830701c9))) (q (q (w 0xc049808d037e 0x1eaa000c0070002 0xbc429640038dfe 0x1e8403a81708027) (w 0x1bc0d687a48047 0x1f245c58c7a805f 0xc2400140338f82 0xbe01780328007)) (q (w 0xbc3e780310f4d 0xc240ef80150006 0x1fcc11585a705fa 0x1ab2001c17704b2) (w 0xc000403183a2 0x61c11c80228007 0x1a41a9820100e2 0x2e3c2db40238236)))) (q (q (q (w 0xce4de873d1912 0xc1c18482fd1922 0x319412486ee806b 0xc2401a870d0eca) (w 0xba413c831e806b 0x5cc40a823a807f 0x1be2022c23f105a 0xd417d803f17e6)) (q (w 0x92c33e822b0b4e 0x252c2318160806b 0x15144c6403f9736 0x76403e846501ee) (w 0x8ac2d380ef0246 0x1d7406886a680af 0x4cc23e87050f46 0x257c08d80fb03b2))) (q (q (w 0xcc02e803f00ae 0xc1c17e824b0cfa 0x8ac2d383090592 0x1e9c01886ee807f) (w 0xc2401f870d0f42 0x20ca018c22b0b4e 0xfe174831f03f6 0xacc167804500c5)) (q (w 0x1744af8022808b 0x8fc332882d0c5e 0x11411585a70592 0x18b414180df007e) (w 0xc01a803105f6 0x502001c0010026 0x622009c189041a 0x68c009402397aa))))) (q (q (q (q (w 0x964421822b0b4e 0xa1416981728027 0x135425581b28063 0x81c2508c7b04be) (w 0x4c06381090412 0x210c0c481a305aa 0xc433282590fe6 0xd611f882d039a)) (q (w 0xb1410e871d0059 0xa1c26a8237067e 0x1e1c02f87830942 0x1ac03f808305a2) (w 0x9643f98031006a 0x73411f8665105a 0x9ac622402d8002 0x31c08481ed0412))) (q (q (w 0x19940c482cd05aa 0x1fcc0e684b9047e 0x2f8c358403584b2 0xd404180750f1a) (w 0x78c3e384b90996 0x146c0e6802d0e72 0xb600082590fe6 0x191c30a82a30811)) (q (w 0x10541b684db0c86 0xadc11e81f10622 0x92c33681c5056a 0x7c201fc1090a8e) (w 0x45c11b82d703da 0x42401f803101a6 0x6242488141018e 0x92c336822b0b4e)))) (q (q (q (w 0x199441682591086 0x1ee43d78729047e 0xfac155403f8a8e 0x1d43c286a907ca) (w 0x1f0401f806b0106 0x146c000802d0f7e 0x143c021838a805b 0xb5419f80c10036)) (q (w 0xb3404a87008037 0x6c11b801d068a 0x14fc01884cb050e 0x73463d84d51196) (w 0x1c443858713112a 0x1bdc38387091176 0x20b412c87f3005a 0x76000823f0cca))) (q (q (w 0xaec10c839d0199 0xb6067833b0532 0xb40e7801f0535 0x169c0c48141008e) (w 0x199429f867d0456 0x9643f98225047e 0x2dc2016c24b0cda 0x1d8c016806b05a2)) (q (w 0x1dac32d8769178e 0x1d7c3b086fd0192 0x8fc332801d0e32 0xef2018c0030002) (w 0xb3c086806908be 0x20b40e68173030e 0x2f9201fc001047e 0x30a41b4834903de)))))) (q (q (q (q (w 0x10e0e688cb0972 0x11245cd83391451 0x434034845f088e 0x11600081cd01de) (w 0x63c265816500d1 0x15e12c87f30976 0x1d43c2827d0d51 0x128401a40598106)) (q (w 0x96442181a30026 0x1aac30b80568027 0x181402184a10a76 0xb3c181826b0c8e) (w 0xfc0b481a7050e 0x146c1458335008a 0x20b412c87f30ab2 0x1fc03581cd047e))) (q (q (w 0x403a807b0106 0x7a411b801a806b 0x5a40c380cb052e 0xa6c1b4819500ee) (w 0x1e0c38e84a118f6 0x1ec01a87870f1e 0x734009807f0106 0x9643f985590a36)) (q (w 0x4e000823f105a 0x2c01d401b8046 0x32e41178aef0176 0x9dc1e18531045a) (w 0x1e143548bdd07d6 0x1ac041807500b2 0x2e00080130036 0xb540f6820706a9)))) (q (q (q (w 0x2d741d24013859a 0x1c2c00082590fe6 0x14d200dc06b0e12 0xedc27f850716ba) (w 0x6c447870113fa 0x132c1b486070026 0x1c4c44a8c7b1196 0x1bdc38387090e16)) (q (w 0x1fcc32786650016 0x146c0008259047e 0x2e00180310ab2 0x15cc28382fd011d) (w 0xd941748963063e 0x87c236875c8047 0x153429f829d0532 0x19f43af8215038e))) (q (q (w 0xd611f86650496 0x146c54d8c4f0045 0x9ac4d840238ed6 0x34c00f836903da) (w 0x8a01dc29b0706 0x31c023803b006a 0x156428d81890282 0x169c015876b0e32)) (w 0x210c125867d0456 0x1d8411f866504b2 0x11c7630cb6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,72544035498905755708506227),(2,1080990362527006776),(3,114),(5,569507430837606912027722702880),(6,98967590600839),(7,1761313),(8,98967590600843),(9,1338197176192772320601281808523540557876969486),(10,1117024659453141020),(12,16107331696),(13,72846267066387306171842575),(14,614091105752502413665453400096),(16,111834788863263251410337808),(17,338961285112032603620281289133149768638478),(18,6937178365188563471883246122557462),(19,16174522513),(21,119309226369078),(22,766338323979549662432692617156279226226894935412407787534),(23,59487983418456261569580443778568085551),(24,614087779435602035162468999200),(25,114854594465967812390035516),(27,932328145524179079),(28,1974417),(30,3691241495),(33,32887779117115569125032147616458826894986201784326),(36,183),(37,12214255649),(38,66498447197157976588845200),(39,108203325485551235583762470),(40,704545),(42,1761304),(46,86871888756769),(48,132505044336782),(50,515045622238861879591110434838),(51,517963990832963606),(52,14362787926),(57,355810211233259546),(59,17594266632214),(60,6125881981042496839604277747245084),(66,16174997711),(67,767597786244073855968726147119),(68,16175136944),(69,1040445323108008071),(76,104576695600647841765367834),(80,103372345032980684209872918),(82,7600707155339020124207),(83,284753715308100461477128036381),(84,8486430102296889712670),(87,118208104374302),(88,16711803037),(89,932356183070220359),(90,30238717501466),(91,136901815607472),(92,127008090284239),(95,11142342353119804121105),(99,111834124636345461234655251),(100,111834788935341736169455670),(105,1360113478899384334),(108,8855473083358156079146),(113,1121523315238363278),(115,968361341193633916),(117,1360113478899417102),(120,1121528263040680080),(122,8855473070164016447518),(127,1117025213102022856),(128,69520835506117905887191065),(131,136128068501605072126751663333406916403206),(141,117659959279639),(144,1117010365935706142),(147,12618090910408166268998),(148,14497210525),(149,2039989),(150,121509457936414),(151,6715425585882369048722),(152,8855148787351144816719),(156,101165674143774),(157,544998782669348889),(159,34760011924706101771321366),(160,1288047087694594062),(161,65289926773522866186215450),(175,136905372188702),(180,1396146674501730326),(181,1117024661600862255),(182,247715023680618510),(183,132503567728809),(186,9150103022901435752473),(187,16644538548),(189,517964540790104090),(193,563013732679770189),(194,1002817873374779577945752330262),(195,1396146124410372118),(196,17594266599438),(199,47834259308566),(203,16175120591),(207,896306371543924375888534757391),(212,199018853261347),(215,1080951332146298992),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(222,16711999657),(227,255045873156951779398740230154),(228,12765664862997775466522),(229,8486430078657456955414),(233,10551893420373029634070),(239,9150666024533782659126),(240,846775697401921687),(241,1117019159479083107),(242,9187518967090013134878),(243,1693419988130267224),(248,1693419988130267192),(252,1657386792527724592),(255,16174915741),(256,104578798574521435067695135),(261,1657386792527921200),(263,12214255644),(265,94569476735023),(268,1711436585663037500),(273,8523328107241766830103),(277,428),(280,4612194984015260254237),(281,7896134292492436766767),(283,264949393471234821048244518918),(286,563016481593032760),(287,420),(288,416),(291,432),(293,413),(295,16712081639),(299,113810125062289),(300,424),(301,13577348635934796931113),(307,2028377149487147582856308617043978),(309,1841990940500246534),(313,1747451636638908488),(314,1751918947952836614),(320,8855234387083904811055),(324,8486430078658799296554),(326,1117005963258945614),(333,517972787932479526),(345,1080965076914143279),(348,563012083009781840),(351,4612194984014454849553),(352,941321049181347888),(353,86871083008033),(354,26391433527334),(357,927828390831603742),(358,463901001410535438),(362,463901001343385614),(365,203417369329699),(366,136355616833743),(367,1044962119559594031),(368,86867257516055),(370,16711803081),(371,9187410873001099665439),(375,37783175096029308653264927),(383,13577884589029197217822),(384,8486466158037648629807),(391,14351814606019314769930),(393,16174932125),(398,8560329705972183662639),(404,563016481593196636),(405,309517351944682983435171766286),(408,10551749296938616569873),(422,7600774715931037352070),(423,1080982671650783376),(428,8523413684433464639535),(435,69823804979453883109654575),(442,391843406298734606),(444,11437499269896189689875),(446,108207753123015370616922210),(451,103371644043208281389514774),(452,1117005962520502327),(454,136905305669847),(458,1121483179171127326),(463,113813212414094),(464,9187564043226314096687),(466,886437913583741916094632124519),(469,69823804979453883109933103),(482,846825948758482372523899674646),(503,12765664863547799822362),(505,16711393425),(535,8855148803289835233310),(556,100949475383917387656323089),(568,1558295504352788506),(584,10551929453568162258958),(594,10551929453568162258970),(595,227),(596,24832032869),(618,13208413748962376736809),(630,11142297321521979711530),(662,12617941163),(689,136353804845263),(713,114861530230040104836759632),(716,14315123789751604543522),(721,9187577558973267247304),(722,16711876777),(723,3514655),(724,3547439),(737,3547423),(759,3547447),(766,1080944184179867760),(767,702641815480746012),(771,13651153627726985224245),(776,3514703),(784,1974445),(785,3514711),(791,3514715),(793,80273610948714),(798,3449191),(805,1769565),(806,3416427),(807,3481963),(813,1035927977571672118),(818,3449203),(826,16712081577),(919,12617949363),(923,109412398870107956041179215),(927,815238954265763984),(929,16711549097),(934,104579979530957366427017294),(968,136355549880488),(976,8855148803294063091727),(1004,113812943519882),(1017,3481959),(1021,9150666051479267770566),(1027,113643639274792352479641625),(1036,12618689956783269544024),(1038,16175005903),(1041,9187559539076595622088),(1046,3449143),(1055,711647911263723535),(1056,136353267228750),(1057,3481903),(1072,13892837515),(1075,1646748),(1081,761945),(1094,13893214406),(1095,927828394320977935),(1098,711631969956159518),(1109,132506721845420),(1114,8782877617357913024862267493269518),(1115,1540340479806816278),(1117,1116979576859156510),(1119,97867944665235),(1122,711635265403674654),(1126,113810125013127),(1138,14020088508102268911676),(1139,16712081615),(1144,16174743725),(1147,13892722830),(1150,13691871387),(1154,16711885004),(1162,1507377),(1163,1482928),(1171,87421510361227),(1174,1769677),(1175,16644751565),(1187,119310837670039),(1190,6715263390866586460175),(1192,1441949),(1195,927784407883046935),(1202,13356005721448725102666),(1203,114852565094406983399596124),(1231,14429692049),(1273,1441853),(1295,16711819465),(1307,1044962122311327951),(1308,113810125045905),(1321,113812741644303),(1329,9150666051479267893455),(1338,16443441308),(1341,927840490828922958),(1342,1121523865128206516),(1355,14832697501),(1367,14765645969),(1373,117659959222411),(1379,98416425255046),(1381,968361341193633882),(1387,1040455773166624934),(1392,127008760782983),(1411,131957033476281),(1436,14429708423),(1441,79172958330896),(1444,14497251484),(1453,1085466478122352670),(1464,7600878300365559554063),(1501,103367622207080622914215958),(1507,9150404784419448447030),(1517,810742502202146832),(1518,1035926881885814886),(1519,136346555850807),(1520,9150620988537844391975),(1529,1417361),(1543,14497210513),(1564,16711811229),(1572,16711909521),(1597,108203104088588605979025455),(1604,98967590600794),(1608,16711491729),(1612,131955220652110),(1621,16175128745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2dc44a683eb0749 0x1d8c011803580d6 0x1d8437e82590fe6 0xc00080310016) (w 0xb3c48a82cc8017 0x9fc13d8bda8047 0x8c03a88f1064a 0x4340e68169059e)) (q (w 0x8fc41680510096 0xb3c40340238002 0xc9436587bf0063 0x1f045ee827b0cea) (w 0x92c33680230c42 0x8e00580510006 0x31ec2658b5b0111 0x1c2412c87f30e16))) (q (q (w 0x4005804b0046 0x95448b40038006 0xf40c3400b89da 0x2c10182fb0506) (w 0x8fc41682591086 0xa22005c1cd060a 0x210c05f86a9155e 0x259c23b850904b2)) (q (w 0x19f43dd87c10f72 0x6143d140238496 0x8240d98599061e 0x142412d8023040e) (w 0x1eec3dc87c10f7e 0xa5400587290f5e 0x92c329822b0b4e 0x4ac388400b8256)))) (q (q (q (w 0x1c3438581cd009e 0x9643f9800b0e12 0x14fc2b68bc68017 0xbec14182a5053e) (w 0xc143b580d90406 0x196c015823f0cca 0x2e00180010016 0x3aa011c1cd0589)) (q (w 0xde201dc2591086 0xc1405b403f8206 0x8240e28266808b 0xec0698189040e) (w 0x112023c2591086 0x1d4354804f84fe 0x1ca414a8001008e 0x95402240478f5e))) (q (q (w 0xc00e8047008b 0x11e3dc87090016 0x10c250804f0d55 0x1d413586050c92) (w 0x146c01f807f0106 0x1040d28559039a 0x6c027888e807f 0xc01182cd007e)) (q (w 0x8fc41682590fe6 0x2c00e8001008e 0x2c001801d008a 0x81c06381c68037) (w 0xec06981890412 0x8fc33282591086 0x9643f98034803b 0xb2011c7630dfa))))) (q (q (q (q (w 0x1143b480c9178e 0xa543b58023003a 0x1d7c38c823f0cca 0x1d8c32d86fd0ec2) (w 0xc000800b0036 0x65c17083c48017 0x188c028800f0256 0x2c02580030456)) (q (w 0xc1439782fa8037 0x4341808024803b 0x6fc00e820301ea 0x12c028800f0006) (w 0x6c11586230016 0x2fcc53d40038002 0x4dc05a400b9922 0xa1c11b40238006))) (q (q (w 0x151c26a853f004b 0x199430382d50026 0x73414d8369047e 0x4e12c87f318f6) (w 0x22ac0b482cf11e1 0xb340098255003e 0x73414d823f105a 0x9643f98c7b0996)) (q (w 0xe7c47e401f8a36 0x1bdc00f806b079a 0xce438988950e0e 0x7e0e6870b0536) (w 0x46c1a38025030d 0x2bc0e6829b00d2 0x91c0018137116a 0x1c1c07a81cd105a)))) (q (q (q (w 0x199438988950c0e 0x31ec38684d1047e 0x1c2412c87f30e16 0xf1a012c0010046) (w 0x9403582350582 0x1c3407a89650702 0x9643278003003e 0xa6c19c8713112a)) (q (w 0x8c38481cd0e16 0x2bc41f401f8002 0x1c1c37b851b0026 0x40e6829b068a) (w 0x1c340cf80248027 0x1c0405480690026 0x225412c864f003e 0x734385829b0e26))) (q (q (w 0x4e00080230e12 0x7e41c080b30979 0x14244b28239046a 0x92c329876501b2) (w 0x904326823f0c7a 0x1ac3b187610cb6 0xfac1be401f8ed6 0x1a843ac806b003e)) (q (w 0x1d8419880730282 0x18f4009865b0dfa 0x4dc123823f0b86 0x298a009c0010006) (w 0x1294111401f81c6 0x8e12385c300ee 0x400f8ae106cd 0x961ba8068803f)))))) (q (q (q (q (q (w 0xb609c80310d6d 0x1b0a018c13b0d6d 0x1a201ac0690276 0x8ac2d3849100aa) (w 0x2a01dc18901f2 0x223c041800b8256 0x1b8a01fc0010076 0x44478163133e)) (q (w 0x1044ab80768083 0x92c33e88410432 0x1e3c3c68c990652 0x401f803b0106) (w 0xec041878d006a 0x62201dc001007e 0x11f40a1403d807a 0x79c3c0844d027a))) (q (q (w 0x92c336831d0996 0x1e3465586e3006a 0x20c013878f1082 0xec1d0803d111e) (w 0x9e00084a70026 0x1c1422c80af0d31 0xafa01ac70b0002 0xee3868699085e)) (q (w 0x1c3411586110069 0x11dc62440358e02 0xec38284010596 0x438587130e02) (w 0x1c0a01ec0350e06 0xf43888035005a 0x4125866d0076 0x9c38087130e16)))) (q (q (q (w 0x132c46281f0805b 0x22ec3888cab063a 0x129c009802d0742 0x9c000824b0cda) (w 0x100445b8358804f 0x1acc25387ad0116 0x434248806b00ea 0x188c253801f00d2)) (q (w 0xb6000822b0b4e 0x96253801f0049 0x82c1e7823500c9 0x92c32985090572) (w 0xee47b86aa806b 0xd401ec8f70f41 0x1ac0de831d0996 0x9d423c8272807f))) (q (q (w 0xa1c4b384d70306 0x843588b430d4e 0x142425581a911ee 0x19f403f807b006a) (w 0x193411f86650496 0x1d401d803f0482 0x7c03580230302 0x9c0168025094e)) (q (w 0x1ac01e80010026 0x4c0138001004a 0x1f545dd86d4803f 0x7d41d540218f5a) (w 0x1a9a011cad7146e 0x23dc34b8381014e 0xdd4035807500c2 0x129c01180690626))))) (q (q (q (q (w 0x4c0138001003e 0x960188710803f 0x132c557842f05fd 0x6f4172831d025a) (w 0x129c0118121094e 0x92c3298013004e 0x92016c001003e 0x8c381802d0742)) (q (w 0x4013801f094e 0xcac107401f8026 0x1d8c3ac876b0eba 0x7c37e800116e2) (w 0x8ac31782008047 0x2e4034876b0dfa 0x7c01580130046 0x6600c85fc8027))) (q (q (w 0x1bd2009c0490025 0x1b9a00fc7ad027a 0x1e92011c6ed05de 0x4f40ad815d11ca) (w 0x4c40e9801f0046 0x18bc2d3800f0e9a 0x144125867d0456 0xfdc050892c803f)) (q (w 0x30e41f98a1f0586 0x188c025810d003e 0x400980510456 0x7dc3c882de8047) (w 0x7c18489510642 0x144025810d0046 0xb7a00fc0010026 0xaa40268a9709c6)))) (q (q (q (w 0x7fc190827b05d6 0xe402e830912a2 0x4c0008621049e 0x2c146401f803e) (w 0x72c0b6888f0106 0x4c028804b021a 0x7c00181370002 0x294c238400b8092)) (q (w 0x7e115862f02da 0x1fec0048ae10fb1 0x2fcc644400986b2 0x172011c12b05ce) (w 0x2c401180a1181e 0x12c086800b037a 0x9600980510092 0x4f40c78339003d))) (q (q (w 0x4340cc86c70802 0x7e02880490096 0x84167823d1031 0xc240948321089a) (w 0x188c012801f002a 0x434005800f0456 0x4c02880490096 0xb9c6488022803f)) (q (w 0xfbc050864a8047 0x124025810d0046 0x21c028402380a2 0xfba012c0490096) (w 0x8c012806710e6 0x12c001810d026e 0x188c31785ef0092 0x400f822b048e))))))) (q (q (q (q (q (w 0xe005801300a2 0x7e007824f05b9 0x4fc00f81370035 0x43422684770586) (w 0xf9c40e80390936 0x2c00180490096 0x3122001c01300a2 0xc02e8867025a)) (q (w 0x7941c3400b8026 0x10bc1e781f90162 0x194c00583951872 0x46c115824b0c46) (w 0x3c024815f0e1a 0x2e00080130006 0x124025803100a1 0xc00587110026))) (q (q (w 0x78418380108007 0x4ba005c1910256 0x29f2007c049037e 0x1d0c2d282e903f6) (w 0x64c09580530016 0x1cfc29688be8017 0xfd441140138612 0x113424e8b490932)) (q (w 0xd741ac83c50396 0x1a4115862310ce 0x1b1c09d87aa8037 0x8c42ff401f8eba) (w 0x44c56580e70c66 0xc2401c801b0032 0x2b1c10982fb05fa 0x451c892717e6)))) (q (q (q (w 0x64c01480ef0092 0x6e25380030322 0x17bc0b4800517c1 0x1cdc3e64005848e) (w 0xe243ea87ab03c6 0xd6400282d917be 0x77c1a7844d128e 0x90432684a701de)) (q (w 0x5bc19240058092 0xc24433800504f6 0x740bb801105fa 0x2940058053001e) (w 0x64408980550052 0xbac15940058326 0x2140da81b9071a 0x44c002886106ce))) (q (q (w 0x64c01480490002 0x6c25380030322 0xf042b3849c800b 0x6f41ac831d0566) (w 0x29d42d1400b8092 0x2c1b0888d120a 0x129c47388670002 0x11f42c987c68017)) (q (w 0x18f40ef8021005e 0xbf431186530cfa 0x8ac125823f003e 0x640b580150012) (w 0x158c1e783e70782 0x8cc06b80130016 0x1403481251576 0x12400084a70036))))) (q (q (q (q (w 0x6440c9802901de 0x5541a640058006 0x26436a400982a6 0xac08080790d8e) (w 0x3c41a78069089a 0x8ac31788670092 0x32005c2470b52 0x32007c6750c42)) (q (w 0x360958bf31922 0x6f41598b0705bd 0x4dc000834f0016 0x24006814d10ce) (w 0x3c00180050092 0xc002812b0012 0x3604c80208017 0x19c09381070d85))) (q (q (w 0x1264226802b02ea 0x7240bd82db08ee 0x1994254801f0802 0x8ac11f86230c5e) (w 0xcdc209804900d2 0x5344338137125e 0x1400480170016 0x140048b390006)) (q (w 0xa044f940098006 0x6dc0da81af0066 0x19f40a9814d02aa 0xc00280010496) (w 0x26c01b88cc8017 0x2412b81550016 0xc002812b029a 0x3fa007c00911ce)))) (q (q (w 0x219c0078009010a 0x460018005029a 0x464034800d003d 0x2334311862f01de) (w 0x5ac182800b0456 0x12412b8011002a 0x53409b8001001e 0x1c0048003000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h29 h55 h59 h61 h76 h80 h93 h95 h96 h97 h112 h114 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1012 82),Z2076,Z3641⟩,⟨Z318,Z1231,Z2349,Z3875⟩,⟨Z522,Z1520,(R (R Z2722 u55 55) u61 61),Z3969⟩,⟨Z735,Z1852,(R Z3201 u61 61),(R Z4104 u109 109)⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1107 82),(R u98 Z2148 98),Z3721⟩,⟨Z347,(R u82 Z1319 82),Z2499,Z3901⟩,⟨(R Z560 u76 76),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2881 u55 55),Z3995⟩,⟨Z830,(R u98 Z1936 98),Z3328,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1155 u55 55),Z2211,Z3791⟩,⟨(R Z405 u80 80),Z1369,(R (R Z2641 u119 119) u123 123),(R Z3926 u76 76)⟩,⟨Z627,Z1763,(R (R Z2935 u59 59) u61 61),Z4020⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1991,Z3465,(R Z4157 u126 126)⟩⟩,⟨⟨Z275,Z1201,(R u112 Z2254 112),Z3833⟩,⟨Z455,Z1424,Z2678,Z3947⟩,⟨Z679,(R Z1796 u97 97),(R Z3094 u59 59),Z4044⟩,⟨Z964,Z2041,Z3543,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1039,Z2086,Z3680⟩,⟨Z331,(R Z1256 u29 29),(R u63 Z2394 63),Z3881⟩,⟨Z529,(R u96 (R u93 Z1529 93) 96),Z2755,Z3975⟩,⟨Z749,Z1872,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4110⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1115 82),(R u98 Z2158 98),Z3735⟩,⟨Z374,(R u82 Z1328 82),(R u34 (R u18 Z2551 18) 34),Z3912⟩,⟨Z571,(R u34 (R u1 Z1666 1) 34),Z2898,Z4005⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),Z3339,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R u1 Z213 1),Z1167,(R (R Z2221 u111 111) u123 123),Z3800⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z3932 u76 76)⟩,⟨Z645,Z1768,Z2968,Z4026⟩,⟨Z926,(R (R Z2008 u111 111) u119 119),Z3493,(R (R Z4161 u117 117) u126 126)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1213 96),(R u112 Z2266 112),Z3842⟩,⟨Z491,(R u96 Z1438 96),Z2690,Z3953⟩,⟨Z705,(R u34 Z1802 34),(R (R Z3118 u123 123) u128 128),Z4048⟩,⟨(R u18 Z972 18),(R u112 Z2046 112),Z3575,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u93 Z1063 93),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3686⟩,⟨Z336,(R u93 Z1273 93),(R u63 Z2401 63),Z3885⟩,⟨Z550,(R u96 Z1540 96),Z2767,Z3979⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1905,Z3317,(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1129,Z2170,Z3741⟩,⟨Z383,Z1341,Z2594,Z3916⟩,⟨Z579,(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z3399,Z4145⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1180 u95 95) u119 119),Z2227,Z3823⟩,⟨(R u65 Z434 65),Z1397,Z2654,(R (R Z3937 u76 76) u121 121)⟩,⟨(R u93 Z652 93),Z1779,Z2978,(R Z4031 u121 121)⟩,⟨Z941,Z2014,Z3517,(R Z4165 u121 121)⟩⟩,⟨⟨Z306,Z1218,(R Z2299 u61 61),Z3860⟩,⟨Z513,(R u125 (R u93 Z1482 93) 125),(R Z2696 u114 114),(R Z3958 u121 121)⟩,⟨(R Z718 u80 80),(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),(R Z4083 u109 109)⟩,⟨(R u82 Z997 82),(R u112 Z2054 112),Z3604,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1081 18),(R u34 Z2125 34),Z3707⟩,⟨Z343,(R u18 Z1293 18),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3897⟩,⟨Z556,(R (R Z1574 u29 29) u32 32),(R (R (R Z2804 u114 114) u117 117) u126 126),Z3983⟩,⟨Z778,(R u34 Z1916 34),Z3323,Z4120⟩⟩,⟨⟨Z159,Z1141,(R Z2196 u59 59),Z3784⟩,⟨(R Z401 u80 80),(R Z1363 u59 59),(R (R Z2616 u55 55) u59 59),(R Z3920 u76 76)⟩,⟨Z619,Z1746,Z2922,Z4013⟩,⟨(R u82 Z903 82),(R Z1979 u55 55),Z3458,(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1186,Z2239,Z3829⟩,⟨(R u65 Z447 65),Z1404,Z2665,Z3941⟩,⟨Z671,Z1791,Z3071,Z4038⟩,⟨Z960,Z2021,Z3538,Z960⟩⟩,⟨⟨Z310,(R u96 Z1225 96),Z2335,Z3866⟩,⟨Z518,(R u125 (R u93 Z1493 93) 125),Z2707,Z3962⟩,⟨Z722,(R u98 Z1837 98),Z3197,(R Z4097 u121 121)⟩,⟨(R u82 Z1008 82),Z2064,Z3632,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1023,Z2077,Z3644⟩,⟨Z320,Z1235,(R u112 Z2368 112),Z3876⟩,⟨Z524,(R (R Z1521 u29 29) u32 32),(R (R Z2724 u55 55) u61 61),Z3970⟩,⟨Z738,Z1854,(R u63 Z3235 63),Z4106⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1109 82),(R u98 Z2151 98),Z3722⟩,⟨Z348,(R u82 Z1322 82),Z2511,Z3906⟩,⟨(R Z561 u76 76),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z2882 u55 55),Z3996⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3333,(R Z4127 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),Z1156,(R (R Z2217 u111 111) u123 123),Z3793⟩,⟨Z406,Z1375,(R (R Z2642 u119 119) u123 123),(R Z3928 u76 76)⟩,⟨Z631,Z1764,(R (R Z2938 u59 59) u61 61),Z4022⟩,⟨Z917,Z1997,Z3467,(R Z4158 u117 117)⟩⟩,⟨⟨Z282,(R u96 Z1210 96),(R u112 Z2255 112),Z3835⟩,⟨Z460,(R u96 Z1425 96),Z2679,Z3949⟩,⟨Z681,Z1799,(R Z3096 u59 59),(R Z4045 u117 117)⟩,⟨Z966,(R u112 Z2042 112),Z3559,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1044 u29 29),Z2088,Z3682⟩,⟨Z333,(R Z1260 u29 29),(R u63 Z2396 63),Z3882⟩,⟨Z530,(R u93 Z1532 93),Z2756,(R Z3976 u117 117)⟩,⟨Z750,Z1875,(R u63 Z3265 63),(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1119 82),(R u98 Z2160 98),Z3737⟩,⟨Z377,(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),(R Z3913 u117 117)⟩,⟨Z572,(R u34 (R u1 Z1668 1) 34),Z2904,Z4006⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),Z3341,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1176 u95 95),(R (R Z2222 u111 111) u123 123),Z3801⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2647,(R Z3934 u76 76)⟩,⟨Z646,Z1770,Z2969,Z4028⟩,⟨Z934,(R (R Z2009 u111 111) u119 119),Z3495,(R Z4162 u121 121)⟩⟩,⟨⟨Z300,Z1215,(R Z2273 u76 76),Z3854⟩,⟨Z492,(R Z1444 u76 76),Z2691,Z3955⟩,⟨Z706,(R u34 Z1811 34),(R (R Z3119 u123 123) u128 128),(R Z4049 u126 126)⟩,⟨(R u18 Z974 18),Z2047,Z3577,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1072 u117 117),Z2117,Z3688⟩,⟨Z340,(R Z1285 u121 121),(R u63 Z2402 63),Z3886⟩,⟨Z551,(R u63 Z1571 63),Z2768,(R Z3980 u126 126)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1906 34),Z3318,Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1130,(R Z2191 u59 59),Z3756⟩,⟨Z389,Z1342,Z2597,(R Z3917 u126 126)⟩,⟨Z588,(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨(R u18 (R Z900 u2 2) 18),Z1962,Z3432,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1181 u95 95) u119 119),Z2231,Z3826⟩,⟨(R u65 Z437 65),Z1398,Z2655,(R Z3938 u76 76)⟩,⟨(R u93 Z656 93),Z1780,Z2989,Z4032⟩,⟨Z950,Z2015,Z3519,(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨Z307,(R u96 Z1222 96),(R Z2300 u61 61),Z3861⟩,⟨Z515,(R u125 (R u93 Z1483 93) 125),(R Z2697 u114 114),Z3959⟩,⟨(R Z719 u80 80),(R u98 Z1828 98),(R Z3123 u128 128),Z4091⟩,⟨(R u82 Z998 82),(R u112 Z2055 112),Z3611,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1083 18),(R u34 Z2134 34),Z3716⟩,⟨Z344,(R u18 Z1297 18),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3898⟩,⟨Z557,(R u96 Z1643 96),Z2859,Z3984⟩,⟨Z779,(R u34 Z1917 34),Z3324,(R Z4121 u121 121)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1151 u55 55),Z2198,Z3786⟩,⟨Z402,(R Z1364 u59 59),(R (R Z2619 u55 55) u59 59),(R Z3921 u76 76)⟩,⟨Z620,Z1751,Z2932,Z4014⟩,⟨(R u82 Z906 82),(R Z1982 u55 55),Z3462,Z4154⟩⟩,⟨⟨(R u65 Z239 65),Z1189,Z2243,Z3830⟩,⟨(R u65 Z449 65),Z1410,Z2670,Z3942⟩,⟨Z674,Z1792,Z3086,Z4039⟩,⟨Z961,Z2027,Z3539,Z961⟩⟩,⟨⟨Z314,(R u96 Z1226 96),Z2337,Z3868⟩,⟨Z519,(R (R u93 Z1494 93) u95 95),Z2710,Z3963⟩,⟨(R Z723 u80 80),(R u98 Z1839 98),(R Z3198 u61 61),Z4099⟩,⟨(R u82 Z1009 82),Z2065,Z3633,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1026,Z2080,Z3651⟩,⟨Z328,Z1239,(R u112 Z2370 112),Z3877⟩,⟨Z525,(R u96 (R u93 Z1527 93) 96),(R (R Z2726 u55 55) u61 61),(R Z3971 u109 109)⟩,⟨Z747,Z1866,(R u63 Z3236 63),Z4108⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1113 82),(R u98 Z2154 98),Z3724⟩,⟨Z349,(R u82 Z1323 82),Z2512,Z3907⟩,⟨(R Z562 u76 76),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z2883 u55 55),(R Z3998 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z3335,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1158,(R Z2218 u111 111),Z3794⟩,⟨(R u1 Z414 1),Z1381,(R Z2644 u123 123),(R Z3929 u76 76)⟩,⟨Z633,Z1765,Z2965,Z4023⟩,⟨Z922,(R (R Z2005 u111 111) u119 119),Z3488,(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨Z287,Z1211,Z2257,Z3837⟩,⟨Z471,(R u96 Z1427 96),Z2680,Z3950⟩,⟨Z694,(R u34 Z1800 34),Z3111,Z4046⟩,⟨Z967,Z2043,Z3560,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1048 u29 29),Z2094,Z3683⟩,⟨Z334,(R u93 Z1262 93),(R u63 Z2398 63),Z3883⟩,⟨Z531,(R u93 Z1534 93),Z2761,Z3977⟩,⟨Z761,Z1882,(R u63 Z3266 63),Z4112⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1120 82),(R u98 Z2161 98),Z3738⟩,⟨Z378,(R u82 Z1331 82),(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨Z573,(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),(R Z4007 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),Z3392,(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),Z2223,Z3803⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2652,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u93 Z647 93),Z1777,Z2972,(R Z4029 u117 117)⟩,⟨Z935,(R (R Z2010 u111 111) u119 119),Z3496,Z4163⟩⟩,⟨⟨Z304,(R u96 Z1216 96),Z2283,Z3858⟩,⟨(R (R Z509 u66 66) u76 76),(R u125 (R u93 Z1480 93) 125),Z2692,(R Z3956 u117 117)⟩,⟨Z715,(R u34 Z1813 34),(R (R Z3120 u123 123) u128 128),Z4079⟩,⟨(R u18 Z983 18),(R u112 Z2051 112),Z3578,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1076,(R u34 Z2119 34),Z3697⟩,⟨Z341,Z1288,(R u112 Z2472 112),(R Z3895 u76 76)⟩,⟨Z554,(R u63 Z1572 63),Z2795,Z3981⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1910 34),Z3319,Z4118⟩⟩,⟨⟨Z139,Z1132,(R Z2193 u59 59),Z3763⟩,⟨Z395,Z1349,Z2604,(R Z3918 u76 76)⟩,⟨Z590,(R u98 Z1739 98),(R Z2911 u128 128),(R Z4011 u121 121)⟩,⟨(R u82 Z901 82),Z1965,Z3439,Z4149⟩⟩,⟨⟨(R u65 Z233 65),Z1182,Z2232,Z3827⟩,⟨(R u65 Z443 65),Z1402,Z2656,(R (R Z3939 u76 76) u126 126)⟩,⟨(R u93 Z658 93),Z1789,Z3007,(R Z4033 u126 126)⟩,⟨Z951,Z2017,Z3521,(R Z4167 u126 126)⟩⟩,⟨⟨Z308,(R u96 Z1223 96),(R Z2302 u61 61),Z3862⟩,⟨Z516,(R u125 (R u93 Z1491 93) 125),(R Z2699 u114 114),(R Z3960 u126 126)⟩,⟨(R Z720 u80 80),(R u98 Z1829 98),Z3188,(R Z4093 u117 117)⟩,⟨(R u82 Z1000 82),(R u112 Z2057 112),Z3613,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1089 18),Z2140,Z3718⟩,⟨Z345,(R u18 Z1299 18),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3899⟩,⟨Z558,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2871,Z3993⟩,⟨Z782,(R u34 Z1922 34),Z3325,Z4122⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R Z1153 u55 55),Z2200,Z3787⟩,⟨(R Z403 u80 80),(R Z1366 u59 59),(R (R Z2620 u55 55) u59 59),(R Z3922 u76 76)⟩,⟨Z622,Z1752,(R (R Z2933 u59 59) u61 61),(R Z4016 u126 126)⟩,⟨(R u82 Z907 82),(R Z1983 u55 55),Z3463,(R Z4155 u121 121)⟩⟩,⟨⟨Z249,Z1192,(R u112 Z2250 112),Z3831⟩,⟨(R u65 Z450 65),Z1414,Z2671,Z3943⟩,⟨Z675,(R Z1794 u97 97),(R Z3092 u59 59),(R Z4040 u109 109)⟩,⟨Z962,(R u112 Z2039 112),Z3540,Z962⟩⟩,⟨⟨Z315,Z1227,Z2339,Z3873⟩,⟨Z520,Z1500,Z2719,Z3964⟩,⟨Z724,(R u98 Z1840 98),(R Z3199 u61 61),(R Z4101 u126 126)⟩,⟨(R u82 Z1010 82),Z2068,Z3635,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1027,Z2083,Z3661⟩,⟨Z329,Z1251,(R (R Z2380 u109 109) u126 126),Z3880⟩,⟨Z528,(R u96 (R u93 Z1528 93) 96),Z2753,Z3973⟩,⟨Z748,Z1867,(R u63 Z3246 63),(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1114 82),(R u98 Z2157 98),Z3733⟩,⟨Z353,(R u82 Z1325 82),(R (R (R (R Z2539 u97 97) u114 114) u117 117) u121 121),(R Z3908 u109 109)⟩,⟨(R Z563 u76 76),(R u34 (R u1 Z1663 1) 34),(R Z2884 u55 55),Z4003⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),Z3337,(R Z4129 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),Z1161,(R (R Z2219 u111 111) u123 123),Z3799⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R (R Z3930 u76 76) u109 109)⟩,⟨(R Z639 u29 29),Z1766,Z2966,(R Z4024 u109 109)⟩,⟨Z924,(R Z2006 u111 111),Z3489,(R Z4160 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1212,(R u112 Z2261 112),Z3840⟩,⟨Z472,(R u96 Z1433 96),Z2682,(R Z3951 u109 109)⟩,⟨Z695,(R u34 Z1801 34),Z3117,(R Z4047 u121 121)⟩,⟨Z970,(R u112 Z2045 112),Z3572,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1051 93),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3684⟩,⟨Z335,(R u93 Z1267 93),(R u63 Z2399 63),Z3884⟩,⟨Z532,(R u96 Z1538 96),Z2762,(R Z3978 u121 121)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 Z3269 63),(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1121 82),(R u98 Z2163 98),Z3739⟩,⟨Z382,(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),(R Z3915 u121 121)⟩,⟨Z574,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),Z3397,Z4141⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1179 u95 95) u119 119),Z2226,Z3806⟩,⟨(R u1 Z426 1),Z1394,Z2653,(R Z3936 u76 76)⟩,⟨(R u93 Z650 93),Z1778,Z2977,Z4030⟩,⟨Z936,Z2011,Z3500,(R Z4164 u126 126)⟩⟩,⟨⟨Z305,(R u96 Z1217 96),(R Z2297 u61 61),Z3859⟩,⟨Z512,(R u93 Z1481 93),(R Z2695 u114 114),Z3957⟩,⟨Z717,(R u98 Z1826 98),(R Z3121 u123 123),Z4081⟩,⟨(R u18 Z985 18),(R u112 Z2052 112),Z3579,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1077 18),(R u34 Z2122 34),Z3706⟩,⟨Z342,(R u18 Z1290 18),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3896⟩,⟨Z555,(R u63 Z1573 63),(R (R (R Z2801 u114 114) u117 117) u126 126),Z3982⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1911 34),Z3321,(R Z4119 u117 117)⟩⟩,⟨⟨Z146,Z1140,(R Z2195 u59 59),Z3773⟩,⟨(R Z400 u80 80),Z1355,(R (R Z2615 u55 55) u59 59),(R Z3919 u76 76)⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2920,(R Z4012 u121 121)⟩,⟨(R u82 Z902 82),Z1971,Z3445,(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z1185,Z2233,Z3828⟩,⟨(R u65 Z446 65),Z1403,Z2664,Z3940⟩,⟨(R Z666 u109 109),Z1790,(R (R (R Z3016 u114 114) u121 121) u126 126),Z4036⟩,⟨Z952,Z2018,Z3524,Z952⟩⟩,⟨⟨Z309,Z1224,Z2329,Z3864⟩,⟨Z517,(R u125 (R u93 Z1492 93) 125),Z2706,Z3961⟩,⟨(R Z721 u80 80),(R u98 Z1836 98),Z3194,Z4095⟩,⟨(R u82 Z1007 82),Z2060,Z3620,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1103 82),(R u98 Z2145 98),Z3719⟩,⟨Z346,(R u82 Z1316 82),Z2488,Z3900⟩,⟨(R Z559 u76 76),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2880 u55 55),Z3994⟩,⟨Z788,(R u98 Z1932 98),Z3327,(R Z4123 u126 126)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1154 u55 55),Z2205,Z3789⟩,⟨(R Z404 u80 80),(R Z1367 u59 59),Z2630,(R Z3923 u76 76)⟩,⟨Z625,Z1753,(R (R Z2934 u59 59) u61 61),Z4017⟩,⟨(R u82 Z910 82),(R Z1984 u55 55),Z3464,Z4156⟩⟩,⟨⟨Z261,Z1198,Z2252,Z3832⟩,⟨(R u65 Z452 65),(R u96 Z1421 96),Z2673,Z3944⟩,⟨Z677,(R Z1795 u97 97),(R Z3093 u59 59),Z4042⟩,⟨Z963,Z2040,Z3542,Z963⟩⟩,⟨⟨Z317,(R u96 Z1228 96),Z2348,Z3874⟩,⟨Z521,Z1519,(R (R Z2721 u55 55) u61 61),Z3967⟩,⟨Z726,(R u98 Z1841 98),(R Z3200 u61 61),Z4103⟩,⟨(R u82 Z1011 82),Z2070,Z3639,(R u82 Z1011 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
