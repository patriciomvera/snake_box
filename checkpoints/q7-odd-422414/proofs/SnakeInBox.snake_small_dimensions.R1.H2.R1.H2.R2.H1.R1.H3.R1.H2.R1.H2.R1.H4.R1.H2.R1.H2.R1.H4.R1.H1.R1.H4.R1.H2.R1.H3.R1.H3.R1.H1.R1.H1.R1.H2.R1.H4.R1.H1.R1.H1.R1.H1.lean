import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8707709976289488486540) (lf 14698520733) (lf 3178857)) (node (lf 5570256915) (lf 16443154611) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 120407060603019) (lf 175930450870304) (lf 2040051) (lf 15704342563)) (node (lf 56628003266567) (lf 44535523139599) (lf 3309861) (lf 131955220676686))) (node (node (lf 10134560903) (lf 1450033) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 30238650343447) (lf 12282388631) (lf 110016824881924623227781164) (lf 95667980976156)) (node (lf 1302559) (lf 47834057990151) (lf 2040041) (lf 11677769774)) (node (lf 7046832169) (lf 50033618231379) (lf 3359031) (lf 128657491050586))) (node (node (lf 2885902347) (lf 132503030833297) (lf 57731273252903) (lf 3416479)) (node (lf 100615985488019) (lf 103916399648923) (lf 13577380161132188794928) (lf 10940039198)) (node (lf 2214846493) (lf 1646791) (lf 8658034801) (lf 128655075131446)) (node (lf 58827026554891) (lf 52232641470535) (lf 3506497) (lf 16913309820))) (node (node (lf 43433863536651) (lf 102816619602099) (lf 66528037642281) (lf 9664225296)) (node (lf 32437539397643) (lf 4094074909) (lf 16309182643) (lf 11677319203)) (node (lf 1384611) (lf 120410416439435) (lf 3383707) (lf 138550948364346)) (node (lf 1417261) (lf 1646745) (lf 3473751) (lf 1417261)))) (node (node (node (lf 1204363) (lf 26941189316623) (lf 2072733) (lf 3441003)) (node (lf 10403111059) (lf 16443220149) (lf 129758144512202) (lf 119856968712216)) (node (lf 102815008776331) (lf 614467) (lf 1990887) (lf 16241279011)) (node (lf 96218610196615) (lf 12322848423588720623630) (lf 3309863) (lf 119861129461846))) (node (node (lf 13355901063) (lf 3288719377) (lf 1089997568963535010) (lf 3342709)) (node (lf 30238650327059) (lf 136901614297269) (lf 139104127639725) (lf 113260167282716)) (node (lf 17044242358287) (lf 118211393167559) (lf 14020102025498824900668) (lf 131953073193006)) (node (lf 15637749927) (lf 63228026216531) (lf 3506487) (lf 138553095848026))) (node (node (lf 11476885643) (lf 1080961229026328720) (lf 1612345298024710182) (lf 3383707)) (node (lf 118209782210711) (lf 103366643826858) (lf 16175169712) (lf 10603749406)) (node (lf 2214830097) (lf 1646729) (lf 3187075) (lf 138550679928886)) (node (lf 90068884532266470469812234) (lf 1540282755446358038) (lf 3227973) (lf 136354877866086))) (node (node (lf 43433863667727) (lf 133603213631667) (lf 132506789404873) (lf 15369109520)) (node (lf 50031738740763) (lf 8389107741) (lf 66528306159669) (lf 12482723875)) (node (lf 1482921) (lf 1053962173263995018) (lf 3244315) (lf 1876035)) (node (lf 4094042157) (lf 1558297154224275530) (lf 3391835) (lf 4094042157)))) (node (node (node (lf 1105927) (lf 1360113478899384334) (lf 6376087631) (lf 3309933)) (node (lf 14161240211) (lf 170427993702438) (lf 1941613) (lf 128653061865496)) (node (lf 120409073868939) (lf 1679561) (lf 1892535) (lf 16912449571)) (node (lf 127005875364007) (lf 13893189830) (lf 3359023) (lf 128657222615126))) (node (node (lf 92919001325703) (lf 7583703085) (lf 893029) (lf 3424633)) (node (lf 47830836371463) (lf 33539064487979) (lf 9298240007368016167084) (lf 15369207836)) (node (lf 10551960965571011592206) (lf 127008023109831) (lf 16980549821) (lf 102266795671606)) (node (lf 15637881001) (lf 102157552558725185994768402) (lf 3506491) (lf 15705350250))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 15503777959) (lf 3506559)) (node (lf 1261025489527685128) (lf 102816283967642) (lf 64329148424243) (lf 10604027934)) (node (lf 417827) (lf 50033081278475) (lf 3285391) (lf 119859250413626)) (node (lf 129205167038635) (lf 1761479) (lf 3342663) (lf 136355146301546))) (node (node (lf 11812348044) (lf 8929061900174174208146) (lf 136905372803241) (lf 133050571571216)) (node (lf 85232590957988797898440714) (lf 103916399599773) (lf 68727597867061) (lf 13825761358)) (node (lf 1876149) (lf 7315497035) (lf 3408159) (lf 16241279043)) (node (lf 11879686315) (lf 14698569931) (lf 3514795) (lf 11879686315)))) (node (node (node (lf 4764852231) (lf 96768768688294) (lf 6375989279) (lf 3441009)) (node (lf 99516339658901) (lf 12416639155) (lf 68726792478765) (lf 138548666662936)) (node (lf 10478020867438799962124) (lf 1630279) (lf 1693423836756607080) (lf 11677491246)) (node (lf 1384489) (lf 62127843434573) (lf 3522863) (lf 138552827412566))) (node (node (lf 900812294652502150) (lf 132503030849709) (lf 1941733) (lf 3187075)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 1974385) (lf 133051376877596)) (node (lf 1302678) (lf 1035945575462789254) (lf 25636634718) (lf 119858981978166)) (node (lf 58827026571307) (lf 119861130453138) (lf 3375425) (lf 16242221170))) (node (node (lf 43432789811215) (lf 63225878470707) (lf 62129454243881) (lf 86871082516496)) (node (lf 17044376608779) (lf 4094124061) (lf 1666395641519685682) (lf 131951999451166)) (node (lf 1466531) (lf 129206509478091) (lf 3449251) (lf 128655343566906)) (node (lf 129205167022219) (lf 2040023) (lf 3293523) (lf 138554572243056))) (node (node (lf 1812127763) (lf 4094074901) (lf 1925227) (lf 86871619387416)) (node (lf 120407194837147) (lf 4094042145) (lf 139104933028021) (lf 14631067738)) (node (lf 56628003282983) (lf 13758980237) (lf 3522847) (lf 13825253454)) (node (lf 11879686285) (lf 1794253) (lf 3359079) (lf 11879686285))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 16980336797) (lf 3342697)) (node (lf 5570453523) (lf 12685090997) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 120409073885339) (lf 1441222253529661472) (lf 2040039) (lf 15704809578)) (node (lf 56628540137479) (lf 43435743043599) (lf 3326245) (lf 133054732320846))) (node (node (lf 11208302727) (lf 3288719405) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 47830836387863) (lf 12282290327) (lf 139104396091627) (lf 100066027552796)) (node (lf 18144022454295) (lf 56630151012359) (lf 2072701) (lf 15369355310)) (node (lf 11879653543) (lf 63227757764691) (lf 3408183) (lf 131956025983066))) (node (node (lf 5033385995) (lf 132503030800529) (lf 1612345848116297798) (lf 3441021)) (node (lf 118208171532435) (lf 103916399583387) (lf 132507057856689) (lf 95668115193886)) (node (lf 2214846489) (lf 15638012103) (lf 1056889) (lf 131953610063926)) (node (lf 58827831861259) (lf 52232641470487) (lf 3522881) (lf 128658296356966))) (node (node (lf 25840603750407) (lf 102816485367955) (lf 108807456308923179341512744) (lf 113259361976336)) (node (lf 50031738724379) (lf 8389107765) (lf 1099011914909499570) (lf 11678277678)) (node (lf 1417379) (lf 129206509461643) (lf 3244303) (lf 13825065027)) (node (lf 3288703019) (lf 2039961) (lf 3490135) (lf 3288703019)))) (node (node (node (lf 1335435) (lf 25841409253391) (lf 16980222109) (lf 3457387)) (node (lf 12013723795) (lf 9002857885867424759956) (lf 129758144512170) (lf 10201374744)) (node (lf 120407194820747) (lf 680003) (lf 1990871) (lf 16241680498)) (node (lf 127005338443943) (lf 12322848423588720590862) (lf 3162411) (lf 14362124374))) (node (node (lf 13356032135) (lf 7583703087) (lf 1089999767986790562) (lf 3252619)) (node (lf 47830836371475) (lf 101717107875993) (lf 139104396091597) (lf 117658213859356)) (node (lf 10551960966121102983190) (lf 127007486189767) (lf 1711438235534524476) (lf 133052584837166)) (node (lf 12416589993) (lf 50033618214931) (lf 3522871) (lf 15435874405))) (node (node (lf 13624369291) (lf 1080961229026295952) (lf 15638257863) (lf 3408255)) (node (lf 7896026202252887867526) (lf 103366643826842) (lf 16175136944) (lf 113260301500446)) (node (lf 2214797329) (lf 1663051) (lf 3195139) (lf 12482797626)) (node (lf 102816082665643) (lf 1540282755446259734) (lf 3293509) (lf 138553901154406))) (node (node (lf 81605370723237347941498886) (lf 133603213598867) (lf 132506789404841) (lf 126453501706256)) (node (lf 50031738707987) (lf 95509714816837451367415836) (lf 68727329415253) (lf 12483584058)) (node (lf 1876137) (lf 1053962173398212746) (lf 3277083) (lf 15435874371)) (node (lf 7315267629) (lf 1558297154224275482) (lf 3490139) (lf 7315267629)))) (node (node (node (lf 1006706695) (lf 1360112928808026126) (lf 6376087583) (lf 3342701)) (node (lf 14161436819) (lf 170427993702422) (lf 68727060930667) (lf 131951596797976)) (node (lf 8043492070650799079562) (lf 1876169) (lf 1761463) (lf 16912769148)) (node (lf 127005338427527) (lf 1695946) (lf 3408175) (lf 131955757547606))) (node (node (lf 92919001391241) (lf 7583703081) (lf 958565) (lf 3449251)) (node (lf 47832447049751) (lf 33539064487963) (lf 8855504637150434525356) (lf 126454307012636)) (node (lf 10671571094) (lf 118211393151111) (lf 16980484285) (lf 12214362166)) (node (lf 8560118009301034123400) (lf 120410953375891) (lf 3522875) (lf 16107044965))) (node (node (lf 112710479126669) (lf 63225610018867) (lf 1044962122311188646) (lf 3539327)) (node (lf 10268893321) (lf 1548349) (lf 63228563054643) (lf 15369224222)) (node (lf 811043) (lf 58829174300683) (lf 3293443) (lf 12483076154)) (node (lf 102816082649227) (lf 14430036119) (lf 3244363) (lf 138554169589866))) (node (node (lf 11812348040) (lf 1482805) (lf 132506789159081) (lf 136349106503696)) (node (lf 87421711769747) (lf 139100906021037) (lf 112434676557187076642734132) (lf 14362001443)) (node (lf 1026919682631073954) (lf 7315529805) (lf 3440927) (lf 16643981379)) (node (lf 12684992683) (lf 14698569883) (lf 3162467) (lf 12684992683)))) (node (node (node (lf 2617434119) (lf 11812593834) (lf 1859683) (lf 3457393)) (node (lf 1237015) (lf 12416639143) (lf 68727060930637) (lf 86871887822876)) (node (lf 103914386186389) (lf 47834058006599) (lf 1693423836756607080) (lf 113261375242286)) (node (lf 3288670247) (lf 62127843434569) (lf 3162419) (lf 14630559834))) (node (node (lf 1812062219) (lf 97318524493969) (lf 2007269) (lf 3219847)) (node (lf 100615985504407) (lf 1414163272302936090) (lf 62129722695729) (lf 136349911810076)) (node (lf 10671571094) (lf 1646665) (lf 8658067577) (lf 12214640694)) (node (lf 58827831877675) (lf 133055269986450) (lf 3408193) (lf 16643981413))) (node (node (lf 43433863553039) (lf 63225610002451) (lf 66527500754985) (lf 95667175669776)) (node (lf 32437673631771) (lf 8389107771) (lf 1666395090623021106) (lf 133051511095326)) (node (lf 1859747) (lf 113813212455051) (lf 3482023) (lf 131953878499386)) (node (lf 6862972516324592599178) (lf 1761433) (lf 3359063) (lf 136355683172466))) (node (node (lf 3422740499) (lf 12416622771) (lf 58830516477995) (lf 10200834072)) (node (lf 102814874558611) (lf 8657444897) (lf 1117027414004498612) (lf 1876003)) (node (lf 56628540153895) (lf 1941709) (lf 3178789) (lf 15369617486)) (node (lf 15906250925) (lf 2072795) (lf 3424615) (lf 15906250925))))) (node (node (node (node (lf 1204359) (lf 26941189349415) (lf 2072781) (lf 3359083)) (node (lf 10403094675) (lf 16443187381) (lf 130307900137643) (lf 113259898847256)) (node (lf 102815008776339) (lf 175930450772000) (lf 2040023) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 52232104501263) (lf 3162407) (lf 136353267253326))) (node (node (lf 13355786375) (lf 3288719401) (lf 133606435250403) (lf 3539315)) (node (lf 47830433718279) (lf 828762948696850582) (lf 132507057873101) (lf 102265050841116)) (node (lf 18144022454287) (lf 56630687883271) (lf 68727329366077) (lf 126455514972206)) (node (lf 12416524455) (lf 63228026200147) (lf 3424567) (lf 133055537627226))) (node (node (lf 5033517067) (lf 797232803100295312) (lf 1612345848116297766) (lf 3539325)) (node (lf 100615985488007) (lf 102816351084699) (lf 16175169768) (lf 100066161770526)) (node (lf 2214846481) (lf 13490512009) (lf 1056881) (lf 133053121708086)) (node (lf 90067113590792198824411146) (lf 47834326425623) (lf 3547567) (lf 131956831289446))) (node (node (lf 43432789794823) (lf 133603213615283) (lf 108807751488355205353373736) (lf 117657408552976)) (node (lf 50029859659795) (lf 4094009373) (lf 2007157) (lf 12214255651)) (node (lf 1482915) (lf 981897982156300426) (lf 3375385) (lf 14362001475)) (node (lf 4094009387) (lf 136353804779672) (lf 3539287) (lf 4094009387)))) (node (node (node (lf 1335443) (lf 1360113478899417126) (lf 138553096503452) (lf 3178861)) (node (lf 14161207443) (lf 1499191) (lf 129758144315562) (lf 15369175064)) (node (lf 120409073901723) (lf 811075) (lf 1990839) (lf 16643981347)) (node (lf 100616656707719) (lf 12322848423038629232654) (lf 3244331) (lf 15369683030))) (node (node (lf 891803995751907463) (lf 62125695688721) (lf 827491) (lf 3375481)) (node (lf 47832446984211) (lf 136901614297241) (lf 139104396091565) (lf 119857237147676)) (node (lf 10551960966121102983182) (lf 113812943986823) (lf 1711438235534458940) (lf 136351119769646)) (node (lf 11879653513) (lf 63227757748243) (lf 3359035) (lf 15436914790))) (node (node (lf 13624500363) (lf 1080961228892078224) (lf 15638257831) (lf 3441023)) (node (lf 1253401) (lf 103366643761306) (lf 132506990739632) (lf 117658348077086)) (node (lf 319523) (lf 50033081294923) (lf 3227907) (lf 113262180548666)) (node (lf 129204361732267) (lf 12617996332616565440534) (lf 3342661) (lf 131957099724906))) (node (node (lf 96766755176584) (lf 8929061901273753084066) (lf 128108608430249) (lf 128652524994576)) (node (lf 50031738707979) (lf 103916399665309) (lf 68727329415221) (lf 1335363)) (node (lf 1482925) (lf 1679437) (lf 3391773) (lf 15704342595)) (node (lf 7315365933) (lf 1558297154224209946) (lf 3539291) (lf 7315365933)))) (node (node (node (lf 1543626759) (lf 97318524510375) (lf 6376054863) (lf 3285391)) (node (lf 7748434236364146507923) (lf 170427993604118) (lf 62129722712141) (lf 133051108442136)) (node (lf 8043618171440365453450) (lf 1876173) (lf 1117025763931635894) (lf 100067235512366)) (node (lf 8486285992611741450374) (lf 1695942) (lf 3440943) (lf 133055269191766))) (node (node (lf 110511187435657) (lf 7583703057) (lf 1876195) (lf 3473785)) (node (lf 47832446984199) (lf 33539064422427) (lf 9298226494919463764140) (lf 128653330300956)) (node (lf 10671571094) (lf 127007486173319) (lf 139104597409980) (lf 113261912113206)) (node (lf 1400875) (lf 133605361344659) (lf 3277117) (lf 16108003440))) (node (node (lf 918828892453707914) (lf 63225475784723) (lf 1908841) (lf 83572547584016)) (node (lf 828746454143238280) (lf 4094124085) (lf 1666395641519816786) (lf 126454441230366)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 3326211) (lf 15369453626)) (node (lf 129205167055019) (lf 14430036119) (lf 3457359) (lf 133057014022256))) (node (node (lf 1204243) (lf 4094074931) (lf 9150666052579048063176) (lf 138548129792016)) (node (lf 87421711769739) (lf 139100906021021) (lf 139104933028083) (lf 14362632278)) (node (lf 1368103) (lf 1679563) (lf 3473695) (lf 117661569302606)) (node (lf 15906218155) (lf 14698504347) (lf 3309923) (lf 15906218155)))) (node (node (node (lf 4764917767) (lf 11812593830) (lf 63229100089443) (lf 3482023)) (node (lf 17044108140563) (lf 100617327796375) (lf 68727060930605) (lf 10469269532)) (node (lf 10537361549) (lf 56630687899719) (lf 206716776947828) (lf 117659421818926)) (node (lf 7046766631) (lf 62127843434513) (lf 3277107) (lf 15369715802))) (node (node (lf 2885804043) (lf 132503030849705) (lf 1892455) (lf 3375485)) (node (lf 118208171548823) (lf 1414162721943142426) (lf 13577380161132188991568) (lf 138548935098396)) (node (lf 18144022470681) (lf 7047028807) (lf 8658067569) (lf 15369420854)) (node (lf 32438747488267) (lf 7852433491) (lf 3440961) (lf 16644874360))) (node (node (lf 25840603750411) (lf 92484965266054652776169490) (lf 57731273269289) (lf 100065222246416)) (node (lf 50029859676187) (lf 68723570860085) (lf 16443662515) (lf 136350046027806)) (node (lf 368681) (lf 129207314784459) (lf 3514795) (lf 133053390143546)) (node (lf 8633859947400709554314) (lf 16711868569) (lf 3408215) (lf 138554706460786))) (node (node (lf 5570224147) (lf 12685058227) (lf 1630362445917470794) (lf 10939990040)) (node (lf 120407060603027) (lf 175925887369248) (lf 1135041812513980596) (lf 15435874339)) (node (lf 30239724199943) (lf 1679501) (lf 3195173) (lf 126457662455886)) (node (lf 15906349229) (lf 1794205) (lf 3457383) (lf 15906349229))))) (node (node (node (node (lf 1335431) (lf 26941189349391) (lf 1679517) (lf 3391851)) (node (lf 12013707411) (lf 12685058197) (lf 129207851638955) (lf 117657945423896)) (node (lf 120407194820755) (lf 581699) (lf 2039991) (lf 16107462768)) (node (lf 100617059377319) (lf 12322848423588720623686) (lf 3211559) (lf 138552290541646))) (node (node (lf 11208417415) (lf 62125695688745) (lf 1053968771944571042) (lf 3277173)) (node (lf 47832447000599) (lf 101717107974297) (lf 132507057873069) (lf 10469531676)) (node (lf 18144022421519) (lf 98530627489893313900199942) (lf 1711438235534524524) (lf 128654538260526)) (node (lf 11342766217) (lf 63227623530515) (lf 3473719) (lf 136354072559706))) (node (node (lf 10403029131) (lf 1080961229026328744) (lf 1612345848116068390) (lf 3359103)) (node (lf 118208171532423) (lf 846779546229620890) (lf 132506990739632) (lf 102265185058846)) (node (lf 2214830105) (lf 1908937) (lf 3162371) (lf 136351656640566)) (node (lf 90068884478223274941366282) (lf 1540282755446358086) (lf 3178821) (lf 133056342933606))) (node (node (lf 43433863536647) (lf 102816619585683) (lf 136905372803303) (lf 119856431841296)) (node (lf 50029859659787) (lf 8389107757) (lf 68727597867123) (lf 12215148598)) (node (lf 1417385) (lf 1053955576194228362) (lf 3490073) (lf 14630469699)) (node (lf 7315234859) (lf 1794139) (lf 3359067) (lf 7315234859)))) (node (node (node (lf 89070240874630) (lf 1360113478899417102) (lf 6376087639) (lf 3244397)) (node (lf 12013756563) (lf 30239992635415) (lf 129207784521898) (lf 126454038577176)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 1892567) (lf 16644333688)) (node (lf 100617059360903) (lf 13893189830) (lf 3309867) (lf 126458199326806))) (node (node (lf 84122371432583) (lf 3288702993) (lf 860261) (lf 3408249)) (node (lf 30238650327047) (lf 1531963) (lf 9298240007368016167116) (lf 10469810204)) (node (lf 10551960966121102950414) (lf 127007083520135) (lf 16980549869) (lf 138550143057966)) (node (lf 15637815465) (lf 63228026183699) (lf 3391803) (lf 15704342629))) (node (node (lf 86321394720907) (lf 1466419) (lf 15504007335) (lf 3473791)) (node (lf 1261025489527685140) (lf 846779546229620890) (lf 1990771) (lf 119857371365406)) (node (lf 352291) (lf 58829979639883) (lf 3260675) (lf 117660227125306)) (node (lf 102815948431499) (lf 1761491) (lf 3211591) (lf 133056611369066))) (node (node (lf 9731932296) (lf 8929043885775664726162) (lf 136905372803273) (lf 131951059927056)) (node (lf 85232590831888008332066826) (lf 139100906021045) (lf 68727597867093) (lf 13825064995)) (node (lf 1876141) (lf 5436448843) (lf 3359007) (lf 16107044931)) (node (lf 7315234829) (lf 12765570287405265141786) (lf 3318163) (lf 7315234829)))) (node (node (node (lf 2617368583) (lf 96768768688294) (lf 6376054815) (lf 3375473)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 62129722712109) (lf 136349643374616)) (node (lf 1286173) (lf 15302492360) (lf 2039929) (lf 102266258800686)) (node (lf 8486322021408760414342) (lf 13893189830) (lf 3457327) (lf 136353804124246))) (node (node (lf 900812294115631238) (lf 97318524526737) (lf 1908965) (lf 3539321)) (node (lf 87421443301523) (lf 1414163272303001642) (lf 9298240007367613317292) (lf 131951865233436)) (node (lf 1302682) (lf 1035945575865450695) (lf 1056863) (lf 117659958689846)) (node (lf 32438747504683) (lf 133055538446547) (lf 3350935) (lf 16241279077))) (node (node (lf 25840603766799) (lf 32439284424723) (lf 66528037642343) (lf 85771570872336)) (node (lf 1269787) (lf 4094124077) (lf 1666395641519816754) (lf 128653464518686)) (node (lf 1400995) (lf 120410416455883) (lf 3350935) (lf 126456320278586)) (node (lf 129204361715851) (lf 1761481) (lf 3490127) (lf 136355548954736))) (node (node (lf 1812111379) (lf 7852171315) (lf 9150634525732254580904) (lf 85772107743256)) (node (lf 102815008792731) (lf 1135011022027194524) (lf 139104664576181) (lf 14630469667)) (node (lf 30239724216359) (lf 15906480331) (lf 3490079) (lf 119860592590926)) (node (lf 12685025453) (lf 120410617757850) (lf 3342691) (lf 12685025453)))) (node (node (node (lf 4765048839) (lf 11745444006) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 30238247673875) (lf 12282388647) (lf 110016382146554406048989228) (lf 10940022812)) (node (lf 846763051944411276) (lf 56630687948871) (lf 206716776947816) (lf 119858445107246)) (node (lf 3288670217) (lf 1728595) (lf 3309875) (lf 126458467762266))) (node (node (lf 5033287691) (lf 132503030849681) (lf 57731273482279) (lf 3391869)) (node (lf 100615582834823) (lf 103916399648939) (lf 13577380161132188991536) (lf 10603487262)) (node (lf 18144022470673) (lf 7047094345) (lf 1056893) (lf 126456051843126)) (node (lf 58827831894059) (lf 1761367) (lf 3473729) (lf 16912449637))) (node (node (lf 43432789794827) (lf 92487031319405306755432466) (lf 66528037642313) (lf 102264245534736)) (node (lf 32437539397651) (lf 68723570860061) (lf 16309313715) (lf 138549069316126)) (node (lf 10773348927599370633250) (lf 129207314800843) (lf 3547567) (lf 136351925076026)) (node (lf 8633913990596238000266) (lf 2040009) (lf 3424599) (lf 138555109113976))) (node (node (lf 3422773267) (lf 12148170901) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 102814874558603) (lf 175930450870320) (lf 1135043461982748852) (lf 15436374118)) (node (lf 56628540203047) (lf 1695823) (lf 3260709) (lf 128656685744206)) (node (lf 15906218125) (lf 16980336845) (lf 3539303) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x196e11a822b0cb5 0x83a3f0c3190885 0x19242fc47e380ae 0x15be324856e8bf3) (w 0x18cc2ca47e58b72 0x1f9e32485b88b2b 0x170a3f4c0e90255 0x15742e045c38abe)) (q (w 0xb2a2e0c577060a 0x18cc31847eb81ae 0x146c3f7c5bd0fdb 0x18cc30c47f1860a) (w 0x19242c846198c62 0x1fd622b85188fe7 0x15743fbc6510a71 0x4bc3fdc5770ff3))) (q (q (w 0x158432385388ffb 0x18b2400c62d0fff 0x18c428e48038c92 0x17e431646318ab2) (w 0x201622b87f50886 0x16022d6c6490b59 0xc3c0af85cb0bde 0x201e400851c8b97)) (q (w 0x1124404c55b0bf9 0x203640087f49017 0x1642407c62d0a35 0x200c2d045918fce) (w 0x204632486169007 0x15e21adc35b062d 0x75410f45798abe 0x20560bf820c9027)))) (q (q (q (w 0x194a40bc22b0609 0x1ada40cc5390abe 0xc641ca481b85b2 0xc0416c86ac903b) (w 0x1b0c0ea86c6903f 0x200640085189043 0x4b2411c0b90271 0x6fc107482581d2)) (q (w 0x564135800e904f 0x166e31c859a9053 0xbfa064c0c90275 0xa1427f482b85b6) (w 0x8342c8882a905b 0x118425f482f8456 0xb4c3f54227844e 0x20c62d685b88fd7))) (q (q (w 0x1222419c4a30989 0xbd416548358946 0x2f605e8134906f 0x35241cc6f5001d) (w 0x18742ea42ab8556 0x175e2f885d68bab 0x1b3a2acc5590b49 0x404007483b881e)) (q (w 0x19242f3410181fa 0x16c62ae85b08bcf 0x15c441ec6410b5d 0x16c62d885ea907f) (w 0x40637581010ea1 0x3fc37cc6f9001d 0x406080810301f6 0x3a420c5e70c79))))) (q (q (q (q (w 0x1bac00748438e26 0x14e2375c0f301ea 0x101418b48458c9a 0x16aa424c3e1108f) (w 0x1e7442448199032 0x104420a87889097 0x213e3c68848909b 0x844428c55b0b2d)) (q (w 0x105c3cc45bf8b7e 0x105c3ba48538dbe 0x105436648558d96 0x1e7242ac8550832) (w 0x168242bc78d081e 0x1fbc28e45a18c92 0x216e2d085b890b3 0x15742d4485d852a))) (q (q (w 0x21862bb829510bf 0x15cc431c6330bbd 0x18b432485da90cb 0x219e2ac85728bb7) (w 0x193a373c6e7001d 0x165e29c85970c3a 0x157c2cc48698422 0xffe1ff83168b33)) (q (w 0x15da435c6410c7d 0x42409b455d8aba 0x21b61fd884a8aef 0x15fc12f85510b39) (w 0x1e3437a81728aa3 0x10e421d85348deb 0x1f04389817290df 0x57c2ab85828e27)))) (q (q (q (w 0x160e05b81348aaf 0x43409d4871820a 0x42408286f890e7 0x75410c4875821a) (w 0x21e6084813a90ef 0x168a43dc1d50919 0x21fe15c887d907a 0x17a2440c1070269)) (q (w 0x220e2ee85e98c82 0x1e5a442c53b0dbd 0x17542ba48878a86 0x1e4c233878e8aeb) (w 0x222e40485e09113 0xe4a2cac5950b49 0x11a442345a586ea 0x1b0c20b871c911b))) (q (q (w 0x1b4c20b878c911f 0x224e1ba83169123 0x20ec3664895871e 0x105c20987889077) (w 0xea43cf483b9076 0x1af244cc7c7112f 0x191a44dc2db05b2 0x1f9e29c83030fce)) (q (w 0x22763ab82d90d65 0x227e35c82d90eb9 0x228635082e90e5d 0x228e35a82e90fa5) (w 0x229636e84130f4d 0x1e5a453c457088d 0x4ba454c6dd082e 0x1b8c00745c18b82)))))) (q (q (q (q (q (w 0x1bc6378800e8dc7 0x1b6c455c41d0dad 0x22be0e9821a915b 0x19420cac1550329) (w 0xd1c26546518be2 0x186e2ad861a9163 0x18b4459c6490c09 0xcd619a8394916b)) (q (w 0x188a45bc2290609 0x204430246238c66 0x204623f8605897e 0x132a45cc6490c3d) (w 0xccc1ca41b18362 0xfdc1ba83669177 0x22f60d5824486cf 0x22fe39c817f0f3d))) (q (q (w 0x12d2460c62d0a3d 0x142c3e348c38872 0x14243ca48c58a1e 0xb2a462c8c50f1e) (w 0x18ba463c27b0506 0x1654109462f90d6 0x232631c85468b2b 0x232e0af80010af6)) (q (w 0x1b72466c1b90382 0x190431048cf89ce 0x23461d983668c43 0x187c2b0862d0a39) (w 0x200c28e48d38a6e 0x234c26c83c30526 0x88426443c38a6e 0x234e2dc88b69007)))) (q (q (q (w 0x1e5a01bc349006d 0x1e3a46ac7c90a1e 0x235646a85030a0a 0x1e52467c8cf0dbd) (w 0x1e5a46bc5010a0a 0x236646b87db0a16 0x1cdc46dc50d0f29 0x144c285874491bb)) (q (w 0x151c00048dd91ba 0x96446245478a92 0x18c631886428a93 0x136246fc0290729) (w 0x7c40ef48e189ce 0x87a471c21f043a 0x238c472c15502ae 0x239e41882ba91c7))) (q (q (w 0x14aa2afc55f0b65 0x14143c245b389ce 0x23ae0bf844891d3 0x23b60ad84350851) (w 0x123a2adc55b0b4d 0xaea2d3c0490096 0x139c1e148ef836a 0x115c46043c384b2)) (q (w 0x23ce22b851e91e3 0x87a47ac4a30915 0x86a47bc175036a 0x16e418248f983aa) (w 0x23f612c84da91f7 0x23fe28185010851 0x240628685110851 0xece08783b307ed))))) (q (q (q (q (w 0x182a43ec87d056d 0x7ec10d460b8c3a 0x7dc10d461d83ea 0x86a482c1f31207) (w 0x9c0cb49078346 0x242610d821f0346 0x242e4718049043d 0xae22adc55b0bf9)) (q (w 0x239437145fd84b2 0x190430346e3801e 0x24362af82b68c0f 0x1312487c4690989) (w 0x139c3c349118922 0x24561af83f69227 0x245e39482290cdd 0x245a48cc2030456))) (q (q (w 0x14dc479465b8cb6 0x246e249852c922f 0x17ea260c4930981 0xfe418b45fb8c66) (w 0x247e0b6824c923b 0x131426481af08ed 0x248e1eb83169243 0xc5a492c3df062d)) (q (w 0xdd449149278682 0x158430f84d49253 0x59c1244561883a 0x156c14a42498496) (w 0x75c10f424b888e 0x187e30584808ab7 0x20e2495c851041d 0x3a496c6f9081e)))) (q (q (q (w 0x10443ce467d8cfa 0x23242e3492f8ef6 0x232a2e3c30f0002 0x13fa464c25104ae) (w 0x1e9a27fc5310512 0x3a298c7850822 0x1044344416182c2 0xc441f249318d0a)) (q (w 0x1ddc20787749267 0x10543bd484d909a 0x105441c49358f1a 0x9a416849378de2) (w 0x1c6c20a871c9273 0x1e4c20a87809277 0x1c74207871e927b 0x1a1c2078688927f))) (q (q (w 0x250e0bf868e9283 0xe3a213c435084d 0x15440af494586be 0x251e2dc83008aa3) (w 0x4aa4a4c37507ed 0x201a4a5c4170146 0x17a4325494d89ce 0x254629c83e9129f)) (q (w 0x10a6285850f0851 0x254e1a683510b8d 0x150c0a082e9128d 0x14fc1748300928f) (w 0x150c42c830092ab 0x12d61bd84b490b3 0xb424abc10d0595 0x124c23e4487890e))))))) (q (q (q (q (q (q (w 0x941a2803892b3 0xeac1d085c68073 0x256e1f08316868b 0x8844aec4550995) (w 0xfb24afc3050a3e 0xb224b0c34f01ba 0x4aa144c2810512 0x241c10f496381b6)) (q (w 0x25960258392920f 0x17aa325c64b0a71 0x206414947f98ff2 0x217e42f85e29033) (w 0x4aa327c64f0a71 0x219c14949678ff6 0x14e432885e290cf 0x1fa24b4c3cb0ca3))) (q (q (w 0x190432547fb8ff6 0xc3a31fc63f12d7 0x17c42f145cd8b9a 0x25a605989688bc7) (w 0x14e415e855f0ca5 0x16ae2e285aa857b 0xae22e2c0a71031 0x26c09a496d85be)) (q (w 0x192632488c092df 0x191a460c0290271 0xc5a323c5390c92 0x25c6391864986f6) (w 0x110a4b9c0b30255 0x1724187497588ae 0x16be4b585ae861f 0x129418b45c98576)))) (q (q (q (w 0x25de1ac839292d7 0x26c09c4979862e 0x18cc2ef83cb12f7 0xc022efc31f0c9a) (w 0x6742324633828e 0x17aa0cec4430892 0x2cc14945eb8be2 0x1c9440687288c9b)) (q (w 0x16be2d782b892fb 0x122c244804d06c9 0x14e44a783ea92ff 0x260622a84c6929f) (w 0x14e44b485df0d85 0x1c6c38a8725063e 0x142c38e850d12f2 0x25e449d45df8e46))) (q (q (w 0xc7c1c3493b8e46 0x142c49d85de9307 0x150449087288bbf 0x1c8c280872d0bbe) (w 0x7cc0ed45df92e2 0x119c26241f3857e 0x177e28485de9277 0x109a4b8c0590259)) (q (w 0x564138442782b6 0x13ee21d84fa84e3 0x10aa27ec43b09f9 0x564137442b82b6) (w 0x76e0ab81da84df 0x7720efc15703bd 0x5540cb41dd82ae 0x9b60ac826c832f))))) (q (q (q (q (w 0x12ca416c43b1059 0x10dc23a44b38872 0x12de21c84b688eb 0x12c2257c439095d) (w 0x10dc23b44b18872 0x23fe0ad88fe88ef 0x10a2480c15b1201 0x5640f9442982b6)) (q (w 0x71e0a781c683e7 0x118a4c2c5410fe9 0xc241aa4463885e 0x7260a781c886ab) (w 0x13ca232c42f08c9 0x54412f44f38866 0x9760a8825c84bf 0x127a250c4310941))) (q (q (w 0xc2c1d8449f8862 0x7160a781c48763 0xc9a0c2c14d0309 0x54c2104327860e) (w 0x107e0a9841e8843 0x1fa2211c1530845 0x150411347e98826 0x20162a08804844f)) (q (w 0x20ba472c8e51211 0x53c466482f8a8a 0x24261848952919b 0x22521a2c30b0689) (w 0x154c00048958622 0x15562aa80008aa7 0x22a5c54b0001 0x153c000454d8a9a)))) (q (q (q (w 0x153e2bd815e8003 0x57a2bdc57d02bd 0x16040af457d8afe 0x14e6329853882bf) (w 0x159a2b6c6410ad9 0x18e42f945678be2 0x160631c85848aff 0x152a2c2c6390b15)) (q (w 0x18ec2bd454b8c76 0x1536315854c8af7 0x2187c62b061d 0x18542be40018c2a) (w 0x162e2f785d88afb 0x15522a9c5ef0aa5 0x55400745558b6e 0x5960b2800e82ab))) (q (q (w 0x3a0adc15b001d 0x564007415782ae 0x58e0b1800e82b3 0x3a2dbc6ed001d) (w 0x1bfc00745d98d82 0x17c6385800e8bdf 0x3a2f9c707001d 0x1c3c00746158d3e)) (q (w 0x3e381800e8c57 0x5ca003c00702e5 0x340b9400b8016 0x5ce1868420801b) (w 0x108a20fc30d083d 0x10b40b94421861a 0x107e216841e82e7 0x10aa210c42d0841)))))) (q (q (q (q (q (w 0x10ec27f4423886a 0x13fe29f882a8857 0x25a231cc41712e5 0xc5444a463b882e) (w 0x194e44584428c83 0x1cba34fc723062d 0xc641c746c18a7e 0x1bfe1ba84888ddb)) (q (w 0x260a381c5430e59 0x11dc2654707869e 0x1c2e46181fb02ce 0x38c4b6470f9242) (w 0x2c00381589057 0x225616c83009117 0x7724a9c62f1309 0x1ffc2dc41dd8092))) (q (q (w 0x14ac3f583ea92d3 0x1ffc325863d0bd2 0x167e2a9859e8fd7 0x25b628e85db0791) (w 0xd124b9c3570725 0xfa40c1839b0076 0x111c25e838d07da 0x17ec30b85d50bd6)) (q (w 0x21143ff864f0fee 0x124c22b834f063e 0xe4c39787290e36 0xdec1ba88471242) (w 0x1c9437087210e46 0x1cb438e850d0e2a 0x24fc34f836d0a02 0x177c393871f0a16)))) (q (q (q (w 0x177e06e8638897b 0x1ca4370c4ab1241 0x1c8c29d85410e5e 0x1c8634f85010e5a) (w 0x1a7c39083f90979 0x15d62ba812c897b 0x230a390c0d7026d 0x24fe26284cb03f6)) (q (w 0x171a4c1c2e70aad 0xc122e3c3210636 0x15542fb498792d2 0xc143f7851e9313) (w 0x131411084550fdf 0xc6c1a2498b8992 0x15d62ba83888637 0x15d24c6c0050229))) (q (q (w 0x12f22bac059073a 0xebc48444bd8a12 0x264631f852a931f 0x21041f549939142) (w 0x25b6053896c932b 0x13224cbc9690601 0x265429549998922 0xe524cac2df01c6)) (q (w 0xda44cdc0030672 0x20ac26883ea933b 0x93c26c482b8a56 0x1fae32587eb0c42) (w 0x123c4cfc1f5096d 0x128c4bf49a18912 0x26264c4841e9347 0x25624d2c60b0bc1))))) (q (q (q (q (w 0x139c20e8985116a 0x269e0628138916b 0x26a624e849b0b95 0x20aa4d5c35f1341) (w 0x3741f5482b81c6 0x35c12782ca935b 0x26c61a78950935f 0x1cb425e894d0e55)) (q (w 0x26cc202872e9367 0x102c18b49b38d3e 0x4ce06b81328817 0x149a4dac5570c25) (w 0x115448849b78926 0x26e61a184c49223 0xc841e580150719 0x26f621284889377))) (q (q (w 0x107a4dfc5090e49 0xd7424449c18bea 0xde403749c3894a 0x27162ab860286f3) (w 0x9ba4dbc4e7136d 0x271e16882cd04fa 0xa4a4e4c3471065 0xb324e5c5ab049e)) (q (w 0x273e0ec89cd81fe 0xff435082df1321 0x1cbc395872d09ce 0xfac159852a9323) (w 0x188c2f4886b09b2 0x1c7c1d488450c96 0x1cac273871d1322 0x24fa4c8c72d0e5e)))) (q (q (q (w 0x264438b49d1868e 0x29c28687148e2f 0x218c1f083cb0cfe 0x1424392831f108a) (w 0x1c5c38ac4bd0e3a 0x264624884cc8e2f 0x264e27383fd1325 0x274e397872d0e56)) (q (w 0x274c38f83a90fd5 0x1cb439584e70e3a 0xf1a38bc72f0e2e 0x1c5438b47eb863e) (w 0x1c5e4c9872e8e2b 0x228635088a10c65 0x26fa4c9c31f0795 0x26fe396851f08ae))) (q (q (w 0x13bc4d4823305fd 0x274e296852b09e2 0x1c544d9c3d71365 0xc44234893e8e2b) (w 0x4d404d83c893ab 0xfac06b80dd0d86 0x211432588630bd2 0xf5c38e49d78752)) (q (w 0xfec350871f13ae 0x1c5439188470812 0x26c4c949d78e56 0x1b0c28481350e4a) (w 0x17a41f6896101ae 0xd3c422864b10c6 0x26cc4e4871d0e4e 0xfec38f84090d42)))))))) (q (q (q (q (q (q (q (w 0x1a8638a89d7097a 0x21143f689bf13ad 0x1c92350c6a10e52 0x100418b46c38a06) (w 0x123c1bd899e8e2b 0x2ac1e647258912 0x12942444727875a 0x267e16d83009327)) (q (w 0xb24166808f04dd 0x153c2c281c49367 0x211431184d4937f 0x27661fc892493af) (w 0x276e350871f0e46 0x263a4eec455088d 0xea43f543a5874a 0x1b0c4c7c6510fd7))) (q (q (w 0x1cac4ed83d90e3a 0x28409546c38d42 0x1b6028806c93b7 0x1b0a4efc4ad0a69) (w 0x1bb2350c6a10a02 0xb7c41546c38696 0x20ae0fa81da8ddb 0x135a4f0c35f0e49)) (q (w 0xe4a4f1c4ed04a6 0xd644c949e586c6 0x116c0bd844486b3 0x279e26882929327) (w 0x13124f4c0b3025d 0x272418b49eb86ee 0x27be198839493db 0x1c2a4f8c0b30fd1)))) (q (q (q (w 0x27ac49f470b86ee 0x1c2e385892093e7 0x110a4fac59d04b9 0x70c24149f7867e) (w 0x27e619683948387 0xf1a4fdc3a90791 0x139c4be49fd8752 0x27fe1a0839492fb)) (q (w 0x1a8438d84070d3e 0x280627388588d3f 0x23c2501c0c10269 0x220c1e648f18ffe) (w 0x19444fe4a0587d2 0x1cb4490897c8ca3 0x1a8438d83d90662 0x194438e43318e46))) (q (q (w 0x19041bd83190662 0x1a8438d840d0622 0xcc634f872f0e3e 0x1cb22d8c5b10575) (w 0x1c8c1fc89250e2e 0x25a445043318662 0x12f434f83e10cfe 0x2542198c3310e56)) (q (w 0x1c741c783a90696 0x1c6c42383d70682 0x1cac19887230d42 0xf7c42346518e3e) (w 0x19444ff84bc8cff 0xcc41fd86a10e36 0x19fa25ec6c10663 0x12f419887030e46))))) (q (q (q (q (w 0x12f62d582948663 0x14d2328c37b0989 0x2ec09c469f83f6 0x13c427789a88d43) (w 0x50409b86c48d83 0x1c5e0e982cc8e07 0xb4238dc0f30dcd 0x1240ab471f83aa)) (q (w 0x1cb64b484fe8e47 0x2042397c2e90e91 0xb7c29648118926 0x1c6e07a871a9143) (w 0x153a4a8c2e30601 0x154a4b4c223044a 0xc5a4bec0e501ce 0x8940af49a9880e))) (q (q (w 0x9f41684a078446 0x2c3734a09859a 0x282e003873d001a 0xb32226c44d0431) (w 0x65c10f4a0d83aa 0xac10f4a0f920e 0x284e16d8a009423 0x145250ac0f7026d)) (q (w 0xf1a50bc42709c6 0x1b9a50cc3ef1106 0xd9250dc109020a 0x2876247848b06ee) (w 0xb2a505c73d1415 0xdd44934a1f84d6 0x256a493c393072a 0x6b401c4a21880e)))) (q (q (q (w 0x1fba01cc06f00e2 0x65a3f7c22b08ae 0x23c1644a2388a2 0x7dc264408f859a) (w 0x374209812c944b 0x28a612c84d6944f 0x1322515c28104dd 0x5d410f4a2d8472)) (q (w 0x1114102847e945f 0x186c404860b097e 0x239c1814a318a6e 0x28ce42e830491cf) (w 0xc0251ac08b02b1 0x217629b82d910ba 0x232a51bc0c31101 0x74c4e34a3983ca))) (q (q (w 0x55c0aa821e9477 0x21760a3885c947b 0x20ae247882b0911 0x4da51fc0c30269) (w 0xd7c2474a418216 0x6040bc88ca9487 0x291e12c84d8948b 0x1362524c5850a9d)) (q (w 0x16641064a4b8c42 0x293e12c8290949b 0x232a2c8c5910419 0xa42528c30d085a) (w 0x146a529c5b90b42 0x7f425b462f8c5e 0xc00480ca94ab 0x295e1a183948197)))))) (q (q (q (q (q (w 0xb7415b4a59927e 0x237c37c42dd84a2 0x213441d81370112 0x296e207883b0272) (w 0x20ec06280c11259 0x297e41d8a5d8272 0x29863d284e70f51 0x211a531c32b108d)) (q (w 0x18c44db4a6593fe 0x299e174852c8c63 0x25ae26488b112d5 0xd6a1a1c3430671) (w 0x296c1ca83930682 0xce21adc857109a 0x3d409b4a5b8682 0x1146228821e94d3))) (q (q (w 0x1312535c41d09ad 0xddc2474a6d88de 0xc7c1c54a6f8916 0x165e2cb821294e3) (w 0xf22539c0690ff9 0x3dc09a4a758166 0x1b2c06d86a894ef 0x36c35b4a798e9a)) (q (w 0x122a53dc75b0db2 0x15143ec44a7894e 0x122c52a82cc94fb 0x243429c4a5594de) (w 0x163a53fc2db121b 0x17c2540c1c50aa6 0x2a0e3dc800b000e 0x862542c1070b05)))) (q (q (q (w 0x1c543c15702aa 0x4241664a898016 0x2a260068a889517 0x1762546c1cb0435) (w 0x3436980070016 0x13ec29a4a8f8da6 0x2a4e14182c89523 0x6960d581a50431)) (q (w 0x12a617984a91521 0x238a54ac2f31365 0x28b254bc21f039a 0x24141664a2d895a) (w 0x9ec5494a998396 0x2a6e25184c69527 0x4da1c3c34f070d 0x41451f4a9d9216))) (q (q (w 0x2a7e4898782947f 0x2a8633a84e70ce1 0x1cfa551c4f50a69 0xd341a24aa5883a) (w 0xdec259434586a2 0x2a9e0ea8a1c869b 0x123a554c0270271 0x142450b4aab83aa)) (q (w 0x2abe188840c955b 0x138c0ea8509084d 0x2ac650f8091011e 0x14d2559c4930dad) (w 0x2ad6142834d869a 0x142c1dcc3f30771 0x62410e43f389c6 0x74c0ab8a8f156f))))) (q (q (q (q (w 0x85a55cc21b0396 0xbfa0c4c23b0312 0x9c10e4a5394a6 0x2af622b84be9577) (w 0x11bc2664abf8456 0x13e41778534899b 0x2b0e369867e9583 0x1b12562c4a30a69)) (q (w 0x22b436a4ac78a0e 0x2b2e1a783ec9593 0x16b4107803b0575 0x11fa566c1bf0fe6) (w 0xd7c1c94acf837e 0x1074405864e95a3 0x2b4e0fe84c89017 0x256a56ac34f0fa5))) (q (q (w 0x6a410e4ad78622 0xc4452c4ad9835e 0xc441b4839294b3 0x2b7623884ca95b7) (w 0x28d24edc13d13b5 0x2b7e16582cd03a6 0x2472570c0690e69 0x10d447f4ae387ae)) (q (w 0x240621a890091ff 0xd6a214c4350851 0x10e425a435b877e 0x288e0158a22896b) (w 0x222a260c53d0981 0x14ec2d9488b801a 0x246e29e891a8b67 0x27ea53ac41714e9)))) (q (q (q (w 0x10444b049fb881e 0x1c1e208870692c3 0x25c24d6c4131359 0x104c41249718832) (w 0x1fae20887ea904b 0x2542393c4170e4d 0x105c4f449518a76 0x29460a98a5093d3)) (q (w 0x2afa254c16d0951 0x10444c74abf8a82 0x2a060a78a80931f 0x2532406c5411019) (w 0x10544dd494d8a76 0x15d620c85749377 0x281250cc40f1431 0x10c43604a05881e))) (q (q (w 0x29160a68a448d83 0x262a400c53b1001 0x150c4af498b8a86 0x27f620789fc92bf) (w 0x26da135c26b1561 0x2451d49b78a82 0x205e2a288169477 0x29fa4d8c4111361)) (q (w 0x15143f74a7f8a7e 0x2ac60fa84b28fdf 0x1ae2a6856300d5 0x158e22784df11d9) (w 0x2b9602583f506d1 0x2632573c41d0889 0x7d40ef498d8006 0x230a574c485009a))))))) (q (q (q (q (q (q (w 0xc7c22348c38622 0x2bb60ba821c95d7 0x131a577c5f70841 0x1f2a578c4370872) (w 0x11da579c787063e 0x3cc50148c39186 0xe5456d833895eb 0x2be6026839295ef)) (q (w 0xe4c18c834b1431 0x2bee024821a9433 0x2bf63e584570fbd 0x76a05dc0bb0269) (w 0x76e2458489009a 0x2bfe06080c51479 0x2c062458a6f096d 0x2c0e3e384570fb5))) (q (q (w 0x2c163e184570fa1 0x18aa583c00d1479 0x1ef4003800b001a 0x1e5427387989613) (w 0x2c361a784829617 0x14aa587c0890225 0xb2a295c9ad1082 0xea426a48418112)) (q (w 0x2c4e27d89de9623 0x1f0258ac4071245 0x2c5e3de87b909ce 0x18ac42184e71505) (w 0x2c5c003800b001a 0x2c006815a9507 0x222a58cc435000e 0x340aa4b1b84c2)))) (q (q (q (w 0x1f6427387d4963b 0x2c860f289be963f 0x1d1a2dac57d0b69 0x233c36d4b2389ce) (w 0x124c43d8740964b 0x64c4764b278922 0x2cae01583949653 0x2c92596c2e91235)) (q (w 0x86a592c50d0a0e 0x9a41644b2f847e 0x2cce55d85d89663 0xd3255ac16d1569) (w 0x7ec54844fb89f6 0x7ec2454b3589f6 0x230c2654b379602 0x14ec31f85b29187))) (q (q (w 0x2ce618f86ca8c7f 0xb2a59dc2590525 0x224c1c94b3d85de 0x24c44a083d7167f) (w 0xe5434249418d1a 0xe4a5a0c687082a 0x2d162408b438696 0x1a3418b83411681)) (q (w 0x24a41c74b4187f2 0x1a3418b8b410652 0x28ca494c94107f2 0xf5c42349418a6e) (w 0xfe449186869683 0x24a43428931082a 0x16fc17f49298d1a 0x2c006867c8b7f))))) (q (q (q (q (w 0x24c634680070d1a 0x340058007001d 0x72c0474b478f62 0x3400381569693) (w 0x2c00386f09697 0x1cd25a6c77b001a 0x1ab25a7c77d02fe 0x10743cf4b5181b6)) (q (w 0x2d460748b5096a7 0x2d5605980a10d0d 0x86a125c17f0495 0x1a6a5abc00303be) (w 0x1b2a5acc0e301d2 0x1a925adc4110826 0x28c39b4b5d81ba 0x1a3a5afcb550d02))) (q (q (w 0x17ba5b0c17f0142 0x1eb4005800d000e 0x2936526853896c7 0x2d963a3817f0f91) (w 0x28e25b3c0b30529 0x28e6108820d007a 0xc0a5b4c59105fd 0x50c1804b6b8456)) (q (w 0x2dbe12b829696db 0xadc15c8041038d 0x291e1d48a4696e3 0xe2418f834f0f85) (w 0x13fc3e94b738716 0x1cb629f872c96eb 0x2dde2a285430fad 0x1aaa5bcc493159d)))) (q (q (q (w 0x2df63c68b7b9442 0x1c403781ad048d 0x1a3c0a186d496ff 0xba429f852a9703) (w 0x16c62d883ec8a57 0x7fe0ff81fb00e1 0x1b325c1c53f0a59 0x184424f4b8580ae)) (q (w 0x18461718982893f 0x7224c1ca150d99 0x2e1e1068211007a 0x12fa5c4c01b0309) (w 0x160a5c5c51b0a4a 0xbbc37a4b8d81e6 0x2c2c5144b8f85e6 0x182c23f4b918f2a))) (q (q (w 0x2e560c7821c9727 0x2e5e11e82390de9 0x86a4dcc9b90729 0xd742464b998442) (w 0xd7c41d435d894a 0x27fc18b448d90aa 0x215441d878d12e6 0x2dee0a08b7a9737)) (q (w 0x16e45b683010d0e 0x14fc3c68b9b0ffe 0x2e6e3a786cd05b6 0x50c343878d16f5) (w 0x2e762dc84fe96f7 0x2e7e10f8b2b141d 0x4dc47280d711dd 0x88455d48ef8272)))))) (q (q (q (q (q (w 0x16e40eb883909fe 0x4dc2d688e50112 0x1d3c16d88ef0272 0x12441c48ef9736) (w 0x22454e88e5004e 0x2e6c4778139026e 0x21fc59d48ef8a12 0x4e409b809b01ae)) (q (w 0x1e5412c887f85b6 0x2e6c3a7873711de 0x2a760ba821891df 0x1e625cdc0af0a8d) (w 0x2e8e4778ba18812 0x213e477884f0f31 0x1e3a5d2c543130d 0x23dc15d4ba78a12))) (q (q (w 0x15bc2d689db1282 0xb6406d82fd0b72 0x1b341108ba10d56 0x6d454e42fd8e6e) (w 0x156415d829511ef 0x15c62b88573107a 0x15c44ed8aed10b9 0x2e8c35582d901b6)) (q (w 0x213c3438b5f05fa 0x1b3447787370e9e 0x13ce1de84f285fb 0xa422b8c5810a9d) (w 0xfec41d484f82ea 0x250623784ca90bb 0x276e16c84090d55 0xbf63668b7b05f9)))) (q (q (q (w 0xada5d0c5c30601 0x16ba47bca4f11ee 0x32c08a4ba984b2 0x4e409b808907c2) (w 0x1e643c6884707f6 0xbf65d182fd11de 0x23be2dc85ad0bf9 0x27725d1c17f11a9)) (q (w 0xcf423249dd8632 0x13fa5d5c4450892 0x10844c94bad8456 0x151c2a9854f0bea) (w 0xa540de81b7002a 0x1fcc2d085f9041a 0x16e412c825104ae 0x14fc27f8a530b7e))) (q (q (w 0x1e4a5d7c17f05b6 0x1e34110822b12d6 0x17dc0de855492d7 0x107c15b817d00f2) (w 0x9645278b3b0bfa 0x1bcc3b287951722 0x16842d688b9174e 0x25ac5d784ff0b72)) (q (w 0x11e43b2878b0de6 0x1c743cc82db0f2e 0x2e463a7873705fa 0x19222c8c59109fd) (w 0x884458c4c91162 0x5fc41787930b22 0x1e440df87990f1a 0x12640b98ace905f))))) (q (q (q (q (w 0x151c2a9854f0bea 0xadc16e825904ae 0x5dc2d688b3159a 0x13fc2c885b902fa) (w 0x1322566c1bf05b6 0x8ac3c989d50c92 0x20bc3c78acd0442 0x1e2c3b28b910f22)) (q (w 0x1c7439b86f30f1a 0x19263a782fd0f32 0x112422e8385064d 0x17d42e88421088a) (w 0x151c2a985550a9e 0x16842fc8295002a 0x6dc12c825104ae 0x294c2df85b9037a))) (q (q (w 0x14fc39684ff0b22 0x235a128c17f05b6 0x164c41e82b704b2 0x1d941284385841a) (w 0x11e43cc86f30f16 0x145c39b88d512d6 0xe1616d838484a3 0x1994492837d00e1)) (q (w 0x1c63c682210452 0x6fc0388ba30709 0x192428b82510f22 0x1e6417e871d0e6e) (w 0x21f414840718e9e 0xe160bb829084a3 0x2e6a22ec1bf0f21 0x6fc48645918152)))) (q (q (q (w 0x155457789928b27 0x249212bc2571192 0x2a6c3c945bf880e 0x135c27984da8c93) (w 0x15fc314841f09e7 0x1922396c54f0aae 0x111c110845508ae 0x192600a801d0422)) (q (w 0x57c20f84e909ad 0x1742a9482f8bea 0x128c264487d80c6 0x884115879311af) (w 0x95c3248294921b 0x6dc3f985a10bf2 0xbfc5b485b9037a 0x1e2c3b28791121a))) (q (q (w 0x95e0bf85430de6 0x1e340398349108d 0x2da411082290cca 0x5fc2a18257037e) (w 0x944486845c84af 0x96412b425194a6 0x276c0bf854304a2 0x1c43cb854904af)) (q (w 0x1d3c39b82fd0e3a 0x154c41788c488bb 0xadc03c81bd036e 0x16b445c82930572) (w 0x243417f85b90b42 0x1bcc3c587650f22 0x9440bb817d04ae 0x223426542518a86))))))))) (q (q (q (q (q (q (q (q (w 0x88411587930a93 0xadc2d685b905fe 0x1e3422e8251037e 0x1e5c12b878f0a86) (w 0x1cdc17e871d00e2 0x2d7c36642518e9e 0x1d3c4ed825084af 0x2441f9425180e2)) (q (w 0x1e3433f409189c6 0x1bd2038c25100e2 0x107426d425188e2 0xfce0c3821c85fb) (w 0x128222ec9b50941 0x11a4265464986e2 0x2236487840a8fe7 0x107432586070905))) (q (q (w 0x24363018baa9173 0x21ac2d9490f8aae 0x14343ca83010b76 0x1d3c3cc82db0a7e) (w 0x1c428380710f2e 0x150c4ed830092d7 0x1e5c2a187ff0b72 0xc5a4dac96b0e9e)) (q (w 0x141c03849db88e6 0x1e3449349b5936a 0x25ac1fd89b5109a 0x26d62e1830492d7) (w 0x1d3c16d863f11b5 0xf8434348db80e2 0x1aac18b8a53828e 0x2a6e3c683fd07f2)))) (q (q (q (w 0x1c428388db0f2d 0x34c03748db8f32 0x211c52986aa959b 0x25ac3c688db0812) (w 0x2dec35086cc91b7 0x47401c839494a7 0x51c33286ab026e 0x213452986870296)) (q (w 0x236c5bd86cd1536 0x83a01cc96b00e2 0xea4470411d80b6 0x97e2cf825e91b7) (w 0x3c22cfc1d31399 0x1d0a078c54d0ad2 0xf324b5ca0b08e2 0xcc24e6c3070616))) (q (q (w 0x8840ba8209043a 0x54403f825e94a7 0x2cc433863884bf 0xbae2da82ea90cf) (w 0x23aa2dac2e90d51 0x1940784a9b863e 0xea44d640f180be 0x234e3ff88d2959f)) (q (w 0x90e23882430995 0x19e2570cae10d89 0x2da61df8b5f014e 0x28c5c8c069025d) (w 0x2e8e11587e69737 0x44a5a5c00b1695 0x21a25d3c00d0016 0xc7c405486982fe))))) (q (q (q (q (w 0x3743d14bab82fe 0x2d2c1684baf8d6e 0x2042a34bb19116 0x1841c083ed07d2) (w 0x38c354408180ce 0x10bc28c43818eee 0x2cc39c4bb38866 0x15745134bb58f12)) (q (w 0xc0028112976f 0x2c58d8b3c9773 0x2ef603f887c9777 0x261e2a1822b130d) (w 0xa5a5dfc4730995 0x15145d145958b2a 0x2bae0bf8aea9747 0x2a3a5e0c31f0891))) (q (q (w 0x1e025e1c2f105da 0x1bd25e2c77f0926 0x342f94bc785da 0x136a5e4c00b000e) (w 0x154a5e5c2590752 0xfaa075c0eb01da 0x3b61d489fb0246 0x2b9a5e6c1f11695)) (q (w 0x3742ba4bcf82fe 0x1fd43af4575869e 0x1f325e8c7570eb6 0x1b7a5e9c75b037e) (w 0x1be25eac761104a 0x36006800b000e 0x2f225ebc0a30d2d 0xc7c3e24bc98f6a)))) (q (q (q (w 0x363ce800c97b3 0x29e63428a791295 0x20aa5e2cbc50f0d 0x128c0ed4bdb86be) (w 0x2f565ea87a883b7 0x2f763b080e90f51 0x2f7e3ec894d0fa9 0x2f863b081bf0fa5)) (q (w 0x2c725efcbdf0fad 0xd3258ec00b000e 0xa04138469f8d3e 0x2f9623584ca97c7) (w 0x29aa0cac02b0329 0x2f9e3ea87cd163e 0x280a0ffc1ff0961 0xdd457244b1820e))) (q (q (w 0x2da61468b6895cb 0x2ad2538c41514e1 0x10441c342838506 0x22e0458840870f) (w 0x2c4a420c5411579 0x53c4df4ab582da 0x2af60a78b20937f 0x2e6a501c1051405)) (q (w 0x4fc2ba4b13882a 0x1176218845c827f 0x23222bac40f16e5 0x106453948c982a2) (w 0x2c8620a8baa94e7 0x202076c40f01d9 0x15144e940818822 0x274e1898ad6881f)))))) (q (q (q (q (q (w 0x22c2565c4111595 0x3040ab48b195e2 0x2f9c3e24ad7818a 0xeec1b34af18fae) (w 0x1f5c58f851c96e7 0x2eae0ac82d09737 0x1e8a5f3c10d026d 0x7d45a54be99082)) (q (w 0xffe0b883fe97d7 0x258a59ccb390da9 0x38c35e4bed8146 0x191c4a68afc97df) (w 0x1b6409e86b697e3 0x2fd61fc895a97e7 0x27ec5fbc31f0f3d 0x27fc1f24bf98796))) (q (q (w 0x27364e6876497f7 0x2ff635980e30f3d 0x186642086191309 0x27d25ffc26702b1) (w 0x2fc458149f58002 0x230c2644b038c8e 0x2c0e5818bde9187 0x1a3c3598bed0da9)) (q (w 0x230a5f8c78f0eae 0x2fcc3494ad395a6 0x300602289be97e7 0x300e16f80db0571) (w 0x2fa63cf8be90f4d 0x172a53cca790d95 0x1b3a2e5c6fd0ed6 0x2d2a602cb5916a2)))) (q (q (q (w 0x55c5804c078396 0x17bc3f785f29813 0x3036115820c9817 0x280e50188790be5) (w 0x2eea607c5130071 0x2eea608c2cd05e6 0x55a0e7cc11039e 0x2eee16682cb04ce)) (q (w 0x304608480ff0d35 0xb42205c0350815 0xb42609c1d504ce 0x35260ac15902ae) (w 0x54c26d4037806e 0xea417e4c1782a2 0x304c0ea8baa85fb 0x1b8637083169757))) (q (q (w 0x304e11e81870431 0x1b2a38bc7171775 0x2c3260cc6d71596 0x105c3c84c1b883a) (w 0x124c3024c1d8dae 0x1dda302c53716f2 0x2d6e5ad86cf0832 0x1b7a5bcc1ab0499)) (q (w 0x8ac22b860510ba 0x107436388a90db2 0x181660e84170db6 0xe4c4fc86e10e15) (w 0xe420b86d50c0a 0x141c448800317b6 0x215428685111202 0x238a302c9a7111e))))) (q (q (q (q (w 0xc302818f15a2 0x1862302c9a710aa 0x2c9442986198926 0x1b6436a822b10ba) (w 0x307428388a9082e 0x2f6e4d3888f0a22 0x146a60fc9a710b9 0x2c2c2498a310c6a)) (q (w 0x107422b8c1f10a6 0x2f6c46e878f0f26 0x141c454828d0a6e 0x223c288850d183a) (w 0xd1c4f94635934e 0xe4c42e870f111f 0x25cc28388910c6a 0x18d64d388550a22))) (q (q (w 0x1b6436a8b250c31 0x204230cc511082e 0x1e3c3c9841d08ae 0x2174429861911ba) (w 0x141c454828d0a6e 0x87c0da8511183a 0x18d40c7821d0442 0xffc0034619934e)) (q (w 0x18644fc823d0e1e 0x63c10f821d0396 0x141c28889730c6a 0x18144d388551122) (w 0x18164d3885515a2 0x106636984190ef5 0x301a30cc1430d09 0x18d610e821f0356)))) (q (q (q (w 0x1812408c2e91401 0xc52f46058a26 0x104c36a46058c0a 0x104c36f48dd8f3e) (w 0x104c3ce4a018f52 0x10445304a318da6 0x144c3024a5f953e 0x29860e982d08c0b)) (q (w 0x2f6e3d184130db1 0x185c3168b8b05fd 0x17fe2ff85f90b86 0x301e3c784170da9) (w 0x307e3c984170db1 0x201431683c10ac1 0x1b6c4568b25130a 0x17e44ba43c1882e))) (q (q (w 0x26dc1c7863d0632 0x1fb428d4561883a 0x15841a589590c12 0xf043ca8b0b083a) (w 0x22a422b885d10a6 0x215429b8c1d0a0e 0xf0660f8c070a1a 0x23b41e0885d13c1)) (q (w 0xf0642a883b0a1a 0x1b5a1ddc3bb07ed 0x12da2b0c7a10826 0x104c36d45f987f6) (w 0x144c1e044138f4a 0x22d436188048783 0x1ee43d88b17083a 0x1e5c20a87848c13))))))) (q (q (q (q (q (q (w 0x124c4a985268d87 0x3c2f785f109ce 0x14dc42185f30c56 0x22d625883c0900b) (w 0x201408583610775 0x27841e08605116a 0x144c28688ed07f6 0x24dc52083c0900b)) (q (w 0x144c4028605116a 0xb4401c48058a0e 0xe4c09d804d0542 0xf04402835b12ca) (w 0x144c40283c114ba 0xd6c289884c86b7 0x12344e8435b900a 0x25cc4488393123a))) (q (q (w 0xd6c42e83c19076 0x20161eb86e0891b 0x1c2e385843713e5 0xdec49f84370e1d) (w 0x1c3e1ca83291242 0x1c2a246c5130919 0x141c1c9835f111e 0x1b8242ec3fb06b6)) (q (w 0x215c1ad850713fe 0xc4449f488f90ba 0x22d61ca83430672 0x27944968af50819) (w 0xd6c30288b512ee 0xd6e42e888f091a 0x123621b84390989 0x24da1adc51306b5)))) (q (q (q (w 0x213430284b11482 0x21621adc35b10aa 0x10443c3460585d2 0x144c1ad485d8f52) (w 0x1aa420886ac86b7 0x1d3c20b86c68823 0xd6e288835a8e9f 0x1b12447c3571245)) (q (w 0xf0e1ad84170786 0x1ed43e086090f79 0x1826287888f0f5a 0xd6c36284170e6d) (w 0x24b620b86da916b 0x1d3c20b83c30db5 0x24b21e1c35b00e2 0x1d3e4298b0b09ce))) (q (q (w 0x248a12bcb6904ad 0x2b8a20cc3f90832 0x1ef418b492d891a 0xe3a49bc3d907ae) (w 0x23b44d583d10c12 0xfec1ec892d0a1e 0x1066285841907f2 0xff435584170d35)) (q (w 0x14dc28e44178832 0x114c127884e8c13 0x146c1e1845505a2 0x22cc3f68481036a) (w 0x191431e86430b56 0xfd460f84930a4e 0x108c60e89d50696 0x1d3c1958945071e))))) (q (q (q (q (w 0xd6c29b88a90a2a 0x21541fd8853116a 0x10641fc8891062e 0x106444883f9124a) (w 0x21541fd83c086b7 0xba431943c18832 0x245c49486370b86 0xf0460f853712b6)) (q (w 0x22441fd885307f2 0x142460388a9082e 0xd6c280841906b6 0x20ec4f7870e86b7) (w 0xf061ad8a3116b6 0xca61ca8329108d 0x20ec5188b5b0782 0x18bc4db43c186b6))) (q (q (w 0xf0e22b853709ce 0x20ec1e183291401 0xd6c2b08a3116b6 0x104c45283c117b6) (w 0xd6c41d850f11ba 0x2d6c1ac89228653 0xd6c41d84291462 0x211c44987248783)) (q (w 0x10a41eb835b1462 0xd6c41d83290782 0x14141ad883b0a16 0x1812194c35b1076) (w 0xa421adc85d14be 0x2f9c3b043c182fe 0xf0e194889b05d2 0x4e2209c1490ca9)))) (q (q (q (w 0x51c1ad4417818e 0xba40a3885886b7 0x24743e08b170d62 0x24dc28583fd07f6) (w 0x10661ed892907f2 0x101c208850b06b5 0x24bc29888471246 0xd6e1ed89290832)) (q (w 0x2132208c2530521 0xd6e1ad8935123a 0x1e1a20cc9351239 0x52c32b4429882a) (w 0xf043e24527828e 0xf441ca43c18e86 0x14c659f835a87a3 0x4dc2b0cae50725))) (q (q (w 0x104c33b46058652 0xe541e981388827 0x30221e9c35b0652 0x215c298462f82c6) (w 0x28d409a463387a6 0xfd41b084e31046 0x10ec21a839307e2 0x2c5c31843298652)) (q (w 0x1ed43d883290f72 0x10d429b848d1356 0x21b43e087bd062a 0xf9c1e983e506b6) (w 0x2132194c5310c66 0xca21adc32907ae 0xf845fd83d387ae 0xd6e1ad83f18652)))))) (q (q (q (q (q (w 0x1e62298c15b0c5d 0x105435444298852 0x7e402a462f8d56 0x172a02ac06f00e6) (w 0x245c24d849d08c2 0x147c248898b127a 0x16f443587ed0a5a 0x10cc27784f10b76)) (q (w 0x24a40a3885912aa 0xcec29b83e10a12 0xff431786c30652 0x18bc1e183d306b6) (w 0xd6c1e9842907fa 0x1e5420a87828653 0x190c3f686088787 0xff431782e90b66))) (q (q (w 0xf4c36184e706b6 0xf4c21483290786 0x1ca2194c35b07f6 0xfc4194435b8782) (w 0xf0624984808653 0x238c0ef81671445 0x21341ef8b3e8787 0xf4e19483d910ae)) (q (w 0xca41ef83d90831 0xfc61e986050653 0xfc41e98ad10651 0x41408485f28653) (w 0xfc60e98a0e87a7 0xc5a20ac5011365 0x169c09b44198f6a 0x126e18689888853)))) (q (q (q (w 0x1a92209c5270825 0x1ffa24ec683028e 0x14ec3ec45278652 0x2fbc3d445378a82) (w 0x181619489968b97 0x182629d853d0fad 0x18be0a281410cad 0x1b3c36589b10dad)) (q (w 0xca407483ea8c63 0x18de0a586788c67 0x1fe2321c0d71595 0x51c35646458652) (w 0x50435646c38d12 0x50c33b470f8d9e 0xca40bf85968e4b 0x1ca61bd89208b2f))) (q (q (w 0x1b623a7c17b0529 0x14dc3ef47f99566 0x1c960a087248fff 0x29fa41dc34f12b1) (w 0x514331484d8652 0x150c3c2484f8d96 0x21562a187a690a7 0x1fca42bc23f0439)) (q (w 0x52433347f3847e 0x217611582fe90b3 0xae2436c9750da9 0xca43f3489196b2) (w 0x14fc2a187de8fcf 0x51c2bb867c914b 0x185460881369153 0x1a6a454c1211152))))) (q (q (q (q (w 0x22a2459c679028e 0x22ca454ca3f082e 0x16d43c348b38e4a 0x22d60a086bc8b6b) (w 0x1ea2304c6090ffd 0x26b436547ff8a7e 0x26b436b48dd8d52 0xfa446e834f0d6a)) (q (w 0x1a42cb48dd8652 0x19ac0bf865c922f 0x9940e5888a9253 0x872496c2cd0596) (w 0x3ec543492f8326 0x8f455b493581fe 0x3fc07d86f0926f 0x24fe29f8a7c927b))) (q (q (w 0x21ea4a9c1d302ad 0x1b5243dc37b06ea 0x1d0a4c4c17f16c2 0x1b624cbc7c502fe) (w 0x245e3e28743122e 0x2e42422c3291089 0x2e92430c32910c2 0x52432c49d18652)) (q (w 0x2e6418249e58d36 0x253e194894e93df 0x2792437c86f108d 0x2a7c3c2462f8c5e) (w 0x4ae194812a93cb 0xf1a097c329025d 0xca409643c78652 0x4c61948130825b)))) (q (q (q (w 0xfaa1f6c32907d9 0xca41f443eb8652 0xf2e19483ca87d3 0xf221e6c3290799) (w 0xca41f743c98652 0xe26194838887df 0xe321c5c3290715 0xca43fe438d8652)) (q (w 0x170619485c08ffb 0x258a4a6c3291299 0xca440c49638652 0x171619485c49033) (w 0x201a4cac3291329 0xca440048078652 0x14e619485389003 0x1fda325c3290c95))) (q (q (w 0xca432747f78652 0x25b6194896c8c9f 0x259a15ec3290579 0xca437649678652) (w 0xcc619483308ddb 0x275a405c3291015 0xca440649d78652 0x18fe194863e901b)) (q (w 0x16c22d7c3290b5d 0xca42c945b18652 0x22e619488b88b27 0x21a2500c3291499) (w 0xca452948698652 0x172619485c89447 0x2e8a4c3c329130d 0xca45d44a318652)))))))) (q (q (q (q (q (q (q (w 0x294e1948b02949b 0x2f7a478c32911e1 0xca45fc4a5d8652 0x29f61948bf094bf) (w 0x191a53fc32917d9 0xca44e646478652 0x234e19488d2939b 0x2e423fdc3290ff5)) (q (w 0x2edc3fb43298652 0x14fc3228960950f 0xe4c1bb899c953f 0x14fc3ee4ab38992) (w 0x249429089ea95c7 0x2b8c3dc867e93d7 0x2b9610d833095c7 0x1b12581c5e30795))) (q (q (w 0x1e6212bcb5f04ae 0x194c1e34b178a7e 0x1f02329caf30f96 0x140457147c18a7e) (w 0x16c607185b095e7 0x1e42592c8650799 0x2d722bac34f0aea 0x19923f4c12b0fd2)) (q (w 0x2e9c5d84b3f970a 0x1f7417486b896b7 0x2d8606d812c96bb 0x4aa512c4ad1449) (w 0x1de04e80cf00ee 0x154c0af82d505fd 0x5dc0be81b7037a 0x170c2cc8211041e)))) (q (q (q (w 0x2e405b85f0813b 0x2e462bc8538970b 0x288435c4b998262 0x19c43dc81491747) (w 0x14e42e182fe974b 0x2e140238acc974f 0x2b365d281370272 0x2b3436d81411745)) (q (w 0x149c2dc4acd8f72 0x2e8e1108ba6970b 0x17225d2c86b0c95 0x9c10b8ba9836a) (w 0x2243ae80d70be2 0x1b6c09c8a15026e 0x1a540a386b90286 0xbe417d8221159a))) (q (q (w 0x8ac45887d4842f 0x85e11082170e56 0x16e427f8a150eb9 0x1b6c0a386b90a4e) (w 0x14fc56686950286 0xbec20487dc85f7 0x2b3434a81470d72 0x13c0374217842e)) (q (w 0x1ae44d48349042e 0x1a540a58671028e 0xaf210bc7b9159a 0x2242f842fb837e) (w 0x2ec616987e6959b 0x15cc5dbc55916cd 0x25161a0894497b7 0x204a116c22d0fc5))))) (q (q (q (q (w 0x2efc55947e3831e 0x176e2ed851c977f 0x253a5efc1d5141d 0xea41f74be78752) (w 0x2fbe56186dc97db 0x27aa5f8c41d0fa1 0xe4c452893f0f82 0x107424487d293d7)) (q (w 0x1f2c47684550ca6 0x1ffc49d84c50752 0x2bcc267891d06f6 0x24941ec8b1707be) (w 0x27ac49f87c1114a 0x1f0445283df1126 0xdd41b246538a7e 0x2c0038b068f83))) (q (q (w 0x1ffe2a187da8017 0x22961cf83a909c6 0x77a20cc5450831 0x298c1ca41df95f2) (w 0x27ae5368978927f 0x1d6a47fc8ff0915 0xf7c5bb4a6384b2 0x2be62a187d094db)) (q (w 0xcc2583c5431611 0x211c3294b09843e 0xe524ffc48d13fe 0x12345324b17804a) (w 0x1064189867e94cb 0x194c20289ff16ee 0x2dde2f58aca93ff 0x1ffa5fcc92515f1)))) (q (q (q (w 0x24943e447ff95c6 0x24045564ae38a86 0x29c3a34aad89c6 0xaea603c5430d2e) (w 0xfa20f6c1ed03ce 0xea415dc5dd0bd2 0xfec42a834f0fd6 0x194c4918ae3110e)) (q (w 0x2b8e57c89ff10a6 0x5c40b5816f160d 0x2c1e2a1874695f3 0x27ec2f285ab052a) (w 0x21542888175180e 0xd0444383fb08a6 0x248c4ad8423068e 0x10144f68ae3062e))) (q (q (w 0x2b8e3ff865315f2 0x220c3f54c09924a 0xd3c1d487ad07d2 0x1e343d8879d1276) (w 0xfec60484390ef6 0xf643ff89ff0ca6 0x1eb6329840515c6 0x1eb44198437108d)) (q (w 0x1eb657183df0ca6 0x1eb22a1c5430f91 0x272c45247eb8a12 0x301c1e58a050bca) (w 0x221c42a850d160e 0x1ffc29784c48fff 0x1fac2138543063e 0x21545fc8887069e)))))) (q (q (q (q (q (w 0x2d041f089c9068e 0x2be442383fb080a 0x1eb42678af310a6 0x10622a1c9ff0ca6) (w 0x194c2a18a6d080a 0x150e40983308833 0x73a329c52711f5 0x15c09641cf8212)) (q (w 0xfae1d483ea8f5b 0xf323f5c4190ff9 0x106429347ff8752 0x215620c860490a7) (w 0x8e4546488385a6 0x2840a18a32910f 0x23ee127864c914b 0x110a49dc1d513dd))) (q (q (w 0x28c1e4431d863a 0x27fe20c82bc9397 0x17a4536c4190c95 0x2b8e3108a6c951b) (w 0x206257cc4190fed 0x2fe612c8b078832 0x1aa603c1431295 0x39c0728325046a)) (q (w 0xf340978817060a 0x1ae0518143180e 0x14e211ac5e30799 0x2e942944c078b56) (w 0x304620c89d69813 0x178c57c4c1d883a 0x30860a086a8983f 0x18c2611c22b0ca5)))) (q (q (q (w 0x106436686db0752 0x15d62ba83888c63 0x26c2525ca4b0c95 0xe0c1e64c258752) (w 0x2ca2098c3ef0262 0x1f9a594c81304ca 0x17543274c278832 0x30ae20c89b49853)) (q (w 0x2cfe3668b3f0259 0x1ca4c1cb7b1305 0x15dc41c4b7b805e 0x50436688711046) (w 0x260c01c4c2d8072 0x51c61686869307 0x193a4c1c9830d56 0x2fc155461f8c3e))) (q (q (w 0x157457c40318062 0xbc45e342ab8256 0x30b63c68a20978f 0x193a617c22113a1) (w 0x14f46044c318c16 0x288c14a4c098926 0x30d616986049867 0x229261bc1fb11f1)) (q (w 0x26c51948a58456 0x1e5a519c9830272 0x229434383e30fde 0x10641158a330d9a) (w 0x1c7439b817f1306 0x21a620c88688d0f 0x1c744c1898711a9 0x260c32946878d0e))))) (q (q (q (q (w 0x28ce049826e914b 0x154261cc5451845 0xa5413a8c3b80f6 0x170c2d583010522) (w 0x194c29c82330462 0x30fe13a8550987b 0x26c620c13904ad 0x21142ac82951092)) (q (w 0x310e39b84190f1a 0x95a622c193043d 0x30b4623c09b14ee 0x25542d586ab052a) (w 0x1e6429385b90a72 0x1cdc4c184191886 0x13e41a64c2d80e2 0x8743434c4382da))) (q (q (w 0x1a1e1108c2d02ea 0x194a616c2571031 0x1a1e20c89830d0e 0x2742624c2d3184d) (w 0xa2429a4c4b9306 0x75447a428985de 0x1e4c3c68548989b 0x313e62582210d0e)) (q (w 0x27bc0da899908fd 0x149c32785b90c16 0x884627878f083a 0x1e544c184191896) (w 0x1a1c3c98c4d0f22 0x9442634c4b80e2 0x72c23f84911582 0x1c44c189ef036a)))) (q (q (q (w 0x193c30585270b72 0x94634387930832 0x16e412882210609 0x260c3c7841d0a4e) (w 0x1e5c28184190f22 0x1c43ca8c4d1896 0x2352128c6870f26 0x260c61744c7887a)) (q (w 0x203e293880e9583 0x2c2c56084cb08aa 0x1e4c263853b185f 0x94612887990d0e) (w 0x1112263c2211149 0x193c22a880915da 0x7543c884cb083a 0x1e5420c84c70436))) (q (q (w 0x1e3c343879300e2 0x884329425184a2 0x86c5608796914b 0x108c0ea88ed0a06) (w 0x20ca128c07104a2 0x2a5437a8ac188d6 0x128c03888ed0512 0xa2634387930846)) (q (w 0x131411084550fe1 0x13e43cb87f18992 0x139420c89830dea 0x1a1c3c984a30a6a) (w 0x23b4560842295db 0x1bd41778aec9583 0x1e4c5608aed80e2 0x1c414481d10d0e))))))) (q (q (q (q (q (q (w 0x131c26542898846 0x1e4c61787969583 0x140c20c82890d0e 0x6bc576428991da) (w 0x23d446b883303a2 0xa24343879300e2 0x203e585880e985f 0x88c528825b0521)) (q (w 0x11140308067044a 0x5fc2cb8273041a 0x1e5c23888890dea 0x1e4c39b8455101e) (w 0x16ac2cc87950d0e 0x1dd432788090a72 0x74456082510e3a 0x1a1c3c98071036a))) (q (q (w 0x11bc18b420d985e 0x1e3422a880f0f2e 0x132a237c6870f26 0x260c2378471914a) (w 0x29bc3438793185e 0xc5a106c289041a 0x12ac5e7878f08d2 0x131c26584c908aa)) (q (w 0x1a1c3c9878d0e6e 0x193c40487910f2a 0xa26128871d041a 0x203c5e788890f2d) (w 0x1e54343873708aa 0x94432788090e3a 0x8343c8828908e2 0x83634387931306)))) (q (q (q (w 0xa263438ac10f25 0x14d2237c9d10f2d 0x1fc42728b0b171e 0x12ac40744c79306) (w 0x119c3cb8317098e 0x1e34038846b08d2 0xa2422a86870f26 0x202440e844688cf)) (q (w 0xa2422a820d0c9e 0x119c3c7873702fe 0x83620c82510e3a 0x99449683b91559) (w 0x187a128c26b02d2 0x2adc41c4289869e 0x1bd45cb821b03a6 0x14d413584a304a2))) (q (q (w 0x14bc26442518f1a 0x83412884f7172e 0x1404343879300e2 0x260c4414251841a) (w 0x1fc2128c2510773 0x88426544479306 0xc5c239847088cf 0x13d43cb84470956)) (q (w 0x1e4c3c6898309ca 0x11c620c820d0d0e 0x1e3418b84731581 0x106461a853506f6) (w 0x11c44c186870f26 0x77416444718dea 0xbbc5768b3d03bb 0x834238816904ca))))) (q (q (q (q (w 0xb2a128c25100e2 0x301c14841dd83ba 0x1394223879688e3 0xbcc25689df1546) (w 0x834343879304a2 0x2552128c41900e2 0x1e6420c8983170a 0x11ce5be844784a2)) (q (w 0x259c3fe8bbd1031 0x12ae4a88305140e 0xec00b84f104bd 0x4bc14982950a36) (w 0x15bc2d087ed0256 0x2d7c25585b90b7a 0x260c3b286f30f16 0x83426782af0e6e))) (q (q (w 0x1c412887990832 0x1aaa255c79708aa 0x1c416580f7088e 0x29dc35543b98772) (w 0x26c29385b912aa 0x1b341dc824f1032 0x106439b89830956 0x11cc03882510f32)) (q (w 0x111e5c8812c8773 0x86c0ea85091185 0x8341dc8331110e 0x1c4343879304a2) (w 0x1aaa255cad90773 0x11cc4aa8295188e 0x16e439b817f1306 0x106429c85ab0a4e)))) (q (q (q (w 0x1c7403882510f32 0x1e4c235878f0956 0x83428083b90d0e 0x1c620c8983114a) (w 0x8344c1850108dd 0x132c3c9420d8442 0x1c610680710d0e 0x1b72106c4190a71)) (q (w 0xd3c1f74251910a 0x1cd43a083b98752 0x11be3a2846b8e72 0x1b3c36b83b90db5) (w 0x2cc59d44738d96 0x14b2255c5ed0b56 0xdd44ce44c7974a 0x106440f44f58726))) (q (q (w 0x1504479873e8a37 0x30a4383452d8e8e 0x16e4316895e8b7b 0x1c7c0138a348bdb) (w 0x1424472461f9026 0x4da343c1d31476 0x108c22946ab9436 0x237c09c47078a12)) (q (w 0x11462288a0e8e3b 0xe4c228804d0785 0xf0e38e86ab072a 0x4dc355c0890271) (w 0xe5c1b186e70e6f 0x11461e1871d08a2 0x11440eb86ab0dcd 0xf0e09b871d0786)))))) (q (q (q (q (q (w 0x114607182d90b91 0x1c450e864508dd 0x65c284850f089e 0x2ea41e1821f120e) (w 0x2439882d901c6 0x27ea322c7390832 0x14243a283a90576 0x1d0439a834f00e2)) (q (w 0x13942ed42bb8e72 0x10643a38a170796 0x269458645db80e2 0x1d141d4841d079a) (w 0x1cfc18f85db0a02 0x1c43a081b50576 0x30c046861f05a2 0x286c09d809b146a))) (q (q (w 0xf0c39a87390c8a 0x41c09b42bb8012 0x6d450742bb8576 0x290439c80e30b92) (w 0xb6420c82bb0dce 0x169c23745db8e62 0x1fdc3f385eb0e06 0x88422780d70216)) (q (w 0x4dc0248afb043e 0x176c284850f00e2 0x1b9c1e1841905b2 0x21e2227c7310576) (w 0x113c50d846f8d0e 0x239a15dc2bb0dce 0x35c351873105b2 0x1ce45bb87f6889f)))) (q (q (q (w 0x113c409810d0e82 0xf0c39a8419028e 0x2e4340813701ae 0x87c0da8abb0442) (w 0x4e435182bb004e 0xaee16c8c268173 0x2c0c3fb444f8292 0x307c1e545db863e)) (q (w 0x1cfc322c31f0c3f 0x2112343c0710a12 0x307c4fd46e78832 0x1c434387450e07) (w 0x1ce409c809b018e 0x1cd409b871b01f2 0x232a05cc0b90786 0x67c00981e904f2))) (q (q (w 0x3441828077019e 0xb6c2634013825e 0x33e0a0889480ef 0x135c272869f0435) (w 0x1f34422841d0c46 0x23b4025848f0832 0x2cc42f9824f0faa 0x6443e2808f0592)) (q (w 0x275a025c18f0e2e 0x1f543d183a9083a 0x139420c810f0f26 0xd342f985130a1a) (w 0x7540e581d30f9a 0x1c5c0c887c50096 0xbcc5e4404b831e 0x12e0c3804b05de))))) (q (q (q (q (w 0x107404a839f13ad 0x1c7c0e987cd0be6 0x275a068c7c505a2 0x10744058967078a) (w 0x35c1618b010f9a 0x280c36c814101a2 0x1e4c3eb87d5163e 0x1064283850d1202)) (q (w 0xbb414385130d6e 0x5d43da8b1b1792 0x1f14025818f030e 0x1b62068c9050322) (w 0x64635b81410272 0x67e068818f0e2d 0x9e607d80ff0be5 0x3440e5829f0591))) (q (q (w 0x1a1e02482c88787 0x1e4c3048be70fa9 0x1e8c28985070a1a 0x2c6c34385f3021e) (w 0x12c0c387b50786 0x63c0cf80d701a2 0x2bc2068c21f0097 0x211427d819f8c46)) (q (w 0x93c43b8219057e 0x2cd40cf88448787 0x87a343c813033f 0x59c1e18687057e) (w 0x122c0cf43c3849e 0x72c10c81f703f6 0x23b428383c31792 0x93c025850d0a22)))) (q (q (q (w 0x6420cfc41904c2 0x18b41808b9b05ea 0xb4c20c85270b72 0x13ea0c8c5070a1a) (w 0x72c0c88a5d0506 0xa9428380d103aa 0x12e025850d033e 0x16e4009c0130601)) (q (w 0x259c01d85670aba 0x50c3fe87f70a4e 0x1ecc382876f0db2 0xf4c53040d18832) (w 0x12c06080c50be6 0x67e28987928323 0x1b6420c814112cd 0x87c0c782790d6e))) (q (q (w 0x26c0c882d101ae 0xa7410f41918096 0x1ada0c8c04b0322 0x50c0a086931442) (w 0xa8c10e82210fce 0x106416986d90f6a 0x12c0c881d315ae 0x2fc068869284f3)) (q (w 0xa8416580890be6 0x12c0e98ad70136 0x120a025c19104f2 0x50435a40d19862) (w 0x9e64e886dc8323 0x194a1e1c4190c76 0xf8444943d38832 0x1d44387851a8acf)))))))))) (q (q (q (q (q (q (w 0x18ee28686c48a37 0xe4a343c1410d75 0x85c4f445678ace 0x1d6a38dc7450db6) (w 0xb2a3cac7a301d2 0x10ae28084dd0856 0x12d60fe85330969 0x164a26ec41901a1)) (q (w 0x96415e45938832 0xcbe1978452857b 0x1fda3ccc83f1805 0x217c59d47f18a7a) (w 0x203e05383cb0ffb 0x207e59d885b133d 0x27aa42dc4191401 0x2e4441244a5894a))) (q (q (w 0xae416a854e904b 0x232440c81290b22 0x217e20c85390abe 0xd8e1b181d7091d) (w 0x20ca43bc0a10ff5 0x204a419c8d7035e 0x21e60ea821b0346 0x221606a8349062d)) (q (w 0x92a444c1d91515 0x1a41c6424b88ae 0x239611c888a9197 0x1dfc3be82fd0ee9) (w 0x29ca473c7770f06 0x8ac26049058832 0x1ffe18f87fe8983 0xea43d28a6b0f41)))) (q (q (q (w 0x297c3bb44d989b2 0x267603486d492bf 0x122a4d2cba51235 0x1fb442249df83aa) (w 0x280e05383ca93d7 0x2a224bcc9f912f1 0x1e644b143f387e6 0x6560ca83948f33)) (q (w 0x1b2a4b1c419174d 0x308c3ea46198c32 0x286e0b68a94942f 0x12ca4edc9db0995) (w 0x132a259cab11436 0x31409d4a5d847e 0x4ea530c10d14bf 0x10e45f54a738116))) (q (q (w 0x129e0e884a69513 0x267a09ec13d14fd 0x15145b5499f8a7e 0x2a2e61b89de94ff) (w 0x248220ac5070829 0xc443944a95891a 0x2ac64c18b3e8e53 0x12ba40fc53f103d)) (q (w 0x18245cd44af8966 0x182611e8be48967 0x294a560c5411715 0x106418145378a6e) (w 0x23c62a088f08607 0x1da394c3150e51 0x145c29b40778a7e 0x14fe03483308a6f))))) (q (q (q (q (w 0x2c62215c42b09c5 0x97a271c2f305de 0x1e2212fc03b002e 0xe2e2ba838b17ee) (w 0x1b6436a8b39114d 0x1b722bac6cd0dba 0x2262529c6cf11b6 0x1366525862109b2)) (q (w 0x1ce225bc4b712fd 0x86a44cc6890142 0x374351497f839a 0x2b5656a87a895b3) (w 0x2bb636a87f50db9 0x1e02578cb590b91 0x1d82585c6d900d2 0x226e44d86a505d2))) (q (q (w 0xf1a472c23d11c9 0x2a242474b31863e 0x106415e4b3f8912 0x2dae2468a20857b) (w 0x1b525bbcbd90f01 0x1a3a5bec73f0166 0x2cc41e4873f014e 0xe7e1cf83c89663)) (q (w 0x2e1634d82d91121 0x2e2e11b823b151d 0x22ca5c7c2f51165 0x1b4c4244b918812) (w 0xf8c36e4b919722 0x2e5e36f86db0c7e 0x21406a83e31059 0x2e5c50f826b0116)))) (q (q (q (w 0x1b4c510869b05d2 0x2e2c55c80330dbe 0xcc51082f68067 0xce5c881670da6) (w 0x1b1420389231859 0x1b4c1658bbb049e 0x22cc07d84190012 0x2e2c039408b800a)) (q (w 0x69e1768bc3034e 0x9ae36682570bb5 0xbb45c581a70439 0x8c03941a79166) (w 0x167c04585d9043a 0x23c436e45db834e 0x22e0d3808a905b 0x13c163827f023d))) (q (q (w 0x1b52027c0ff03a6 0x143c2df827f905a 0x984362881904ae 0x8fc36c86d3049e) (w 0x20b62ed8b8b0832 0x2ae63fc84090dbd 0x143c197850307c9 0x12fc45684550daa)) (q (w 0x193c303861b08fe 0x22b636b84230c96 0x9fa5c8c8f10da9 0x22b436985bf0a12) (w 0xb240da82151572 0x22c02785d9105a 0x8fc5c586d90832 0x13e0d385db0442)))))) (q (q (q (q (w 0x204c362817508e1 0xb2420c824f04c2 0x13c41088f91716 0x22cc0d382af0406) (w 0x132424884c6809f 0x1b5c17489a50db2 0x212436f408b91f2 0x1a6c20c86d30116)) (q (w 0x5a4019408b809e 0x269436b4033809e 0x1b7c17486d90832 0x135c28188ce834f) (w 0x1b6c476864b0c42 0xb2420d824f04ca 0x80c0d388211602 0x8fc4248419055e))) (q (q (w 0x69e3698b8b046e 0x8840d382d312c5 0x22e027869b0116 0xb242ec8b29166d) (w 0x273c047823f1716 0xabc101882111f2 0x35404d8292834f 0x1764422802f0ab2)) (q (w 0x984131827b0d8a 0x11c604c8419049e 0xa243038b450d95 0x1fe436b84190c96) (w 0xcc5e181a70dbe 0x6d408186cf0116 0x167c23882c90596 0x13c04580331786)))) (q (q (q (w 0x8fc5bd893488e3 0x98c5998884898f 0x47c16588c700a6 0x264238823f098e) (w 0x2f0c2cf804f0da6 0x7fa029c0330116 0x72c0288201110e 0x69c0298b8b151e)) (q (w 0x14604580331786 0x106414584e5100d 0x310c14180538dba 0x35404d8818823f) (w 0x93c130827b0d8a 0x2f0c04c8419023e 0x9e0138812823f 0x23c54985d901aa))) (q (q (w 0x47c15782031042 0x167c369823f0816 0x14a08fc0991786 0x310c04c8281050a) (w 0x23e40b6834d11f2 0x14e5e1811f1162 0x2d242ec802f00d9 0x167c0298b8b151e)) (q (w 0xcc0458bc300a2 0x2bcc1284033809e 0x146174863e809f 0x1b5c293863d1659) (w 0x1b6429e89a90d36 0x14e36988470dbe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682832433320),(6,981883686357368922),(7,1053922586415644778),(9,3568508561318233504757196377244577747408437258),(19,1058448728514551943),(24,824251650810216583),(25,6899870500373311791134),(27,55616786497414924738887814),(28,14362820694),(37,1080966727188471920),(39,1134993976173936670),(40,68727597850653),(41,1080992566852435998),(42,918820095622463624),(53,255944015925117849386679486360004447275060946335424537),(56,14362787926),(59,8389492795),(64,7890714017833736402659123216531471),(71,103366643761299),(72,1099011914909237403),(78,589390329183402363656569190938310137233422),(92,100067303481398),(93,100615985512601),(94,118208171557017),(100,118209782210714),(101,963870386017198219),(103,1441222253462413341),(104,576519582752784426),(117,122407096840672632358789126),(118,104584701487575831710801951),(120,14955417426364607916704153666395979791),(128,707150362641645626),(142,11142189231282564972561),(149,1288047087694594070),(150,1288047087694594062),(151,1288047087694561294),(152,57496048109911269118111202800784588822),(153,10671538203),(158,10551929455767118389273),(159,34156102417216046910119953),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(185,194621209362531),(194,10847144907794660253702),(196,788223404620783751),(200,1053928081825472543),(202,1035941725427007655),(203,1035927981128999046),(206,7302553858654636807934968194465862),(207,131953677172822),(210,101716571013289),(216,132503567728809),(225,13355924648406880313355),(226,10994520702001000833034),(227,10994736874783114616842),(228,10994736881380184383498),(231,76472970648196653763518603),(237,76473450479738993033724076),(238,8633923006042299809964),(239,1053956124741828779),(246,1414190210337841178),(249,851278747542053002),(262,432),(267,16241279009),(275,13577348635934796931113),(278,11142342353119804121105),(282,1932092074401251350),(289,136905372278929),(292,131953275027600),(293,36574175471412439111032854),(299,963870386419859479),(302,11289668611578937106450),(303,282270278373146871829478203407),(309,529893348768790968095509962782),(310,1089973376620331187),(311,1089971177462849682),(312,1089973376486105234),(316,1116979572227964958),(319,1117019162029203486),(324,4722852930459380867114),(341,17594266632214),(349,32438814507037),(350,517946396431958042),(366,11585118260682304167978),(373,2515266397298923014271456770277404),(381,4722848400468722704410),(382,111829881547431942942285874),(385,175925887369248),(391,14647165200672710262850),(397,16617195862012035674647215093927985158),(398,13208337187768711700553),(403,12027664488512367419398),(404,10551893420373096783894),(407,8560329705973458714759),(408,1425454),(410,15503843463),(417,1049465171377447046),(418,2028466291749516073564784185065478),(422,9335151511563211866284),(426,12175328519691929477130),(428,1085496717980852429),(429,93700606493217123155705906),(430,1085496717511073962),(433,1058470171138973835),(435,8634062630277010899082),(444,112713566134408),(448,8043708243427744768027),(450,1396146124410445865),(451,12322906976431257542726),(452,1504246261309063182),(453,827014676889565655717609332750),(454,1504245711217672206),(463,188030649032726),(466,2332724719933924086383570313297926),(472,12470404365078758055954),(473,986406529451647123),(476,104576326629737570555781146),(477,8929210537655118545042),(480,13356005721448724906026),(481,74959230379085955229679648),(483,188022327492678),(484,188022327492630),(485,188022327394326),(486,1540278906820018198),(488,1761487),(489,393248),(500,190221619183690),(501,1558308699096408090),(502,190221619118106),(503,1558295504352788506),(504,8486344547104015343750),(505,8412539555311223431340),(511,139102919393461),(519,63144820480378256494269469948987801634),(520,1396179110094872614),(521,85772108693537),(522,1121499673859096746),(523,14429708423),(524,129),(527,194620672491619),(528,194621209395299),(529,16242262243),(531,15705358563),(532,129207784169611),(533,8966135548799899549850),(547,576478346570055694),(550,1049465718582927530),(551,32438814482449),(552,576510784042254365),(558,307042983687456028022492430370),(561,13282160193960348811304),(562,13282196226605859799080),(563,16175136817),(565,7018293144695921571928420030791706),(567,6899902034917492736139),(569,7018312956572696246439134701535258),(570,1117024664621465800),(571,1117020816129196200),(579,8670992143371883397274),(582,1974501),(589,32040297801453765893636102),(590,837755302798901281),(591,14905473674646081077292),(592,13429788193594314162220),(594,9187564045425471774925),(595,1085496717980688557),(596,9335169527061300076717),(597,12802558348944292110367),(599,73148867591322213893497014),(600,120408805466259),(601,13873086586891364335728),(602,15906717885),(603,623994324019996184319509495980),(606,238047958712342),(608,13577366650333239574575),(614,1121528814205739184),(620,69290918202838283242896288751320490034),(622,58830449360938),(625,1139535512979595432),(633,921139219441970303187357696050),(634,8634112174271495790792),(637,626472622208523650349258932396),(638,138554908754100),(639,175930249535536),(653,11806898094158065664090),(659,3383424),(661,4612208486017445126173),(662,13873068562593222631478),(664,9298240006262598221958),(667,1135040163112337529),(668,3539072),(671,95662813470735),(673,129205166981166),(675,14351864145614343323654),(676,1139543212379898032),(677,14499438098204019736582),(678,14647012050793696149510),(679,14315123789751604543522),(680,2312442300355490579888528234397714),(681,14942159955973048975366),(682,15089733908562725388294),(683,15089887040847405711394),(684,3449143),(685,129204361674891),(686,3514655),(687,3547451),(688,15705170075),(689,15235178663),(691,15302516889),(694,3416349),(695,3383583),(696,10884029392041627942946),(698,7261716728910819203424703360581662),(699,12550660235),(700,3547423),(701,14499591230488700059682),(702,14794739135668052885538),(703,3187043),(704,3186983),(705,87421510426771),(706,3186987),(709,3318099),(712,117570471175457090184601610),(713,481918149437308975),(714,16624574905800796888285198),(715,4722830383870988599310),(716,3547439),(717,3186995),(720,3383607),(722,1695949),(723,129207784136843),(725,3547447),(726,3383611),(727,576493741612089370),(728,3357640720776872411165),(729,1711436585998639164),(730,1135020366264647741),(731,80273610948675),(734,38689574294820702671994959),(735,16711975069),(736,4722582673246025596942),(737,3547457),(738,576508584750628889),(739,16617114724944771795730637837180223498),(740,576493741612023834),(741,9298140883638609731611),(742,15052993570294320398402),(746,3481935),(747,3514703),(748,711649014735487006),(751,86441553801710807428620317),(753,3514711),(755,3383643),(756,3416411),(757,3514715),(758,226515569549344),(759,1035908187906162790),(760,1089951383434608754),(761,1080944184179867760),(764,1080994217395323052),(765,3449191),(766,11585073225236054728730),(767,108505815239912319534039088),(770,8590426144),(771,3416427),(772,132506654728361),(773,3481963),(776,15089999657227509891106),(778,702641815480746012),(780,927828394858102817),(781,3481969),(782,15906234541),(783,5839044630),(784,3416435),(785,3449203),(789,1116972981198831736),(791,86871888756769),(792,599233709218315808575819833374),(793,1558295504352665631),(794,8412557572458780418214),(795,711652306223087633),(796,10551929453568162258970),(797,133601266417694),(799,68727597850684),(800,13893214406),(801,1558330690402738255),(802,56630687948822),(803,8590925928),(804,13429788193594314154028),(805,3408000),(806,1396163716932059167),(807,3473536),(808,16175136973),(809,8590327840),(813,131953073455153),(830,684627416971264024),(831,16980582628),(835,1116978477548183583),(847,9335151511563211866289),(848,12282224793),(853,10671579283),(864,2535600817311215543840439949131810),(865,981870490875019297),(880,9335169526511209054408),(881,80273610948654),(883,420),(885,6862904954082770862138),(886,7708172398800220013494626989596701),(888,927821796849270862),(890,963869287847886934),(892,981864992377716826),(895,129758144512205),(897,63228026216470),(899,1053969871657287846),(901,76171477306278366437531848),(903,981871590655082529),(905,1135006073687965820),(906,125359024046237),(907,6936818045462168944774),(909,86447125146319662665621518),(910,13892837511),(911,1058448728716075162),(912,1302555),(913,94018647244934),(914,85772107784223),(915,12618090908207934595091),(916,136355616964813),(918,4125806661722910743014263376384913609589063714),(919,1135007165749575709),(923,1302675),(935,1396172513025007638),(970,8855419042361449373723),(972,37781108803955435071840278),(982,10551749296938616569873),(992,119860593516682),(1008,1612398074985767010),(1009,1058448729051619463),(1010,2629919),(1011,70372771102752),(1012,86445058993852977741291542),(1013,17594266599438),(1014,3449209),(1015,544997684231397408),(1016,28723617905),(1017,1085494517279613073),(1018,13872528070710125273191),(1019,3506304),(1020,8855491084563197567006),(1021,4722776342873476685846),(1022,1544797898066550806),(1023,103367400792108542871592982),(1024,68727597858920),(1025,16175169585),(1026,9335169526511209054423),(1027,8590925940),(1028,3481959),(1029,4722884455657577693222),(1030,66528239034471),(1031,4243142988607644950553),(1032,563016481592573981),(1033,129205167055014),(1034,11142297321521979711530),(1035,175929444130848),(1036,70372435574806),(1037,1080949679992578107),(1038,1695815),(1039,4612203964823819780118),(1040,8670739917045080899614),(1041,10671562887),(1042,4722776342873476685838),(1043,11142315338119512449038),(1044,1094477525801844870),(1045,8670987639222433071242),(1047,549957784193497929607120731413282958934050),(1048,2629947),(1049,139104396075177),(1050,1139543212648317130),(1051,1139513522008596634),(1052,963850593868234838),(1053,109412398870107956041179215),(1054,3416379),(1055,2580767),(1056,13577348635934797389872),(1057,1134987379708313724),(1058,3440768),(1059,16980410568),(1060,16980410521),(1061,139102851899482),(1062,68723436568618),(1063,927828394321231905),(1064,3481903),(1065,413),(1066,491552),(1067,132502896558225),(1068,981863889644036125),(1069,26391433527334),(1070,1441222257086529583),(1071,136123914096138964260731154650329780404230),(1072,23878314290927109606203414),(1073,3449175),(1074,2810143),(1075,3209981194294905790490),(1076,463901001410535438),(1077,3416445),(1078,886434587192676242981432901662),(1079,16980181180),(1080,102815008759955),(1081,120409073901718),(1082,842260551895662682),(1083,38688983800832165461352473),(1084,129205167055017),(1085,129206375112879),(1086,122406174417886809864421391),(1087,5866627628618937196594),(1088,120407194779795),(1089,1548320),(1090,8412634133100877758612),(1091,132503701938349),(1092,1058449279075737739),(1093,1026919683100868776),(1094,9335137998565105500317),(1095,1026941125993816267),(1096,94906506713487256108621874),(1097,15302484168),(1098,1441222253462421533),(1099,8486484121853924925523),(1100,8043600154838469697559),(1101,138550948626493),(1102,1035930179346415677),(1103,1089973374874959933),(1104,14020102025498287628317),(1105,1135035759427665981),(1106,11879317536),(1107,13208413754460270542886),(1108,7932942212247070113825),(1109,8633787858466026315806),(1111,102816149790859),(1112,1974448),(1113,86871888822305),(1114,1134992876326101023),(1115,1441222252657115153),(1116,4722884455657577725994),(1117,14430101639),(1118,833263249520951440),(1119,8486484158686758821927),(1120,13355966599),(1121,623996742093032377854448730280),(1122,7651246166),(1123,102816753819802),(1124,2028404386284037923462673126735878),(1125,12322780866295170981919),(1126,2170465435547780508135207559380998),(1127,9298275992726473170974),(1128,70730241089747271422206090),(1129,70371898556433),(1130,8053899350),(1131,139104396075184),(1132,8053997654),(1133,111830250545370408986271794),(1134,104580717400720314808885330),(1135,13892771975),(1136,13651153631026661179442),(1137,1053944579131490442),(1138,8892357563211104788655),(1139,7505090787060779112545627602010162),(1140,118211325395022),(1141,13208332681418425950255),(1142,16242229475),(1143,11843327642267988451354),(1144,8121098343),(1145,1693423836756582503),(1146,1139543212648317098),(1147,6369444191570174390306302847279154),(1148,129205167063215),(1149,1396214296614461471),(1150,13651108582383788974135),(1151,136905037275306),(1152,1859767),(1153,103915594293418),(1154,355810211233259542),(1155,11745444009),(1156,2028466290842674116885172300431366),(1157,1053944579131490459),(1158,1010267275345448851108805279782),(1159,487304290122605574901487157182466651111458),(1160,16174129257),(1161,9298086821201158496334),(1162,1058466323049865370),(1163,4868347812306426716789043829792810),(1164,131951059410991),(1165,1711436585461702716),(1166,15302615240),(1167,1080963428250878096),(1168,9150670557827942875336),(1169,15302582476),(1170,16711975116),(1171,1867983),(1172,8486322008206566809616),(1173,1914056233065988110),(1174,73450656103665879947215002),(1175,127005405601927),(1176,810742502202212376),(1177,136353804820632),(1179,132502896582791),(1180,1094477526070542490),(1181,11806974655902627397664),(1182,7600900817820719300686),(1183,139103724929231),(1184,136905372541104),(1185,8486186851289478258712),(1186,129207314800841),(1187,1855551774073806877),(1188,120410617782426),(1189,10551929440923711389721),(1190,8389599347),(1191,70374851756058),(1192,1441220608355901472),(1193,842269349062525062),(1194,175930249314333),(1195,986391685037965471),(1196,13356005721448725102666),(1197,15302492313),(1198,16174678121),(1199,846820508149536170097108508694),(1200,12765628834200219279389),(1201,491568),(1202,13892804747),(1203,576478346570055702),(1204,14315123789751940145186),(1205,75264229273503114548084790),(1206,38690090862199362336251929),(1207,10671570967),(1208,10551893412126692425745),(1209,14698537165),(1210,13208413754460270772294),(1211,15772278989),(1212,129207918780551),(1213,1302551),(1214,122407096840658888262115334),(1215,129204428857517),(1216,132506990280809),(1217,14362001441),(1218,1693419988130340967),(1219,66528037167136),(1220,69519064483545852848431127),(1221,132506989830176),(1222,981886983818403975),(1223,4722884453457749270607),(1224,132506721845357),(1225,13208413748962376736809),(1226,38690238436154151035953181),(1227,8855473083357954695207),(1228,16174678125),(1229,1035945575932559499),(1230,8486213898727913283599),(1231,175930249535520),(1232,9298240006267967471818),(1233,76473450479738995181469900),(1235,12282224775),(1236,15302459549),(1237,76171182131347190535807180),(1238,1558295504352436253),(1239,103366642786331),(1240,576519582283087951),(1241,8929070911221921120426),(1242,238052857741344),(1243,14020088512500852465771),(1244,132506990534857),(1245,12619077196526933065735),(1246,1094504467595583690),(1247,247605539200129040543652315146),(1248,222108463186019),(1249,1085496717980950733),(1250,13318999609771288756258),(1251,8929066404872709161106),(1252,139104396075209),(1253,1540278906819698713),(1254,188030850195478),(1256,8120565792),(1257,1646745),(1258,1135039612953878729),(1259,576524531696156754),(1260,16711975131),(1261,1085492868213506217),(1262,1612416773058781222),(1263,1062978719843836079),(1264,9298240006267967594703),(1265,13651153627726985224245),(1266,9298276038911934242894),(1267,11437508310083813433366),(1268,10551929453568162258958),(1269,3088512),(1270,1139543212648333516),(1271,1441248099435544608),(1272,86441553801713007995387935),(1273,1135039612953886923),(1274,1338782651207984607975840436797446),(1275,13208332681419164295238),(1276,13893181575),(1277,1540294300586926102),(1278,1540294300586926150),(1279,32438948806682),(1280,576487143736950822),(1281,1540278906014588953),(1282,3357699279667662995478),(1283,14905419600110645796898),(1284,102816485294234),(1285,819754099772031030),(1286,1058449279075868826),(1287,1035927981598785670),(1288,109413152407687),(1289,563016481592795168),(1290,12550660253),(1291,8929305065962386874400),(1292,7637848312875219304474),(1293,9335142475223409205418),(1294,8670987648019868237962),(1295,1094478076094660755),(1296,15302107289),(1297,3288653839),(1298,139104395698349),(1299,10551947455322220896270),(1300,13651113095330338922551),(1301,1103514961828012178),(1302,139104395583661),(1303,11745443879),(1304,62126433886240),(1305,1089987120515678387),(1306,98416425255046),(1307,120410952949907),(1308,3367548648892260790728930442054176270729756678),(1309,8929066404873044705419),(1310,96217066455174),(1311,118210050646163),(1312,14698143883),(1313,1058470171944542378),(1314,2089335797133173826439968242941962),(1315,111829918476942290041921591),(1316,11031603344631304355874),(1317,576524531696025650),(1318,4722884429816101527578),(1319,1396179110363324454),(1320,29922832695026112912244742),(1321,7505105637502890508614596360028190),(1322,76171182131347188388020378),(1323,15638061257),(1324,1135039612953682121),(1325,126458200121478),(1326,132506721837201),(1327,100615985512583),(1328,986391135013560455),(1329,8855274888140710928435),(1330,16980517071),(1331,1711438235534458909),(1332,10671595659),(1333,13651113095330943262770),(1334,416),(1335,129207784546474),(1336,12322888959833724805134),(1337,846779544954421395),(1338,1540278906819895327),(1339,102815008792726),(1340,5801279234161443803774831741747232),(1341,8855274911783164182555),(1342,5801338663746843266007961497813024),(1343,1441214007192444960),(1344,163425616307353245215308726278),(1345,76171477310752275358351477),(1346,120407194804371),(1347,4722776328030002585614),(1348,130304208887976),(1349,1058470169796796589),(1350,347),(1351,810742502202261534),(1352,9335169527061367193780),(1353,102816753819818),(1354,1117025214578606280),(1355,837765749569536138),(1356,102816082665626),(1357,108202661326189092844003375),(1358,96768768688167),(1359,4612167953620597465117),(1360,9298248963432396005392),(1361,1139547611231781052),(1362,8486321992267675230262),(1363,71032730812578761746538634),(1364,11208482951),(1365,1058470170803527855),(1366,74962403921718345767469234),(1367,138553096478876),(1368,86446092020557445413068826),(1369,596757829582484924594896044208),(1370,9335169527061702738093),(1371,96768768680071),(1373,96768768532615),(1374,247606446115881703097323814922),(1375,13577348635934797389871),(1376,931042135330241528719900909616),(1377,139104932315166),(1378,1139544862318485692),(1379,136899801301022),(1380,8929278100442668883998),(1381,1558304301049831450),(1382,8928922272640055427186),(1383,12765664862997775114269),(1384,15772377295),(1385,623996742093032377855321178280),(1386,9298212975317508284491),(1387,824252750724522122),(1388,6715317454403549782043),(1389,1053962173465305226),(1390,136905372336297),(1391,6936818041062713122950),(1392,7600878300365559554063),(1393,371),(1394,11812552750),(1395,13208386729564038815782),(1396,130305752514731),(1397,108202698242195238399959087),(1398,931005871429635986757021212702),(1399,224308023345251),(1400,47758325835439633890500650),(1402,100615985537171),(1403,70730646931632093517660294),(1404,428),(1405,96768768565387),(1406,9298276032309361516649),(1407,824254949747777674),(1408,9298240006267967209642),(1409,235851083202582),(1410,9150639029324163661929),(1411,3691397142),(1412,11409866798),(1413,8855364983772758269967),(1414,13355924648408021327914),(1415,8043492070650799120522),(1416,13651113095330339184727),(1417,86441406191725022686732313),(1418,15302582429),(1419,13892657287),(1420,124806650757288),(1421,8412557571359201657000),(1422,1026919682631073959),(1423,9298249016208954138736),(1424,316947410622438421332469669935),(1425,9150404784419448447030),(1426,1292580927314640918),(1427,500184299868763656465291255862),(1429,13892903047),(1431,132502896590993),(1432,103371643899063401735405647),(1434,626472622208523650349258932401),(1436,8486430102296889712670),(1437,1396179110363324438),(1438,1139513522210095258),(1439,1058470170803470504),(1440,16980410583),(1441,1695819),(1442,1630416871810228266),(1443,1053941280395296874),(1444,846779546028318867),(1445,1026919682631098536),(1446,927840490828922958),(1447,8486430115490425069607),(1448,981870484633411611),(1449,8486484121854260568154),(1450,963853886832238615),(1451,8633913992795529773191),(1452,711654509138894875),(1453,564566551271195428713596698780),(1454,1135040157474242621),(1455,963870386016215063),(1456,10551803340134145040398),(1457,1035926881885814886),(1458,9150620988537844391975),(1459,1396163716931960863),(1460,711652309847171095),(1461,16174522521),(1462,1441222253529522201),(1463,11437247068317056942099),(1464,777516413555760094553181634604),(1465,599233709255209296722970951818),(1466,11807051242930184871984),(1467,8855473096552094556231),(1468,1080965627274166416),(1470,8486322015906839584791),(1471,1080959579624448140),(1472,1035914785915191329),(1473,208915598770236),(1474,94906506713487256041439262),(1475,747805852612901954708832616486),(1476,10847144907794660253719),(1478,87421711753363),(1479,9334903784441547784225),(1480,1035914783834906654),(1481,1914089222441812010),(1482,100617126535303),(1484,576477796478664718),(1486,226507784413232),(1487,1035941725963935914),(1488,238052857839648),(1489,11879317564),(1493,71031291808897980798419078),(1494,1441220607819079727),(1495,8855419025868774957083),(1496,103912439152672),(1497,206716776947813),(1498,8043744286519219970071),(1499,1896063275570085919),(1500,981871590655615111),(1503,596757829582484924594895847593),(1504,13208332681419566997542),(1505,6973711525362110013470),(1506,9298240005716868702286),(1507,7896057746692873887830),(1508,1080962878159519856),(1509,111829881506892948957519927),(1510,1026919682966642856),(1511,108203104088588605979025455),(1512,931005871798895159291025457210),(1513,8855491099955487432747),(1514,708177872841491411418101317646),(1515,9150269673679834308631),(1517,1292580925502439455),(1518,9298140900131283918875),(1519,8671005645374336917638),(1520,9298212957725321977899),(1521,1103514962096447634),(1523,576523980329639962),(1524,911198831170329092483483123760),(1526,12765664862997775466522),(1527,139098825097246),(1528,9150638968851158327395),(1529,8855148809893817745441),(1530,15302615193),(1532,63225878470678),(1533,136353804837016),(1534,8486484144393913065499),(1535,842273747645841542),(1536,247610677356250354299502420008),(1537,11585118260681968443421),(1538,981871590654828571),(1540,563013732679901244),(1541,594280737478681213076291051552),(1542,1360149213027319846),(1543,12483747926),(1544,63779392733266),(1545,1085468127255675049),(1546,842257802512646278),(1547,203417369329699),(1548,104580717400720310446309402),(1549,109412029908202684592807978),(1550,522480785875066962),(1551,343),(1552,927827290380050463),(1554,4722884455656772526159),(1555,4026925088),(1556,2744448),(1557,29058531360),(1561,1396146124343132175),(1564,7583686688),(1565,2312442300355490579888528234397719),(1566,2596430713752214895134958768373792),(1567,2312442301262406305528384630046738),(1568,963870386017189911),(1569,9335174029561348718773),(1570,127005338452103),(1572,12683968544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7c36d80510db9 0x26a434d8509108e 0x1b7a036c5030da6 0x1b744d4869b00a2) (w 0x22e36d86d3108e 0x1b344c783930d95 0x247436783d91126 0x1b6c03686d50da6)) (q (w 0x1404045c4190116 0x24842488a668133 0x264293863d0d36 0x1b404584cf009e) (w 0x1b4c4d488470dbe 0x266285808a809f 0x1c7c4148b2b043d 0x47e36383311042))) (q (q (w 0x69e45385010db9 0x5fc0d383c50529 0x2d6428686c5023e 0xd2c1f483ed01ae) (w 0x247436783931336 0x1b543f885eb1352 0x202429c85ab00da 0x1b7c36c853d0c9e)) (q (w 0x22c02786d3108e 0x69a08fc0990d9a 0x1b436a863b02fe 0x1b6429e864f1012) (w 0x13c36988470dbe 0x21ec18b41ff8116 0x11446442018da6 0x224445081ed07da)))) (q (q (q (w 0x1b1c16f8b5915e2 0x69c0bd81830402 0x7fc198850d0d8a 0x264366811f1672) (w 0x247436786d10d92 0x1fc42f589a90d36 0x149c31e806d0daa 0x193c40485390abe)) (q (w 0x211c36f86d90a7a 0x14c045804f0da6 0x504358404f809e 0x102431740538da6) (w 0x197409f874080db 0x26c2045c7430d46 0x2a341f440998832 0x4fe20c8be6823f))) (q (q (w 0x20240bdc4190c9d 0x85c11082ba834f 0x7ec55184090d72 0x5b420a41ed83ee) (w 0x2a8c0f881ed0eba 0x2e8a0f6c1f703f6 0x292a0ffc41905b2 0x1ab435183a904b2)) (q (w 0x13941fd840903fe 0x10640fb81fb0a6a 0x286a0ffc1ed0a0e 0x7dc0fd8aa303e2) (w 0x1d5c60e87588403 0xea4100850311fe 0x7ec283853509ca 0x1d42100c1f703e2))))) (q (q (q (q (w 0x7fc28382011436 0x7ec55181f103da 0xe20f6c3fb03ee 0x7c40b681ed082a) (w 0xe220f6c50503ee 0x10744ba41ff869e 0x12341264201863e 0x1a92128c16b02de)) (q (w 0x211a140c0dd16b2 0x504141c4090d62 0xa043a84285809e 0x21944e5428196a2) (w 0xe2616c86a88577 0x1972205c1bf0efd 0x2cc2ae873512e2 0x113a238c9670fee))) (q (q (w 0x6fc2e444c78452 0x167e20f89d68a7b 0x199a1c5cc290715 0x50454345db828a) (w 0x1b643d186b700d2 0x14743d3463b8832 0x106418048218832 0x1aec40686b28603)) (q (w 0x261436a482d8d6e 0x20b40a086dd0db2 0x21b2416c8450fda 0x219636c86dd1672) (w 0x21b636c81410d6d 0xb3243dc419122d 0x15860fa82f30ac2 0x1584448c5071521)))) (q (q (q (w 0x12a22b0c2f302da 0x15862b084a98a0e 0x5b6179816d1121 0x23c08982a10271) (w 0x1ad2089c2cd0592 0x21240348725144e 0x29b42f486311596 0x2fa420c87f70aba)) (q (w 0xcc430d863b0456 0x144c283861d0c9e 0x73c16680d70832 0x5b424881f50226) (w 0x10241fd84a90ac2 0x44e0b3816f05e6 0x1e843c482010f3d 0x144c3ba41678f4e))) (q (q (w 0x44c3bb878317ce 0x5b40fa82cd01ae 0x15841fd82f30832 0x2f9c4d78a4a8227) (w 0x1444089416d8752 0x7b426688468227 0x5bc0898ab5095a 0x922089c50d05e6)) (q (w 0x1a5a0e7c1f900de 0x7b63de81471092 0x11f20fcc0ad16dd 0x1952150c36f06e6) (w 0x1964334814312b6 0xdce4a0831685e7 0x1d5a254c5271739 0x1d02266c759083a)))))) (q (q (q (q (q (w 0x6fc40a4561954a 0x86610c83308c3b 0x1c8a318c945062d 0x4dc5978823016e) (w 0x180c232463b8272 0x1c9620c8c288e47 0x211423d85fb1535 0xc7c614838d0b2e)) (q (w 0x1e262c781c88f07 0x268a448c0d7088d 0x2f3a37fc4a30dfe 0x51436c48a188ae) (w 0x19a4510466f8cde 0x22b60a181450caa 0x12ae1d484ab0c65 0x1fea319c4e7148d))) (q (q (w 0x11543f048ff8146 0x245e07483ee8fc3 0x40c49ac62f0ca5 0x88420c8635118e) (w 0x237c1524635843a 0xa924a0c18f04c2 0xeec1cb82c50052 0x25160c7821f0a1a)) (q (w 0xc5a4b8c4930f95 0x237c016832d865a 0x72c4a0800b035a 0x6b60c7821d043e) (w 0x6b24a0c2170ca5 0x298431a894506ae 0x51432941ad831e 0x298420c86690da6)))) (q (q (q (w 0x6b40c7821d0442 0x40c0868934835b 0xf4c1fe862e86af 0xd5e20c835714be) (w 0x81424889810889 0xe4c1a588b908fa 0x8a4338866b083a 0x20241ab82211232)) (q (w 0xcc4288864f0c16 0xd5e2868419035a 0x51431ac2291369 0x14e41ab866d0dae) (w 0x6b41988a610832 0x2c5c02a41ad95a2 0x6b60d683f907fa 0x1aca1abc70b0725))) (q (q (w 0x6b2334c7cb05d2 0x11d20d6c003000a 0x1e2a23ac50713f2 0x10b43cd87b71622) (w 0x6bc559470b8866 0x11d42838adb08ee 0x6be0d680030a22 0x199c33988db0ce9)) (q (w 0x1b7a338c6710f17 0xcb41ca479b94a6 0x23b423a81af06b2 0x6be21b850d0a22) (w 0x2bb2196c5db0d9d 0x115c5604359919e 0x514339866b0cea 0x1ac346435986b2))))) (q (q (q (q (w 0x16fc37d87690da6 0x10641bf82ad1702 0x1ac036835880d7 0x19bc317832d0752) (w 0x260c10b82ff134e 0x178c2e186170c5a 0x14e429386530aba 0x143420c89190fee)) (q (w 0x2de2035c511035a 0x63c10f821d0396 0x85a035c06b0662 0x170c32982ff06b2) (w 0x149c31686170a72 0xab626c864a80db 0xafc52f8b3500d9 0xa40b482a5058a))) (q (q (w 0x72c1ca8221049a 0x1f8c025821d0a0e 0x143420c818f043e 0x234a036c06b0a22) (w 0x1b419886651306 0xbf4336424d8832 0x51456443598cd6 0xcb41d484db06b2)) (q (w 0x1b3c17e86d686b3 0xd644da44378daa 0x196c12689a70832 0x1b432586210a72) (w 0x14340d685110832 0x93410b89b4849b 0x106403685390cb6 0x2cac152424d8a1a)))) (q (q (q (w 0x1ac126824f11be 0xa940c68194849b 0x10e44248b8e831b 0x1f9c2458a5514be) (w 0x106416981f30582 0x2fb20cac65b0006 0x123c166834b01ae 0xd661a583e883e7)) (q (w 0x2cfc1cb80250365 0x85c19683a906b2 0x92403581af1306 0x98420c87f70bd6) (w 0x23b4036824d053e 0x26d40d6850d0a22 0x1b420c85390cb6 0x1f5455f87da8367))) (q (q (w 0x2afc3cb42498f8e 0x9240f9878f0f26 0xb14245849117d2 0x23b40ca81b314be) (w 0x1fdc2f5865b0662 0x144403685270c2e 0x141c0d6850d0832 0x237c0c64195849a)) (q (w 0x1444035806d032a 0x1eb43cd86da80d7 0xb3406b8ab10ce2 0x1f9c2ae862105a6) (w 0x143420c87f70c96 0x22b431b82f280db 0x269c036862f1442 0x20cc24282a5049e))))))) (q (q (q (q (q (q (w 0x9141b485070346 0x8840fd8377117a 0xe4c2658251098a 0x6b4001833111be) (w 0xd5a036c06b035e 0x1b43f189f90a22 0x944370418d80d6 0x8744fc8511031a)) (q (w 0x141c035806d031e 0x1b640b87c480d7 0x63634b81430db9 0x1520cac9f907c9) (w 0xc1c98b6b06f2 0x68e0358195005e 0x159c0e7816b048d 0x65401781a300e6))) (q (q (w 0x2b6c27a406b80d6 0x63c40985110006 0x1ae28381ad00d6 0x1a620cac5e30791) (w 0x68e3d486df11fe 0x6b6152850d04e1 0x18520d7c00307e1 0x159c45941b38282)) (q (w 0xdf44ad41cf80a6 0xe6c0bc86c083e7 0xc7c53888a7157e 0x2484359882d0d6e) (w 0x186c353869d137a 0xc6a0bcc64f1012 0xd3c07388cb1376 0x5e435a88dd1596)))) (q (q (q (w 0x178c2f580ed042e 0x10640348af90bae 0x1aa434e86af00a6 0x22cc1f1868707c2) (w 0x7ee0e786a882f3 0x201a122c169123d 0xbfc30885cd09de 0x12fc22f85270b72)) (q (w 0x1472123c5270c2e 0x15044f584e70a82 0x2a2c58042498d76 0x17d4275859e849b) (w 0xd441a785531212 0x9c6282807084a3 0x53c0a98b0d0e01 0xc6e287803885e7))) (q (q (w 0x1d7c3e8849300ed 0xcb61d089b080ef 0x93200fc01f0309 0x754622424d83aa) (w 0xda6112865286b3 0xf4a1bbc41911a5 0x8844584379842e 0x285c1bcc37906fb)) (q (w 0xfc610b84190e56 0x3944b3807d07dd 0x227a23ac7f70bd6 0x13661698a691112) (w 0x17c4275c8a51575 0x106409c808909b2 0x136610b83f1026e 0xfc449d8409113d))))) (q (q (q (q (w 0x150429385b9042e 0x13be3ea85030fb6 0x227c4f884030f49 0x18e406b8a0d0eba) (w 0x1f6c28388d90e8a 0x14e4316857911e6 0x85c1f884190a4e 0x136436d87d505a6)) (q (w 0xa4a201c4ef0f8e 0x16ac05089670566 0x85c15544d98a72 0x42436d80d70136) (w 0x13d645783f089df 0x93c14e82970e89 0xb1a14ec1750136 0x88410f829d1762))) (q (q (w 0x74c29c85ab09ea 0x85c277841907e2 0xb4c10b8604853b 0x22420c83f115be) (w 0x4aa14ec29d0be2 0x4be3b8812f04be 0xa7420c84eb07e1 0x26c14a425f842e)) (q (w 0xb1e16d8854853b 0x13ae601883f16c1 0x286a277c4190b91 0x1f6a27ac1cb0226) (w 0x14443e385070fea 0xd3427288450fda 0x4bc14945418972 0x15043a28c3d0142)))) (q (q (q (w 0x97c09c86db09ea 0x1ae444f82d905c2 0x157442484090d2a 0x100c42287f70ab2) (w 0xfc43dc87b70e12 0x4be16985450972 0x4c61d580ab0261 0xce41c9804d15b5)) (q (w 0x97e21e88c4809b 0x259c30282b31031 0x30cc4e843398832 0x85c3a2871b0166) (w 0x16ac2bc812104be 0x1f6c28884190a72 0x2bec566425f8a06 0x1b6c09c813707e2))) (q (q (w 0x8741f8819304be 0x8844a0425f87e2 0x2d7212fc41904be 0x100e3dc88471352) (w 0x17b2261c4c30435 0x23c43ed4541842e 0x97c3e387b9124a 0x85c44f8ba08a8b)) (q (w 0x18122cfc4190a72 0x4be20c8217025e 0x106429385410fb5 0x1ee433f812f0faa) (w 0x167c4ef87ce825f 0xdec31e84031236 0x15142938311080e 0x23b41f883790faa)))))) (q (q (q (q (q (w 0x4bc3ee841904be 0x85e20c8646825f 0xc3c12a83a709b5 0x1174306860f0a8e) (w 0x7ac0d084bb0942 0x280419e803f0032 0x14e42cc8ae70426 0x192c310864f1012)) (q (w 0x95620e80d106e2 0x302212fc2df0c7d 0x211c34c42df89ce 0x1a341eb880d09ce) (w 0x4bc1ec86970d26 0xde6287868f0a16 0xde41ec850f1009 0x14ec40343798d1a))) (q (q (w 0xf641bc86970d32 0xf5e285812e874f 0xde434c83a709ce 0xe1a1bcc3d90d2e) (w 0x107441d43879852 0xfc64e483e4874f 0x38c201ca8d1595 0x1a4434484090cee)) (q (w 0x1a141bc83f107f6 0x1176346867f0d26 0x9642d5855f11ed 0x12ee284812e8943) (w 0x14262e482f91401 0xada29cc501025d 0x14ee12c8a4f040a 0x150632e80590e69)))) (q (q (q (w 0x151633980590f09 0x167e34980a70e85 0x172612d82531199 0x95c2e6c0a106f1) (w 0x11de52b84768be3 0x2d52302c0b300e1 0x27dc1c345cd8b9a 0x2a042c68323061e)) (q (w 0x17ec1a780d1038a 0x2242068c419108a 0x14c5fa41c58832 0xf84027430f9166) (w 0x191a306c8b3070f 0x91a22fc41908be 0x2b0440384610a4a 0x185c42287ed05f2))) (q (q (w 0xbfa292c4190a4e 0x149420742ff8832 0x149c2dc863d08be 0x21b434e86a70d5e) (w 0x22d41b684190282 0x1834343884912b6 0x140628088b300a6 0x159c11f81790661)) (q (w 0x256c1b6837b0992 0x1c3c4c189d31126 0x21245fa850b0d7a 0x22cc029860d0282) (w 0x111a029c62f0a02 0x1b1a0bcc41900d2 0x2172223c6df09fe 0x50c32a45018832))))) (q (q (q (q (w 0x51433c450b8cb2 0x1652285c50b0296 0x14960a78151029a 0x1c2293cb050f99) (w 0x139c4eb45958a1a 0xae2306c4190752 0xfba307c0e905b6 0x4c230ac0e706a2)) (q (w 0x1434097413181ca 0x996132812e8a1b 0x4ba27bc4f7025d 0x133c27e4425884a) (w 0x186e414812e89fb 0x4ba211c4cf0845 0x106418244df89be 0x9be267826e860b))) (q (q (w 0x147a28ec4190a39 0x106428c451f8832 0xede26783b68a33 0x4ba1dac3b5025d) (w 0x106425f44e189c2 0x14a620c8528897f 0x4ba28ac4cf0a29 0x133c136426984d2)) (q (w 0x170620c85c084db 0x171231bc4cf11d9 0x10644ca45c58832 0x192e20c88068c8f) (w 0x1bb2327c41912d9 0x10644c746538832 0x196e2678a3a8cab 0x202a048c091025d)))) (q (q (q (w 0x287c097466f8832 0x19de2678aa08ce3 0x2a0a34ac4cf163d 0x133c548469d899e) (w 0x13ee26784fa8d73 0x2db22d7c4190b5d 0x106445c46c18832 0x1bb620c8bb28db7)) (q (w 0x2c8237dc419116d 0x10645e847098832 0x1cae20c8a4c8e37 0x14da259c4cf0965) (w 0x10643fd4537899e 0x165e20c85968e8b 0x4ba3aec41913dd 0x10644a74769925a))) (q (q (w 0x1e3e26789e48ee3 0x2dca3cbc939025d 0x133c4d9479b899e 0x27620c809c8f4b) (w 0x28aa3d6caad025d 0x106406747b7899e 0x1ee620c8876819f 0x4a3e3c4191129)) (q (w 0x106461240138832 0xa2620c82888f9f 0x11ca3eac4191275 0x10642de4473899e) (w 0x12be26784ae8b7b 0x239a3edc4191731 0x133c4e347dd899e 0x10ae215812e8fc7)))))))) (q (q (q (q (q (q (q (w 0xe2a1ddc4cf0775 0x1064238438b8832 0x114620c845088e3 0xbea135c41904d5) (w 0x106457642fb8832 0x1fd620c88248fcf 0x22920b6c41902d9 0x10640d147f78832)) (q (w 0xda620c83688347 0x1e0a29ec4190a79 0x106425447838832 0x133c20c82ac8953) (w 0x1c2e267870a855b 0x91a31ac4190c69 0x106412842478832 0x1fee2678be284a3))) (q (q (w 0xcb2402c4cf1465 0x106426c432d8832 0x11d620c847489b3 0x13d22ffc4190bfd) (w 0x106412a44cf899e 0x106620c850884ab 0x4ba029c053025d 0x206c3ad412f8b2a)) (q (w 0x142616c885489eb 0x165633889530599 0x42420b81051479 0x202e20b8c15100f) (w 0x202a406c4e70a31 0x324237480b947e 0x283a064c8071016 0x2cea0ebc00303ae)))) (q (q (q (w 0x1cd2237c5b90b42 0x10745c948078512 0x1df43bf880b82f6 0xa245a9847e9033) (w 0x1d0240dc17b0c16 0x19bc3ab4807900e 0x115c57348258eb2 0x1d5c5e787309053)) (q (w 0x2fe43a1482d8eb2 0xbee12c82fa9067 0x1eb63d684e50c95 0xaee4a583a90575) (w 0x20ee3a3894d0e91 0x2d0241fc7d50661 0x1443a448458e7a 0x1a8c1ec8747108a))) (q (q (w 0x21760da84dc908b 0x310443bc73d1091 0x2be42f189fb0136 0xfec422873900e2) (w 0x1a8c0a38954908b 0x4fa448c8530b72 0x224434048938266 0x2246422874907c6)) (q (w 0x1d24448894d0e8d 0x16fc41d4845908a 0x20ee422873d0812 0x1a0420481470d45) (w 0x88417f484590ee 0x2246110896290ef 0x51c34080d30271 0x34e35181410d8a))))) (q (q (q (q (w 0x197406981f300dd 0x1a8c0a381490d02 0x1cf451080d38e7a 0x13fc50a87308cbb) (w 0x1b1406988450e92 0x197632e86810286 0x103c5c189910e85 0x1cec32e822105f2)) (q (w 0x21143a487330dca 0x214c2dc863d0e8e 0x26a419d834707be 0x4a069c0d30e7a) (w 0x1cec051894b01ce 0x4e06987330dca 0x294484813307d9 0x1b141d083ab0136))) (q (q (w 0x1cec0098b310c8a 0x15942dc86810dca 0x17ac2f1855d10a6 0x1cd2009c73f15f2) (w 0x1c425d8013072a 0xcec1a083fd0e72 0x2c542df883b07ca 0xc02009c73d1442)) (q (w 0x7b435d40a585a6 0x1394204864b03db 0x19fc51284ad0a6a 0x293c363434782de) (w 0x2cc15543a196ce 0x1aa4284874c87bf 0x1f1c16c88ee8acb 0x1e8435a875901c6)))) (q (q (q (w 0x211616c872a8cbb 0xd1c25687f70991 0x12b6112890e868f 0x21165fe88450d65) (w 0x225635d80e30f4d 0x227e0a080dd02f1 0x94c12d83231199 0x2c344c982910cde)) (q (w 0x22ac36e86c902fe 0x8342d586d10daa 0x5ec30586e70bf6 0x88426586b6914b) (w 0x5fc434882908aa 0x227c35986bb179e 0x1b9c2fd88a500d2 0x1ad444f86d6914b))) (q (q (w 0x25ec14a489f914a 0x16ac3e1817f114b 0x172414848a7841a 0x10bc0bf841d1326) (w 0x89417f45c9979e 0x96c16488cd05a6 0xbfe0da824f04a6 0xc8c2e4875f0522)) (q (w 0x112421781bf060e 0x10745e7817f161a 0x17ec10685ab0b86 0xc8e0bd860b0dce) (w 0x17ba2e4c97b160d 0xb440088109020a 0x1eac3b581b505fe 0x134c1f44011849e)))))) (q (q (q (q (q (w 0x17243ab8011161a 0x229c1a78323108a 0x170c08b83e7113e 0x182c53685e9041a) (w 0x2e24148401182f6 0xbe429d42938526 0x1a340a386b085ff 0x1bc02381368647)) (q (w 0x104c459834900aa 0x10242028323108e 0x11c1f08284808f 0x19cc0a486ba80df) (w 0xc7619f831c850b 0xa42191c50f00e1 0x156415e81b5145e 0x193a19fc2590dce))) (q (q (w 0x56c55343e189ce 0x41453943e786b2 0x3c1a786f08c9f 0x8d457c484597da) (w 0x86c1618136846b 0x55210dc2d31122 0x204c444864f188a 0x193c0aa488983aa)) (q (w 0x255a327c5770326 0x85c58387a7049e 0xc6422984550172 0x108c03887030c3e) (w 0xd3c3d344539112 0x4e404d84529113 0x1444281821b0c9e 0x1c0c3ce421b8662)))) (q (q (q (w 0x10745a1847c88a7 0x26ac3da87b10926 0x1914303877b091a 0x114c1fd871314da) (w 0x1cf41f1868d014e 0x14142838b6300e2 0x10d40b885390a06 0xc5618a816f02d6)) (q (w 0x18fc1fe82e90d61 0x1d52229c3150f7a 0x4fc0b688e10566 0x188c229879d0752) (w 0x1a7431f86e705a6 0x5ac38983150f7a 0x1ed20b6c17102de 0xc4c47882b3952a))) (q (q (w 0x2d8c18a87bd0872 0x12ec0b8816b02de 0x1ef20b6c16d08a7 0x1fb41598315130a) (w 0xf5c5b1869d0dce 0xc4c0b6878d0a1e 0x5bc0b583150872 0x324198416d82e2)) (q (w 0x32400883308567 0x1b4c071873d0eaa 0x258456585130a1e 0x29b41d485e90f1a) (w 0xc4c14183150132 0x1ec40b683fb0f3a 0x107440e89748023 0x5ac0b8850f16c6))))) (q (q (q (q (w 0x17ec18a87bd02de 0x1dec24687b50dce 0xfa204cc7b10022 0x26437a83a91686) (w 0x443bd8a6d0bd2 0x1e740b7816b02e2 0x258a008c16d07f6 0x1d544ef83310456)) (q (w 0x6d424685b10f6a 0x4459f848b0696 0xa0c0b5843502e2 0x10ec29a82d30626) (w 0x5b41fd879d0872 0x124c405401188a6 0x32600888488133 0x38e37388630791))) (q (q (w 0xaaa0b5cc390eb5 0x30e436c416d94f6 0x5c644d8c2682df 0x211a141c011062d) (w 0x4449143138022 0xc5e0088924862b 0x1a1f4c01112b5 0x444f640078022)) (q (w 0x10e60088714886b 0x276221dc0110cfd 0x4444544538022 0x12360088b1a8917) (w 0x28822d8c0111119 0x442df464f8022 0x19fe0088b4a8b7f 0x223a346c0110dc1)))) (q (q (q (w 0x443b4469d8022 0x1b4e008891c8d63 0x26a2370c0111629 0x4400546f58022) (w 0x1c560088b5a8017 0x159a39ec011124d 0x442a445678022 0x1d560088bcc8a93)) (q (w 0x276a3b4c0111109 0x441f9477b8022 0x1e360088b1c87e7 0xdca3cec01112f1) (w 0x4447243738022 0x129600884a48f63 0x18c23dac01117e9 0x440f946318022))) (q (q (w 0x46008893e83e7 0x230a3dec0a70529 0x23ec16541b18362 0x12ec36a484785a6) (w 0x280c4fd82170882 0xa3433c82570f7a 0x2be42f1820d0b56 0xcc31748498d9a)) (q (w 0x1d9405989cc910b 0x143c1e387649117 0xc2c1838af90bc6 0xc1411088d6911b) (w 0xc2c18688fc911f 0xc2c18489169123 0x22465718890913f 0x16da21ac4050869))))))) (q (q (q (q (q (q (w 0x75c39b813911be 0x1d9a2dbc88d051a 0x204c3a5889f15a2 0x17a45b381750d92) (w 0x27342f285dd0b56 0x1d942db86c90166 0x115452e86608b6f 0x20241c6844300b2)) (q (w 0x2cc4e685e10baa 0x1d941868309060e 0x8d22eac88d0ed6 0x17763b2830b060e) (w 0x17722f0c7250719 0x1d8c2ea86c912f6 0x22442dbc3d70b6e 0x1b2450a86a68bab))) (q (q (w 0x19841e981450292 0x130c2658221047e 0x17543a581d513be 0x130e44685b70c6e) (w 0x1c640bf81a70891 0x1dac18683070986 0x14144e644c3911a 0x110c488847c8b6f)) (q (w 0x1b9c0bd85fb0c16 0x1dac1868309060e 0xc26261876d111a 0x14e43b589750ee5) (w 0x69c18683070976 0x16da221c3090ede 0x112426d8773051e 0x218c2fd862312ea)))) (q (q (q (w 0xc2c18683070dce 0x1dac22183090ede 0x27344bd86c88613 0x178c184850f1116) (w 0x144c399430995f2 0x178c1e343098612 0xc1c184876515f2 0x39c09643078616)) (q (w 0x1f94180430980be 0x1f94182430b8256 0x30c421430d825a 0x28f429f40c3818e) (w 0x2d3a063c6f10bb2 0x282400543c7933a 0x110e0ea88791532 0x2d9a261c6e11165))) (q (q (w 0x51c3e3453f8b56 0x1f644cf875a8b6f 0x177661c87808bab 0xc1c03380610a8d) (w 0xac4164875a8cc3 0x25a43308213036a 0x2744127807b04ea 0x265c3eb82950522)) (q (w 0x30e43d987050e86 0x214437385590bba 0x177642a82d302f6 0x1b9c2ac89971149) (w 0x10409646618e86 0x5bc2c8887d0426 0x9d44b48a070cc2 0x15741ad829500f6))))) (q (q (q (q (w 0x21544e8855910a2 0x265c373817b15f2 0x1d0c38287b30406 0xc8a1adc3070fae) (w 0x2be42ae874313d2 0x164413a854e8cc3 0x82402e82950522 0x156411182250cc2)) (q (w 0x1ecc373885513a2 0xd6c3eb87430e0a 0x82429f4661860e 0x2cc3f5820d07a6) (w 0x1e4c05987028d4f 0x7660ec88f48d93 0x1bf228fc4570a3d 0x1c660a681531782))) (q (q (w 0x21722e3c3070b8d 0x23e338808f083a 0x1c9631c80d70885 0xfc0f78553093d) (w 0x2e0c03e801506e2 0x4ac4d683ed0232 0x15bc2f3856d10d6 0x46618385b90b76)) (q (w 0x21b4095c4f510a9 0x3f4087810703df 0xff4436816c81fb 0xf5c3c986d90166) (w 0x51c5428692820f 0xb6c42a83fd0d6e 0x41c3ad83fb0fb2 0x10aa083c50d0e86)))) (q (q (q (w 0x41c002861b090e 0x2407e83b507ee 0x5b425d842682db 0x14083861b0856) (w 0x41e1da80fd0012 0x16ba0b6c60308c5 0xdc63ad84f514f6 0x21c20082990ed1)) (q (w 0xdc40028009146a 0xa6607e80bb049e 0x1e6201bc005006d 0xd421c86b710da) (w 0x28d4043824f01aa 0xd636c80050012 0x2cc01a80c90fb1 0x21c01b81390db2))) (q (q (w 0x1d6c0028009146a 0x9b413d81690e86 0xd63c98299020e 0x41c3ad859f1065) (w 0x1f5a01ac0350f26 0x1adc3ec850704be 0x41c3ad83fd07f6 0x252418a4035806a)) (q (w 0xd6049803501fa 0x2f2201bc08f0f89 0xff435b4087920e 0x97e0838811011f) (w 0x1f62136c3fd10d9 0x140c01b425f84be 0xafc29a825f0fae 0x98c1fb834b010e)))))) (q (q (q (q (q (w 0x99c48a84af0f9a 0x4ec13681071292 0x140048a3501fa 0x240a01bc093006a) (w 0xd401b8b490396 0x1b9c2ac864c806f 0x21c43986d8810f 0x9ee09a826c84bf)) (q (w 0x1e4c287850506b5 0xdc198827b04be 0x140048a35049e 0x3f401a82670e86) (w 0x17742dc883e806f 0x143c1b3827b10a6 0x28d407e85050012 0x2401b8267000a))) (q (q (w 0x1faa12fc0350126 0x220c3d242998166 0x2c2c14c435b820e 0x98c1ad42998db2) (w 0x28d401a827b04ce 0xd6e07e80050012 0x75419881350531 0x1451a827b06b6)) (q (w 0xdc1b382670e86 0xd407e80930012 0x1b4a004c25f0f26 0x7ba01ac38f0656) (w 0x1a543eb403787fa 0xfec27e41ef8a0e 0xb2c1318009020e 0x23a004c88301fa)))) (q (q (q (w 0x9b2047c693028e 0x26004808f10e2 0xda047c41d0f99 0x3f42c180378012) (w 0x97e258803681fb 0x20cc2cf8a370f25 0x243ad80fd04be 0x1f1a01bc037020e)) (q (w 0x2dc09c40fd88de 0x41e4cb8a4e816f 0x2dc34985b70d6d 0x4d212fc8530b72) (w 0x872079c25f01e6 0xc1412fc3310442 0x3cc044813684db 0x9ee286874281e7))) (q (q (w 0x1ef214cc5130e85 0x1c0c3d1435b82fe 0x41409b43718136 0x220a079c0f30eb6) (w 0x1b6407d86710286 0x50c3dc410581e6 0xdc3d181050eb6 0x1a4a082c0f30db2)) (q (w 0x9ec08283f78c9e 0x41415d83f6820b 0x1b643ca85130f26 0x9ee01b87a301e6) (w 0xdc6082803706e1 0x1a4c04b83b70129 0xdc457c85e31396 0x99c3d183bf0752))))) (q (q (q (q (w 0x41401b827b01f6 0x2560cf80f30db2 0x25404bc14307ed 0x1b2204ac0f30db2) (w 0x1b6401b87a307b6 0x41404a874301e6 0xf842df87d684f7 0x2543a184090fb2)) (q (w 0x1e4c1d4827b0d26 0xdc3d181050dc2 0x2545d782aa812b 0x21b401b80f30db2) (w 0x1e4a082c0f3012a 0x41405985cd07b6 0xa64082c0f30db2 0xea40f7852a84f7))) (q (q (w 0x1e8c3ec827b0f26 0x1d0c01b86d90d6e 0x7be0798095020a 0x1b6405180c90d25) (w 0x2ebc15581ef01e6 0x25443680370db2 0x101418a40a381e6 0x1d0c051819e83df)) (q (w 0x41628680a3820a 0x3243ec8853128d 0x3cc35b86d90fae 0x28e0518539012a) (w 0xaaa0cfc3190c81 0x2fcc08287430b9a 0xdc36c8baf0146 0x233201bc0f3012a)))) (q (q (q (w 0xc1c2a64095860e 0x618380008147 0x1552082c3070aa5 0xc1c2a3427b860e) (w 0xdc6183854a8533 0x25f21dbc307081d 0xc1c54043bf860e 0xfde1838a4487c3)) (q (w 0x21f2200c3071471 0xc1c2c8440f860e 0x118e18388c88873 0x3c2040c3070101) (w 0xc1c07540f1860e 0x276183809c81d7 0x91a237c30710bd 0xc1c1284247860e))) (q (q (w 0x121e18389f484a3 0x34212ac30704a9 0x12f410640d1860e 0x1d0c1988997060f) (w 0x12be42985b8893f 0xa0225ecbc70071 0x4840e742818242 0x14ae09085f089fb)) (q (w 0xe4a15ac2b5041d 0x884613436186c2 0x2cc59286388a8f 0x1f4c4cf87588a97) (w 0x154e12d82968a9b 0x2c3423e81e707c1 0x8a408e41e7869e 0x69e0d38ae6823b))))))))) (q (q (q (q (q (q (q (q (w 0x2c1c57c84d10329 0x14720cac0a70c96 0x17c2e343e193ce 0x1efc1b687eb0c3e) (w 0x1e1c1d683a30e22 0x1a640a1831701c6 0x3d444d40e387c6 0x2b0434c436d8212)) (q (w 0x6345c0814308ae 0x16e41828963088e 0xe8e429862d0c2e 0x8841158b950661) (w 0x267c33a43a38746 0x6b40d5800a89a3 0xe8c25941ab843a 0xfec0d6c8530c5a))) (q (q (w 0x1444283850d0f6a 0xe8e0c788130272 0xcdc016802f1265 0x9143ce84b70622) (w 0x140018a970356 0x24042838511043a 0xe8c0c788130a26 0x29f432a8a78805f)) (q (w 0x83430b857917d2 0x1244574839310a6 0x32429a80470812 0x1fec13e8039005e) (w 0xa9428385130a1a 0x6ac09c8221043e 0x8740028003152e 0x63c40983a30a22)))) (q (q (q (w 0x91602383d2805f 0xa9c154850d035a 0x88409c8511005e 0xc54b81ab043a) (w 0xbe002818f1026 0xf941a483410059 0x63c2838513005b 0x27e42428a948357)) (q (w 0x18bc0b841ad8726 0x8840d5864f0272 0xbc409821d10ae 0x87c0d686ff031e) (w 0x143428385110c6e 0xb2017c18f005e 0x144c01783f907d2 0x3c2016c18f0a0e))) (q (q (w 0xbe3ff831f0e4e 0x3c60c787f70439 0x13bc07483fd0d11 0x50c341869905b6) (w 0x214c2dc88b3088e 0x88410f81b501e2 0xb405f80c5043a 0x2fc122818f1026)) (q (w 0x63c016821d0442 0x2fe1a981c2805b 0x2f407a88230be5 0x2b404f80390d26) (w 0x10e414c86d900ea 0x1d6c27a82d50a9e 0xae205ec7050f66 0x21b2078c2b70082))))) (q (q (q (q (w 0xc6a04bc6d9012e 0xa642a740f590ce 0x6ae5548a3c82e3 0x17820d6c2551015) (w 0x2ddc50141c3863e 0x298c3a1421f8d26 0x17f44188300848b 0x9f613a830084ab)) (q (w 0x6f423142a784ba 0x157c15c84ef036e 0xdc42e742a9841a 0x1af412486b68573) (w 0xc4647183308493 0x105c19bc3db0985 0xe8e1fe830e86a7 0x2872223c89b0e55))) (q (q (w 0x197a259c15b02ae 0x18fc35e44b78296 0x1b8444d81470d76 0xde41eb83d903de) (w 0x22d436f437987b6 0x14d6602872a8987 0x155635281410d8d 0x18ba03bc0770fbd)) (q (w 0x160e285856d8c9e 0x30a11fc23f0661 0xf5c3158a77129a 0xf6c1ec88a90812) (w 0xde419b8a3f06a6 0x30e1bc83370aee 0xcde05185d306a9 0x19ba072c0e50555)))) (q (q (q (w 0x137200cc0170032 0xcc21a9c0410086 0x72c19842398472 0xd5654c83308397) (w 0x1e9a1bcc8790661 0x1d7419843d993f6 0x1f543f287248b23 0x110c19845cf8662)) (q (w 0x18643228b808887 0x1ce456c82aa8ba7 0x2bbc18e45e18026 0xf2218ec34504f6) (w 0x1fb42ac886307c2 0xf260ba8294868b 0x1b5436586550d9d 0x29c32243e18d9a))) (q (q (w 0x17c6381895e8bcf 0xf62301caab0661 0xab21ecc863068a 0x1b5a156c4e5049e) (w 0x190636686cf0f9e 0x4c39c8acf0d45 0x2be42f189fc8ce3 0x53c0a682128d93)) (q (w 0x1c9e00986a28e4b 0x11aa323c3a90c8d 0x8dc4bf446b8c72 0x15c62b882928e67) (w 0x1b7a3a5cbdb13d1 0x9ec2fb475d858e 0x1bb43dd44218842 0x1d9644d88548ec7)))))) (q (q (q (q (q (w 0xc6a2d8c4a30b61 0x1b8401c431b88d6 0x274411085488ecf 0x25343af47698ebe) (w 0x1da63b4876b8ec2 0x3a41bf888f0635 0x16e42f4855d0a22 0x1da44298a6d15f2)) (q (w 0x1f7c16d85fc8637 0x193c2e645fd8e8e 0x14443a287650026 0x3b218dc7690636) (w 0x29b457c85e90bc6 0x12ec18d80c31306 0xc6e06786a281db 0x146e28d864f1131))) (q (q (w 0x50c3b4c64f0d11 0xce23b6c1210e1e 0x170c28887390a36 0x3b43a8876d041a) (w 0xb6c12a40ed8242 0x8342e1888e8a37 0xea453a86708edf 0x17a42f1850f0072)) (q (w 0x19c62888a6d15f2 0x12ea3b9ca190729 0x193c34c46718ce2 0x19342d085ec8f2b) (w 0x9643d3850f0072 0x19c43a885110e72 0x193c61046718976 0x1a0a3ccc1210c32)))) (q (q (q (w 0x12ac341479d8c9e 0x30c4c181430ace 0x34c07687990eda 0x3b625d86710a22) (w 0x8cc255c4390a9d 0x1d1416b82d5007a 0x16bc4ff83d30fea 0x1c343a387d704b2)) (q (w 0x11ba338c0e90f76 0x1d9c3f447b98466 0x1dac06485cd13f6 0x1cc457c855d0bc6) (w 0x1d0c12280f48ecf 0x3b4288876701d2 0x3242e6883a81eb 0x1efc3dc89d0848b))) (q (q (w 0xb5c16d87490e22 0x1cac31f87488f73 0x17c03282450f72 0x19c407a87f50e8a) (w 0x3b4288876701d2 0xe24204878681db 0x3b439a82550a36 0x3b6288876701d2)) (q (w 0x2cec3d480c91131 0x16ac2888739133e 0x3b43a8820d0b86 0xea40598a0481db) (w 0x143c1a583190072 0x14443988393072a 0x27c441d40f581da 0x8342bc850f0072))))) (q (q (q (q (w 0x1a2207ac51101ea 0x207c40787a91096 0xe5401c8bb50632 0x3d43a887390a1e) (w 0x2fe2076c0ed0a22 0xc844fe40f58166 0x185420f85f5020a 0x17ac3e7860d0262)) (q (w 0x2be43b085790bc6 0x1d7c34180c9041a 0x2fe41d486e90e9a 0x30c4c180b30286) (w 0x9145fc8750848b 0x10f428880d30166 0x91607680c31306 0x7ec3ce80e90ee5))) (q (q (w 0x5044c181210752 0xdfc07680c30286 0x1da43874245848a 0x4840768143048a) (w 0x10c425f40ed8976 0x4142c74245885e 0x21520e3c1c7097f 0x8cc310872d05aa)) (q (w 0x9641e98a6d0462 0x1eec38687470fae 0x185616387de8a37 0xb5c16a82330ae1) (w 0x17c032846e8ce3 0xf4c3f582310466 0x196059834480bf 0xfec44d863f0ec1)))) (q (q (q (w 0x1ed45eb434587fa 0x11be01c8785120a 0x1aec3ef854509d5 0x1b4c1fe83fb0fe6) (w 0x1af406d825489d7 0x21ac2d987610e92 0x132c11083030b76 0xff41fd84691136)) (q (w 0x13ac19845bb8da6 0x1d7c3a3846f04b2 0x1444076850f0b76 0x146c291861488df) (w 0x2cc19c44eb8ebe 0x143c01c83451076 0x1444237843d09d6 0xd1625d80ed08f2))) (q (q (w 0x3b41a2835f0069 0xd41d180ec806b 0x19c418040358242 0x11be28880d2868b) (w 0x33e42985b9019d 0x13ae0a68c0d0e09 0x89e1cc8227048d 0x1d8411584c10926)) (q (w 0x1d343af87590eb6 0x91e42986170ea6 0x1d921ccc3fb01d9 0x146e28883990026) (w 0x2cc19c83990ed5 0x12ec28780390a36 0x2fe43da86828673 0x260c059814301a6))))))) (q (q (q (q (q (q (w 0xce428880d30186 0x2062076c4bb01da 0xb4c2a343399036 0x146e54e83308733) (w 0x9644e889870689 0x1f143d586fd0e7e 0x1b9c2ac88530b72 0x11fc32484dc868b)) (q (w 0x184c31484f30562 0x188c16a82d70aae 0x7ac23f45bb8dce 0x66c0d341bb8376) (w 0x21541e985bb0342 0x102435d41eb883a 0x16e43af847f8f8e 0x184e3ef85bb90a6))) (q (q (w 0x1856359864f0d1d 0x11f2314c37d07a5 0x124422d880b1802 0x8740ba84c915ce) (w 0x9cc10187590ea6 0x23c43ad43f387e6 0x1d5c30986290c93 0x1024359467181da)) (q (w 0x102447884f48e8b 0x215416c84f58e8a 0x19c407686290c26 0x3b429b86128ecf) (w 0x1d7a309c6290ece 0x1d9e42985b9133e 0x1d923b9c94d0c25 0x1dcc3b347b98c9e)))) (q (q (q (w 0xf6c01c46138c26 0x87610e83308ecf 0x1dce5ee84090501 0x14323eac3fb0ec1) (w 0xfec3b947e58c26 0x1fb41fe86bc8fdb 0x36e3b987d501b6 0xc6a3b9c0c90d1d)) (q (w 0xf5c01c86390026 0x2be42ae88530b72 0x36c33886130fca 0xc6e30983d681b7) (w 0xf4a1abca5906ad 0x16e44a8840f140e 0x281c181467190a6 0xdbc02183368fab))) (q (q (w 0x10e0588a71071a 0xcde21984310a51 0xb9c03f874f187d 0x1b9c42a8b070ab2) (w 0xc6c01c80b306df 0x1ba43a9861301b6 0x1f9439880ed0eae 0xc6c1ef80388863)) (q (w 0xb1c3f287310862 0x193c5c040db81b6 0x4840a086b30637 0xa040a1879c8863) (w 0x14a4074876c8a53 0x4fc4c1452981b6 0x36c294876d0186 0x184e1a781c28a53))))) (q (q (q (q (w 0xc6a3a7c50d01a5 0x484294805301da 0x3a43ce47e581b6 0x48429480530286) (w 0xc7453840e981b6 0x19141a881270162 0x17ac2eb87191596 0xeac37385fb15f2)) (q (w 0x1e6218ec0c31306 0x1d8c1a5831d0726 0x214c316877107da 0x1d8218ecaf90bd6) (w 0xc721a8c6830192 0x36c29487e501d2 0x14c0a1876901da 0x3a606d81210a52))) (q (q (w 0xe8a18dc31b061d 0x36e07480db0242 0x235a074c2330609 0x48647a81db03e2) (w 0x1f2a0edc2c70fa5 0x267c3ec41f1909a 0x1ea427387a68467 0x654341431d89ae)) (q (w 0xad609282b48757 0x14a61cb8a11141d 0x136c26b83bd0761 0x1d8e1a586da8763) (w 0x53c01e81e5038d 0x5439582bd0152 0x24145a78296838f 0x10860a984208ed3)))) (q (q (q (w 0x1d5c41485050ebd 0xae4193479d8eb2 0xae605980af0152 0x2523f2c0990359) (w 0xa5c031825b04a6 0x1fb637385590fd6 0x94c3f283250129 0xa5c412845904b6)) (q (w 0x1ba43a9817f105a 0x15643ac87310eae 0x1e22192c6e70bf6 0x21a402081e3020a) (w 0x2a405781290b2e 0x1df428f878483c7 0x1ffc3a647898f02 0x307c3f2c7570ea2))) (q (q (w 0x5fc3de86828feb 0x173405987668ff7 0x22e04587348ecf 0x126e05a849b1795) (w 0x4dc39b81ab1215 0x2f2c07589c08357 0xc644f9838e901f 0x20b43ab88eb08aa)) (q (w 0x1240d54811899a 0x28f2024c137173e 0xc720d5c73703ae 0x29aa18ec2591796) (w 0x1cde3be87851226 0x280c3de8441042d 0x6ac4c681368883 0x1a0c05387e49027)))))) (q (q (q (q (q (w 0x1d3422b8aea9037 0x207e3ad87570ebe 0x290454288230a61 0x1f7c32987a69053) (w 0x19543a646538ebe 0x233c51448318ea2 0x20ce36386d51156 0x16fc2298aaf009d)) (q (w 0x12962528316809f 0xe41d5c3ab0ebd 0x61e0c383309097 0xcc20e6c1cd0661) (w 0x63c19841d583aa 0x64e0c98330831f 0xcc211ec23d0661 0x62c19841d383a6))) (q (q (w 0x8ee11d83308317 0xcc211bc2370661 0x242c1984215842a 0x156e2ad833090bb) (w 0xcc242fc9070661 0x80c415444d889a 0x196e32d83309057 0xcc2431ca2d0661)) (q (w 0x69419841898312 0x21b65538330834b 0xcc2438caff0661 0x2aec1984873964e) (w 0x21f655b833090f3 0x2dfa445cb570661 0x304c198488d8406 0x1c5e38b83309123)))) (q (q (q (w 0xcc2090c2030241 0x1ac419848999756 0x227e49783308d63 0xcc23f9c7f30661) (w 0x2834198400b8016 0x1c7e38f8330914f 0xcc20eec20303b9 0x12c19840b98172)) (q (w 0x22a64ef83308097 0xcc2304c6090661 0x23e4198436386c6 0x22d649b8330915b) (w 0xcc245bcc450661 0xcc19848af915e 0x1ec63d883308067 0xcc245ccb9f0661))) (q (q (w 0x6bc198463b8c76 0x9361268330835f 0xcc2013c0270661 0xd6419844cf899e) (w 0x1286250833086b3 0xcc245ec9530661 0x221c198433f867e 0xf9e1f38330910f)) (q (w 0xcc22cac5950661 0x221419841d783ae 0x23165ef8330910b 0xcc2101c203093d) (w 0xb4198449f90ae 0xfce1f98330805b 0xcc20d5c1ab0661 0x1ccc19845298a52))))) (q (q (q (q (w 0x12602483308e67 0x260a198c8130661 0x941a148138186 0x2f2c212402580e6) (w 0x5d412f43438836 0x16ac52783d304bf 0x108454d4425841a 0x1b9c2d585fb03f2)) (q (w 0x88c4b141f9841a 0xa5403d855105ce 0x16ac22d84f10522 0x83410b894d0c96) (w 0x1ba43a9875702fe 0xaa609982a88843 0x5fc14a809b016a 0x258c112820d0b56))) (q (q (w 0x2d411282a889e3 0x16ac14a89630136 0x272434642a9841a 0x154636a88f10db2) (w 0xb6c346c37d12c5 0x1b7c5c886d910af 0x154606d86c70aa2 0x214c2dc888f0c91)) (q (w 0x23c444e46498eae 0x21543e384f49193 0x223c42985b90c92 0x1baa27ac8530b72) (w 0x192609c813710f2 0x1bae4cf8afd042d 0x2154110889b0c92 0x16e427a85d513a2)))) (q (q (q (w 0x2742324c55110a6 0x261c32488cb86fa 0x192446585d48c93 0x13d627a88530b72) (w 0x18c639486310819 0xa341fd84090661 0x1d140a387728663 0xcc619885508c93)) (q (w 0xd6c06488f10d25 0x13d4409820d0b56 0x10d427a86490662 0x178c478821e8663) (w 0x1c740d5421f95f2 0x3ca324c551051a 0x87c411853111e2 0x75c19884f51026))) (q (q (w 0x87e324828d0aa2 0x1f2c16d845f076d 0x1d5c37e87ab0f8a 0x214c2dc863d043e) (w 0x10fc10b421f8662 0x188c4188a4f063a 0xede10686e70b56 0x117e327889b0d19)) (q (w 0x204c34185e70e99 0x16ac22086848c93 0x110657c85e3041a 0x280c34c837d09fd) (w 0x117c3248441063e 0x214c57c85b90bc6 0x22c222fc73d1026 0x524335423f847e)))))))) (q (q (q (q (q (q (q (w 0x336066863b0c2a 0x1a3c0a5823f0cd5 0xcc410f845f019a 0x1c6a066c55109ea) (w 0x1e0210fc76109ce 0x6f415881f90a02 0x1cf440f81330832 0xa4414a809b016a)) (q (w 0x214c2dc855102fe 0x1b9c2fd820d0b56 0xcc406684790a6e 0x1f2a22fc4f51026) (w 0x117c3ab87c5175a 0x33419888530b72 0x1ed431883b688bf 0xcc452786830c9e))) (q (q (w 0x16ac1ad817f08be 0x13d440980cd041a 0x88427f87fa876f 0x18c4458864f0f2a) (w 0x3341ad845f0662 0x1d8230ac4f51026 0x1de4278468d8842 0x10640de82b103f2)) (q (w 0xedc30a868d0266 0xa4414a809b016a 0x214c10685b90b56 0x204c2a8847902fe) (w 0x336066833109ea 0x1d5c0dec8570f95 0x33622f8331019a 0x7e642985b908fd)))) (q (q (q (w 0x1d7c0fc840903d9 0x21e431542b1819a 0x88409c81370112 0x16e414681d709fe) (w 0x1f7c16d850110a6 0x1d7c42985b90562 0x3343eb80db0dba 0xede28486ba8663)) (q (w 0xac420cc8570fbd 0x33619880cd0ebe 0x88410e81751149 0xac610685ab07a6) (w 0xcc6219842d09ad 0x7940e4807b097d 0xa5401e8015029e 0x21a440a8a4f0522))) (q (q (w 0x5dc396443382fe 0x96416b8a4f05aa 0x140421987570dfa 0x10cc280445f8456) (w 0x14e406644338456 0x12fe21d80cc88ff 0x2da227ac2b10d8d 0x8342d58b3b0192)) (q (w 0xc5c20388b28aa3 0x30e4083440787c6 0x8342d5828d02d6 0x964198845e820f) (w 0x4dc06b833e88bf 0x16e422f87d8867f 0x8342d5859910a6 0x1fa222fc6e70c46))))) (q (q (q (q (w 0x141403880b30b7e 0x18dc14689e10ea2 0x3343ad87f10aba 0xba30ac4bf0ec2) (w 0x2cc4f4863912aa 0x18543a6850500e2 0x214c2ae85e30b72 0x1d843ad86c70fe2)) (q (w 0x12fc14686e90eae 0x71c155402f819a 0xb1c36f8bd517ba 0x11e44f0820d0af2) (w 0x71e0178637097e 0x1f643c3876700bd 0xcc416386df0e22 0x9640e386e70c46))) (q (q (w 0xbe15884bf005e 0x1b7a0e3c5bf0aa9 0x73a2aac81301ea 0x16fc29a46158b7e) (w 0x71c229855505b6 0xbc346c0cd097e 0x16962d283168e37 0x1c7641483fd0939)) (q (w 0x169438e83e31035 0x1d843ad87f10bc6 0xbc40980cd097e 0x1c84395402f8e36) (w 0xbc2df85a59136 0xbe25f80cd0e36 0x214c2dc8c390465 0x1a3401784bf02d6)))) (q (q (q (w 0x1d5c219875a8467 0x16ac2cc88530b72 0x21fc22f468d841a 0xbc119868d04b2) (w 0x12fc066851708f2 0xf8c24e402f88fe 0x117e0bf8a4e8467 0xb1c10685ab0f96)) (q (w 0x12762df876488ff 0x129606684a5005d 0x1d5416984f91589 0x6d446b82b7047a) (w 0x136436044bf91ea 0x214c2dc86df0d32 0x3bc000856a89b3 0x16bc07880ad016a))) (q (q (w 0x13e6106855f160e 0x15ae3ab8a9b0e99 0x26c05988930d8d 0x1a3622987510fca) (w 0x1294146850500e2 0x1b060668af90bc6 0x16fc44d85cb0e55 0x96425f82c708a6)) (q (w 0x334106855f0d82 0x134225fc02f0c6e 0x48423f44d186ee 0x12fc3608637005e) (w 0x33223fc0cd0a72 0x11fc40984a50d1a 0x226c2d2853488ff 0x1bfc57c85e308fe)))))) (q (q (q (q (q (w 0xbc252863708a6 0x14e406685bf019a 0x336287802f819a 0xd436385510eb9) (w 0xa340668071005e 0x5342b840cd8562 0x293c16b82d50336 0x8342d5885507a6)) (q (w 0x96437386230662 0xac63fe89fa8337 0xdc42bd82d701e1 0x13a41d081850b0e) (w 0x16ac05a80ad08c2 0x2c1c10b864b107a 0x204c12c8a6d041a 0x61636386d10d7e))) (q (q (w 0xd421e86dd0db2 0x1daa1b8c0cd005e 0xe86061884b0192 0x9642e44461819a) (w 0xdc6230837108ff 0x4dc06580890229 0x1b7a044c0c30272 0x32e36e84091426)) (q (w 0x163c149815d16e1 0xa4400d81050b12 0x38406f85a10b5a 0x1f1c07e82550b72) (w 0x11e4065869b05b2 0x6e12c86bf087a 0x142c065c7f307c9 0x6c1c380df8186)))) (q (q (q (w 0xdc401780350d8e 0x208c5c688428037 0x29c15840e194d2 0x208207ec7950f52) (w 0x3f607e84e70c66 0x1e9c2fa832101d5 0x17f40a9841f0f0a 0x18b41e5831d01fa)) (q (w 0x16842f1883d0c42 0x25ec59d85a90b46 0x3ae23c828d07fa 0x3f635e81490ce9) (w 0x128208ac8590d59 0x104a0aec5c310ee 0x1892065c0c30196 0x3f408a863302ba))) (q (q (w 0x32c3da863b050a 0x118421a80eb1136 0x6c06688130e7a 0x6e1b8802f087a) (w 0x82c082803b0579 0x293c1c2809d02be 0x2d405682d705aa 0x2c1c40989630b56)) (q (w 0x30e41158259041a 0x1b6436386bf0da2 0x1d7c4c3875a8197 0x30e43eb40cd8036) (w 0x261c204812a81d7 0x45450987d8822b 0x3ac066801b130e 0x82c04e40cd8036))))) (q (q (q (q (w 0x35c2d782bd05f2 0x293c198814d026a 0x16ac311809b015a 0x204c10686e7160e) (w 0xe84066409d84b2 0x157c29d84fe81d7 0x45616d85c30b56 0x6c065809d01d5)) (q (w 0x32e066802f006a 0x33606588cb0ebd 0x1f7c2d887c70d75 0x214c2dc88cb133e) (w 0x336065802f019a 0x3ae05a817d052d 0x45c0f68385105d 0x28c082856901de))) (q (q (w 0x3c40a781b701d6 0x2b1416985af056e 0xd0c26b83ad09ca 0x157c311833109b6) (w 0x11e410686e70b56 0x106c12c8813087a 0xe8406640ef8242 0xbc01a80ee81e3)) (q (w 0x3c406680cb0036 0x27408a86de8197 0xd406580ef841a 0x3c4066801b005e) (w 0x8ca00dc02f0976 0x140c00d40358b7e 0x21c409401b805e 0xb6c27c402f84b2)))) (q (q (q (w 0x10745e5802f0d7e 0x204c12c86e70c46 0xac1fa8396805f 0x26c440813b0dc6) (w 0xd841888175052e 0x96400d820d0b56 0xa41ea804c8057 0xe5415e80d70276)) (q (w 0xa3401588b9036a 0xd143e440298036 0x8c416a81708057 0x21540a6818300fa) (w 0x16ac5278b3b07a6 0x188c12c8331041a 0x214c2dc80e90dce 0x7ac3e2404d817e))) (q (q (w 0xcc453686070e0a 0x21e373862304b2 0x111a065c2fd04e1 0x1e72066c0d701f2) (w 0x18e41558071051e 0x17ec1068579051a 0x2af2078c01b0dce 0x2564022885505c6)) (q (w 0x3a41fd87610132 0x1d5c26687590eb6 0x181c42985b90ea6 0x9c207cc01b14da) (w 0xa3436b80db0aa2 0x1f1208bc0290036 0x16dc35a408f811e 0xb1c26c41358d22))))))) (q (q (q (q (q (w 0x53606d88ce8277 0x3e41fd87b90275 0x6de28286048277 0x1b543be802b00be) (w 0xa340a9808f083a 0x1b9c31182590662 0x181c02687368417 0x188c20e84db14da)) (q (w 0x4da118c2590dce 0x3e41fd813b019a 0x3c42df828081f3 0x188c14680db0196) (w 0x6c3ac87570dce 0x1b1a078c7510eb6 0x6c14680f10092 0xd4c56540f181f2))) (q (q (w 0xef41d780d10277 0x2be42f584db09ae 0x125424b86e70c46 0x29b4303834f08fa) (w 0x94c09d89be81a3 0xd3c23e849701a2 0x17ac078874d1836 0x1d4c536860715f2)) (q (w 0x1d443ac84cd0eae 0x16e43ad80e901f2 0x45c068c01b10a6 0x1b3c2048b8481e3) (w 0x3d4138411781b6 0x45c06586cf051a 0xa34014819b01e2 0x1b9c311820d0abe)))) (q (q (q (w 0xa6068825901f2 0x1b3c06785bf0d59 0x107426b814d0196 0x76c37386230336) (w 0xa414680f904b2 0xa3402480d10036 0x1c6402f40298036 0x1c43ee84370166)) (q (w 0x96419885fb051a 0x197202fc6e70c46 0x13ca065c01b0812 0xcc42be862711e2) (w 0x107442985b901d2 0xb5412c86e70c46 0x306c37740cf85ae 0x2152078c14f0dee))) (q (q (w 0xa3401580f1019e 0x1f72067ca6d0c0e 0x107426d8505009a 0x29b430386e70c46) (w 0x33c0cd804d84b2 0x34401485230196 0x2f2065c01b01f2 0xa4405f8b3b0306)) (q (w 0x23c0dd89930602 0x1f341e98781010e 0x16e429180cb0f8a 0x17ec10685ab10a6) (w 0x6c53686070dce 0x21e01480d104b2 0x17c26b85050299 0x96437386230416))))) (q (q (w 0x21c07c802903b6 0xaa02fc0d10036 0x4fa015c28d0462 0x134038879f0e42) (w 0xa3402f802b0a0a 0x21c07c802903b6 0x21c2ea80d10036 0xeaa014c8530b72)) (w 0xae40980350192 0xcfc21b840701b5 0xfec409802b04b2 0x13600d86e70c46))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(4,1080984319642722416),(5,98967590600750),(6,981883686357368922),(7,1053922586415644778),(8,16980435151),(9,12215099446),(12,517972787932028935),(13,15772106807),(15,10847144921538958262311),(18,8597218683924046545041),(19,1058448726903808046),(20,72544035516884413176987680),(21,9334890234053535391777),(22,129204898291758),(23,3204930237147350653107954004533276),(24,824251650810216583),(25,6899793932026177134622),(26,136901680381985),(27,16107331696),(28,14362820694),(33,30510028758989411291672900727860142936095195283470),(35,16979787809),(36,70730646882077102776246318),(37,1080966727187955758),(38,76473044430631957994782753),(39,138555176501278),(40,68727597850653),(41,86871888511009),(42,918820095622463624),(50,15532703508846111809567),(53,963884132261617799),(54,11806997197535364636704),(55,16979836961),(56,14362787926),(59,9298276034512545579121),(64,963221926005094775713949827087),(68,65893320177535263800754209),(69,4868357723081181487352938687283231),(71,8855491124144945102947),(72,1099002565838987378),(74,264949393471234821048244518918),(75,131951999451169),(76,4612203994514123972650),(78,5866582561836069412897),(81,1787947744971800582),(82,21476384800),(91,10671562899),(92,100066228879406),(93,100615985512601),(97,1761313),(99,7600770207383070752783),(100,2072729),(102,623987975351360512477048037431),(105,12214255649),(109,16644522015),(111,74962293187168922377764897),(112,1134994527809118332),(113,623997043032719737165170597910),(114,409845160357314579),(116,175929444081696),(117,11437373169107428827143),(118,136354945515551),(119,76166569652601208942370846),(121,131952066846832),(126,1134992877669023777),(128,707150362641645626),(130,1823976541990764550),(131,72544035516884413176995872),(137,139100771770541),(138,15975443381011771482159),(140,3579439764158967585178246059538173872339894287),(142,1360130521329647633),(143,6107578442),(144,9335137998015013797935),(149,1080966175620202528),(150,1288047087694594062),(151,14362230870),(152,856757880895007686586643243027),(153,10671538203),(154,11806970135259026112571),(158,10551929455767118389273),(159,63228026216474),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,15975398314778928013358),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(179,59487983428382150590640564383324520527),(181,1080966169043001376),(182,15053047625036465766440),(183,1080950775141892126),(184,247603725516224686323537100806),(185,194621209362531),(188,355810211233259546),(189,424),(194,30907755822332921302740002991589564446),(195,100616656707630),(196,765704855117422638),(197,127004935774254),(198,1116979579208007713),(199,100616522227758),(200,1053928081825472543),(201,127004801294382),(202,544998782669348889),(203,1035927981128999046),(205,4243210536554473046048),(206,7302553858654636807934968194465862),(207,13893214279),(209,623987672086856398450318598176),(210,101716235460654),(211,517972787999858726),(213,8671005642624014008366),(214,20605366676720917908702815054700265506),(215,1035930730847363118),(216,623996742093032377855052742828),(217,5756041752418271371295),(219,1121496366464622615),(222,1135039612684386363),(225,463918595677175822),(226,85214298890254),(227,1121498572400312353),(228,10994736881380184383498),(229,102815948431406),(230,129204227498030),(231,113810057953313),(233,102815813951534),(234,129205167022126),(235,1058472368484212782),(236,9335137998015013806219),(237,1135035756071837728),(238,8633923006042299793455),(239,1053956124741828779),(241,2150190451166623591223145204506647),(243,60149737269758787654810196241998233606),(245,492749472769627473792103545274663564492832),(246,1139547055636545569),(247,2072791),(248,9298194897142962077738),(249,1253517),(252,1139547053220126752),(253,711654508266266652),(255,12322906976431257542670),(256,886401642377635721902182555727),(257,8855473083357954695190),(262,432),(266,97318256042030),(267,991336),(268,96768433111086),(269,8523359635189078581294),(270,11812519982),(271,7626810007715084200255282056421434),(275,500916415749506926664019004609357670637602),(278,11142342353119804121105),(282,47834259308566),(283,97318390079534),(284,132503030833198),(285,97318121644078),(286,132503030800430),(287,16174424110),(289,136905372278929),(290,202317723639856),(291,5111781310923889676399085554622498),(292,9298276037809067155484),(293,36574175471412439111032854),(294,9298240006267967332398),(296,1393953121746632990587091135090559083788517382),(299,963870386419859479),(302,11289668611578937106450),(303,3288711207),(306,102816485367922),(308,102816619585650),(309,64684246675877802044678174),(310,175933000892448),(311,819754100241612915),(312,16711598166),(316,1116979572227964958),(317,1841990940500246534),(318,175925417631776),(319,1117019162029203486),(321,1671368),(324,486447589735653418),(332,1751918947952836614),(334,170434436194342),(336,1630361895557537869),(339,96725355237781912846336018),(340,393695158848245010389677760550),(341,17594266632214),(342,74055340563570306096980055),(345,118210050646062),(346,747734222024050808454564274203),(348,193140409412957761349448032266),(349,34759975013172765759062041),(350,517946396431958042),(355,8389091360),(366,11585118260682304167978),(367,4612231017211802509372),(373,2515266397298923014271456770277404),(377,1630431714076123171),(381,4243233054552609906714),(382,111829881547431942942285874),(383,777520040665255825968759955489),(384,21475328032),(385,175925887369248),(386,21475229728),(387,3691298838),(388,10551947481160811274251),(389,270233571908861974),(390,216190376380416014),(391,120407127719969),(393,2072776),(394,1761484),(395,2040012),(397,1035948321422491681),(401,15503638614),(402,38884584291486334148847883814657450006),(403,12027664488512367419398),(404,10551893420373096783894),(406,481935193746874447),(407,8560329705973458714759),(408,203417369485362),(410,15503843463),(411,208915598712892),(412,579425459663894030720105799722),(419,16980517037),(422,9335151511563211866284),(424,102262903357464),(425,58830448975883),(426,102815948292142),(427,9298276038364058403023),(428,1058472918575538222),(429,11437445244293988343833),(430,1085496717511073962),(432,14698537099),(433,1058470171138678830),(435,8634062630277010899082),(436,3154452512),(438,1134994527674785853),(439,20771499883880000182899046885772976150),(441,136905372565680),(443,3154378769),(444,129205167005742),(446,1974321),(448,8043708243427744768027),(451,10604453918),(452,927827290380279867),(453,70730646931632084994351118),(454,1504245711217672206),(460,12685025312),(463,188030649032726),(465,14698135585),(466,2332724719933924086383570313297926),(467,896306371617738378730550288463),(472,916177787546131378791088799762),(473,986406529451647123),(474,120410684416114),(475,1116978477548396576),(476,104576326629737570555781146),(477,8080637785666051260531),(479,14942272545964605792262),(480,13356005721448724906026),(481,74959230379085955229679648),(483,569514684466311547505743290383),(484,170435509936150),(485,188022327394326),(486,1540278906820018198),(488,1761487),(489,393248),(491,1761394),(492,127248593081348227099713558),(495,391843406298734618),(496,69521278372140895469199390),(499,581901641973919734512166715438),(500,1671321),(501,1558308699096408090),(502,190221619118106),(503,1558295504352788506),(504,9335169526511544483992),(505,2219321452594401124769625495991082691320024293745237540908),(507,255045873156951779398740230154),(511,139102919393461),(512,411077715827796721407849408258558233034758),(513,58829979639834),(515,16711401505),(517,8634004010904221769771),(519,14942074387581001416719),(520,1396179110094872614),(521,85772108693537),(522,1121499673859096746),(523,14429708423),(524,1135043461713428539),(527,194620672491619),(528,69520097379653075266363439),(529,15705333875),(530,517946396431990816),(531,15705358563),(532,129207784169611),(533,8338874180054748971122),(536,126450682568735),(537,6491138687271034112440052677533743),(538,16980517099),(539,7505070978810781734718419558088734),(540,14351814606019314769930),(541,2072825),(544,62265288065343995800830007),(545,129205166882862),(550,1049465718582886446),(551,32438814482449),(552,50031738830877),(553,2040027),(558,9334980326390671826968),(559,11437499296285878313007),(561,247605841542286926641138581510),(562,13282196226605859799080),(563,16175136817),(565,470998320466051795553780915749505871372314),(567,15502589985),(568,62266394973562410019053594),(569,7018293144695921463842028973703194),(570,409868250168680467),(571,1117020816129253544),(575,87418892410935),(579,143617366974359995321851920390),(581,98968060395688),(582,842273747646120104),(589,4125794409231288888138392282597397246993645578),(590,138555176730656),(591,132502292406318),(595,1085496717980688557),(596,8389091376),(597,2028377149487147582856308617043978),(598,3991996744684384869592982791661288652735299618),(599,321),(600,120408805466259),(601,8670951612621752713350),(602,15906717885),(603,837748699420696601),(605,1892466),(606,963874235381686358),(608,13577366650333239574575),(609,1134993977985957921),(611,32438747373585),(614,8634112156672665083962),(615,1139513521672708142),(616,11807051193449007407136),(622,58830449360938),(623,15235178610),(624,14161436786),(625,1139535512979595432),(629,1360219032015683619),(631,32989308600346),(632,393696066022346665017970450479),(634,6862450034437997723678),(635,139104664068210),(637,626472622134709627167352127603),(638,113809922727967),(639,175930249535536),(640,175929444237359),(644,3959685149),(645,86871620321313),(646,1499250),(650,1117019165787865203),(652,206716307144808),(653,96768432128039),(654,25233924212),(655,206716307120231),(658,247723820377620494),(659,9150666053128802877545),(660,8486434630092149047342),(661,819738698756382743),(662,13873068562593222631478),(664,9298240006262598221958),(667,1135039062928728179),(668,2039922),(670,481918149437284378),(671,1950106471098531871),(672,7600878292668978028559),(673,129205166981166),(674,9150512881256066441231),(675,11878760480),(676,139104396042416),(677,26297162157928485549760538),(678,11807051242935553966112),(679,14315123789751604543522),(681,11437499269896189689875),(682,76168156365358509897211937),(683,15089887040847405711394),(684,3449143),(685,129203757473838),(686,3514655),(687,3547451),(688,8634112154473641828406),(689,15235178663),(690,927843788289327136),(691,1695897),(693,7261672152791911627048988138987567),(694,86871687430177),(695,3383583),(698,7261716728910819203424703360581662),(699,12550660235),(700,3547423),(703,3187043),(704,3186983),(705,10604380193),(706,3186987),(709,3318099),(712,175933269327904),(713,481918149437308975),(714,6936818029516498550830),(715,463901001343385614),(716,3547439),(717,3186995),(719,8855256894083166822423),(720,3383607),(723,129207784136843),(725,3547447),(729,1711436585998639164),(730,1135020366264647741),(731,175925820104729),(733,1139547057649811488),(734,3948067152569081397327),(735,2039965),(736,216190376380383246),(737,3547457),(738,47832447205401),(739,2028456387322359838346022978994186),(742,83566574952471),(743,71031291376486438624559135),(745,69520835398051855727861782),(746,11807051246234088898592),(747,3514703),(748,711649014735487006),(749,981863889644036127),(750,74962256289203565623631904),(751,86441553801710807428620317),(752,8043600100958507622422),(753,3514711),(755,463918595677020185),(756,3416411),(757,3514715),(758,226515569549344),(759,1035908187906162790),(760,103371644061222677013782550),(761,1080944184179867760),(764,1080994217395323052),(765,3449191),(767,13245325261404917006384),(769,1058470170803527726),(771,3416427),(772,132506654679086),(773,3481963),(774,4612231017210795745367),(775,11585118278274758623263),(776,15089999657227509891106),(777,3948067152569081389070),(778,136903090487329),(780,927828394858102817),(781,842271545871089778),(782,91277847448039477437923375),(783,5839044630),(785,3449203),(788,1974304),(789,1116972981198831736),(791,86871888756769),(792,76171477306278916193378460),(794,238047421792273),(795,15436898419),(796,10551929453568162258970),(797,1085454931639541806),(799,68727597850684),(800,70730204191729133478862878),(801,1558330690402738255),(802,56630687948822),(803,37783212025546253091168285),(804,62266542583552594552479777),(805,991348),(806,1396163716932059167),(807,1286297),(808,16175136973),(809,63145348291008883589319002928257589277),(810,517970588104056911),(813,6899902023371278147630),(816,74962256072979097403523103),(820,1135033560404377661),(823,517972787932479526),(824,2535600812170845502468571661484047),(827,9297807598024261525520),(830,684627416971264024),(831,98967590625448),(835,1116978477548183583),(842,9298239943588489093232),(846,120410953343179),(847,9335151511563211866289),(848,12282224793),(851,391843407305375775),(853,10671579283),(856,6936818037214422122542),(860,9335169523759611019379),(865,981870490875019297),(868,63228026216518),(873,1794248),(877,517972787932512298),(880,1761437),(883,420),(885,792357796619900052575716073504),(886,25233924197),(888,927821796849270862),(890,1638557),(892,981864992377716826),(893,175925014822929),(895,9335137998015014060238),(897,63228026216470),(899,1053969871657287846),(900,34760565381070958293868591),(901,1666451723256750181),(903,981871590655082529),(905,1135006073687965820),(906,65893357062023359596052636),(907,6936818045460759494702),(911,1058448728715903022),(913,15053083657681976754216),(914,166029410197518),(915,12214255644),(919,1135007165749575709),(921,129204227285038),(926,207),(933,3209981187697836023822),(935,7650852897),(942,1134993971475644446),(945,914293953456300074),(946,138550948626464),(948,51512250300960634298956224269637640214),(949,1135043458022400058),(950,119852807495711),(951,139104396075040),(952,6107578394),(953,139103656787992),(957,132504842797225),(961,32342566095827116572925966),(964,13873068568094002757710),(965,7505115550092362133623752429551632),(966,98967590600871),(967,9298276019114752237646),(970,138549002207256),(971,842273747041992818),(972,113254932422687),(973,579422134970316159343226077299),(978,6936818044912748806259),(982,74962034856219285826510962),(984,1085466478256726062),(986,1794201),(987,1103481976277581939),(990,1396163716931960857),(992,119860593516682),(995,175925820129309),(999,517972787127312463),(1002,1000352269497775491762478137376),(1005,17044175241230),(1006,7505070978810781986970028349177906),(1008,1612416773058781282),(1009,6899902032168378056819),(1011,113648177664750485859344414),(1013,17594266599438),(1014,156547669236452464418905822690118446866454),(1015,544997684231397408),(1018,569518312129340214870402351126),(1019,1450016),(1020,8855491084563197567006),(1023,103367400792108542871592982),(1024,68727597858920),(1025,16175169585),(1026,950359589014364275),(1027,70729761325728686972256298),(1028,3481959),(1029,517973337956999210),(1030,1693422187489157224),(1031,503637012845616319352831089184252593659910),(1032,3992176435210577874688896659963236571008131119),(1033,704545),(1034,11142297321521979711530),(1035,175929444130848),(1036,70730646877534465519370282),(1038,1695815),(1041,10671562887),(1042,70730646787462470421659686),(1043,11142315338119512449038),(1045,8670987639222432776239),(1046,7261682063565781206096727329161263),(1049,61481906586361469475084013708197158942),(1050,1139543212648317130),(1051,1139513522008596634),(1052,963850593868234838),(1053,12214755382),(1055,1441281085924556832),(1056,13577348635934797389872),(1057,1134987379708313724),(1058,57493857411620293063866376159171895322),(1059,93698650796019503876988959),(1060,64683361205123622986244126),(1061,74961296860323657812492343),(1062,68723436568618),(1063,927828394321231905),(1064,3481903),(1065,413),(1066,491552),(1067,16174260283),(1069,26391433527334),(1070,1053944578527420462),(1071,11409891374),(1072,23878314290927109606203414),(1073,139104395567150),(1074,7261716728910819167369514036420638),(1075,3209981194294905790490),(1076,463901001410535438),(1077,3416445),(1078,71032730812578761746235438),(1079,16980181180),(1080,824246153117777966),(1081,500184299868538469886584078382),(1082,842260551895662682),(1084,96767157788718),(1085,594280738806936846278479700010),(1086,96768365748270),(1089,1548320),(1090,6899793938073491087390),(1091,132503701921838),(1092,9150566911256583331915),(1093,8633913992795328143406),(1094,1080958478300839983),(1095,1441290985154633760),(1096,1085468126920122414),(1098,9150566931048664883227),(1099,8486484121853924925523),(1100,71031291808886434852552750),(1101,138550948626493),(1102,1035930179346415677),(1103,127005405274158),(1104,886401642377635721902182293551),(1105,1135035759427665981),(1106,170434973065254),(1107,1058449279075696686),(1108,1062978719843835950),(1109,8633787858466026315806),(1110,129205167063086),(1111,102816149495854),(1113,86871888822305),(1114,132502493650990),(1115,127005002620974),(1116,1035941725963894830),(1117,14430101639),(1118,842267148361449518),(1119,8486484158686758821927),(1120,13355966599),(1121,623996742093032377854448730280),(1122,8671005645374336581678),(1123,102816753819802),(1124,8486340029207112720445),(1125,16174227488),(1127,9298275992726473170974),(1128,70730241089747271422206090),(1130,8053899350),(1131,139104396075184),(1140,118211325395022),(1141,13208332681418425950255),(1144,8121098343),(1146,1139543212648317098),(1152,1859767),(1154,355810211233259542),(1158,1010267275345448851108805279782),(1159,487304290122605574901487157182466651111458),(1164,131951059410991),(1165,1711436585461702716),(1172,8486322008206566809616),(1173,1914056233065988110),(1176,810742502202212376),(1177,136353804820632),(1182,7600900817820719300686),(1185,8486186851289478258712),(1190,8389599347),(1192,1441220608355901472),(1194,175930249314333),(1196,13356005721448725102666),(1198,16174678121),(1200,12765628834200219279389),(1201,491568),(1202,13892804747),(1204,14315123789751940145186),(1205,75264229273503114548084790),(1207,10671570967),(1208,9298194903193631940710),(1209,14698537165),(1211,15772278989),(1213,1302551),(1219,66528037167136),(1220,69519064483545852848431127),(1221,132506989830176),(1225,13208413748962376736809),(1227,8855473083357954695207),(1228,16174678125),(1232,9298240006267967471818),(1235,12282224775),(1243,14020088512500852465771),(1244,132506990534857),(1249,1085496717980950733),(1250,13318999609771288756258),(1256,8120565792),(1258,1135039612953878729),(1262,1612416773058781222),(1264,9298240006267967594703),(1265,13651153627726985224245),(1268,10551929453568162258958),(1273,1135039612953886923),(1276,13893181575),(1279,32438948806682),(1281,1540278906014588953),(1283,14905419600110645796898),(1284,102816485294234),(1285,819754099772031030),(1290,12550660253),(1297,3288653839),(1304,62126433886240),(1312,14698143883),(1313,1058470171944542378),(1316,11031603344631304355874),(1319,1396179110363324454),(1320,29922832695026112912244742),(1322,76171182131347188388020378),(1325,126458200121478),(1330,16980517071),(1332,10671595659),(1334,416),(1335,129207784546474),(1343,1441214007192444960),(1348,130304208887976),(1350,347),(1351,810742502202261534),(1353,102816753819818),(1359,4612167953620597465117),(1367,138553096478876),(1377,139104932315166),(1379,136899801301022),(1381,1558304301049831450),(1384,15772377295),(1385,623996742093032377855321178280),(1386,9298212975317508284491),(1387,824252750724522122),(1389,1053962173465305226),(1390,136905372336297),(1392,7600878300365559554063),(1394,11812552750),(1395,13208386729564038815782),(1397,108202698242195238399959087),(1402,100615985537171),(1403,70730646931632093517660294),(1404,428),(1406,9298276032309361516649),(1409,235851083202582),(1411,3691397142),(1412,11409866798),(1413,8855364983772758269967),(1415,8043492070650799120522),(1417,86441406191725022686732313),(1420,124806650757288),(1425,9150404784419448447030),(1429,13892903047),(1436,8486430102296889712670),(1437,1396179110363324438),(1438,1139513522210095258),(1442,1630416871810228266),(1443,1053941280395296874),(1446,927840490828922958),(1447,8486430115490425069607),(1455,963870386016215063),(1457,1035926881885814886),(1458,9150620988537844391975),(1459,1396163716931960863),(1460,711652309847171095),(1466,11807051242930184871984),(1467,8855473096552094556231),(1470,8486322015906839584791),(1472,1035914785915191329),(1474,94906506713487256041439262),(1475,747805852612901954708832616486),(1479,9334903784441547784225),(1498,8043744286519219970071),(1499,1896063275570085919),(1500,981871590655615111),(1503,596757829582484924594895847593),(1505,6973711525362110013470),(1506,9298240005716868702286),(1508,1080962878159519856),(1509,111829881506892948957519927),(1511,108203104088588605979025455),(1513,8855491099955487432747),(1520,9298212957725321977899),(1526,12765664862997775466522),(1527,139098825097246),(1528,9150638968851158327395),(1532,63225878470678),(1533,136353804837016),(1534,8486484144393913065499),(1535,842273747645841542),(1541,594280737478681213076291051552),(1542,1360149213027319846),(1543,12483747926),(1544,63779392733266),(1547,203417369329699),(1548,104580717400720310446309402),(1549,109412029908202684592807978),(1555,4026925088),(1557,29058531360),(1564,7583686688),(1565,2312442300355490579888528234397719),(1567,2312442301262406305528384630046738),(1569,9335174029561348718773),(1572,12683968544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c17e828f1049 0x1d643a887f50e9a 0x10da02fc01b0eae 0x188c40980db08fe) (w 0x21e12c801b0dce 0x1d7a026c04d0051 0x214c3168035043e 0x20ca05ec04d0052)) (q (w 0x6c30a80bf81b6 0x12600d828d0092 0x32e59d80cd12dd 0x8342d580db1066) (w 0x13405e86e70c46 0x16fc0c840cd8036 0xbc07140cf8dae 0x34640981410166))) (q (q (w 0x1b7c071c2db1235 0x214c31e80d101e3 0x32c067831b012e 0x12410685ab019a) (w 0x13405e86e70c46 0x1e7a065c01b0052 0x33c0a087cf005e 0x21c4098555086e)) (q (w 0x13402482590fba 0x30c05e86e70c46 0x11fc00d80290196 0x30e43e24029817a) (w 0x1360838028805f 0x25426d82771821 0x2d40568c0d078a 0xc940bf88eb08b2)))) (q (q (q (w 0x133441687590eb6 0x166414687530eae 0x1b9c31185fb041a 0x1f0a043c0290036) (w 0x214c2dc87cd0866 0x6c10685ab0b32 0x25bc5be40bd8052 0xbec22f8bf901ae)) (q (w 0x1344098087017a 0xa410685ab051a 0x6fc22f81f08053 0x3b427a404d84b2) (w 0x140c01440878052 0x10f40cd4087810e 0x21e0148087017b 0x25c07681850db9))) (q (q (w 0x21c014843d080e 0x2b423d849a8197 0xaf45fc8bed008a 0x305c5e58af90bd6) (w 0x1b9c31188130752 0x32e23f80ca808b 0x36a043c0870056 0x130a066c6c7038e)) (q (w 0x25c07180d18b7e 0x21c3b54097819e 0x21e06580290a06 0x21a065c14f09d5) (w 0x102435b40cf82d6 0x21c42a82d91872 0x205c3ec40e3819e 0x38c0ed81bf109a))))) (q (q (q (q (w 0x214c2dc80cf04b2 0xac067c01b010e 0x2b40bb817081c7 0x2fe460682d505ae) (w 0x203c022403b8076 0x204c37386230f42 0x164c01d8826808b 0xfec02281bf05f6)) (q (w 0x188c19885990456 0x16ac12c80eb0dce 0xee409801b041a 0xbe415a896f0db1) (w 0xbec2c98bf901ae 0x38c12c803b0f9a 0x1664014843d0196 0x33c00d8087041a))) (q (q (w 0xd44db875e8053 0x18f43ac875b0ec2 0x6c01480cf10a6 0x214c2dc8b74806b) (w 0xee01a80290036 0x35c15a896f0dbd 0xbec2c984a917f2 0x166401480cf0076)) (q (w 0x21c01a8259041a 0x157c067803505fe 0xa6043820d0b56 0x23c43ab40358a72) (w 0xa401a875f0976 0xf2442e403b8eb6 0x1bac03b40458136 0x6c42985b90baa)))) (q (q (q (w 0x5f414a40878076 0x1024464812a815b 0xec25d885503f2 0x38e01a80cf8052) (w 0x1ef45018581003d 0x3a434c80710a9e 0x1c443df80e10a1e 0xb5416b889b0baa)) (q (w 0x16e42d585e305b6 0x214c1068af910aa 0xa343ae8087087a 0xd401d80e301b6) (w 0x17544c38076803f 0x7c06788530b72 0x14a00fc0350036 0x1de014801f0812))) (q (q (w 0x32420483fb0111 0x33e2048412810f 0xa3403b8087003d 0x1b6407886d680ef) (w 0x29b4435803b01b6 0x21ac04b80878036 0x1dc00f803b14da 0x11409b40978036)) (q (w 0x8342d580970272 0x52c34c40458036 0x38407e40978cea 0x139434f807281c3) (w 0x51c35b407385a6 0x32420480e38d26 0x2c1c03c89fe81d7 0x137401f84630532)))))) (q (q (q (q (q (w 0x155c2a785f702e6 0x209c606801702ee 0xb5c3df8be10c3a 0x140427f8b7505aa) (w 0x16e401d80290456 0x8342cc80cb10a6 0x5e022801b00ee 0xd4c23180b50159)) (q (w 0x8944b4857f02e6 0x2134278853d0446 0x2f4c16d84a905ba 0x5c3d987d90f9a) (w 0x16ac01d8029010e 0x8342cc80cb0abe 0x6c00f881300ee 0xe5200bc035008a))) (q (q (w 0x232a00fc4cb004a 0x963af80170056 0xa6148825f13a1 0x1f4438681eb0f91) (w 0x16ac29184b90052 0xcc45368607041a 0x9412c86e70c46 0x9405e80170036)) (q (w 0x157c3278b848053 0xfec367820d1092 0x36c36e80290186 0x9423f802504b2) (w 0xa340ef88b8804b 0x5c25d83470036 0xae204869a8053 0x36c363885505b2)))) (q (q (q (w 0xee4658016806b 0x1e1418f897b0795 0x2be42f1803b0f92 0x12ec01483d700e2) (w 0xa61468025006a 0x14c367864f1091 0xd61fd80c30dba 0xfec14680c90111)) (q (w 0x9401a80458812 0xaa012c02901b6 0x6fc1fd86cf08a2 0x36c00d86c70dae) (w 0x187444e4029804a 0x27425d402b85f2 0xd6c0f78070806b 0x148c146875706a2))) (q (q (w 0x1842314077804a 0xa44038844100ce 0x7bc064801f0b2e 0x1abc32b81bf02fe) (w 0x1f1c20486b5113a 0x16e442a837700ee 0x88410685ab10a6 0x6c4e882250446)) (q (w 0x15240128017051a 0x16ec00b89d10442 0x8342d58076803f 0x21e064813480ef) (w 0x2ff40bf829d0265 0x1024043802b0a7a 0xfec014802500ee 0x166442985b9003e))))) (q (q (q (q (w 0xae00d820d0b56 0x1024352814706a1 0xd401540778a46 0xa400f8077004a) (w 0x9612982ea803f 0x5d40cb82910332 0x8840f4821d1116 0x6c146885507a6)) (q (w 0x1d4c37483470a46 0xa610685ab002e 0xcf4015c9c508c9 0x65c4128ae70332) (w 0x88410e888b02ea 0x21541e982e505c2 0x1ba428b83470972 0x17ec3ab87590ea6))) (q (q (w 0x7c00d85390dce 0x9201ac28d002e 0xf4c14881e9044a 0x9610685ab10aa) (w 0x1de0dc82231029 0xf4c01282e10959 0x5c25c84cd10aa 0x1d4c37485170a46)) (q (w 0x1dc37385fb02fe 0x1d5c00f820d0b32 0xa2012c01b0eb2 0x1094012c025006a) (w 0x2154204889c8053 0x16ac527802902fe 0x7c29c8025041a 0x101a012c01f0a06)))) (q (q (q (w 0x7e012801f008a 0xc041e982e30959 0x1b9c2fd88530b72 0x1d840bf802580ee) (w 0x1d4c3ac84cd0eae 0x166400b84b90dd2 0xa600d801f041a 0x7c24e801f0ed5)) (q (w 0x6c00f80be806b 0x1b842e28070808b 0x215416d889b0f2a 0xd412c801f051a) (w 0x114c3da884a806b 0x12440980c300be 0x7c3738623006a 0x16fc229870e8093))) (q (q (w 0x114068804f0c1e 0x1b9c311820d0abe 0x12412c8035003e 0x1160708096806b) (w 0xd601a847f0091 0x7c3b0894d0051 0x1342a64029806a 0x16ac42985b90052)) (q (w 0xd400d801f041a 0x1334408856a8053 0x1b9c2fd8017051a 0x204c01a801b003e) (w 0x4543e940298052 0x16ac01a8029009a 0xa600d801f041a 0xa401d85390ebd))))))) (q (q (q (q (q (q (w 0xb8c1128c3a806b 0xc041e98291052a 0x8342d588530b72 0x12601485388077) (w 0x5c00f88cb0fbd 0xd416380290a72 0x5fc17c82a8806b 0x204c3df87cb0c3a)) (q (w 0x36c42b86de809b 0xd40668017003e 0xd401480530b7e 0x197c0a486a48053) (w 0x1d5c324863b0c9e 0x5c01a80290e7a 0x11611f804480bf 0xa4022885700bd))) (q (q (w 0x17e00b801f006a 0x7c3b084210ebd 0xb6c278407780be 0xaa2043c7af0fa6) (w 0x21c02682db066e 0x18f40de881302fe 0x1dc106859910a6 0xd400d801f002e)) (q (w 0xa6024802900be 0x275418086f51135 0x5c42985b90052 0x37a00dc01b003e) (w 0x5c014823f0ada 0x193c35240358036 0x12dc32f86830292 0x57425d4049847e)))) (q (q (q (w 0x6c024804505b6 0xa400f8017041a 0x18440b64035806a 0x193c44d863e808b) (w 0x1d8400d80c31096 0x12601484bb003e 0x36c02480ef0975 0x7c01480350036)) (q (w 0x6c20c875e8037 0xa42818017003e 0x5c28886c4802f 0x5c237401b81b6) (w 0x1a8c2848730803f 0xd600b80130053 0x1b5436c851f0db9 0x36c024c8530c5a))) (q (q (w 0x1ab2026c0350a0e 0x36c13f405f8b6e 0x21e288803480ef 0x1d0a044c0171075) (w 0xdf461340979872 0x1a8c16c8a30813b 0x27cc1c940ad8026 0x1cc40568742816b)) (q (w 0x141c04440ad802e 0x2fe28380d2817b 0x33639e840b0e99 0x7341a585f90911) (w 0x88451182190386 0x15d41fc83d302ea 0x1b2c31b85130072 0x5ec40480db0daa))))) (q (q (q (q (w 0x303a068c73d0112 0x1b2c06886d70402 0x36c36c86d50dba 0x1cf4044817b1012) (w 0x34428983e081a3 0x34606d873d0112 0x1e1a06fc44f0d75 0x115c100878f1002)) (q (w 0x1bc2070c17b1012 0x30408585ef0c8a 0x4e409b809b018a 0x22439e85130072) (w 0x144c04440c581a2 0x4e404d85f081db 0x178c076803901df 0x34439e80c515f2))) (q (q (w 0x3463fb821c818b 0x144c01c897b0ffd 0x141c01a40ed8f46 0xd601a850d018a) (w 0x302c31540ad815a 0x1342588a41134e 0x2b42838035015a 0xd661c8034818b)) (q (w 0xd43c080ed0f89 0x31439e8af90bc6 0x2b428680ad009a 0x16dc3494035810e) (w 0x13653486b70d42 0x7e03b801f0069 0x4e443882a30ab5 0x1dc151885c80ef)))) (q (q (q (w 0x34c00f8139026e 0x11a03bc017006a 0x12c41b240878192 0x24cc214882b0a62) (w 0xd406980c30e7a 0x18dc04386a1002e 0x5c01a80d3134e 0x34c2868077003e)) (q (w 0xd2056c017006a 0xdb44214087810e 0x4dc06b853d05b6 0x91c5ba81390182) (w 0x21442dc80cb010e 0x269c39e817b10a6 0x8ac00b803501a6 0x14440568077003e))) (q (q (w 0x7e00b803501a6 0x269c2f984af0099 0x36c36c80f30eb6 0x7c00b803501a6) (w 0x5c01a80d30a0e 0xe416381a2803f 0x1b1c37083fd0812 0x1b1a01ac0db0c9e)) (q (w 0xd434d80db0a12 0x36c1c3403581b6 0xff41f0850c809b 0x5c362804d1166) (w 0x1cf406d80350186 0x5c014401b8036 0xa600d864f0a0e 0x1a0201ac5050035)))))) (q (q (q (q (q (w 0x1cc400986a3027a 0x8342bc8507002e 0xd401c80290036 0x2fc00d8017158e) (w 0x1d6200dc0170036 0x131c35a4029826a 0x131c35440358cda 0x1f1c32b404d8cc6)) (q (w 0xd40df804d023a 0x8342cc88530b72 0xe2427740358e7a 0x13639e80cd0702) (w 0xfec1fe889b0139 0x17b43154077803e 0x269c00f8af514d2 0x1f3c01440878036))) (q (q (w 0x7bc21a80c90072 0x16cc3b04029803e 0x1d343a880291136 0xa402f409d8e7a) (w 0x10d4064804d08ba 0x27411f84b90e7a 0x7c42985b90c7a 0xdec4018c268053)) (q (w 0x21c014840d1136 0x7c41d807710a6 0x7bc01c4029802e 0x225435d83eb0ca6) (w 0x21c014875f0f4e 0x2be431e855f0bd6 0x20ec03b8853041a 0x19542f74029802e)))) (q (q (q (w 0x29a401c86f90de2 0x1cf43708af5134e 0x1d92026c0770036 0x13431b873d0dfe) (w 0x17e00f80770112 0xfca043c629003d 0x13341e98221045e 0x202400f865f0eae)) (q (w 0x159204ec17b0c16 0x195435640ad8e7a 0x16e442a87c7113a 0x144c01c80ad10a6) (w 0xa402f8863013a 0x1dc044804d003e 0x1444044804d0eca 0x1341db405f8112))) (q (q (w 0x144402f875f0112 0x1bec32f404d8112 0x214c2dc84d080bf 0x16e4014805f0812) (w 0x19d202fc04d10a6 0x199c33b86570c8e 0x226c61382290cbe 0x1d6402d8612813b)) (q (w 0x1d3432f87510eae 0x27409080350e7a 0x18dc289803900be 0x2240268029003e) (w 0x7e044851100ee 0x19cc114805f01bd 0xa4026801f0ebe 0x2be42f180ee803f))))) (q (q (q (q (w 0xff400d873d1026 0x7c0698511003e 0x18fc3d44029802e 0x35c064889b027e) (w 0x204c00d87b50176 0xa400b801f01a6 0x12c45208842806b 0xf9444d8aaf0c7e)) (q (w 0x5c06980c3008e 0xa400f801b006a 0x5c4d380d2806b 0x1ed4329401b8036) (w 0x18f42f5855f0d2e 0x214c57c820d028e 0x6c01a81ed0d76 0x17c200dc01f0052))) (q (q (w 0x6a00fcaf90bc6 0x1d3c043401b817a 0xabc00bc01b002e 0x7541af85288037) (w 0x173c3c94029802e 0x5c3a183d70db2 0x18dc2868028806b 0xa600b835f0c06)) (q (w 0xe63e480990fbd 0x1f443e985271019 0x1452023c8530c5a 0xe43eb404d8186) (w 0x196c402836680b7 0x17e00b8a0905a2 0x243e287630775 0x26436f4009802e)))) (q (q (q (w 0x21e130801680ef 0x5a044c263002d 0xbbc00b409d84ca 0x2ee1768016815b) (w 0x5a05ec1d1002d 0x186c00b40bf83aa 0x31608880168183 0x5a066c10f002d)) (q (w 0x43400b40db8206 0x3b6084801681bf 0x5a077c2c5002d 0x3fc00b40f18582) (w 0x3d607b801681e7 0x5a07bc0fb002d 0xb3400b40f98592 0x3f6167801681f7))) (q (q (w 0x5a07fc2cb002d 0xb4400b410385ea 0x42600d81c8820f 0x5a085c01b04b9) (w 0x72c00b410d84d2 0x4460e98016821f 0x5a08ac267002d 0xbc400b4117857e)) (q (w 0x4861618016823b 0x5a080c01b0201 0x231c00b412b90ea 0x4d650a80168267) (w 0x5a09dca55002d 0x21b400b413d8cb6 0x52e2a180168293 0x5a0a6c355002d)))))))) (q (q (q (q (q (q (q (w 0x123400b415d9526 0x5b6439801682d7 0x5a0c1c01b170d 0x6c1754185967a) (w 0x65e5e180168323 0x5a0cdc717002d 0x24f400b41a39132 0x6f635880168377)) (q (w 0x5a0dfc797002d 0x1e9400b41c78e2a 0x72e45380168393 0x5a0e6c71f002d) (w 0x12c00b41d183ba 0x74e45480168097 0x5a0eac8ad002d 0x20fc00b41db86f2))) (q (q (w 0x77e20a801683bb 0x5a0f4c4e3002d 0x129c00b41eb8fc6 0x7e6215801683e3) (w 0x5a100c8af002d 0x44c00b40338066 0x82e5c780168227 0x121a0d7c1af002d)) (q (w 0x93400b421f8036 0x1ae0358016845f 0x5a013c027002d 0xd6400b4231899e) (w 0x91e50480168467 0x5a126c8bd002d 0xf9c00b4253910e 0x9662ca801684ab)))) (q (q (q (w 0x5a12ec2b3002d 0x86c00b425f8aee 0x98642380168437 0x5a131c885002d) (w 0xecc00b426597fe 0x9a6462801684cf 0x5a13bc443002d 0x6c0f341d983b2)) (q (w 0x5e41b801683cf 0xdba13fc01b054d 0x6c0f142818036 0xa1600d8c3e83c7) (w 0x2a00dc01b0075 0x158426d403b90be 0x1ee054807b00fa 0x536123814d0075))) (q (q (w 0x93406083b503f1 0x1f441e087de83f3 0x18e405982808527 0x1c143d987c50fb2) (w 0xa0610685790e86 0xa5a14cc23b10f9 0xa762d580b30a36 0x1b32151c51300d5)) (q (w 0x2c8c26a42a78a26 0xc12154c5610e92 0x25cc14142af8442 0x2fc43e442b193f2) (w 0xad62e183028567 0x2b9215bc7b115c9 0x61c15242bd8732 0x3fa0d8c8c30362))))) (q (q (q (q (w 0x8342e182bf814a 0xb0e04484fa8583 0xd32162cb2b0439 0x2643a442c78f6e) (w 0x22243e842c98e7e 0x4ba149c2930f0a 0x1b643a183d70c72 0x1ce460d8734825f)) (q (w 0x306c3c042cb8e7e 0x522166c7c50f46 0x79418142cf8b4e 0x1ddc0b387a283cb) (w 0x9c0ae80d482cf 0x18040ce40d5817e 0x79a0aec4390572 0x2f1440c419d88ea))) (q (q (w 0x8342e181dc83cf 0xb464f4827083bb 0x67216ac24f01fd 0x1f2c3e98ad5083a) (w 0x15e4184817b0c16 0x3dc0b2419d841a 0x1f841ca42d781e6 0x2bda16cc41d016a)) (q (w 0x9740d783951182 0xb7612e851485b7 0x6ae16d80270355 0x35c09584030de1) (w 0x4e216dc6ab01da 0x1a7413341ab8356 0x722133c24d0a2a 0x72613382471106)))) (q (q (q (w 0x120436d89710011 0x5ec30588bb008e 0x6d41a583fb06ae 0x72400281eb0726) (w 0x234412641c98052 0x9dc02f4267817e 0x72428a813d04ce 0x1e6c1e7836680bf)) (q (w 0x140f5813d017e 0xa0a02fc1c900be 0xac40fc413d93f2 0xd84014814d084e) (w 0x7ae08881f88393 0x5320fcc257160d 0x17c13b842703d6 0xd9c27082c083d7))) (q (q (w 0x72413b81eb0006 0xadc117400380be 0x72c0e982470a66 0x17e31b80bf039a) (w 0x14520e4c11709f5 0x1b5a0e5c405062a 0x1e8203bc6d500ee 0x2663cf87a90132)) (q (w 0x6d4023853700b5 0x17c1ab805f0396 0x306c4b841eb8396 0x264023833904cf) (w 0x72c0da81e7006e 0x17c0f5817b0c16 0x872158c24d0006 0x6a626588c30352)))))) (q (q (q (q (q (w 0x43c15882e3855e 0x17c42985b90396 0x26604c87a28563 0x11c19c82670599) (w 0x182c0da81e70132 0x1b3a133c05f02f6 0x1b5436b86cb1836 0x5a413782be859b)) (q (w 0x99c1e982211186 0x214c2dc82b1000a 0x17c08781cb03d6 0x220c07d405f8006) (w 0x201a02fc05f02d3 0x2b6c189416d82da 0x2fc08880030397 0x966441825883d7))) (q (q (w 0x22a133c09d0309 0x1fac4f48bb50026 0x22e0388af90aba 0x99c33f887d04b1) (w 0x9aa12cc10f00be 0x1b5436580c907ae 0x22c4e8854484df 0x964110823b07ae)) (q (w 0x7ac05f800304de 0x43c02f82670cfe 0x17c1eb8af68117 0x7ae00180bf0222) (w 0x1a8c3a482e90605 0x1c41e182598026 0xe5411083190666 0x214c2dc81eb058a)))) (q (q (q (w 0x5d410e41eb8116 0x5b43a441758a7e 0x17c1eb416d8e72 0x1c40ba820c843b) (w 0x874038828102da 0xdac04581b500be 0x44405f800303d6 0x1b3c3fc828882db)) (q (w 0x87636b86df0d96 0x7ac10e87f702d9 0x2fc0da80030116 0x178406482568117) (w 0xf5c038820d02ea 0x324135416d847a 0x2efc0b686d50d96 0xc133867f047a))) (q (q (w 0x22c1eb810f017e 0x374393400380be 0x1fac09689e9176a 0x37657c855d00e2) (w 0x88411e8c490379 0x43c04580030352 0x1cd2001c05f017e 0x4c3a086a312c2)) (q (w 0xc0b4405f8e72 0x1d0416487428007 0x5b61ed80708117 0x157415586390b9a) (w 0x1dc36c417595f2 0xfec045817500ef 0x6f61e8851482eb 0xfec42985b905c5))))) (q (q (q (q (w 0x43c0da80d702ea 0x1d020bac0bf0006 0x11ac0b641eb8596 0x173457c85eb0aba) (w 0xb3406b82ab03d6 0x6f40ba817b0c16 0x5b600181b5017e 0x1d0a0bac88301f1)) (q (w 0x1d1c3a0874905be 0x16e40b68590837b 0x2ee457b416d90a6 0x6bc06b86390026) (w 0x4bc3f381eb80e2 0xf5c1a684e507f6 0x1574090810f01ae 0x4be429862d15f2))) (q (q (w 0x3344b9813d0499 0xf5c0f5413d8006 0x2d12133caf90aba 0x99c36b86df0ff2) (w 0x5ec305812f027a 0x77400181b502da 0x4bc5328356825f 0xc2a097c8b903ba)) (q (w 0x52c01180d504ae 0xb4c0fb82f7050e 0x1ccc11d848a8047 0x4b431c854081ab) (w 0x16e44338258827b 0x27406a813d0ade 0x2fc01180f9049e 0x8e1eb80710442)))) (q (q (q (w 0x219436f84570bfd 0x1c401186d50dba 0x14c420d83d7006a 0x2b9411083fb045e) (w 0x35c06d80c5019a 0x4bc05f816d0006 0x3e40ed81e88047 0xb3c05f816d09be)) (q (w 0x8e09780030046 0x1c201ac16d07ad 0x12bc12c40d587be 0x4f406a8278827b) (w 0x8c01a81d50442 0x123a011c00301ae 0x19e206ac0bf07ea 0xc2c3628b391406))) (q (q (w 0xad41f485e504ae 0x35426f80f905a6 0x35c572835d0442 0x1c405f812f0006) (w 0x3560b6802307ae 0x2c6405d8bb904d1 0x137c0ea80f9047a 0x8c12980d5059e)) (q (w 0x4bc0b68003017e 0x1b7c4aa869a8047 0xaac3da825681ab 0xc0b683d701ae) (w 0x1a6c174885482db 0xfec0b681d58dbe 0x17a0b6c00301b6 0x2be42f5855d0c72))))))) (q (q (q (q (q (q (w 0x306436741db80e2 0x2be42f5803503b6 0x35c097802302da 0x98416f40038006) (w 0x30c00480770072 0x20741e640239026 0x4be0268002806b 0x5b6061864f17f5)) (q (w 0x776097800300a6 0xc3a0f4c23f0b05 0x193c2e941f781b6 0x34c40980b31026) (w 0xa6433f423f80a6 0x122130c10f049a 0x77400181e9047e 0x19043654003825e))) (q (q (w 0x7762298002825f 0xc05f8a6f062d 0xb4c16a423f8c6e 0x77411f81ca84cf) (w 0x2cc01a41af835e 0x26403b808b0752 0xd60388af90bc6 0x141401a81b50299)) (q (w 0x77411f8003035e 0x3fc156834c806b 0xc28280711106 0x6be11881dd047e) (w 0x79c3ff87cf0f85 0x151c14e41cb8132 0x41c07d824f05a6 0x2cc0e581b5041a)))) (q (q (q (w 0x2be42f185e900be 0xd40d7850500e2 0x77411f8a6d0006 0xc01a8505025e) (w 0x1b3a01ac1dd047e 0x141403881eb07d6 0x157453685e90006 0x35c0ee823f15f2)) (q (w 0x76c23941af806a 0xc0d7850500e2 0x77411f8a6d0bd2 0x194201ac03501ae) (w 0xd400183170a42 0x6be0da80fa806b 0xd600180350a71 0x7761fe83e31165))) (q (q (w 0x95c00f819f0c3d 0xc0ee83e3062e 0x14e401a80c31026 0xd616e80038006) (w 0xc0cfc0df026d 0x7740d5800283bb 0x158c62480f883d7 0x52457282210296)) (q (w 0x7ac0ee80bf03ae 0x8c6296874283af 0x1bc211fc1370005 0x208c095800f1596) (w 0xc35580ed01ae 0x19f42f385ee84d3 0x4e4157887884d7 0x1e24135820d0b86))))) (q (q (q (q (w 0x17ac31682690462 0x9740388af910a6 0x1aac07681eb03ae 0x9a2118c003047e) (w 0x9ac3784269951a 0x6a427b809084d7 0x1c04e83d30442 0x974038826b116a)) (q (w 0x94c35580ed084e 0x8fc11882690172 0xc01a81eb03ae 0x56c0138138800f) (w 0x3b435582690292 0xc11f80df0356 0x104c4998054804f 0x9ac09c802101ea))) (q (q (w 0x6ac07686ab01a6 0x9c11f80df000e 0x1e001825d00e2 0x2f245a683a70e25) (w 0x360068b63168e 0x1ab2010c43b000d 0x4fc013c7a912aa 0x8401ac20d0b86)) (q (w 0x37c07a80d700e2 0x14e4001825d047e 0xb4c0d74021800e 0x26c00f807080ab) (w 0xf8c09f86c2803f 0x3d406b825d00e2 0x774010823f0a72 0xa92001c003000e)))) (q (q (q (w 0x2c3c0e38187034a 0x2fc07c8103015a 0x12f415d8930800f 0x35c05d8101032e) (w 0x7a428983e90c62 0x7f4003822f1122 0xd8c13281a301f2 0x18dc28381d314de)) (q (w 0xc01680290a1a 0x6cc1864007817e 0x2b942ec80c70442 0xb406d80cd018a) (w 0x35c00380bf0006 0x2404167402184ee 0x9dc00380030042 0x86441819a800f))) (q (q (w 0x13f2014c0030546 0xa430a804902da 0xb61fd83568053 0x2bdc048c5130005) (w 0x27600182a30222 0x8e405cc16b020d 0x27444884770996 0xa016c003005a)) (q (w 0xa4016809d8a0e 0x840014029800e 0x1e6c28640218746 0xc0888021000a) (w 0x53400380290122 0x21c0e4810c800b 0xb6064820a8043 0x3fc081c2d310aa)))))) (q (q (q (q (q (w 0x43c00380030042 0x2b5432a82508043 0x2c41c583ef0736 0x72c1d481270246) (w 0x2be42f585e31026 0x79c0bd860b05e6 0x1b9c311870b0132 0x6d402588830163)) (q (w 0x204c42a410d8a1a 0x3fc169810d0262 0x178c2ae81e70132 0x14340da8af90bd6) (w 0x1e2c332410d8006 0x1641ce838a8247 0x204c09880b080b3 0x178c2ae81e70132))) (q (q (w 0x552058caf90bd6 0x4340974127831e 0x1401080910a1a 0x43600380030052) (w 0x5ac13282990245 0x188c02c810d049e 0x143409781e70dce 0x43c08880210122)) (q (w 0x12c0038029036a 0x862010c0050006 0x61c0168c270442 0x3ec08382d302d6) (w 0xb600180210226 0x43611d823702d5 0x80410c818f04c9 0x1f7402c8123021a)))) (q (q (q (w 0x144c0978107049e 0x6fc3738623005a 0x1c01480050042 0x2e2002c0030096) (w 0x141c00240218226 0x1dec0b540058006 0x101416080870f62 0x43c001800503d2)) (q (w 0x2c09982a4805b 0x4540d88215047a 0x2441b3879b011a 0x44408780030a1a) (w 0x61c10a88c28017 0x19543c84059821e 0x124419c87c30f42 0x1ec428987dd0992))) (q (q (w 0x2c160824f010e 0x188c0f481b5005a 0xc002850d0dce 0x2b4a005c0070052) (w 0x3ec1698c270442 0x1c00588910042 0x141c001800503d2 0x144c57b40058006)) (q (w 0x44400380030546 0x1bcc1d2400b87f6 0xfb43b8833b0eea 0x2be42f5831307d6) (w 0x4b400a82aa8043 0x1bc00acaf90aba 0x144c0b3870b0042 0x182c311800b059a))))) (q (q (q (q (w 0x35c0bd86e71012 0x140038003036a 0x2e001850d07f6 0x9340c781f704d9) (w 0x8342e18005019a 0xe43e840218006 0xc1518af68053 0x922016c111000e)) (q (w 0x63c136403980a2 0x67401c80f7049a 0xb40f380b1002a 0x8404c80290122) (w 0x35c03b820d0b86 0xc0258005036a 0xc286800b000e 0x214297828a8017))) (q (q (w 0xa6c3c6824d0992 0x9b40c3818f042a 0x3bc087820d0b86 0x1400581e90242) (w 0x7a406840218006 0x1c005802100b2 0xaf407c400b8006 0x3c427d40218016)) (q (w 0x2b401d4029810e 0x2c002802901f2 0x14340018113000e 0x7dc01040298006) (w 0x259457b402d800a 0x1415180210186 0xe601680070006 0x5840c480310a15)))) (q (q (q (w 0x46c05d811d001a 0x3cc07b80070006 0x50412480f9000a 0xb401c80210092) (w 0x5ec30580290016 0x2c14f8b08800b 0xc2868003000a 0x140f48174800b)) (q (w 0x21c15b40078016 0xc0058005000e 0x1e09b8005813a 0x1c0768ad70271) (w 0x49c5848003000a 0xc00380ed0d56 0x211441c4003800a 0x1ea2002c9a70256))) (q (q (w 0xc0417487490bbe 0x7ea003c24901aa 0xdfc0b682630282 0x360b681ce8017) (w 0x932005c00b0581 0x9843174021866a 0x19b200bc185002e 0x98442785db0f9e)) (q (w 0x5040a282490176 0x1e6c1608017043a 0xc287807101fe 0x7340058111036a) (w 0x8740328292802f 0x182c37381b50746 0x1bc40981cd02f6 0x5c16080d3006e))))))))) (q (q (q (q (q (q (q (q (w 0x88444f400b8016 0xc00584ba802f 0x84001400b820e 0x22405f81c88043) (w 0xa6087800b0042 0xb6195846d0e0d 0x1c009864f03f1 0x143c038802d0da6)) (q (w 0x8342e18af90aba 0x19fc0c58029017e 0x93c010810f0112 0xb1a003c0030016) (w 0xb0c05f8117021e 0x8605f8117021e 0x1e6c10e864d00bd 0x2be42f5850f00e2))) (q (q (w 0x1c010820d0b56 0x93c0da80bf0222 0xc8a014c0030016 0xd9c10e805f0c9a) (w 0x16ac01080290126 0x1c57c820d0bd6 0x4440da824f0006 0x2a003c0bf0016)) (q (w 0x193410e40218042 0x4440da879b0053 0x8342d588130186 0xd9c014402d817e) (w 0x8342d5802d0126 0x204c0698021001a 0x2fc0da824f000e 0xc25d800b0222)))) (q (q (q (w 0x2e1ec8572800f 0x2d2003c0070299 0x614010c3950896 0x2fc00186090cfe) (w 0x934044810f000e 0xc304867f066a 0x1e6a014c10f000e 0x2fc08880030a1e)) (q (w 0x1ce454f86a2805b 0x1b143a087490e6a 0xde234832e8063 0x22412681930626) (w 0x1c00186090cfe 0xb0405f8423021e 0x64c01b86f48073 0x182433f8089049a))) (q (q (w 0x43c00180070846 0x35201dc0bf0582 0x83458385c30166 0x143c038803b0062) (w 0x182433f8089005a 0xa4160824f0072 0x2fc08780070006 0x41c014c00703d2)) (q (w 0x1ec422684ca805b 0xc003802d048e 0x1e00184bb0052 0x20ec059800b0c71) (w 0x2122005c50f00e2 0x2c36286cf0192 0x934066850f01ae 0x2e0018007066a))))) (q (q (q (q (w 0xa636e83df0e8d 0x6f2016c13f0d9d 0x92401683df0e5e 0x93407b80cd0016) (w 0x143c0388029066a 0x1c06b80bf0006 0xa400b89d08017 0x334126850f00e2)) (q (w 0x5e00380d70006 0x11ca014c50f0005 0x5c014807108d6 0x2c57c855d0bd6) (w 0x2e05f800701ae 0x33407b813f0e1d 0x35c0018335049a 0x2cc1ec40179026))) (q (q (w 0x17ac0fb84730053 0x34c00b8af90dce 0x1c06b800b1026 0x11c40ea400b817e) (w 0x1c4304867f07fe 0x143c19a8037093e 0x36c066824d0326 0x1c08780d70006)) (q (w 0x5e00580bf0846 0xc01080110005 0x76a008c00b017e 0xc008850f01ae) (w 0x8600b8007017e 0x1c40108a8d08e5 0x1c06b80030a1e 0x7a40088017017e)))) (q (q (q (w 0x2e00184bb0016 0x4610685c30b22 0xc0a00bcaaf07c9 0xd4038402185a6) (w 0x360068010805b 0x36c07b80f304a9 0x3140aa40318006 0x1834387814b019a)) (q (w 0x8bc26186870836 0x18bc06482330066 0x1c00180311166 0xc600680111026) (w 0x4040dd83b9001d 0xd606b80f701e6 0x1f6c06680c5018d 0xcc1f580b30e1e))) (q (q (w 0x204c06b80350c5e 0xc445b8af90bd6 0x2c0038003001a 0x440f4801101a6) (w 0xc28880030976 0x86a003c0030a06 0x12ec003800304ba 0x2bf45e740038006)) (q (w 0x1e3a487cb0fa6 0x15641488989160d 0x1774001400b8dce 0x4661c8002801b) (w 0xce0b780318cc2 0x7cc44640358006 0x6d411588151702 0xc0bd8851017a)))))) (q (q (q (q (q (w 0x2d9a01bc03501a6 0xdc01cc6d9132e 0x156401a881301a6 0x13ea01ac0030dce) (w 0xd408186b903ea 0x8b4037816e806b 0x216c42889971252 0xd4001891902f6)) (q (w 0x20541e34035836a 0xde1158c0d041e 0x34c01b887b0f01 0x27840bd800d10a2) (w 0x4fa006c0030c6e 0x205445f86d5024a 0x21441158c0d041e 0xc069881302f6))) (q (q (w 0x204c0698039006f 0x3437385590066 0x1982006c1b50006 0x11c02d8077130e) (w 0x2401180068067 0x5ec40480470116 0xcc06186e70ab2 0xdc10140098006)) (q (w 0xcc40980b30012 0xc006808b00ee 0x4b2004c035036a 0x5a2006c7eb03c6) (w 0x10cc3b940238012 0xce06980030286 0x156401984330da9 0x5ec37385b910a2)))) (q (q (q (w 0xce069800310a6 0x1b72014c0291025 0xcc01486d51142 0x1b9c40485590072) (w 0x204c06983fb02f6 0x3f2014c0030046 0x18dc09d4033849e 0x21042b3818c806b)) (q (w 0xdc4db87c8806f 0x124c1158a6d10d6 0xde42986170006 0xee38480e10f09) (w 0xec3e482270ef9 0x1c24984c1006e 0x32c1228035008e 0x204c06980390456))) (q (q (w 0x214440485590046 0x214c0bd86e70c2e 0x1e00180090052 0x1c2004ca490305) (w 0x1b9c2ac850516ce 0x1d0c36c80070047 0xa60088003132e 0x1b2a01ac22b04b1)) (q (w 0xb9c0c140378722 0x103c2c68a07184e 0x26841a584750146 0x1744f089770f46) (w 0x11e40068b0b00c6 0x1ecc36c87050fb2 0x1f3201cc17b10a2 0xa2012c08f004a))))) (q (q (q (q (w 0x1ae2003c007080e 0xa600384a31106 0x8243f580a10ee5 0xc5b2817f13a2) (w 0xa4412d840e8077 0x1c043d78a07008f 0x6b41cb86ee8093 0x137418c842f0696)) (q (w 0x12420e866f034e 0x21442cb881500d2 0x1b9c2ac841102f6 0x69c21780948093) (w 0x3403d80af044a 0x2be42ae87eb10d2 0x1b9c2ac84110c46 0x81c1e9404b829e))) (q (q (w 0x124025c04b00a3 0x25420782128093 0xa5412d8a07015e 0x2d8c14889d10332) (w 0x1bf43d587c90f86 0xd1c01d84110092 0x15640bd88510a46 0x1ae201dc0030dce)) (q (w 0x16e44058491014a 0x814615405990a6 0x167413f84d680b7 0x7404a800109d2) (w 0x16e410387eb00f6 0x1b94373862310a6 0x116c22487410382 0x83439d805b088a)))) (q (q (q (w 0x1cfc0bd88090ac2 0x1d1c3a080591856 0xc106803b0e7e 0xb4c0da80328003) (w 0x21540bf80590522 0x436a86c50dae 0x1c01486e70ab2 0x90c5a340018006)) (q (w 0x266440540298cda 0x205402b82210052 0x21440bf804b0b2e 0x90c335402982f6) (w 0xa45b186350067 0x2fbc41d820d068e 0xc00085170ede 0x10e44b44001800e))) (q (q (w 0x34208829500ba 0x1f7c38887bf13a2 0x1b9c2ac8af90aba 0x1c94006402982fe) (w 0x5ec4288af90aba 0xc041338290801b 0x16e4373855902fe 0xa5201dc00310a6)) (q (w 0x10444e889690872 0x1b9c2ac87790dde 0x1f2a025c05d00d2 0x401d87c9129a) (w 0x166316851c8077 0x17e3a3843f0a31 0x10610980410211 0x166c08584d700be))))))) (q (q (q (q (q (q (w 0x1e411189690b0a 0x11e43f5812d1856 0x1574106873b0dca 0x2144429862d15f2) (w 0x17e373862302f6 0x1ce41c9834b08e9 0x2b84338806595a2 0x214c2dc895100be)) (q (w 0x1b143a487471646 0xec372873b0e7e 0x1fb201dc0010006 0x6b40e081b90956) (w 0x1f4c20e866f1326 0x5ec40487110f7e 0x1b9c2ac817f0822 0x264c217815e80ef))) (q (q (w 0x6e420e8bcf020a 0x3403d80af0382 0x21443f587250b2e 0x1044311817b1012) (w 0x1e6373855902fe 0x6840e0827b1219 0x21a42cb807b015e 0x111437386230fd6)) (q (w 0x2160bd880902fe 0x1ec338842f0a31 0x1b9c31188530c5a 0xa440a8807909ce) (w 0x1b9c2ac8077052a 0xe543c2407782fe 0x23ac042831900d2 0x1dc38682b30fa2)))) (q (q (q (w 0x1de0bd88090972 0x1f243e584e700b1 0x166001885300ee 0x6424c803f02e1) (w 0xfe2cb880b09ba 0x25403cc01d0529 0x135c208825b007e 0x22ac0bf899311d6)) (q (w 0x233c36e86d70dbe 0x16435f86d10daa 0x188c2ac817b1012 0x18fa01fc0030dce) (w 0x166041821f04ea 0x1640c0801d0cdd 0x15743f5812d06a6 0x1b9c31184d715f2))) (q (q (w 0x1641ab8ae080b3 0x15843a38b230e82 0x1cfc36282a90e92 0x1b9c311803f0dca) (w 0x400380030076 0x5fc0db82968077 0x20e00186e70ab2 0x111419e8b67064d)) (q (w 0x9c2043c17f11d6 0x5fc0114089846a 0x157416840238006 0x15c019408b95f2) (w 0x8c5b1808b0067 0x1c01d81f10006 0x15442d40238c6e 0x214c2dc82290606))))) (q (q (q (q (w 0x7c454782430cb2 0xec01186d502fe 0x8e0018637000e 0x1c94006841d0109) (w 0x22202ac17b10a2 0x174404384d3103a 0x20c0a8825b04f6 0x15640bd8809036e)) (q (w 0x17403480630dce 0x57414a40858006 0x10745e7866f067a 0x2143bf87790dde) (w 0x5fc02a806900ba 0x5ec40485170972 0x21600186e70ab2 0x157428b89e911a9))) (q (q (w 0x77a044c08515f2 0x90426481fd1512 0x15c019866b16c6 0x15e00180850112) (w 0x165c0d081b90055 0x202416c402b90d2 0x22636a86d702f6 0x2260448b3904e1)) (q (w 0x15c36a88ab11d6 0xc011817b1012 0x8e003803b0002 0x25ac10684671855) (w 0x135a02bc4b903e2 0x7841fb84ed04fa 0x188c42985b90e76 0x884615408b8dce)))) (q (q (q (w 0x1c8a046ca0b15ba 0x7419e81a104f6 0x24633781a70422 0xd4c048808b0119) (w 0x12e43f5812d00f6 0x8343a486e50a2e 0x5ec4288af90aba 0x158439f86e70c46)) (q (w 0xb64570408b8e82 0x15c3a0808b011b 0x1cfc362817b1012 0xc000803b0046) (w 0xc1a000c0070c6e 0x2cc001800782fe 0x10c4000881301a6 0x2b0c02740238002))) (q (q (w 0x60008023009a 0x91a011c0310005 0x1eec200403b836a 0x93c0c2404d8196) (w 0x4011806d0106 0x13e00188530b72 0x2be42ae817f0071 0x18dc0278c390f8a)) (q (w 0xe6001800104e6 0x16e401c88170db1 0xc04b800310a6 0x13e19e82b88073) (w 0x2b462188170cc1 0x1f6202bc8530b72 0x30e438287b3004a 0x5fc02b80310a2e)))))) (q (q (q (q (q (w 0x16e4036817b10a2 0x1f426d402590a6 0x6404a825b052e 0x11641158c0d10d2) (w 0x1b5c455817f179e 0x9436886d50db2 0x5ec404885104e6 0x25c37386230ab2)) (q (w 0x6600080030072 0x5ea012c17f10b5 0xefc1d840319256 0x27a409680a9051e) (w 0x162c0be82090fd6 0x1b9c3118af90aba 0x103c21c85528073 0x156401c821300ba))) (q (q (w 0x107c0bd86e710a2 0xf4c50389690afe 0x11e400082730006 0xec36a87ab0dfa) (w 0x8407e40398002 0x940da8083049e 0x8600188530b72 0xee26589dd0729)) (q (w 0xc6412d8a5111d5 0x413983950106 0x88c112805d00c6 0x5ec4048479001a) (w 0x15e00180390042 0x103c21c825b0ed1 0x1bbc3bc8a0712d2 0x4139802100ae)))) (q (q (q (w 0x17403486e70ab2 0xc23c8039001a 0x15e05485528043 0xc641ca804b0f09) (w 0x88c02b8a510892 0x17401083d3044a 0x9cc006806300d2 0x20240bf84790002)) (q (w 0xe4373855902f6 0x12141c940218006 0x2ec16a404b8992 0x401080d50522) (w 0x156442985b902fe 0x8600180390dce 0x235c0da82210049 0xc01c802111ea))) (q (q (w 0x60a010c0190c6e 0x270c1b940398b1e 0xc0c083bf0e72 0x10439f86e50c6e) (w 0x2be42ae8479025a 0x106001817b10a2 0x10457082090075 0x281c4b482230b0a)) (q (w 0x4139813d0442 0x1b1439d86e50032 0x8439f817b1012 0x194207403b8006) (w 0x4f402f8a0715c2 0x9cc3a4803b1646 0x1b1439d86e50002 0xee00180210e7e))))) (q (q (q (q (w 0x83c43789b915c1 0x128c46b81b50442 0x214401d80ad11ea 0x18dc001802102f6) (w 0x12aa010c0190002 0x1fac0dc81c102ee 0x5ec42880310422 0x1c41ee868e8077)) (q (w 0x15743f589e90142 0x824023404195f2 0xf4c5038041008f 0x640008273007e) (w 0x1bf400186e70ab2 0x10601086d50f56 0xec034873d0ef9 0xee3d586fd04e6))) (q (q (w 0x10e406c81910601 0x88c02387eb025a 0xec5038969044a 0x1b543e180410a46) (w 0x413986fd0f56 0x214c2dc8af90aba 0xc01086e70ab2 0x10740f281088077)) (q (w 0x9ec2c685d1010e 0x15c03180690146 0xf601e814f02fe 0xf436b80890cdd) (w 0x214c2dc802510d2 0x1b9c2ac817b1012 0xfc001803b02fe 0x111201ec0190042)))) (q (q (q (w 0x8941118a5112ba 0x15c02a806300ba 0x5ec40484b904e6 0x8840bf86e70ab2) (w 0x894111890e8083 0x10435f86d11156 0x9cc01f8517007a 0x202400c84b90002)) (q (w 0xec0bf802102f6 0x93c148403d8006 0x156401281b501fa 0xfe056817f0dce) (w 0x6b412d801d0129 0x1b5c3378291052a 0x89402486bf0da2 0x5fc01e8523007e))) (q (q (w 0x156400082730076 0xee00180210dce 0x7040dc807b07ed 0x214401882110fd6) (w 0xc6373862302f6 0x1d040bd88090119 0x24411183f6807b 0x1b9425c82730a2e)) (q (w 0x2c8c02c403f8e76 0xd4c01f87470552 0x1fac096803100f6 0x15741398749007a) (w 0x188c0bd885115f2 0x1cfc39d86e50dce 0xf63a085610d8a 0xc64241805b0cdd)))))))) (q (q (q (q (q (q (w 0x2b841c983950696 0x182c10682730062 0x1b1439f873b02f6 0x1122018c7410ac2) (w 0xd4c08283f7003a 0x15743f5812d00f6 0x188c0bd880915f2 0x6b4224403f8dce)) (q (w 0x281c01f8209040e 0xf429180310446 0x1cfc36285610e82 0x202401d86e50e76) (w 0xc00c802102f6 0x1b9a000c00104e6 0xc218817f176e 0x6600080d31026))) (q (q (w 0xa54010c38704ad 0x1b540bf86e70ab2 0x34c06180030032 0x660e280018002) (w 0x1f52018c8970a95 0x1acc334840f0232 0x22ec2f782d700ea 0x1e7c18c803100e2)) (q (w 0x9cc00c8ad1072a 0x18dc2d384b908f2 0x1df43e587ab0dfa 0x406b800302f2) (w 0xcc4a687c88033 0x1f2c00c8b63038a 0x4001863703e2 0x19c42b386968033)))) (q (q (q (w 0xc644758153085a 0x340db8029072a 0x2840bd880908f2 0xc600182ab0152) (w 0x1de4377867111d1 0x2a403880310f0e 0x6400682ab0166 0x406b800302f2)) (q (w 0xfb4367400d88f2 0x35c2478a430696 0x12a00cc6370002 0x640da80250442) (w 0x35200cc6d50006 0x29bc247836501b6 0x42d38597036a 0x6442985b90c6e))) (q (q (w 0xc36a8af90bd6 0xe1c5b44025801a 0xc636a817f052a 0x281c148825b0209) (w 0xc4038850504f2 0x1b2c012806100ce 0x17ac2ac84110032 0x1b540bf8af90dce)) (q (w 0xc00686bf0da2 0x1ce41a583ec801b 0x1cd42f58ad10726 0x34362817915f2) (w 0x3600080d70006 0x103c173822b0071 0xa406588550cc2 0x5ec42884790a0a))))) (q (q (q (q (w 0x1c409682ab0152 0x35c57c855d0c72 0x4017800302fe 0x2200cc003001a) (w 0x29fc11580e905ce 0x1b7c36c817f0822 0x6435f86d10daa 0x214442985b908f2)) (q (w 0x34373855902f6 0xd43a140098006 0x3442985b90012 0x26e414140098006) (w 0x20d41fa83750f82 0x3631b84a303b2 0x261c11580e90099 0x141433088550822))) (q (q (w 0x16e400a806d02fe 0x15640bd885110a6 0x2cc03880a90dce 0xc004800d0556) (w 0x1b6200ac00101ae 0x214c2dc8817111e 0x560048003002a 0x2400680110e85)) (q (w 0x1112004c0150002 0x1c1404788eb009e 0x360bf817b1012 0x1eac3e5867111a9) (w 0x18e409680030dfa 0x5606b8af90aba 0x1ec00a808500ed 0x1b9c31180d70556)))) (q (q (q (w 0x6600080030012 0x5400c8c390019 0xaac096807b00ba 0x157400080d702f2) (w 0x24373862315f2 0x96c04a400d8006 0xac273899309ae 0x1b9c31189e30b2e)) (q (w 0x2f3c0bf866f067a 0x156403c817b1012 0x19bc37386d10d7e 0x141413c401582fe) (w 0xe0c0388483040e 0x541ca86cb1672 0x1b7c455860b0972 0x1b5c337831902f6))) (q (q (w 0xda00ac6d502fe 0x2564434834b0706 0xc6400a86d90456 0x22ac36f817f0cde) (w 0x182c00686d50dae 0x36001800902f6 0x12200ac1ad0cdd 0x2843b9817f0a46)) (q (w 0x6600180d70556 0x960bf80510029 0xa5412d801d0209 0x941088a070522) (w 0x8342d585990822 0x5fc33780150382 0x1b5435f86d10dae 0x400685230032)))))) (q (w 0x641d80090006 0x8342bc86390645 0xc1410482948013 0x16e42d580090252) (w 0x40018853041a 0x13 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1035927980457484320),(1,46),(2,470989680078401284014458950562990852562970),(3,56628540203030),(4,55011954481537115532550159),(5,8486213926214093389871),(7,1053922586415644778),(8,925728),(9,12215099446),(11,9298276025718331900056),(13,2535583481010590713603295122047008),(15,69521278372140897080107123),(16,963870386418860055),(17,1117024661197291551),(19,11807051234137447546912),(22,623987674153026860288674365466),(33,30510028758989411291672900727860142936095195283470),(34,2535578530763325079249585648762914),(41,86871888511009),(44,93547158688909870902428293036415167575010682163421198),(53,117661637206151),(55,16979836961),(56,14362787926),(57,76473413581702712410415165),(64,963221926005094775713949827087),(71,8855491124144945102947),(91,10671562899),(96,98415552807026),(97,1761313),(100,2072729),(101,166042362306595),(103,139098422640673),(105,12214255649),(110,8043744286515327655950),(111,14698143899),(113,1080949682677350433),(114,409845160357314579),(117,139104327958561),(118,10671579275),(122,10671595675),(124,12617924778),(131,11946770586),(143,6107578442),(150,1288047087694594062),(154,1302685),(159,63228026216474),(171,94018043199622),(172,98416089710726),(177,95117554827398),(178,99515601338502),(183,1080950775141892126),(185,194621209362531),(198,1116979579208007713),(202,544998782669348889),(207,1794207),(225,463918595677175822),(232,1053945678844493871),(246,1139547055636545569),(247,2072791),(255,12322906976431257542670),(257,8855473083357954695190),(262,432),(267,991336),(293,36574175471412439111032854),(299,963870386419859479),(303,1302667),(321,1671368),(322,282280554353289553171869614098),(336,1630361895557537869),(339,100615917846558),(365,927828944815702123),(384,21475328032),(401,15503638614),(404,10551893420373096783894),(406,481935193746874447),(419,16980517037),(436,3154452512),(446,1974321),(451,10604453918),(454,1504245711217672206),(463,188030649032726),(465,14698135585),(479,14942272545964605792262),(489,393248),(491,1761394),(501,1558308699096408090),(504,9335169526511544483992),(515,16711401505),(523,14429708423),(536,126450682568735),(541,2072825),(599,321),(601,8670951612621752713350),(602,15906717885),(605,1892466),(640,175929444237359),(646,1499250),(658,247723820377620494),(661,819738698756382743),(668,2039922),(686,3514655),(691,1695897),(695,3383583),(716,3547439),(719,8855256894083166822423),(720,3383607),(725,3547447),(730,1135020366264647741),(734,3948067152569081397327),(735,2039965),(736,216190376380383246),(738,47832447205401),(739,2028456387322359838346022978994186),(747,3514703),(753,3514711),(757,3514715),(765,3449191),(771,3416427),(780,927828394858102817),(783,5839044630),(788,1974304),(801,1558330690402738255),(805,991348),(807,1286297),(810,517970588104056911),(820,1135033560404377661),(824,2535600812170845502468571661484047),(842,9298239943588489093232),(851,391843407305375775),(853,10671579283),(865,981870490875019297),(868,63228026216518),(883,420),(886,25233924197),(897,63228026216470),(926,207),(933,3209981187697836023822),(950,119852807495711),(951,139104396075040),(961,32342566095827116572925966),(972,113254932422687),(982,74962034856219285826510962),(986,1794201),(1005,17044175241230),(1013,17594266599438),(1015,544997684231397408),(1033,704545),(1035,175929444130848),(1041,10671562887),(1053,12214755382),(1065,413),(1066,491552),(1072,23878314290927109606203414),(1074,7261716728910819167369514036420638),(1105,1135035759427665981),(1106,170434973065254),(1113,86871888822305),(1154,355810211233259542),(1177,136353804820632),(1185,8486186851289478258712),(1190,8389599347),(1194,175930249314333),(1201,491568),(1204,14315123789751940145186),(1221,132506989830176),(1227,8855473083357954695207),(1235,12282224775),(1325,126458200121478),(1334,416),(1367,138553096478876),(1392,7600878300365559554063),(1397,108202698242195238399959087),(1404,428),(1409,235851083202582),(1411,3691397142),(1413,8855364983772758269967),(1417,86441406191725022686732313),(1447,8486430115490425069607),(1455,963870386016215063),(1458,9150620988537844391975),(1459,1396163716931960863),(1467,8855473096552094556231),(1472,1035914785915191329),(1544,63779392733266),(1564,7583686688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567623 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x243f580b30645 0xc0b780098002 0x242878020801b 0x93c0e840158002) (w 0x21541698015160e 0x360068003068e 0x20ea00ac16f0005 0x543b7800d801a)) (q (w 0x662818000802b 0x1dbc00c80230029 0x2414001400d801a 0x664a686dc802b) (w 0x400486df0a06 0x1444000c83b001a 0x3628980008013 0x10a00ec2e10601))) (q (q (w 0x4b432a8b770156 0x1e043c987c50fd6 0x16640658c391616 0x2be4106855d0bae) (w 0x2400684790006 0x8e3f786dc8043 0x1b6400486d50a0e 0x8601080030002)) (q (w 0x1a4c2898b130f25 0x3042012c0030192 0x9434a87d900b2 0x2be42ae85070fae) (w 0x1f34288808f0f8a 0x443828b0b0f02 0x840018001051a 0x141c43282a68023)))) (q (q (q (w 0x1b5420e86e70bf6 0x8400886d70012 0x392008c6290002 0x296c1ca40218156) (w 0x4004800d00d6 0x261d180018022 0x2cc00487030ed9 0x1444000881301a6)) (q (w 0x24364876c801b 0x342188799063e 0x47a004c0011026 0x1db41c783a90696) (w 0x22cc1f283fd0682 0x204c0618567080e 0x1b7a004c0090002 0x403784070032))) (q (q (w 0x2d3c14a40018012 0x1a240ca87a68013 0x4dc000400d8e72 0x59417b80f88023) (w 0x3b40ac816302ae 0x400886ab01ea 0x105c00f81388033 0x140c21d8019134e)) (q (w 0x7e000801101be 0x37c35580ed0965 0x32012c0010022 0x1c400880df0e06) (w 0x4e404d89a7082e 0x7e00f80250002 0x9640983eb0d85 0x17ac01285050059))))) (q (q (q (q (w 0x3d406f80d715f2 0x269c16d800e8053 0x1aac076843b0052 0x3e00f80010022) (w 0x14038813f0019 0x35c0f78af90bd6 0x4406f86ab01da 0x16000800f003e)) (q (w 0x2abc1f2841705b5 0x17ac01288551146 0x37c07a80d715f2 0x7c0008011000a) (w 0x360648005801e 0x1400688230031 0x14e4000c73d0002 0x36000850c800b))) (q (q (w 0x12ea007c00107ad 0x1a400440118002 0x16e42e085a115c2 0x1d2a004c8170456) (w 0x245858743132e 0x1b6401186d48033 0x95c03783f10032 0xc008800f00e2)) (q (w 0x66000850d000a 0x1d2400989550d45 0x21841be89968027 0x17042b785b90026) (w 0x2603483290012 0xc00483d716bd 0x14ac00340098002 0x6400487350efa)))) (q (q (q (w 0x6a003c0110006 0x1b7c0bf83d30446 0x1afc36886c50daa 0xc00c8001000e) (w 0x2c0c2d440078022 0x2e040bf831f052a 0x204c069861904ae 0xc00880070186)) (q (w 0x1cd2003c0010a1a 0x1c412b80150d4e 0xa82004c003001e 0xe342fa85c702e6) (w 0xd3c1df81ff01ce 0x2d9c344817d065a 0x16ac303807f07fa 0x1e0c3ed8b070bae))) (q (q (w 0x1a4457c820d14da 0x1a429281430d16 0x14c069861904ae 0x400480c31026) (w 0xa52004c003000e 0x2c0bf8285013e 0x16ac11180110daa 0x8341b483d310aa)) (q (w 0x1b4435f80030002 0x1eb2005c6c50cf2 0x2be412785e3073e 0x95c2df818d0b8a) (w 0x2c061881300a6 0x400486790d8a 0x1e000850d000e 0x1a3c173817f0035)))))) (q (q (q (q (q (w 0x2154345867b0d32 0x30e42cf82028013 0x5fc334400b8006 0x21542d58295026a) (w 0x2400180a7041a 0x3c038800b07e2 0x1c00080030976 0xc7c1254009800a)) (q (w 0x51c05386b30d52 0xa545b281351026 0x29c10682030b56 0x2baa008c0031026) (w 0x1a3c37384570bf6 0x4434286970d26 0x460018813000e 0x85c19e804512c5))) (q (q (w 0x187c37687cb06fa 0xa545b2817702fe 0x2c1c31685ab02a2 0x204c0538853041a) (w 0x5600884b90006 0x8340bf85ab1149 0x441f880150d1e 0xc00480c30976)) (q (w 0x2600280070002 0x1d1c06987ef0005 0x56251898a8023 0x1d0c00a84af0025) (w 0x1d1c25d873f0022 0x4002800901a6 0x460cf80068013 0x16d44518643026d)))) (q (q (q (w 0x425d800a8027 0x258a005c00f00e2 0xd24115864b00e6 0x24cc07581ed0506) (w 0x2400380cf026a 0x1400580c30006 0x4d400986c2802b 0x17ac42985b90a02)) (q (w 0x38a00cc00315f2 0x2c00a8019026a 0x2e0088009000e 0x2c1c14880a71285) (w 0xc1a381d1049e 0x25a200ac20d0b56 0x740e185bd0102 0x1a8c39c873f069e))) (q (q (w 0x1b9439d87350e82 0x17ac1698135002a 0x2be41e988550b72 0x24007807110a6) (w 0x425d80110006 0x9a00cc0070016 0x16e42f581350026 0x644298af910aa)) (q (w 0x4e00380110012 0x5422a84b50989 0x1409a81ed042e 0x1c00580010976) (w 0x4c06988130012 0x4d406180168013 0x4400280130012 0xa003c00d000e))))) (q (q (w 0x1cf400340098d4e 0x1a005c7b5000f 0x193c029400d8192 0x1d2401086708023) (w 0x1b9439d87470e72 0x3c03880dd0012 0x3400180050016 0x40088007070e)) (q (w 0xe000850d000e 0x41c07c80f505ed 0x3040ab816302ca 0x4006882304be) (w 0x38003016e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h71 h80 h95 h96 h97 h104 h112 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1126,(R u110 Z2364 110),Z3793⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨Z653,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u127 (R u123 Z3045 123) 127),Z4007⟩,⟨Z936,Z1962,Z3495,Z4110⟩⟩,⟨⟨(R u65 Z116 65),Z1182,Z2512,Z3835⟩,⟨Z518,(R u123 Z1383 123),Z2779,Z3943⟩,⟨Z724,Z1764,(R u123 (R u108 Z3105 108) 123),Z4026⟩,⟨(R u18 Z983 18),Z2065,Z3572,Z4128⟩⟩,⟨⟨(R u1 Z211 1),Z1224,Z2604,Z3875⟩,⟨Z550,Z1479,(R Z2883 u55 55),Z3962⟩,⟨(R u32 Z780 32),(R u108 (R u98 Z1827 98) 108),(R u63 Z3269 63),Z4045⟩,⟨Z1039,Z2181,Z3618,Z4152⟩⟩,⟨⟨Z316,Z1262,Z2665,Z3904⟩,⟨Z626,(R u32 Z1512 32),(R u123 Z2954 123),Z3981⟩,⟨(R u82 Z901 82),Z1893,Z3341,Z4064⟩,⟨Z1076,(R u112 (R u108 Z2267 108) 112),Z3721,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1135,(R u112 (R u110 Z2371 110) 112),Z3805⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z658,(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3055 123) 127),Z4011⟩,⟨Z949,(R Z1982 u55 55),Z3505,Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1190 32),(R Z2538 u97 97),Z3849⟩,⟨Z524,Z1424,Z2788,Z3949⟩,⟨Z735,Z1777,(R Z3199 u61 61),Z4030⟩,⟨(R u82 Z1000 82),Z2076,Z3578,Z4132⟩⟩,⟨⟨(R u65 Z237 65),(R Z1232 u96 96),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z557,(R (R Z1495 u95 95) u125 125),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3967⟩,⟨(R u32 Z791 32),(R u108 (R u98 Z1840 98) 108),Z3318,Z4049⟩,⟨Z1048,(R (R Z2193 u44 44) u59 59),Z3635,Z4156⟩⟩,⟨⟨Z320,Z1274,Z2679,Z3911⟩,⟨Z634,(R u32 Z1516 32),Z2969,Z3985⟩,⟨(R u82 Z907 82),(R Z1903 u97 97),Z3445,Z4088⟩,⟨(R u18 Z1087 18),(R (R Z2297 u46 46) u61 61),Z3735,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1154 u31 31) u55 55),(R u63 Z2396 63),Z3816⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2753,Z3935⟩,⟨Z664,(R u98 Z1735 98),(R u127 (R u123 Z3062 123) 127),Z4015⟩,⟨Z961,(R (R (R Z2006 u71 71) u104 104) u111 111),Z3536,Z4119⟩⟩,⟨⟨Z175,(R u32 Z1197 32),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z530,Z1452,Z2801,Z3954⟩,⟨(R Z750 u31 31),Z1789,(R u110 Z3222 110),Z4034⟩,⟨(R u82 Z1011 82),Z2086,Z3595,Z4144⟩⟩,⟨⟨Z287,Z1236,(R u123 Z2640 123),Z3885⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1499 u95 95) u125 125),Z2922,Z3973⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,Z3324,Z4055⟩,⟨Z1058,(R u123 (R u108 Z2204 108) 123),Z3651,Z4160⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z1286,Z2691,Z3915⟩,⟨Z643,Z1534,Z2978,Z3994⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),Z3462,Z4097⟩,⟨(R u82 Z1103 82),(R u110 Z2307 110),Z3763,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1177 u95 95) u119 119),(R u63 Z2402 63),Z3828⟩,⟨Z497,(R u123 Z1371 123),Z2762,Z3939⟩,⟨(R Z695 u46 46),Z1746,(R (R Z3092 u44 44) u59 59),Z4020⟩,⟨Z970,Z2014,Z3543,Z4123⟩⟩,⟨⟨(R Z191 u66 66),Z1212,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),Z2859,Z3958⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R Z1796 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4040⟩,⟨Z1027,(R (R Z2112 u97 97) u106 106),Z3614,Z4148⟩⟩,⟨⟨Z309,Z1248,Z2654,Z3897⟩,⟨Z620,(R u32 Z1503 32),(R (R Z2935 u59 59) u61 61),Z3977⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,Z3333,Z4060⟩,⟨Z1069,(R u112 (R u108 Z2255 108) 112),Z3704,Z4164⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1305 18),Z2700,Z3919⟩,⟨Z648,(R u32 Z1620 32),Z3004,Z3998⟩,⟨Z924,(R u98 Z1938 98),Z3467,Z4106⟩,⟨(R u82 Z1114 82),(R u112 (R u110 Z2357 110) 112),Z3784,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,(R u110 Z2365 110),Z3800⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z654,(R u32 (R Z1630 u31 31) 32),(R u127 (R u123 Z3049 123) 127),Z4008⟩,⟨Z937,Z1971,Z3496,Z4111⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1184 32),Z2513,Z3837⟩,⟨Z519,(R u123 Z1387 123),Z2781,Z3944⟩,⟨Z725,Z1765,Z3177,Z4027⟩,⟨(R u82 Z997 82),Z2067,Z3574,Z4129⟩⟩,⟨⟨(R u1 Z212 1),Z1227,(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨Z551,Z1481,Z2898,Z3963⟩,⟨(R u32 Z783 32),(R u98 Z1828 98),(R u63 (R u32 Z3271 32) 63),Z4046⟩,⟨Z1043,Z2183,Z3619,Z4153⟩⟩,⟨⟨Z317,Z1267,Z2670,Z3906⟩,⟨Z628,(R u32 Z1513 32),(R Z2963 u125 125),Z3982⟩,⟨(R u82 Z902 82),Z1894,Z3385,Z4079⟩,⟨(R u18 Z1077 18),(R u112 (R u108 Z2268 108) 112),Z3722,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1141,(R u110 Z2375 110),Z3806⟩,⟨(R u65 Z446 65),Z1337,(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨Z659,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3056 123) 127),Z4012⟩,⟨Z950,(R Z1983 u55 55),Z3517,Z4116⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1191 32),(R Z2539 u97 97),Z3854⟩,⟨Z525,Z1428,Z2793,Z3950⟩,⟨(R Z747 u31 31),Z1778,(R (R Z3200 u46 46) u61 61),Z4031⟩,⟨(R u82 Z1007 82),Z2077,Z3579,Z4141⟩⟩,⟨⟨(R u65 Z238 65),(R Z1233 u96 96),(R u123 Z2628 123),Z3882⟩,⟨Z562,(R (R Z1496 u95 95) u125 125),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3969⟩,⟨(R u32 Z794 32),Z1852,Z3319,Z4051⟩,⟨Z1051,(R (R Z2195 u44 44) u59 59),Z3639,Z4157⟩⟩,⟨⟨Z323,Z1280,Z2680,Z3912⟩,⟨Z637,Z1525,Z2971,Z3986⟩,⟨(R u82 Z909 82),(R Z1904 u97 97),Z3446,Z4091⟩,⟨(R u18 Z1089 18),(R (R Z2299 u46 46) u61 61),Z3739,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1155 u31 31) u55 55),(R u63 Z2398 63),Z3817⟩,⟨(R u65 Z452 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2755,Z3936⟩,⟨Z666,(R u98 Z1737 98),(R u127 (R u123 Z3063 123) 127),Z4016⟩,⟨Z962,(R (R (R (R Z2008 u71 71) u104 104) u111 111) u119 119),Z3538,Z4120⟩⟩,⟨⟨Z184,(R u32 Z1200 32),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z531,Z1453,Z2802,Z3955⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z1790,(R u110 Z3223 110),Z4036⟩,⟨Z1021,Z2103,Z3596,Z4145⟩⟩,⟨⟨Z288,Z1239,(R Z2643 u119 119),Z3886⟩,⟨(R u108 Z600 108),Z1500,Z2932,Z3974⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,Z3325,Z4057⟩,⟨Z1063,(R u108 Z2205 108),Z3665,Z4161⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z1288,Z2692,Z3916⟩,⟨Z645,Z1535,Z2991,Z3995⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),Z3463,Z4099⟩,⟨(R u82 Z1107 82),(R u110 Z2309 110),Z3765,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2488,Z3829⟩,⟨Z512,(R u123 Z1376 123),Z2767,Z3940⟩,⟨Z703,Z1751,(R (R Z3093 u28 28) u59 59),Z4022⟩,⟨(R u18 Z971 18),Z2017,Z3553,Z4125⟩⟩,⟨⟨(R u1 Z205 1),Z1214,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z544,(R (R Z1471 u31 31) u61 61),Z2872,Z3959⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1799,(R u63 Z3265 63),Z4042⟩,⟨Z1032,(R (R Z2114 u97 97) u106 106),Z3615,Z4149⟩⟩,⟨⟨Z310,Z1251,Z2656,Z3900⟩,⟨Z621,(R u32 Z1504 32),(R (R Z2938 u59 59) u61 61),Z3978⟩,⟨(R u82 (R u65 Z866 65) 82),Z1882,Z3335,Z4061⟩,⟨Z1070,(R u112 (R u108 Z2256 108) 112),Z3716,Z4165⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1316 82),Z2719,Z3920⟩,⟨Z650,(R u32 Z1626 32),(R Z3015 u106 106),Z4002⟩,⟨Z926,(R u110 (R u98 Z1948 98) 110),Z3488,Z4107⟩,⟨(R u82 Z1115 82),(R u112 (R u110 Z2358 110) 112),Z3787,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1130,(R u112 (R u110 Z2369 110) 112),Z3801⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),Z2736,Z3928⟩,⟨Z656,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u127 (R u123 Z3050 123) 127),Z4009⟩,⟨Z940,Z1976,Z3498,Z4112⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),Z2525,Z3841⟩,⟨Z521,(R Z1388 u95 95),Z2782,Z3945⟩,⟨Z726,Z1766,Z3195,Z4028⟩,⟨(R u82 Z998 82),Z2070,Z3575,Z4130⟩⟩,⟨⟨(R u1 Z213 1),(R Z1229 u96 96),(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨Z555,Z1490,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3964⟩,⟨(R u32 Z785 32),(R u98 Z1829 98),(R u63 (R u32 Z3273 32) 63),Z4047⟩,⟨Z1044,Z2185,Z3620,Z4154⟩⟩,⟨⟨Z318,Z1268,Z2673,Z3907⟩,⟨Z631,(R u32 Z1514 32),Z2965,Z3983⟩,⟨(R u82 Z903 82),(R Z1900 u97 97),Z3432,Z4081⟩,⟨(R u18 Z1081 18),(R u108 (R Z2273 u106 106) 108),Z3724,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1151 u31 31) u55 55),(R u110 (R Z2380 u106 106) 110),Z3810⟩,⟨(R u65 Z447 65),Z1341,(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3057 123) 127),Z4013⟩,⟨Z951,(R Z1984 u55 55),Z3521,Z4117⟩⟩,⟨⟨(R Z139 u71 71),Z1192,(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨Z528,Z1430,Z2794,Z3951⟩,⟨(R Z748 u31 31),Z1779,(R (R Z3201 u46 46) u61 61),Z4032⟩,⟨(R u82 Z1008 82),Z2080,Z3589,Z4142⟩⟩,⟨⟨(R u65 Z239 65),(R Z1234 u96 96),(R u123 Z2629 123),Z3883⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R (R Z2911 u104 104) u128 128),Z3970⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,Z3321,Z4053⟩,⟨Z1053,(R Z2196 u59 59),Z3641,Z4158⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1283,Z2683,Z3913⟩,⟨Z638,Z1532,Z2972,Z3991⟩,⟨(R u82 Z910 82),Z1905,Z3452,Z4093⟩,⟨(R u18 Z1094 18),(R (R Z2300 u46 46) u61 61),Z3741,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1156,(R u63 Z2399 63),Z3823⟩,⟨Z455,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2756,Z3937⟩,⟨Z669,(R u98 Z1740 98),(R u123 Z3068 123),Z4017⟩,⟨Z966,(R (R (R (R Z2009 u71 71) u104 104) u111 111) u119 119),Z3539,Z4121⟩⟩,⟨⟨Z185,(R u32 Z1202 32),(R u98 (R u82 Z2577 82) 98),Z3862⟩,⟨Z532,Z1455,Z2804,Z3956⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1791,(R (R Z3225 u125 125) u128 128),Z4038⟩,⟨Z1023,Z2109,Z3602,Z4146⟩⟩,⟨⟨(R Z298 u66 66),Z1245,Z2647,Z3895⟩,⟨(R Z612 u80 80),(R u32 Z1501 32),(R (R Z2933 u59 59) u61 61),Z3975⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z3327,Z4058⟩,⟨Z1064,(R u123 Z2216 123),Z3684,Z4162⟩⟩,⟨⟨Z406,(R u18 Z1293 18),Z2694,Z3917⟩,⟨Z646,Z1536,Z2992,Z3996⟩,⟨Z917,(R u110 (R u98 Z1936 98) 110),Z3464,Z4103⟩,⟨(R u82 Z1109 82),(R u110 Z2311 110),Z3773,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2499,Z3830⟩,⟨Z513,Z1381,Z2768,Z3941⟩,⟨(R u110 Z706 110),Z1754,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4023⟩,⟨(R u18 Z974 18),Z2021,Z3559,Z4126⟩⟩,⟨⟨(R u1 Z206 1),Z1215,Z2594,Z3873⟩,⟨Z545,(R (R Z1473 u31 31) u61 61),(R Z2880 u55 55),Z3960⟩,⟨Z778,(R u34 Z1802 34),(R u63 Z3266 63),Z4043⟩,⟨Z1037,(R u34 Z2125 34),Z3616,Z4150⟩⟩,⟨⟨Z314,Z1256,Z2657,Z3901⟩,⟨Z622,Z1507,(R u123 Z2942 123),Z3979⟩,⟨(R u18 Z890 18),Z1886,Z3337,Z4062⟩,⟨Z1072,(R u108 Z2259 108),Z3718,Z4166⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1319 82),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨Z651,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z3016 u106 106),Z4005⟩,⟨Z934,(R u110 (R u98 Z1949 98) 110),Z3489,Z4108⟩,⟨(R u82 Z1120 82),(R u112 (R u110 Z2359 110) 112),Z3789,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1132,(R u112 (R u110 Z2370 110) 112),Z3803⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),Z2745,Z3929⟩,⟨Z657,(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3051 123) 127),Z4010⟩,⟨Z948,(R Z1979 u55 55),Z3500,Z4113⟩⟩,⟨⟨(R u65 Z128 65),Z1189,(R Z2537 u97 97),Z3847⟩,⟨Z522,Z1423,Z2783,Z3947⟩,⟨Z729,Z1768,(R (R Z3198 u46 46) u61 61),Z4029⟩,⟨(R u82 Z999 82),Z2074,Z3577,Z4131⟩⟩,⟨⟨(R u65 Z225 65),(R Z1230 u96 96),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z556,(R Z1494 u95 95),(R (R Z2907 u119 119) u128 128),Z3965⟩,⟨(R u32 Z789 32),(R u108 (R u98 Z1839 98) 108),Z3317,Z4048⟩,⟨Z1046,(R (R Z2191 u44 44) u59 59),Z3632,Z4155⟩⟩,⟨⟨Z319,Z1273,Z2678,Z3908⟩,⟨Z633,(R u32 Z1515 32),Z2966,Z3984⟩,⟨(R u82 Z906 82),(R Z1901 u97 97),Z3437,Z4083⟩,⟨(R u18 Z1083 18),Z2276,Z3733,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1153 u31 31) u55 55),(R u63 Z2394 63),Z3813⟩,⟨(R u65 Z449 65),Z1355,(R (R Z2752 u119 119) u125 125),Z3934⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3061 123) 127),Z4014⟩,⟨Z960,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3524,Z4118⟩⟩,⟨⟨Z172,(R u32 Z1196 32),(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨Z529,Z1447,Z2800,Z3953⟩,⟨(R Z749 u31 31),Z1782,(R u110 Z3220 110),Z4033⟩,⟨(R u82 Z1009 82),Z2083,Z3591,Z4143⟩⟩,⟨⟨Z275,Z1235,(R u123 Z2635 123),Z3884⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1498 u125 125),Z2912,Z3971⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z3323,Z4054⟩,⟨Z1057,(R u123 (R u108 Z2199 108) 123),Z3644,Z4159⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z1285,Z2690,Z3914⟩,⟨Z640,Z1533,Z2977,Z3993⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z3460,Z4095⟩,⟨(R u18 Z1095 18),(R Z2302 u61 61),Z3756,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1176 u71 71) u95 95),(R u63 Z2401 63),Z3826⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),Z2757,Z3938⟩,⟨Z671,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106),Z3071,Z4018⟩,⟨Z967,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3540,Z4122⟩⟩,⟨⟨(R Z190 u66 66),Z1211,(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨Z539,(R (R Z1469 u31 31) u61 61),Z2805,Z3957⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R Z1793 u97 97),(R u63 Z3235 63),Z4039⟩,⟨Z1025,(R (R Z2111 u97 97) u106 106),Z3613,Z4147⟩⟩,⟨⟨Z308,Z1247,Z2652,Z3896⟩,⟨Z618,(R u32 Z1502 32),(R (R Z2934 u59 59) u61 61),Z3976⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,Z3328,Z4059⟩,⟨Z1065,(R u112 (R u108 Z2254 108) 112),Z3686,Z4163⟩⟩,⟨⟨(R u1 Z411 1),(R u18 Z1297 18),Z2697,Z3918⟩,⟨Z647,(R Z1552 u96 96),Z2998,Z3997⟩,⟨Z922,(R u98 Z1937 98),Z3465,Z4104⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3774,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2511,Z3833⟩,⟨Z515,(R u123 Z1382 123),Z2776,Z3942⟩,⟨(R Z718 u80 80),Z1763,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4024⟩,⟨(R u18 Z982 18),Z2064,Z3560,Z4127⟩⟩,⟨⟨(R u1 Z207 1),Z1218,Z2598,Z3874⟩,⟨Z546,Z1478,(R Z2881 u55 55),Z3961⟩,⟨Z779,(R u34 Z1811 34),(R u63 (R u32 Z3268 32) 63),Z4044⟩,⟨Z1038,Z2170,Z3617,Z4151⟩⟩,⟨⟨Z315,Z1260,Z2664,Z3902⟩,⟨Z624,Z1510,(R u123 Z2953 123),Z3980⟩,⟨(R u18 (R Z900 u2 2) 18),Z1892,Z3339,Z4063⟩,⟨Z1074,(R u112 (R u108 Z2266 108) 112),Z3719,Z4167⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1322 82),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z652,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z3017 u106 106),Z4006⟩,⟨Z935,Z1958,Z3493,Z4109⟩,⟨(R u82 Z1121 82),(R u110 Z2363 110),Z3792,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
