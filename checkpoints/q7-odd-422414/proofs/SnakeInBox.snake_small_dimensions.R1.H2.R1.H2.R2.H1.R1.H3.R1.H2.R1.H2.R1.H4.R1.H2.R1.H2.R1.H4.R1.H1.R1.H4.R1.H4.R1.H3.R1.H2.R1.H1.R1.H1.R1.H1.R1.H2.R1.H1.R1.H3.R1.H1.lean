import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2088249 : Store4 := (node (node (node (node (node (lf 155655) (lf 101167352037526) (lf 1044962122311188646) (lf 155655)) (node (lf 6493974569610265067656) (lf 696393) (lf 139104933028053) (lf 6493974569610265067656)) (node (lf 103914386186381) (lf 1712209) (lf 3326245) (lf 103914386186381)) (node (lf 58827831894059) (lf 136904298930391) (lf 105565330604086) (lf 58827831894059))) (node (node (lf 13356032135) (lf 12953526425) (lf 130307900334251) (lf 13356032135)) (node (lf 14161436819) (lf 1035945575462789254) (lf 66528305946681) (lf 14161436819)) (node (lf 6509830169) (lf 14027399313) (lf 3309933) (lf 6509830169)) (node (lf 495422350444281894) (lf 53332555767837) (lf 133053390143546) (lf 495422350444281894))) (node (node (lf 13624270987) (lf 103366643826842) (lf 7449960495) (lf 13624270987)) (node (lf 100615582834823) (lf 58829174317131) (lf 8255266875) (lf 100615582834823)) (node (lf 1008894837687255184) (lf 16443449557) (lf 126453501706256) (lf 1008894837687255184)) (node (lf 12953460911) (lf 1843415) (lf 128656685744206) (lf 12953460911))) (node (node (lf 5301985295) (lf 139101174472861) (lf 134706483716307) (lf 5301985295)) (node (lf 7969822190145161576596) (lf 15906611405) (lf 1007735) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 14430036119) (lf 138548666662936) (lf 127005338427527)) (node (lf 133053390676114) (lf 133606435250403) (lf 2064508) (lf 133053390676114)))) (node (node (node (lf 1204363) (lf 35737953558553) (lf 197919140266056) (lf 1204363)) (node (lf 7674638256168252833928) (lf 1745101) (lf 8121147507) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 53331750395921) (lf 3211577) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 136904298930389) (lf 123157516910646) (lf 129205167022219))) (node (node (lf 84122371432583) (lf 1116998273120780440) (lf 129758144512170) (lf 84122371432583)) (node (lf 117108525703317) (lf 7047159881) (lf 545000433077911608) (lf 117108525703317)) (node (lf 35736342732825) (lf 133605092925651) (lf 3252619) (lf 35736342732825)) (node (lf 97318524510351) (lf 12839492372788570325020) (lf 117660629778496) (lf 97318524510351))) (node (node (lf 7453250302387237781643) (lf 35738222026781) (lf 15906709713) (lf 7453250302387237781643)) (node (lf 118209782145159) (lf 128656686547147) (lf 68727329235005) (lf 118209782145159)) (node (lf 19596214316) (lf 16443416725) (lf 85772107743256) (lf 19596214316)) (node (lf 1450129) (lf 1843297) (lf 1753174) (lf 1450129))) (node (node (lf 113809185431687) (lf 138551351550108) (lf 134156727894226) (lf 113809185431687)) (node (lf 3959660571) (lf 61028331806791) (lf 3162371) (lf 3959660571)) (node (lf 1368201) (lf 66526426882133) (lf 113260167282716) (lf 1368201)) (node (lf 7852171315) (lf 1892455) (lf 136354475212896) (lf 7852171315)))) (node (node (node (lf 4765048839) (lf 66524816023577) (lf 16712016103) (lf 4765048839)) (node (lf 10134659219) (lf 12027736546106405347334) (lf 7986896999) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 14027448521) (lf 3293509) (lf 8117414157133615890572)) (node (lf 128655344099466) (lf 123709622395033) (lf 138550679928886) (lf 128655344099466))) (node (node (lf 13490069641) (lf 549472143847866410) (lf 1639370194860736556) (lf 13490069641)) (node (lf 3691192343) (lf 15638012103) (lf 136905573990584) (lf 3691192343)) (node (lf 106113677893785) (lf 5704933397) (lf 85771570872336) (lf 106113677893785)) (node (lf 96218677297294) (lf 123709890863261) (lf 128655746220096) (lf 96218677297294))) (node (node (lf 112710479093899) (lf 68723839311925) (lf 15839592624) (lf 112710479093899)) (node (lf 1253401) (lf 6241787981) (lf 563017030879117372) (lf 1253401)) (node (lf 12282355879) (lf 531473140380385302) (lf 113259898847256) (lf 12282355879)) (node (lf 11289920813158069854226) (lf 15101305049) (lf 133055269191766) (lf 11289920813158069854226))) (node (node (lf 927820697673220230) (lf 35738154827808) (lf 2007157) (lf 927820697673220230)) (node (lf 102265051635858) (lf 114912858300559) (lf 3227913) (lf 102265051635858)) (node (lf 1908913) (lf 66526426882121) (lf 128653330300956) (lf 1908913)) (node (lf 531455546046693414) (lf 4353927054535982596166) (lf 136354877866086) (lf 531455546046693414)))) (node (node (node (lf 11208351879) (lf 136902151184567) (lf 16712016073) (lf 11208351879)) (node (lf 12013723795) (lf 127007486173319) (lf 7986798647) (lf 12013723795)) (node (lf 4362346525) (lf 123709085556881) (lf 3244381) (lf 4362346525)) (node (lf 7315267629) (lf 8265118743802991411352) (lf 1523770) (lf 7315267629))) (node (node (lf 11476770955) (lf 103916399648923) (lf 16980484301) (lf 11476770955)) (node (lf 3691175943) (lf 15638143177) (lf 8389615723) (lf 3691175943)) (node (lf 106113677861009) (lf 14832804051) (lf 113259361976336) (lf 106113677861009)) (node (lf 12953460911) (lf 1135030266232471756) (lf 117661569302606) (lf 12953460911))) (node (node (lf 1171471) (lf 95509714816837451367415836) (lf 1990771) (lf 1171471)) (node (lf 88520954929289) (lf 14832738507) (lf 139104597410012) (lf 88520954929289)) (node (lf 15503646887) (lf 14564384967) (lf 126454038577176) (lf 15503646887)) (node (lf 133602945163411) (lf 15101206689) (lf 1884262) (lf 133602945163411))) (node (node (lf 2951695242168969052172) (lf 106115490054320) (lf 13724936101522781667380) (lf 2951695242168969052172)) (node (lf 3394471143134332141580) (lf 13893198023) (lf 3178789) (lf 3394471143134332141580)) (node (lf 1044936280432230536) (lf 66526963769369) (lf 105564793733166) (lf 1044936280432230536)) (node (lf 101717107957911) (lf 128108608643239) (lf 138554169589866) (lf 101717107957911))))) (node (node (node (node (lf 141838208024582) (lf 100617260679318) (lf 127558852591782) (lf 141838208024582)) (node (lf 7674566190327676371080) (lf 178126521466952) (lf 136355885498580) (lf 7674566190327676371080)) (node (lf 121508719763613) (lf 53331750412365) (lf 3211559) (lf 121508719763613)) (node (lf 102816082649227) (lf 136903762043081) (lf 113261912113206) (lf 102816082649227))) (node (node (lf 7305658333200028598407) (lf 16711688377) (lf 130307900137643) (lf 7305658333200028598407)) (node (lf 7748434236364146507923) (lf 5436416071) (lf 545000433883349080) (lf 7748434236364146507923)) (node (lf 4362346513) (lf 15101206673) (lf 3285391) (lf 4362346513)) (node (lf 495422350444281870) (lf 68725987057741) (lf 136351925076026) (lf 495422350444281870))) (node (node (lf 11476885643) (lf 103366643761306) (lf 7449927759) (lf 11476885643)) (node (lf 118207768879239) (lf 129206509478091) (lf 2072701) (lf 118207768879239)) (node (lf 1008911880453062808) (lf 14564368533) (lf 128652524994576) (lf 1008911880453062808)) (node (lf 11879702673) (lf 1843407) (lf 133054732320846) (lf 11879702673))) (node (node (lf 96216999387275) (lf 105565801365660) (lf 134706483716275) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 15906480269) (lf 1007727) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 972895731106496662) (lf 100066027552796) (lf 127005875298439)) (node (lf 3825639475) (lf 15705358563) (lf 126458870415456) (lf 3825639475)))) (node (node (node (lf 9799024774) (lf 66524816023607) (lf 16712016103) (lf 9799024774)) (node (lf 3422740499) (lf 14228750536) (lf 8121147495) (lf 3422740499)) (node (lf 8117414157133615939732) (lf 53331750363153) (lf 3277117) (lf 8117414157133615939732)) (node (lf 102266259726474) (lf 123709622493337) (lf 126456051843126) (lf 102266259726474))) (node (node (lf 13490004103) (lf 1531963) (lf 129758144315562) (lf 13490004103)) (node (lf 116558434312338) (lf 5973286921) (lf 136905641238745) (lf 116558434312338)) (node (lf 35736342700049) (lf 133605092909203) (lf 3187075) (lf 35736342700049)) (node (lf 96768768688294) (lf 139103322218709) (lf 1572928) (lf 96768768688294))) (node (node (lf 9887797121270329483274) (lf 68723839311931) (lf 15906513073) (lf 9887797121270329483274)) (node (lf 819738705199775878) (lf 113263389532298) (lf 563017031416119388) (lf 819738705199775878)) (node (lf 1368103) (lf 9003002018649834406036) (lf 100065759117336) (lf 1368103)) (node (lf 12953460881) (lf 53332488683552) (lf 123159664394326) (lf 12953460881))) (node (node (lf 113811198713999) (lf 1581121) (lf 134156727894194) (lf 113811198713999)) (node (lf 102814874558611) (lf 495439944778072078) (lf 3187075) (lf 102814874558611)) (node (lf 1908903) (lf 53332287348809) (lf 1277980) (lf 1908903)) (node (lf 4094107701) (lf 61029942616135) (lf 138553498501216) (lf 4094107701)))) (node (node (node (lf 10134560903) (lf 11511308765289750364184) (lf 16712016073) (lf 10134560903)) (node (lf 10403094675) (lf 127008023060679) (lf 7986896983) (lf 10403094675)) (node (lf 1318945) (lf 15101206735) (lf 3342661) (lf 1318945)) (node (lf 4094009387) (lf 136904298930329) (lf 105565599039546) (lf 4094009387))) (node (node (lf 13490135177) (lf 549472143847866394) (lf 16980484331) (lf 13490135177)) (node (lf 5838675991) (lf 13490512009) (lf 136904768684216) (lf 5838675991)) (node (lf 123705863938201) (lf 6241853525) (lf 100065222246416) (lf 123705863938201)) (node (lf 1450033) (lf 139103322218653) (lf 133053792796736) (lf 1450033))) (node (node (lf 112710479126669) (lf 35738221912093) (lf 15839396016) (lf 112710479126669)) (node (lf 3246879176145877778452) (lf 7315529805) (lf 139104664527069) (lf 3246879176145877778452)) (node (lf 11745419399) (lf 531472590289027094) (lf 117657945423896) (lf 11745419399)) (node (lf 11289920815357093109778) (lf 15101305041) (lf 136353804124246) (lf 11289920815357093109778))) (node (node (lf 927837190414786698) (lf 35737886392352) (lf 68727597867123) (lf 927837190414786698)) (node (lf 102265051635850) (lf 14027448519) (lf 3244301) (lf 102265051635850)) (node (lf 1515657) (lf 66526426882073) (lf 133051376877596) (lf 1515657)) (node (lf 531455546046693398) (lf 4353927054535982596134) (lf 138553901154406) (lf 531455546046693398)))) (node (node (node (lf 13355835527) (lf 12416639129) (lf 1925227) (lf 13355835527)) (node (lf 14161207443) (lf 127008023044231) (lf 7986667575) (lf 14161207443)) (node (lf 6509830173) (lf 14027432081) (lf 3318163) (lf 6509830173)) (node (lf 4094009357) (lf 9150593986187708924056) (lf 123157785346106) (lf 4094009357))) (node (node (lf 13624254603) (lf 103916399583387) (lf 138554371817676) (lf 13624254603)) (node (lf 5838921751) (lf 14564270217) (lf 8389615675) (lf 5838921751)) (node (lf 123705863905425) (lf 16443416787) (lf 117657408552976) (lf 123705863905425)) (node (lf 11879702673) (lf 1008927826794610844) (lf 1687630) (lf 11879702673))) (node (node (lf 3154255887) (lf 106115557187741) (lf 67627817787443) (lf 3154255887)) (node (lf 119307817394327) (lf 15906480331) (lf 139104597409980) (lf 119307817394327)) (node (lf 15503515783) (lf 14564384919) (lf 128653061865496) (lf 15503515783)) (node (lf 133603213598867) (lf 1013430876934635680) (lf 1917034) (lf 133603213598867))) (node (node (lf 2951695242168969052168) (lf 106115490054304) (lf 139104933028083) (lf 2951695242168969052168)) (node (lf 103914654638235) (lf 13893197967) (lf 3195173) (lf 103914654638235)) (node (lf 1400875) (lf 136903762043093) (lf 1425454) (lf 1400875)) (node (lf 100617327796375) (lf 127008828350631) (lf 136355683172466) (lf 100617327796375))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 127008761233574) (lf 1138823)) (node (lf 7674638256168252850316) (lf 1679561) (lf 138554908754132) (lf 7674638256168252850316)) (node (lf 121508719730837) (lf 53331750412361) (lf 3162419) (lf 121508719730837)) (node (lf 129205167055019) (lf 119311441666201) (lf 117659958689846) (lf 129205167055019))) (node (node (lf 40133852274697) (lf 136902151184537) (lf 129207851638955) (lf 40133852274697)) (node (lf 10182981059645553156114) (lf 5973286983) (lf 545000433883349048) (lf 10182981059645553156114)) (node (lf 6509830161) (lf 8265082710607389065360) (lf 3309941) (lf 6509830161)) (node (lf 495422350444249102) (lf 53332555702301) (lf 138550948364346) (lf 495422350444249102))) (node (node (lf 13624369291) (lf 102816283967642) (lf 7449927727) (lf 13624369291)) (node (lf 118209782161559) (lf 129206375243915) (lf 68727732084797) (lf 118209782161559)) (node (lf 1008911880453062800) (lf 16443482325) (lf 136349106503696) (lf 1008911880453062800)) (node (lf 12953460881) (lf 1761487) (lf 136353267253326) (lf 12953460881))) (node (node (lf 113809185431691) (lf 138551351550138) (lf 134706483585203) (lf 113809185431691)) (node (lf 7969822190145161576584) (lf 8707854109071898132620) (lf 974959) (lf 7969822190145161576584)) (node (lf 1450151) (lf 1777753) (lf 102265050841116) (lf 1450151)) (node (lf 4094074931) (lf 16242229475) (lf 128657893703776) (lf 4094074931)))) (node (node (node (lf 2617319431) (lf 66524279136281) (lf 15638257865) (lf 2617319431)) (node (lf 3422773267) (lf 1630279) (lf 8121147479) (lf 3422773267)) (node (lf 8117414157133615939724) (lf 14027448525) (lf 3178821) (lf 8117414157133615939724)) (node (lf 128655344124075) (lf 136903762026649) (lf 128655075131446) (lf 128655344124075))) (node (node (lf 10268844169) (lf 67624059232299) (lf 129207784521898) (lf 10268844169)) (node (lf 116558702747794) (lf 14027399367) (lf 136905574121688) (lf 116558702747794)) (node (lf 53330676293657) (lf 117661972979858) (lf 3219847) (lf 53330676293657)) (node (lf 96768768688270) (lf 123709890928797) (lf 123158187999296) (lf 96768768688270))) (node (node (lf 9887797121271134789642) (lf 68723570860061) (lf 15638077617) (lf 9887797121271134789642)) (node (lf 963853893275631750) (lf 128656686538890) (lf 563017031416119356) (lf 963853893275631750)) (node (lf 56628540203047) (lf 1761367) (lf 102264782405656) (lf 56628540203047)) (node (lf 1466419) (lf 53332488618016) (lf 126458199326806) (lf 1466419))) (node (node (lf 113811198697611) (lf 35738222010417) (lf 134156727763122) (lf 113811198697611)) (node (lf 102814874558603) (lf 495439944778039310) (lf 3285391) (lf 102814874558603)) (node (lf 1515697) (lf 66526963769431) (lf 123155772080156) (lf 1515697)) (node (lf 7852204085) (lf 57731273252903) (lf 128658296356966) (lf 7852204085)))) (node (node (node (lf 13355786375) (lf 12953526455) (lf 2040041) (lf 13355786375)) (node (lf 12013707411) (lf 118210990497927) (lf 7986896951) (lf 12013707411)) (node (lf 2214830105) (lf 14027448465) (lf 3162439) (lf 2214830105)) (node (lf 7315234859) (lf 136903761928345) (lf 113262180548666) (lf 7315234859))) (node (node (lf 1138699) (lf 549472143847800858) (lf 15906726093) (lf 1138699)) (node (lf 47832447000599) (lf 14564335817) (lf 1121530463204868280) (lf 47832447000599)) (node (lf 106113677893777) (lf 7852466261) (lf 102264245534736) (lf 106113677893777)) (node (lf 35737416622125) (lf 139103053717661) (lf 136352327729216) (lf 35737416622125))) (node (node (lf 112159850864778) (lf 68723839311917) (lf 15570960560) (lf 112159850864778)) (node (lf 3246879176145877778440) (lf 6241755149) (lf 139104664527037) (lf 3246879176145877778440)) (node (lf 15503581351) (lf 14564384979) (lf 1245208) (lf 15503581351)) (node (lf 102816619585683) (lf 15101304993) (lf 138552827412566) (lf 102816619585683))) (node (node (lf 927837190414786694) (lf 106115557105825) (lf 68727597867061) (lf 927837190414786694)) (node (lf 102264984453258) (lf 114912858267791) (lf 3293453) (lf 102264984453258)) (node (lf 1908921) (lf 66526963769429) (lf 136349911810076) (lf 1908921)) (node (lf 531455546046595094) (lf 4353927054535982366758) (lf 133056611369066) (lf 531455546046595094)))) (node (node (node (lf 11208417415) (lf 16711622839) (lf 4501501009324950700074) (lf 11208417415)) (node (lf 12013756563) (lf 963883583378350214) (lf 2039929) (lf 12013756563)) (node (lf 2214797329) (lf 15101206729) (lf 3260771) (lf 2214797329)) (node (lf 1433647) (lf 1810525) (lf 126456320278586) (lf 1433647))) (node (node (lf 10403045515) (lf 102816351084699) (lf 7449960551) (lf 10403045515)) (node (lf 100615582834835) (lf 8560262142083443769480) (lf 8255332459) (lf 100615582834835)) (node (lf 123708011454617) (lf 14295916693) (lf 1179664) (lf 123708011454617)) (node (lf 1450159) (lf 1135030266232471708) (lf 123159127523406) (lf 1450159))) (node (node (lf 5301739535) (lf 139101174472891) (lf 64329148424243) (lf 5301739535)) (node (lf 6789122479188201341064) (lf 14832771277) (lf 139104597278908) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 14430134471) (lf 133051108442136) (lf 100617059360903)) (node (lf 102266796662930) (lf 1859683) (lf 1982578) (lf 102266796662930))) (node (node (lf 114909770817679) (lf 106115489988768) (lf 136905641320661) (lf 114909770817679)) (node (lf 121506840682651) (lf 13893165199) (lf 3260709) (lf 121506840682651)) (node (lf 32438747504683) (lf 119311441764505) (lf 136351119769646) (lf 32438747504683)) (node (lf 101167352135846) (lf 127558852821190) (lf 138555109113976) (lf 101167352135846))))) (node (node (node (node (lf 1204359) (lf 35737953558581) (lf 1908841) (lf 1204359)) (node (lf 7674638256168252850312) (lf 1745097) (lf 138555110105300) (lf 7674638256168252850312)) (node (lf 6936696433977169445004) (lf 53331750412305) (lf 3277107) (lf 6936696433977169445004)) (node (lf 129204361715851) (lf 136903762043033) (lf 1490998) (lf 129204361715851))) (node (node (lf 1188989885655097350) (lf 16711622809) (lf 129758144512202) (lf 1188989885655097350)) (node (lf 86321931657363) (lf 7047094345) (lf 545000433883217976) (lf 86321931657363)) (node (lf 6510092321) (lf 1728595) (lf 3342709) (lf 6510092321)) (node (lf 495421800352890894) (lf 68725987057693) (lf 113262583201856) (lf 495421800352890894))) (node (node (lf 13624500363) (lf 1548349) (lf 7449731119) (lf 13624500363)) (node (lf 118209782145171) (lf 129206509461643) (lf 68727731888189) (lf 118209782145171)) (node (lf 1008911880453030032) (lf 14832803989) (lf 138548129792016) (lf 1008911880453030032)) (node (lf 1581233) (lf 15034138830) (lf 138552290541646) (lf 1581233))) (node (node (lf 96216999387271) (lf 138551150198940) (lf 133605898215603) (lf 96216999387271)) (node (lf 7969822190145161560200) (lf 1695823) (lf 8188248174) (lf 7969822190145161560200)) (node (lf 1515687) (lf 53332287348821) (lf 105563585773596) (lf 1515687)) (node (lf 3557187605) (lf 16242262243) (lf 133055940280416) (lf 3557187605)))) (node (node (node (lf 4764803079) (lf 66524816023605) (lf 1908967) (lf 4764803079)) (node (lf 5570453523) (lf 56630687948871) (lf 8121147447) (lf 5570453523)) (node (lf 8117414155484147122316) (lf 114912858316945) (lf 3227973) (lf 8117414155484147122316)) (node (lf 128654538793098) (lf 136904298930377) (lf 136351656640566) (lf 128654538793098))) (node (node (lf 110511187435657) (lf 270248416591036442) (lf 1941613) (lf 110511187435657)) (node (lf 1237015) (lf 14564270279) (lf 136905574121656) (lf 1237015)) (node (lf 88521223381137) (lf 6241820755) (lf 83572547584016) (lf 88521223381137)) (node (lf 96768768655502) (lf 139103322218701) (lf 126456722931776) (lf 96768768655502))) (node (node (lf 86321394720907) (lf 35738221977629) (lf 15839592656) (lf 86321394720907)) (node (lf 963870385950048390) (lf 6241755211) (lf 563017031415988284) (lf 963870385950048390)) (node (lf 1324114368627269638) (lf 531473140380483606) (lf 105563317338136) (lf 1324114368627269638)) (node (lf 63225878470707) (lf 53332220182560) (lf 128657222615126) (lf 63225878470707))) (node (node (lf 113811198697607) (lf 35738154893344) (lf 133605831098546) (lf 113811198697607)) (node (lf 85772310036618) (lf 14027448523) (lf 3350935) (lf 85772310036618)) (node (lf 1450121) (lf 53332287348761) (lf 126454307012636) (lf 1450121)) (node (lf 1499191) (lf 61029808136231) (lf 133056342933606) (lf 1499191)))) (node (node (node (lf 10134610055) (lf 106115288719513) (lf 1908937) (lf 10134610055)) (node (lf 10403111059) (lf 127008023109831) (lf 7986798679) (lf 10403111059)) (node (lf 2214830097) (lf 15101206733) (lf 3293511) (lf 2214830097)) (node (lf 4094042157) (lf 9150593986187843240136) (lf 117660227125306) (lf 4094042157))) (node (node (lf 10403029131) (lf 103916399648939) (lf 139104127639757) (lf 10403029131)) (node (lf 3691175955) (lf 15638077641) (lf 8389615731) (lf 3691175955)) (node (lf 123708011454621) (lf 14564368595) (lf 105562780467216) (lf 123708011454621)) (node (lf 35737416622097) (lf 139103053652125) (lf 138551351017536) (lf 35737416622097))) (node (node (lf 112160656195725) (lf 68723839311901) (lf 129757943038128) (lf 112160656195725)) (node (lf 119307280507029) (lf 14027432139) (lf 139104127525053) (lf 119307280507029)) (node (lf 12282290311) (lf 119311441748167) (lf 123155503644696) (lf 12282290311)) (node (lf 133603213631667) (lf 15101272273) (lf 1835104) (lf 133603213631667))) (node (node (lf 1187857) (lf 106115288670369) (lf 13724918087124272185396) (lf 1187857)) (node (lf 1286173) (lf 14027448463) (lf 3178773) (lf 1286173)) (node (lf 1908873) (lf 66526963769417) (lf 138548935098396) (lf 1908873)) (node (lf 531454995955236886) (lf 4353927053985891008550) (lf 136355146301546) (lf 531454995955236886)))) (node (node (node (lf 13355901063) (lf 136901614297241) (lf 130307900334283) (lf 13355901063)) (node (lf 14161240211) (lf 1035941177416278150) (lf 66528440164409) (lf 14161240211)) (node (lf 4362346521) (lf 123709085524113) (lf 3211625) (lf 4362346521)) (node (lf 61026184060971) (lf 68725987057749) (lf 128655343566906) (lf 61026184060971))) (node (node (lf 11476787339) (lf 103366643826858) (lf 7449960527) (lf 11476787339)) (node (lf 118207768879251) (lf 1663051) (lf 8255332411) (lf 118207768879251)) (node (lf 123708011454609) (lf 14832836821) (lf 123154966773776) (lf 123708011454609)) (node (lf 106114751783057) (lf 1135030266232406172) (lf 126457662455886) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 139100906021021) (lf 67627683438643) (lf 43433863553039)) (node (lf 7969714099905612644488) (lf 15906513101) (lf 139104060407996) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 14430134423) (lf 136349643374616) (lf 127005875364007)) (node (lf 133053122240658) (lf 194621209395299) (lf 2031736) (lf 133053122240658))) (node (node (lf 114909770817673) (lf 106115221553312) (lf 139104664576213) (lf 114909770817673)) (node (lf 86322065875085) (lf 936862535504150670) (lf 3309861) (lf 86322065875085)) (node (lf 32438747488267) (lf 123709622509769) (lf 102266795671606) (lf 32438747488267)) (node (lf 101167352135830) (lf 127558852821158) (lf 101167352135830) (lf 101167352135830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x68a2ffc2b50515 0x6dc139460180b6 0x181612482708c07 0xff2303c2b50735) (w 0xe14145460987c2 0x183609383ce8c17 0x80c307c16703fd 0x184e0ec800a8c23)) (q (w 0x17fa30ac20b03e1 0x6140d8461785ae 0x186e18083ce8c33 0x8fa30ec461084d) (w 0x9242b5461f83ae 0x7fa311c26f0c43 0x13042cc4625817a 0x122c24685cc8c4f))) (q (q (w 0x17c424b85d28c53 0x126c2c746298c52 0x123c2c2462b891a 0x162a316c62b0ba6) (w 0x17c2317c48b091e 0x18be317858f0932 0x14fa318c1810345 0x2a319c1270246)) (q (w 0xf842ec463583b6 0x18de244848b0bba 0x13e4282c52b0a09 0xa2a0e8c14903a2) (w 0x18e6156829f061a 0x18ee0d680410855 0x9ba31ec22d034d 0x10cc227463f8496)))) (q (q (q (w 0x190e0af83fe8c83 0x15e42c085af0816 0x191e1c384b28c8b 0x109a324c47b08d9) (w 0x70413f464b8866 0x193e20984ac8c9b 0x2a328c1c704fd 0x1664329c0eb01da)) (q (w 0xa0c27785128cab 0xeac14546578a02 0xdf43054659875e 0x3cc00480f08c17) (w 0x16a424d858081e3 0x196e0af820281e7 0x16242c2836d0b1d 0x16b410585e88cbb))) (q (q (w 0x14b427d465f8b12 0x133a284c1490a12 0x13b42834661896e 0xa0a276c4fd03a6) (w 0x12342d1450d8a1a 0x13bc28046638b2e 0xf40d844ef8292 0x199623d84b08a03)) (q (w 0x8fa333c16b0965 0x6aa334c2410086 0x614215466b830a 0x16d424485b28cdb) (w 0x16a424985b28cdf 0x19ce0e082788ce3 0x10a233ac47b08d5 0x11ec256467787c2))))) (q (q (q (q (w 0x19ee21c84528cf3 0x55433ec40f0805 0xd1c08280ac8cff 0x189e31385da820b) (w 0x15da340c15f0805 0x1682341c24b0492 0x169a2b9c5730492 0x84a342c579088e)) (q (w 0x140412142138a12 0x60c0d645018306 0x18e422a450980da 0x1a1e0b584548c73) (w 0x1742344c1b9035d 0x7fa345c4970922 0x1152346c0bd03aa 0x129a347c2b50572))) (q (q (w 0x2d40fa469188e6 0x1a5612b826e8d27 0x8ca34bc373094d 0xb7c21d4699839e) (w 0x176234dc45508a2 0x129a34ec587029a 0x5ec0d3469f86f2 0x1a8e0c782448d43)) (q (w 0xfda352c0b103e9 0x6dc0d143f78296 0x13ac27480028d4f 0x13a60e681f68007) (w 0x7d2275c20d0d3d 0x6cc138469f8412 0x1aae123826e8d53 0x52c0fa46ad8482)))) (q (q (q (w 0x1ac60d982728d5f 0x1ace104820b0abd 0x1ad60e3826704f1 0x15f62d181810af9) (w 0xa2a35bc20d094d 0x5340d343118622 0x10b235dc5d90d73 0x10b235ec043008a)) (q (w 0x9ca35fc03f0082 0x10cc21446c18416 0x1b16124826e8d87 0x1372363c3450775) (w 0x1362364c471048e 0xd0424146cb8866 0x1b3e0a681a48d9b 0x834368c0b103e5))) (q (q (w 0x1b560b281ac8da7 0x5e236bc21504f1 0x103422742bb8576 0x1b6e12382708db3) (w 0x7ca36ec471094d 0x11cc2e346df816a 0x1b8e20384a88dc3 0x5e2372c25d09b9)) (q (w 0x16d2373c2b30562 0x2bc0fb46e9841a 0x113c0b884528dd7 0xe3e1c7828a8ddb) (w 0x9ea377c42f0995 0xa2a378c27d02da 0x75c10146f3863a 0x1bde0eb82448deb)))))) (q (q (q (q (q (w 0x137a32bc6570291 0xd0426c46f9848e 0x1bf623d84d88df7 0xa2a37fc14d03ed) (w 0xa241df40318062 0xd1423443bd877a 0x10641c184ac877f 0x12b40ba84b08e03)) (q (w 0x13b627681488e07 0xd3a22dc1e908b6 0x123c275470589c2 0x1c1e0eb846e89d7) (w 0x100a384c48909cd 0x120a385c2b7055a 0xb8421d470d88ca 0x1c460e384508e1f))) (q (q (w 0x9ea389c40b08a9 0xe2c14547158262 0x101c22a438b8722 0x84413984a90366) (w 0xe3e1c4838e8723 0x113a379c3170de5 0xc1c1e7470f8e1e 0x2cc1b783508e2f)) (q (w 0x14bc08b85488e33 0x1b5636a81b08e37 0x139a38ec44709cd 0x75c235471f8916) (w 0x1c8e0b284548e43 0x1c961fe816b0809 0xd42393c1cb04fd 0xc1c1754729816a)))) (q (q (q (w 0x1cb612382428e57 0xf3a397c0bb06a1 0xdec38147318242 0xf241e3473388fa) (w 0x1cde0c486f68e6b 0x56439cc40f07fd 0xc1618283ce8e77 0x1c9a39ec28f06a1)) (q (w 0x814137473f8442 0x1d0e10d82008e83 0x96c38a474582ae 0x1d260ab86f48e8f) (w 0x139a289c5130505 0x98438a474b8976 0x1d3e23181fc8e9b 0x9fa3a8c3010799))) (q (q (w 0xdcc35b47538442 0x1d5e0e382788eab 0xa861e282a105fd 0xd423acc3650795) (w 0x10d4145475b8166 0x1d7e0b682008ebb 0x10441ff81670965 0x1d8e0ac83fe8ec3)) (q (w 0x143c14147658822 0xffc010829c8a1f 0x10123b4c3fd0ecf 0x102c256476b8532) (w 0xa0e28882828edb 0x9ba288c48708d1 0xc6c229476f8252 0x1dce20a844e8ee3))))) (q (q (q (q (w 0xd2a3bac0bb03e5 0x11c165434b8152 0x13623bbc429084e 0xf323bcc47f0756) (w 0x91c13c477b873a 0x1dfe11b818a8efb 0x113a3c0c4110ed1 0x84413747838816)) (q (w 0x1e1e10482728f0b 0x1e260ff801d03f9 0x1d123c5c0950159 0x126c39747458182) (w 0x1e3e1b787288f1b 0x5223c8c49b09cd 0x13ec0a444f989f2 0x13f627e814889f7))) (q (q (w 0x14520a4c4ff0291 0x14b427d44ff8a56 0x13c629484f089f7 0x1472287c5290a1d) (w 0x148c27e45158a46 0x13d628d84f489fb 0xa0a28bc51b0a2d 0xcec38642838a36)) (q (w 0x147624786148a37 0x18f2291c1250e2d 0x126c3c7452989c6 0x109c16b86ec8a57) (w 0xcb4050846a8a5b 0xb84229461588d2 0x1c36021818e8c7b 0x1c5e120804301dd)))) (q (q (q (w 0x9c23c7c0ef0481 0x10e437647938496 0xefe19c83be8f2b 0xcee235833b08dd) (w 0x113a3cbc43f09cd 0xe4084443b8876 0x1e6e25c84e68f33 0x12ca3cec47d0ed9)) (q (w 0x58c100479f82da 0x4a609482708f43 0x139a358c6b108a5 0x1c3411f47a3891e) (w 0x102c387470d8482 0x102c35484548e1f 0x1e9e12e84de8f4b 0x139a3bec2050ef9))) (q (q (w 0x113a3d4c0b30e0a 0x10bc22947ab881e 0xdcc059834e8f5b 0x1ec600c800a8f5f) (w 0x1372348c4890d21 0x85c32847b38d56 0x10c414185208f6b 0x13ec28f84088863)) (q (w 0x147e25e84e68813 0x9fa290c4bf09cd 0x12c23dbc4b302e2 0x120c26c47b988e2) (w 0xed41db828a8f77 0xd2a3dfc4df0f7b 0x1d0a1a5c47f0652 0xcfc37d474382b2))))))) (q (q (q (q (q (q (w 0x9f23e0c7bb0df7 0xadc22847c38396 0x9540a442b788a6 0x1f1e0e584548f8b) (w 0x109a3e4c3e10a21 0x7b423c47cb87c2 0xca423441ed8952 0x7b425147cd88fe)) (q (w 0x143c28c83a883db 0x143e093826e8753 0x1b9228cc78b01c5 0xac41ff47cf88e2) (w 0x187436547d1880a 0xb643bb461d8866 0xf1a3e9c3e10f96 0x77c12247d585ce))) (q (q (w 0xad415c86408faf 0x1f6e07682428fb3 0x128426747dd8312 0xa14206843a8943) (w 0x1eee21c87ba8877 0x2b23efc1d703f9 0x24607280e70122 0x139a364c6c904dd)) (q (w 0x10cc35847e1891a 0x1f9627785268fc7 0x80a3d2c7510f49 0xd9425847e783c2) (w 0x1fae21a84268fd3 0xa2a3f6c4130515 0x1da21bdc38306f6 0xa2a3f7c3fd055e)))) (q (q (q (w 0x17fa3f8c395071a 0x113a2ffc33f05ba 0x1e7c22847f3886a 0x1fde21b828a8feb) (w 0x8fc121809d03bd 0x1fee0ea82028ff3 0x10443fec21d0965 0x10cc20a87f48fff)) (q (w 0x200637986408feb 0x1fca401c35907f9 0x92c3d247f38de6 0x201610e84ae8f4b) (w 0x1e82403c47b0e05 0x75c12047a18182 0x202e0b684549013 0x1bec1cb480d8966))) (q (q (w 0x1faa1cbc4330fb2 0x50413f47eb8586 0x11ce2398660901f 0x8fa330c2870775) (w 0x78c0e8481184ba 0xa0c292847683a3 0x11de203840283c7 0x204e194847d08d1)) (q (w 0xa2a188c30d0621 0x1bee21987d90df6 0x100a3ecc40f0e21 0x1eea40ac1630532) (w 0x14940f647bb8512 0x104440241ed8506 0x20163ca828a8a4b 0x90240bc62909cd))))) (q (q (q (q (w 0x7340fe48198c6a 0x20760e384549037 0x135413c481f882a 0x20860e38223095e) (w 0x1362411c43709b1 0x88c25948258892 0x1364255844e904f 0x208438848298872)) (q (w 0x1bcc4054821882a 0x12b625684b30902 0x1212405c1b304f1 0x20b6257882b8682) (w 0x2a3dcc7b9099d 0xf8a417c01d0136 0x20c60c281af02c2 0x20ce2c6843f0b05))) (q (q (w 0x68a41ac1870855 0x8442c7483782f6 0x20ee0c282449073 0xf3a41ec3e10859) (w 0xdd432b483f86de 0x83c128826e9083 0xec41d6828a9087 0x19ee18d867a908b)) (q (w 0x113a423c1b50291 0x9ca20fc2ff083e 0xcdc23448498422 0x19c0d7484b8682) (w 0x213e0e181ac909b 0x1e4a428c1850485 0x51406e4853836e 0x215e0c881b090ab)))) (q (q (q (w 0xe3a42cc40f08a9 0x6ba3f9c3890fe6 0x5541ff485b8386 0x10a416d82ca90bb) (w 0x76c120485f885a 0x218e0aa81aa90c3 0x2196121809d047d 0x100a433c2e10dd9)) (q (w 0x60420e48698816 0x1abe3578404883b 0x2a435c2d70649 0x774237486d8132) (w 0x1f5e0c187d690df 0x14f2438c15f0401 0x1012439c1b7062a 0xb841dd4297852e))) (q (q (w 0xfd243ac4dd09b6 0x5d422a43f5829a 0x206e0a5881a90ef 0xffa43cc14d0bc5) (w 0x6dc138487b8816 0x1d76347875c90fb 0xb6e21482db0859 0x21fe030805b0a71)) (q (w 0xd3a43cc8790b11 0x14da440c0bb0936 0x1552441c5ad024a 0x3a42b448858242) (w 0x5b425748878b2a 0x161c24d85c89113 0x223603085a69117 0x6b40d5803d0f61)))))) (q (q (q (q (q (w 0x223e12188650f63 0x137c26d83450905 0x11ac19d84869123 0x225618383cc9127) (w 0xffa44bc3e10809 0x59c0d5489987c2 0xce4196489b82da 0x177c1bc8554913b)) (q (w 0x22863798454913f 0x80a451c43308a1 0xe9c2f048a582ba 0x1b842e148a78ad6) (w 0x22a602f82ec8dc3 0x10b2455c18510bd 0xae415d48ad830a 0x22be45385d68577))) (q (q (w 0x1a6a458c22304fd 0x27c23648b3830a 0x22cc0d548b590c2 0x22de0a9884c9167) (w 0xc7e18c831f0515 0x22e600b801d035d 0x8040fe88bb90da 0xb7432c83ba917b)) (q (w 0x9a45fc3450f7a 0x100a006c2ab001a 0xa24192402782ce 0x230e0ba84509183) (w 0x23160d7803f0321 0x231e0b681671136 0x10ea464c25d04f1 0x137a21dc2870de6)))) (q (q (q (w 0x115a45fc4db117e 0xd6c10048cb82da 0x233e0e388c8919b 0x23461c783171051) (w 0x1ce2469c3210515 0x5d410048d582aa 0xa74003832c91af 0x236e1ce84de91b3)) (q (w 0x12ca46ec04501e9 0xdcc2ab48df8432 0xdbc2f448e186da 0x154a470c8e10abe) (w 0x23842e985cb06f2 0xfe01f81aa91c3 0x8040fe809903c1 0x802472c15111c7))) (q (q (w 0x61c31d48e782a2 0xfe01f81ae8c77 0x1a6c25783410eb9 0x5ac0d7475d8966) (w 0x105434d48e982e2 0x23b60aa83e291d7 0x904121818310d9 0x23c631684e691df)) (q (w 0x23ce12680e90465 0x220a318c4410c61 0x4e439f46338c66 0x220e06488a48e7f) (w 0x10721a5c37d0695 0x126c3aa441d8982 0x22960b588d68eab 0x1d2357c48f0d5d))))) (q (q (q (q (w 0xd2a039c073000a 0x76c45a4075876a 0x1076220841c8697 0x1c223ebc0090fad) (w 0x12343d74709896e 0x4b60968784916b 0x22a614783071151 0x1d9e30483e10ecd)) (q (w 0x23d62e383070a8d 0x544462c8c50355 0x171c14785f291ef 0x23ee00b820091f3) (w 0x11ba47ec41508a9 0xa3434048ff813e 0x11c0c54901880e 0x241621484271207))) (q (q (w 0x19de33b89030f95 0x12ba36ec6dd09b5 0xf6422a47cb8816 0x25c077490382ea) (w 0x24260a8803e920f 0x2242485c0970481 0x71c36b490d8866 0x243e06281fe8daf)) (q (w 0x1152488c42108a1 0x75c44949138dc6 0x245e0ac83e2922b 0x24660eb87df1126) (w 0x3ba48dc1650fbd 0x13f4285491d800e 0x90c02280ee8a17 0x614447491f90ca)))) (q (q (q (w 0x248e0ac83e49243 0x75c3ef801d03fd 0xf8c14d8402924b 0x24a620584b2924f) (w 0x23ea495c4130965 0x75c24248fb8032 0x24be0de81aa925b 0x24ba498c0970489)) (q (w 0x23ec474492f82a2 0x1a461b9869091f7 0x802499c15f03f9 0x1d4422a493582b2) (w 0x24e61b683ca926f 0x24ee257882b0965 0x24f6110813d04fd 0x195a49fc20d0d25))) (q (q (w 0xb540cd82ab06ce 0x1ec138860d079a 0x86c473419b80f2 0x195e1e285ba8557) (w 0x239e0e381530355 0x114422a84390649 0x16fc0a685829283 0x111422085ec9287)) (q (w 0x251e074856a928b 0x105425784d50e21 0x11ec25749498eae 0x1a6625f86989297) (w 0x253625f84bd0b3d 0x154e05d80b10aa5 0x253e0e7849503e5 0x444085803700a9)))))))) (q (q (q (q (q (q (q (w 0x152c059858492a3 0x48429f45538aa6 0x6043004953823a 0xc5422a49558882) (w 0x256605d81f492af 0x6824adc1650361 0x47c13741a182f6 0x2a4afc20912bb)) (q (w 0x139a4b0c0bf0186 0x11c43f44963888a 0x17024b2c4cf0796 0x9f24b3c4470882) (w 0x11b20dfc13f037e 0x110c176496983ae 0x3c06a496b851e 0x25b61798454801f))) (q (q (w 0xa0a4b7c153035d 0xe7c2894971873e 0xddc18249738746 0x25c61d18970860b) (w 0x6b24bac0eb0015 0xc2c2184977830e 0x9bc25083ca8863 0x25e60aa887a8943)) (q (w 0x12ca161c2c30855 0xcec196497b882a 0x82c31f497d88de 0x6e4098875292ff) (w 0x23ce25d88f28ea7 0x1c24c0c40f1145 0xdd428949839172 0x1fa63f483ca930b)))) (q (q (q (w 0x23124c3c8ed1189 0x10f42e6498982d6 0x10543f884b29317 0x263e1138439131b) (w 0x264623d826309b9 0x231a4c9c47b09b9 0x9e2463c1751146 0x72c4ab49958442)) (q (w 0x266603081a6932f 0xa2a33bc4330ced 0x2840ee499b8872 0x267e2198452933b) (w 0x742469c31b11a5 0x23611a8231011a 0x21c40fe803f1175 0xbdc0d741d182be))) (q (q (w 0x231e0de88c69177 0x54445ec03f1179 0x12242e849a1837a 0x268e05e800a8ba3) (w 0x252c4c982b90f79 0x5d445149a58cca 0x1d8e0ba8762934f 0x11e236cc3210db1)) (q (w 0x26a625284a9066a 0x26ae206832108a9 0x1efa3bdc77b09bd 0x18a44b146d98db2) (w 0x26b620b828a8f7f 0x12c425984810fd9 0xf6c3ca838a8fdb 0x1d763ae84508f2b))))) (q (q (q (q (w 0x16444d7c20b04dd 0x10fc2e149b18b6e 0x12e42ed45c38bea 0x26d625b85dc9367) (w 0x17ee24684930bf5 0x16ac2c3820b12b1 0x6bc0a5862b0bbe 0x1dd40e686ac936f)) (q (w 0x1ab62d585870416 0x3ac1e3806f0015 0xd342ef86ad01da 0xdb42ef46ad8c56) (w 0x44c35689b69373 0x6dc36046ad828a 0x177c2c385ab136f 0x1ab608986ad0af6))) (q (q (w 0x6cc2c386c10b55 0x1ab608986ad0bbe 0xc0400588fb08a9 0x14263468509079e) (w 0x101c25184c904e1 0xf2c1e7830108aa 0x1234284857b036e 0x177c2d5834d078e)) (q (w 0x23ee0ae88bc8a13 0x1f6a284c5090bc1 0x210c3e247db8306 0x6cc2ef897104e2) (w 0x14241e583cf0616 0x26e4284c5ab0bc2 0xf2a3e2c1130d5a 0x1326253826f0992)))) (q (q (q (w 0x1322421c8af0795 0x151c08985330416 0x13261b6848d0a6e 0x1512299c7c50a79) (w 0x14cc10d86ad0992 0x14ce20789568993 0xf1a2a3c2690481 0xdb442146ad80d6)) (q (w 0x210e0a586a08f8b 0x177a4ddc1d70a8d 0x4bc3e2c1130f8a 0x1a52264c5d70992) (w 0x17ac2d6856d0cbe 0x1eb63d684cc937b 0xd4418082a303c6 0xe7c1d181b3079e))) (q (q (w 0x25c40a441e38176 0x12c423884cd0332 0x78c0ccc36506d6 0x9c44b28587040e) (w 0xfbc14841e3893a 0x14340fb84ff0022 0xba415187ad08ba 0xf3c44083510602)) (q (w 0x2ec0d9839f0746 0x9c42c382070332 0x143c0f1896509ce 0x66602d853c8023) (w 0x6cc1e7830111f9 0xd944bd41e384e2 0xf2a0f1c1e305d3 0x78c26382e985d2)))))) (q (q (q (q (q (w 0xf3c185897283c7 0x13bc1b2839f8796 0x954128853d12f6 0xb4c26540118022) (w 0xd9c4b98513079a 0x78c008436b86d6 0x13bc1b5839e8023 0x44c00841e38a7a)) (q (w 0x15ea008c4c9025e 0x89c008436b8882 0x461a6888b0992 0x180212cc50b04b1) (w 0x442f043a3836e 0x132e03686d48023 0x36c266c16b0401 0x142e10f84b1095e))) (q (q (w 0x75c285882b12f5 0x36c333450b843e 0x87c28581ff03fa 0x1e2a008c0110992) (w 0x142e25880e308fa 0xb92286c09d01dd 0xbc03f828b0dde 0x12c4285847108fa)) (q (w 0x15ea017c1130eb2 0x20f436a85d90dfe 0x12e42c385db0176 0x2592017c1cd005e) (w 0x138424d856304ae 0x1fc01781de80ff 0x11401b80cf115e 0x2742868005007a)))) (q (q (q (w 0x514089834d047a 0x8fa017c4c90022 0x1d64071404584d2 0x3bc04b8093005a) (w 0x15a203fc043115e 0x10543ae450b84ae 0xbc03f80448a1b 0x178400881450226)) (q (w 0x1fe34a8562805f 0xbe2648227005d 0x158e08988af05d1 0x1dd2333c4c90022) (w 0x1bbe0e686d58936 0x199c102854700fe 0x1fe01780110226 0x151a333c11305d1))) (q (q (w 0x151e2b182050dde 0x16422b1c1bb116d 0x44017807f0a8e 0x22bc1e6402f8992) (w 0x259412b856a80ff 0x151e089821f115e 0x177402181d70089 0x12dc10f868d01de)) (q (w 0x26ec2ee40458a8e 0x17842a384b7008a 0x462648011005e 0xbe03781bd12dd) (w 0x132a008c0110b55 0x442eb40458306 0x22bc11282e88023 0xffa112c1130262))))) (q (q (q (q (w 0x177a25bc7cb08c6 0x19741e544c99272 0x89409887c48997 0x14360e3850c844b) (w 0x17822a3c301103d 0x1bbe0eb865d936a 0x1bfe22384450b7d 0x1d6600587371231)) (q (w 0x462eb82250021 0x896008839d0ccd 0x18ac3ba820b0bbd 0x44c1a684cb0b56) (w 0x89400881cd073a 0x199e10581f2844b 0x3f412047ad8176 0x207e1de87c58206))) (q (q (w 0x89c112c011044a 0xd343ba84ca9057 0x814008839d0226 0x89441581cd0c56) (w 0x24b2112c011103e 0x87c3f444cb868a 0x894265839d0226 0x142429e44cb8022)) (q (w 0x26e409782250226 0xef411284cb0436 0x896008881f0022 0x4411281310779) (w 0x125c2c540118bae 0xc1c2dd42258936 0x72422a44cb879e 0x152a3bac315082a)))) (q (q (q (w 0x153a3f4c6b31072 0x154a359c6b30dd2 0x259c27346e9869a 0x6ec0a881ae903f) (w 0x3f44c981de9057 0xba2075c25f01d6 0x89c4bd40fd844e 0x27440381de85d3)) (q (w 0x10dc02a48398022 0x24053818f021e 0x20f64c984df03be 0x90c41e839d01f9) (w 0x3f6089825f025e 0x77c3c5809901c5 0x89c38186650902 0x3ac07e48b7805a))) (q (q (w 0x24b445b8144925b 0x161a45bc3650022 0xbfc146872f8e5e 0x247c03287f1061e) (w 0x3ac41c80ef028a 0x4411e8239013a 0xc3e23d86148473 0xb0a41cc433031d)) (q (w 0x10441f187f1086e 0xf1423d894b0c2a 0x1dd40a242c3871a 0x8e400880fd086f) (w 0x175c1e2888b116e 0x19a441c84de81fb 0x8e612f87c5047e 0x10da3e2c0ad01c5))))))) (q (q (q (q (q (q (w 0x3f600880fd0472 0x25ea11cc94509cd 0x3f41b288b7843e 0x13742558722925b) (w 0xf2c1e7839d0602 0x44c45b80db0402 0x24b42eb825f043e 0x176a07ec0fd0022)) (q (w 0x3f421b451f8a3e 0x10de22286ce81fb 0x1722367c2050c05 0x3f42e44723878a) (w 0x1eb42d540fd878a 0x3f431585df0b0e 0x10cc2ed47ad839a 0x12f42ed48b78882))) (q (q (w 0x2596219851e925b 0x17ec2bd85dd116e 0x25ce21985f692e3 0x26d612f89711121) (w 0x22dc2ec83150f55 0x17ec4b247ab888a 0x15ec3d581d70bba 0xc040e484528f57)) (q (w 0xb1c2154965879e 0xdb43d58964937f 0x51400881130bbe 0x443d681d7136a) (w 0x19a441c47ab81fa 0xc5435847ad847e 0x12a414684769073 0x52c0a685d906a2)))) (q (q (q (w 0x2ec1b6820b12b2 0x18ac2ef85870b56 0x25960e4899e88ef 0x3f423bc4770af5) (w 0x9043a28654936b 0x10a24e0c22b04be 0x1e241fc800b0312 0x20e4102868d03fa)) (q (w 0x17642ed83150c82 0xfe62228441116e 0x1a340fe891712f9 0x177410d89c3878a) (w 0x10cc2ed84e7097a 0x15ec008848d07f2 0x6244df49c58226 0x1a343c4800a937f))) (q (q (w 0x20e24e3c9bf0436 0x12f42ee89c3040a 0x271427389c70bb6 0x12344e0814507f2) (w 0x15ec08985df0b56 0x26d43d5801101fa 0xfe610d81fe81fb 0x1eae1fc80c11345)) (q (w 0x128207ec0fd0bad 0xc543f1483984ae 0xf1407e85c88fc7 0x20f641e824081fb) (w 0x268e20a81c908a1 0xd344dac0fd078d 0x270e21989669383 0xc1c0db86db0ef5))))) (q (q (q (q (w 0x14e236dc5bb0a7a 0x160c3bdc5c5136e 0x271e20b8454938b 0x2504143868f0f89) (w 0x27261a4878a8f8b 0xd8a4e5c03d01dd 0x105432349cd853e 0xf1c4e7c2270c8f)) (q (w 0x169a4e9c0fd13a3 0x14f23bdc5830ef6 0x161a4eac3cd060e 0x275e29e85df136e) (w 0x1a524ecc1130b56 0x17142b489db8416 0x27762e385830b4e 0x161c2ef89db0ad5))) (q (q (w 0x93c181884093b7 0xc141e683cb036a 0x15dc10582731362 0x16ac4ed85fd0b22) (w 0x4bc4de88af13ba 0x3f408989d313b2 0x20f412148418af6 0x3ac3d6483d84be)) (q (w 0x27541ce84df107a 0x26d40a2825f0cae 0x1dea075c8410226 0xea23d6c57b13aa) (w 0xf3c1678333054a 0x130c18382eb05da 0x1dec3d6853d088e 0x44c0a2887f01ee)))) (q (q (q (w 0x210407e80eb0af6 0x104c3cf82b681d7 0xe1c4c784df0f7a 0x3ac2e5814504be) (w 0x17a2152c8411382 0x162429f82a5136e 0x15ec08980eb0b5a 0xa96181898481d7)) (q (w 0x144a167c24f04dd 0xf2a199c3a50742 0x1b1a152c3cd054a 0x267c26f84db0636) (w 0x219407743a18866 0x13e2209c18f0486 0x104c01a8003059e 0x7340f980b70172))) (q (q (w 0x6cc0da83a10e1a 0x177c105848f04e6 0x16ac2c3857b0ad6 0x177c4d785868007) (w 0xc12385ab006b 0x3ac09789d10007 0x2e607e81131082 0xa92075c0c50999)) (q (w 0x93c12984ef060a 0xc1419942a584e2 0x9c4127825309de 0x187c42186f4859f) (w 0x104e0db853c8743 0x127c48786ef09cd 0x6dc1e78273040a 0x15ec223853d060e)))))) (q (q (q (q (q (w 0x127e2eb86570bbe 0x195a1d0c0c50741 0x56414f44cd93aa 0x120c1b182870042) (w 0x243c100851b0d9a 0xe7426e821b018a 0x111c43f83a1099a 0x175c2bd825f0cae)) (q (w 0x274c05c8113093e 0x16ac07e89b5028a 0x136e1238740893f 0x146e0eb83a1121e) (w 0x1b1e2b588390bc1 0x95c23946ef8cba 0x1bbc2f385eb0ada 0x22bc03085df0a36))) (q (q (w 0xfe228dc657088e 0x1bbe06283f983ae 0x8040b588a30a3d 0xa9424481b30436) (w 0xa96223856b0bba 0xa2c14f833d06c5 0x1154305832101c6 0x1d14100893502d6)) (q (w 0x6cc3dd802d0436 0xa941ce856b059e 0x175c152c0c50dde 0x802167c57b0bbe) (w 0xcf610d81c90d0e 0x44c28d82cf0cad 0x26d44e9857b01fa 0x16ac24f812f0172)))) (q (q (q (w 0x3f642985e08173 0x127e2cc82cf8a7a 0x44c24f451b8af6 0x66a24fc0b90af6) (w 0x1e0c3018301040e 0x66445b85d9036e 0x81e22285870a7a 0x8b40d1451f8af6)) (q (w 0x6dc273887d045b 0x222c2cc853d0332 0x6662e4857b0a3e 0x2e424f81130bae) (w 0x17843d285d8893f 0x147e2bd84450b32 0x222c343c74b0bc1 0x22bc2eb851f0b32))) (q (q (w 0x176418a87828a3f 0x267a3a5c445116e 0x189c13881b310e6 0x222c2b5824909ce) (w 0x147c2bd874b0b32 0x2e4089849f025e 0xa3c1fa449f878e 0x172423b85d687eb)) (q (w 0x116e047845a8a3f 0x127e2d5849f0a3d 0x144a28fc0b90b31 0x94c109451386ce) (w 0x84e1388273049e 0x1d2e222840b0bb1 0x11042ed87eb0fe1 0xe340ff848508c6))))) (q (q (q (q (w 0x1d2c25984af01b6 0x12ca06dc57b043e 0x1fc2242c21f0e96 0xf2c180839d1052) (w 0x36c24283650c1a 0x178206dc57b0226 0x15ea242c2710496 0x124c29044af859e)) (q (w 0x1dee21984de8a43 0x91c29089a50bb9 0x12bc209821f04e2 0x15ec089814501b6) (w 0x1dd428f849f0b92 0x238a06dc5d7078e 0x12be33b81590436 0x14864cf81710c81))) (q (q (w 0x12ec2f046778602 0x229c2ef86c70f3f 0x1e9608982cf025e 0x11142ec84af0bb5) (w 0x1e9424f84af8882 0x2e42bd80db0a3e 0x1eb631384e6893f 0xe7426f88298866)) (q (w 0x177c24682470992 0x15aa209c41304e2 0x20a422946058c0a 0x6cc2ef8873091a) (w 0x127c209812f0c0a 0x15ec089851f0f4a 0x175c06d80b90b92 0x8b611684e681b7)))) (q (q (q (w 0x211a24fc99f0b81 0x36c1e3451f8506 0x18160b2845081b7 0x238a06dc0db0b55) (w 0xadc43547a59246 0x20a6219842b133e 0xea241cc3c51389 0x13c4279483d86ea)) (q (w 0xf3416a804d001a 0x5f403d8079034a 0xc1c0d1852302fe 0x20e429e8447036e) (w 0x195a006c3c510fe 0x814100404d888e 0x694301807b8296 0xb5441e417d836e))) (q (q (w 0x1e418283cd0c1a 0x177c07e84c3060e 0x1ec1394079836e 0x5f429e407b834a) (w 0x273c00680c5009a 0x21fc08980d10b32 0x3dc05c857b078a 0x3f62eb80db028a)) (q (w 0x92413782050c8d 0xc0c025417d8ad6 0x8bc1e680f902fe 0x13bc0e684f50666) (w 0x814107890f108e 0x9c41378587036a 0xc1412480e9135e 0x12e2ef86570ad6))))))))) (q (q (q (q (q (q (q (q (w 0x15ec089859902fa 0x4bc03b80db0172 0x1ea05cc5d701fa 0x2e42d540db888e) (w 0x1f2c23881e28173 0x9cc12a8251040a 0x49c10385e110fa 0x6dc22285d909c6)) (q (w 0x1fc2074c57b0a7a 0x18341808783086a 0x3a410f84b306ca 0x17243a585d90bb6) (w 0x3a62bd8441088a 0x75c49286690015 0xc2c289839e81f3 0x66c27782590612))) (q (q (w 0x7ac09382710b92 0x68c30182710326 0x16c0db80f7024e 0x172405d858681fb) (w 0x14f411580fc82fb 0x49c13840fd8af6 0x5643ef417f836e 0x3a607480fc8327)) (q (w 0x142207ec12713ad 0x49c2ef836d0d9e 0x13244b888da834b 0x81434680f9024e) (w 0x49c0d2825f04e6 0x17242bd81b701fa 0xf2a074c0e90a7a 0xc2c199828306ce)))) (q (q (q (w 0x66c27781490612 0x3e643e824f04a6 0x16c0db81270ad6 0x1c8c29e80e90af6) (w 0x15a40db80f881fb 0x49c2dc887f0a72 0x3a6074857b01fa 0x49c13940f98eea)) (q (w 0xb440f4851e81fb 0x9cc25382a7065e 0x22041e5860d03e6 0x177c1b6820b0952) (w 0x161c2bd81270176 0x66e2e480f90c5a 0xf1a0d2c4770b91 0xb1c024419b8336))) (q (q (w 0x12f42ee41e38312 0x1a343ac41e98bb6 0x17620f5c21b0e8a 0x8ac10d86550f42) (w 0x1940f14207888a 0x17643d0800b009e 0x20a0f1c68d0bb6 0x78a107c315005a)) (q (w 0x110422282070436 0x81e0e4853283c7 0x3fc1e783010105 0x3fe07280dd06ca) (w 0x1974117c5fb09cd 0x30403480fe84ab 0x49c10d86530052 0x17240f5825481ff))))) (q (q (q (q (w 0xc5404141eb81fe 0x754005804f00ca 0x97c120802d0e8a 0x15ec0f180ff03d6) (w 0x19401b820e81ff 0x24720f1c68d01de 0x86c0f141eb800a 0x66c07c80ff0172)) (q (w 0x177a0f1c0b901d2 0x49c32e88a70d8e 0x956346800a841f 0x39406e83430f15) (w 0xa9e01480c10f12 0x11c1fd875105fd 0x25f439b824507c6 0x1a3445381d70fbe))) (q (q (w 0x49c153825500ca 0x3e407f821b041e 0x78c05c80e90336 0x25f439b8916808f) (w 0x26fa032c1d70fbe 0x110412a85db116e 0x8be0f4822e841f 0x17241178433137d)) (q (w 0xa9c107800b00ca 0x86c07f857b0d1a 0x2e407c81e3008e 0x11e1e3819b01d2) (w 0x19613684c5094d 0x146a023c7d5008d 0x1c07a40e9824e 0x1dd41e340f9800a)))) (q (q (q (w 0x1c0a074c04701d2 0x1dd40cc40ff868a 0x3a402383c7024e 0x66624084b081d3) (w 0x26320cdc2650219 0x118c47141e3843e 0x1c4c0b2876503fa 0x274312420f8f96)) (q (w 0xc3410782a0845f 0x237407c81e3050a 0x87c11780f5007a 0x66a107c0e9008e) (w 0xc3437682e105c6 0x11c05c820f03c6 0x1fb20cdc3c701d2 0x238a0f1c21f0fe2))) (q (q (w 0x83e259866502d6 0x238c0ac861b0541 0x3e410783650586 0x3d401e804311ba) (w 0x252a117c21f045e 0x7fc10081e102d6 0x2c028810901ae 0xedc10f820f0e8a)) (q (w 0x8040b480dc80a3 0x8bc02880a7017a 0x87c09381e3050a 0x11c05c819b078e) (w 0x5a4100405181d2 0x15940db82128173 0x14f206bc1270a6a 0x34406b862102fe)))))) (q (q (q (q (q (w 0x1dd40f7849d0af6 0x11c02880e9078e 0x35e343859880a3 0xcf206ec1270909) (w 0x117411840e9815e 0x128c1a7826d011a 0xdb427284e30952 0x67c4ab840701d2)) (q (w 0x177c06e81b3036a 0x15ec2cc82cf062a 0x15ea046c1ef024e 0x1440d2808d095e) (w 0x1a1a046c0470b92 0x3762cc85df091a 0x189a074c57d0bed 0x104c18a84e712ca))) (q (q (w 0x177c24681270af6 0x1442e4808d01ba 0x15ea023c3c7008e 0x11a026c047009a) (w 0x1d41454051939e 0x3761028934811b 0x3f2028c0510bbd 0xc0c1e640fd8416)) (q (w 0x211c1bb83750506 0x49c12884c700ca 0x1b62032c0fd091e 0x7a2084c9ab1336) (w 0x1b64084843300ea 0x79428e814d0bb2 0x178400180f704b2 0x8ac093824700ca)))) (q (q (q (w 0x6dc29e84e7036a 0x161c24780fd0366 0x14424e857b0cae 0x161c4d78047009a) (w 0x7a2001c051024e 0x1772032c65d121a 0x314273848907f2 0x11c02680510006)) (q (w 0x15ec1d0806481fb 0x3141fc865c80cb 0xa9421986da82ff 0x5fc377825f03d2) (w 0x12741e280fd00ca 0x14432b800300c2 0x49c2bd8047009a 0x161c22387a28007))) (q (q (w 0x1d4084404d8cae 0x342b581b30bb2 0x14a4124822d029a 0x138c09380d1048e) (w 0x195c030858709c2 0x12ec2f084bf0bba 0x49c2cc8587135e 0x362bd804d093a)) (q (w 0x136093806101b5 0x1d402681b30211 0x122c24485d90bba 0x15ac2f0853d0e3a) (w 0x91c124824b00f2 0x184062849d024e 0x3742ec404d8cae 0x31432b871d0916))))) (q (q (q (q (w 0x49c2cc804d04de 0xc028800d0af6 0x138c03d404d808e 0x12c18d808c80cb) (w 0x6dc4cf82b70a7a 0x18421980650366 0x12ec32b85dd0bc2 0x1343138599097e)) (q (w 0x14424e800d018a 0x15ec09380470006 0x206c0d340038bae 0x1e8c2f4400d8462) (w 0x17442e940478b12 0x75c386404b8bf6 0x14605c80e4809b 0x1782032c4350ee1))) (q (q (w 0x2a407340759366 0x173424c858480f3 0x124c2f7407b844a 0x11aa046c68b0b9a) (w 0x1dda05cc469133a 0x36e21980d18a5a 0x16aa028c21b00a1 0x13a411f40038006)) (q (w 0x39608d856681bb 0x17d2073c4390f05 0x3f64a685a10982 0x161a084c2210e29) (w 0x176c25e84e7092a 0x4220bfc57b12ce 0x5fc2ee419b84b6 0x67e41085de82ff)))) (q (q (q (w 0x233a0d2c2211191 0x259c3d641e18442 0xc410862f0af6 0x17b4454854283c7) (w 0x16744548534841f 0xd42107c20f0982 0x884328421386da 0x9d42078940843f)) (q (w 0x8b60e38994844b 0x2c05f832b06c5 0xb24201804902b6 0xa141c2829300ae) (w 0x4e4112818d081e 0x2084316821f0262 0x207c078822d0006 0x87c098813900e6))) (q (q (w 0x78c0bf857b0006 0x177c24785868093 0x46c092853080af 0x784313804882ff) (w 0x194400140498006 0x78620583e2831b 0x1bc20f1c1310d69 0x1e6c2e7421f84b6)) (q (w 0x1d427342258baa 0x1a6c207862f045b 0x259c00181c711d6 0x139a024c0490af6) (w 0x1464487422f8096 0x1a3c1178231818a 0x5ac0b48941050e 0x4e4410896711c6))))))) (q (q (q (q (q (q (w 0x85c3a6857b0f6a 0x5e2117c0490006 0x5643a1840f01b2 0x5ac0b487c481b3) (w 0x314487820103b2 0x259c117881702f3 0x3643a681391042 0xc10b857b0f6a)) (q (w 0x83c2cb422f8092 0x3f426081790b2a 0x176c4b380d9045e 0x1d342bd87b50272) (w 0x71c0018049042e 0x4e439340fd8006 0x4c407e826682f3 0x12410b827f04f2))) (q (q (w 0x3141e340fd8006 0xc0e380fc841f 0x360c0800c81fb 0x804062804b0449) (w 0x1a6c475891902d6 0x71c10b827f0022 0x85c2bd8967119e 0x3f607e80030092)) (q (w 0x34123880b0c61 0x14fc02f800d8982 0x172a02fc21702f2 0x9fc008869b01d6) (w 0x166c46781c7042e 0xc10b857b00be 0x12407e85bd0bca 0x1662024c57b12ce)))) (q (q (q (w 0x1aec2c3405f8f3e 0x20a4451817b081e 0x78c2bd81c710fe 0xc024818d0272) (w 0x3f621987d881d7 0xcd416981950861 0x134411a83cd0796 0x171c12683a7099e)) (q (w 0x221c29c85bf01fa 0x111c22285950ad2 0x12420d80eb09c6 0x63409c81310226) (w 0x8842eb80030af6 0x15c27340eb8006 0x96c098827c81fb 0xf1c45784cc82f3))) (q (q (w 0x9fc0bc81130e7e 0x71c11085d7034a 0x15b2075c0eb0006 0x12342e2418d822e) (w 0x4c44518266832b 0x8040b2816b04fe 0x85c02483c7018a 0x8020d2c00301d6)) (q (w 0x69413c8165041e 0x69600180eb042e 0x182c43582870461 0x8dc21682db08aa) (w 0x5ac0b483e504f2 0x8043a181d702ca 0x1d1c39f80c5121e 0x3ac0d283c7042e))))) (q (q (q (q (w 0x23c2024c0030092 0x208400140eb878a 0x41406780e2834b 0x62c36580050012) (w 0xc441f2842b08fe 0x267c482817705de 0x10cc1cb89811146 0x189c07540cf878a)) (q (w 0x8840e38279019e 0x233c0d280490006 0x9e2075c0030442 0x8840e388c9019e) (w 0x20842bd84410bb6 0x33e001804901d6 0x4c413380110b91 0x8840e3827f04f2))) (q (q (w 0x33c0018049078a 0x4c40088266819f 0x460e3827f04f2 0x3ae120866901dd) (w 0x189c082c61b133d 0x5fc2ef836d09ce 0x85c46488210e9a 0x78e22285d8834b)) (q (w 0x20841e28629034a 0x15ec13f80d90b92 0x85c02483c5038e 0x175c001873f019e) (w 0x5fc26485c881b3 0x85c0988650834b 0x83e10b850c8263 0x692008c2170021)))) (q (q (q (w 0x1cfc09888af041e 0x36400180cf078a 0x442e541318092 0x36409880cf078a) (w 0x153a001c0030092 0x1772008c1270242 0x1d82024c599097e 0x8644a440cf9006)) (q (w 0x4c613086d681b3 0x18420d2c1350f85 0x252c471420f83ae 0x1722112c1590822) (w 0x364117c5df091a 0x7b420386408463 0x12fc1e5832f074a 0x1ea415183010c4e))) (q (q (w 0x166438c83cf09ce 0x130c2aa85df0ad6 0x7b61e488e10b92 0x9e413d81c50281) (w 0x7b412e821504a3 0x4c411880d90792 0xf240ce8003078a 0x48408d854883db)) (q (w 0xc09881ed0237 0x17620f6c3c9033a 0x7b422288b70fb2 0x8c621986dc83db) (w 0x16aa12ac21504f5 0xde42e241ed83da 0xc128426d8aa2 0x9d610a83c9033a)))))) (q (q (q (q (q (w 0x238c1f1835f08d1 0x13540b5840f0402 0x71c2298455133e 0x9d412e83cf0602) (w 0xc44f8735042a 0x46c06c83c9033a 0x3661e4819d0006 0xc1c2a283790a5d)) (q (w 0x9d61e583cd04da 0x7b42d5813101b1 0x7b624685de81b3 0xf3a141c8af08e5) (w 0x105446f42a18a8e 0xa861508365054b 0xa9e0e2813504fd 0xb0e44f84cb0a79))) (q (q (w 0xa841e4819d0006 0x238a164c215054e 0x176c0ac840f0c12 0xa3422284410bb2) (w 0x17240f6875b09ce 0xc470805f0aaa 0xf1428683c9033a 0x85436b825b0592)) (q (w 0xb2644f83ca83db 0x22bc150819d0006 0x14ba0f6c1ed0792 0xa9c150c1250242) (w 0xc10a81ed0236 0x19420f6c3c9033a 0x6542dc42cf842a 0x172424b85d8832b)))) (q (q (q (w 0x4341a380aa85a7 0x1d3c2924107820e 0x16bc10e81590eca 0x19c424684970b6a) (w 0xb5620a87fc821b 0x36606c81ed0b55 0x1bd20f6c4331209 0x9ac06c42db802e)) (q (w 0xc0e16e83b884d7 0xc1e2ce848b0b45 0xc2606380c90015 0x15d20c0c1811331) (w 0xc2e2d185fd11e6 0x602186c1890859 0x103c34d41818296 0x245219ec1c70667))) (q (q (w 0x5c41ff434387c6 0xdbc2aa434782b2 0x176424585de86cf 0xdde0f786e886db) (w 0x242a067c411019d 0x126c4ac43798132 0xe5e2468696870b 0x24fa086c34d0219)) (q (w 0x48c43e439f891e 0xe9609186028743 0x8921d3c44307e9 0x122c2544225843a) (w 0xf2e410850c8793 0xe9a006c4410019 0xa1c46043a7892e 0x14ec246854487eb))))) (q (q (q (q (w 0x14f408e855487f3 0x47608e85308827 0x17a42f382830bd5 0x1c6c08a811c8507) (w 0x10c614785d8823b 0x2a239c1510cd5 0x262c2e7447783aa 0x178c22185bc890b)) (q (w 0x12be22185c6893b 0x5fe0bf818d0a7d 0x6362ec843d0bb5 0x74225dc1150ad9) (w 0x16fa25ec2150372 0x12bc2f944bf887e 0x13060318976895f 0x1fea262c60f0de9))) (q (q (w 0x11b2263c1d50c1e 0x49c07244cb8652 0x133609385aa81cb 0x133e2d7843d0b61) (w 0x1652268c1bd1211 0x38a274c59d0886 0x17b2157c2af0566 0xc415e42b3897e)) (q (w 0x110c2e04031882e 0x2542159c2b3087a 0x27447f44bf828e 0xbc617882ca89e3) (w 0xee2279c4330855 0x58c3b544f5877e 0x14360b681ae8a13 0x11ba265c47f0995)))) (q (q (q (w 0x14660ec85138656 0x146e22a816f0579 0x1dda28fc7e904e5 0x1acc2c045298866) (w 0x48c08c85308a5b 0x14ce1fa83028a63 0x14d602b87970bb5 0x14ee2e089550a71)) (q (w 0xa8615089530aad 0x15aa29fc11f0aad 0x4542a745478232 0x47c2a4457d8ace) (w 0xa1414383b88a93 0x169c21f85b08b0b 0x176c21f85ba8b2f 0x80c03386128b37))) (q (q (w 0x16e626685d68b43 0x1f4c1f082e109e9 0x143c10287b889eb 0x170616e863c8b7f) (w 0x92c25085bf0bbd 0xe742eb85ab099a 0x16fe1e0822b00be 0x172e2d384430b5d)) (q (w 0x16ec2e6c4430bb1 0x1c3c3ce83028b9f 0x70429d857a8607 0x219a29dc1b30396) (w 0x85433945d185ba 0x9ac2bd82cf0206 0xcf41594103877a 0x1c04c89cc8ba7)))))))) (q (q (q (q (q (q (q (w 0x179c08181dc8bcf 0xee419c834508da 0x12742bd81c10b82 0x16142e984f50dfe) (w 0x174e2e883b88207 0x17ae19e83e3077e 0x139c2f6c4990b0d 0x17c38f85de8bdf)) (q (w 0x40c2f584f50bb2 0x17d611583c10b7e 0x17642fa82a50bdd 0x16fc08185eb09ea) (w 0x17841e0822b00be 0xa962f381dc8207 0x15222dfc2230f6d 0x6e445845498232))) (q (q (w 0x17d6110864c8bd7 0x40c19f83d10ba5 0x17b62f685d88207 0x1eb224cc4990b21) (w 0x1b042c345918456 0x17f616485d68bf7 0x3942d681190ad9 0x16f421f85e481cb)) (q (w 0xc06282aa8adb 0x17960e182b68557 0x183e05380bf01bd 0x15c155c3c10555) (w 0x924096855509ce 0x177c11586270ad6 0x176c21f83c10bae 0x176c21f8590825b)))) (q (q (q (w 0x100c0c0857a8b23 0xa4c206843f0d02 0x164402b848b0bb2 0x16ac2ed812d0f7a) (w 0x4b608185bb0bbe 0xeea0c0c433056d 0x1f4c1f082e10f9a 0x9243548180856f)) (q (w 0x175c32c83b30ad6 0x184e09681030b56 0x1bb230dc2850cc1 0x40c1ce84330ea2) (w 0x1792309c12d0c26 0xf042eb45e58866 0x442f280028c43 0xedc1da828b0c42))) (q (q (w 0x184c1e0863301ca 0x40c4038103025a 0xd8c1fd88c4825b 0xefc26581dd0132) (w 0xf040e085c10776 0x15ec4b380fc8133 0x26611586270132 0xf8c43785e708dd)) (q (w 0xf0430d822b0132 0x170429a853a8133 0x189c04c83390776 0xf04081812d0456) (w 0xce415284ca8133 0x26415b85d10776 0xf0430d81030456 0x16ec02b85908133))))) (q (q (q (q (w 0x1ef40e3818083bb 0x40c04c81dd054b 0x12f41f14099825a 0x7042e083bb077e) (w 0x9ac2eb41dd8782 0xf040ee82b78af6 0x5ac45e82b683bb 0xfd40e588a3042a)) (q (w 0x174421986ed0776 0x4b41e0810303ba 0x4c404c41dd8132 0x201c081812d03ba) (w 0xdfc32c40998206 0x4b42e883ba825b 0x4c60818099067e 0x15542eb81210bf9))) (q (q (w 0xe7409883b70c16 0x4b60818099025a 0x4b41c187bd0261 0x15f204cc1030132) (w 0x142c2e341038a92 0x4c61e083bc825b 0x22342d786b90b01 0xec421d828a83bb)) (q (w 0x1c3c1cd437f875a 0x20621c1c585067e 0x6cc28f43b18fb6 0xef60b0884c876b) (w 0x12f638785ff0605 0x58e0b180c90de9 0x187c404804312e9 0xee416e83828a17)))) (q (q (q (w 0xc0e181833f070e 0x58c28582470941 0x10fc2cc85df01fa 0xdfc2eb84bd0bb6) (w 0xe742dd85e10b56 0xe0e03a81310132 0xe0e1c183c10b71 0xf8c1df83c10ba5)) (q (w 0x17041dc43838706 0x10da250c1c10782 0x114c0d981cb10fe 0xf041dc82dd05c2) (w 0x12842bd83430b0e 0xcf41f185d9077e 0xd0e1c180990b32 0x17ba181c37f0605))) (q (q (w 0x12842eb857b04d6 0xf8c2ec83bf0782 0x176c21f83430606 0x1d409883830b76) (w 0xa6c0b084048607 0x1f6c4ba83b08687 0xb8416c866c86ff 0x18c29984548707)) (q (w 0x6b40a9800b02d6 0x25a21d8c1bd0356 0x174c1dfc339068a 0x10ac0d981a0886f) (w 0x68616c82e10b82 0x12861dc837b01fd 0xec225ec3a50a79 0x1b442aa43b1830a)))))) (q (q (q (q (q (w 0x7340ed83b10006 0xee419c834508da 0xf0402b85870ba2 0x166418185ab0416) (w 0xec62ef85870132 0x9e42aa82050da1 0x11b40e681c702f2 0x17441dc8339068a)) (q (w 0xf0412d80570b0e 0x2642cc81310762 0x15ec0a681a08263 0x128422185990706) (w 0xc0c1e084f50bb2 0x4c42c380990b76 0x4c41e084368263 0x1662098c0990b32))) (q (q (w 0x49444a40998132 0x1ef41bd864e824b 0x103c49b4179876e 0x175c10582730366) (w 0xe7407285df0b56 0x20120d0c5870782 0x1f341dd82dd0c36 0xf0409881a107c6)) (q (w 0xb2c0e184c08343 0x10cc376866d07ea 0xec02080808607 0x10ac0a181770596) (w 0x72411b80031146 0xeec1fa84cb0606 0x10cc2e886ed117e 0x68404c81310c36)))) (q (q (q (w 0x103449341438782 0x97c1bf81610686 0x6dc4d5853c82c3 0xc3f482730366) (w 0x175a0b0c1610af6 0x6f422a8301079a 0xecc3de839d082e 0x1a920bbc1430262)) (q (w 0x18bc2ec8555029a 0x15ec00187e90b0e 0x1ef41d9816102ee 0x58609881430132) (w 0x5de12f856306fd 0xc093c1270a7d 0xecc0b0863302ee 0x58609881430132))) (q (q (w 0x6020bbc4330cd9 0x5dc0018127076a 0xedc0b087dd0596 0x26412f87bd0766) (w 0x49e2d581310286 0x50e12e87171021 0xbb20b0c2750bad 0x259c2dd817780c2)) (q (w 0x1f414681af0af6 0x59c3e384030602 0x9440a08277081e 0xf0412e86f104ba) (w 0x1f60988099024e 0x1f341dd82dd1009 0x186c098807d07c6 0x884339407d8782))))) (q (q (q (q (w 0xc128c25d0343 0x4c404c812700fa 0x4d40b0407d8782 0xf041ce86f10226) (w 0x264093825d00fa 0x26403e819b0262 0x22fc376407d824e 0x6e444741618866)) (q (w 0x58213ac25d030a 0x264093825d0c36 0xa9403e83c10262 0x1f6098812700fa) (w 0x252a07fc33f01fd 0x135c16e84151196 0x11ec07f88750776 0x5e4098807d0782))) (q (q (w 0x1f6098807d08f6 0x3fe40480430c3d 0xeec16e83bf1009 0xefc09883c10c36) (w 0x63a093c07d0132 0x142c30f80ff1106 0x2640eb812704be 0x83a093c07d0262)) (q (w 0xb6421581890612 0x1f41df83bb05c2 0x3243a441618782 0x58412f850b02f3) (w 0x1f409881270132 0x26637085c480fb 0x49e2e2843f0bed 0x4c62e3843f0bf1)))) (q (q (q (w 0x80c44180c70015 0x2c00b81b0818f 0x209a0b0c1d503f6 0x1054111882d082a) (w 0x266c37e42779042 0xc5c2248776854b 0x8d64a382348597 0x161a16cc16b0355)) (q (w 0xb762ec85c9074e 0x226a13bc45904ed 0xc5c07342e18842 0xc0e1e285e681cf) (w 0xdea19cc16d11c9 0xb54228875d0872 0x1db219fc415043a 0x1b241cb43438902))) (q (q (w 0xe2c1ed43458422 0xe4209dc13b0707 0xb5c178439d86e6 0xe9e4c083e485e3) (w 0x5440fe81610401 0x57430c43b1830a 0xee61938968876b 0xee20eac1d51261)) (q (w 0x3642d643b988e2 0x1054444845481b3 0xefe3f882e88777 0x12b21e6c1cf0da9) (w 0xf444684437882a 0xe4c1744437886e 0xa2418b88048943 0x26b440044ad850a))))))) (q (q (q (q (q (q (w 0x14ce1eb870289eb 0x12d229ac1bd0af5 0x1134188848102da 0x14b63f4852c889b) (w 0x253a29dc3af0f75 0x1bcc3c1453f8412 0x1d843fa83e68a93 0x15222bec4150cf2)) (q (w 0x209425a43438686 0x152620a880c896b 0x16b42c4895f0aad 0x164621988be8b0b) (w 0xb5e21382d70eed 0xff22e0c11f0f0d 0x18621fec769055a 0xfec156829d0036))) (q (q (w 0x71409f827e87f7 0xf44411838e8ba3 0x23427344b18962 0x179618a84528ba7) (w 0x6140e0889b04fd 0x17be0de88628bcf 0xa404345f9830a 0xc6c044402980ce)) (q (w 0x59425b408780a6 0x6c14e431b82da 0x12de11183ca853b 0x10022fec0030731) (w 0x5540d7845505ea 0x1b0a17ac1bd081e 0x5ac4b64613830a 0xeac20688a08c37)))) (q (q (q (w 0xab414e440d8cb2 0x55442c81af0802 0x12142734401881e 0x22442ff857c890b) (w 0x103c320843309be 0x12d2312c3e707ca 0x120624084dd09b6 0x227225ac1370de1)) (q (w 0xd2e372846d0696 0xeee38185ff0775 0xcb226dc8d308a9 0x115a318c46f09e2) (w 0x1a3c4cd445791a6 0x11b40b6833708a2 0x11ec20a894b0cf2 0xf7c28a8506866f))) (q (q (w 0x7d41f9808b03a6 0x129423a814d03e2 0x1c2c14e408b888a 0x7c6476867f035e) (w 0x16aa1efc59b09cd 0x14b413944758c46 0x188e08c86c48a2b 0x7ec0d8803d02c1)) (q (w 0x20bc1f1870682c3 0x60c0c287df02be 0x18f62a385aa8363 0x16b223ac59908ea) (w 0x11741a746418022 0x2c424786d5094e 0xdcc394448f86e6 0x193637d87f48c8f))))) (q (q (q (q (w 0xd12327c0b10d3d 0x180429e4651823e 0x77a330c4e30c03 0x59430c41df84d6) (w 0x228a30cc185035a 0x6042c8466582d6 0x6ec4904671933e 0x151c091825f0a7a)) (q (w 0x19ce02481e90cba 0x97413d82170ff1 0x197408986730b56 0x85e02481e9030a) (w 0x1240f481bd1241 0x218c1f288aa8ce7 0x6140dd806b00c6 0x19940d546878c32))) (q (q (w 0x7a432e81850d17 0x19cc12386a90092 0x197410b82510b56 0x6cc34542178092) (w 0x1240f481850cba 0x61444d83b084a3 0x91c428803d0ff2 0x1a1c29e812b04e2)) (q (w 0x1240f481850c32 0x4ae12882170aaa 0x12409582750b55 0x272a095c1e90cba) (w 0x5b44d3409d813a 0xbc210bc1e90cba 0xe9c36142518082 0x138411842758366)))) (q (q (q (w 0x195c24785c88463 0x138c10681a300c2 0x5ec095857b0bba 0x12410b88c90366) (w 0x4e433042f18cba 0x4ac2bd82f10aaa 0x9ec46481b302f6 0x1974024825d042e)) (q (w 0x4e632e819f0b0e 0x9ac2eb813f0c01 0x232413d81b30272 0x15ec271817b042e) (w 0x1974024825d0256 0x7a448f84f28273 0x12432e825d0272 0x97409b8254833f))) (q (q (w 0x77c2eb819f0ff2 0x219411f812b0af6 0x12432e825d0272 0xb5c2ff844c8273) (w 0x137c29086251122 0x67e32e81e90866 0x97c0efc54704e1 0x1240d9819f048e)) (q (w 0x67e09c85ab0cba 0x19740cf88a303d1 0x956270864e842f 0x138c0fb845f07e5) (w 0xa0fbc14d09c2 0x15540fb817d0782 0x16ac10b840704aa 0x4ac2bd814d0272)))))) (q (q (q (q (q (w 0x17620fbc5dd0b0e 0x7a432e81f71302 0xe542fe419f833e 0x4ac1c68393070e) (w 0x7de0f4865d0fea 0x91c12f827503bd 0x1e8400588910312 0x4e42d583e50d1a)) (q (w 0x67c02481f70436 0x12632e81e90866 0x77e29d83c30a51 0x1240ef812b0005) (w 0x1260fb81e90cba 0xf3a095c42305fd 0x7a432e836f0cee 0x16ac0248555023e))) (q (q (w 0xd142ef41df8272 0x1bcc1eb83d30902 0x47c0ef85d70a42 0x4e42d580490aaa) (w 0x227a0efc65d03d2 0x16ac30683650ffe 0xf042eb80490272 0x148416b83e50602)) (q (w 0x7a4219819f078a 0x77c2e440498cba 0x6f447d40498092 0x24aa09cc1f908ee) (w 0x105449d419f871e 0x7e421b81d703bf 0x155c08f864083ef 0x8e212ac011042f)))) (q (q (q (w 0x11dc064808d0092 0x1242e9427583ae 0x9ee23b80c903ae 0x11143f5864d0be5) (w 0x9d40eb83e504f6 0x7dc23b80c9078e 0x7dc26181de83ef 0x4e42bd81d703f2)) (q (w 0x11dc00f81fb10d2 0x7de24985dc8273 0x23213ac04909cd 0x75c13a82d506b6) (w 0xb5e0c1892e84f7 0xb5c2bd894504f5 0x75c1f3887b0272 0x1bec49441fb83f6))) (q (q (w 0x10cc21583e5058a 0x75c0fd81890d86 0x75c0ef81f90272 0xe240cc413983f2) (w 0xc1e280cc8333 0x16bc1d0854083f7 0x75c10e81de84f7 0xb1612e86d683bf)) (q (w 0xb140eb826b0505 0x24bc2bd825b048e 0xb140ef86d7046e 0x9ae1bc800a83bf) (w 0x77c0fe8151056d 0xf1403e41df842a 0x54410a88bc80fb 0x8641e542838372))))) (q (q (q (q (w 0xade14182b68433 0x564162c7410fbd 0x1a3c379839885af 0x1f2c49487130682) (w 0x15ac12685e085e3 0x127a119c9470466 0x4dc43f8267001a 0xb3c2e8857b07b2)) (q (w 0x165414182150dae 0x360e382b70786 0x16ea09bc1390401 0x340ef81398786) (w 0x8400f86f4801b 0x6600c82da803f 0x153a0efc26f0b55 0x93613785b5072e))) (q (q (w 0x228216dc3b90f5d 0x4dc0fe42ff935a 0x6dc22b8542826f 0x55c10e8136836f) (w 0xe260d881fe870f 0x1d412f876f0ae1 0x1f7c102821b0ab6 0x16c40f4824702b2)) (q (w 0xe561af897c871b 0xf8c3518009041e 0xe3611d838d03d2 0x11fc2b881b70251) (w 0x1d42ad825f09aa 0x1f7c10d816d02ea 0x25a438383e302b2 0x91c0f485b1071a)))) (q (q (q (w 0x97403a41298af6 0x1dbc2ad41298252 0x1c1a0dbc2050436 0x7541c6c3e3072a) (w 0x6dc3ef81ff02b2 0x97412f85b10ae2 0x91c0f4812900ea 0x7a40a887de8253)) (q (w 0x4a411d889b0252 0x16c44ae855a836f 0x6c410282150436 0x4a40db820f0dee) (w 0x1432094c1e9048e 0x54437a826b0032 0x4a430f80ff0712 0x4a6094870d03d2))) (q (q (w 0x75207fc0ff04d5 0xf8c005815f031e 0x6c60f4882f0e0e 0x241c6819303d1) (w 0x24943ef81ff0362 0x18f4137419383d2 0x1d412e81b18b56 0x6de1158655048e)) (q (w 0x87412682db0b69 0x814137854f0b52 0x8ee123825d0206 0x45413782150b6d) (w 0x138411d85770ac2 0x81409484b903d2 0x1d2094c2470326 0x324060812904be)))))))))) (q (q (q (q (w 0x7a430f86f7036e 0x25f2094c193040a 0x64c0c7816d1062 0x7a400c8007000a) (w 0x16aa064c1290192 0x97c2b585550ede 0x86c123820504ba 0x64c0f480c901fe)) (q (w 0x59c37a40c980ea 0x189c0f480c90326 0x159c08b85368193 0x6ec01441178a62) (w 0x155429e831f0e1a 0x47c091847f0caa 0x97c1d984dd0482 0x13342eb85ab0c7a))) (q (q (w 0x189c115811303d2 0x64e0e0818e8253 0x204413e82410086 0x189c089812904ba) (w 0x11ec234412980ea 0x8ee2238176836f 0x1ae20fdc3c303f5 0x284181424d888a)) (q (w 0x58611e81608143 0x1002018c2870061 0x103c18d426b837a 0x7762e581dc85b7) (w 0xc2181c1850359 0xc4c16540318642 0xc4e249872e8597 0x13841a7845b094d)))) (q (q (w 0xc86037896e8637 0xe7a1c4c4e10d6d 0x9741a5438d829a 0x1c40df83c68697) (w 0x1a24201801b05fa 0x2324386816702ea 0x90402183e30326 0x1d41a6881104ba)) (w 0x11fc12e82410c62 0x7a403a834d0696 0x1bf8c4e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15033811097),(6,12953509966),(7,26598987721399481596559367),(8,105563317608481),(12,1094477526070321287),(15,1094484123408851079),(19,127558852591801),(20,62870636662092568835793031),(23,13892968583),(24,972889683188564113),(26,1116992767508578336),(31,96768768655499),(34,113812004266123),(35,9150593966940214902880),(36,1982587),(37,136355683942519),(38,8966171565502290649262),(40,972878135564640406),(43,16644489335),(47,16912957563),(50,129206375022737),(57,113261375783055),(58,16913350779),(60,65289853400915678606860424),(61,126458199982199),(62,16309264599),(63,9298167905234562187296),(67,7563957791726800871560),(69,170161290427512094184490756983779429376047),(70,133056343752823),(72,65289816507427531120648328),(76,9298276038911934242894),(78,98416760938639),(80,8486475169636828995731),(92,1099011914909302966),(99,7932924208295196278922),(100,128655142830203),(103,136904701657303),(104,129758144512206),(107,138550948315246),(108,1008911881928704047),(109,139103993348302),(110,56826413369847950113816598),(114,123158188490785),(115,1139547610426384589),(116,9150639005139001606187),(117,846779546229506194),(120,12483526811),(121,963875885588340800),(124,12483518599),(126,136351656657006),(127,8965964399369407094918),(129,105563586494497),(130,9335110943972998709280),(131,56825417187140972361957516),(132,106115489833113),(134,864791741755744320),(139,105563586428961),(141,85772108308513),(142,85772108693537),(146,53332488609809),(147,1117021364273741935),(148,128654806835233),(149,71637525718743957326094478),(150,9298086840439994327101),(152,1135035762783256687),(155,1121499123901980838),(156,1843278),(157,8302025739450220486801),(161,9334921798841399476370),(164,27112407084),(176,6899906540717217112215),(177,8966158069546815512711),(187,495439944778039343),(188,1094492919501873287),(190,14362787863),(191,123155772473377),(192,139103993143472),(198,15705358447),(201,1053948427556446346),(202,1117010369157455950),(204,1139547610023633080),(205,106115422724249),(207,1121520015965233336),(208,106115489980569),(210,106115489833105),(216,105563585740856),(219,1139547611231699154),(223,1053948427623161943),(232,1040432681274704047),(234,842273747041968275),(238,69520835551190734189486122),(239,105557143257120),(240,136904903041251),(241,15435948079),(244,16242262139),(245,10470252679),(246,1139539913509126318),(248,579425762227426408184814108847),(251,16241320023),(253,932340790511943814),(259,15503843473),(263,133603213631638),(265,4464643543925894201366),(267,1008911879848591393),(268,16711688375),(271,106115422748829),(274,1139547610426065079),(278,138554169540718),(279,16644751479),(280,76473228907084296821080120),(281,1134992876192096306),(282,702628616106106922),(284,1053968764830138415),(285,43985767284783),(294,463901001343385614),(296,14027415695),(298,123158188458017),(300,4575067281746565627932),(309,1040455773099507887),(310,9150512885652569923662),(314,16241311854),(315,16711688307),(317,8486367044206531674159),(321,12953510063),(331,1040455773166624934),(334,963883583378350223),(336,123155504037921),(338,9335174031209676832968),(339,106115221397649),(341,14429905049),(343,7416487435122425118868),(345,128658297176175),(347,15033966775),(349,977391632407462054),(353,9150512885655724105760),(354,73449143448122285372178464),(356,1116976276981907488),(357,1058474020705149137),(359,12953510048),(361,15436791927),(362,16711876791),(363,73450766779624516171038752),(364,128104917229738),(365,1121529913381642417),(366,8486466144289189126191),(368,1067482319538299055),(372,16711876761),(376,9187518997881372934296),(378,127008761307311),(383,123709286875312),(385,1058448728581857422),(386,544988886527975456),(387,1117019163908300858),(388,118209782145162),(389,9298276008122253246514),(390,1058470170803527819),(391,9335174031210079502548),(392,14228791503),(393,819718360006320198),(397,2495035989338240550402272937738262),(399,123709286916241),(400,113811266068615),(409,138554170466480),(411,139104933011634),(412,1089973376687415471),(413,133605831123122),(414,138554170466497),(415,136903627563184),(417,9335174027362124439768),(418,76472675203001115532853273),(419,127008761110705),(435,83569393999959),(437,11677851755),(438,16644882551),(443,83568722632727),(444,103366643605651),(445,136903762043084),(447,8965964399368870273158),(449,8302025739450220544153),(450,47832514355238),(451,136901748514951),(452,4538444041465041969177),(453,123709622419609),(454,4464575984431777832985),(455,136904298930380),(456,62868607263499693699891225),(459,544999332425170969),(462,62868607263499143944077337),(463,544983387358937113),(464,35738154819601),(465,495431696293117969),(466,35737886384145),(468,4575211411229903487004),(474,8670811988390866698375),(477,16712106205),(478,1040428282691068039),(479,16711778457),(484,544992736429408312),(486,517961789863297079),(495,128656685875318),(506,1008923428546789520),(507,6161744005855072501830),(508,1117010364996706320),(509,4766938253770728806273945974562991),(510,8560329705974331482318),(516,472934040799182892),(518,1139537714419048624),(521,10201727009),(526,486447590205251631),(527,71032952214041143761485966),(536,126449676312647),(539,16980582625),(541,1135035764461805769),(569,1058448729051627695),(570,105565599793208),(578,8634112172066297790550),(588,1135007169977966695),(590,1035951073422860384),(592,16711950489),(598,16980385997),(599,1135033563760001135),(600,9335174031760439386296),(602,123708011675805),(603,2040001),(605,1008892084880678937),(606,79169199734831),(607,4543804506497560939118584090755216),(608,1058442681200550027),(610,1094477526070608022),(611,102816619348115),(612,1116946040076558368),(613,1139544310817661106),(614,12885696545),(615,1053968769527701568),(616,12282355851),(621,127557577343121),(628,1035941176476033082),(629,544999333096251417),(630,4206118886174890491922),(631,27447951404),(632,133605830647955),(633,139103993151658),(634,1139539913442230476),(636,26038665260),(637,26374209580),(638,26911080492),(639,3187015),(640,846779546028261515),(642,3186995),(644,1040455772629557383),(645,8965964399369407144070),(646,101716570980494),(647,53330676514872),(648,9298276039463033012434),(649,1094498968694833299),(650,74960485185570012727214112),(651,3318087),(652,1094498968694874259),(653,1044953874766045382),(654,544971292731129894),(655,9150404799259365212192),(656,16980467920),(657,53332220174353),(658,136905574113463),(661,436896997308817433),(662,1116998272919207993),(665,136905574064337),(666,1450030),(671,4243043903368260165654),(676,16711876816),(681,117659959230487),(689,11745239175),(694,1053965471932342368),(697,8929061886975671803965),(702,139104932913368),(706,8265006136216093720636),(712,1139539912368390332),(715,1053955575388168256),(717,15705161839),(720,601694173906050288695307788426),(732,15033958433),(735,136903694753952),(736,35737819283481),(737,1089999766509469807),(741,1035941176878686272),(742,15435948111),(743,15436726383),(754,129756265054353),(755,1058452027854938272),(757,136902151102624),(758,15436529783),(759,15503581354),(762,106114617442457),(764,129208119943343),(765,819721656997380128),(769,292764765259038737),(770,15839592615),(771,9150593986187708997784),(772,1094503917638443206),(773,119311441690777),(775,65289927079803932852248712),(776,12282380438),(777,1139539913509134511),(778,1099011914909532372),(779,119311240405195),(780,129205167054990),(781,113812809580711),(782,9335147005213866090698),(783,1094478076094898346),(784,1761376),(785,35738087784477),(787,15704998011),(788,136354878636151),(789,136351656632407),(790,136353804632183),(791,136354878374007),(793,123158188392481),(794,1094477525801844870),(795,129207850967159),(796,8560325194677115814022),(797,1062978716488294539),(798,12886179873),(799,562985691509096480),(801,1044962122311065775),(802,75263971064079190686351406),(803,4464643538427195088921),(804,1139547611231568050),(805,139103993348298),(808,9335043359741347110937),(809,102814874558598),(810,86322065752122),(811,1761358),(812,139103322218696),(813,1040432131183337622),(815,9150593972441799458873),(817,1117010367815278650),(818,139103992938663),(819,4464643526331560509462),(820,103366643826827),(821,1058448728581857446),(822,1062978718233223343),(823,1117025761380720704),(824,139103993036976),(826,1139547611231699122),(828,1139547611231748312),(829,139101979672721),(830,15503769766),(831,15503769775),(832,1044962120432017583),(833,1134992872366907451),(834,927847088032440384),(839,14564270256),(840,4612231017210057261081),(841,4353823445353052291097),(842,562985691307573277),(844,517946946456313882),(845,138554170474672),(846,126456051392551),(848,770176012574310414),(850,531455546046595097),(851,4058576456033222402062),(853,103908211359776),(854,1008923976020402319),(855,69823804902845401987997718),(856,1062963865631260704),(857,1116998270905163831),(858,1135013221453201564),(862,129207784136843),(863,129207784038539),(869,139104597401820),(870,136355885498585),(872,531455546046693401),(873,545000429789265945),(874,47832514355250),(879,4353823445353052389401),(881,1049405241550372920),(882,1139544860908855483),(883,905332938857906342),(885,680108418610380838),(886,1933520),(888,12953551008),(889,15101231313),(890,1094477526070509718),(891,1094477526070542490),(892,139104060407869),(893,139103993274572),(894,1139547611231781084),(895,126457662529583),(896,136905573982409),(897,16712106200),(898,553991138517336086),(899,1094498968359362743),(900,68727597850734),(902,1053945679448522926),(904,15839592641),(908,531478088182710297),(910,67078128787503),(912,1099011914909311159),(913,1695830),(914,15503999174),(917,4058720588815631785998),(918,102815746965565),(920,53332220182553),(921,136905506873557),(923,8966176068551893532811),(924,15503999142),(925,15503999159),(926,4353895520541424082966),(927,12953264273),(937,106114617417881),(938,544999332425162777),(939,12953551032),(941,531473140380385305),(942,1135044010865787056),(943,100617193570454),(944,136904701657304),(945,127008761127095),(946,136904701657271),(947,73450914556265487358607560),(948,8560329705974331457736),(953,16712040656),(956,1139544312227045589),(957,139103993299132),(958,106114683740217),(959,851278747542053002),(960,9187519004480456212680),(962,544971293066526745),(964,101167352135815),(966,48384350666807),(967,6936818042712114741386),(968,67077591982135),(969,562985691509030944),(970,9335065932173430489241),(972,66497229585940075653529739),(978,1089995916877168823),(979,1139540462862344379),(981,100617260572810),(982,128655343665262),(984,792729753094414482),(985,9335151500556753109024),(991,9150621006130165112879),(992,9335169527061367455961),(996,76171477315286115515269330),(997,136905574113464),(998,1139544311555875029),(999,1139531664957333621),(1000,127008761258150),(1003,8929066404873044705419),(1007,1094477526137757862),(1008,67078330368087),(1009,76473228992664780610666528),(1010,25032032300),(1011,8929061901822569136274),(1012,1116992773347090489),(1013,129207784562893),(1015,8560329705974532849870),(1017,1121525515402617049),(1019,1139541013624946888),(1022,136904768684215),(1024,1139539913912099028),(1026,139102449696968),(1027,139104933011672),(1028,1094478076094898330),(1031,67706967170390784600113296),(1032,1139516821147631786),(1033,1121529913046393045),(1034,1044962121035997319),(1038,15570960577),(1040,16980582593),(1045,100617059180686),(1049,1053955574717079606),(1050,1062978718233125003),(1051,770176012641493006),(1053,1058448728716075162),(1055,436896997979717657),(1058,123709890822301),(1060,544971292261220377),(1061,133605831155925),(1063,96218677125262),(1066,4543735175809403536546901261418632),(1067,8633913992245169733770),(1068,15503851696),(1069,96218408689806),(1070,127558852821167),(1071,1058470171071824010),(1072,1094478076094660755),(1073,127005405601962),(1078,98416425255046),(1079,8966135548799832473746),(1080,1040432681274695830),(1082,9335151502765642449052),(1083,13960159408),(1084,8486511180284925698087),(1086,292766964282294289),(1087,113259361722383),(1088,48384350765111),(1090,10201341985),(1093,14362787959),(1095,846779546095444138),(1097,1135043461848514738),(1099,1094503917571063974),(1100,1094503917638443174),(1101,12416573610),(1103,136349643186265),(1104,127558450053296),(1105,139103993397424),(1106,15637864598),(1109,8670987641421523443850),(1110,1058470170803527855),(1111,138553498763357),(1112,136902151110816),(1113,9298203951079313760422),(1114,66526292623385),(1116,96768768532615),(1117,941366133386502310),(1118,828762948562706598),(1121,15839207600),(1122,1053944579198673062),(1123,139100704678063),(1124,1139516821147680944),(1126,977399328988913830),(1129,14228791441),(1130,15503999151),(1131,128105386918038),(1132,7896161342680993431751),(1134,111612913737874),(1136,1117015867252736089),(1138,1089973376754573487),(1139,106114617524359),(1140,15637799054),(1141,138555177124016),(1143,6936818041062713122950),(1145,68723436568605),(1146,9298086833846011830353),(1147,1053944579668443311),(1148,9298194954321929101383),(1150,16711811248),(1152,1040432130981437511),(1153,123707474706593),(1155,85772310077578),(1160,1058473471016042667),(1161,7674638234725963726904),(1162,9298276039463032807607),(1164,76171477315285562806436023),(1165,1094477526137757873),(1168,1058449279075877039),(1170,1094477526137757831),(1172,136904701575352),(1174,15704481907),(1175,12282355882),(1177,1040432681274720431),(1180,544988887400505376),(1181,1135044011537268920),(1182,123708011577497),(1185,8486430115490425069607),(1186,128658296397871),(1187,10469466139),(1189,1139547611231748280),(1191,517946396499173398),(1192,66498447197151379519078544),(1197,97318524502158),(1199,35738154885145),(1200,118207768879242),(1201,67078128984111),(1203,128656685785135),(1204,1099011913835569335),(1205,463918595744325646),(1209,1139547061072363626),(1212,136904701657263),(1213,16711876792),(1214,1094498968627724434),(1215,4612230989720387510304),(1216,139103993389232),(1217,62266173752280305842118794),(1219,1053967119858139311),(1220,1053970418393022639),(1224,76473745663669671273382044),(1225,1139547611231649980),(1227,127557241938065),(1231,139103993200816),(1232,12349530287),(1233,16712040593),(1236,921064870393374531302248087604),(1237,127007083331729),(1239,544971293066715168),(1244,136345952133207),(1245,76171292618135405923106970),(1249,1139541011677962287),(1251,13960290480),(1252,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088249,get4 s2088249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a433a81e10cf1 0xd2e1b285df00ea 0xc9c06488810b1d 0x154c38243958696) (w 0xf8c208894b044e 0xc9c1a583950cea 0xd3403a80c903d2 0x1d432485de8697)) (q (w 0x8a1a5c1e90696 0x794204434d80e6 0x1294253826f0552 0x6d613986d5036a) (w 0xd4a1cac3ed0521 0x74c0008395011e 0x145c29385051352 0x94c0a484ef09f2))) (q (q (w 0xe1436a826f03ca 0x9620a4c20b0176 0x9bc13981e5032e 0x130c09481978daa) (w 0x82c313822b00ea 0x161c1a581bf0b56 0x6d40a741e58192 0x40478353051e)) (q (w 0x140c1b4847903a6 0x13ec18d85270a0e 0x93c12984ef09fa 0x13840d886d503ea) (w 0x116410580f70176 0x1d4261812903d2 0x3242c386270456 0x65c1a581bf0b56)))) (q (q (q (w 0x8ac03a84c30252 0x6fc2d5820b0c4e 0x606485870696 0x94c0a483710635) (w 0x79407b81b10daa 0x16ac10580bb0002 0x189c115834b0b0e 0x116406484e1037e)) (q (w 0x1d4261812903d2 0xfa414084088003 0x11ac29383e308f2 0x12a4253847109de) (w 0x1d4261845909c2 0x9bc127825303d2 0x94c20441498252 0x129413782a9049e))) (q (q (w 0x11c41f183e9029f 0x4a4270846d08de 0x11e20cbc14903d2 0x94c0a783350fca) (w 0x13841f4826f049e 0x130c09481e908b2 0x1e3a0a4c14900ea 0x52c0a6857b007e)) (q (w 0x6cc276851d029f 0x9cc123824f04a6 0x3dc094845904de 0xcac313822b0b0e) (w 0x17240a485d9032e 0x6d60f480c90002 0x6bc0c181530015 0x2dc0da41bf835a))))) (q (q (q (q (w 0x53a05bc0c90b0e 0x9bc13982470366 0x5242ec80b703ea 0x189c2c381970656) (w 0x42e4812909c2 0x2de07b81e90192 0x526064820b0b0d 0x439140b7816e)) (q (w 0x1c0df8626829f 0xdd416083a8832f 0x494291872b060a 0x19c1e0853d0bae) (w 0x176c271819700b2 0x53c2dd82730366 0x172405b80750986 0x1c340a481290002))) (q (q (w 0x2dc313856b04be 0x1954120405980ea 0x8ac2b5825f00b2 0x16603a80b70c4e) (w 0xf042aa84eb0bad 0x11c40c988c90442 0x1724005832b08da 0x3242c381e90002)) (q (w 0x204412e82410086 0x1642d580750c4e 0x1f43e784ea8087 0x7a42aa83c10bae) (w 0x4240a140b78c4e 0x17240218007016e 0x97406485870002 0x189c03a80590b56)))) (q (q (q (w 0x91c12e81de8087 0x21d202cc2050c4e 0xe0402c8993076e 0x104433c894b06f6) (w 0x177c33a847b07c6 0x1d426581290086 0x60f480010b92 0x10e20880271295)) (q (w 0xf0402cc22f09cd 0x1a842bd40b7856e 0x3340a5815103aa 0x8543c481ff03fa) (w 0x17c29e81d700ba 0x4f400680b70092 0x2de15b83c1027e 0x2dc22382830af5))) (q (q (w 0xf6429040b7801a 0x1722066c0b7056e 0x2072084c2ed0862 0x12341b984a3080e) (w 0x270c2bd41258aaa 0x1b94313828309ce 0x1234092847109b2 0xf6409e800d05ce)) (q (w 0x33405b82b707aa 0x3615b83c10b92 0x2de06481d70c4d 0x36167800d0bbd) (w 0x17ca064c9470b31 0x742066c56f11e6 0x86400641258366 0x46c25d8556801b)))))) (q (q (q (q (q (w 0x22ac35f86188253 0x5260af8404827f 0x15ec2e683e111a9 0xd54381414f888e) (w 0x65e17084508327 0x10e431a84cb0515 0xa4c14d88c5007e 0x19fc0aa84510666)) (q (w 0xacc0dac40f037a 0xf14223857b029e 0x6fe0ba8278829f 0x16ea068c43501a1) (w 0x195a0a7c3c5029e 0xa3442c830102ee 0x103c44c860902ca 0x5de0a788d50af6))) (q (q (w 0x139c24580cd060d 0x2374066c10f0616 0xf14216885f0076 0xe406641d380be) (w 0x17c0e9818b0d7a 0x6c1b140cd833a 0x6bc45e800b03f2 0x15ec0de815109a2)) (q (w 0x340eb8265019a 0x204c3e6814f00fa 0xca42348349039a 0xa1c19d81770142) (w 0x7cc2c340cd9096 0x1554058858683a7 0x7340f2c1d303ab 0x7920fcc52d0c5e)))) (q (q (q (w 0x7e40e38279040a 0x4fc001862f039a 0x7fe065836283f3 0x8dc42f8005053e) (w 0x21bc09f800303f2 0xf140bb80a1019a 0xcec42582870782 0x38a066c3291026)) (q (w 0x5400d80210a1a 0x223a00ac0c306c6 0x860c1850102ca 0x53c03a836d09cd) (w 0x5de3e680cd1026 0x3d407880370221 0x153410885a2806f 0x4410f811a81e3))) (q (q (w 0x59419940f58226 0x1f3406681770e72 0x14441ae8724819b 0x18141ff411b819a) (w 0xa4c1458439081e 0x46e08d80cd0e4a 0x46a0bbc25f06fd 0x5c443140cf819e)) (q (w 0xb34172411b90ba 0x856119859883f3 0x86608988b10021 0x44c10c88b1042d) (w 0x1624030824c842f 0x2b210cc5bd0bc6 0x121a10fc9c90a26 0x1464390800b070e))))) (q (q (q (q (w 0x1dfc4a8807e8467 0xc04011835f08de 0x59c0088073028e 0x12cc10c8031057a) (w 0xa2c1bd802b052a 0x1f400380ab096e 0x15ec1e08003019e 0x217c0c5823302f6)) (q (w 0xf140688415019a 0xcac0ed846e8023 0xc407a82c28047 0x144414a83550432) (w 0x8c00580110516 0x217c0c5817b0466 0xf1406880cf019a 0x462bd83c10006))) (q (q (w 0xae2cc86830469 0xc413284bf03ba 0x121c1aa835d096e 0x33c03e80b910de) (w 0xf14068828b0af6 0xc06680090156 0x62402f817b0782 0x17c01540738022)) (q (w 0x3d61bd87fc8057 0x364132810f0055 0x62401c8073001a 0x1af42bd807d02f6) (w 0xf0400180090156 0x852015c0cd0022 0x43c07a8893039a 0x3439b826500be)))) (q (q (q (w 0x2405586bd00fa 0xa2c20b83c10006 0xec1e280d1019a 0xe6008802b085a) (w 0x21fc0a782eb0cad 0xc428d8301078a 0x105c2bd835506ba 0xf1406880cd0516)) (q (w 0xae015842d057e 0x12cc1b1816d0c71 0x32c015851106f6 0x2414584170072) (w 0xf040018011000a 0xf1406880cf019a 0x3e4083807e8023 0x1c402a8147000e))) (q (q (w 0x234c2eb8187035e 0x99444d81670602 0x12dc25988fd042e 0x121c20b868f077e) (w 0x3341e080b90516 0x344008813f037a 0xb0c2eb402b878a 0x2c10d80670542)) (q (w 0x14641e0833f117a 0xac0a881af09a2 0x461e28011037a 0x87416a81651199) (w 0x5943af402b91d6 0xe4452869a8073 0x334015851106be 0xf3c2eb402b8022))))))) (q (q (q (q (q (q (w 0x1c00480708077 0x2ac04a851280cf 0x1fe0a784e680e7 0x33c0a785ed0459) (w 0x17ca008c02b0022 0x19a015c4e70932 0x6f40d682d909b6 0x33c1b687ac812b)) (q (w 0x234c4e340ab829e 0x1c0415240d18516 0x33403e80ab08f6 0x227c1e740ab8022) (w 0x4406d80aa81f3 0x64c0db40ab878a 0x153a083c01108f6 0x143c087c5810da2))) (q (q (w 0x161428785aa828f 0x5120c9c3c10a5a 0x226c07180e1005a 0x8dc05681930006) (w 0x1374372824704be 0x1f41e0846b0e42 0x2ac0118011019a 0x1ec2056c35f020e)) (q (w 0x914077803d12b6 0x4fc000807e807b 0xf1405583c10006 0x153a070c0ad08ca) (w 0x16142c085b509d6 0x3bc120824704de 0x394296803d0306 0x161428781dc81cb)))) (q (q (q (w 0x139a0c9c52d048e 0x5ec21481dd8002 0x15ec07584d50326 0x53c1e0814301ca) (w 0x2ac01183c50022 0x33c083862f08e2 0xa2c01884be81cb 0x97c26f80318872)) (q (w 0x5940b7834c8287 0x228c0ee41938372 0x4d40c9827902ea 0x19a400581430de2) (w 0x38403980e504be 0x53c03e83c10c5e 0xf1400880cf019a 0xd7c08380ab0046))) (q (q (w 0x1314056846506ba 0x2ac1af80ad08ca 0x234c1568324815b 0x38622884550872) (w 0x8dc114889b0005 0x382072c4df0f4e 0x441e280cd0782 0x11bc0e681d2826b)) (q (w 0x41c05587070c5e 0xd8c0578205019e 0x2b40b68175026a 0x5bc0a28090826b) (w 0xfc12f825d0376 0x2a0a1c0030a02 0x5120c9c0ab0046 0x9740d6809100c6))))) (q (q (q (q (w 0x840b2816904be 0x30c0c981830286 0x4406683c10006 0x1612010c1350156) (w 0x7341e08247028e 0x90c01889068187 0x30c26f80db031e 0xf0446481af0a5a)) (q (w 0x11bc1e2801100fa 0x4d406781070c5e 0x14066807306c2 0x840658017003a) (w 0x2ac01180ad0e0e 0x112c15e8804802f 0x1f400884df019a 0x84065801306c2))) (q (q (w 0x5c405580230e0e 0x30a009c0ad002e 0x4c00bc25d0a5a 0x1c1c317846f0022) (w 0x33c08380ab015a 0x105c07040138042 0x137c21c81bd0516 0x18bc29681e4803b)) (q (w 0x4400b87570043 0x1c1c317846f039a 0x4d406781070156 0x1f400e4017815a) (w 0xd8c1e080170006 0xf1400880ad0026 0x5414f401d819a 0x7412f821f055e)))) (q (q (q (w 0x4c1b180170006 0xf040568469026a 0xf1400880cf019a 0x18c42a40138156) (w 0x560d581ad02d2 0x5e0b781bb10a9 0x6ac00a81530325 0x87c12e835b002e)) (q (w 0x39411b80cd04be 0x11bc383846909aa 0x2ac083801306aa 0x561e0807d0022) (w 0xe6c30382b9089d 0x5400140178782 0x3341e084d5002e 0xd5423481070022))) (q (q (w 0x10e430540158026 0x4c03e801109be 0x6f43474011802a 0x3341e080110736) (w 0xe6a008c013020e 0x33400880030d1e 0x5600983c1020e 0xc00a81c70041)) (q (w 0x11bc38381cd0022 0x33c1e0801306aa 0x121a008c1070156 0x17b438e40138682) (w 0x5e1e08128802b 0x16242d685c10aad 0x1544125895e803b 0x542c185950b4e)))))) (q (q (q (q (q (w 0x5602f802b00be 0x15ec31380570e39 0x20ac18485a08043 0x1b9c14f402382a2) (w 0xd8c15d839a8057 0xf041e282290056 0x175c26683ce8057 0x182c08082e50602)) (q (w 0x29c30780a306ca 0xf04015802d025e 0xae26f81bb0ac6 0x161c2d5895f0aa9) (w 0x118c23f802b017e 0x1bf426c824704c6 0x614210842509be 0x8c1f0807d0356))) (q (q (w 0x442b1800b0656 0x6ec33281bb0982 0x115421082d88057 0x17c03f403188a6) (w 0x25c41d80d680c7 0xcac0a780a106c6 0xa1c14f802b0016 0x1ccc31783c50ac6)) (q (w 0x441f0806501a2 0x8e0dd84c10046 0xd941be82550075 0x34401883010046) (w 0x6ec00883c100ca 0x1ccc38087f68047 0xae03e847b0dfa 0x544239816d0fbd)))) (q (q (q (w 0x22f421088c28077 0x1960de8151125e 0x18741b18365079d 0x18cc03e807f00be) (w 0x6c2eb81850782 0x6bc21280711172 0xf041e281ab007e 0xd8a039c3e10c5e)) (q (w 0x1fe0e684670dd6 0x161c03f883b00c5 0x25419287b1056a 0x114431c8421086a) (w 0x52c0b581531146 0xc41fa862f00e6 0x441f081bd00ca 0x8e1e08023078a))) (q (q (w 0x105401581970eb9 0x8a031c1bd0022 0x6f401880630602 0x21e435240238022) (w 0x1b2a031c5890aae 0x1f7c0fe826508c6 0x194a039c16b02ea 0x99421086f702f2)) (q (w 0x1cc451845104d2 0x175a039c01100fa 0x8c001825501f2 0x20dc21540958782) (w 0xdec21a844f0c2e 0x5b40e484b310fe 0x10540a783c50366 0x234c25e40a18e66))))) (q (q (q (q (w 0x2843ae8455040a 0x1054011857b0b56 0xae04a802b0e66 0x10543b9843501e9) (w 0x23d412580f0812b 0x246c2eb827304e2 0xc0d9816d0392 0x139c31b85de8143)) (q (w 0x284039861f00be 0x9540a783c50842 0xf0406c85210006 0xc0404a80230af6) (w 0x8fa039c0110056 0x9540e981cd0d56 0x22c2db40958782 0x2542ec85810b6a))) (q (q (w 0x754317852d0456 0x11642038415002a 0xf8420d814f078a 0xf0401180030af6) (w 0x1cc00884210a42 0x5601583010dda 0x18bc29682c300c5 0xdec259408b84aa)) (q (w 0x11540b681c90116 0x1bb421a8073002a 0xf841e2802b0602 0x8c001857b0022) (w 0x1ecc19940158782 0x23dc2bd820501b2 0x80c37a820108c6 0xf8c0ac807d0072)))) (q (q (q (w 0xaac12a8011002a 0xd8433e40238782 0x541f181590046 0xf3c2de40238022) (w 0xe600080fc8057 0x1c32039c1cd0e19 0xb0c00e408b88c6 0x72420183591252)) (q (w 0xccc0d9816d02ca 0xf0412a840f078a 0x5b44a5851e803b 0x7412a840f0366) (w 0x6d401183c10006 0x25600a801107c6 0xe423381db03fd 0x10c201868f02b6))) (q (q (w 0xfd421c80e10516 0xf1404a845508a2 0xf04001801d081e 0xf8c0da814f0046) (w 0x51a01cc011002a 0x1374123858500ae 0x132c23f852d039a 0x26ac33d828b0e66)) (q (w 0x742d580390392 0x6d4001802300fa 0xf0400a801107c6 0xa9416d868e8073) (w 0x8439983370afa 0x8c0da803900fa 0x7400a801107c6 0x6d41e080030046)))))))) (q (q (q (q (q (q (q (w 0x7600a801107c6 0x234c399826d0055 0x14e40e484550602 0x169c2a88209074a) (w 0x95400e85bd0b06 0x103c0da80030af6 0xf1400a83e30046 0x1cc200ac0110782)) (q (w 0x762de855104da 0x8e372825d0115 0x8c00680210039 0x6d442c80030602) (w 0xf041e283e30666 0x4425b81c700fa 0x9842c8401d802a 0x860e385210302))) (q (q (w 0x53c1e08885008d 0x8e00a800d096e 0x3e4153830110ed 0x8c0e385d70586) (w 0x12dc1e2825b00be 0xb22011c3c1002a 0x12dc0118017115e 0xf042eb83c1002a)) (q (w 0x15ec07c8062802f 0x115421083010356 0x8140b381750e22 0x5c13e82790226) (w 0xf8431781c70782 0x3400884b7003a 0x234c4074017802a 0x228c010847f02ea)))) (q (q (q (w 0xf0400b85210d96 0x7400a81c700fa 0x128c1e785e8802f 0x1c400d836306ca) (w 0x118420388e912c2 0x1b2c451863b08e2 0x18bc03e83c50866 0x1d4c39f817f096e)) (q (w 0xf0400180310602 0x4400e83e1001a 0x8600a81c7002e 0x10d4305807f0b0d) (w 0x19b401e814b0c72 0x19c16c81ab11ce 0x1ad430c818504a2 0x1d4c01883f50042))) (q (q (w 0x5c001873f0442 0x12dc00e83e10c5e 0x441e083c5038e 0x261a008c015001a) (w 0x95c2d240158372 0x42a00bc6830aca 0x110c2f8401d806e 0x4402440218b8a)) (q (w 0xae01980908047 0xeea00bc01704dd 0xce02f804908f6 0x189a01bc1bd11f9) (w 0xcc02f86fd0866 0xe62ef80338092 0xf612f89250a15 0xc6402983c303f1))))) (q (q (q (q (w 0x4ec1d682fe8087 0x11e0168323010e 0xaca02bc1bd03a1 0xf0c1d783ab09ea) (w 0xe2c015865880c7 0xebc1d583b30442 0x9cc102802a80cf 0xae2d5863d0366)) (q (w 0x134c27386150091 0x114c03182d307c6 0xf04015840d0302 0xf441ea83d30756) (w 0x3aa015c6590766 0x27411f407d86f2 0xf54033407f8486 0x135c376402b8056))) (q (q (w 0x19e1e983d50de2 0xf9a043c52112cd 0x55432c87d109ea 0xf0c03180870af6) (w 0x18e1e983af0756 0x21e1e081f70b91 0x18e043806304e9 0x21e0d187e101d1)) (q (w 0x7242bd887f12ce 0xf0c17f81b3037a 0xf042e483af0756 0x26c37a408b8c4e) (w 0x2464b48159065a 0x1c340e68515021d 0xbfc26b81b3037a 0x244296862d0dda)))) (q (q (q (w 0xebc1d5861507c6 0xac033810307a6 0x201c04583c10766 0x1bb2015c3d100c6) (w 0x14841e9802b09a6 0x7dc13a402b87a6 0x19e10885de80c7 0xac03389910bb9)) (q (w 0x15d431185a280cf 0x13744c98471072e 0x19c13782470ae6 0x40c1e085c90056) (w 0x9c4092858680cf 0x814104857b0bb2 0x11d438e84430492 0x139c2dd856b0b32))) (q (q (w 0x19c22c84930092 0x40c1e085c90786 0x22e08680f280cf 0x19e2aa80670b55) (w 0x10cc1f3826b0565 0xf0c4e1857b0782 0x124273802b09be 0x2461e085c903ee)) (q (w 0x25615983e501b5 0x24204ec3931251 0xc7c09d409184c6 0x6f40f884548143) (w 0xacc2bd840f10ba 0x6f417f40a392ce 0x6cc43f8086814f 0x29c2bd82ff0142)))))) (q (q (q (q (q (w 0x10e423f86270146 0x137c26e89930866 0x172401583c304c6 0x19e04880670782) (w 0x1482043c3230275 0x24621987790de6 0x29e26a86f30dd9 0x9e2055c43905fd)) (q (w 0x71c033827d1206 0x29e23f80a700ce 0x8ec13f828d004d 0x2164207830107b2) (w 0xf8400a857b038e 0xf8a00ac00d0172 0x3405c80150122 0x216200ac067014e))) (q (q (w 0x542dd4027838e 0x1df434c40158786 0x17740068587129e 0x342a980150192) (w 0x1664033893d0782 0xf7a00ac067038e 0x17240fb80490786 0x19406d40678782)) (q (w 0xf0c2dd84470af6 0x12d2033c0670b0e 0x19c27340a784c2 0xf042e481f70092) (w 0xe4328855480cf 0xf042e4802b0b56 0x8ba056c015014e 0x12c41f140bf9326)))) (q (q (q (w 0x6644a586150822 0x9bc102822f08f6 0x22c08f80bf048e 0x5405380ad09ce) (w 0xf0401585c900ce 0x1564112855e8117 0x125c246808b0a96 0x2b41e085c909ce)) (q (w 0xf0c04880a28117 0x19c04580ad8782 0x22e24d87ac80cf 0x2fe219877909e9) (w 0x19c05680910115 0x1572045c3c10b92 0x1be44af40c3929e 0xf342d985c30866))) (q (q (w 0x9d4061802b0786 0x126c1bb808b0d66 0x29c03383c10b92 0x231c2bd40c3802a) (w 0x172424d82751386 0x32e015877a8193 0x3362aa82090b55 0xaca067c49b04e9)) (q (w 0x32c1f380cf0f02 0x19c1e085c90786 0x67a065c0c30116 0x137c06480cb050a) (w 0x19c1e0802b0786 0xd0a065c0c30116 0x33c04a80e7071e 0x17241e180cb09aa))))) (q (q (q (q (w 0x30c04580670782 0x3243e580948197 0x30c01580cb09b2 0xf0c1e080670116) (w 0x126c045804909ce 0x19e1e085c900ce 0x1672045c03309cd 0x15fc0458497044a)) (q (w 0x19c1e085c90f22 0x1bec1a1408b8066 0x10fc2cf80e70866 0x19c2ca808b09d2) (w 0xd142d1408b8786 0xac2c9811f0116 0xf04033854d0b92 0x37a033c015014e))) (q (q (w 0x2404b8055005a 0x2a400e810b0222 0x7624186cd0512 0x137c21c86f30705) (w 0x19c09984dd08fe 0x137400e80150056 0xac00a80670266 0x59414e8402803b)) (q (w 0x20c04483e302e2 0xa2416f82e30c2a 0xf0c26a8087050a 0x54099802b0782) (w 0xb9202ac067005a 0x14c02180830082 0x1543bc80a1063e 0xb400a81330056)))) (q (q (q (w 0x1e52016c09100ce 0x5403381330056 0x123420e89728083 0x10bc2e484e70cc6) (w 0xff41ee81f10af6 0x112c180805d0212 0x10e29e86270892 0x189c021819509cd)) (q (w 0x1bcc18b8779017e 0xf0c056802d0082 0x14f200ec01d0782 0x18a016c5ab0246) (w 0x1061e085c9003a 0x1f040b6816f00f1 0x103c21989811002 0xf0c02080950146))) (q (q (w 0x19c099802b0782 0x19a00ac01d002a 0x4da00ac0150942 0x10cc051401d82b2) (w 0x15ea020c3c30782 0xc8c0de853910fa 0x28c37681191302 0x91c12f85a70ad2)) (q (w 0x25402084df0f4e 0x5401583c10786 0x28c0de89808083 0x15ec1e083c3012a) (w 0x9d2020c041088e 0x1041e084370096 0x40c04381168083 0x14e05184e68087))))))) (q (q (q (q (q (q (w 0xf0402080bf0786 0x19e4d785de80ab 0x18a201ac0b70069 0x15203cc62d0e76) (w 0x2fc0218247006a 0x1e412e825f0082 0xf0421b802b002a 0x15600a825d0b56)) (q (w 0xd402982d70c59 0x10c02a83e30b56 0x10dc1e083c3017e 0xac12f82470082) (w 0xd6256801504ba 0x5643ef81750805 0xac01a877a8087 0x10e40e382fe80a7))) (q (q (w 0xd426e847f09be 0x184202ac02b0082 0x199a03cc1d700fa 0x18b42ef858702fa) (w 0xd42d5823f039a 0xf0400a843700aa 0x11fc05584de80fb 0x104015803509ba)) (q (w 0x14f2041c1c90057 0xaa043c87f0d4e 0x20c043857b037a 0x28c2d5807d02f6) (w 0xf0402a80530786 0x142c0b688b88057 0x18440268079007a 0xd4029802b03ae)))) (q (q (q (w 0x13da00ac0150082 0x94052829109fe 0x34c06a833103ce 0x3c1b988b5011e) (w 0xdcc24d80b10da2 0x165c273400f841a 0xae31a883a804b 0x36201ac15d10b5)) (q (w 0x6ba01ec00d0786 0x5740378041837a 0xf42bd404d8016 0x1bc1da404d809a) (w 0x1bc286892480a7 0x95c2b7405582ba 0x3431940798be6 0x20e05b804880fb))) (q (q (w 0xa64284804307cd 0x10c31482388087 0x10e1c380830af6 0x20c043c18d09cd) (w 0x1541f340898c52 0xe1c02180890a12 0x15620788148087 0x244430f82470589)) (q (w 0x1c0eb897d02ae 0x1f4021892502da 0x14003804d0786 0x1244b185d8809b) (w 0x5d4026407d8c52 0x1541c3807d124a 0x10e02180530af6 0xc5400f8069083d))))) (q (q (q (q (w 0x75c4be83e302ea 0x7e0218007124a 0x81c00f807d0af5 0x10c03480350086) (w 0x1940c5401f870e 0x10cc213842b006b 0x14008801f00be 0xbbc29040058092)) (q (w 0x4400f805f000a 0x83a002c0830092 0x75c383897d0136 0x10e04b84c6803f) (w 0x15543c289a30bbd 0x95401e83a30a7a 0x91c0bd84210af6 0x202437b883b017a))) (q (q (w 0x138c0068043041e 0x7c0eb80010786 0xec0fd403d8022 0x75c000803d041e) (w 0x184201dc049000a 0x124002800b03b2 0x8443f184bc807b 0x17c2bd80030aaa)) (q (w 0x13ca021c0390786 0x175c2668043030e 0x16ac02f82c70786 0xec006803d0106) (w 0x1361638834807b 0x21b404d806508dd 0x10c219804d0016 0x17c2d5803d000a)))) (q (q (q (w 0x175c26680830092 0x16006803b0786 0x21c201dc28d0a55 0x442ee403d818a) (w 0x1360e083028087 0x692029c25f0c3d 0x262422a405584b6 0x17bc207891080cb)) (q (w 0x100a034c1bd04d6 0x74203ec17102ca 0x57c44c817102ea 0x1d8a044c5f90672) (w 0x7440d5803f006a 0x15e40af85f90112 0x6a44624035801a 0x342bc803502be))) (q (q (w 0xfa40f786448113 0x22e006803507ce 0x16a41e182130b59 0x16d43378025052e) (w 0x1f9c057808b004b 0x57c04488570012 0xf9c0a4828d03d2 0x2260068579006a)) (q (w 0x235c47783471171 0x57c0448237047a 0x15e401a83e70c86 0x7a40124089801a) (w 0xa34044865b015e 0x57c01a83e70292 0x96045800d0af2 0x9401a83e70235)))))) (q (q (q (q (q (w 0xd42012c00d0af2 0x12341b984a91202 0x8142a7821d0b6a 0x24cc2d480af017a) (w 0x2c0ec80110cb6 0x342bc806f00da 0x1344038406d804a 0x15e40ba86810036)) (q (w 0x15e402b800d00da 0x15e40af8041001a 0x70c2bc401b801a 0x16d202bc01b001a) (w 0x31c2d4821d0fc2 0x2c2cb81d90002 0x6bc01f83bd00d6 0x9400d805703a2))) (q (q (w 0x342bc815f006a 0xd600685aa8037 0x177202bc1c10d35 0x1ec273406d912e) (w 0x22600a83c680e3 0x5d40b388bb08a9 0x2240e0825d04f2 0x22e00a80030113)) (q (w 0x11140d3817b01b9 0x974378408f829a 0x25600685528123 0x172404bc38d0af5) (w 0x6fc4cb409b8112 0x1502050c25d0396 0x208405085450136 0x250c1cf85c48137)))) (q (q (q (w 0x1724410857b0136 0x23a04dc089001a 0x3c3ad40a580b6 0x50407b80a50be2) (w 0x18b412e809b00ee 0x2384048857b0226 0x342e480151042 0x7ca007c0950112)) (q (w 0x834118807380e6 0x111c12e85f109ce 0x18b4007873d0af6 0x172400a882111c2) (w 0x3e04a8089001a 0x16c2a880a10a5d 0x3c2ac808f00c2 0x20842bd862d04ba))) (q (q (w 0x3e04a8089001a 0x3c02dc00d0b0d 0xf3c1808026801f 0x8144c08072804f) (w 0x22412e81c704f2 0x3c02d800d0c5a 0x9c2ab40739042 0x17244708073016a)) (q (w 0x44c02d800f1042 0xdcc2ef400f802a 0x16e1a88555004f 0x22c12e800f0de1) (w 0x252c0f081b6801f 0x1de44985dc80e7 0x1772044c1c71279 0x11ac2ee408b8172))))) (q (q (q (q (w 0x25619d85dc8123 0xf0c2cd80150459 0x6cc04e82f08137 0x95c34a8271040a) (w 0x16ac169822f0bc2 0x18f400880150136 0xfdc3ef409d8ad6 0x28410281de8143)) (q (w 0x110c31e801f07ba 0x16ec00885c9051e 0x82c0d840a58786 0x29406b40a78b0e) (w 0x110c00a85ab014e 0x17642ef83c30b76 0x29e2b585ab04ae 0x1764052844301ad))) (q (q (w 0x16ac2b582570b76 0x4fa052c0150786 0xb741f8857b07ba 0x17c10284b3080e) (w 0x1e3427381b106ca 0x1ec04e80150786 0x17242ec828f0b0e 0x29c2d582570022)) (q (w 0x2ae2b5801100f6 0x162c4af84a10ab1 0x29c055844300f2 0x4403d80150b56) (w 0x154203cc0150bc2 0x160c053895f0942 0x1ec03c812d0b8e 0xf0c00a85ab0022)))) (q (q (q (w 0x3fc12381de80f3 0xf740508205041e 0x18f44dd801f03d6 0xf0c47c85f3095e) (w 0x5403c80a50baa 0x29425780d70022 0xb4c03c80150786 0x1c742dd40798022)) (q (w 0x59442c40a180be 0x44207889907fa 0x27403c83e10786 0xc3c425880680f3) (w 0x155204ec01100ea 0x1cc11382050dbe 0x274233858700ea 0x75c2e481cd09c2))) (q (q (w 0x600880010066 0xba2008c6ad0005 0x11f4379403387ae 0x5c2d540738a66) (w 0xd244a8811d002a 0x1bcc14482650e06 0xcc1eb83d907a6 0x14e200bc015040a)) (q (w 0x139c3428447074a 0x17240fb88b30af6 0xf0c0ba816702da 0x1cc02482050782) (w 0xf5c2df8017002a 0xf5c4bd832307b2 0x48c08f852e802f 0x1ce00a80d68067))))))))) (q (q (q (q (q (q (q (q (w 0x2761f082cb0ecd 0x15ec052c0690bb1 0x166c053c4470886 0x2ae1e183c10b76) (w 0x162052c0a50b35 0x5400b805f0156 0x2742ec40598782 0x29a04ec31d0092)) (q (w 0x272053c3c10786 0x1742e4830112d6 0x26c05384e70786 0x5c1e0862d0a7a) (w 0x1e6437b405d8272 0x30405e800b0ca6 0xf4c37980a900a2 0x3403c83d907ae))) (q (q (w 0x166a028c05d00b2 0x4e41e184e7014e 0x5c028804b0092 0xfec1f340518782) (w 0x1bd446b86430806 0x57c02c83c10786 0x260c0d7405980ba 0x17640af8059007e)) (q (w 0x9cc147857b0366 0xdcc108875b074a 0x8bc2ef853d0aaa 0x14401a80330b92) (w 0x17400b83c10786 0x268200bc3230272 0x11a42ee40338436 0x14623685dc807f)))) (q (q (q (w 0x177202cc3e10bb9 0x11641f3405d8c6a 0x27623185dc8137 0x1772053c47f0bb9) (w 0x76c2ee40a983ae 0x2b622c83e48157 0x1772057c6f50bb9 0x18242ee40b18f92)) (q (w 0x2e622c87d6816f 0x177205ec8610bb9 0x1d9c2ee40bf922a 0x30e48d85dc8183) (w 0x1772062c9250bb9 0x24642ee40c78c3e 0x32e4a585dc8193 0x232025c4590095))) (q (q (w 0x11643d2408d88b2 0x34622c88e4819f 0x1772069c4f10bb9 0x116404c40d582c6) (w 0x36e37b85dc8133 0x12206ec8990bb9 0x116449d404988b2 0x6600c85dc81bf)) (q (w 0x18a070c1770bb9 0x14c2ee406388b2 0xae01585dc80a7 0x9d200fc01f0bb9) (w 0x116401240e588b2 0x1e603c85dc804b 0xaca000c0010bb9 0x10fc2cf40e78816))))) (q (q (q (q (w 0x26e42eb40e98b2a 0x3c608985f481d7 0x2282023c1c9008d 0x5c2a440f382ca) (w 0x139c254812681eb 0x3fe0e388a281f3 0x40e001801110b5 0xa4042804f0015)) (q (w 0x1c242ef40298386 0x2643aa404f8bc2 0x13e02784470b8a 0x6a034c0690b35) (w 0x334301408581b2 0x2662c3853d0b56 0x2172083c94f0b31 0x42620788631222))) (q (q (w 0x26bc0d982470ce1 0x2da085c20b04e6 0x2362086c06d02d6 0x12ac060410f86ae) (w 0x43c01f80b10782 0xfe00a810d00b2 0xfe01f80590ec1 0xa1c021840f0181)) (q (w 0x10c46c40c18786 0x54086803f0162 0xac4079403f8182 0x30408680590fa2) (w 0x2c41e1803e8163 0x2c606980ee807f 0x37a020c1550081 0xf1a060c411043a)))) (q (q (q (w 0x12400280d38086 0x108400b86ec81df 0x1240778023003e 0xe942d540ef8106) (w 0x204102857b0a7a 0x31430c816d02e6 0x3ec08086530032 0x12404180ef018e)) (q (w 0x1efc13d4083801a 0x16405780810612 0x55c0b681730af6 0x3141c3889b017e) (w 0x31c123800d0032 0x139c1d083f8815f 0x2044b380d5006a 0x5cc2bd83e3102a))) (q (q (w 0x226c05f817502da 0x640628387015e 0x91c07d81010ca6 0x20c07680c700a6) (w 0x9c40b0872c8033 0x9cc10281fd0402 0x6c0c281ab0366 0x7f200dc15f033a)) (q (w 0x1d940ac8525013a 0x10c44582d3043a 0x5c3f9854880a7 0x3343494081882a) (w 0x20e2aa85870d3a 0x6cc06187930b31 0x87406585e10eba 0x14c02185c90106)))))) (q (q (q (q (q (w 0x15ec25b85ab082a 0x1fbc17988588107 0x16405b81650ec2 0x27620a804301ba) (w 0x8b2041c0030105 0x111404180150102 0x2062bd80530bb2 0x604e800109cd)) (q (w 0x2041c367079d 0x20404e85db0882 0x20a000c0530af6 0x5c16f85d7077e) (w 0x6f401b84510602 0x10c2e484150002 0x44c2fa84cc8003 0x155201bc0170bae))) (q (q (w 0x2112021c5ab023e 0xe4c25983db0832 0x16e4029c22700f2 0x44c2f58043006e) (w 0x16fc02940378002 0x14e00180170726 0x88c13f81c50825 0x44c01b80530086)) (q (w 0x1bfc29a40018002 0x14e02c8076806f 0x22b430c82fb027d 0x20e01f80748103) (w 0x15ec45586bd0171 0x6600c80da813b 0x212057c00d01b1 0x12343234085801a)))) (q (q (q (w 0xc601883e28173 0xe7202dc49300b5 0xc0448940bf891a 0x129c22e81f28187) (w 0x21dc13f40c58416 0x11142bd40c78382 0x3360de81088197 0x35608480ad027d)) (q (w 0x36604d885d0565 0x105406c81090b9d 0x36e1e083c501a6 0x15ea06ec4470b75) (w 0x36e1e280dd01b6 0xdc49483590805 0xf140b6816502e2 0x42424e403781b6))) (q (q (w 0x16f42b684470af6 0x155a06dc3c1078a 0x814108865f007a 0x6cc0e085ad04e6) (w 0x1274223857b01b6 0xf041e285e90b7a 0x73c369403d806e 0x171442480850b06)) (q (w 0xc22386ff0aa2 0x34c0d981bd0af6 0xdc27283c1078a 0x9b408280a081b7) (w 0x15ec001844712ce 0xe4206ec22b09ca 0x3be1e780ed8602 0x16ec2cd81090b99))))) (q (q (q (q (w 0xf041e280db01ba 0x36201ec03d006e 0x3664318185081e 0x15ec06c80d50565) (w 0xf040698657088e 0x42407440d5878a 0x111c2bd80d509d2 0x35601e83c50cae)) (q (w 0x3662ca84470a69 0x7042d5801b0bf5 0x111c221857b0bb2 0x6cc2cd85bb0bbe) (w 0xdc01e80d501b2 0x87400e401b878a 0x8c00d84e6803b 0x30400e82248037))) (q (q (w 0x161c2ec85df003b 0x8e24484950922 0xf041e280d30036 0xde07880028037) (w 0xf0400d8621099a 0x1884442801a807b 0x96c490401b807a 0x6c0078074807b)) (q (w 0x1da2060c4e70c4e 0x6c04d82b30876 0x172206ac3c3002a 0x175c00d855506de) (w 0x12e02580e481b3 0x39c06a40db8036 0x3641b280f481ab 0x37600d85c881b3)))) (q (q (q (w 0x9e2aa80d9004e 0x2fa06cc2d10751 0x2fe042883f0602 0x20fc21983010d61) (w 0x2fc2d58211031a 0x18fc2f040bf801a 0x2fc2d582110b32 0x36c06e85df001a)) (q (w 0x1ac4179807c817f 0x16a03ec9810866 0x176c1b58149051a 0x32a02dc07d0136) (w 0x2b40c685d90c26 0x184a02dc21100b6 0x214267857b015a 0x374006805b015e))) (q (q (w 0xf1c05f85df01b6 0x1a442f0405b8036 0x16ac057c211010b 0x177c06e800d00b6) (w 0x2b4177864a80b7 0x1f6219807d0d62 0x175c06e80b300b5 0x1abc146831280b7)) (q (w 0x161c03e809b031a 0x1fa4057801b0b92 0x6c2a985c9004e 0x2be106858680fb) (w 0x21205fc1070b0d 0x2bc05f85ab001e 0x36c1e3855300fa 0x177c00d805b0b92))))))) (q (q (q (q (q (q (w 0x16c09085d680b7 0x139c00d822e80b7 0x16c069800500fb 0x2fe076883e800b) (w 0x6c2e4802709ca 0x175c00285df006a 0xa3437180b6800b 0x1201ac0b306a2)) (q (w 0x139a002c00d04aa 0x1407e40398072 0x17c0858586816f 0x17243158039016e) (w 0x3fa01cc0050036 0x17c01384a9080e 0x16435740cb841a 0x16ac065858681b7))) (q (q (w 0x18ac01c85df016e 0x1eb400d80050b92 0x6c00285c90c56 0xfbc03685f08073) (w 0x1e340fa828d0296 0x52c0d988c480db 0x17dc1b581f50a3e 0x9c2c780b500da)) (q (w 0x6c2e4862b00b6 0x2fc00287e90072 0x9c00d85c90c56 0xfac1e4406d800a) (w 0x2bc01a87190b16 0x228c17b88e8806b 0xfbc1cf40b7933e 0x14ac14680db0bb2)))) (q (q (q (w 0x9c2a980af006a 0x16c2ef801b0b92 0x6c00285c90c56 0xa3433f40358072) (w 0xdac2f8878d017f 0x17242c785f7087a 0x70406140cb8036 0x16042c6836b079e)) (q (w 0x14ac05f836a8187 0x2bc06185db031a 0x172431580270196 0x1b401c801b000a) (w 0x18ac0774035806a 0x9c2ef801b0b92 0xc3402e4039800a 0x36c14c82f900a6))) (q (q (w 0x11c41c4405380b2 0xd3c02e832700a2 0x1724022804d00de 0x14c2ec80970036) (w 0x8342d584e7001e 0x34c2a985df0b0e 0x1724315805b004e 0xe401a801b000a)) (q (w 0x2d401d80da80a7 0x3042d5403b841a 0x142e4862b00a6 0x502029c0390036) (w 0x179c0e0806b007a 0x11142dd857b009a 0x16c01d85d90886 0x142c385df0b92))))) (q (q (q (q (w 0xcf40c640058036 0x14c2d5800f000a 0x175c00d80350072 0x92002c5d70242) (w 0x14b42d385cb088e 0x5402580850422 0x141e180dd0bbe 0x962c3800d0036)) (q (w 0x161c00683910b55 0x18a42ef8017004e 0x1400d8025007e 0x177c1068084804b) (w 0x1406e8025002a 0x16ec14780b8806b 0xfc2ef83c30bb2 0x1406e8025006a))) (q (q (w 0xd6063857a804b 0x10a01cc00d0085 0x161c027857b018e 0xf0c00a80170072) (w 0x6c2e48113000a 0x45402a856a8073 0x10c00a805f0826 0x139c37f80348077)) (q (w 0xfc31480430076 0x6c01281130072 0x9600283c3002e 0x5c27383910b2d) (w 0x123400a80750786 0x1401380dd0bbe 0x47c2cb4035804a 0x1d41e1803509ce)))) (q (q (q (w 0x3742ef848d002a 0x139a01ac005004a 0x101c07c40399066 0x139c4b3857b00ae) (w 0x1d41e18039041a 0x3742ef848d002a 0xd40068027004a 0xd3a002c555000a)) (q (w 0x6c1e34025818a 0xd600e8004804f 0x12011c02301c9 0x37a01cc0230002) (w 0x15ec20a894503da 0x87406780d1003a 0x1394050857a803b 0xe400e80048077))) (q (q (w 0x166200ec0050002 0x2cc2d585870a7e 0x6c2e4801d0002 0x54409b401d800a) (w 0x15ea01ec005043a 0xd401e804b83c6 0x25e201ac01d0072 0x7400285f90136)) (q (w 0x15ec1038098807b 0x6c1e38035007a 0x22b417d8618807b 0x7401c818d009b) (w 0xf4056801b078e 0xf601c803d0096 0x1a2025c3c301a9 0xe401e83c30036)))))) (q (q (q (q (q (w 0x15ec2238138809f 0x13e01e8039009e 0x13c05686ff0139 0xd401e83c30096) (w 0x400e8039000a 0x1200ec043000a 0x162aa801d096e 0x2ec2d580250bbd)) (q (w 0x9604d82f4803b 0xa00ec01d0b91 0xc0128005019a 0x4aa01ac027000a) (w 0x40c2f2884f0c36 0x1ac00d81c3062a 0x1201cc0050006 0x86c06840338066))) (q (q (w 0xf60028003000a 0x234075801d0b0d 0xf401a80dd0036 0x2b401387eb077e) (w 0x9c0268005006a 0xd405680050006 0x9e00d8484803b 0x24b4013818d00c5)) (q (w 0x7401a801b011a 0x9e0de8064803b 0xc5401480090321 0x292004c005109e) (w 0x111c2bd801b0886 0x8e1e180230b76 0x4f42fa401d803a 0x3340124029800a)))) (q (q (q (w 0x74014801b078e 0xc044801c804b 0x682012c005004a 0x7043a980b704ce) (w 0xf1c0028003003a 0x124c02480870036 0x96012801b0b92 0x175a01ac0370009)) (q (w 0x1d4c45782770992 0x6c00e800f0b92 0xd401280050006 0x1200ec023003a) (w 0x82c31140238112 0x16642c3856b0bbe 0x140198002804b 0x42d58025006b))) (q (q (w 0xbf433f4025803a 0x34c00280030082 0x29c1884037803a 0x2dc4c380270116) (w 0x362013c01d037a 0xf3c49c82a3065e 0x3ac4bf83511102 0x161c0be85990bbe)) (q (w 0x172431585ab0bae 0xd401280f70036 0x22012c01d0002 0x34c00280030072) (w 0x4400e863d0226 0x94002801b0c66 0x9c11086b48013 0x34c00280030ea6))))) (q (q (q (q (w 0x26004800d003a 0x9a404f84d500a1 0x2c015805d0cda 0x186403782fb00fe) (w 0x11400e83e3030a 0x1bb426a80768023 0x2f404a80910622 0x6f4190800b0156)) (q (w 0x44058801d008a 0xc00e80d3008a 0x401b8009000a 0x194c0154011803a) (w 0x961f1861900de 0x34c022802f0015 0x14001801d0012 0x2ac0708076804f))) (q (q (w 0x1140128027000e 0x4400e80d30002 0x140018009006e 0x460cd8004800f) (w 0x5a4028801301c5 0x19ac483809f0126 0x17403b83e31076 0x8840dc83210016)) (q (w 0x34c01b80450002 0x4400d800f003a 0x140018009000e 0x172431580728007) (w 0x4c2003c0030036 0x3a42cb812712fe 0x540198587000e 0x74001803f0786)))) (q (q (q (w 0xfc4b3807c800f 0xf0c00a805f003a 0x1e003857b0006 0x1a004c7910b0d) (w 0x35a003c01d0002 0x5400d800705a6 0xec273400b8006 0xb4c02f83c30066)) (q (w 0xc00a801b000e 0x844bf84ae801f 0x161c00585cb09d2 0xc1e18015001e) (w 0x1e00e8001000e 0x2e006801b1115 0x1c00580730005 0x259c01f86fe8017))) (q (q (w 0xf0c00e80290af6 0x1e003800b0006 0x322004c0090b91 0x5400280010436) (w 0x2400e8003007e 0x1c00a801b0106 0x1eaa004c01d0006 0x2a400c83e30312)) (q (w 0x74002801b003e 0x1e400d80710017 0x740018009000e 0x5c0de8030801b) (w 0x1d4007c0810006 0x1c0018015001a 0x19c2d5400d8012 0x1c030808f048e)))))))) (q (q (w 0xf0c2ec85bb0176 0x2c03d85870b92 0x1c00e800300f2 0x342bd80090036) (w 0xa000c01d0002 0x600080098046 0xf0c000803f0145 0x2e00d801d0006)) (q (w 0x1bfc159800f0af5 0xc1e180010016 0x1e0168001800e 0x44c00180470009) (w 0xc00e80790002 0x9000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h64 h79 h84 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2088249 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1392 u95 95) u123 123),(R Z2643 u119 119),(R u1 Z9 1)⟩,⟨Z400,(R u34 Z1720 34),Z3003,Z400⟩,⟨Z705,Z2011,Z3496,Z705⟩,⟨Z1038,Z2255,Z4035,Z1038⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z1437 84),Z2733,(R u65 Z130 65)⟩,⟨(R u65 Z452 65),(R Z1796 u97 97),Z3087,(R u65 Z452 65)⟩,⟨(R u15 Z784 15),(R u120 Z2056 120),Z3816,(R u15 Z784 15)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2342,Z4062,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),(R u63 Z2821 63),(R u65 Z233 65)⟩,⟨Z546,Z1855,(R u63 Z3139 63),Z546⟩,⟨(R Z825 u79 79),(R u98 Z2157 98),Z3912,(R Z825 u79 79)⟩,⟨(R u120 Z1217 120),(R u127 (R u111 Z2414 111) 127),Z4109,(R u120 Z1217 120)⟩⟩,⟨⟨(R u15 Z320 15),Z1542,Z2946,(R u15 Z320 15)⟩,⟨Z614,(R u98 Z1948 98),(R u63 Z3237 63),Z614⟩,⟨Z962,(R u111 Z2214 111),Z3939,Z962⟩,⟨(R (R Z1286 u81 81) u90 90),Z2525,(R (R Z4132 u45 45) u109 109),(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1400,(R (R (R Z2670 u20 20) u50 50) u56 56),(R u65 Z28 65)⟩,⟨Z405,(R u98 Z1739 98),(R u63 Z3019 63),Z405⟩,⟨Z719,Z2026,Z3582,Z719⟩,⟨Z1069,Z2261,Z4041,Z1069⟩⟩,⟨⟨Z172,(R Z1443 u90 90),(R (R Z2748 u119 119) u125 125),Z172⟩,⟨Z498,(R u34 Z1813 34),(R (R Z3096 u64 64) u188 188),Z498⟩,⟨Z789,Z2093,Z3854,Z789⟩,⟨Z1158,(R Z2354 u45 45),Z4068,Z1158⟩⟩,⟨⟨Z244,Z1503,(R u120 Z2897 120),Z244⟩,⟨Z558,(R (R Z1899 u97 97) u109 109),Z3196,Z558⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R u98 Z2163 98),Z3918,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2435,(R (R Z4114 u45 45) u109 109),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨Z333,(R (R Z1552 u86 86) u90 90),(R (R Z2959 u123 123) u125 125),Z333⟩,⟨(R u15 Z621 15),Z1964,Z3317,(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2226,Z3949,(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1297 18),Z2594,Z4139,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1413,(R u84 Z2682 84),(R u1 Z104 1)⟩,⟨(R u65 Z434 65),(R Z1769 u33 33),(R u63 Z3029 63),(R u65 Z434 65)⟩,⟨Z723,(R u120 Z2043 120),Z3639,Z723⟩,⟨(R (R Z1074 u81 81) u86 86),Z2267,Z4049,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1469 u31 31) u157 157),(R (R Z2776 u50 50) u56 56),(R u84 Z186 84)⟩,⟨(R u15 Z518 15),(R u98 Z1828 98),(R (R Z3120 u123 123) u128 128),(R u15 Z518 15)⟩,⟨Z815,(R u34 Z2126 34),Z3896,Z815⟩,⟨(R (R Z1181 u95 95) u119 119),Z2370,Z4074,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z282,Z1513,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z282⟩,⟨Z565,(R u34 Z1916 34),(R (R Z3201 u64 64) u190 190),Z565⟩,⟨(R u84 Z948 84),(R (R Z2195 u47 47) u171 171),Z3928,(R u84 Z948 84)⟩,⟨(R Z1259 u17 17),(R u111 Z2462 111),Z4121,(R Z1259 u17 17)⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2965,(R Z348 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),Z1988,Z3353,(R (R Z667 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2231,Z3956,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1363 u31 31) u155 155),(R Z2615 u179 179),Z4156,(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1427,(R u84 Z2693 84),(R u65 Z126 65)⟩,⟨(R u65 Z446 65),Z1791,(R u63 Z3036 63),(R u65 Z446 65)⟩,⟨(R u15 Z780 15),Z2052,Z3745,(R u15 Z780 15)⟩,⟨(R u18 Z1089 18),Z2271,(R (R Z4055 u45 45) u109 109),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1479,(R u120 Z2793 120),(R u65 Z226 65)⟩,⟨(R u15 Z529 15),(R u98 Z1839 98),(R u63 Z3126 63),(R u15 Z529 15)⟩,⟨Z820,(R u98 Z2148 98),Z3906,Z820⟩,⟨(R u84 Z1213 84),(R Z2376 u109 109),Z4103,(R u84 Z1213 84)⟩⟩,⟨⟨Z300,Z1525,Z2912,Z300⟩,⟨Z596,(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z596⟩,⟨(R u84 Z952 84),(R u111 Z2201 111),Z3934,(R u84 Z952 84)⟩,⟨Z1277,(R u111 Z2470 111),(R (R Z4127 u45 45) u109 109),Z1277⟩⟩,⟨⟨(R Z377 u136 136),(R (R Z1654 u95 95) u128 128),(R Z2990 u50 50),(R Z377 u136 136)⟩,⟨(R Z695 u142 142),(R u111 Z1995 111),Z3488,(R Z695 u142 142)⟩,⟨(R u84 Z1021 84),Z2242,Z4019,(R u84 Z1021 84)⟩,⟨Z1370,Z2624,Z4161,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z401,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3015 u90 90) u114 114),Z401⟩,⟨Z713,Z2013,Z3500,Z713⟩,⟨Z1063,Z2257,Z4038,Z1063⟩⟩,⟨⟨Z139,(R u84 Z1438 84),Z2736,Z139⟩,⟨Z455,(R u34 Z1800 34),(R (R Z3092 u64 64) u188 188),Z455⟩,⟨(R u15 Z785 15),(R u120 Z2057 120),Z3823,(R u15 Z785 15)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2343,Z4063,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R u63 Z2823 63),(R u65 Z237 65)⟩,⟨Z547,Z1881,Z3177,Z547⟩,⟨(R Z826 u79 79),(R u98 Z2158 98),Z3913,(R Z826 u79 79)⟩,⟨(R u120 Z1218 120),(R u127 (R u111 Z2416 111) 127),Z4111,(R u120 Z1218 120)⟩⟩,⟨⟨Z329,(R (R Z1547 u86 86) u90 90),Z2947,Z329⟩,⟨Z615,(R u98 Z1950 98),(R u63 Z3238 63),Z615⟩,⟨Z963,(R Z2220 u123 123),Z3944,Z963⟩,⟨(R u18 Z1290 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4135,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1401,(R u120 Z2678 120),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z420 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3023 63),(R u1 Z420 1)⟩,⟨Z720,Z2029,Z3602,Z720⟩,⟨(R (R Z1070 u81 81) u86 86),Z2262,Z4044,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z177 84),Z1447,(R (R Z2750 u119 119) u125 125),(R u84 Z177 84)⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1814 34),Z3111,(R (R Z509 u66 66) u90 90)⟩,⟨Z794,Z2106,Z3866,Z794⟩,⟨(R (R Z1177 u95 95) u119 119),Z2367,(R (R Z4069 u45 45) u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z270 u2 2),Z1504,(R u120 Z2901 120),(R Z270 u2 2)⟩,⟨(R Z559 u79 79),(R (R Z1900 u97 97) u109 109),(R (R Z3198 u64 64) u190 190),(R Z559 u79 79)⟩,⟨Z917,Z2166,Z3923,Z917⟩,⟨(R u120 Z1228 120),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4115,(R u120 Z1228 120)⟩⟩,⟨⟨Z336,Z1606,(R (R Z2960 u123 123) u125 125),Z336⟩,⟨Z650,(R (R Z1982 u47 47) u167 167),Z3318,Z650⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2228,(R (R Z3951 u45 45) u109 109),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u18 Z1299 18),Z2600,Z4140,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1418 u20 20),(R u120 Z2690 120),(R u65 Z116 65)⟩,⟨(R u65 Z437 65),Z1780,(R u63 Z3030 63),(R u65 Z437 65)⟩,⟨Z777,(R u120 Z2045 120),Z3641,Z777⟩,⟨(R u18 Z1081 18),Z2268,Z4050,(R u18 Z1081 18)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1470 u31 31) u157 157),(R u120 Z2781 120),(R u84 Z187 84)⟩,⟨(R u15 Z519 15),(R u98 Z1829 98),(R (R Z3122 u123 123) u128 128),(R u15 Z519 15)⟩,⟨Z816,(R u34 Z2128 34),Z3901,Z816⟩,⟨Z1182,Z2371,Z4076,Z1182⟩⟩,⟨⟨Z288,Z1514,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z288⟩,⟨(R Z588 u140 140),(R u34 Z1917 34),Z3220,(R Z588 u140 140)⟩,⟨(R u84 Z949 84),(R (R Z2196 u47 47) u171 171),Z3929,(R u84 Z949 84)⟩,⟨(R Z1260 u17 17),(R u111 Z2463 111),Z4122,(R Z1260 u17 17)⟩⟩,⟨⟨(R Z350 u79 79),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2966,(R Z350 u79 79)⟩,⟨(R (R Z668 u79 79) u109 109),(R u111 Z1989 111),Z3375,(R (R Z668 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2233,Z3958,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z2616 u179 179),Z4157,(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u84 Z1428 84),Z2700,(R u65 Z127 65)⟩,⟨(R u65 Z447 65),Z1792,(R u63 Z3037 63),(R u65 Z447 65)⟩,⟨(R u15 Z781 15),(R u120 Z2053 120),Z3756,(R u15 Z781 15)⟩,⟨(R u18 Z1093 18),Z2275,Z4056,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1481,(R (R Z2804 u86 86) u114 114),(R u65 Z227 65)⟩,⟨(R u15 Z531 15),(R u98 Z1840 98),(R u63 Z3128 63),(R u15 Z531 15)⟩,⟨Z821,(R u98 Z2151 98),Z3907,Z821⟩,⟨(R u84 Z1214 84),(R Z2377 u109 109),(R (R Z4104 u45 45) u109 109),(R u84 Z1214 84)⟩⟩,⟨⟨(R u15 Z308 15),Z1529,Z2919,(R u15 Z308 15)⟩,⟨Z598,(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),Z598⟩,⟨(R u84 Z953 84),(R u111 Z2203 111),Z3935,(R u84 Z953 84)⟩,⟨Z1280,(R Z2487 u128 128),(R (R Z4128 u45 45) u109 109),Z1280⟩⟩,⟨⟨(R Z378 u136 136),(R (R Z1655 u95 95) u128 128),Z2992,(R Z378 u136 136)⟩,⟨Z700,(R u111 Z1999 111),Z3489,Z700⟩,⟨Z1023,Z2252,(R (R Z4024 u45 45) u109 109),Z1023⟩,⟨Z1381,Z2636,Z4165,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R (R Z2646 u119 119) u123 123),(R u65 Z24 65)⟩,⟨Z403,(R u98 Z1735 98),(R (R Z3016 u90 90) u114 114),Z403⟩,⟨Z716,Z2016,Z3553,Z716⟩,⟨Z1064,Z2258,Z4039,Z1064⟩⟩,⟨⟨Z159,Z1439,Z2745,Z159⟩,⟨(R Z484 u2 2),(R u34 Z1801 34),(R (R Z3093 u64 64) u188 188),(R Z484 u2 2)⟩,⟨(R u15 Z786 15),Z2059,Z3848,(R u15 Z786 15)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2344,Z4064,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),(R u63 Z2824 63),(R u65 Z238 65)⟩,⟨Z548,Z1888,Z3184,Z548⟩,⟨(R Z827 u79 79),(R u98 Z2160 98),Z3916,(R Z827 u79 79)⟩,⟨(R u84 Z1225 84),(R u127 (R u111 Z2425 111) 127),Z4112,(R u84 Z1225 84)⟩⟩,⟨⟨Z330,(R (R Z1548 u86 86) u90 90),Z2948,Z330⟩,⟨Z616,Z1955,(R u63 Z3241 63),Z616⟩,⟨(R u84 (R u82 Z997 82) 84),Z2223,Z3945,(R u84 (R u82 Z997 82) 84)⟩,⟨(R u18 Z1293 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4136,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1404,(R u120 Z2679 120),(R u1 Z91 1)⟩,⟨(R u1 Z423 1),Z1746,(R u63 Z3024 63),(R u1 Z423 1)⟩,⟨Z721,(R u120 Z2040 120),Z3632,Z721⟩,⟨(R (R Z1071 u81 81) u86 86),Z2265,Z4045,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z184 84),Z1456,(R (R Z2752 u119 119) u125 125),(R u84 Z184 84)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1826 98),(R (R Z3118 u123 123) u128 128),(R (R Z510 u66 66) u90 90)⟩,⟨Z796,(R (R Z2112 u97 97) u109 109),Z3868,Z796⟩,⟨(R (R Z1179 u95 95) u119 119),Z2368,Z4070,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z272 u2 2),Z1510,(R u120 Z2904 120),(R Z272 u2 2)⟩,⟨(R Z560 u79 79),(R (R Z1904 u97 97) u109 109),(R (R Z3199 u64 64) u190 190),(R Z560 u79 79)⟩,⟨Z935,Z2170,Z3924,Z935⟩,⟨Z1235,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4118,Z1235⟩⟩,⟨⟨Z342,Z1617,(R (R Z2961 u123 123) u125 125),Z342⟩,⟨Z652,(R (R Z1983 u47 47) u167 167),Z3324,Z652⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2229,Z3952,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u18 Z1303 18),Z2604,Z4153,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u84 Z1425 84),(R u120 (R u84 Z2691 84) 120),(R u65 Z118 65)⟩,⟨(R u65 Z440 65),Z1781,(R u63 Z3031 63),(R u65 Z440 65)⟩,⟨(R u15 Z778 15),(R u120 Z2047 120),Z3642,(R u15 Z778 15)⟩,⟨(R u18 Z1083 18),Z2269,Z4053,(R u18 Z1083 18)⟩⟩,⟨⟨Z194,(R (R Z1471 u31 31) u157 157),(R u120 Z2782 120),Z194⟩,⟨Z522,(R u98 Z1836 98),(R Z3123 u128 128),Z522⟩,⟨Z817,(R u34 Z2131 34),Z3902,Z817⟩,⟨Z1184,Z2374,Z4077,Z1184⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1515,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z590 u140 140),(R u34 Z1923 34),Z3221,(R Z590 u140 140)⟩,⟨(R u84 Z950 84),(R u111 Z2197 111),(R (R Z3930 u45 45) u109 109),(R u84 Z950 84)⟩,⟨Z1273,(R u111 Z2465 111),Z4123,Z1273⟩⟩,⟨⟨(R Z351 u79 79),Z1646,Z2978,(R Z351 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),Z1991,Z3378,(R (R Z670 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2235,Z3959,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1366 u31 31) u155 155),(R Z2619 u179 179),Z4159,(R (R Z1366 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u84 Z1429 84),(R Z2722 u181 181),(R u65 Z128 65)⟩,⟨(R u65 Z449 65),(R Z1794 u97 97),Z3071,(R u65 Z449 65)⟩,⟨(R u15 Z782 15),(R u120 Z2054 120),Z3771,(R u15 Z782 15)⟩,⟨Z1129,Z2329,Z4059,Z1129⟩⟩,⟨⟨(R u65 Z231 65),Z1490,(R u63 Z2817 63),(R u65 Z231 65)⟩,⟨Z541,Z1850,(R u63 Z3135 63),Z541⟩,⟨Z822,(R u98 Z2152 98),(R (R Z3908 u45 45) u109 109),Z822⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z2378 u109 109),Z4105,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u15 Z309 15),Z1530,Z2922,(R u15 Z309 15)⟩,⟨Z612,(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128),Z612⟩,⟨Z960,(R u111 Z2207 111),Z3937,Z960⟩,⟨(R (R Z1282 u81 81) u90 90),Z2488,(R (R Z4130 u45 45) u109 109),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z388,(R (R Z1656 u95 95) u128 128),Z2994,Z388⟩,⟨Z701,(R u111 Z2002 111),Z3493,Z701⟩,⟨Z1025,Z2253,Z4032,Z1025⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z4167,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1395,Z2647,(R u65 Z25 65)⟩,⟨Z404,(R u98 Z1736 98),(R (R Z3017 u90 90) u114 114),Z404⟩,⟨Z718,Z2020,Z3559,Z718⟩,⟨Z1065,Z2259,(R (R Z4040 u45 45) u109 109),Z1065⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u84 Z1440 84),(R (R Z2747 u119 119) u125 125),(R (R Z165 u2 2) u20 20)⟩,⟨Z486,(R u34 Z1811 34),(R (R Z3094 u64 64) u188 188),Z486⟩,⟨(R u15 Z787 15),Z2064,Z3849,(R u15 Z787 15)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2345,Z4067,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R u63 Z2826 63),(R u65 Z239 65)⟩,⟨Z554,Z1894,Z3187,Z554⟩,⟨(R Z828 u79 79),(R u98 Z2161 98),Z3917,(R Z828 u79 79)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4113,(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨Z332,(R (R Z1551 u86 86) u90 90),Z2958,Z332⟩,⟨Z617,Z1958,(R (R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64) u191 191),Z617⟩,⟨(R u84 (R u82 Z998 82) 84),Z2224,Z3946,(R u84 (R u82 Z998 82) 84)⟩,⟨(R u18 Z1296 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4138,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1407,(R u120 (R u84 Z2680 84) 120),(R u1 Z92 1)⟩,⟨(R u1 Z426 1),Z1763,(R u63 Z3025 63),(R u1 Z426 1)⟩,⟨Z722,Z2041,Z3635,Z722⟩,⟨(R (R Z1072 u81 81) u86 86),Z2266,Z4048,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z185,(R (R Z1468 u31 31) u157 157),Z2753,Z185⟩,⟨Z512,(R u98 Z1827 98),(R (R Z3119 u123 123) u128 128),Z512⟩,⟨Z814,(R u34 Z2122 34),Z3895,Z814⟩,⟨(R (R Z1180 u95 95) u119 119),Z2369,Z4073,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1512,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z275⟩,⟨(R Z564 u79 79),(R u34 Z1910 34),(R (R Z3200 u64 64) u190 190),(R Z564 u79 79)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z2193 u47 47) u171 171),Z3925,(R (R Z940 u17 17) u20 20)⟩,⟨Z1248,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4119,Z1248⟩⟩,⟨⟨Z345,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2964 u123 123) u125 125),Z345⟩,⟨(R (R Z666 u79 79) u109 109),(R u111 Z1986 111),Z3328,(R (R Z666 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2230,Z3955,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1341,Z2613,Z4155,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1426,(R u120 (R u84 Z2692 84) 120),(R u65 Z125 65)⟩,⟨(R u65 Z443 65),Z1789,(R u63 Z3035 63),(R u65 Z443 65)⟩,⟨(R u15 Z779 15),(R u120 Z2051 120),Z3649,(R u15 Z779 15)⟩,⟨(R u18 Z1087 18),Z2270,Z4054,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1478,Z2787,(R u65 Z225 65)⟩,⟨(R u15 Z524 15),(R u98 Z1837 98),(R u63 Z3125 63),(R u15 Z524 15)⟩,⟨Z819,(R u98 Z2145 98),Z3903,Z819⟩,⟨Z1190,Z2375,Z4078,Z1190⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z1516,(R (R u120 Z2911 120) u128 128),(R (R Z299 u66 66) u86 86)⟩,⟨Z595,(R u98 Z1932 98),Z3223,Z595⟩,⟨(R u84 Z951 84),Z2198,Z3931,(R u84 Z951 84)⟩,⟨Z1274,(R u111 Z2466 111),(R (R Z4124 u45 45) u109 109),Z1274⟩⟩,⟨⟨Z353,Z1649,(R Z2989 u50 50),Z353⟩,⟨Z671,(R u111 Z1993 111),Z3412,Z671⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2240,Z3960,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1367 u31 31) u155 155),(R Z2620 u179 179),Z4160,(R (R Z1367 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1430,Z2732,(R u65 Z129 65)⟩,⟨(R u65 Z450 65),(R Z1795 u97 97),Z3081,(R u65 Z450 65)⟩,⟨(R u15 Z783 15),Z2055,Z3794,(R u15 Z783 15)⟩,⟨Z1133,Z2341,Z4060,Z1133⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),(R u63 Z2820 63),(R u65 Z232 65)⟩,⟨Z542,Z1852,(R u63 Z3137 63),Z542⟩,⟨Z823,(R u98 Z2154 98),Z3909,Z823⟩,⟨Z1216,(R Z2379 u109 109),Z4108,Z1216⟩⟩,⟨⟨Z310,Z1536,Z2930,Z310⟩,⟨Z613,(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128),Z613⟩,⟨Z961,(R u111 Z2209 111),Z3938,Z961⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4131 u45 45) u109 109),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z397,(R (R Z1657 u95 95) u128 128),Z2997,Z397⟩,⟨Z702,(R Z2007 u119 119),Z3495,Z702⟩,⟨Z1037,Z2254,Z4034,Z1037⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
