import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1404832 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 136901614297257) (lf 134156727894194) (lf 12214452278)) (node (lf 117108257235091) (lf 15638012103) (lf 3195173) (lf 117108257235091)) (node (lf 1417379) (lf 1540279456911474758) (lf 3342701) (lf 1417379)) (node (lf 132503030849709) (lf 132506789404873) (lf 1277982) (lf 132503030849709))) (node (node (lf 13355835527) (lf 12550815914) (lf 2039929) (lf 12885729344)) (node (lf 100615582834835) (lf 7315529805) (lf 3506487) (lf 100615582834835)) (node (lf 127005875364007) (lf 16711884953) (lf 3252619) (lf 127005875364007)) (node (lf 8855234388183685070992) (lf 1630362445917274154) (lf 286750) (lf 8855234388183685070992))) (node (node (lf 13624500363) (lf 1581121) (lf 16376496348) (lf 16643981390)) (node (lf 7969822190145161560200) (lf 62127843434513) (lf 3359055) (lf 7969822190145161560200)) (node (lf 1400875) (lf 1777825) (lf 9663922192) (lf 1400875)) (node (lf 8929061900174174208146) (lf 15906726093) (lf 11677319203) (lf 8929061900174174208146))) (node (node (lf 936836693155233928) (lf 1630279) (lf 3326211) (lf 131957099724906)) (node (lf 106113677893785) (lf 63227757748243) (lf 3318163) (lf 106113677893785)) (node (lf 1433647) (lf 1892455) (lf 136349106503696) (lf 1433647)) (node (lf 101167352135830) (lf 13577380161131920359472) (lf 16644333688) (lf 101167352135830)))) (node (node (node (lf 1204363) (lf 136901614280857) (lf 66528306159701) (lf 128655075131446)) (node (lf 954862087250813074) (lf 15638143177) (lf 3326247) (lf 954862087250813074)) (node (lf 1482925) (lf 1777753) (lf 3457393) (lf 1482925)) (node (lf 106114751783057) (lf 128108608430249) (lf 12215091254) (lf 106114751783057))) (node (node (lf 84122371432583) (lf 12550815914) (lf 13872528070710125199448) (lf 133053792796736)) (node (lf 1253401) (lf 15906480331) (lf 3375425) (lf 1253401)) (node (lf 8486285992611741450374) (lf 1810525) (lf 3187075) (lf 8486285992611741450374)) (node (lf 11289920815357025861650) (lf 130307900137643) (lf 12482723870) (lf 11289920815357025861650))) (node (node (lf 43432789811215) (lf 12953518240) (lf 16376496348) (lf 16107044950)) (node (lf 10738704532) (lf 16174948557) (lf 3539279) (lf 10738704532)) (node (lf 102815948431499) (lf 63229100089443) (lf 100065222246416) (lf 102815948431499)) (node (lf 12416622741) (lf 132507057627309) (lf 12885426211) (lf 12416622741))) (node (node (lf 936845490254913672) (lf 56630687883271) (lf 3514795) (lf 136355548954736)) (node (lf 10805780625) (lf 7852499029) (lf 3342691) (lf 10805780625)) (node (lf 11142112669538808283150) (lf 128108608413863) (lf 95667712540696) (lf 11142112669538808283150)) (node (lf 1515577) (lf 132506990739632) (lf 11677491246) (lf 1515577)))) (node (node (node (lf 1105927) (lf 136901614182553) (lf 136905641320661) (lf 105565599039546)) (node (lf 47830433718291) (lf 1663051) (lf 3457327) (lf 47830433718291)) (node (lf 56628003266567) (lf 48934106505241) (lf 3391859) (lf 56628003266567)) (node (lf 132504104607917) (lf 136904835670185) (lf 1278038) (lf 132504104607917))) (node (node (lf 92919001391241) (lf 4362592303) (lf 136905641238745) (lf 16241279043)) (node (lf 119307817394327) (lf 1504246261309063238) (lf 3522881) (lf 119307817394327)) (node (lf 15637749927) (lf 14832738461) (lf 3383707) (lf 15637749927)) (node (lf 133603213615283) (lf 1062978719843958954) (lf 704542) (lf 133603213615283))) (node (node (lf 9961593105863934074886) (lf 614467) (lf 8658034753) (lf 15704342618)) (node (lf 2080563215) (lf 14027399313) (lf 3408215) (lf 2080563215)) (node (lf 129205167055019) (lf 133606435250403) (lf 9664315408) (lf 129205167055019)) (node (lf 30239992635415) (lf 62129722695761) (lf 704547) (lf 30239992635415))) (node (node (lf 10134659219) (lf 15436669062) (lf 3522833) (lf 10134659219)) (node (lf 417827) (lf 14295916693) (lf 3457383) (lf 417827)) (node (lf 96768768655502) (lf 127558852591782) (lf 10201186328) (lf 96768768655502)) (node (lf 66524816023577) (lf 1990771) (lf 11677769774) (lf 66524816023577)))) (node (node (node (lf 4765048839) (lf 1531963) (lf 16712114389) (lf 136351925076026)) (node (lf 47832447000599) (lf 1679437) (lf 3359031) (lf 47832447000599)) (node (lf 127005338443943) (lf 14564368537) (lf 3178869) (lf 127005338443943)) (node (lf 132503030800529) (lf 1117024664621220008) (lf 15704752234) (lf 132503030800529))) (node (node (lf 756688309946753158) (lf 4228341791) (lf 136905574121656) (lf 15435874382)) (node (lf 7969714099905612644488) (lf 1712209) (lf 3293509) (lf 7969714099905612644488)) (node (lf 12416524425) (lf 1810649) (lf 3506559) (lf 12416524425)) (node (lf 133602945163411) (lf 1639371844329701452) (lf 15704342558) (lf 133602945163411))) (node (node (lf 95667109314694) (lf 1679561) (lf 3227907) (lf 16107044965)) (node (lf 35736342749209) (lf 1728595) (lf 3539287) (lf 35736342749209)) (node (lf 8633859947400709554314) (lf 827491) (lf 126453501706256) (lf 8633859947400709554314)) (node (lf 101717107957927) (lf 62129454063665) (lf 15704809578) (lf 101717107957927))) (node (node (lf 14161207443) (lf 7047094345) (lf 3473695) (lf 14161207443)) (node (lf 1466531) (lf 16443482325) (lf 3391851) (lf 1466531)) (node (lf 62126769446959) (lf 66528037642313) (lf 128653061865496) (lf 62126769446959)) (node (lf 106115288719529) (lf 1666395090623021106) (lf 133052584837166) (lf 106115288719529))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 134156727763122) (lf 12214517814)) (node (lf 99516339658901) (lf 13490512009) (lf 3227941) (lf 99516339658901)) (node (lf 1482915) (lf 1540279456911474710) (lf 3285391) (lf 1482915)) (node (lf 106114751783081) (lf 132506789404841) (lf 1277987) (lf 106114751783081))) (node (node (lf 11208417415) (lf 1532082) (lf 66528306077785) (lf 126456722931776)) (node (lf 100615582834823) (lf 7315628109) (lf 3522871) (lf 100615582834823)) (node (lf 127005338427527) (lf 136903761928345) (lf 3375481) (lf 127005338427527)) (node (lf 1466419) (lf 1630361895557480490) (lf 1335326) (lf 1466419))) (node (node (lf 111062084075659) (lf 96718788228421268019740704) (lf 1999084) (lf 737366)) (node (lf 6107160595) (lf 62127843418129) (lf 3440975) (lf 6107160595)) (node (lf 58827831894059) (lf 1712289) (lf 9663963152) (lf 58827831894059)) (node (lf 12416622771) (lf 15906726061) (lf 11678277678) (lf 12416622771))) (node (node (lf 936845489248256136) (lf 47834058006599) (lf 3350935) (lf 133056611369066)) (node (lf 10805813401) (lf 14228807826) (lf 3514795) (lf 10805813401)) (node (lf 11142112670088899674150) (lf 1612345848116297798) (lf 10470227992) (lf 11142112670088899674150)) (node (lf 828762948696850582) (lf 132507057856689) (lf 100067235512366) (lf 828762948696850582)))) (node (node (node (lf 1335435) (lf 106115288604825) (lf 1675403390463279188) (lf 131953610063926)) (node (lf 954862087519248530) (lf 14564270217) (lf 3359023) (lf 954862087519248530)) (node (lf 98967590600866) (lf 66526426882133) (lf 3482023) (lf 98967590600866)) (node (lf 132504104607919) (lf 136905372803273) (lf 12483526714) (lf 132504104607919))) (node (node (lf 92918464454791) (lf 2588730) (lf 13872528070710125199416) (lf 136352327729216)) (node (lf 48932092846089) (lf 14832771277) (lf 3440961) (lf 48932092846089)) (node (lf 11879653543) (lf 191321265045580) (lf 3219847) (lf 11879653543)) (node (lf 102816619602099) (lf 129758144512202) (lf 12885426206) (lf 102816619602099))) (node (node (lf 43433863553039) (lf 12953452704) (lf 1056831) (lf 16241279062)) (node (lf 120957017759892) (lf 14027432081) (lf 3178833) (lf 120957017759892)) (node (lf 129205167038635) (lf 106993846205060452603936802) (lf 102264245534736) (lf 129205167038635)) (node (lf 16443187381) (lf 15906480301) (lf 12886237248) (lf 16443187381))) (node (node (lf 172051) (lf 98531217785703672605851654) (lf 3547567) (lf 136355683172466)) (node (lf 12953329817) (lf 14564368595) (lf 3359079) (lf 12953329817)) (node (lf 97318524510375) (lf 127558852821190) (lf 100065759117336) (lf 97318524510375)) (node (lf 35737953558553) (lf 132506990543024) (lf 11677581358) (lf 35737953558553)))) (node (node (node (lf 1006706695) (lf 7084382990303170461848) (lf 16443662549) (lf 12482887738)) (node (lf 30238650343447) (lf 50033081294923) (lf 3506479) (lf 30238650343447)) (node (lf 10846928735012479320070) (lf 66526426882073) (lf 3424627) (lf 10846928735012479320070)) (node (lf 132503030833297) (lf 1117024664621465800) (lf 1278042) (lf 132503030833297))) (node (node (lf 110511187435657) (lf 4362592287) (lf 136905641238713) (lf 704590)) (node (lf 119307817394325) (lf 1504246261309063182) (lf 3547567) (lf 119307817394325)) (node (lf 12416589993) (lf 1810589) (lf 3408255) (lf 12416589993)) (node (lf 133602810945683) (lf 129207784521898) (lf 737310) (lf 133602810945683))) (node (node (lf 96216999387275) (lf 680003) (lf 8657969217) (lf 16107044954)) (node (lf 10551816850933027094542) (lf 132505178546321) (lf 3424599) (lf 10551816850933027094542)) (node (lf 129204361715851) (lf 128658297348258) (lf 9664380944) (lf 129204361715851)) (node (lf 11437260579666835947558) (lf 62129722695729) (lf 1335382) (lf 11437260579666835947558))) (node (node (lf 12013707411) (lf 1646665) (lf 3490073) (lf 12013707411)) (node (lf 811043) (lf 14832836821) (lf 3506535) (lf 811043)) (node (lf 96218677297294) (lf 127008761233574) (lf 10201251864) (lf 96218677297294)) (node (lf 106115288719541) (lf 1666395641519816786) (lf 126455514972206) (lf 106115288719541)))) (node (node (node (lf 13355786375) (lf 483379) (lf 16712114357) (lf 12885540928)) (node (lf 47830836371475) (lf 6241755211) (lf 3408183) (lf 47830836371475)) (node (lf 100616656707719) (lf 136903762026649) (lf 3277173) (lf 100616656707719)) (node (lf 132504104607889) (lf 1925227) (lf 16107405424) (lf 132504104607889))) (node (node (lf 900812294115631238) (lf 4228309039) (lf 136905573990584) (lf 15704342606)) (node (lf 7969822190145161576596) (lf 62127843434573) (lf 3342661) (lf 7969822190145161576596)) (node (lf 15637881001) (lf 1810641) (lf 3539327) (lf 15637881001)) (node (lf 133603213598867) (lf 16175177963) (lf 16107044894) (lf 133603213598867))) (node (node (lf 1187857) (lf 1745097) (lf 3252619) (lf 131956831289446)) (node (lf 35736342749201) (lf 50033618231379) (lf 3391835) (lf 35736342749201)) (node (lf 11879686315) (lf 860261) (lf 128652524994576) (lf 11879686315)) (node (lf 101717107957911) (lf 13577380161132188991568) (lf 16107044899) (lf 101717107957911))) (node (node (lf 14161436819) (lf 7047159881) (lf 3490079) (lf 14161436819)) (node (lf 1859747) (lf 14832803989) (lf 3441003) (lf 1859747)) (node (lf 62125695688721) (lf 13282160193960349040712) (lf 131951596797976) (lf 62125695688721)) (node (lf 106115288719513) (lf 134706483716275) (lf 136351119769646) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 106115288703129) (lf 133605831098546) (lf 12214550582)) (node (lf 117108525703317) (lf 14564335817) (lf 3309861) (lf 117108525703317)) (node (lf 1417385) (lf 1540279456911376406) (lf 3375473) (lf 1417385)) (node (lf 97318524493969) (lf 136904835915977) (lf 1335452) (lf 97318524493969))) (node (node (lf 13355901063) (lf 1532074) (lf 70926621024345) (lf 128655746220096)) (node (lf 83573018345606) (lf 14027432139) (lf 3244349) (lf 83573018345606)) (node (lf 127005875298439) (lf 1117012018828214424) (lf 3424633) (lf 127005875298439)) (node (lf 63225878470707) (lf 130307900334283) (lf 11677319198) (lf 63225878470707))) (node (node (lf 1171471) (lf 106115288670369) (lf 1999068) (lf 827478)) (node (lf 6107389983) (lf 62127843385361) (lf 3457359) (lf 6107389983)) (node (lf 102816082665643) (lf 120960776274080) (lf 10939924496) (lf 102816082665643)) (node (lf 12148170901) (lf 16175177933) (lf 12215148598) (lf 12148170901))) (node (node (lf 936845490254913678) (lf 56630687948871) (lf 3449251) (lf 136355146301546)) (node (lf 10805813393) (lf 1744981) (lf 3162467) (lf 10805813393)) (node (lf 11142112670088899674126) (lf 1612345848116297766) (lf 10200793112) (lf 11142112670088899674126)) (node (lf 101167352037526) (lf 132507057660081) (lf 102266258800686) (lf 101167352037526)))) (node (node (node (lf 1335443) (lf 136902151184553) (lf 1675405039932047444) (lf 133053121708086)) (node (lf 1237015) (lf 15638012041) (lf 3408175) (lf 1237015)) (node (lf 1368103) (lf 48934106603545) (lf 3539313) (lf 1368103)) (node (lf 132503030849681) (lf 136905372803241) (lf 12886179904) (lf 132503030849681))) (node (node (lf 110510650499207) (lf 4362592315) (lf 13872528070710125068344) (lf 639043)) (node (lf 84628054252200188107210772) (lf 15906513101) (lf 3473729) (lf 84628054252200188107210772)) (node (lf 12416524455) (lf 1810645) (lf 3416479) (lf 12416524455)) (node (lf 133602945179827) (lf 129758144512170) (lf 548894) (lf 133602945179827))) (node (node (lf 43432789794823) (lf 106115221553312) (lf 25636634686) (lf 16643981398)) (node (lf 14765260957) (lf 132505178579089) (lf 3244369) (lf 14765260957)) (node (lf 129204227498123) (lf 106994141352965631956762658) (lf 105562780467216) (lf 129204227498123)) (node (lf 1499191) (lf 1080994218401956012) (lf 639011) (lf 1499191))) (node (node (lf 417811) (lf 127007083520135) (lf 3383707) (lf 417811)) (node (lf 12953329809) (lf 14832804051) (lf 3408231) (lf 12953329809)) (node (lf 96768768688294) (lf 127558852821158) (lf 102264782405656) (lf 96768768688294)) (node (lf 66524816023607) (lf 132506722107568) (lf 11677646894) (lf 66524816023607)))) (node (node (node (lf 1543626759) (lf 9150449853405433594024) (lf 16443662517) (lf 12482953274)) (node (lf 47830836387863) (lf 58829979639883) (lf 3522863) (lf 47830836387863)) (node (lf 100617059377319) (lf 66526426865689) (lf 3473779) (lf 100617059377319)) (node (lf 106114751733905) (lf 1080992019110232232) (lf 1278053) (lf 106114751733905))) (node (node (lf 110512261177481) (lf 4228341815) (lf 136905641107641) (lf 737358)) (node (lf 119309428007061) (lf 1504246261309030414) (lf 3178821) (lf 119309428007061)) (node (lf 11879653513) (lf 14832803997) (lf 3441023) (lf 11879653513)) (node (lf 102816619585683) (lf 1941613) (lf 827422) (lf 102816619585683))) (node (node (lf 96216999387271) (lf 811075) (lf 3162371) (lf 16241279066)) (node (lf 1318945) (lf 16174948497) (lf 3473751) (lf 1318945)) (node (lf 129205167022219) (lf 133056343859362) (lf 9664413712) (lf 129205167022219)) (node (lf 11437260579666835947542) (lf 62129722499121) (lf 1335386) (lf 11437260579666835947542))) (node (node (lf 14161191059) (lf 5436416071) (lf 3408159) (lf 14161191059)) (node (lf 1368227) (lf 16443449557) (lf 3211625) (lf 1368227)) (node (lf 1450033) (lf 1908841) (lf 10201284632) (lf 1450033)) (node (lf 101717107974297) (lf 1666395641519816754) (lf 128654538260526) (lf 101717107974297)))) (node (node (node (lf 10134610055) (lf 3959840811) (lf 16443416757) (lf 12885606464)) (node (lf 47830836371463) (lf 7315497035) (lf 3424567) (lf 47830836371463)) (node (lf 127005875314855) (lf 16711885001) (lf 3309941) (lf 127005875314855)) (node (lf 7084346957107568115856) (lf 1630362445917470794) (lf 16241623154) (lf 7084346957107568115856))) (node (node (lf 11476787339) (lf 4228309023) (lf 136904768684216) (lf 16107044942)) (node (lf 7969822186296669536392) (lf 44535523155985) (lf 3162439) (lf 7969822186296669536392)) (node (lf 15637749897) (lf 1810593) (lf 83572547584016) (lf 15637749897)) (node (lf 6863008549520194945170) (lf 132507057873101) (lf 16241279006) (lf 6863008549520194945170))) (node (node (lf 82209907429036952849072136) (lf 1745101) (lf 3260675) (lf 133056342933606)) (node (lf 35736342700049) (lf 63228026216531) (lf 3490139) (lf 35736342700049)) (node (lf 15906218155) (lf 893029) (lf 131951059927056) (lf 15906218155)) (node (lf 100617327796375) (lf 13577380161132188991536) (lf 16107462768) (lf 100617327796375))) (node (node (lf 86321931657363) (lf 14027399367) (lf 3522847) (lf 86321931657363)) (node (lf 19596607522) (lf 16443416725) (lf 3457387) (lf 19596607522)) (node (lf 62126769446929) (lf 13282196226605860028488) (lf 133051108442136) (lf 62126769446929)) (node (lf 136902151184567) (lf 133605898215603) (lf 102266795671606) (lf 136902151184567))))) (node (node (node (node (lf 1335431) (lf 136902151184565) (lf 2007157) (lf 126456051843126)) (node (lf 117110136316053) (lf 15638077641) (lf 3326245) (lf 117110136316053)) (node (lf 1482921) (lf 1540278906820018198) (lf 3441009) (lf 1482921)) (node (lf 132503030849705) (lf 136904835915945) (lf 11678220334) (lf 132503030849705))) (node (node (lf 13356032135) (lf 12550815914) (lf 66527500640313) (lf 131954281152576)) (node (lf 100065692762246) (lf 14832738507) (lf 3350935) (lf 100065692762246)) (node (lf 6715398561535624495238) (lf 1558296054712647754) (lf 3449251) (lf 6715398561535624495238)) (node (lf 63225610002451) (lf 130307900334251) (lf 12214255646) (lf 63225610002451))) (node (node (lf 25840603766799) (lf 12953518256) (lf 1933532) (lf 15704342614)) (node (lf 6107389971) (lf 12396576851988690042896) (lf 3490127) (lf 6107389971)) (node (lf 129204361732267) (lf 1859683) (lf 95667175669776) (lf 129204361732267)) (node (lf 16443154611) (lf 16175177901) (lf 12483584058) (lf 16443154611))) (node (node (lf 7674638256168252850312) (lf 47834057990151) (lf 3482023) (lf 133057014022256)) (node (lf 12953329821) (lf 7852466261) (lf 3309923) (lf 12953329821)) (node (lf 11142112670088899641358) (lf 1612345848116068390) (lf 10939990040) (lf 11142112670088899641358)) (node (lf 100617260679318) (lf 132506990739664) (lf 105564793733166) (lf 100617260679318)))) (node (node (node (lf 89070240874630) (lf 136902151184537) (lf 16712114419) (lf 136351656640566)) (node (lf 17044108140563) (lf 8560262142083443769480) (lf 3440943) (lf 17044108140563)) (node (lf 56628540203047) (lf 66526426882121) (lf 3359091) (lf 56628540203047)) (node (lf 106114751766673) (lf 132506789159081) (lf 1278030) (lf 106114751766673))) (node (node (lf 110511187370119) (lf 4362592311) (lf 13872528070709319761976) (lf 16107044931)) (node (lf 84628054252200188107210760) (lf 15906611405) (lf 3506497) (lf 84628054252200188107210760)) (node (lf 11342766217) (lf 1810637) (lf 3359103) (lf 11342766217)) (node (lf 102816485367955) (lf 129758144315562) (lf 639006) (lf 102816485367955))) (node (node (lf 43433863667727) (lf 581699) (lf 8658034801) (lf 15435874394)) (node (lf 14765236372) (lf 16174948553) (lf 3359063) (lf 14765236372)) (node (lf 102816082649227) (lf 106994141370980030466244642) (lf 9664225296) (lf 102816082649227)) (node (lf 34638307680295) (lf 1974385) (lf 1335374) (lf 34638307680295))) (node (node (lf 5570453523) (lf 13423403142) (lf 3244303) (lf 5570453523)) (node (lf 319523) (lf 16443416787) (lf 3424615) (lf 319523)) (node (lf 96768768688270) (lf 1044962122311188646) (lf 105563317338136) (lf 96768768688270)) (node (lf 66524279136281) (lf 1085497268139327664) (lf 11677679662) (lf 66524279136281)))) (node (node (node (lf 4764917767) (lf 9150418326558640242840) (lf 134706483601589) (lf 131953878499386)) (node (lf 47830433718279) (lf 13691871370) (lf 3309875) (lf 47830433718279)) (node (lf 96218610196615) (lf 16711885013) (lf 3506547) (lf 96218610196615)) (node (lf 132504104607913) (lf 1117020816129196200) (lf 15436316774) (lf 132504104607913))) (node (node (lf 110512261243017) (lf 4228341807) (lf 136905574121688) (lf 827470)) (node (lf 6789122479188201341064) (lf 1504245711217672206) (lf 3227973) (lf 6789122479188201341064)) (node (lf 15637815465) (lf 14832738461) (lf 3473791) (lf 15637815465)) (node (lf 133603213631667) (lf 62129722712141) (lf 15435874334) (lf 133603213631667))) (node (node (lf 79174434898054) (lf 11953940565911115726914) (lf 3187075) (lf 16643981402)) (node (lf 18144022437905) (lf 1080978823225868432) (lf 3490135) (lf 18144022437905)) (node (lf 6862972516324592599178) (lf 133056612294818) (lf 9664503824) (lf 6862972516324592599178)) (node (lf 11437260579666835849238) (lf 70926084153393) (lf 15436374118) (lf 11437260579666835849238))) (node (node (lf 12013723795) (lf 5973352521) (lf 3440927) (lf 12013723795)) (node (lf 1400995) (lf 14564368533) (lf 3228009) (lf 1400995)) (node (lf 35737416622097) (lf 66528037642343) (lf 126454038577176) (lf 35737416622097)) (node (lf 136901614297269) (lf 1666395641519685682) (lf 131953073193006) (lf 136901614297269)))) (node (node (node (lf 11208351879) (lf 12550815914) (lf 1117027414004367540) (lf 12885639232)) (node (lf 47832447049751) (lf 6241787981) (lf 3473719) (lf 47832447049751)) (node (lf 100617059360903) (lf 14564270233) (lf 3342709) (lf 100617059360903)) (node (lf 8855301943827497320616) (lf 1630362445917470762) (lf 16644276344) (lf 8855301943827497320616))) (node (node (lf 13624270987) (lf 4228243487) (lf 16443613405) (lf 16241279054)) (node (lf 7969822190145161576584) (lf 62127843434569) (lf 3293511) (lf 7969822190145161576584)) (node (lf 8560118009301034123400) (lf 1777873) (lf 10470162448) (lf 8560118009301034123400)) (node (lf 8929043885775664726162) (lf 132507057873069) (lf 16643981342) (lf 8929043885775664726162))) (node (node (lf 114908697059465) (lf 14228750536) (lf 3293443) (lf 136354877866086)) (node (lf 88521223381137) (lf 50033618214931) (lf 3178845) (lf 88521223381137)) (node (lf 15906250925) (lf 958565) (lf 133050571571216) (lf 15906250925)) (node (lf 101167352135846) (lf 13577380161132188794928) (lf 16241680498) (lf 101167352135846))) (node (node (lf 99516071190675) (lf 14564270279) (lf 3178789) (lf 99516071190675)) (node (lf 1384611) (lf 47834326425623) (lf 3244397) (lf 1384611)) (node (lf 106114751783085) (lf 136905372803303) (lf 136349643374616) (lf 106114751783085)) (node (lf 101717107875993) (lf 134156727894226) (lf 105565330604086) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b60bd817d0bcd 0x19b42a381790a99 0x19be02381648cdb 0x123a275c53109d5) (w 0x14c4254448f8a4e 0x12c623584b08ce3 0x11ec1218469095d 0x19d629385248ce7)) (q (w 0x90c21584ab8956 0x149429385068cef 0x19e61a8836a8a4b 0x178a33dc5310915) (w 0x10a233ec231045e 0x14bc226467f86ee 0x14c4291446d88da 0x1a0e298852e8d03))) (q (q (w 0x16ea342c46709e1 0x1a1e3298617018a 0x1134341c6830a45 0x122a345c67f0d13) (w 0x1a0424c448b8ce2 0x1a060a882208ce3 0x1412346c1310731 0xf84297868f8a62)) (q (w 0x121407e452f889a 0x1a46235847c890b 0x120c22d84a50455 0x5440b9422b81fa) (w 0x120e0a0822488b7 0x47c0f244a582ca 0x19ec28246938146 0x1a560db82208cf7)))) (q (q (q (w 0x88a34bc1790485 0x14e422646998376 0x1134235853a8d37 0x142c23c447d88fa) (w 0x8f42d5469d8922 0x50c0b2469f8bfe 0x1a8e2d285a90d43 0x1a9607c81bb001d)) (q (w 0x110a353c1c30379 0xeec1f346a982ba 0x12de29084b68d57 0x42a356c12106d9) (w 0x174c00746af840a 0x1ace28584c48d63 0x131a35ac1970499 0x119424e46b789c6))) (q (q (w 0x1aee11a85a88d73 0x3a2eac5d5001d 0x171c00745cb8b96 0x1afe29a844c8d7b) (w 0xcbc360c32d04bd 0x1b160af824a8d87 0x82c35746c7888e 0x1b2623384908d5f)) (q (w 0x12a424cc5310931 0x75c23484a08d97 0x149c26946cd88f6 0xc14368c4770d9f) (w 0x1b5629884ce8da7 0x10b418286d78a46 0x1b6e35c84768db3 0x1b761f0846b0a19))))) (q (q (q (q (w 0x8b611682390b55 0x14da2e2c5c5001d 0x113424886df8a16 0x1252370c1670923) (w 0x1b3c261446b88d6 0x1b9615a83050dc7 0x11ea373c17f0495 0x5fc2f2446988d2)) (q (w 0x171c2fe86af0476 0x171e2e9810a88f7 0x8822e9c4b504ad 0x1ba635780f701f2) (w 0x118e07e8463090d 0x169a243c1450449 0x103c21d46eb845e 0x1bbe11d85e68ddb))) (q (q (w 0x1002378c18b048d 0xd441d646f3881e 0x1bde29884c08deb 0x136a37cc2cf0d85) (w 0x1be42dd44db8a5a 0x1bee20784368df3 0x1bf622784530c55 0xad437fc6b308f1)) (q (w 0x123e247849c8e03 0x922381c1910495 0x1c1e0fd870581d6 0x16942f5870101a5) (w 0x1b4e36980d28e13 0x1c2e2d282390bc9 0x1c2c11f82370b51 0x16c437285ae8e17)))) (q (q (q (w 0x1c3e09083708e1b 0x1c4632e82dd0c9d 0x1c4e2d582310b49 0x1c4c119823f0bcd) (w 0x1c561bb83668e27 0x19ce119867301a5 0x131418282b50c65 0x11e4232846709a6)) (q (w 0x119638680d308ee 0x3a262c14f0449 0x173c007470d8b86 0x16f41a485b88b9f) (w 0x1c660e2808a8e2f 0x8fc0b3869d01a5 0x4a607a81288e37 0xfac1f48287072d))) (q (q (w 0x14e627185388e3b 0x88223ec47d01a5 0x119c284471f8356 0x85c099824a8e43) (w 0x1c960bb82428e47 0x144a33dc67b07b9 0x14c428747278a4e 0x1444296849a8a1f)) (q (w 0x1ca6291842e8937 0x88a395c1c30445 0x14a422a472d8346 0x3f4000847f0e5f) (w 0x1cce29685108e63 0x1cd61fa850f0a45 0x13b6288852d09d9 0x115622b84550001)))))) (q (q (q (q (q (w 0x10ba22bc15b048d 0x1232338c1d70ce2 0x7b42bf448d8a5a 0x65c123473783d6) (w 0x178c0f685e68e73 0xd5607d83548e77 0xeca24fc467093d 0xeb201fc03d007e)) (q (w 0x101c221473d8776 0x13023a0c42b0e7f 0x119c25644c18d1e 0x12b6203844088cf) (w 0x90c233c4670a11 0x1a3e20384448a13 0x16aa3a1c3bb0881 0x19ec0b2474583da))) (q (q (w 0x1d1e17a841e8cf7 0x14423a4c1c70889 0x142c27e4511891a 0x127e24f84f089fb) (w 0x13e2285c1430741 0xed439f452d8a5a 0x1d2e0fc82468e7f 0x111a3a6c3e50799)) (q (w 0x149c27d474f876a 0x13ee1f9839d0a26 0x13e2289c38107cd 0xbe4223448d891a) (w 0x1d461ba842e89f3 0x15723a9c4190889 0x5e43aac5f702ee 0x19b43aa475782c2)))) (q (q (q (w 0x1d6636a85048eab 0x13ba3adc1ef0c55 0xbcc12f475d8a4e 0xfac09b83968ebf) (w 0xc7412f439787ce 0x1d8e189842c8ec3 0x75a3b2c2250379 0x10f224fc367093e)) (q (w 0x70c109476786ea 0x10ec09d83948ed3 0x13f41d0476b886e 0x125636e84948edb) (w 0xf7a2b3c567001d 0x1cbc25a46dd8a0a 0x3a25ac2570002 0x4cc10b40ff81fe))) (q (q (w 0x97a10bc24b0492 0x6dc0f3472f859e 0x1dc60fe82488edf 0x97a3b9c391086d) (w 0x9fc1374035806a 0x1dde0db82228eeb 0x10ea3bcc1550449 0x10123bdc4370276)) (q (w 0x1a0c216477d836e 0x136c2994683889a 0x12d226dc44d064e 0x1b6c069477f8526) (w 0x8741fc46db83aa 0x101c214421d8746 0x384124478186ea 0x95c25b84cc8f07))))) (q (q (q (q (w 0xb6c25a44b7858e 0xc6412f44b585be 0xdd41f644cd863e 0x7c4121842f02ea) (w 0x1d8618b87608f0b 0x1d92397c2c90e5d 0xf0c0854765838e 0x10140e38765023a)) (q (w 0xa04171836d07fe 0xd441d6826f04b6 0x1e1e06285e48ecb 0x49c2f785a50eee) (w 0x170c1b583730262 0x242e1876506a2 0x55420b81bc8ecb 0xd443b283ff080a))) (q (q (w 0x100a20bc0090b86 0x149c35f47658346 0x179a24ec1d5093a 0x5340214789849a) (w 0x21c1a2810b00be 0xc407480bb05f6 0x14dc22640438632 0xbee36286ae810f)) (q (w 0x8540e581c30805 0x101c3b2421585f6 0x148c250842d03aa 0x133c26b853109c6) (w 0x17b41328313060a 0x17cc2d2823d0126 0x178c2b481ef082e 0x1286042858685f7)))) (q (q (q (w 0x2e2267c2230bc9 0xeec2fb44a18942 0x10a29bc3770a63 0x10e01880e9042a) (w 0xae416083ed0bed 0x35406d8788842b 0x4e409a82150e12 0x151c01d8049027a)) (q (w 0x8f42f585c30086 0x1d5201dc5e30b4a 0x1cec02486730776 0x3a407585470bce) (w 0xc6401d84a101aa 0x242d280a7013e 0x99417d85e30842 0x105c2f985eb0bda))) (q (q (w 0x10e1df810a8077 0x10ec3bd876b0386 0x10e411286a68273 0x138c279836306ea) (w 0x8562e1830509ae 0x85418d80990ad1 0x4e418485ed04ca 0xffc2018347074e)) (q (w 0x17cc2f185c30822 0xbee2278530842b 0x17ac10a85fb0076 0x34a01dc4170012) (w 0xd8a10ac3030da2 0x1a5218cc4f30a6e 0xe0c1b6441782aa 0x3142d244a1823a))))))) (q (q (q (q (q (q (w 0x105c298c5e50bde 0x1d8409c403b8076 0xbec2fd84110806 0x105e20983fe85f7) (w 0x135a01dc03b074a 0xc141d2c44d0a72 0x14e61d382288a6f 0x179629886a5080a)) (q (w 0x1792299c5330899 0x170c17d403b8076 0xbcc22242fb84ba 0x170c20884030272) (w 0x1df40db85388273 0x46c0ff81e485e7 0x14e619484448823 0x10a25dc4bb04ad))) (q (q (w 0xddc2b485f70822 0xc141b1808d012a 0x6b429384d309de 0xffc2018535068e) (w 0xbcc3858413089a 0x17da021c5a50b86 0xd8c0858377077e 0xffc2018347035a)) (q (w 0x14d429384ef0826 0x1044179870b089a 0x10c18985690146 0xd1c20b40438b86) (w 0xa403043198632 0x114024854701d2 0x1dfc15882b70572 0xc3c18982df0ad2)))) (q (q (q (w 0x131c26b8305060e 0x178c04f831909c6 0x9942f785a50086 0x4e42fd85eb0bda) (w 0xb942f885c10bd2 0xee2f9803b0022 0x105a021c23d0bc5 0xbec01d413986a2)) (q (w 0x1b7c278403b8272 0xddc09cc363089a 0x138c26b42fb8bee 0x27c11e85368633) (w 0x134e3618444898f 0x1272251c4b30945 0x4a226bc09903de 0x13be0ef81e10046))) (q (q (w 0x1c2c11e81b70bc5 0x149e3ae836289e3 0xec29ac3c104bd 0x7c407485688077) (w 0x148c1ee842f0cda 0x11122e1c5e70a0a 0x97c176c2ef05da 0x79201dc03b0782)) (q (w 0xa441d945e58266 0xdb4096843c8d4f 0x4741b646af870e 0x9c13746c5870e) (w 0x1c261b586df86da 0x1a361b5868d06e5 0x79239dc37f086d 0x103c221475583fa))))) (q (q (q (q (w 0x1e2620784408ecb 0x1e223c5c20303c9 0x4c41ca478d8d86 0x1e4604a85688f1f) (w 0x12e412b4793860a 0x12e6361844684af 0x9221bec37d06c5 0x138c26e47958682)) (q (w 0x1e5e04f81d489bb 0x169217dc2fb0be5 0x10414b44f189e2 0x16923ccc3ad0756) (w 0xcb422040438086 0x1b0c220479b8826 0x1e7e13282b08f3b 0x17ea3d0c37f07cd))) (q (q (w 0x4341b247a3881e 0xee01d84b88f4b 0x17ea3d3c0e70b0d 0x151a3c6c78d089e) (w 0x1cc38c47a98092 0xd4e07d83528e33 0x49a0e0c0f90381 0x3ec1ab412781ea)) (q (w 0x6fe07c81be86af 0x5620abc0f702ad 0x3e40de415981ee 0x1eae1208712837b) (w 0xdea33fc44f0cfd 0xd7c205437b86b6 0xd7e1af840c8817 0x44a0d4c0f10351)))) (q (q (q (w 0xd741dc411381de 0x9ae127826a8773 0xd2a1a6c0f30699 0x3cc1a7434b81e6) (w 0xd3e051841081e7 0x1a8a206c1fb08f5 0x8f436d44118e16 0x946128877e88f7)) (q (w 0x225ac2530969 0x1184000445f88be 0x116622c800088c3 0x3f2000c45d0001) (w 0x120407e445d88fe 0x113629d844c81fb 0x11c2239c4e308e5 0x14a427244718966))) (q (q (w 0x120629484bc88ff 0x13da07ec52b01f9 0x148422c44b38a42 0x6281800088b3) (w 0x117a25ec4e1097d 0x138412b445f89c2 0x1226253848884af 0x3a230c4a708c1)) (q (w 0x40c00740f581ea 0x3ee07d800e8207 0x3a07bc0f7001d 0x40400740f981f2) (w 0x129e2d1800e8203 0x3a25fc5d7001d 0x177400744e18bbe 0x13962c2800e89c7)))))) (q (q (q (q (q (w 0x3a27bc5e1001d 0x151400745038bb2 0x1e003810a801f 0x42a005c00b0215) (w 0x9541a6400d801a 0xd2e12a834a8217 0x42a079c25501e5 0xd641a5410b86b2)) (q (w 0x3ce1ac80f284ab 0x95a1a5c2ad0e99 0x178a185c30f0616 0x34415b41e383c6) (w 0x1b3c35980d1860e 0x6f2187c6bf010e 0x38c2c34125824a 0xd6614a879e869b))) (q (q (w 0x104c01d835307fd 0xbb612f82ed04be 0x3e2290c07b0801 0xb8a294c00b000e) (w 0xfaa290c3ff0a42 0x7c4121452b855e 0x15161e284468a77 0x12a22c2c2230e15)) (q (w 0x117c24b45a388da 0x10b436b8302892f 0xc0c04a85a48baf 0xb243c685f68bb3) (w 0xc2c24245dd855a 0x1b0c20984448bbf 0xf141cb45e184be 0x101236bc5f70d47)))) (q (q (q (w 0x105a177c40105de 0xbbc278830f05b2 0x105e13282950b4a 0x15a2278c4f10b09) (w 0x25408685fb0f16 0xd9c21485e3011a 0x9dc13c84c7060a 0xadc203804d096a)) (q (w 0x1a1418c83ff06b2 0x1a6c16c85230d66 0x13c4187846d010e 0x17c420b825f0532) (w 0xa542d283530b82 0x17cc2f685eb04ca 0xd6601d85f50bde 0x1e8c210844f0dad))) (q (q (w 0x177401d835307fe 0x1e1a1acc35905da 0xd64171807b0446 0x16942f782ed04ba) (w 0xd663d482b285db 0xd1220bc3130f09 0xf40ac458581ca 0x17762d1824282b3)) (q (w 0x12ae12184ab085d 0x2c00680070e19 0x1b5e08683708d0b 0x111a36dc40f0889) (w 0x1d362f0870d865e 0xd6615c82cb06b1 0xe64263834f0bc5 0x1a3438482610eea))))) (q (q (q (q (w 0x1d341da839d068e 0x9741768309064a 0x14b414a85a50bda 0x17ac2f084f10a66) (w 0xf9a192c03b0bea 0xc941e2879d0f02 0xcbc3d383450612 0xd6423685230bf6)) (q (w 0xa54278869b0d6e 0x17ac2d2803b0bea 0xc2c2e1477f8bc2 0x42c38484e706ea) (w 0x1d341da839d068e 0x17c42fb8325068a 0xbb41b083f10bd2 0x17ec2f6832f0532))) (q (q (w 0xd64299852d08da 0xa54278869b0d6e 0x17ac2d2803b0bea 0xcbc2a2877f0bc2) (w 0x178419786db0bc2 0x15142fb403b8bde 0x1b0c01d85e1089e 0x17ec36186da8077)) (q (w 0x2642eb403b8076 0x81c10686848617 0x161c17e80ca864b 0x4cc3424359888a) (w 0x92412584450396 0x17ca278c7130d8e 0x1e9c2f345c38d1a 0xf6a2f0c7ab0baf)))) (q (q (q (w 0xc2a2f4c441076a 0x35c10a430b83de 0x97a10ac313012a 0xfca3a6c6c106b2) (w 0xd342b4477f8e66 0x10b23c2c3130f03 0x176436a85230d1e 0x1e141a6856903e2)) (q (w 0x17b416e87a70bce 0xd3601d85f90d82 0x3f607e84f506f5 0xc041ce84fd09a9) (w 0xb7414a82650692 0x17ec1a6874c86f7 0x9942e1434d8bde 0x12410a44f584c2))) (q (q (w 0x1d361a384f48b87 0xd3412f86c10ea5 0x90c23383e0869b 0x1b06197834c88cf) (w 0x1adc1f9874d0569 0x13c435f869b0e4e 0xb242a38049095a 0xd1415c82cb055a)) (q (w 0x17b42d282dd0d82 0xec2fc85eb069a 0x17862f785e1055b 0x179c336853b0ad1) (w 0x14ee06a80e701c6 0x38c2a385c30ad1 0xb742c385c381ca 0x17ac2f085ed0b4a)))))))) (q (q (q (q (q (q (q (w 0xab401d85f90bf6 0x39429d42ad8bde 0xd3419784f08a77 0x1b3c27a830089e3) (w 0xf041e283570d7e 0x17b416e834d0076 0xcbc223803b0bf2 0x17bc2f584f1069a)) (q (w 0x111a278c2ad0612 0xa5426d44f58652 0x17861dd844689b7 0xcd619a833704bd) (w 0x88a280c4630a01 0x66c12546c1838e 0x1d361c183e68337 0x1e161f5828707d1))) (q (q (w 0x99c1828015056d 0x1e1e1a883aa802b 0x10023c5c40b0851 0xa6c158478d882a) (w 0xdd43c5429b853e 0x42c23f836b0a32 0x1212085c3470be6 0x12cc27f429f897a)) (q (w 0x12ce1dd844288ff 0xdb225ec1ab0445 0x1e6227fc3730502 0x14661a88787054e) (w 0x1e7614282890d55 0x16921fdc3fb0445 0x99417d45c38b86 0xc7c3c942fb8be6)))) (q (q (q (w 0x2417147938612 0xd04156479f852e 0x99418042ad89e2 0x17d433c85f289e3) (w 0xacc15a829504ca 0xa1c13e85470092 0x8922a3c2b905a2 0xccc2c347a38296)) (q (w 0x12c429d85868f53 0x161a29dc5f7089a 0xe041aa45878b86 0x170e1dd86ab0f32) (w 0xd142f9828906d5 0xc3c194826104ca 0x17d41ab829509b6 0x9642d282cf0b86))) (q (q (w 0x17bc2f682dd055a 0x92c336430f8bf2 0xae416883df02ea 0xc7c3c883028f57) (w 0xed43d547918612 0x1e443d48447068a 0x1a6c04383190e42 0x1694156830f0bee)) (q (w 0x17e42f785ed05ba 0x17b42f782dd0b0e 0x44a156c5fb0bf2 0x13a40f780970912) (w 0x3cc2178367060a 0x17cc17d837704ca 0xfc42fd839b0cf2 0x19d43ae86cf055a))))) (q (q (q (q (w 0x77a079c5f70d7e 0x42c1ce4113836e 0xb6c13283b5052a 0x1e443c983e70bea) (w 0xc2413f82890f3a 0x19d429687a9068a 0x17ec35f85330d9e 0x17bc2d285ed07e2)) (q (w 0xbee156803b059e 0xea187c7a90689 0xedc25a44898a8e 0x42c12885f5073a) (w 0xb7c132826701e6 0x1e443c9856905b6 0xc2418f827f0512 0xfc42fd85c10be2))) (q (q (w 0x17b4156803b04e6 0x19d436785ef0b4a 0x17dc299852d0d7e 0x1acc244830f05f6) (w 0x16942f682ad010e 0x1c404540f38bde 0x88a038c0bf0182 0x105c3c0410b8e32)) (q (w 0x19d425887a70bce 0x3542fd86bf089a 0xab401d82cf01e6 0x17ec079853b0bda) (w 0x1b1c192824881e7 0x91a16fc5e7055b 0x9c09342fb83fa 0xc1a187c36d06d6)))) (q (q (q (w 0x97a170c2e10136 0xe141b5431f8716 0xdac13f8708882f 0xc8c18d825e8913) (w 0xef61de83e68637 0x111a274c68f07e5 0x14d4223453b8786 0x161e107843c8a8f)) (q (w 0x10e22e0c3cb088d 0x11123c0c41b03ee 0x1c9c1f947918836 0x6d40f347938d7e) (w 0x1eae1a386ae8f3b 0x101c20d83f30d0a 0x1ebe1e084468f5b 0xe1c3d8c2010879))) (q (q (w 0x1ed6099843c8f67 0x1ede1dd838d07d2 0x1d0c0ad841b0d09 0xeb415282a707d6) (w 0xeec3db83ab0f32 0x6760ad819c8e87 0x1ee612d825d0699 0x1eba128c2bf04a1)) (q (w 0x1e623ddc34d0d86 0x1eb41f983c3068e 0x9641c28437080e 0x3cc35f87270f76) (w 0x1eb62f785f905ba 0x1eee2b480990bc5 0x106c21d820903ee 0xd341c886848f7b)))))) (q (q (q (q (q (w 0x78a3dfc3c10786 0x10cc1fb81a303a2 0x78e086808d080e 0xc9c35482910761) (w 0x11043bd83290d0a 0xb743de87bf03c6 0x1eea0f1c37506ce 0x14ea1d8c2010422)) (q (w 0x10f41d886850f52 0x1c9c18381e30f7a 0x1afc18c84dd0eba 0x17cc1aa82650d36) (w 0x17e42f782dd0f5a 0x1cbc35541e381e6 0x78e0f185ec8763 0x1a123d6c2650bd9))) (q (q (w 0x3cc25c83cb0f22 0xe1c1c286c3069a 0x86c267434d81e6 0x101c16e83f70346) (w 0x17e435f8727086e 0x17b407985ef069a 0xdf423f83b8869b 0xe7413c82a107a2)) (q (w 0x1d7429682b106c6 0x1a6c35f85330d6e 0xd342f983490f5a 0x17c40f185f5052a) (w 0x17e42f780f30842 0xa8616e84f083c7 0xa82158c72f0779 0xc642ec434d874a)))) (q (q (q (w 0x17b42b482dd0d36 0x17bc0f183090642 0x110a0f1c0f30bf2 0xaac12f437d8786) (w 0xef63548224873b 0x8821e5c3c70885 0xd1c09c43d18386 0x1ee42f682650a42)) (q (w 0x10dc1c285f306ea 0x78c01d831d081e 0x4dc1ca403b81e6 0x4e6203843881e7) (w 0x1daa0f1c15d02ad 0xfca23fc25b0832 0x106412f435f86be 0x13c63a9825e899f))) (q (q (w 0xd7a2b4c43f086d 0x5c135435f8a36 0x34a00bc3030602 0x10c4290426b813e) (w 0x147612b851c8a37 0x17661b582890d19 0xfda2f8c3190a2d 0x14e629c86a9880e)) (q (w 0x10f23a9c3c70d09 0xf323b5c3870422 0x57411247ad84ba 0x1ef616e83028f77) (w 0xc022f4c4070bd1 0x1a9411147bf85ba 0x1f0e36185468f83 0xf141f384310891))))) (q (q (q (q (w 0xee01d85ea8f8b 0x11123e3c41b0875 0xf1426747c98862 0x114c2eb44cf888a) (w 0xf0422045d78076 0x1f2e049847a8883 0x13423e6c4150889 0x114c16f477f8efe)) (q (w 0xb7c3e285f685bf 0xcfc1a083390ec2 0xf8c12542df8076 0x72c12447cf888e) (w 0xfb40cb8685088a 0x179c2fb86c70f9e 0xb7c2fd8451089e 0xec19c8341067e))) (q (q (w 0x179c2eb82ac85bf 0x110a156c03b08a6 0x1ea415645d782be 0x1adc18c80d0855b) (w 0xa541a4836309e6 0x17e43a182dd0bea 0x17cc176835504ca 0x17ac1ba837f0716)) (q (w 0x17dc2f785a50bda 0x1d4a068c2df055a 0x1cbc1f683e70266 0x10dc21e84190836) (w 0xb7c15685f701a2 0xd141ac872e81a3 0x17ec22785f705be 0x179c3d3803b01a2)))) (q (q (q (w 0xec06885fb08a2 0x5041cf403b8f52 0x8c03c80f481a3 0xb7e0f8860e855b) (w 0x117a176c48b02c9 0x54411243598186 0x3400585c48917 0xbac1ff44f3800e)) (q (w 0x1540b842eb85ea 0x179e1a882ea8b8b 0x1b4a2f6c18b0495 0x1b5439445f3812a) (w 0xeb415482968beb 0x14743c545f78766 0x17e610282488a3b 0x12aa2fdc18f0495))) (q (q (w 0x111a255c17906ee 0xa2412f46d382be 0x1d0e1a885e70912 0x1d4e102820b09e5) (w 0xe7a293c3750a4d 0x13b41f9478b876a 0xfcc24d81d689db 0x10dc21e840703d2)) (q (w 0x4140c0871c8937 0x125624a81668e3b 0x7923d3c07701f1 0x3d40b947a98242) (w 0x4c409347cf81ee 0xeaa093c36b06e6 0xe820f1c3b303c6 0x6941fb43a1891a))))))) (q (q (q (q (q (q (w 0x1f4639983f6891b 0x8923e9c1c70885 0x841b947d5807a 0x4ec1f64021803e) (w 0x1f6601283728faf 0xfd23edc3330b25 0xe2c1f347dd8692 0x1f8620785208fbf)) (q (w 0xdf429447e385d6 0x1f8c21d877b0386 0x103c20083ff00f6 0xeb415483b28fc7) (w 0x114c0bc867a8553 0x12c02785408cf7 0x16bc02385508fcb 0x99415a47e78fca))) (q (q (w 0x1fae16083e08fd3 0x19f633e86ef0bfd 0x1bbe11f823b0b4d 0x6f23f6c04f08f9) (w 0x27c18147ef844a 0xefe1df83ac8fe3 0x16aa3f9c09f08f5 0x13823fac61b009e)) (q (w 0x1a270c00b000e 0x14a23fbc18302fe 0x1af23fcc18302fe 0x169a3fdc00b000e) (w 0x3d40b646bb8d76 0x1ff6005800701ee 0x16043ffc23d0b11 0x7ec12580e11003)))) (q (q (q (w 0x8f411c85fc9007 0x1fee00687fa8bfb 0x8dc3a9817f0bc5 0x1ba211ac1fb046a) (w 0x200c11a840d02fe 0x10e3778042846f 0x1a142f1c15b0449 0x8ec2f187528ddf)) (q (w 0x8d420682370dde 0x82c10281fb1006 0x8de0a48224846b 0x1ff2206c5fd0d75) (w 0x1bbe24385fd801a 0x1a7e34f82330dd5 0x34003800b094d 0x110c17c841e8dd7))) (q (q (w 0x1baa3fec4470ea7 0x10aa401c5a9090e 0x8b440147358e6a 0x1a7c0ff81f50e26) (w 0x342e54803846a 0x172e0a2814f000e 0x1a7c0fa81ff044a 0x200c11986110e26)) (q (w 0x87a11ac235045a 0x9ba401c16d03b2 0x99430e480589fe 0x4b40b648078c46) (w 0x1d4c29d48098266 0x1ddc20f47538786 0x202e223844305f2 0x107a406c4eb06c9))))) (q (q (q (q (w 0xf1c38e44f989f2 0x203e1e183ac8e3b 0xfa2408c72f07d9 0x72406448138776) (w 0x13cc11d8324902b 0xc96106820703fa 0xc9619285e30495 0x994160804b0dc9)) (q (w 0x1c8c192867c8bc7 0xc9611a867d0e56 0xc9619282490cf9 0xf3233ec2930969) (w 0x8f427946e5855e 0x20c06447238dd6 0x2066125869e902f 0x206e305823d0b75))) (q (q (w 0x1b9622186e50889 0x89412481510396 0x5fc0c581830e46 0xc9634f83251032) (w 0x2066010812302e1 0x97a08bc1170b89 0x5c2165c2cb05a2 0x1e9c40ec01d0046)) (q (w 0x1baa40fc1e503be 0xe72410c1870302 0x51c1df42f985f2 0x10ec144878e873b) (w 0x57c0b643bf8872 0xddc1ee478f82ba 0x111a412c1791047 0x160217cc44305f2)))) (q (q (q (w 0xb3c17c4827866a 0x4cc1f742cf878e 0xc743b9843d087e 0xe341e786c30df2) (w 0x1dce10682468df3 0x4cc40884190ef5 0x20a61c6843d071a 0x1112415c41b086d)) (q (w 0x106c415838b104e 0x1f22414c8290dd6 0x1f26414838b104e 0x106c22183c50ec1) (w 0x209c37c86ea904f 0x1f143b046f99052 0xf9414282f88f8b 0x133c1f442f98f8a))) (q (q (w 0x20a43e2828505f2 0x160217cc6f90f92 0x6c411143e58666 0x70c3788042899f) (w 0xb4c12f46f98356 0x13b6276836285a7 0x111a3e4c143073d 0xea61d488278a32)) (q (w 0x47414b80090fdd 0x10140e383c30dd6 0x96c27f879f07fe 0xd441d482a9075a) (w 0xa5c001826e838f 0xd441d482a9038e 0xafc15d851c838f 0x1b54390852307b6)))))) (q (q (q (q (q (w 0x1594189830109aa 0x4ec16c82f1017a 0x16ec1cc83ff089e 0xb942f383bb0826) (w 0xdd400d80250a6a 0x16b42d8870904de 0x9841a883f10b6a 0x1e1c1da85bf0b5e)) (q (w 0x5d403142a9838e 0xaee0b481630fce 0xad416083ed0b75 0xafe03185410fca) (w 0xc3c178c1ad0f19 0x1adc15f812b0dd6 0x169438582bb0926 0x98401f815302aa))) (q (q (w 0x5043c3815d0b5e 0xa0413e81c70766 0xaa427f810d0506 0xc4c185428186a2) (w 0x1d405e85650577 0x6ec20282d9055a 0x47408c85a703c6 0x16ec375844f025a)) (q (w 0x1e1c0ae83bb082a 0x148420383510766 0x13fc2d88281094e 0x96c13f826d0506) (w 0xd442df81c70552 0x6ee1a887e280eb 0xbc4375407580ea 0xc0a9814d024e)))) (q (q (q (w 0x19e41a883730262 0x48c0ab414d80ea 0x100403d81b1094e 0x1bac0a9c41507fe) (w 0xd441b9813102ba 0x71e0a680750cf2 0xd441b9810902a5 0x129a0a9c14d00ea)) (q (w 0x6e40934125824a 0x4961b98125000a 0x1a6c26e84f5064d 0x1e1c14885bb089e) (w 0x16fc16c870b038e 0x10142d98401081e 0x52c0a68147024a 0xdcc09881530dd6))) (q (q (w 0x49603a867906a2 0x56c09282cf07d5 0x4c40e381530dd6 0x1d433c835106e6) (w 0xc5428f840a824b 0x148c217842b08c6 0x15940f781d30932 0x5840938023017a)) (q (w 0xdcc08685b50b42 0x150205ec5a7089e 0xf6c0ba82c100c6 0x16bc236850507ba) (w 0x169409184a7007e 0x70c0e286bb017a 0x10040d181ad0362 0x113c143828d082a))))) (q (q (q (q (w 0x16ec1cc85d90dd6 0x6ec1dd83c30b7e 0xdcc098837507e2 0xeb41da80750cf2) (w 0x1baa01fc351024a 0x4c40d980bd8786 0xeb403a867906e6 0xfe01f8351024a)) (q (w 0xfc20084150179 0xdcc0988125075a 0xfe1a880750cf2 0x77a03ac3350891) (w 0x86420640bd83fa 0x7cc37386ea824b 0x49e09282390492 0x10f20a3c1f30491))) (q (q (w 0x7e4126414d83fa 0x49c0d8c18302a7 0xb5a092c22d024a 0x1602093c25b04ba) (w 0xd4c20241b381ce 0x6ee0bf82468373 0x7020e3c03d02d9 0x74e0f281df00ee)) (q (w 0x8e409281b30459 0x5c2092c2190e16 0x64437541c7838e 0x4c40b841e3832e) (w 0x514401422d826e 0x91c0fc81f30bfa 0x6be0d782228473 0x88c112814f0f4d)))) (q (q (q (w 0x65c0c884f284db 0xa060af834a84ff 0x14a2141c0e10bf1 0x4243a94291801a) (w 0xafe22788248553 0x1a2a167c2310cf5 0x8c425542d7889e 0x9ae11e826a85e3)) (q (w 0xbc2185c2590b85 0x11bc02842f188a6 0x624125405188b2 0x19e41a886de8313) (w 0xd2e0f98246862b 0xea60fc81f30bf9 0xece0fc81f30d09 0x4a60e080050251))) (q (q (w 0x7940e0c121077d 0xdb427f839887bb 0x112619e824a8817 0x77c00e8077094d) (w 0xc1203bc17103ca 0x3b42a044598bea 0x1040ab44638582 0x1f3a0abc3ad0756)) (q (w 0x60c3fb800b001a 0x3427b446f82fe 0xdca24cc0070016 0x1c0c1d444ab900a) (w 0x6cc0c58325049a 0x13ce3ff81250b52 0x13ca27ac0e70b11 0x1c72279c5ed01ce))))))))) (q (q (q (q (q (q (q (q (w 0x48437883a903fa 0xfaa27bc4f30316 0x1bc41d4815d0686 0x13dc0b684f30bda) (w 0x64417d418b8316 0xa440cb82fa8753 0x1c2c02183a90df2 0x8fc34243a98316)) (q (w 0xea411141e383c6 0x88a1d4c18b0e16 0x13de0c5870b0df2 0x78a28ec1970e95) (w 0x13dc0c58191032e 0x8fc37541e3848e 0x13dc0c580430766 0x14a61e384468a3f))) (q (q (w 0x14d61e384f90795 0x147c38584f70eee 0xea40c5804303f2 0x574110418b83c6) (w 0x2c00680fa83c7 0x6ac14840fb800e 0x13de00680f48753 0x147e2af82c10c7d)) (q (w 0x1c7c2e1c16b048d 0x179e0c182468bb3 0x2543de45ed841a 0x180411e85ae8beb) (w 0x17f61bb842a8bf3 0xea233dc3a90445 0x782345c18f032a 0x1aee0db81130046)))) (q (q (q (w 0x8c08d83a903c1 0xea40fb81de8dbf 0x6d410f46f98dd6 0x62c41087128e3b) (w 0x3fc0da81de8e3f 0x1d2e1b680210276 0x1c3c18982610db1 0x1bac100813b0b7e)) (q (w 0x1014395840706a6 0x129c03c85b10806 0x6dc3b7808d103a 0x5140a8869f0896) (w 0x4942d48713029e 0x1b6611a856503d2 0x2342d8831308b1 0x98437c879d0b7e))) (q (q (w 0xdcc3a58375094e 0x16a4225836d0042 0x8d42b281e9024a 0x51439586ea88b3) (w 0x1d2e38981250b52 0xed41bb83e90b75 0x13f4291839f085e 0x16fc22584d50daa)) (q (w 0x16bc15085b28dab 0x49411185a88543 0x10023c3c1b50ea7 0x48437583530396) (w 0x1a7c0db86d9022a 0x16a4389814502a2 0x80437c46d9824a 0xa8237cc1250b52))))) (q (q (q (q (w 0x1d2c189813b0daa 0x16dc38b86f90b7e 0x50434f817108b2 0x7a42dc814f028a) (w 0xfc41ab82350aca 0x1c4c09285a902a2 0x7643a942a18b62 0x1c4a0ecc69f0542)) (q (w 0x1cd2150c1f91012 0x8942d444598896 0xc4c2d846d5824a 0x57440546f98aca) (w 0x4942d481fd03e6 0x16a40f986eb044a 0xc4c3de4735824a 0x1b640ec85bc8e97))) (q (q (w 0x1c4c24383a883b3 0x88c09285a90e6a 0x5b236cc1250b52 0x1c4c099812d03b2) (w 0x107a0ecc6d903f2 0x1b6637287fd0f5a 0x76419280e70d3d 0x76440081250b52)) (q (w 0x148c0e7880c83b3 0xddc38b842b08b2 0x101c40d85a70896 0x13cc37284150b7a) (w 0x91c0c181bb0e46 0x73e34f804303b2 0x7bc0e7840b0b6d 0xd5c0b585bf0b4e)))) (q (q (q (w 0x1c8c27986e5082a 0x76412381830376 0x4942d481510d3e 0x3ac2b241cf8086) (w 0x4942d48325039e 0x4942d482250d3e 0x1b940a886d4839f 0x60c39181cf0836)) (q (w 0x10c27982470376 0x76409285a90d3e 0x7c00e81e4839f 0xa1c142843c803f) (w 0x116608f8172850b 0x13ce36c815f0ff9 0xea2391c17b0a81 0x47c00f81df045a))) (q (q (w 0x1cd43c384a68e6b 0x53c0a281cf03b2 0x1b5409285a90e26 0x16a43c381ce8e6b) (w 0xce421e4787824a 0x13f41cf83b5088e 0x1b540a081d90a2a 0x1e3409c83f48f1b)) (q (w 0x16a40a885b903b2 0x1c7c27986d5024a 0x77c0b881a30356 0x1e1c253811f003e) (w 0x1cd435685b70e2e 0x16f40a781cf03b2 0x16a4389815106ae 0x77a356c6d5024a)))))) (q (q (q (q (q (w 0xab40dc47178242 0x6dc08981e10242 0x1c4c0a781510d5a 0x73c0ec81250b52) (w 0x115c1d441b98daa 0x1d4c36a81b903b2 0x115e09285a9039e 0x6e40ec87f900ed)) (q (w 0x129c22b811b0356 0x16a40e78753036a 0x7641234077824a 0x178c2d746ad8372) (w 0x16940c585bb0df2 0x6e4345854100ee 0x16dc2d8808d069e 0x7640f2802506e2))) (q (q (w 0x1d4c0da84a70236 0x4dc09285a9039e 0x53203bc4570d5a 0x76403b85bf0f2a) (w 0x6e43568457026e 0x4741d44077839e 0x1b621a7c1e103ca 0x5240aa81b90316)) (q (w 0x73c0d581b700ee 0x1d4c09285a90daa 0x2c405244578842 0x4dc095814d03ca) (w 0x88c17d82490752 0x240a484570b7e 0x1b540dc80770006 0x4942d481d9039e)))) (q (q (q (w 0x2c613285ae80ef 0x9320a6c03f0b71 0x19c20dcc20b01d6 0x73e0f783130132) (w 0x1c005800d0acd 0x2c003850283b3 0x1c07b4457801a 0x1c2e744a7801a)) (q (w 0x1802281c00d0016 0x10e22b3c639021e 0x164a1f1c44307c6 0xe8435045e3818a) (w 0x91a1d0c1250286 0x77c13f43e387c6 0xc3e1bf830e84ff 0x43c1fa851102c5))) (q (q (w 0x69418784bf0692 0x3ec0ba827f039a 0x644342814301ea 0x115c11386bd024a) (w 0x1c27080f70e7a 0x3ec148800d0016 0xf8c203840f0836 0x91c0c887390de2)) (q (w 0x9fe2078438844f 0xf9a187c4330885 0x89c18784470676 0x20441228344861f) (w 0x10dc20c843f0e5e 0x89c18783c50ec2 0x10cc1c584d2848b 0x15ca113c227048a))))) (q (q (q (q (w 0x127a122c09f0126 0x1c272430f821e 0x16021bfc00b001a 0x115e2c583e3818a) (w 0x15b42d480950c29 0x15ac04a8602893f 0x2c0074245848a 0x183c087865e897f)) (q (w 0x138606285bc89a7 0xafa272c09f03ad 0x203a284c1790a12 0x13c38d414b8296) (w 0x123616e848c8a23 0x1da301c23300ed 0x19b43134671847e 0x4cc0cf46858eae))) (q (q (w 0x114c22886688d17 0x164419884cc8d43 0x18409a819e8663 0x17640ef419f80ca) (w 0x6ec0c185030752 0x3b40c445d9848e 0x5140bf88028d5b 0x7e40f985030d7b)) (q (w 0x17e430d85eb0bb2 0x49430986030ce2 0x82410885028bb3 0x1b560db84028bf3) (w 0x190a37cc0cd0b21 0x13fc12f471f818a 0x34606882248e6b 0x1faa39cc0210955)))) (q (q (q (w 0xbbc171475382fa 0x38412542ef880a 0x10161c1881281c3 0xf1c22387850669) (w 0x1e1603e80c8866b 0x18562d8871f0c29 0xd1238fc073019d 0x1e1e19084190596)) (q (w 0x6f2102c2050e09 0xeec1f5407b80f6 0xd442098734837b 0x1e3612285b08e6b) (w 0xeba34ec69d02c9 0xc7a1d7c15b02be 0xc7e1f583ed0792 0xc7c166c2cd05a5))) (q (q (w 0x6640c985c685a7 0x1e7e0e3881e8793 0x1bb413f828901e5 0x6600c845e81e7) (w 0x106c1ca82890875 0xf0439a47818f02 0xee628083b88e6b 0x10f2280c2fd083d)) (q (w 0xc8e10183850646 0x142a3d6c38f04bd 0x7fc060450b852a 0x6a624b81a88f9f) (w 0x1e7a24bc26b0bfd 0x3d40f347e3823e 0xea400680070016 0x18e15c80628fcb))))))) (q (q (q (q (q (q (w 0x93e1278253060d 0x1b6078806d0351 0x15aa078c04908f9 0x15ba0d4c73705be) (w 0x1592129c7370eb6 0x34a16fc2450132 0x1cde04a856b809e 0x1d6e0c2811502e1)) (q (w 0x10ea253c00b094d 0x1992104c41b0412 0x1f923f7c6690776 0x1f960f081ff03ea) (w 0xeb607d84a70759 0x1ff23fbc3830e11 0x88c14881b70f76 0x1fd23ffc109020a))) (q (q (w 0x129c114480182f2 0x111a401c2910453 0xea43f248058f76 0x20362f1858a9017) (w 0x74a407c0c50b15 0x7a40f24813823a 0x190c04f86049037 0x11e436484a4903b)) (q (w 0x78c25344a584d6 0x1eec14841e38442 0x8aa0f1c44703c6 0x1a92115c6450ba2) (w 0x12fa2e8c2230ef2 0x10f225fc007001a 0xcdc2e04645871a 0x1a960628656866f)))) (q (q (q (w 0xd3e40581ff069d 0x184a3f2c1b70fc9 0x4b41b6480b818a 0x1f4c3fe481f8276) (w 0x191610886448fa7 0x208630081ed0c81 0x138a412c0850181 0x20a60058007001a)) (q (w 0x1ee1ff807b0801 0xd52063c0c708bd 0x31437543ff8eca 0x56c253445f8ff6) (w 0x20b606285ae9057 0xbba391c7230b75 0x4240d042ef8522 0x5ec2a8482f820e))) (q (q (w 0x178c2c048318c7a 0x129c2fb48338b16 0x3142b245f781f6 0x3407d82ee906b) (w 0x2c00385d485df 0x9fc0e945d5801a 0x196a41bc11d070e 0x31431a483984ca)) (q (w 0x7dc3e3483b8c26 0x8a61d48228907b 0x1ad2039c0730111 0xa4437946b583f2) (w 0x20fe29d85028de7 0x19ec29ac1090a69 0x20b431a4841844e 0x41c409482d8c26))))) (q (q (q (q (w 0x210e0ca82469027 0x13de005800709ed 0x2102394c46d0e51 0x175c37248418a3a) (w 0x21161bb87288baf 0x7840f2812b0751 0x943ba4847848e 0x212e0af81a09093)) (q (w 0x14ba426c0c50ae9 0x4a40e9484f86ee 0x584342412989de 0xb7e0e682de8d0b) (w 0x14d23a9c4530ea5 0x114c34b4535844e 0x208e22788228d2f 0x1112392c2310e49))) (q (q (w 0x80441b4851865a 0xd761ae83b8906f 0xc3a1dcc4530a11 0x8f4272423b8476) (w 0x13961188696861f 0x2142284c23d0f2d 0x8fc39b46978826 0x1e5e08388368e6f)) (q (w 0xb4a1dcc2310771 0x8fc3f642d38326 0x20de0ae84a68fdb 0x54a417c82f0695) (w 0x13043f44153832a 0x2c42db44c187c2 0x214604a874a8163 0x214e2b180d70a7d)))) (q (q (q (w 0x15e242ac2c10fd1 0x8a242bc6470626 0x51c34a824b02b6 0x208c292867e8453) (w 0x19fe0da80f88a4b 0x17421580ab0851 0x143428384710cea 0x87a02ec2c10fd6)) (q (w 0x172055c1df02d6 0x13ac3d2405d86ee 0x11c60fc881282d7 0x1baa275c14706fd) (w 0x175a283c7fb0bc6 0x1742d7450d883e 0x16fc2db85650a82 0x1763f387230b76))) (q (q (w 0x14922f1c8530b01 0x7e42f34525876a 0x1e96073859a8d2b 0x92427981f90451) (w 0x129a114c1470496 0xea405544f3828a 0x58c40081688157 0x8940a4867a82c7)) (q (w 0x88c0da80f68293 0x37c05b4801844a 0x23c398407d80fa 0x204e132863e81bf) (w 0x1c9611885a30e49 0x19723c5c1410f15 0x204e3de83051026 0x208e2d784db0b71)))))) (q (q (q (q (q (w 0x1d8a351c6a304bd 0x1314400485383e2 0x2166403861a9003 0x149242dc0d50191) (w 0xc242228447080e 0x5cc09984f28a4b 0xe443d844f382e2 0x217e1a484ec90bb)) (q (w 0x129a3c6c2df0f19 0x4d401c41918322 0x100201cc3ed051e 0x100621d877b0ed2) (w 0x18042a487530c15 0x2fc0e4808a8a93 0x94c2ff408b8172 0x72606d853e8173))) (q (q (w 0x158a3b4c8230b65 0x12440b4482381b2 0xaac2954169821e 0x1ec2155c2a7075e) (w 0x36c2a843af871a 0x167a295c61b0b5e 0x1a84313486188a2 0x12742ff46a18dfa)) (q (w 0xccc1f146fd8172 0x1904227863c90c7 0x195c227865290cb 0x16fc22785ba90cf) (w 0x21ae227865a90d3 0x21b622782c10ac1 0x208e2c688230b01 0x21121fec3fd0445)))) (q (q (q (w 0x15c431c860103de 0x13c0b448458c82 0x188c0b485fe90df 0x17120b4c6710fea) (w 0x4b41b841238246 0x21c611b800a8b8b 0x592439c7e702c9 0x21bc2dd4875809e)) (q (w 0x15aa437c65b0c16 0x5f433946cd8d9a 0x7242c048778092 0x6460cb81908393) (w 0x1bca43cc13301e5 0xabc3b246f381f6 0x3e400e8172855f 0x11620b9c1b503ba))) (q (q (w 0x13cc01d4459803a 0x161e190858690f7 0x916122878d0b4d 0x1b23c6c3430495) (w 0xe2c361404d809a 0x1fcc2d7406d886e 0x34a3f9c6330c02 0xd0421d46ff8dfe)) (q (w 0x12437f87e890fb 0x199c31f865d0a3e 0x147e2de855f0c96 0x200a325c04901a5) (w 0x34a37fc18302fe 0x43438d4047808e 0x84c09988108e37 0x84e0e582270832))))) (q (q (q (q (w 0xdd41b4881b08cd 0x1ecc3ba836e86d3 0x13c15a436f870e 0x1a7634e80d28eeb) (w 0x2b23d9c4190e75 0x62035c08f00d6 0xc140eb848500de 0x113418c84a30606)) (q (w 0x66227849d0d36 0x1be1da846d0db9 0xbdc0e280b30111 0x2411180cf019a) (w 0x3a42668344811f 0x19c40bd866e815b 0x77c0b981e48167 0x1b0a0b9c151022a))) (q (q (w 0x16aa0e2c33910ba 0x201a17bc2b70092 0x172a337c2610e1e 0x1c4c0928611097a) (w 0x49430882250d3e 0xc1437182b68b97 0x135435982b48dbb 0xc4c14a86dc89ab)) (q (w 0x18ac02280950c4a 0x13cc2b781510cde 0x8d4150813b0402 0x17642d581250c22) (w 0x454083861f0c3a 0x8d634f87130b96 0xb0402484d5060d 0x19bc313854d05ba)))) (q (q (q (w 0x61c0c2808d0c52 0x1e7c0f28113026e 0x187c2e58115046a 0x49430885d90c3a) (w 0x8d634f87130b56 0x3d2150c11f1001 0x7940f0811f036a 0x172e10081e089ab)) (q (w 0xdba337c12106e5 0x1c343cc436f823a 0x114027887a8d3f 0x9841b588068dbb) (w 0xc6e18d86448dc7 0x1ec421b82130879 0xcfc3e24213871a 0x2162109c2130672))) (q (q (w 0xfcc18383470d5e 0x11d423b87330d9e 0x187416e877b080e 0xb2c2a644758c3e) (w 0x1c3606a80d7068a 0x192c2a682cb0b09 0x11d42c683330e1a 0x1dec20c840f0c52)) (q (w 0x187404a861b0896 0xf0434f44758b56 0x122431183490c4a 0x101c21883f3068e) (w 0x1ef42688733088a 0x1d8436d862905ba 0x25423a83090672 0x11d630f861d0b56)))))))) (q (q (q (q (q (q (q (w 0xa941a280e30b19 0xd2431283c10756 0x1b0c12f82dd09da 0xdd41c8862906aa) (w 0x216423f8407081e 0x1dac3bd843d0c46 0x15bc19082110c8a 0x11d630f861d08ea)) (q (w 0xb2415883830d45 0xec2158c25904ba 0x9843ba42c98f5a 0xec15c86b30763) (w 0x61c355851506e2 0x10141c183f30256 0x1e6c314835505ba 0xac43cc83470592))) (q (q (w 0x18742d5844b0776 0x11d4350861b0c3e 0x109418c87be8563 0xd241f984ed0a2e) (w 0x186c38486e30c46 0x101630f861d05ba 0xe0c311885910bd 0xd5c16e840506ea)) (q (w 0x187412d84130c52 0x11d4350862b0c3e 0x101620382b10c4a 0x13240898691092d) (w 0x31413082f70c22 0xec147854d0096 0x61c09a81330332 0x112c1c788110256)))) (q (q (q (w 0x189414a861d0b56 0x186c30f84070562 0xd1406a8107083e 0x11d435084050e5e) (w 0x1a8c1e2874c851f 0x1014397828f04be 0x2162147c4750d42 0x1112158c26106e2)) (q (w 0xccc2c6428f851e 0x17ca147c28f05ef 0x15bc02580d70562 0x664266803b0a9a) (w 0xfb41e2812b030e 0x18742d5844b07ce 0xc2423a86a10c36 0x18a2025c28f067e))) (q (q (w 0x18941a9837b05d6 0xe5c35181bd076a 0xe0c1c781370c46 0xa3c184833f0096) (w 0x187c30e84750d42 0x1b04222404b8c36 0x8943608836851f 0x16341998447088a)) (q (w 0x187c02580c50c22 0xccc0f1404b8b56 0x12c229868683c7 0x39401c41e383c6) (w 0xd141c5827101c6 0x3d4397825f09fe 0x1c00584190ec2 0xf1c07d8499001a))))) (q (q (q (q (w 0x12c22881e3078a 0x361998445088e 0x197a01cc31b0425 0x13ec12d83490fee) (w 0xfc416e8357083e 0x190414a864d080e 0x44c252860e81eb 0x1f9c06d83a10c32)) (q (w 0x4cc0cc803b0ac2 0x20440ba812b030e 0x19ac209825f071e 0x16fc320829501ea) (w 0xe432687ef0cae 0x114422583c50776 0x111422383b508a6 0x196c1c3870881eb))) (q (q (w 0x96414a84fb0692 0xed41e6866106ae 0x199c16e863d020a 0x17c418340fb8c92) (w 0xdc41a3826107e6 0x78e21e812d0d5e 0x9ac06286dd0c2d 0x99418384d90d22)) (q (w 0x15ec06c81e30cb6 0x182c108812d013e 0x97c1c887b1087a 0xb7407d83c10ec2) (w 0x192436d84190cce 0x16ec35086530c7a 0x1114203800d01ea 0x12c229844b088e)))) (q (q (q (w 0xc84322400d8666 0xcfc3da40f58426 0x3ee1c683e707d2 0x25418386d10c95) (w 0x38c072857f0ac2 0x1224130834501aa 0xd2432f838106d6 0x97c16e835709f6)) (q (w 0x19ac397839b052a 0x195c2df86410a8a 0x107432687ef0cd2 0x1114203841b082a) (w 0xccc0068447076a 0x12c22984510896 0x78e3c88502801b 0x111c19d87df0d85))) (q (q (w 0x1b621f806c8427 0xe41bf42718672 0xf1c1e284450836 0x84c13888610426) (w 0x1b40f1403990c2 0xf141e380f50ec2 0x3401c804a80db 0x12c229800d0b36)) (q (w 0xe61538296801b 0x112c02487010c95 0x15bc04c85fe8097 0x2e60d480b88133) (w 0xaca0d4c0d90e6d 0x1b3c35983030cfa 0x11dc23c826704c6 0x12422580d30096)))))) (q (q (q (q (q (w 0x84e04a804a83c7 0xfba133c72f0f41 0x99410942718ad2 0x1abc3db83568427) (w 0x12e214bc38d0df6 0x1ecc13342a7878e 0x106c14b8503078e 0x1cac21d42678e76)) (q (w 0xb7418342978836 0xbae30182348563 0x1e6206ec0dd0e49 0x163a152c3ab054a) (w 0xf1c21b838b00ea 0x1d61d7883d0a06 0xb4c2f580dd0aa1 0xa741ae42d3873a))) (q (q (w 0x50c3e4829d8746 0x50e09285330a5a 0x17ac0c083350b1d 0xb4c31d83490286) (w 0x13ba0a1c5cd079e 0xfd413881a30866 0x15443938193059a 0x18ec1a480dd0d7e)) (q (w 0x8c41e3844705a6 0x50c30984870bd6 0x106420783550c7e 0x140c31c8075080e) (w 0x111a06ec3af107a 0x140a0a1c3c70556 0xe2c1d7883d054e 0x186c06e81e9087a)))) (q (q (q (w 0x74a06ec00d04ce 0x1afc3ae8365021a 0x18fc1a48613024a 0xfd439386be8303) (w 0x13bc2f581a30462 0x18ec1a48181090e 0xdd41c5825f0286 0x3742b88203087a)) (q (w 0xebc41e85030c72 0x103c31f8419080e 0x34133861b00ea 0x127417f863280eb) (w 0x10ec1ba81e906c6 0x101c35f875d086e 0x18e40d283f507f2 0x180411786bf0e4e))) (q (q (w 0x3413380750c36 0x18cc16e863481bb 0x8bc00684070f26 0x18fc30d80750c02) (w 0x8943c584428287 0x18fc06e86130286 0x180411785330a5a 0x37600680750c36)) (q (w 0x103c20083cb0bf1 0x37203ac0750dda 0xd4c03a863f0692 0x1d613386390736) (w 0xeac0208039088d 0x1d431d83bb0e7a 0x1d431d83bb07fe 0xef4281403984ce))))) (q (q (q (q (w 0x177406c85ae8083 0x11fc32040758462 0x37631e8639109e 0x18fc16e84ad0f25) (w 0xf7c1da86970287 0x1c241a380870e42 0xcfc19d82b901ba 0xb4431986350c7a)) (q (w 0x11b428241818596 0x6041ba852e8327 0x18e20c0c63d0572 0x50c1ab8349103e) (w 0xf3431d86970c7e 0x97431986350bb2 0x10aa117c10510ca 0x108c3c942678bd2))) (q (q (w 0x98431f87bf05ba 0x1c241b88315068e 0x1c8413383770c72 0x1afc04383190cea) (w 0x4b411786330d36 0xcec15c81e90276 0x96c31a85d90c7a 0x18e2117c8650c82)) (q (w 0xc4c1b8803b05e2 0x15c4137817101b2 0x186c018802b00be 0x16bc319824d027e) (w 0x17e0ba81808057 0x176431e83430056 0x2194320812704b6 0x20942c7402b845e)))) (q (q (q (w 0x9c606c82678ae2 0x45430081cf04cd 0xddc23381790bd6 0x4bc138810d0c72) (w 0x1394365830e839f 0x46408e803b0c02 0x93430d8271039e 0x16bc086812f0256)) (q (w 0xcfc1a182b90056 0x190431985d90c7a 0x17a015c22f10ca 0x15c202fc8650bb2) (w 0x4fc30d803103e2 0x19041a1805f049a 0xec0bc80dc80bf 0x186c410811d022a))) (q (q (w 0xac02f812b049a 0x18f419f83430572 0x8bc43281270bb2 0xec0bc81808057) (w 0x176431e88210f3e 0x186c0988865024e 0x8bc0158137049a 0x5e4233405f8686)) (q (w 0x15c404080c081bb 0x11dc33a842f0626 0x173c022860104d6 0x71c0b881230f3e) (w 0x9c402f80dd0bd6 0xe4c09b824d0c36 0xac1ba8131027a 0xcfc1a182b9045e))))))) (q (q (q (q (q (q (w 0x16bc31985d90c7a 0x2194320812704b6 0x1c2413e836a8057 0xb74347879280bf) (w 0xcec3a740818c7e 0x18ec299852d01a2 0x1764416834710ca 0x3441a8808081a3)) (q (w 0x18cc31a85d9068e 0x119a040c33b10ca 0x14ac30d83691042 0x93440c80250cda) (w 0x4dc40f826f0596 0xa1c1cc868d0056 0x18f4040805f06ea 0xd0c15c88650bb2))) (q (q (w 0x21942ec852e8057 0xac31c83770572 0x186a040c6410c7a 0xd240a140d18496) (w 0xf6c34b83b50c7e 0x176431d80870e42 0xae443286330c6a 0xac31c83770676)) (q (w 0x37616586410c7a 0xa941da819307b5 0xae443285d901ba 0x18f4015863906ee) (w 0x5f406840dd8c82 0x2040ba80dd0aa2 0x1e7a040c63d0686 0x7a4410850502d6)))) (q (q (q (w 0x14ac0be846707c2 0x21942ec878d0c36 0xac31c83770572 0x2041a386410c7a) (w 0x5d429740dd8aa2 0xae443285d901ba 0x190431e863906ee 0x20c442740dd8056)) (q (w 0x21942ec80dd0076 0x190431e86390572 0xed43cd40dd8056 0xb2c043872107b6) (w 0xddc040835501ba 0x18f415c802b0c72 0xae43286410bb2 0x7c4072824d0c35))) (q (q (w 0xc4c394858f03d2 0xd62040c5d90c66 0x1214086871504d2 0x18dc0f488210f3e) (w 0x5d432085cd0c5a 0x18cc31a87410bd6 0x19d432083770b5e 0xed42ec86bf0eba)) (q (w 0x2042b880e901a2 0x346320817506ee 0x7ec3008567061d 0x5e430d824d03d2) (w 0x2042b880e901a2 0x21c35c872107b6 0x16bc31985d90d7e 0x19041bb836102ea))))) (q (q (q (q (w 0x376076824a81a3 0x4843008821061d 0x2841a74127821a 0x27c2ef8018825f) (w 0x15c409786011042 0xe7c1e983b70102 0x5140a880f70c76 0x18b431b8141029e)) (q (w 0x14cc29686410b9a 0x1ae409384ab068e 0x18cc2d785d90d7e 0x5d40bc85eb0246) (w 0x17ac093816d1016 0x16bc319863502f2 0x176435f86b902ea 0x6406e861a8033))) (q (q (w 0x660ba80d10c72 0x5a040c0e50b1d 0x121412b848105b6 0x5a068c3b708ba) (w 0x5e2e68637053e 0x5c16e88270c7d 0x18dc21380d10c76 0x18cc31a85cd0c5a)) (q (w 0xed432083790c72 0xc241998344802f 0x5c2c7873f085a 0x19d439083e107be) (w 0x1a6c35f80870632 0x148200bc6410bb2 0xd4428c832d087e 0x219400b863c81a3)))) (q (q (q (w 0x219400c80810056 0xccc2c740178c7a 0x48e292834481ef 0x64040801701ee) (w 0xac43286410c7a 0x101c36a880a802f 0x131c33a86010852 0xb642d785d90d7e)) (q (w 0x18d431982dd0c7e 0x15c43f286008033 0x2060468095013e 0x62093c8210c35) (w 0x190413b827904ea 0x18040d184d68033 0xd1417a86d50806 0x3142c7861301ca))) (q (q (w 0x18fc16c85af0bb2 0x4be31a863305ba 0x21140f786d7061d 0x19042b883130c02) (w 0xd141448777027b 0x163c130861301ca 0xc6435c8305018a 0x18d42ec869b0d7e)) (q (w 0x15c404a86410626 0x4bc12f85af0c66 0x12dc14c80ad0ae2 0xb7416d863f0032) (w 0x18cc31a862d0c6e 0xc0a00cc05b0c82 0x132a097c313012a 0x27413a82c708aa)))))) (q (q (q (q (w 0xc2418183010136 0x3a405683450532 0x1a6c18c812f0ae2 0x16c00b80f70032) (w 0x176431e85cd0c5a 0x219432085af0c66 0x1ffc04040178056 0x11542e984090c7e)) (q (w 0x18b431b80c50c26 0xb0c32086350b9a 0x1fc43008551058a 0x16bc181809d0136) (w 0x4343f381668033 0xf643d481e50076 0x1a0c214863903d2 0x1b2435f867505ae))) (q (q (w 0x38c2c7405b810e 0x176400c805a8103 0x16bc3f886010c82 0x663198303011a) (w 0xf7a02dc5d90749 0xed430d809b82fa 0x21c39084470e0e 0x1fc400c86010bb2)) (q (w 0x15442d7863300b6 0xc2404083448033 0x1a0a00cc0f70032 0x2d43c18777024e) (w 0x176422280cb080e 0xd1418480e30c82 0x6416e863f01c6 0x20b42c786350c66)))) (q (q (q (w 0x219431e857101ee 0x1d4200bc0170056 0x1ddc300813d03de 0x1d2c182863f04c2) (w 0x1afc18c86750d72 0xc4c04a883b0d36 0x176431e80170152 0x19042d786330c6a)) (q (w 0x8b41b6401790ca 0x112200cc40b0e72 0x103c1be86db0bae 0x3410682070a06) (w 0x35c23e402b802e 0x63c01d85510fce 0x5c202dc5af02fe 0x16c281408188de))) (w 0x924125820d040e 0x176404a858f01ce 0x16e00b85af0c66 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,98967590600839),(5,98967590600843),(6,1572993),(7,657604719695413264),(10,103375480398456633684475911),(11,16644964430),(12,9150666051479267565734),(15,101167351849095),(16,127008760782983),(21,1094506663262560334),(26,954875282531164297),(28,1121528812863488078),(29,11677450286),(31,133606435250206),(32,1098981125496569934),(33,12215238719),(35,86440483710397902728904721),(37,319412711566921236721759862801),(38,34457300741850042254745615),(40,193138595101796551330933891078),(45,1080970022031573017),(46,41210936217135631026578866326718382110),(47,127558852821201),(49,792713258540793937),(53,84628054252200188509888531),(54,136905372835918),(55,8744333213818407075888),(56,534854176828936409132123234440),(57,954862089062776981),(58,38688504212508397606920217),(59,516126),(61,9003105606937009897652),(62,55616380669045303061651592),(64,869293695874416782),(67,28455206974),(69,534854175943384603354314457224),(71,990911227583766667),(76,7084369463005371957271),(77,111225898279994890608189457),(85,56524071293059089365827752),(86,990906280922259601),(88,126449676247070),(89,11142342353119804121105),(92,1116998272919207993),(94,1121502422369714342),(99,14942272563558670942214),(104,133606435250397),(110,12953452689),(111,30225580613722890467205126),(112,106114684526745),(120,38688541092472550863323153),(121,9187573055373639614641),(122,16712081577),(124,98416089710726),(125,136905372827817),(126,4132543606553617956898),(127,92918531571846),(128,95117554827398),(129,99515601338502),(133,116560783179925),(137,1094477526137757862),(139,792729753027223687),(145,66498594644981736199217200),(146,516155),(147,1116998272918601785),(148,599232499111769452597506064552),(156,136904768422005),(163,106115154485408),(164,102816619495563),(165,129207784399021),(166,133606165790750),(169,869295344739156113),(171,8707921672960638042284),(172,1053937981860438159),(177,91280983439569653065924646),(180,69520318997290987234385962),(185,71031291813405979881840778),(196,106114617442449),(197,16174817343),(200,1085473625149415595),(201,24764219454),(205,132504104468625),(206,7084346957107501006992),(207,594274090083935937877033230478),(212,86441406191734919298015257),(215,12550840467),(216,869295345141883040),(217,12953329694),(220,106114684625049),(221,106115221545133),(222,132506923434160),(223,1089971177462849682),(224,75264635363083714307678375),(226,136904030216361),(227,96768768655499),(228,85771571175457),(233,8929061902373466046630),(236,810742502202212376),(241,1438534193373747087538726846494068736870498321),(258,12953493657),(260,136903694655641),(265,2616685880816246684497767542497297),(266,299607786669183913019509448718),(267,9150454355355659141272),(270,916185041101089603360561643579),(275,16712081601),(276,74962256307210817644191904),(277,704570),(282,12885426239),(283,12550774923),(284,869297544702066863),(285,31435871654542306642878486),(290,12215058455),(295,188022327369750),(296,18777373906752779452688152241375428614),(297,1116998270905163831),(298,194620672491619),(310,102816082485382),(319,136905507012792),(320,130307833077937),(321,106115020071065),(322,136903225057464),(327,14765482165),(328,98968060395688),(331,136903694704821),(333,1504253408134668358),(334,109411919236747641082953762),(336,102816619552935),(340,136355684114605),(342,116009685147786),(343,136905506922701),(344,12618090910408099020822),(349,38690090862199362336251929),(351,111225640025577860217970735),(356,1085496717041303721),(357,14228791441),(359,34156139369243293977493518),(367,83568722632727),(368,12618090908207934595091),(373,1572927),(374,11843088944889862635534),(375,133602743779496),(377,8966185102141239550135),(379,14832631872),(380,136905372303390),(381,136902151168176),(389,1090003616747094217),(391,11437373169657520111647),(396,3514711),(399,9187564032779745624237),(401,1121523314298642585),(402,102816552321087),(408,121510598746198),(411,13758734493),(421,106115154485424),(422,316947410474810426097557692478),(425,15705358563),(426,16242229475),(427,16242262243),(431,120906233092572646319226962),(439,9187519004478375534726),(446,16376488109),(447,98967590600860),(466,23019388990),(468,842273747646120104),(470,1062978716756705448),(472,12323321301549594304543),(473,7121276478999942758446),(476,299615645646426766220542205984),(479,9187577558973266985127),(484,1085466478122246230),(488,102816753819818),(494,75264635363083714307678358),(497,10469728315),(498,1810462),(509,134706483716283),(510,133605898215611),(517,9150666051479267508390),(518,12483739711),(520,91280762353385084899541006),(523,1121523315976511686),(544,134156190974157),(550,28992077886),(554,1751936541212688390),(555,12483526747),(556,824254950485975175),(557,1058448728514674830),(559,837768498281513051),(560,1842008533760098310),(561,7121168354119737008158),(562,26599319825859696295854094),(564,3514655),(565,3547439),(566,27717009470),(568,8929264569304701395113),(569,3514649),(573,16926990841650492131688462),(574,4722645723640808783886),(577,1531947),(579,12550791341),(580,127558852821209),(581,15772115119),(582,111829918476942290041921591),(583,2548015),(584,20335034430),(586,2596428235151315378489095767769102),(589,41376927422658410936198717563786805270),(590,4722645736836559159318),(591,102264782405655),(592,1085494518957400233),(593,3547447),(595,98967590625448),(597,127008760971398),(600,3547457),(601,16376537323),(602,247615514129579597174357114886),(605,15052993570294320398402),(606,12550856885),(607,810742502202146832),(608,2596428235152164041324071425015822),(610,12550791307),(614,14564294809),(615,16308986037),(617,9150620988537844391975),(618,6899911046515867697290),(621,38689574245281106435366974),(622,3514715),(624,133048558116923),(625,1080944184179867760),(626,11806425149669892284448),(628,1666452816124461138),(629,7121267465752971313308),(632,136903963279560),(633,6899915548466227757198),(634,106115087212598),(635,98967590600871),(636,1117027414004564148),(638,3481963),(640,1117027414004105365),(641,98967590600782),(643,837768498281513116),(644,11437373169657520209951),(645,109411771653779054783848495),(646,74962330121231251912687793),(647,3383667),(648,23878056036510077672480790),(649,1085497268072218825),(653,9187573051525080752340),(654,132504104657065),(655,599235523049451785730717384726),(656,134156727894228),(659,1896143543140630598),(660,16175038637),(661,105562780581921),(662,3416427),(664,12483674158),(665,27918336062),(666,133057081778349),(667,4722762847470307754006),(668,1666395090287476786),(669,15772385453),(674,16175038669),(675,129207381950664),(676,111230030661435568656228406),(691,1035927975088218151),(693,86441110967258649668608022),(707,136904768495769),(721,21542993982),(736,14765629613),(737,869295894897713319),(738,1044962120432033961),(739,98967590600790),(741,1121496924475957398),(744,133606434889862),(746,98967590600794),(748,639039),(750,4722659250934043246624),(752,16175161564),(753,85772108693537),(754,824256049930616982),(755,106115221545129),(758,136902151102633),(761,217903743633626957657296543758),(762,103367400738063698075312153),(763,1058444880022667402),(764,1121498023584800846),(765,106114483224721),(766,113643749955257346237980728),(778,1523798),(802,1121528812863299737),(805,86441110967250403264217105),(823,1040455772025577647),(824,516143),(825,316932297167877614730114940942),(826,3449209),(827,2596448045819606860651415803920416),(828,1094503917638443206),(829,102816619528360),(830,2028466291749516073564784185065478),(831,842273747645841542),(832,129205167079599),(833,4722911482202137542712),(834,1080969473349263407),(836,25301090366),(837,8855301948225745174700),(838,9150666051479267770566),(839,1802357),(840,3547423),(841,828762948495417479),(842,106115154436265),(844,16308986003),(845,28723642430),(846,153519073715405641344901890062),(850,136347495391263),(851,129207784259659),(852,1666466560019677234),(853,132506923630800),(854,12953444497),(855,1121523315976634537),(856,80273610948694),(857,3481935),(858,1085473625350676640),(859,3514703),(861,1094477526137757831),(862,7121285487299313131693),(863,28186771518),(865,1810632),(866,1121523315976364201),(867,120959232483488),(868,3481903),(870,1602463880180344178788912194641942),(871,3449175),(873,14765400237),(874,1099011913835569335),(876,9150675063626861543596),(877,16712098012),(878,463045494153464906920055005199),(879,6899911046515666509959),(880,4722645732437975678990),(881,8560307169275436130368),(882,134156526633132),(883,106114617548960),(884,869297544836251801),(885,98967590600734),(886,136905506881720),(887,842272098177376424),(888,132504104665263),(889,1121529909959033000),(890,1094504467595583658),(891,3383631),(892,14765260886),(893,136905507012824),(894,5030513005692433030324455572127766),(895,869297544500748463),(897,132504104575136),(898,12953518233),(899,12953510041),(900,127558852821192),(901,12483674175),(903,1044962120432017583),(904,1089997560506671187),(907,1040432681274720431),(908,116560246309013),(909,50474424068028620913950734),(910,102816619511955),(911,120958292828307),(912,3481969),(913,1080943078694838302),(917,12550873269),(918,1531955),(919,16174973137),(920,450396248902615046),(921,3416435),(922,9039999101135031689382),(923,86441406191725022686732313),(924,127008760971407),(929,1094503917571219660),(930,864757652734271518),(931,1117027414004408500),(932,14765433011),(933,103367622207080622914215958),(937,13577312602188029632529),(938,1121502422369616022),(939,1080943079768596527),(940,3023191),(941,824254950418817166),(942,3449191),(943,121510599164104),(944,16711885004),(945,113643749955257344492765209),(946,16712098028),(947,136903694680169),(948,8633652737831411892254),(949,1121523315305160857),(950,1914089222441615402),(951,1094477526070509718),(952,136902151168160),(953,136902151110825),(955,16308986039),(956,15772115083),(957,136905573990569),(958,1094498968359362743),(959,1544798451580813394),(960,75264487744095128357609640),(961,106115221397657),(962,87971467567251),(963,9187582051573080203409),(964,136905507045596),(967,130303873360038),(968,16711909557),(969,4722888963654916128830),(970,14564204728),(971,1121523313292009641),(973,16309387477),(974,842273746773524627),(977,15772115117),(978,131954348662896),(979,98416425255046),(981,1121523315305160803),(982,1085495617529675945),(983,15772385485),(984,1121523865061089449),(988,117109666349102),(989,15906332845),(990,12618090910408166268950),(991,12618090910408166268998),(992,133603213262982),(993,15772319944),(995,136903694680245),(997,16926990841650492131713038),(998,16309256373),(999,65288746528717261354729608),(1000,1878064824006098994),(1001,136355684122803),(1002,12550529163),(1003,1085481871822160041),(1004,1040455769877831815),(1005,1810522),(1006,13651113095330943262770),(1008,136905506963668),(1009,828762948562706567),(1011,9664061455),(1012,12322888959833724805134),(1013,111225898279992691517685777),(1014,4722722293080878473238),(1017,6714966154390892969998),(1018,105557411618831),(1020,7121253958802984001682),(1021,837768498281513018),(1022,136355684122804),(1023,136351992701101),(1024,102816619552902),(1025,102816418201768),(1026,14765482157),(1028,101716571013289),(1030,12483526687),(1031,102265051111455),(1032,132506722140336),(1033,103372086837060417840930838),(1034,101716973584541),(1035,99516541018265),(1038,100061598179351),(1041,105563586494497),(1044,1080962878159519856),(1045,98967926169768),(1046,1523790),(1047,8855306450726129352848),(1049,1523868),(1050,83568991100952),(1051,130304208887976),(1052,8855473044873370263623),(1054,136903694672053),(1055,1058466870792093774),(1056,1090003613928349879),(1057,106115221495953),(1059,7121285486749557293206),(1060,14564253847),(1061,8855504605810728960144),(1062,83566843387928),(1063,38690090848697359413002288),(1064,103367622207080622914265113),(1065,113643749955257344492838937),(1066,100949475365900790123339790),(1067,1053925883809448025),(1068,126456722677824),(1069,10537304097),(1073,14831804475),(1075,136355549028442),(1076,136355549028382),(1077,1080990363064148070),(1078,9150233649832362909775),(1079,4868347812305319840068884136058922),(1080,102816418168971),(1081,11142481972954992599082),(1082,91276814245717717129969695),(1083,2596428227594975576545057208188945),(1084,9187573055373639557289),(1086,136905573728417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1404832,get4 s1404832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1404832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c02d85870ae1 0x8840a285ea813b 0x127418781a30ace 0x80c2fc8601013e) (w 0x16bc190843d03d2 0x18cc2ec844d0946 0x68c0f585088153 0x15c43bb82230c02)) (q (w 0x128c04e861b0152 0x5c2d785d9089a 0x9fa05ac633105a 0xae00b80b50056) (w 0x111a05ac7950879 0x56c0ae824b067a 0x8341038503044a 0x14207bc00d016a))) (q (q (w 0x90c061826902fa 0x36418380d309ca 0x2a42b84051812a 0x173431681e900a2) (w 0x1a4425885af0c6a 0x18e434d8319089a 0x15c2028c5d90c66 0xc2419087bd012a)) (q (w 0x2a4028843c8153 0x1a6c18c809d0c36 0xac31f82dd01ee 0x18cc31a85d90c7a) (w 0xae41680170b5e 0xdc41a3810d0935 0xd1c1b6405186d6 0x1ccc18783f3021a)))) (q (q (q (w 0xc1c26c84d10946 0x101c04f805104c2 0xc8410184370c02 0xb740f485af0bb2) (w 0x14631a86330c7e 0xdac13083a5060d 0xd1c3c9409d8c66 0x27631f8407013a)) (q (w 0x27421b83a50151 0xb740288571012a 0x18d42ec863f01ee 0x20b400b85af0c66) (w 0x3342c740518056 0x14437d83410672 0x1dfc0544051802e 0x9fc31f409d85ba))) (q (q (w 0x12242038347013a 0xac028843d0872 0x5c2d786330c6a 0x7ac02d861a8057) (w 0x18cc04a85d9093a 0x92400640518b5e 0x15c41a0805100b7 0x180420181a30642)) (q (w 0xac218882d0daa 0x1bb441683fd002e 0xc5c28d4051802e 0x2a606a8344813b) (w 0x5c028809d0dd9 0x170428140518056 0xe141c386c309e2 0x111a04ec02b002e))))) (q (q (q (q (w 0x1bfc061c33d1096 0x91c12480ed026e 0x18e41a48793001a 0x1764203841b013a) (w 0xb74015882d002e 0x18d431980510c7e 0xce422240f78c76 0x3de00b80f70876)) (q (w 0x10ec19c84410ec1 0x140c1c887c2825f 0x52c09784190836 0x3dc015882d002e) (w 0x1b0c20d883e827b 0xd541c28387025e 0x5c02880f7027a 0x5e403a40518056))) (q (q (w 0x544006861b0076 0x140c2b883d1040e 0x7a431e837d0bf2 0x10cc09d882d0bb2) (w 0x1d6015801700a2 0x12740d182231059 0x27c02881e90bb2 0x27207bc6330b5e)) (q (w 0x5c07b800d040e 0x81c020409d80a2 0x41af4041801a 0x204c18382e704d2) (w 0x1e4c0d387330632 0x10424e85330d36 0x148431f82dd0692 0x18e41a9839504b6)))) (q (q (q (w 0x18b4300809f013a 0x18cc31a85d90b9a 0x7a441684210b5e 0x5c02884330276) (w 0x603a863b0056 0x17740bc84870bd5 0x186c06c800d03d2 0x140c101857103fa)) (q (w 0x14409d800103ee 0x16bc00b882d0056 0x2012000c63d0bb2 0x1b1a00bc5930666) (w 0x8a2020c33301ce 0xcf440240518ee2 0x14e43b4407580a2 0x16f429982dd0e66))) (q (q (w 0x276175800d0b62 0x594342802d00d1 0x5140ad803b009e 0xbac07c82250282) (w 0x113423586c30292 0x34000833b067a 0x6d40d1809d05d6 0x41400b87770446)) (q (w 0x3de3e88532805b 0x51c3fd413d85ba 0x162c07386e70362 0x496092870b081a) (w 0x6c40a382910d01 0x1d2028c6e700a2 0xcf4223867b0786 0x49434a818b00a2)))))) (q (q (q (q (q (w 0x14427a832480a3 0x1460928077047a 0x6ec34a80ab048d 0x107c09b87b08157) (w 0x111441781a10eee 0x92419e834101da 0x10c0c583b3048e 0x19c4028844b0f72)) (q (w 0x1e8c03a413f824a 0x62c0288043027e 0x39c0a34043824a 0x158c04a864a80a3) (w 0x35407680eb0a7e 0x50e245803a827f 0x57602a802900cd 0x13140ae81af0d61))) (q (q (w 0x4ec03e416b831a 0x9b435884a70062 0x1314112816b090e 0x3540c6815d07da) (w 0x1f630a82d50b22 0x18720aec0d90b61 0x57606a815d0336 0x66a03ec07d0ae6)) (q (w 0x1f54032416b81aa 0x166032805902fb 0xb5402c802900d1 0x1f406a815d0ae6) (w 0x205c2b940598c2a 0x187406a85b101b2 0x164402c83c902d6 0x92440a859080b3)))) (q (q (q (w 0x654125406581aa 0x3542fd80650b8e 0x1f63b6808680cb 0x1ac20aec85b0b21) (w 0x16c406c85730f0a 0x3542c880650c3a 0x4d43ea806082d7 0x20c16585c702fa)) (q (w 0x5ac11b815d010a 0x15cc2c8861501aa 0x19430e85b101b2 0x4d606a86f88107) (w 0x2fc112815b0d15 0x15400e81350662 0x16406a806100d2 0xb2c04180290c2a))) (q (q (w 0x16c406c8573010a 0x3242c880650c3a 0x892014c59101aa 0x1e0c10580559056) (w 0x187414180e10c2a 0xa42a985b101b6 0x35c2d840598b22 0xa42a980590ae6)) (q (w 0x16610587828053 0x8aa032c72d08f5 0xbb2041c6150432 0x2160bc84e5009e) (w 0xacc064c6b70d35 0x5d41ba867681c3 0x1f209ac3eb07ce 0x15242ff407d852a))))) (q (q (q (q (w 0x924099882a82b7 0x99429b415d8496 0x1ac009873082d7 0x19ca009c0d3015e) (w 0x32035c0b9048a 0x4cc41440af8f4a 0x1114124824b0396 0x166c00683330082)) (q (w 0xc4c34140af815e 0x5fe2e1871c82fb 0x1bba0c0c0031001 0x6d40d587f90d2a) (w 0x63615082eb03ce 0x7e43fe87bb1051 0x6d43fc876f048e 0xa843aa82a10356))) (q (q (w 0x69e0c084d48337 0x13f41a4829d073d 0xd5c01080870cb6 0x8940a081510cc2) (w 0x63433385db09e6 0x6040da84e30356 0x1dbc0d3819b001a 0x7fc41440218542)) (q (w 0x840f3418183ea 0x11a400940218542 0xbac06c869b08e6 0x19642ed862f0b76) (w 0x1922009c627001a 0x7a404680130626 0x15ec33481f90042 0x60639581811052)))) (q (q (q (w 0x6040fb82011051 0x6360ed821e8303 0x6060c081450042 0x48415683530ef9) (w 0x66e0a781510226 0x69e010801d04d9 0xc4c31381f10025 0x28c009c57b0c92)) (q (w 0x6d40d587a70ff2 0x19a4046817103be 0x69c0108181029e 0x5fc00941a7844a) (w 0x69c08f84e30142 0x6040a78669011a 0xd8a009c2250042 0x5ac3ae83090ece))) (q (q (w 0x28613283490d7e 0x1aec0cd871d09c5 0x12aa08fc1810042 0x28432d81210fb2) (w 0x604010808d0c7a 0x47c33383570026 0x138a08fc6490cc2 0x840a8871d08b2)) (q (w 0x34175811e8337 0x5fc0ef411f8336 0x60401087a709c6 0x77c2f683a882ff) (w 0x840dd817f0046 0x131408f80130302 0x3417585328027 0x59406987228043))))))) (q (q (q (q (q (q (w 0x2aa011c46b0d22 0x1af40dd40ab83e6 0x12fc0c18238823f 0x3a055c0ab023e) (w 0x158208fc1c70fc6 0x1ccc0f883f50272 0x15641a480210bba 0x1504175855b01b2)) (q (w 0x940b9853d0e1e 0x4dc262800f0d26 0x6d42af811f02ea 0x77c08981e50346) (w 0x9608a854d001a 0xbac06c80df08f9 0x150c2ab80110a82 0x14f42a6800d0a9e))) (q (q (w 0x9b43ce40df808a 0x13cc0a780df001e 0x2ac01281ff1012 0x1aaa007c115020e) (w 0x116a012c1bd026e 0x2ae0a8816f0256 0x1d7a06fc15d0449 0x2de05b80bb0516)) (q (w 0xada05dc3770475 0x36c0234113809e 0x1f6c3c38554808f 0x1ba08fc0d501b6) (w 0x1b0c01584470582 0x3c21e8013063a 0xbac3ad8137030e 0x11640ba882b001a)))) (q (q (q (w 0x7740d587e30102 0x3e0ed867f003e 0x27401d80d50fd9 0x5c00682eb068a) (w 0xd540a58075005a 0xe2c1c280070002 0xa143b0843d0722 0x6ac0db81a304b2)) (q (w 0x3c0ed867f011a 0x16dc05085b8800f 0xbac00685bd0b62 0x35406588228027) (w 0xbac01d80130fda 0x4dc05a4013801a 0x2240094017848e 0xd5c27886c504ba))) (q (q (w 0x4bc20c85468027 0x3d400080170026 0x6d436188050522 0x76c051808d0356) (w 0x1a144394013836e 0x1fac2a0401f85d6 0x4c33f402b8b76 0x16ba003c007001e)) (q (w 0x1a143f380d30056 0x522007c2eb001a 0x3d41484013820a 0x4e00381ab0026) (w 0xae32a87dd0ca1 0x165c2ce87dd0b31 0x8d2037c0210e66 0x1c44181409d8462))))) (q (q (q (q (w 0x1d643a940a182d6 0x193c31c85590f7a 0xaa051c6230cba 0x1aa205ac3f705ba) (w 0xc24282843b0a1e 0x156438880a30ea6 0x188c32d865d0c72 0x33407180888147)) (q (w 0x1c1c0374089819e 0x20dc1ab80a506de 0xc0db81a302aa 0x10640448407088e) (w 0x6d40d58007088a 0x1d40164003844a 0x10f41c887790522 0x6ac00186c3063a))) (q (q (w 0xe0ed8013000e 0x1e095887903a5 0x129a009c2c10569 0x1dc2016c12d0e56) (w 0x51c148407581ce 0x22607681530bf6 0x1782052c18f05f5 0x34e0a380cf867a)) (q (w 0x4e62cf844f0b35 0x5262b880950c65 0x2f4001c00303c9 0x2104416414b83fa) (w 0x55641687770002 0x77a0b5c7ad1021 0x12423240038006 0x804001417384ca)))) (q (q (q (w 0x72c10b411b8236 0x6060e4858c82ff 0xe20c5c18b05d5 0x8fc2b54039844e) (w 0x11e1198046831f 0x1a720cdc45310ed 0x35c10941a7847e 0x3f61ad80fc81af)) (q (w 0x58a0d5c44f109d 0x8f4366409d813a 0x71e03b876882c7 0x8a0e4c00d0df9) (w 0x47c30f40238ce2 0x176434805c823f 0x66a09ac4510269 0x7dc3c0419b81b6))) (q (q (w 0x76e0748786839f 0x5a2042c2330109 0x8d40e44169801a 0x776338886e8393) (w 0x79e18683110975 0xe1412f82af0889 0x1d142d341f5881e 0x10b413d80fc83ef)) (q (w 0x3bc0bc86750856 0x63c0b1867308ee 0x9fa07ec09f009e 0x21b405741fb8b8a) (w 0x1584227855c815f 0x39c09f859083ff 0x2540b9413f8086 0x190c2ba85550c9e)))))) (q (q (q (q (q (w 0x1134348813e82e7 0x39c2c942038086 0x98c15e84b48427 0xa542f981e3002a) (w 0x166410a8313012a 0x16542c8853f0ac6 0x11e436786b30b06 0x3540aa813f08ee)) (q (w 0x6cc07680e701d6 0x78a00ac2130896 0x19642ed8313012a 0x78e22781ff0af6) (w 0x34c29d80250759 0x78c1dd833d0686 0x3b407580d502aa 0x33c05742138366))) (q (q (w 0x84c10ac0ed02aa 0x33e06786488427 0x34c37a81910379 0xc4c1dd81730686) (w 0x84c2ba86530caa 0x55400a8215019e 0x6cc07680eb01aa 0x1c6a00ac44f0896)) (q (w 0x7840ef803b011a 0xd2c3a486f102ea 0xdfa067c44b03e6 0xcf429a80cf0a3a) (w 0xfc40d980e701aa 0x39c227859b002a 0x6cc10180e70b3e 0x39c29f401582aa)))) (q (q (q (w 0x6cc0aa80150092 0x124375401581da 0xec0d88147097e 0x5402181550fce) (w 0x543f3803b0dce 0x540c480cf8086 0x5ce00a814681a7 0x54c0b985fb0dd5)) (q (w 0xec0278015019e 0x33e0aa804301a6 0x13aa069c0150e05 0x62600a80d30d6a) (w 0x1752005c00b0bed 0x1ad40c4805108be 0x14440180d3002a 0x5435a80d30312))) (q (q (w 0x540a380de81a7 0x64600a82488313 0x155432988550c9d 0x7e40c841b38c86) (w 0x1664154800a8323 0x6f60c88015028e 0x1b1c196850d0495 0x62406980150a0e)) (q (w 0x6440de81470736 0xf542854191802a 0x203c2d485bb0822 0x164c0b082950566) (w 0x14b40c480d3019e 0x21c35986c90a66 0x4e42cc804302aa 0x504353413981a6))))) (q (q (q (q (w 0x165c05982b306a2 0x21c0d586c90d66 0x166c22782c102f6 0x10c06980cf0b3e) (w 0x2ce09c819102aa 0x1c8c16081ab0b6d 0x2cc2df85bb029a 0x64402180d302aa)) (q (w 0x2ce29f81390736 0x54c2fd817305dd 0x2ce0c880b3002a 0xec0d886e706fd) (w 0x51c00a80430166 0xbbc28040b3802a 0x92422280cb0266 0x5419980410496))) (q (q (w 0x1dca00ac0b300a2 0x20f421e84bf026e 0x118c29e85f30612 0x112c0fe81550582) (w 0x3b400a870701aa 0x4ac13681a080a3 0xc12388470dbe 0x12fa059c01503fa)) (q (w 0x73c37581d901ae 0x33e1b0801502aa 0x41c00a81fd000d 0x1bb41848304800f) (w 0x7f40f281d3011a 0xf5c0b340d3802a 0x43408a83670076 0x2cc067810701a6)))) (q (q (q (w 0x130c23586cf0eba 0x3b402887e90992 0x554132844b0e0e 0x11c2028c0150ee2) (w 0x540fe838704fe 0x2ce0598597019f 0x7f414884f703bd 0x210c05980d3802a)) (q (w 0x2ce00a81fd01a6 0x6b41b9812f06ad 0xf740e087171092 0x1f1c0e780ed105e) (w 0x7f405981070836 0x33c00340b3802a 0x9340a380d3000f 0x35e17d8014819f))) (q (q (w 0x33e00a81fd019d 0x16e00a81fd00b5 0x7f420d81c1105d 0x1442c84139802a) (w 0x124069811d0b2e 0x4e42c081550a7e 0x14602d80ed01ce 0x5d428880950b21)) (q (w 0x1440dd82470076 0x1c1c07385630b02 0x112c00a81fd02aa 0x1e9402d80d5021a) (w 0x212c3b2405180b6 0x6ec05281d3048e 0x52c0fe8109020a 0x994059405b802a)))))))) (q (q (q (q (q (q (q (w 0x3542c0804b0b22 0x166c29f80cf0582 0x55403a805b0112 0x794046814b017a) (w 0x12e00a81fd00a2 0x73c06981bb0251 0x540fe80f3000e 0x4ac20d805480a3)) (q (w 0x35c0288003077e 0x30a028c01503fa 0x1dc4095812101da 0x14400a81fd0006) (w 0x10c3f386e080a3 0x14c40ba804b01da 0x7f4086824900a2 0x2240d0404b802a))) (q (q (w 0x5402580bd00b6 0x21f2025c051000e 0x6ec06780d30836 0x7f402880070096) (w 0x1e00a82fb002a 0x52025c0c910a9 0xa42003c007044e 0x7bc34140158e92)) (q (w 0x16e09585e480a3 0x1d6002800900ad 0x382044c12d048d 0x7dc2df40a5852a) (w 0x189c0f686688167 0x17f42df40bd8c16 0x16ec05986890b6e 0x1fd43e540c3881a)))) (q (q (q (w 0x33e2d585ff0ade 0x34e08286e90bcd 0x45a06bc12505d5 0x1a242fe40e1830a) (w 0xfac09b83e681e7 0x4861fd8444822f 0x31424e804d08f9 0x20e431e404d8126)) (q (w 0x181c04f85b68127 0x4a601b8070824b 0x21642ff80990175 0x2e431586230c4e) (w 0x1c8c3f384948133 0x16ec03b82b90596 0x88c17e80728177 0x50403e40738196))) (q (q (w 0x4e61bb84c08197 0x1f82052c0a50299 0x1efc1e085bd06a6 0x16cc18483170ec2) (w 0x50c2d441478b62 0x1dc2ee83e302f2 0x1de120800d0b66 0x82c26681290d85)) (q (w 0xcbc1968333020e 0x52e0ed84448253 0x9941a485270985 0x84432781b3087a) (w 0xd5c32186550d5e 0x17042ea41538736 0x111420784f102a6 0x52c2aa80490412))))) (q (q (q (q (w 0xc7a0a5c6350b66 0x3d439785d50da6 0x1b1a07ac4450832 0xc8c327415381d6) (w 0x190c23e804b103a 0x3408f82eb0092 0x14ec328814b02a6 0x3d432986350b66)) (q (w 0x82422281db0aaa 0x6e43a9861e8097 0x1bdc1ba81370a0a 0x1dac10881b3087a) (w 0x1554024804b0baa 0x111407a81db0ca6 0x12e10486350b66 0x20ca07ac10b0181))) (q (q (w 0x1cac02a410b8666 0x15609983e30b16 0xcf419d833300d2 0x5d4370411f8fb6) (w 0x77c034803b021a 0x7408180a700a6 0x1c6403f8061008a 0x47c06080bf00e2)) (q (w 0xcf419d832d0666 0x14e175800d0672 0x11b202ac33300a9 0x2032030c2eb001a) (w 0x12a412181e901ea 0xcf4196858d00c2 0x604175800d0672 0x160402981750666)))) (q (q (q (w 0x4ec40140618666 0xfac1f683c70e56 0x60400682430eae 0x168c175803b03d2) (w 0xbac006833b05ee 0xb407a40698666 0x1a40b8816f028a 0xcb4030810b01ea)) (q (w 0xccc0298339067a 0x115c0c680f4805b 0x740538057007a 0x14c01680750116) (w 0xce419e832d0666 0x218c2c5401d8fb6 0x404401402d8666 0x1f043fe403d8206))) (q (q (w 0x6740348837087a 0xce44018487044a 0xdc0178033051a 0x6bc00e810b0d86) (w 0xbc01b810b007a 0x2da019c01d0d86 0x1c641d481c3014e 0x2443881090446)) (q (w 0xcbc19683330066 0xbc01b810b067a 0x2032004c01d0d86 0x81419e833301be) (w 0x29427c401d8012 0x57c09c84430b6e 0x1c8c16088690b7e 0x16ec107824b0fce)))))) (q (q (q (q (q (w 0x1c0c382803b0a82 0x4a437586e70bf6 0x20c00e85b30b5e 0xcf40048043040a) (w 0x92402a824a8013 0x761998593067a 0xdfc26d87a30b31 0x16442ce82dd0b1e)) (q (w 0xbac0068329005a 0x2032017c333003a 0x1fb42f78033890e 0x190c2ea8575012a) (w 0x3401785b30c6a 0xccc004801d1046 0xd40c28066805f 0x11f402280490aaa))) (q (q (w 0x15d404a87ed0bde 0xcb42d986350c86 0x3419e833b065e 0x2400e882305d6) (w 0x2ac2cc40358666 0x1cdc16e803b09b6 0x16442c785630b3a 0xca4016847d008a)) (q (w 0xd419980091046 0x34175869b08d2 0xfb436c402d803a 0x203409d820102a2) (w 0x41408a81e502da 0x1cdc2b1403780b6 0xec0a4803d8b22 0xb40468245006e)))) (q (q (q (w 0x3419d869b08d2 0x2400e882305d6 0x169a016c02f0666 0x7c40f585bf038a) (w 0x71c16485bb00ee 0x15942d585bd05ba 0xbc01a802d0b62 0x34197832d0652)) (q (w 0xccc004801d1046 0x1fb4019803a805b 0x208c175800d005f 0x186c09a86408067) (w 0x6dc12280330002 0x88c3f08407087e 0xccc411833b0a42 0x74175802d07ca))) (q (q (w 0x144a019c32d0012 0x9140174035878e 0x208c175800d0ffe 0xbc1c286fa805f) (w 0xcc1a980350002 0x1b0c19c833b0666 0x741f282ef0f46 0x2e2017c02d0012)) (q (w 0xbc0f486ed0ffe 0xbbc00e80090672 0xf94199880d005a 0xce207877a805f) (w 0x47417180790edd 0x41437240358daa 0x1ac0674037805e 0xec11187e70346))))) (q (q (q (q (w 0x5ac0ba81870332 0xd4c01a80b9006e 0x34197832d0a42 0x2400e882305d6) (w 0xcc08583e50666 0xd619c802d005e 0x53c07f80e10a7d 0x7240cd80850076)) (q (w 0x88c11281a30282 0x91405c859b0d32 0x43bb882305d6 0x42c01a843f022e) (w 0x74004833b0666 0xb4017803307ca 0x88c40640358672 0x203201bc3e50666))) (q (q (w 0xf941998037036e 0x3440164037805a 0x139404c4053806a 0x12bc2cd848b0076) (w 0x50a02ac0b90106 0x14c02a8469031e 0x401b82450216 0xbc0198035004a)) (q (w 0xce419d802d07ca 0x2400e882305d6 0x1342be40258666 0xb630686550c62) (w 0x3400087ed0285 0xccc00e882305d6 0x1b0a017c009048a 0xcec25984150616)))) (q (q (q (w 0x7ac03b4035804a 0x15942d585a70b76 0x2400e8823005e 0x9425e80350666) (w 0x180403e8608805f 0x1f4c0ea83b50c0a 0xa5c0d1800d0172 0x128c11182250282)) (q (w 0x914175800d089a 0x2400e8339097a 0x94267802f004a 0xb2c05640098216) (w 0x9616a80ac803b 0x62017c3c502d5 0x661a881570232 0x1a6a01ac7610065))) (q (q (w 0x3143028007001a 0x33201bc0d708d2 0x192c2aa805381ca 0x1814003861f01b2) (w 0x35c004882d018a 0x213401b80559066 0xdc04a884c806f 0x95427440378c2a)) (q (w 0xb7406b834d00af 0x16b40f38007001a 0x99402b405b8b6a 0x16c14983270536) (w 0x24063846109ce 0xb742d085ad0b5e 0x159404b80910b66 0x1ccc26e86b70c2a))))))) (q (q (q (q (q (q (w 0x169202bc0070042 0xa8c130850b0cde 0x86c07b405b8536 0x137c02d832b05d2) (w 0x8741a484550b6e 0xe6c14a84db06ae 0x84296873300ae 0x16842d685af01ae)) (q (w 0x342de85b305ba 0x159404b8091000e 0x105a02bc6b70c2a 0x14ec20c825f06ae) (w 0x20f43758445066e 0xc2413080b10f2e 0x1d2c3de83070b7e 0x3434d80570632))) (q (q (w 0x15942de82dd000e 0x2401b85b30b4e 0xde41980d70c2a 0x101c2df81f102f9) (w 0x342d584450db6 0x18542d38565000e 0x15e004803701ae 0x15202dc007042d)) (q (w 0x213402b8615012a 0x15c06b869b08d2 0x39c36d805a80ab 0x15202bc0090f9a) (w 0x20cc01b8057001a 0x15e43b18664806f 0x15d43b1865680ab 0x1e3c01d80550a16)))) (q (q (q (w 0x128c33a81d7021a 0x113435f83b50a5a 0x94c00084470042 0x1b6c294853b080e) (w 0xb7c06b8009088a 0x15c0068615006e 0x20d42ba40559066 0x190406c804c80c3)) (q (w 0x1d8c31585bf0cae 0x93c35f867500c2 0xb7c129869b0632 0x35c1f8868f001a) (w 0xe1c13081fa809b 0x1ec1848353060a 0xc64026840f0ef6 0xb7c0e680d70d36))) (q (q (w 0xf0401a404d801a 0x1eba01ac0090f12 0x3cc2bb40618012 0x30c352817d0af6) (w 0x19e00680d70c2a 0x1a61dd879b0591 0x1a4129868f00cd 0x734026803500c2)) (q (w 0x243e6805505de 0x185401b883300ae 0x17c054816280cf 0x43408c81310076) (w 0x1d0c00c807b0e6a 0x4033803f06a2 0xd4129806100d2 0x15c02a82ef009a))))) (q (q (q (q (w 0x20cc06b80090f9a 0x185401b82df039a 0x18a406c802c8033 0x6942de857d0c7e) (w 0xb600681cd093a 0xdc16f80d704a6 0x111201ac0190c2a 0xd4073824902fe)) (q (w 0xdc0e688330012 0x2c1408344806b 0x11140998435040e 0x39c1258249088e) (w 0x187a005c0090082 0x138201fc57503d6 0xb4399803f091a 0x35c30a82df0042))) (q (q (w 0xd40058019006e 0x2422284071066 0x124029854a8033 0x184c419800908fa) (w 0x127c006861101b2 0x6406b856d0b52 0x11140e5805a8033 0x6407382490016)) (q (w 0x33200cc8330012 0x24419801901c6 0x187c06d85548033 0xce01986f2805b) (w 0x216404987530ab1 0x1d4c2af403584ca 0x49201bc6290cce 0x3dc18381d106ce)))) (q (q (q (w 0x56c01a803705ba 0x1d74390808303b6 0x1afc04380030632 0xbac1ba81310d36) (w 0x10f40008407001a 0x1dac322877b002e 0x2402580190422 0x3c0a180b4806b)) (q (w 0x11a439080a30a3e 0x21c04182450e66 0x4c400180210d36 0x10f41ba8387071a) (w 0xbac006877b080e 0x1c7c0df400f8346 0x354072800f0402 0x2c111877b00e6))) (q (q (w 0x1e444018033006a 0x1ba005c0090032 0x88c0d1825f0f5e 0xe1c1c88419080e) (w 0xac2007c0190012 0xde2d985bd0162 0xfca01fc6dd08f9 0x16f401b82dd0f56)) (q (w 0x1ccc18c803f0b66 0x1dec20380210d36 0x409682eb001a 0xe201bc43d0106) (w 0x4b401b82f9007e 0x3c3d8843d048a 0x1dec00682eb1046 0x1e440198803006a)))))) (q (q (q (q (q (w 0x2e00580090032 0x1112007c20d002d 0xd4a00bc009086a 0x1f8413f812f03ea) (w 0xc640504033881e 0xc34d8083048a 0x20a01ac3870262 0x23c01e40378142)) (q (w 0xa601485b10d62 0x15d42be834d0aed 0x25405881468073 0x45401d80290072) (w 0x172c08d8003036a 0xc6401b808d048a 0xcc004869b08d2 0xbac1848321062e))) (q (q (w 0x5c00c800f001a 0x1d841e083568007 0xd418e80030e12 0xc8400b83170066) (w 0x3c00682eb0612 0x2422380038032 0xc03640178002 0x3c005801701f6)) (q (w 0x6400487911006 0x2e11280188007 0x5e41b883b10b55 0x341ed83df06ea) (w 0x10ac1ba8708801f 0x3433480bd03ba 0x6c09b8062802f 0x1c2439c84ab001e)))) (q (q (q (w 0x11b428280010d1a 0xbac006869b0d6e 0x5e443a85b6801f 0x134c0b4801b857e) (w 0x274086800f0053 0x148c2828001002e 0x1134235801f08da 0x94200bc2eb001a)) (q (w 0xb8408982b50222 0x18843fa86e30c46 0x18742d586290c3e 0x13c2df403381de) (w 0xcc0bc801b02ca 0x274086800f0726 0x1adc23685050002 0x11ac00f869b0632))) (q (q (w 0x3e175800d089a 0x15ec01880e90f9d 0x19242dd86270352 0x96c1728017001e) (w 0x101c20f874705fa 0x111c22283b5074e 0xec00f869b08d2 0x400488030916)) (q (w 0x11ac00581410032 0xc175800d089a 0x78c0bd8668801f 0x7fc43380af034e) (w 0x1f9c011844d10d2 0x35407580ed048a 0x10c0ae80830076 0x2c0a0800f000e))))) (q (q (q (q (w 0x400180190916 0x92407681a0801f 0x77c0144017848e 0xbac04e810d0816) (w 0x7600e857a8037 0x19242dd86270352 0x11a4235801f0036 0x1a6c226803b0a0a)) (q (w 0x5c00682eb08da 0x10740a08151074e 0xf0422282210396 0x41c2238749076a) (w 0xc00c8009001e 0x1f4330400f8002 0xa3c36c40178ca6 0x24001800f0032))) (q (q (w 0x91c1a187d6801f 0x543a4819702ba 0x6411282230012 0x88c00c401b801e) (w 0x191c09e8662803f 0x128440e402380fa 0xb401580f10c9e 0x62c01185b30aaa)) (q (w 0x84399800d06ae 0x18d409e863e8043 0x120c01040238c66 0x68c00a80250046) (w 0xed42a28019003e 0x242228407088e 0x3c0c5801b001a 0x195c4298574802b)))) (q (q (q (w 0x7e00686430c3e 0x198c42b85f50af1 0x8633285b90c8e 0x111c1da80cb0015) (w 0x11b4291801f0042 0x540048445080e 0x6c006869b0632 0x86001800f0316)) (q (w 0x18fc32088510ae1 0x7c01086330b5e 0x1a6c2918319002a 0x101c00d800d08da) (w 0x62c0018009088a 0x2400785e1001e 0x1fd4055803a801f 0xe2433c4015808a))) (q (q (w 0x5200dc26110b2 0x2b42b7401585d6 0x19f415c854d0576 0x32415b82b50026) (w 0x4417182f30bfe 0x1874175800d000a 0x186c2e486210c3e 0x6c2e8825f04e6)) (q (w 0xf0400a862704be 0x104c20384470776 0x6422284151006 0xc3158009001e) (w 0x1894241807c800b 0xbac30f861b000a 0x111c1da8019001a 0x22404040058012))))))))) (q (q (q (q (q (w 0x114027803b0306 0x91c0f480648023 0x34c0c180570bc6 0x111420a88030d5a) (w 0x27c0048019001e 0x65406e40138106 0x43c435869a802b 0x4fc288846909a6)) (q (w 0x4ac124836d01aa 0x5d40998137032e 0x1c041809f0086 0x178c0f4847a8037) (w 0x6c0dc824700ae 0x484111803b0346 0xc02180110026 0x111420a8803002a))) (q (q (w 0x27c0048019001e 0x65c0b540118106 0x104c2238001078a 0x3c22284151006) (w 0x142009c0090032 0x4ec189881110d2 0x16fc0dc82470aca 0x3ac1b6805c8037)) (q (w 0x924090803b01aa 0x4dc0cb81830256 0xc008801b0266 0x20c0218413080e) (w 0x111420a8803002a 0x4c0048019001e 0x164073805a8023 0x111420a88030006)))) (q (q (q (w 0x4e0048019001e 0x4c00380110b11 0xee43bb80b2800f 0x16fc0a685bb0b6e) (w 0xd8400681dc8023 0xddc04f860e8027 0x4c0bc82cf034e 0x9c2e84013809e)) (q (w 0xdd4092867906da 0x560bc82cf034e 0x19a405e80fd0c15 0x13c0068013002a) (w 0x5600e855c8027 0x540bc849102c9 0x13c00980db01b2 0x20c00082eb001a))) (q (q (w 0x48c1bb80ba8027 0x16dc0bc80d5021e 0x5342dd80110b4e 0xe9c00680130b7e) (w 0x50417581510076 0x141cd83bb0782 0x11142038413000e 0xc0078447076a)) (q (w 0x3c3bb80090032 0x4600c82250032 0x27c0b2848f03a9 0x16e4304804f03da) (w 0x1f42aa40138cca 0xb0404d40158ab6 0x104c01784468037 0x2422284151006))))) (q (q (q (w 0x3e200ec019001e 0x16ca00fc14f01c2 0x3a403e80b9010a 0x5e40cf801301aa) (w 0x20c00683b5002e 0x72010c2eb0076 0x111420a88030332 0x8e0048019001e)) (q (w 0x56401180210001 0x104c22382cb003e 0x111420a8803000a 0xc00380110012) (w 0x3c34c800b0282 0x7e00c82230346 0x16cc40e8469008d 0x4c0b2807d0926))) (q (q (w 0x4e041801502ee 0x4c093852b0fe5 0x4e175800d0fce 0x105440181870039) (w 0x2400c800f088a 0x540c9801a803b 0xec00e8001002e 0x88c0d1801f0026)) (q (w 0x111c1da800b0282 0x241758005001a 0x6400180070022 0x201400c800f0eee) (w 0x90032 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h95 h97 h111 h112 h114 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have good : Claims4 f s1404832 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1429,(R (R Z2960 u123 123) u125 125),(R Z4038 u103 103)⟩,⟨Z489,(R u98 Z1828 98),Z3489,Z489⟩,⟨(R u82 Z902 82),(R (R Z2191 u47 47) u59 59),Z3817,(R u82 Z902 82)⟩,⟨Z1212,Z2679,(R (R Z3940 u14 14) u79 79),Z1212⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3071,Z4071⟩,⟨Z541,(R u34 Z1917 34),Z3578,Z541⟩,⟨Z961,(R u112 Z2268 112),Z3854,Z961⟩,⟨Z1231,(R (R Z2724 u55 55) u61 61),(R Z3961 u79 79),Z1231⟩⟩,⟨⟨(R u65 Z239 65),Z1606,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4112 u103 103)⟩,⟨Z617,Z2021,Z3680,Z617⟩,⟨Z1023,(R u112 (R u111 Z2468 111) 112),(R Z3897 u79 79),Z1023⟩,⟨Z1286,(R u126 Z2787 126),Z3981,Z1286⟩⟩,⟨⟨(R Z401 u70 70),Z1746,Z3327,Z4158⟩,⟨Z815,Z2080,Z3756,Z815⟩,⟨Z1129,Z2594,Z3916,Z1129⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2884 u55 55),Z4014,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1436,Z2968,Z4045⟩,⟨(R Z509 u66 66),(R u98 Z1839 98),Z3506,(R Z509 u66 66)⟩,⟨(R u82 Z910 82),Z2223,Z3829,(R u82 Z910 82)⟩,⟨Z1216,Z2683,(R Z3944 u14 14),Z1216⟩⟩,⟨⟨Z172,(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z3092 u59 59),Z4076⟩,⟨Z565,(R u98 Z1937 98),Z3614,Z565⟩,⟨Z966,Z2329,Z3866,Z966⟩,⟨(R Z1260 u26 26),Z2736,(R Z3965 u79 79),(R Z1260 u26 26)⟩⟩,⟨⟨Z309,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R u126 (R Z3229 u94 94) 126) u128 128),(R Z4120 u107 107)⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u112 Z2051 112),Z3688,(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨Z1057,Z2499,Z3901,Z1057⟩,⟨(R u82 Z1328 82),Z2795,Z3987,(R u82 Z1328 82)⟩⟩,⟨⟨(R Z405 u70 70),Z1766,Z3337,Z4163⟩,⟨(R u112 Z821 112),(R u34 Z2134 34),Z3774,(R u112 Z821 112)⟩,⟨(R Z1155 u55 55),Z2630,Z3922,(R Z1155 u55 55)⟩,⟨Z1394,(R (R Z2907 u119 119) u128 128),Z4020,Z1394⟩⟩⟩,⟨⟨⟨Z88,Z1440,Z2994,Z4050⟩,⟨Z516,Z1852,Z3540,Z516⟩,⟨Z936,Z2232,Z3835,Z936⟩,⟨Z1223,Z2693,(R (R Z3950 u14 14) u107 107),Z1223⟩⟩,⟨⟨Z184,(R u63 Z1562 63),Z3111,Z4097⟩,⟨Z598,(R (R Z1979 u47 47) u55 55),Z3619,Z598⟩,⟨(R u82 Z1000 82),(R u112 Z2370 112),Z3881,(R u82 Z1000 82)⟩,⟨Z1268,(R Z2751 u125 125),(R (R Z3970 u79 79) u107 107),Z1268⟩⟩,⟨⟨(R Z323 u5 5),(R u34 (R u1 Z1666 1) 34),(R u63 Z3271 63),(R Z4128 u109 109)⟩,⟨(R u13 Z735 13),(R u112 Z2055 112),Z3718,(R u13 Z735 13)⟩,⟨Z1064,Z2525,(R Z3906 u103 103),Z1064⟩,⟨Z1355,Z2871,(R Z3995 u107 107),Z1355⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z1798 u97 97) u103 103) u107 107),Z3399,(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2152 98),Z3789,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R Z3928 u103 103),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1413,Z2912,Z4026,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1447,(R u126 Z3003 126),Z4063⟩,⟨Z522,Z1905,Z3572,Z522⟩,⟨Z950,(R u112 Z2262 112),Z3842,Z950⟩,⟨Z1227,(R Z2699 u114 114),(R Z3956 u14 14),Z1227⟩⟩,⟨⟨(R Z188 u66 66),(R u63 Z1569 63),(R (R Z3119 u123 123) u128 128),(R Z4108 u103 103)⟩,⟨Z613,Z2011,Z3639,Z613⟩,⟨(R u82 Z1010 82),(R u112 (R u111 Z2462 111) 112),Z3885,(R u82 Z1010 82)⟩,⟨Z1277,(R (R Z2779 u22 22) u62 62),(R Z3976 u79 79),Z1277⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1735 98),Z3321,Z4145⟩,⟨Z783,Z2064,Z3724,Z783⟩,⟨Z1072,(R u34 (R u18 Z2551 18) 34),Z3912,Z1072⟩,⟨Z1369,Z2878,Z4008,Z1369⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1811 34),Z3464,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2160 98),Z3803,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,Z2664,Z3935,Z1191⟩,⟨Z1425,(R (R Z2938 u59 59) u61 61),Z4031,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,(R (R Z2961 u123 123) u125 125),(R Z4039 u107 107)⟩,⟨Z497,(R u98 Z1829 98),Z3491,Z497⟩,⟨(R u82 Z903 82),(R (R Z2193 u47 47) u59 59),Z3823,(R u82 Z903 82)⟩,⟨Z1213,Z2680,(R Z3941 u14 14),Z1213⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z3085,Z4073⟩,⟨Z546,(R u34 Z1922 34),Z3579,Z546⟩,⟨Z962,Z2269,Z3858,Z962⟩,⟨Z1235,(R (R Z2726 u55 55) u61 61),(R Z3962 u79 79),Z1235⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1631,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R (R Z4114 u107 107) u109 109)⟩,⟨(R u13 Z631 13),Z2027,Z3683,(R u13 Z631 13)⟩,⟨Z1038,(R u112 (R u111 Z2470 111) 112),Z3898,Z1038⟩,⟨(R u82 Z1316 82),(R u126 Z2788 126),Z3982,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z402 u70 70),Z1751,Z3328,Z4159⟩,⟨(R u112 Z816 112),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3763,(R u112 Z816 112)⟩,⟨(R Z1151 u55 55),(R (R Z2615 u55 55) u59 59),(R Z3918 u14 14),(R Z1151 u55 55)⟩,⟨(R Z1391 u123 123),Z2898,Z4017,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1437,(R (R Z2990 u26 26) u62 62),Z4046⟩,⟨(R Z510 u66 66),(R u98 Z1840 98),Z3536,(R Z510 u66 66)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2226,Z3830,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1217,Z2690,(R Z3945 u14 14),Z1217⟩⟩,⟨⟨Z173,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R Z3093 u59 59),Z4077⟩,⟨Z585,(R u98 Z1942 98),Z3616,Z585⟩,⟨(R u82 Z997 82),(R (R (R Z2355 u14 14) u48 48) u62 62),Z3868,(R u82 Z997 82)⟩,⟨Z1262,(R (R Z2747 u119 119) u125 125),(R Z3966 u79 79),Z1262⟩⟩,⟨⟨Z310,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 Z3236 63),(R Z4121 u107 107)⟩,⟨(R (R Z720 u77 77) u94 94),(R u112 Z2052 112),Z3689,(R (R Z720 u77 77) u94 94)⟩,⟨Z1058,Z2511,Z3902,Z1058⟩,⟨(R u82 Z1329 82),(R u126 Z2799 126),Z3988,(R u82 Z1329 82)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z1769,Z3339,Z4165⟩,⟨(R u112 Z822 112),(R u98 Z2145 98),Z3784,(R u112 Z822 112)⟩,⟨Z1156,(R (R Z2641 u119 119) u123 123),Z3923,Z1156⟩,⟨Z1400,(R (R Z2909 u119 119) u128 128),(R Z4022 u103 103),Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1441,(R u126 Z2997 126),(R Z4053 u103 103)⟩,⟨Z518,Z1854,Z3542,Z518⟩,⟨(R Z938 u20 20),Z2233,Z3837,(R Z938 u20 20)⟩,⟨Z1224,(R Z2694 u114 114),(R (R Z3951 u14 14) u109 109),Z1224⟩⟩,⟨⟨Z185,(R u63 Z1563 63),Z3112,(R (R Z4103 u103 103) u107 107)⟩,⟨Z604,(R (R Z1982 u47 47) u55 55),Z3620,Z604⟩,⟨(R u82 Z1007 82),(R u126 (R u112 Z2371 112) 126),Z3882,(R u82 Z1007 82)⟩,⟨Z1271,(R (R Z2752 u119 119) u125 125),(R (R Z3971 u79 79) u109 109),Z1271⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1668 1) 34),(R u63 Z3273 63),(R Z4129 u109 109)⟩,⟨(R Z749 u47 47),Z2056,Z3719,(R Z749 u47 47)⟩,⟨Z1065,(R (R Z2537 u97 97) u114 114),(R Z3907 u107 107),Z1065⟩,⟨(R Z1363 u59 59),Z2872,(R Z3996 u107 107),(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z440 65),Z1799,Z3437,(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),Z3791,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R Z3929 u107 107),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1421,(R (R Z2933 u59 59) u61 61),Z4028,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u30 (R u13 Z1453 13) 30),(R u126 Z3004 126),(R Z4067 u103 103)⟩,⟨Z525,(R u34 Z1910 34),Z3574,Z525⟩,⟨Z951,Z2265,Z3847,Z951⟩,⟨Z1228,Z2700,(R Z3957 u14 14),Z1228⟩⟩,⟨⟨(R Z190 u66 66),(R u63 Z1571 63),(R (R Z3120 u123 123) u128 128),(R Z4109 u103 103)⟩,⟨Z614,Z2014,Z3641,Z614⟩,⟨(R u82 Z1011 82),(R u112 (R u111 Z2463 111) 112),Z3886,(R u82 Z1011 82)⟩,⟨Z1280,(R u126 Z2781 126),(R Z3977 u79 79),Z1280⟩⟩,⟨⟨Z353,(R u98 Z1736 98),Z3322,Z4154⟩,⟨Z785,Z2065,Z3735,Z785⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2557 18) 34),Z3913,(R u82 Z1103 82)⟩,⟨Z1370,(R Z2880 u55 55),Z4009,Z1370⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1813 34),Z3465,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2161 98),Z3805,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,(R Z2670 u20 20),Z3936,Z1192⟩,⟨Z1426,Z2947,Z4032,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1432,(R (R Z2964 u123 123) u125 125),(R Z4040 u109 109)⟩,⟨Z498,(R u98 Z1836 98),Z3495,Z498⟩,⟨(R u82 Z906 82),(R (R Z2195 u47 47) u59 59),Z3826,(R u82 Z906 82)⟩,⟨Z1214,Z2681,(R Z3942 u14 14),Z1214⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z3088,Z4074⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1932 98),Z3601,(R (R Z560 u79 79) u107 107)⟩,⟨Z963,(R Z2273 u107 107),Z3860,Z963⟩,⟨Z1248,Z2732,(R Z3963 u79 79),Z1248⟩⟩,⟨⟨Z300,Z1649,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z4116 u107 107)⟩,⟨(R u13 Z634 13),Z2030,Z3684,(R u13 Z634 13)⟩,⟨Z1051,(R (R u112 Z2487 112) u128 128),Z3899,Z1051⟩,⟨(R u82 Z1322 82),(R u126 Z2793 126),Z3984,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z403 u70 70),Z1763,Z3333,Z4160⟩,⟨(R u112 Z818 112),Z2117,Z3765,(R u112 Z818 112)⟩,⟨(R Z1153 u55 55),(R (R Z2616 u55 55) u59 59),(R Z3919 u79 79),(R Z1153 u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2901,Z4018,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1438,(R (R Z2991 u26 26) u62 62),Z4047⟩,⟨Z512,(R u98 Z1841 98),Z3538,Z512⟩,⟨Z917,Z2227,Z3832,Z917⟩,⟨Z1218,Z2691,(R Z3946 u14 14),Z1218⟩⟩,⟨⟨Z174,(R u63 Z1557 63),(R Z3094 u59 59),(R Z4079 u103 103)⟩,⟨Z588,(R u98 Z1943 98),Z3617,Z588⟩,⟨(R u82 Z998 82),(R u126 (R u112 Z2367 112) 126),Z3875,(R u82 Z998 82)⟩,⟨Z1265,(R (R Z2748 u119 119) u125 125),(R Z3967 u79 79),Z1265⟩⟩,⟨⟨Z318,(R (R Z1657 u95 95) u128 128),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R Z4122 u107 107)⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z2053,Z3691,(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨Z1059,Z2512,Z3903,Z1059⟩,⟨Z1341,(R Z2802 u114 114),(R Z3993 u103 103),Z1341⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z1782,Z3341,(R u13 (R u1 Z423 1) 13)⟩,⟨(R u112 Z823 112),(R u98 Z2148 98),Z3786,(R u112 Z823 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z3924,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1401,(R (R Z2910 u119 119) u128 128),(R Z4023 u107 107),Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1442,(R u126 Z2998 126),(R Z4054 u107 107)⟩,⟨Z519,Z1866,Z3543,Z519⟩,⟨Z948,Z2239,Z3839,Z948⟩,⟨Z1225,(R Z2696 u114 114),(R Z3953 u14 14),Z1225⟩⟩,⟨⟨Z186,(R u63 Z1566 63),Z3113,(R (R Z4104 u103 103) u109 109)⟩,⟨Z607,(R (R Z1983 u47 47) u55 55),Z3632,Z607⟩,⟨(R u82 Z1008 82),(R u126 Z2374 126),Z3883,(R u82 Z1008 82)⟩,⟨Z1273,Z2753,(R Z3973 u79 79),Z1273⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1669 1) 34),Z3317,(R Z4130 u109 109)⟩,⟨Z777,(R u112 Z2057 112),Z3721,Z777⟩,⟨Z1069,(R (R Z2538 u97 97) u114 114),(R Z3908 u109 109),Z1069⟩,⟨(R Z1364 u59 59),Z2875,(R Z3998 u109 109),(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z1800 34),Z3462,(R u65 Z441 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2157 98),Z3794,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2647,(R Z3930 u109 109),Z1182⟩,⟨Z1423,(R (R Z2934 u59 59) u61 61),Z4029,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u13 Z1464 13),(R u126 Z3010 126),(R Z4068 u107 107)⟩,⟨Z530,(R u34 Z1911 34),Z3575,Z530⟩,⟨Z952,(R u112 Z2266 112),Z3848,Z952⟩,⟨Z1229,(R (R Z2721 u55 55) u61 61),(R Z3958 u14 14),Z1229⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1572 63),(R (R Z3122 u123 123) u128 128),(R Z4110 u103 103)⟩,⟨Z615,Z2015,Z3642,Z615⟩,⟨(R u82 Z1012 82),(R u112 (R u111 Z2465 111) 112),Z3895,(R u82 Z1012 82)⟩,⟨Z1282,Z2782,(R Z3978 u79 79),Z1282⟩⟩,⟨⟨Z378,(R u98 Z1739 98),Z3323,Z4155⟩,⟨Z794,Z2076,Z3739,Z794⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2560 18) 34),Z3914,(R u82 Z1109 82)⟩,⟨Z1381,(R Z2881 u55 55),Z4010,Z1381⟩⟩,⟨⟨Z486,(R u98 Z1826 98),Z3467,Z486⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u98 Z2163 98),Z3806,(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨Z1202,(R Z2673 u20 20),Z3937,Z1202⟩,⟨Z1427,Z2958,Z4034,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1433,Z2965,Z4044⟩,⟨Z501,(R u98 Z1837 98),Z3496,Z501⟩,⟨(R u82 Z907 82),(R (R Z2196 u47 47) u59 59),Z3828,(R u82 Z907 82)⟩,⟨Z1215,Z2682,(R Z3943 u14 14),Z1215⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1498 u77 77) u94 94) u125 125),Z3091,Z4075⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1936 98),Z3613,(R (R Z564 u79 79) u107 107)⟩,⟨Z964,(R (R Z2297 u47 47) u61 61),Z3861,Z964⟩,⟨Z1251,Z2733,(R Z3964 u79 79),Z1251⟩⟩,⟨⟨Z308,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z4119 u107 107)⟩,⟨(R u13 Z637 13),(R Z2033 u48 48),Z3686,(R u13 Z637 13)⟩,⟨Z1053,Z2488,Z3900,Z1053⟩,⟨(R u82 Z1323 82),(R u126 Z2794 126),Z3986,(R u82 Z1323 82)⟩⟩,⟨⟨Z404,Z1764,Z3335,Z4162⟩,⟨(R u112 Z819 112),(R u34 Z2131 34),Z3773,(R u112 Z819 112)⟩,⟨(R Z1154 u55 55),(R (R Z2619 u55 55) u59 59),Z3921,(R Z1154 u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2906 u119 119) u128 128),Z4019,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1439,(R u126 Z2992 126),Z4048⟩,⟨Z513,Z1850,Z3539,Z513⟩,⟨Z935,Z2231,Z3833,Z935⟩,⟨Z1222,Z2692,(R (R Z3949 u14 14) u103 103),Z1222⟩⟩,⟨⟨Z176,(R u63 Z1560 63),(R Z3096 u59 59),Z4095⟩,⟨Z590,(R u98 Z1948 98),Z3618,Z590⟩,⟨(R u82 Z999 82),(R u126 (R u112 Z2369 112) 126),Z3880,(R u82 Z999 82)⟩,⟨Z1267,(R (R Z2750 u119 119) u125 125),(R (R Z3969 u79 79) u103 103),Z1267⟩⟩,⟨⟨Z320,(R u34 (R u1 Z1663 1) 34),(R u63 Z3269 63),(R Z4127 u109 109)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u112 Z2054 112),Z3716,(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨Z1063,Z2513,Z3904,Z1063⟩,⟨Z1352,Z2859,(R Z3994 u103 103),Z1352⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3385,(R u1 Z426 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2151 98),Z3787,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2644 u123 123),Z3925,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1404,(R Z2911 u128 128),(R Z4024 u109 109),Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1444,Z3001,Z4061⟩,⟨Z521,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3560,Z521⟩,⟨Z949,(R u112 Z2261 112),Z3840,Z949⟩,⟨Z1226,(R Z2697 u114 114),(R Z3955 u14 14),Z1226⟩⟩,⟨⟨Z187,(R u63 Z1568 63),(R (R Z3118 u123 123) u128 128),(R Z4106 u103 103)⟩,⟨Z612,(R (R Z1984 u47 47) u55 55),Z3635,Z612⟩,⟨(R u82 Z1009 82),(R u126 Z2375 126),Z3884,(R u82 Z1009 82)⟩,⟨Z1274,Z2756,(R Z3975 u79 79),Z1274⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 (R Z1729 u2 2) 34),Z3318,(R Z4131 u109 109)⟩,⟨Z782,(R Z2060 u103 103),Z3722,Z782⟩,⟨Z1070,(R (R Z2539 u97 97) u114 114),Z3910,Z1070⟩,⟨(R Z1366 u59 59),Z2877,Z4006,(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1810 34),Z3463,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2158 98),Z3795,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,Z2652,Z3934,Z1190⟩,⟨Z1424,(R (R Z2935 u59 59) u61 61),Z4030,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1494 u77 77) u94 94) u95 95),(R Z3015 u114 114),(R Z4069 u109 109)⟩,⟨Z531,(R u34 Z1916 34),Z3577,Z531⟩,⟨Z960,(R u112 Z2267 112),Z3849,Z960⟩,⟨Z1230,(R (R Z2722 u55 55) u61 61),(R Z3959 u14 14),Z1230⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1573 63),(R u126 Z3220 126),(R Z4111 u103 103)⟩,⟨Z616,Z2017,Z3649,Z616⟩,⟨Z1021,(R u112 (R u111 Z2466 111) 112),(R Z3896 u14 14),Z1021⟩,⟨Z1285,Z2783,(R Z3979 u79 79),Z1285⟩⟩,⟨⟨Z386,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3325,Z4156⟩,⟨Z814,Z2077,Z3742,Z814⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2561 18) 34),Z3915,(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2883 u55 55),Z4012,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z488,(R u98 Z1827 98),Z3488,Z488⟩,⟨(R u82 Z901 82),Z2185,Z3813,(R u82 Z901 82)⟩,⟨Z1210,Z2678,Z3938,Z1210⟩,⟨Z1428,(R (R Z2959 u123 123) u125 125),Z4035,Z1428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
