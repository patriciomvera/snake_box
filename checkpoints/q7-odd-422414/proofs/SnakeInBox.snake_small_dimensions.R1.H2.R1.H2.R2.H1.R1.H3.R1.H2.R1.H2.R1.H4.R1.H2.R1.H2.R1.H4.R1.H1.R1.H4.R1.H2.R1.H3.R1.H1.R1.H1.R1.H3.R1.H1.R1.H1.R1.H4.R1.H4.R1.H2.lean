import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 128657491050586) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 96218744414351) (lf 14430150867) (lf 3260709)) (node (lf 1728691) (lf 101167352037526) (lf 51133398278219) (lf 3391835)) (node (lf 120409073901723) (lf 581699) (lf 1941733) (lf 85771570872336)) (node (lf 1482925) (lf 1679437) (lf 134706483716307) (lf 1876003))) (node (node (node (lf 2885902347) (lf 16241279088) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 14832804051) (lf 3391797)) (node (lf 10256777044238889312262) (lf 101717107875993) (lf 1810525) (lf 3424615)) (node (lf 1302559) (lf 56630687899719) (lf 127008761233574) (lf 11678187544)) (node (lf 1384489) (lf 15906480269) (lf 134706416615604) (lf 16241770610))) (node (node (lf 96217938927759) (lf 16308986035) (lf 52232641470535) (lf 3440961)) (node (lf 84628054252200188107210772) (lf 103366643826858) (lf 6376087631) (lf 3441009)) (node (lf 87971601760398) (lf 5973286983) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 15637749897) (lf 113813078204559) (lf 208914457788476) (lf 12483076154))) (node (node (lf 114908697043081) (lf 16443154581) (lf 5973401685) (lf 3342667)) (node (lf 32437673631771) (lf 499741) (lf 1859683) (lf 3187075)) (node (lf 88521357598865) (lf 50033081294923) (lf 130307900154029) (lf 10603749406)) (node (lf 7315234859) (lf 14027448521) (lf 3383707) (lf 13825253454)))) (node (node (node (node (lf 4764852231) (lf 15436914790) (lf 4764852231) (lf 4764852231)) (lf 96218677297294) (lf 133605361377491) (lf 3211559)) (node (lf 12147957909) (lf 3825655861) (lf 50033349713947) (lf 3539291)) (node (lf 51129505521691) (lf 630857) (lf 57731273482279) (lf 102264245534736)) (node (lf 1368103) (lf 6241787981) (lf 134156727763122) (lf 16241279011))) (node (node (lf 112710479126669) (lf 11289668611578937106466) (lf 16443449557) (lf 3424567)) (node (lf 100615985504407) (lf 33539064487979) (lf 6241820701) (lf 3178857)) (node (lf 18144022421519) (lf 98530627489893313900199942) (lf 7047274569) (lf 113259898847256)) (node (lf 3288670217) (lf 52232238784587) (lf 7852466233) (lf 117659958689846))) (node (node (lf 95668115996815) (lf 7852171315) (lf 12617996333166656897046) (lf 3547567)) (node (lf 119307280507017) (lf 1548349) (lf 6375989279) (lf 3359091)) (node (lf 18144022470673) (lf 14027399367) (lf 130307900137643) (lf 117658213859356)) (node (lf 10994520700901422022666) (lf 113813011087502) (lf 3195139) (lf 12483166266))) (node (node (lf 7674638256168252850316) (lf 31339772796951) (lf 5973286937) (lf 3490127)) (node (lf 50029859659787) (lf 103916332548252) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 10805813401) (lf 58829979607051) (lf 62129722695729) (lf 10604027934)) (node (lf 11879686315) (lf 14027399313) (lf 3375385) (lf 13825343566)))) (node (node (node (node (lf 22541666230281) (lf 1876080) (lf 22541666230281) (lf 22541666230281)) (lf 7583703081) (lf 1089990970954121427) (lf 3162411)) (node (lf 1237015) (lf 3825655833) (lf 12765570287405265141786) (lf 3318163)) (node (lf 121506572181645) (lf 1876169) (lf 1612345848116068390) (lf 15369109520)) (node (lf 10847144904496058220550) (lf 14832738507) (lf 2007157) (lf 13825851470))) (node (node (lf 1171471) (lf 12282405043) (lf 9003002018649834406036) (lf 3391803)) (node (lf 14429708439) (lf 1414163272303001642) (lf 14832853197) (lf 3391851)) (node (lf 10551960966121102983182) (lf 127008023060679) (lf 108807456308923179341512744) (lf 15369175064)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 206715971371064) (lf 126456051843126))) (node (node (lf 1187857) (lf 7852236853) (lf 119311441748119) (lf 3293509)) (node (lf 119309428007049) (lf 499771) (lf 1810641) (lf 3252619)) (node (lf 2214846481) (lf 14564335817) (lf 129758144315562) (lf 126454307012636)) (node (lf 129205167038635) (lf 62127843434569) (lf 3293443) (lf 14630469699))) (node (node (lf 1269909) (lf 1396146124410372118) (lf 14564384969) (lf 3342675)) (node (lf 10671595675) (lf 4094107681) (lf 133056612303075) (lf 3359103)) (node (lf 352291) (lf 120410416455883) (lf 1657386792527921200) (lf 10604118046)) (node (lf 12685025453) (lf 63227757764691) (lf 3408159) (lf 15369683030)))) (node (node (node (node (lf 109962438312073) (lf 15435956326) (lf 109962438312073) (lf 109962438312073)) (lf 97318524493969) (lf 6241853525) (lf 3211569)) (node (lf 30238650327047) (lf 466985) (lf 120960977617098) (lf 3309923)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 127558852821158) (lf 133050571571216)) (node (lf 127005875364007) (lf 15906513101) (lf 7852679253) (lf 1876142))) (node (node (lf 43432789811215) (lf 16308936883) (lf 48934106587159) (lf 3522875)) (node (lf 48930482233367) (lf 103916399648939) (lf 14832803997) (lf 3244397)) (node (lf 88521357615247) (lf 126458200129735) (lf 59930565173323) (lf 133051108442136)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 7852499005) (lf 12482797626))) (node (node (lf 97316511015053) (lf 16443154611) (lf 972895731106496662) (lf 3342663)) (node (lf 7969822186296669536392) (lf 4094074909) (lf 14564335777) (lf 3449251)) (node (lf 2214797329) (lf 14564270217) (lf 7315742765) (lf 10603487262)) (node (lf 128655344107691) (lf 62127843385361) (lf 3449251) (lf 917571))) (node (node (lf 1466519) (lf 100617327796375) (lf 14564270233) (lf 3490135)) (node (lf 14698127515) (lf 175925887434784) (lf 893029) (lf 3473791)) (node (lf 10773348927599370633250) (lf 119860593524939) (lf 1666395641519816786) (lf 12482723875)) (node (lf 15906349229) (lf 12470512451469814947906) (lf 3522847) (lf 133055269191766))))) (node (node (node (node (node (lf 1006706695) (lf 14630649946) (lf 1006706695) (lf 1006706695)) (lf 96768768688294) (lf 133605361361107) (lf 3309861)) (node (lf 945853788618670228) (lf 100617260679318) (lf 51133398278171) (lf 3440987)) (node (lf 14698373275) (lf 614467) (lf 2007269) (lf 86871082516496)) (node (lf 1876141) (lf 5436448843) (lf 133605898215603) (lf 15435874339))) (node (node (lf 5033385995) (lf 63225610018867) (lf 16443416787) (lf 3522869)) (node (lf 10671562903) (lf 101717040857256) (lf 6241869909) (lf 3457383)) (node (lf 18144022454295) (lf 56630687948871) (lf 1908841) (lf 100065759117336)) (node (lf 3288670247) (lf 8707854109071898132620) (lf 134705476960436) (lf 102266795671606))) (node (node (lf 113810124972175) (lf 1482805) (lf 52232641470487) (lf 3473729)) (node (lf 84628054252200188107210760) (lf 103366643826842) (lf 6376087583) (lf 3457393)) (node (lf 87421510402190) (lf 7047028807) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 1400875) (lf 114363102478534) (lf 3129438) (lf 15369453626))) (node (node (lf 114910844559497) (lf 9002857885867424759956) (lf 5973401673) (lf 3359055)) (node (lf 50029859676187) (lf 103916399665309) (lf 63229100089443) (lf 3219847)) (node (lf 10805829785) (lf 58829979623499) (lf 130307833233580) (lf 113260301500446)) (node (lf 4094042157) (lf 114912858284177) (lf 3244303) (lf 15369617486)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 14698602707) (lf 3309863)) (node (lf 14295474325) (lf 3825655833) (lf 12765570287955625001034) (lf 3244381)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 57731273252903) (lf 113259361976336)) (node (lf 56628540153895) (lf 7315529805) (lf 1099011914909499570) (lf 12215238710))) (node (node (lf 112711552868493) (lf 11289920813158069854242) (lf 16443482325) (lf 3506487)) (node (lf 118208171548823) (lf 33539064487963) (lf 6241755165) (lf 3260777)) (node (lf 52229017165847) (lf 98531217821732469624815622) (lf 7047274537) (lf 117657945423896)) (node (lf 7046897705) (lf 52232238784583) (lf 7047159865) (lf 119858981978166))) (node (node (lf 113260302041231) (lf 4094107701) (lf 12617996333166656798742) (lf 3178821)) (node (lf 101715094446217) (lf 4094124085) (lf 12913148743045081579550) (lf 3391859)) (node (lf 2214846493) (lf 14564270279) (lf 129207851638955) (lf 119857237147676)) (node (lf 10994736873683535806474) (lf 1712209) (lf 3227907) (lf 133053390143546))) (node (node (lf 7674638256168252850312) (lf 1396146674501828646) (lf 12691760790363645214744) (lf 3244369)) (node (lf 50031738740763) (lf 103916332482716) (lf 133606435250403) (lf 3441021)) (node (lf 10805813393) (lf 99739700883462732043010058) (lf 62129722499121) (lf 15369224222)) (node (lf 12684992683) (lf 941365585509941392) (lf 3490073) (lf 133054732320846)))) (node (node (node (node (lf 92919001391241) (lf 16241279077) (lf 92919001391241) (lf 92919001391241)) (lf 7583703057) (lf 1744981) (lf 3244331)) (node (lf 30238650343447) (lf 3825639449) (lf 121510733439179) (lf 3514795)) (node (lf 121508719730829) (lf 1745101) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 100617059377319) (lf 15906480331) (lf 958579) (lf 14362722390))) (node (node (lf 17043571204107) (lf 133602945179827) (lf 1761367) (lf 3440955)) (node (lf 14429905047) (lf 1414163272303001626) (lf 14832853149) (lf 3441003)) (node (lf 10551960966121102950414) (lf 127008023109831) (lf 128108541542568) (lf 126454038577176)) (node (lf 11342766217) (lf 12322785372643846045710) (lf 206715166064696) (lf 128655075131446))) (node (node (lf 44533509398543) (lf 93091568025198314593337364) (lf 119311441649815) (lf 3342661)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 14832771233) (lf 3375481)) (node (lf 18143888220177) (lf 15638077641) (lf 129207784521898) (lf 128653330300956)) (node (lf 129205167055019) (lf 44535523123217) (lf 3326211) (lf 1876035))) (node (node (lf 1466517) (lf 101717107957927) (lf 14564384921) (lf 3359063)) (node (lf 102815008792731) (lf 4094042145) (lf 1876069) (lf 3383707)) (node (lf 417827) (lf 129206509478091) (lf 1657386792527724592) (lf 133051511095326)) (node (lf 11879686285) (lf 63228026200147) (lf 3440927) (lf 126458199326806)))) (node (node (node (node (lf 1812062219) (lf 133056342933606) (lf 1812062219) (lf 1812062219)) (lf 97318457409704) (lf 7852466261) (lf 3162419)) (node (lf 47830836371463) (lf 466969) (lf 120960977617050) (lf 3342691)) (node (lf 8117414157133615939724) (lf 1630279) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 100067236446375) (lf 14027432077) (lf 958549) (lf 15436464230))) (node (node (lf 43432789794827) (lf 12550856883) (lf 52232775721031) (lf 3350935)) (node (lf 48930482233365) (lf 103916399648923) (lf 14832738461) (lf 3285391)) (node (lf 88521357582479) (lf 126458200178887) (lf 59930564976683) (lf 86871887822876)) (node (lf 15637815465) (lf 114912858300615) (lf 208914994790492) (lf 113262180548666))) (node (node (lf 114908697059469) (lf 12685090997) (lf 118761685827734) (lf 3162443)) (node (lf 7969822190145161576584) (lf 499765) (lf 1777825) (lf 3473785)) (node (lf 88521357631641) (lf 15638012041) (lf 7584194637) (lf 11678236702)) (node (lf 1417261) (lf 12396576851988690042896) (lf 3482023) (lf 16241279043))) (node (node (lf 1728663) (lf 828762948696850582) (lf 1794139) (lf 3539287)) (node (lf 120409073885339) (lf 175925887369248) (lf 958565) (lf 3506559)) (node (lf 1417385) (lf 128656686547147) (lf 1666395641519816754) (lf 13825064995)) (node (lf 15906218125) (lf 12470512453668838203458) (lf 3178789) (lf 14630559834))))) (node (node (node (node (node (lf 1543626759) (lf 133055537627226) (lf 1543626759) (lf 1543626759)) (lf 96768768688270) (lf 14698586323) (lf 3326245)) (node (lf 29139004497941) (lf 1515577) (lf 51133398212635) (lf 3473755)) (node (lf 981886983952629915) (lf 680003) (lf 1892455) (lf 11678122000)) (node (lf 1876149) (lf 6241755211) (lf 134156727894226) (lf 15704342563))) (node (node (lf 5033517067) (lf 63225878454323) (lf 14295916693) (lf 3359031)) (node (lf 12282175639) (lf 101716906541208) (lf 6241869901) (lf 3506535)) (node (lf 18144022454287) (lf 47834057990151) (lf 7584161895) (lf 102264782405656)) (node (lf 7046766631) (lf 1695823) (lf 7852597337) (lf 12214362166))) (node (node (lf 113811198713999) (lf 3825639475) (lf 47834326425623) (lf 3506497)) (node (lf 101715094462613) (lf 103366643761306) (lf 6376054863) (lf 3482023)) (node (lf 1318945) (lf 5973352521) (lf 1630361895557480490) (lf 10469531676)) (node (lf 58827831877675) (lf 114363102478478) (lf 3162371) (lf 126456320278586))) (node (node (lf 6493974569610265067656) (lf 1499191) (lf 5973401625) (lf 3440975)) (node (lf 50031738724379) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 10805829777) (lf 58829979639883) (lf 130307430383788) (lf 117658348077086)) (node (lf 7315267629) (lf 14027448465) (lf 3522833) (lf 126457662455886)))) (node (node (node (node (lf 4764917767) (lf 15705350250) (lf 4764917767) (lf 4764917767)) (lf 7583703085) (lf 16309215443) (lf 3326247)) (node (lf 99516339658901) (lf 466999) (lf 12765570287955625000986) (lf 3342685)) (node (lf 121506572230797) (lf 1679561) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 56628540137479) (lf 7315628109) (lf 1099011914909499570) (lf 12483674170))) (node (node (lf 112161729937549) (lf 11289920815357093109794) (lf 14832803989) (lf 3522871)) (node (lf 118209782161559) (lf 33539064422427) (lf 12839352759550854397980) (lf 3309929)) (node (lf 17044242358287) (lf 118211393167559) (lf 7584161865) (lf 119856968712216)) (node (lf 89464347826477860678582280) (lf 44535523106831) (lf 206715971502168) (lf 12214640694))) (node (node (lf 113261375783055) (lf 7852204085) (lf 12617996332616565440534) (lf 3195205)) (node (lf 119307280490633) (lf 4094124077) (lf 14832836817) (lf 3424627)) (node (lf 18144022437905) (lf 15638012103) (lf 129758144512202) (lf 10469810204)) (node (lf 102816082665643) (lf 62127843434573) (lf 3260675) (lf 13825065027))) (node (node (lf 7674638256168252833928) (lf 1396146674501828630) (lf 14564384981) (lf 3162451)) (node (lf 50031738707979) (lf 103915929829532) (lf 128658297356515) (lf 3473789)) (node (lf 10805780625) (lf 99740291179273090748661770) (lf 62129454063665) (lf 126454441230366)) (node (lf 11611234445) (lf 1728595) (lf 3244315) (lf 119861129461846)))) (node (node (node (node (lf 110511187435657) (lf 16242221170) (lf 110511187435657) (lf 110511187435657)) (lf 11216124826914660876304) (lf 5973385299) (lf 3309867)) (node (lf 47830836387863) (lf 466997) (lf 121510733439131) (lf 3162467)) (node (lf 6936696433977169445004) (lf 1876173) (lf 127008828350631) (lf 128652524994576)) (node (lf 127005338443943) (lf 13758980237) (lf 7852679253) (lf 14631157850))) (node (node (lf 17043571204103) (lf 12550840499) (lf 52232775721043) (lf 3473723)) (node (lf 118209782210711) (lf 1414163272302936090) (lf 121510733455517) (lf 3457387)) (node (lf 10551960965571011592206) (lf 117661570236615) (lf 128108407095464) (lf 128653061865496)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 7852630109) (lf 12214730806))) (node (node (lf 82209907429036952849072136) (lf 12416622771) (lf 118761685926086) (lf 3211591)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 1810593) (lf 3408249)) (node (lf 2214830105) (lf 14027399305) (lf 1941613) (lf 10469900316)) (node (lf 102266259734699) (lf 62127843434513) (lf 3350935) (lf 15435874371))) (node (node (lf 1728661) (lf 101717107957911) (lf 119311441666201) (lf 3408215)) (node (lf 120407194837147) (lf 3825606689) (lf 827491) (lf 3408255)) (node (lf 811043) (lf 129207314784459) (lf 1657386792259289136) (lf 1425443)) (node (lf 15906250925) (lf 63228026216531) (lf 3473695) (lf 128657222615126)))) (node (node (node (node (lf 2885804043) (lf 15704391786) (lf 2885804043) (lf 2885804043)) (lf 97318323159184) (lf 7852499029) (lf 3277107)) (node (lf 47832447049751) (lf 3825541145) (lf 120960977551514) (lf 3359079)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 1044962122311188646) (lf 86871619387416)) (node (lf 126455515512999) (lf 15906611405) (lf 958517) (lf 15704899690))) (node (node (lf 43432789794823) (lf 133603213631667) (lf 52232775720983) (lf 3375425)) (node (lf 48932092911641) (lf 103916399583387) (lf 995415378645057692) (lf 3375473)) (node (lf 87971601793174) (lf 1646665) (lf 58830516477995) (lf 10469269532)) (node (lf 12416524425) (lf 114912858300559) (lf 208914994790460) (lf 117660227125306))) (node (node (lf 97316511015049) (lf 16443187381) (lf 118211594469526) (lf 3244363)) (node (lf 7969822190145161560200) (lf 4094009373) (lf 1712289) (lf 3506553)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 7584194605) (lf 100066161770526)) (node (lf 3288703019) (lf 14027448525) (lf 3514795) (lf 117661569302606))) (node (node (lf 1466523) (lf 101167352135846) (lf 52233044189267) (lf 3342681)) (node (lf 12550660251) (lf 175925618933792) (lf 1876195) (lf 3539327)) (node (lf 1482921) (lf 128657491853515) (lf 1666395641519685682) (lf 14362001443)) (node (lf 97318524510375) (lf 120410953392339) (lf 3195173) (lf 15369715802))))) (node (node (node (node (node (lf 2617368583) (lf 15435874405) (lf 2617368583) (lf 2617368583)) (lf 96768768655502) (lf 16309199059) (lf 3162407)) (node (lf 10537345173) (lf 3825655861) (lf 52232909905995) (lf 3490139)) (node (lf 1286173) (lf 811075) (lf 57731273482311) (lf 100065222246416)) (node (lf 125356406571176) (lf 7315497035) (lf 134156727894194) (lf 917539))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 14832836821) (lf 3408183)) (node (lf 14429659287) (lf 1531963) (lf 6241869853) (lf 3539303)) (node (lf 52229017165851) (lf 56630151012359) (lf 62129454243881) (lf 10201096216)) (node (lf 3825606697) (lf 44535523139655) (lf 7852597305) (lf 113261912113206))) (node (node (lf 113811198828687) (lf 4094074931) (lf 12617996333166656897094) (lf 3522881)) (node (lf 101715094462601) (lf 102816283967642) (lf 6376054815) (lf 3539313)) (node (lf 18144022470681) (lf 7047094345) (lf 130307900334283) (lf 113260167282716)) (node (lf 58827831861259) (lf 114363102445710) (lf 3187075) (lf 128655343566906))) (node (node (lf 7674566190327676371080) (lf 31339772796967) (lf 5973385241) (lf 3457359)) (node (lf 32437673615371) (lf 103916332548268) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 88521223381137) (lf 50033081278475) (lf 62129722695761) (lf 119857371365406)) (node (lf 7315365933) (lf 14027432081) (lf 3211543) (lf 128656685744206)))) (node (node (node (node (lf 4765048839) (lf 917605) (lf 4765048839) (lf 4765048839)) (lf 3288670225) (lf 16309248211) (lf 3424553)) (node (lf 117108525703317) (lf 3825655849) (lf 12765570287955624935450) (lf 3211615)) (node (lf 121508719730843) (lf 1745097) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 10846928731713944436742) (lf 14027432139) (lf 133605831098546) (lf 1425475))) (node (node (lf 112161730035853) (lf 102816619602099) (lf 16443416725) (lf 3359035)) (node (lf 12282224791) (lf 32439015923739) (lf 14832853205) (lf 3359083)) (node (lf 10551960966121102983190) (lf 127007486189767) (lf 7584161833) (lf 10201374744)) (node (lf 11879653543) (lf 43435743043599) (lf 206715971502136) (lf 15369420854))) (node (node (lf 113261375897743) (lf 4094074901) (lf 119311441748167) (lf 3227973)) (node (lf 119309428007061) (lf 4094124061) (lf 1810649) (lf 3539315)) (node (lf 2214846489) (lf 13490512009) (lf 129758144512170) (lf 15369207836)) (node (lf 129204361732267) (lf 44535523155985) (lf 3285391) (lf 14362001475))) (node (node (lf 1237141) (lf 1396146674501730326) (lf 119311441764505) (lf 3195219)) (node (lf 10404369013426366930954) (lf 4094107697) (lf 133056343867619) (lf 3539325)) (node (lf 319523) (lf 99740291233316286277107722) (lf 1657386792527921232) (lf 128653464518686)) (node (lf 15906218155) (lf 50033618231379) (lf 3359007) (lf 14362124374)))) (node (node (node (node (lf 109962438246537) (lf 128658296356966) (lf 109962438246537) (lf 109962438246537)) (lf 97318524526737) (lf 6241820755) (lf 3326251)) (node (lf 47832447000599) (lf 3825541145) (lf 121510733373595) (lf 3260771)) (node (lf 8117288054694580748428) (lf 1876181) (lf 127558852821190) (lf 9664593936)) (node (lf 127005875314855) (lf 14832771277) (lf 7852679221) (lf 1425509))) (node (node (lf 43431850270727) (lf 133603213615283) (lf 48934106587207) (lf 3506491)) (node (lf 1253401) (lf 1414162721943142426) (lf 121510733389981) (lf 3539307)) (node (lf 88521357615255) (lf 126457663258823) (lf 1925227) (lf 10201464856)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 7852630077) (lf 133053121708086))) (node (node (lf 79724190736521) (lf 12685058227) (lf 118761685926038) (lf 3293511)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 1777873) (lf 3424633)) (node (lf 2214830097) (lf 15638143177) (lf 7584194667) (lf 133051376877596)) (node (lf 128654538801323) (lf 62127843418129) (lf 3416479) (lf 15704342595))) (node (node (lf 1269911) (lf 101717107859607) (lf 14564368537) (lf 3424599)) (node (lf 12550643867) (lf 175925887434800) (lf 860261) (lf 3441023)) (node (lf 434221) (lf 129207314800843) (lf 1990771) (lf 12214255651)) (node (lf 12684992653) (lf 12470404365078758056002) (lf 3490079) (lf 14362214486)))) (node (node (node (node (lf 5033287691) (lf 133056611369066) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 14564368595) (lf 3309875)) (node (lf 47832446984199) (lf 101717107974297) (lf 120410617757850) (lf 3408231)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 127558852591782) (lf 10200834072)) (node (lf 126456052383911) (lf 14832738445) (lf 134706483601589) (lf 1425520))) (node (node (lf 9961593089371192508422) (lf 16308953267) (lf 48934106488855) (lf 3408193)) (node (lf 48932092846089) (lf 102816351084699) (lf 6376087639) (lf 3408241)) (node (lf 87971601793166) (lf 5436416071) (lf 1630362445917470794) (lf 11678220316)) (node (lf 15637881001) (lf 114912858267791) (lf 208914994659388) (lf 119859250413626))) (node (node (lf 114908697059465) (lf 16443220149) (lf 1777753) (lf 3293515)) (node (lf 1269787) (lf 499757) (lf 120960776274080) (lf 3539321)) (node (lf 10805829789) (lf 1663051) (lf 110016382146554406048989228) (lf 102265185058846)) (node (lf 4094009387) (lf 114912858316945) (lf 3547567) (lf 119860592590926))) (node (node (lf 1728667) (lf 101167352135830) (lf 52233044189259) (lf 3359067)) (node (lf 14698143899) (lf 1441184869865881632) (lf 1908965) (lf 83572547584016)) (node (lf 1876137) (lf 128657491869899) (lf 1666395090623021106) (lf 14630469667)) (node (lf 97318524510351) (lf 133605092925651) (lf 3227941) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c12411c40908a9 0xc1c28648258426 0x5d428748278602 0xd4418c482982de) (w 0xf241a483c49057 0xcb42068454905b 0x20c64128574905f 0x17ba419c6f30d39)) (q (w 0x20d631e85ef8de6 0x29c22b4837825e 0x20ee379863c9073 0xb0a41ec0eb025d) (w 0xf7c1e2483f80ee 0x1b6a421c0451083 0x211635185af0bb6 0x1912323c5df0c8d))) (q (q (w 0x19162fb82fd0bba 0x1b5a423c0df0585 0x212e32088498db2 0x213636b86d90d81) (w 0x145a427c21305f9 0x103422e485189d6 0x215623a831890a7 0x1f1242bc5250b59)) (q (w 0x170a42cc7ff01d6 0x21762ee885b8df6 0x2186099885f8bee 0x218e2f086f10b85) (w 0x1bcc36948658da6 0x21a637986f090cf 0x1434435c8330da5 0x18ba436c52510ae)))) (q (q (q (w 0x1a44301486f8de6 0x21c618581790ca2 0xbf2439c8650b61 0x1a8a43ac5b11096) (w 0x21e628988778bb6 0x66a43dc1b104fd 0x21a4369487d847e 0x21fe432885690d3)) (q (w 0x1892440c6d30b5d 0xddc24c486790ce 0x2216422850e9107 0x14d2443c28504fd) (w 0x102424c4889836a 0x223603e849a9117 0xf1c447c38f1055 0x224e37986bc9123))) (q (q (w 0xf8e1ef83e30631 0x2256052823f04fd 0x163c44bc5150505 0x177436e4899847e) (w 0xf2441683388dbb 0x17e62ef85f89137 0x82244ec1c30a9d 0x8f413f489f83a6)) (q (w 0x228e11e82c09143 0x111a452c2cf0ea9 0x1dc09f48a78636 0x74c3af48a98282) (w 0x6bc0cf48ab8eb6 0x9fa456c2050412 0x62414148af8122 0x11c10348b18a26))))) (q (q (q (q (w 0x22d607f849a9167 0xf2245bc0eb0261 0x6fc13e48919122 0x22ee0cb851f1173) (w 0x15d2418c5251061 0xf941e348bd8b56 0x23060b28140917f 0x17ec30dc6e10c35)) (q (w 0x50a461c1790456 0xa3413548c5816a 0x115c2148584918f 0xb4417b48c987fe) (w 0x233612e85a29197 0x233e2ce82d30b79 0x23462b788930d39 0x234e2d9884d0ae1))) (q (q (w 0x211a46ac5570a4a 0x21bc31e48478592 0x223e20f888e91af 0x1a2c46cc6d10c9d) (w 0x1462345c4ad0616 0x20d409948db8332 0x2ac3d448dd85f6 0x4fa46fc13d0152)) (q (w 0x11c3d348e1808e 0x178437248e38f16 0x239e362866691cb 0x18a2334c6930cd1) (w 0x1ba431f48e98bb2 0x23b617d88eb8dce 0x19fa477c4bf0ecd 0x177431b48f18de6)))) (q (q (q (w 0x23ce37486308c6f 0x18dc34348f58be2 0x3dc07c87be8c6f 0x23e647886e491ef) (w 0xc6247dc5d50ca5 0xccc1e148fd87c2 0x23f625888fc91ff 0x2152480c6f70b85)) (q (w 0x11c3ef485588de 0x13143f649038f2a 0xf7418c49058982 0x1d8c26387dc920f) (w 0x132426287649213 0x12fc3d549099212 0x3fc3f6490b8f52 0x1892486c4c1098a))) (q (q (w 0x1b742d846258de6 0x243e42585b08dbb 0x9bc488c6250c79 0x245610f82b29227) (w 0x19ca33bc6d90ced 0x246636989178de6 0x1be22f9c8e90be5 0x1b7433c491b8d8a)) (q (w 0x247614687a88dbb 0x1b9a48fc1990505 0x17742fb49218dd2 0x17de41d86728bbb) (w 0x180411685cf0c39 0x248e3f881868b9f 0x1812492c64b0615 0xb022eac1790baa)))))) (q (q (q (q (q (w 0x734302c2c500fa 0x24a6051813c924f 0x140c2c3492b81fa 0x115a497c4fd125b) (w 0x74c10149318816 0x24d60e985509267 0x4f249bc0470285 0x13ac2a749398162)) (q (w 0x24f607f813c9277 0x1a0249fc6f30cc5 0x250633a86818dd2 0x14424a1c4eb0b1d) (w 0x239c2fa49458d42 0x25162ec89448beb 0x251e3ad84c70f25 0x25263b584c70fe1))) (q (q (w 0x252e3c884c90eb5 0x1fb2477c8ef0ec9 0x23be47784c70986 0x8224a6c1990a3d) (w 0xfd43ff494f8332 0xbec41d86f092a3 0x254e170883b8b86 0x25563e282cf0ea1)) (q (w 0x255e3ab82cf0f95 0x14424acc2e10e7d 0x1914099495b8a4a 0x2576271876e8c8b) (w 0x140c2c2495f8ee6 0x100422b496189fa 0x1d424b2c46f12c7 0x259e3e2876d01c2)))) (q (q (q (w 0x9fa37dc6930df5 0x25ae05289698476 0x1aba4b6c5db0d85 0x25c6369896f8de6) (w 0x18cc366c6d90d99 0x25d61c7837c92e7 0x16ba4bbc8930d5d 0x1bcc364497992e2)) (q (w 0xa8a4bec63d12f7 0xdea4bfc17b0302 0x260624d849f0722 0x8ec1614983808e) (w 0x261e47582f8930b 0x262e17089898b7e 0x14fc4c6c96f0dc9 0x26464bd86bc931f))) (q (q (w 0x264e36586e90c4d 0x4f2472c8e50d91 0x96c161499581e2 0x248436a499784aa) (w 0x266e2d785bb1333 0xbe44cec8d70565 0x268637085c4933f 0x268e0bc80010bf6)) (q (w 0xb0a4d2c5230b5d 0x1ba436549a78592 0x15ec4c9826c9353 0x16c421e826c9357) (w 0x17842eb86d30c4e 0x16c221ec6c90d96 0x110c21a826d10ce 0x1a7a21ec43d0afa))))) (q (q (q (q (w 0x5a221c6cb0dd2 0x87c13d435986b2 0x171c2e280008baf 0x178435785408b8b) (w 0x1abe49086be8b8f 0x762364c5930af9 0xa343c546cb83d2 0x26b6148871c90cf)) (q (w 0x4f22efc5df0c71 0x13f427749af80f6 0x26c643786e489df 0x82431781c30569) (w 0x164c21e462f8bc2 0x26ce29285b2887b 0x190a331c8930cc5 0x74c10245db8bb6))) (q (q (w 0x176e2ed86c29127 0x15fa4dac57305fa 0x102c24f49b7844e 0x244413649b98206) (w 0x40c24d49bb85f2 0x1ad636286b4937b 0x7c410249bf8c6a 0x6bc10249c183d6)) (q (w 0x270e11382b2835f 0x189c358c6e90d61 0xad44df85408c4f 0x271610c8206937f) (w 0x9aa4e3c5df0561 0x176610f85d90c52 0x192c314c6e10cd9 0x196a336c30b07ee)))) (q (q (q (w 0xdac325865b8dc2 0x12bc47e49c98616 0x272e23285b291fb 0x17024e6c8250f3d) (w 0x1fc24e49cf8aae 0x26ba4e9c49913a3 0x3fc24e849f09aa 0x275e26e83c693ab)) (q (w 0x115c196846d0631 0xd2c19b49d988ba 0x116a4edc45d08ae 0x11724eec471065a) (w 0x155c2b949df80fe 0x278e36c86a093c3 0xf2243dc87b0339 0x12c424e49e58666))) (q (q (w 0x27a6258831893cf 0xc624f5c4b10931 0x11c1e249ed884e 0x126c03b845693df) (w 0x2c407f814293e3 0x27d61c8849a93e7 0x116a4fbc1810439 0x11c418c488f911e)) (q (w 0x1fc22b49f988da 0x27f626d813c93f7 0x116a4ffc17b0549 0x108418c4a0193f2) (w 0x281602188249407 0x16c2503c4af13d1 0xefc0a04a0988ca 0x283626a813e9417))))))) (q (q (q (q (q (q (w 0x1702507c3bb08a9 0x1ad42a1498f931e 0x284e0cd85189423 0xf22483c3e1120d) (w 0x6c40ce4a15808e 0x286643d8282942f 0x286e3f184c10ff9 0x17862f086e50b81)) (q (w 0x192a50ec4c10f29 0x268618580011342 0x268a50fca1d0f21 0x97c2d14a218442) (w 0x1eac26087a69447 0x1ca4260872c944b 0x28a611e8282944f 0x24143ef84bf0fb9))) (q (q (w 0x1fc426287e29457 0x1e442628792945b 0x28c611e82c6945f 0x28ce2ce859b10e1) (w 0x28d63f384c50fe9 0x28de38684c50e15 0x28e63fb84c50fd1 0x28ee3de84bf0f7d)) (q (w 0x28f63c984bf0f29 0x28fe39584bf0e59 0x9b43c5828b0e41 0x290e0b2813e9483) (w 0xcd2276c4fd09d9 0x102422b4a458696 0x29262158584948f 0xbea525c4030936)))) (q (q (q (w 0x58c495499d933a 0x29361bb83c29257 0x1e6c1918791120e 0x293e18d879909d6) (w 0x127a2e7c5cf02f1 0x25409749f593ea 0x8f42c74a51898e 0x295628a84ee94a7)) (q (w 0x21ca52bc23104fd 0x1a0437a4a598b26 0x29762e1848b14b7 0x297e008829d0185) (w 0x29861b083671341 0xbe2531c37b0931 0x243c17c4a6585c2 0x299e08082c2921f))) (q (q (w 0x122c2f0c5e10cfd 0x29a62ab853e8cff 0x19aa535c34f0031 0x23661ed830b11b2) (w 0x2682536c345082a 0x11dc18c4a6f87de 0x38c2474a7188f2 0x97c1604a7386ca)) (q (w 0x3840974a7584b2 0x1bfc0a4871a94ef 0x6600c806c8293 0x82253cc33308b9) (w 0x217434341af835e 0x35c0de801690bb 0xf9426e808f01aa 0x20b439f890709ae))))) (q (q (q (q (w 0x12341af84a7078a 0x1c84048885d0922 0x4c4528812f0062 0x37c1fa879910be) (w 0x5860b0814090bb 0x15c2420c3711081 0x5e42938a7b8422 0xc2c32886910c06)) (q (w 0x170420d825105be 0x149e35e86e50b76 0xbe253ec23d0b0d 0x50a53fc2db049a) (w 0x29fc2de4a81815e 0x14bc53d4a7f85b6 0x2a0e10f858894f7 0xb0c3c64a858b22))) (q (q (w 0x2a262f9826c950f 0x1bee2e186fb0cf1 0x217c41e4a8b8896 0x2a3e37a85c2951b) (w 0x1b9e37386e90de9 0x2a462dd86f58b86 0x1c82329c6530615 0x1b942de4a9381ae)) (q (w 0x2a5e0598456952b 0x246c3514a998852 0x2a6e286891b8b86 0x1c8254ec79f0a4a) (w 0x8fc2c44a9f815a 0x1e422b4a999532 0x2a8e43385ae9543 0x143434e86f30da6)))) (q (q (q (w 0x14940f7855309c2 0x115418d879f0aca 0xc4c3cc85910852 0x21ac2d94aa58f36) (w 0x1e6c3cf85250a1a 0x23ae47585c0954f 0x1e6a554c6f90b85 0x23442864a9d953a)) (q (w 0x2aae03c89d891a3 0x1e6454c8aa50b12 0x1b145544a998626 0x15bc361c6c3154b) (w 0xf2c3cf8525155b 0x2a6451e83390786 0x115254cc79b0aaa 0x2abe189879913f2))) (q (q (w 0x19e2558c1450279 0x2745454ab38d26 0x170c37385c09517 0x2ade2708a9c956b) (w 0x138454d4ab98b0a 0x159429281ef0aa6 0x130418987990f3e 0x2abc3c983230f22)) (q (w 0x1e5454c8791066e 0x177c37e4a998f36 0x162215bc5c3056e 0x12642158aaf80fa) (w 0x16ea54cca99093e 0x1bc425386f30dca 0x7ec08e85c30e7e 0x1e642b2807d03f2)))))) (q (q (q (q (q (w 0xc4c3ca8a3d0aaa 0x10ac21785910b1e 0x2a8444685470b0a 0x16142c784290856) (w 0x15ba2a3ca990a8e 0x299254cc857109a 0x19243164abb8c8e 0x170c13686fd157b)) (q (w 0x2b0604b8291157f 0x16ba561c16d09bd 0x2b1643385c310d2 0x1b9e2e186e70b79) (w 0x1a0a563c1630279 0x1e3236bc6d70db2 0x10a45504ac98582 0x1462565c5850b1e))) (q (q (w 0x21f60bd853510fa 0x1e64189856509d6 0x151e2a384eb0b1e 0x1152566c07d1495) (w 0x117c22a4acf866e 0x2b4e19c83c295a3 0x75256ac0b304fd 0x28143ad4ad78482)) (q (w 0x1be42b885c30986 0x1a8c37986c50d7a 0x1384292850d0d3a 0x1e6c3cf8ad70aa6) (w 0x1b4c13e8aa2940b 0x14340ce869d0de6 0x23342d1852502fa 0x16242c7859109c2)))) (q (q (q (w 0xf0c1e2831b140a 0x1a763cd879f0f32 0x1e64502c2590b45 0xc8c22b87929547) (w 0x1a842d9850d08be 0x24437986d90da6 0x170c55f86f10dee 0x2b66292878b10ce)) (q (w 0x1cfc3ad815d0235 0x209425380df01d6 0x18e42b885c10566 0x1bcc32486bd0dca) (w 0xb442e186f10dfa 0x8cc11e878d05ce 0x1614270852515b2 0x1e7c1d0821f1546))) (q (q (w 0x1a743c884c10f36 0xe4c1ce83990ac2 0x15542a387990632 0x14942c88ac49547) (w 0x2b140ce827c958b 0x162446685a302fa 0x1a743c884c11546 0x15841cc83930aaa)) (q (w 0x151c18c879b0f3e 0x12643ca469d8f32 0xe741c9869d1547 0x1a763cc85470632) (w 0x13ac2c78ad70aa5 0xc641c985610d3a 0x9fa2a3c7990a8e 0xb44564469d80f6))))) (q (q (q (q (w 0x101c18c4ac58592 0x2b5e04e812e9593 0xa44432c8650b65 0x5b43904ad98f16) (w 0x16cc412829b15b7 0x2b7635e86d30ae2 0xc2c34a86e10c95 0xf442cd84e915bf)) (q (w 0x1a942b788570a1a 0x1bcc34986bd0da6 0x149422386730cf2 0x13a446846738646) (w 0x1c1434883d50d32 0xc2c390816d0ca2 0x118c230846509be 0x28bc191867308be))) (q (q (w 0x10343c98ad30f22 0xe041c9839d0732 0x15dc3cb87750f1e 0x151c1f685550a6e) (w 0x19ce3cd879f0a4a 0x1e643398ac90a8d 0x19e6292850c8ce7 0x154a468c16d0e09)) (q (w 0x7542a94ae186be 0x158618c83930ac2 0xc2a571c0810b0d 0xcd428b464f8c9e) (w 0x1482573c52315cb 0x2a3a444c5171112 0xad4318c6310dd2 0x168c12f82c295d3)))) (q (q (q (w 0x158403f80810b0e 0x19cc3cc84eb0a8e 0x2b4a2a3c547080e 0xc64483856186e6) (w 0x2bae1ba89ea8ce7 0x16442df4aed8f2a 0x2bc6075848e95df 0x1c82328c6510615)) (q (w 0x11cc5538af38536 0x1d6c058845708be 0x2bde26185c295eb 0x2bd457b89eb0f29) (w 0x143435186c50df2 0x15341e184e10636 0x1e7c292837307ba 0x21a42d946a38f36))) (q (q (w 0x1612362c29115ee 0x28142c746f989c2 0xa6c55348698b0a 0x27ae3cc886909c2) (w 0x63c18588fb0c19 0x16cc287859b053a 0x1b6436986a110ae 0x2bdc37886f70de6)) (q (w 0x1dd43c7875b0d8a 0x21a427085250f2e 0x2d456c429d8f32 0xc7c193845d053a) (w 0x149426089eb0636 0x1c84576879b0f3e 0x1e44567845f08e6 0xc641c085470d46)))))))) (q (q (q (q (q (q (q (w 0xc8c54d429d8f32 0x149425f86730f22 0x21a4270879b0f3e 0x2bb414e87930f32) (w 0xbe214ec7990632 0x1a1a193c29b02aa 0xadc3c6460d8d26 0x127c0e180df057e)) (q (w 0x9b215fc21f0aa2 0x21fc3cf4687813a 0x23c21846a38f36 0x23ee2368ace8d8b) (w 0x10fc2d949eb945e 0x28163c5886704da 0x57c54dc0af0279 0x394075873f0eb6))) (q (q (w 0x1e3416882b301be 0x18b431c8a05047a 0x1bf437986490da6 0x1e7c29285c30de2) (w 0x18b610f879b153a 0x161427085890f26 0x28161bc854c8c73 0x2a9e2ad84a50b75)) (q (w 0x1b84372864b0616 0x118c37886950de6 0x18b435185c309d2 0x15dc3cb87750f1e) (w 0x9f2316c79f0a6e 0x143c14288670312 0x1b6436986a10b5e 0x170c37886f70de6)))) (q (q (q (w 0x1494316858f09c2 0x16443cd84130f3e 0x18b63c98639053a 0x163a318c6310565) (w 0x115418d8aa1156e 0x2a7a31cc29d08da 0x18b2325c8670536 0xc8c55c462d8c72)) (q (w 0x1e6c25788830f22 0x18b43ca829d0c73 0x234426f46a18f26 0x199a378c3cb07aa) (w 0x243a333c3b1154a 0x5ac232829b12b2 0x137c3828721028a 0x199c1e583d50de2))) (q (q (w 0x1e443cd83230f3e 0x10ac24c888306be 0x1e5414e86a10b22 0x18e2333c7930c5a) (w 0xa743c986670852 0x2b3a31cc62d0f2a 0x109c44646679106 0x18b43ca8639159e)) (q (w 0xafa350c589053a 0x1e542a386a106ee 0x199a15fc5890c5a 0x18e415f84290856) (w 0xafe14e862d0f2a 0x28f4316c4af1105 0xc4c3cc8aaa8c73 0x1432333c9eb0c72))))) (q (q (q (q (w 0x1a862c884e1108a 0x16242c785250636 0x199c3cf84550c96 0x27ac31c846d13b2) (w 0xa741898799057e 0x37c246429d8f36 0x170c52d848c857f 0x1bce19183b08ccf)) (q (w 0x163c120887d03a9 0xa7449d84eb0f32 0x2b342c7429d8a8e 0x21f619984548def) (w 0x4c2446c29b121d 0xc6c1db48d18072 0xa743cc8ac894b7 0x168628185a0953f))) (q (q (w 0x168a466c5031199 0x13fc29945a38a06 0x14d627f85348a67 0x158a2b2c5010ac9) (w 0x10ac51145638a02 0x72e0b881ca9447 0xcaa298c4f70a61 0xc0c1b7432b8602)) (q (w 0xdb6181836c86df 0x8b21b5c30306d5 0x5cc115422d82e6 0x8a60b982288457) (w 0x157a0c7c16f031d 0xc141fd455f89f2 0xfde18283f687f7 0x7221fcc30507f1)))) (q (q (q (w 0x5bc0c841c982e2 0xca618083288323 0x1392273c17509cd 0x5d427444e582ea) (w 0x2596053896489d3 0x230a41ec4c31079 0xc1453648c382e6 0x29861818a6094db)) (q (w 0x2537c30514dd 0x174c00045d18ba2 0x17262e480008ba7 0x22e5c5cb0001) (w 0x17ec0bc40018b9a 0x17ee2fe81788b9b 0x5e22fec5ff02f1 0x180c0bc45ff8c02))) (q (q (w 0x6b630781ac82f3 0x94a300c62104a5 0x193418542538c46 0x132e34784ca8617) (w 0x18022e1c6fd0b85 0x1b640d646018dd2 0x17ae34985ea835b 0x94a2f2c6490bc9)) (q (w 0x1b8434a42538c92 0x181e37086068c07 0x19ba307c6e10c21 0x1b8c2e446118dc6) (w 0x17ee37185fa8b93 0x172a185c6e30615 0x1b442fe45cb8da2 0x1886368864e8bfb)))))) (q (q (q (q (q (w 0x1aaa311c6bb0d2d 0x1aec00046498d76 0x17fe35d85fe8003 0x197a326c6910cad) (w 0x1a442e8464f8d22 0x194634886508ba3 0x174a30bc63b0c2d 0xc1c27345d38c76)) (q (w 0x139618384e489cf 0x139a274c30709d1 0x13d427244e789ea 0x13a627a84e889cb) (w 0x288a278c4fd09e1 0x131c56b463b8a06 0x197e2638a8a8caf 0x19be23184610ca1))) (q (q (w 0x19dc34c868f888e 0x1e5c54e890109d2 0xfb429b85770f1e 0xc8c14e8a9f0702) (w 0x28f43c986730f22 0x2a7c189879b0f32 0xf2c1f388308d23 0x1a5618d83c28d27)) (q (w 0x1a46348840d0539 0x1244226812d0771 0x2aa4340867711ce 0x153234bca8f1202) (w 0x293c5178375156e 0xdd43c986730a9a 0x151c3cc86910812 0x19ce54f8313053a)))) (q (q (q (w 0x97c0ea807f0585 0x2042c385a30302 0xa743cc8ac90626 0x19cc2a384eb1276) (w 0x1a461b286f28ce7 0x1494355c5570add 0x1aee3cf86730f3a 0x16f4368c2ef0b5d)) (q (w 0x25b449086d30ae2 0x1b665548a8f10c6 0x1e2c36f8abd1481 0x192c05a80ab0b5e) (w 0x130c464875b0122 0x14942ab86d9147a 0x16143cf821f0b22 0xc643cd84ed0b1e))) (q (q (w 0x19cc3ce87950f32 0x2aa44b686ba8dc3 0x209235dc3cb0f36 0x2b742b8846515b6) (w 0x2aa443184df12da 0x1e7c2ab85250d76 0xffc20f8793147a 0x1e743cd86e10842)) (q (w 0x1aee3cc83190ce6 0x1aec370c4030ded 0x19cc27687990632 0x1b8e16782f88d77) (w 0x21c2374c29b14c9 0xa6c17e46f3868a 0x1bf603d8a188def 0xb1c16181eb03ad))))) (q (q (q (q (w 0x288e431863c9193 0x1a042df88470919 0x29064318a8f0dca 0x150a545c6c30ae5) (w 0x174430f4a9f855a 0x1b642c88ae2954b 0x103451e4aab8a4a 0x1e7c43485571556)) (q (w 0x1e743cd84ed0f32 0x2aae35d83130ce6 0x24662d889190891 0xf743498a2f0d85) (w 0x83410881789573 0x2b742ce85710cde 0x1e5c43186d90d7a 0x2b4a564c7750f1e))) (q (q (w 0x117c2234acd86e2 0x216c5648ab309be 0x2b343c88a2f0646 0x102429287931572) (w 0x21a43cf855707da 0xc4c1c08aab0962 0x1e6c27687990d76 0x46235dc6730f3a)) (q (w 0x2af41364aab81e6 0x29262108a489573 0x108e2c384230b1d 0x17d61dc85f50261) (w 0x1e4256bc37d0785 0x1ad45544ad990fa 0x2b763ce879f14d2 0x13041ff8a630f29)))) (q (q (q (w 0x28f2576c791145e 0x29a257ac40307fe 0x13841b285c1131a 0x12e4524879512b2) (w 0x26362ab84a1095e 0x2b942c885230db1 0x155c56e84e10b0a 0x146257bc79f0f3a)) (q (w 0x1b643c5852304f2 0x164410f8091157e 0x2b7427084230b0a 0xd9457b84570c96) (w 0x26342ab8a630f2a 0x1e6418c879f0f22 0x9e6339879d0d76 0x222257cc4e115b9))) (q (q (w 0x1e541b28af9066a 0x1e443cc840307fe 0x2bee339879d0d76 0x1e54236836515ed) (w 0x263457d8a6304f2 0x1aec339879d0f22 0x9e63cf87990632 0x12e457bc9591569)) (q (w 0x20942b94afb8942 0x2bfe1e583e515fb 0x2c06099809b0ba5 0x1cfc44c886714c9) (w 0x2c043ad815f0276 0x2b24018852d0ca6 0xd8c1b483c3078a 0x1dd43c7879706be))))))) (q (q (q (q (q (q (w 0x216c2ee863d0826 0x155c43186bd15fe 0x175209dc1450f3e 0x16f4297836385be) (w 0x29fc34d85910db2 0x1e5c27084e70b0a 0x1b9431e85770eea 0x4ec5514a7f90c6)) (q (w 0x51453f8add06be 0x218c35e8aff09be 0x2bec282887d0f26 0x4ee3ce879f0aae) (w 0x87c560823f0f15 0x10a43c987210b12 0x101c09d846d08ee 0x20944ac82fa8277))) (q (q (w 0x1aec09d82789547 0x4ee33987990632 0x1e743c8898d15d9 0x12bc43e8a3c84f3) (w 0x22d44a3498d884e 0x11b443e4ac9947a 0x2bd413c898d1592 0x1aec339879f0276)) (q (w 0x123a09dc7990632 0x129c07285c111f2 0xc6c444427985ae 0x2b7433484e10762) (w 0x26824c6c79910b6 0xbea576c325063a 0x21c257ac2d10bb6 0x29ca57dc52f0a5a)))) (q (q (q (w 0xfb437c4b03894e 0x2c164b685728df3 0x14fc18d84e11111 0x1af449f896f0762) (w 0xf2c1f388250ae6 0x25bc270853e960f 0x17041f686e510d2 0x128425d89590cfe)) (q (w 0x29ca584c3130f32 0x1cfc4ac84a70bc2 0xa6c1ea89b48bc3 0x5ac3908705104a) (w 0xbea4dac14502d2 0x5943238a73904a 0x129c2e0875b0dde 0x26d439f89590bc2))) (q (q (w 0x2c1c58484df028a 0x1e641b2879f0aae 0x19cc3ce813b0d76 0x128425d8af68bc3) (w 0x25642538ab4936b 0x288c17e4af78e7e 0x2094584c29b160f 0x2c2e0b4816b0e42)) (q (w 0x137c57bc14515ee 0xf743cf8557136a 0x1e7409d85e10f22 0x138457345e18ce6) (w 0x4f40378116936b 0x2c362e9869a95cf 0x2ad2357c6af0b79 0x1622587c4a705c2))))) (q (q (q (q (w 0xb442c8878d0482 0xfb424085c10b76 0x1e441e1831b088e 0x229a588c35f06ca) (w 0x1384434888907da 0x2acc5888a691627 0x2a3c42d86b11242 0x1e7c2ab87990f26)) (q (w 0xd9447f87909623 0x113c4444b1586be 0x1e6456e84e114fe 0x1e743cf85570a0a) (w 0x29fe3ce8b15029e 0x2c5607880b113f9 0x1c8458a8a7f0eb5 0x2c3c39f8b1108e6))) (q (q (w 0x4ec18986bb09ae 0x1e7c2ab85e108be 0x19c22f0c6730f3a 0xfb42c44a7f8ba6) (w 0x148c0c4851e961f 0xa644d14b118636 0x1401982d905ba 0x4c409782fb05fa)) (q (w 0x216c43185dd0c7a 0xc40a042d9939a 0x2ad62ab8ab485bb 0x9fa58bc79d0f3e) (w 0x221a58cc23f015e 0x155c5454b1b843e 0xf9c3cf88251517 0x4ec339879d0796)))) (q (q (q (w 0x1504012836a963b 0x139c1e8853f06d7 0x175434d86610ca6 0x12a42d3820d0ade) (w 0x16f417d8299052a 0x1cfc4ac8a650b82 0x155c3ba878f0f2e 0x83451985bc963f)) (q (w 0x70c2b98ac50422 0xc7429f8541074e 0x22243c884e10b06 0xfb4223831b0786) (w 0x1e3c3cb87990932 0xe9e3cf85570eea 0xe9c1af8b1315b9 0x248435887930f32))) (q (q (w 0x2acc43186bd151e 0x2c7a1d3c79d10b6 0x137c390814502d2 0x1af41d3845f08ca) (w 0x218c35889210c7a 0x14142bb8793151e 0x12c41c083130d76 0x2c7409d85e10f2a)) (q (w 0xe9e339879d0f3e 0x1cfc16880fb0f19 0x1d6a519ca6505f2 0x5540a7873f01ea) (w 0x2be2519c29b1466 0x102424c886906be 0xc4c3398799074e 0x4ec2f087950962)))))) (q (q (q (q (q (w 0x178620e8870874f 0x1d6c19980b110a5 0x28f426084c30f22 0x103c24c46738f2a) (w 0x252a589ca2f06e2 0x27d424c837101fe 0x19cc2588b130812 0x4ee35d813b074e)) (q (w 0xe9e42d85dd025d 0x123a339c9210b7d 0xec235dc4c114c2 0x2a406b4b138636) (w 0x2c7e37a85be963b 0x12e42508b2192b2 0x1e6418c87a10b26 0x2c43ad4b238276))) (q (q (w 0x27ac51e84c313b2 0x12bc3ca84211646 0xbe24f5c7990632 0x23e42464b258c8e) (w 0x12344a08448964f 0x2ca61fa8465012a 0x4f418d80910899 0x38c270875b1112)) (q (w 0xfd4246857901be 0x130456c4b2b8f32 0x281256cc795147a 0x25c48c4b2d8aaa) (w 0x27ac56c8b229233 0xc642578421084e 0xd9433f49eb8f32 0x288c17c467f8aae)))) (q (q (q (w 0x39459385be95b3 0x25ec5954b2385ae 0x2c9e372891711e2 0x2cae377864705fd) (w 0x2cbe2b786630761 0x29044d4821f0af9 0x17dc17e4a41951e 0x119414d80950892)) (q (w 0x57c41287210eb6 0x17de0a2816b02d2 0x15940f78ae1165d 0x14941918a050aaa) (w 0x1e443cf879b09de 0x1a6418d868e95c3 0x15e427084e51112 0x2a3c42d89a91566))) (q (q (w 0x38c594468f8a0a 0x5940b6875b0e42 0xb8459385be9653 0x2a9a593c593094e) (w 0x2b84431868f0dca 0x11ec3c787970f32 0x164c1fa85370f3e 0x2a9e1e5813b0f42)) (q (w 0x1e6c376896d1061 0x129c1708b270b7e 0x462570c5930f3e 0xa6c1648721011e) (w 0x1532593c2fd05f6 0x16ec1af84e10aaa 0x25ec490848b0af2 0x2cbe31e863f11e2))))) (q (q (q (q (w 0x21760a8885d164d 0x2c9c16880f30f19 0x2c744334b2785f6 0x24ac3c688cb050a) (w 0x2c9c0ac8721011e 0xf94382885d0eb6 0x2b8439f8a2309be 0xf2c55383e5104a)) (q (w 0x27ac3cc831909be 0x217609d87a10f3e 0x129c5948b2f14e5 0x5142fb873f12b2) (w 0x1e841fa859310ba 0x16fa42ec79f0276 0x164c25382e111da 0x1204589845491db))) (q (q (w 0x2b142de4a7387da 0x28142aa856503de 0x15f42bc821f09c2 0x2bec2d74aa788f6) (w 0x192c16d82df0ab6 0x29cc22b85bf0b76 0x26a43348aa707da 0x2a3c42d86d30dca)) (q (w 0x1e3c3cb879110c6 0x1e6418c84130eea 0x4ec3d085930f3e 0x29ce4f584df0796) (w 0x23b2505ca0b08b5 0x7bc2b24ac582ae 0x1534589c55315c3 0x21f41dd84ef163b)))) (q (q (q (w 0xa6c5494b2788aa 0x1d6a549c2850c96 0x544164878d1556 0x288c17e82f71196) (w 0x1cfc59384251526 0xf943828825158a 0x1e6418c84df14e6 0x21743c9879f13d6)) (q (w 0x1c82212c13b0f42 0x1bbc0b686470dd2 0xb8447685bf104a 0x1ba60a28593094e) (w 0x5143748b0b0e7d 0x1e7c09d87a1084a 0x1ba6572879a884b 0x1e4442ec3651319))) (q (q (w 0x1af42928aff0f36 0x137c1e588630db2 0x4ec3d0859313d6 0x10943ce879f0aae) (w 0x10943ce855715ee 0x87c45744258f3e 0x29ce14d8a58931b 0x9fc1418889142d)) (q (w 0xc6c10f84e10f16 0x15f42bc8091012e 0x245c4bd8449088e 0xa6c2c985b10da6) (w 0xfd423b872108be 0xc64212846d0f26 0x109609d87a10f32 0x298248cc2911231))))))))) (q (q (q (q (q (q (q (q (w 0x16b250bc325063a 0x13924dac579136a 0x101424d4a93961a 0x2bde1bb849c9557) (w 0x138c42b897114d1 0x288c51949718b26 0x1d6c16c873e9617 0x1e3c3cb816302d2)) (q (w 0xb6638281450eea 0xa14433807704fd 0x15ec21b821f14b2 0x1e6c44484e10af2) (w 0xd7c1d8831b0646 0x164c3cc84990936 0x216c33489010d9a 0x1e6418c8791080a))) (q (q (w 0x138c3cd4b0d8796 0x1e742788add1112 0x1264441835f0776 0x2c3420287a10f32) (w 0x4ec3d087990632 0x10943ca89eb09be 0x2c9e1fe89f0961b 0x2c2c390816d05b1)) (q (w 0x1b9a16cc49b01be 0xb62373c79d0aae 0x2c9c3c98b0d080a 0x1e544f587990632) (w 0x2c2c24d42d9884a 0xb6420f84770e42 0x1e6418c84250f2a 0x2c422b42d993d6)))) (q (q (q (w 0x1e54261875b147a 0x137a212ca3d0802 0x28cc57f872102c6 0x1bbc376864712da) (w 0x1e744ac85570b7a 0x251c24d863901ea 0x1e7c2c98405145e 0x10963d08425164e)) (q (w 0x1094236841f1591 0x1e6418c813b05b2 0x129c59142d993d6 0x15742ad8870884b) (w 0x27ae27888888c73 0x2b2614d82d1121d 0x1e4a446c2e11119 0x37c24e4aff87ea))) (q (q (w 0xddc58e4b0d86be 0x2c8e1f68456963b 0xbf4593c5db0ae9 0x2c9e59382fa9653) (w 0x2cbe07184a70919 0x1c8237ec0810df9 0x5140b488250dee 0x87c16146f782d6)) (q (w 0x1a0a599c0df1663 0x21244da4b358d9a 0x26d635189010d9a 0xcaa52ec36514b9) (w 0x6ac298432b8012 0x2ce60558456966f 0x24ea59dc3ed0915 0x24842dd4b3d8386))))) (q (q (q (q (w 0x15d40d385ae967f 0x155c2dd4b418a5e 0x265604889949687 0x2d1622d807b08a9) (w 0x15ea2afc6b90abd 0x13c428b46b989c2 0x2d262758a04968f 0xcae1da832b0761)) (q (w 0x15325a5c4eb10d1 0x2b422d4b4d89d6 0xe241c283b0969f 0x16b459b85b096a3) (w 0x1ae610f86b8966f 0x16f25a9c9af0935 0x5e42ae857303c6 0x1a64272857b048a))) (q (q (w 0x2d042d6852d0ca2 0x2124366859314b2 0x25b454789211202 0x3e424d4b559552) (w 0x9a413f878a96af 0xa14048857d043e 0xfde1fb857896b3 0x7c1b74b5b92f6)) (q (w 0x116a1b7c3b70762 0xe1429f4b5d8636 0x10244f84b5f871a 0x2d665ac844896c3) (w 0xa725b1c33108a9 0xa763cc8b4b061e 0x15925b2c5931685 0x154c2a381ef061a)))) (q (q (q (w 0x21422a3c4eb169a 0x14625b3c31b0a46 0x168a5b4c521069a 0xe445024b6b84be) (w 0x9b25b6c4eb169a 0x9041634b6f843e 0x2dce31e82fc96e3 0x2dd61ba89d115d5)) (q (w 0x1f413f4b778962 0xa14433807716f3 0x2dee24d859310e6 0x17542ad82d50b79) (w 0x89434c869b0cde 0x10dc2bc857d09ca 0x1bc41d88b410646 0x1e5c22f84650e42))) (q (q (w 0x2df62c987750f1e 0x2484334896d16f6 0x216c55486cd1092 0xd7c3cf8901151e) (w 0x2dee29b87930932 0x12cc39f82d7163d 0x21ca5bfc5930942 0x19a44b68b7d16b2)) (q (w 0x19dc36688491242 0x2404547885b1552 0x1fc24e835f0f3e 0x1e4c5bf8b7b07da) (w 0x2d6629b87a10b26 0x117c3cd869309bd 0x2aa44b689b50d1e 0xb641c0879f0bee)))))) (q (q (q (q (q (w 0xe943c787970f32 0x1e541fa85370b26 0x248455345f78f26 0xc344808a8f0d9a) (w 0xfd42c983a50bee 0x17de39f87930f2a 0x1e541fa8593084a 0xaac2df468f8f26)) (q (w 0x1a04490857d091a 0x26d64808a8f0d9a 0x1e541fa868f0942 0x1e842c9879316b2) (w 0x155c16885bc8d1f 0x24843d085930f3e 0x1e34347879d151e 0x16b45b384468d1f))) (q (q (w 0x1a2c23084170d46 0x1e5c2de85bf0ab6 0x1e7c09d833d0f1e 0x162406f891496b3) (w 0x145c3cd49158936 0x293c5b3c3230a46 0xf345a8856f0636 0x1e3c3cb85b50d16)) (q (w 0x11ec09d833d061e 0x84414c88ca96f7 0x2dfe2b485ae96fb 0x194c2ea829505ee) (w 0x2d642ae855b0952 0x1e3c3cb85bd0b7e 0x1e7c09d833d0eea 0x232c2d3857096b3)))) (q (q (q (w 0x12ac32985d5041a 0x166c31c85c116f6 0xb445be8b590b3a 0x2124490866912da) (w 0x216c55486470cee 0x1e7c2e18901151e 0x1e4c3ba878f0f2e 0x2d6623d813b067a)) (q (w 0x15bc270831b16cd 0x2d9e1e68b5f16a2 0x83415a810905f5 0x1a2c32985d5038a) (w 0x2c5c2de841d16ce 0x155c46782d116fa 0x2484334896d0f3e 0x2aa432385df0d62))) (q (q (w 0x1e742e18a8f10b6 0x1dd43c7879716b2 0x11ec09d833d0f26 0x2a72084c78d0d1e) (w 0x20ea5acc79b0646 0xfb44344b6785a2 0x2cee1af8b3a96f7 0x175214ec547053a)) (q (w 0x233c2b881db0346 0x1a6c50285550aca 0x149427084e90a22 0xa743cd8b590646) (w 0xe943ba87970a6e 0xc342bb878d0f26 0x4243ca868f0276 0x2484340890113c6))))) (q (q (q (q (w 0x1e7c554896d151e 0x155c54f848e9703 0x2e043ce8b1706ca 0x1a0408487950f1a) (w 0x2a7e3cf8a8f0d62 0x13a45ac83790a8d 0x15dc3c983a50a6e 0x128c3288699061a)) (q (w 0x2a7c252878f0f2e 0x4ec19e81090f2a 0x7140bc4b818d1e 0xd942ab88cf0a86) (w 0x1dd45be8b810f3a 0x1ac42e186470f1a 0x19443cf8a8f1242 0x12943c787970946))) (q (q (w 0xcf40848795153e 0x2dea084c68f0276 0x26c530468f89c2 0x2dee1918446953f) (w 0x1b6429185250dd1 0x164c3ce84f10aae 0x129c2fb46e98f42 0x1e541fa8a410942)) (q (w 0xe9416c86e916ee 0x164c3cf81090f26 0x2bcc52c45f78f42 0x2bce22f84790dd3) (w 0x2d541af84370761 0x15e41f683f10932 0x145c2ab855b09c2 0x20c4412879b0ae6)))) (q (q (q (w 0xf2c1f483530692 0x1e4c3ba878f0f2e 0x216c33489010d9a 0x2d562c98aa912da) (w 0x5b439f882512a5 0x29ca5c0c14502d2 0x2d5426f4a7388ca 0x29cc3908b8115e6)) (q (w 0x25642df4b558f26 0x24845aa84a10966 0x1e842c9879f151e 0xfa457e4b558bee) (w 0x1e7437884df0aae 0xfd45208aa70942 0x1c845c08b550f2a 0x17dc1868af314e6))) (q (q (w 0x1e4c1d287a10b26 0x248448086cd0212 0x1e7c554896d151e 0x1cfc4ac83268bef) (w 0x1cfc0ab8aa2864f 0xc9c56d46f18e0a 0x180c27346f18de2 0xb7c1b285cd15ba)) (q (w 0x18e414e85c10f3a 0x14bc2ce859b0f36 0xa6c2d988730a4a 0x1e5c22f84790e42) (w 0x240442487750f1e 0x1e7c54789210d02 0x29ce09d833d0aee 0x145a551c5570f39))))))) (q (q (q (q (q (q (w 0xd7c3cd885115f2 0x28cc2d9849d0a4a 0xd2c1ab87210536 0x4ec3cf845f08f2) (w 0x15cc4288aa29467 0xd2441888250f36 0x4ec1e583e906a6 0xbdc10681789547)) (q (w 0x16e4297859d0ca2 0x16cc43984a50946 0x1c843ca829b14e6 0x137c22f84791466) (w 0x191c3ba878f0f2e 0x1e7c48088490b86 0xbda2dcc13b067a 0x18e414c8a338422))) (q (q (w 0x17042df859d0b36 0x29743478a6894e7 0x1a3e54786b106ca 0x154c50281d10ac9) (w 0xa745ac837909c2 0x12cc3ca868f0f3a 0x1e642508a7312b2 0xe943ba878f0f2e)) (q (w 0x1a042e186470f26 0x4243cf8a8f1242 0x4ec19e830f061a 0x1bdc37841098bee) (w 0x2a8c08485b903a3 0x25b42e186470bee 0x2902084c79f1552 0x2d2a2dcc59307ea)))) (q (q (q (w 0x151e3cc85470926 0x17de1ab835309bd 0x1bc61e6855b0add 0x11cc2a6839909bd) (w 0x2c2c2bc872109c2 0xdd4575849d07da 0x290648086cd0b26 0xfb428b84e10af1)) (q (w 0xd2441884550f36 0x17dc26f83cb07d2 0x74452082d913f2 0x2aa432386cd12da) (w 0x1e643cf85c31202 0x17de3d085930212 0x1ba622f84730dd1 0x193424e835f0655))) (q (q (w 0xf2c3c6817901f6 0xb6c292852f0a5a 0x137c168895905be 0x155c0e885bd0db2) (w 0x248433486e90f3e 0x170c547885b0c8e 0x1dd43cb85f70f3a 0x1e842c981090866)) (q (w 0x12842598b208bef 0x17de3d085930bee 0xfcc24484810d75 0xec42968579006e) (w 0xc6c2ba84e1076e 0x2d1438288250a9a 0x1e5c1f38399071e 0xf2c3ca87a10eea))))) (q (q (q (q (w 0x19361a48b44806f 0xdc3cd885d0f39 0xf2c32682d90d26 0x19a44b681d109be) (w 0x1ba432386cd0d02 0x2404547885b1552 0x164c084879f0b86 0xde2fb87950f42)) (q (w 0x2812349c3311689 0x12ec16c869309de 0x16ec3ce89590aaa 0x1ba44908b650b7e) (w 0xdc250879f151e 0xe943d085930bee 0x1b0c55140378212 0x137c51181d08bef))) (q (q (w 0x11c43cf85f70d77 0x17de08480370276 0x21a418d8331156d 0xc3c3cc84091046) (w 0x115a361c13b08e2 0x16dc2934825881a 0x209432585b30b5e 0xa743cd85250de2)) (q (w 0x24844b6879d14e6 0x1a3c32388490d02 0x24045478aa910c6 0x1e3c3cb87990b86) (w 0xc3c250833d0eea 0x11c43cf86c30f2a 0x42401b85f70276 0x4262728578806f)))) (q (q (q (w 0x37214ec23d04f9 0xc62293c0db00de 0x2b8225ac4b7096a 0x12de2a68553073a) (w 0x17de2fe86130395 0x126a325c40b0935 0xc452d468f80f6 0x20aa361c14308b6)) (q (w 0xbe2415c427072e 0xb4417d483185a2 0x173430781c890bb 0x240436685789483) (w 0x191601c864494b7 0x2cc551c23b0505 0x2ade00980da954f 0x2b6e187831305b1))) (q (q (w 0x2dea56ecaf50ae9 0x163a570c6fb07ea 0x114413f4af3881e 0x2be656f84e695eb) (w 0xb0a57ec3970631 0x21dc2864b0b847a 0x2b7c2744b2189c2 0x2b8e571858495bf)) (q (w 0x2d5627486030b99 0x4fa5acc35f0d29 0x122a5bdc04302ba 0x245c478844716b2) (w 0x2e0e25b89d29703 0x2b4a5c2c3330a2d 0x220a5c3c3c30696 0xdc44e94b89883e)))))) (q (q (q (q (q (w 0x2e3605889629717 0xc620f7c1ef03a9 0x17ec30c4b8f92ca 0x196c1b64215842a) (w 0xccc5a2436d924a 0x196e03c82c28c33 0x2e0a1b6c02306d9 0xcb45a24b8386ee)) (q (w 0x2e262138b889723 0x220a5c9c32f0785 0x16fa4e8c37713a2 0xc2c32a4b958b26) (w 0x83410885d48617 0x14ac0c5850e8cab 0x99e13385ae8a57 0x2e025cbc09d0265))) (q (q (w 0x9144614b8187ea 0x2e6e1af83c49733 0x29a25cec39113d9 0x103454b436b86d6) (w 0x21c05180d4952f 0x103c081849e973f 0x2e8e22783c29743 0x15825d2c3730785)) (q (w 0xdf447f4561861a 0x2ea604e883c974f 0x280a5d5c5910b11 0x26d43c64a038722) (w 0x187411449b58b72 0x13840e18544975b 0x2ec610f8586975f 0x2d5a5d9c2271375)))) (q (q (q (w 0xd5c4444bb5881e 0x1fc03b8a78976f 0x2ede5db85169773 0x11221ccc3990631) (w 0x2bfc2484bbb87ea 0xf141e3835f0666 0x120c223879295ff 0xf1c57f831b0666)) (q (w 0x111a241c60d1566 0x2d943ce4aff87ea 0xb645c083730dca 0xf14199834b0f26) (w 0x1e6456d8907117e 0x4625dec45f0f3e 0x3dc5dfc2c300e6 0x2f0616482d10f1a))) (q (q (w 0x2e0439084730f25 0x16fc4c486e50536 0x137c22f85931782 0x5ac3cc8adb120e) (w 0xbe25e1c0370f22 0x218c14d863d1782 0x1e8409d84790e42 0x2b6c48384df1786)) (q (w 0xdc3c8816b0f32 0x120c42d4bc38f2a 0x4ec3d085930d46 0x2b6c48388bf0696) (w 0x117c3cc80370f22 0xa403e81168907 0x294538808704fe 0xa1414d88670e42))))) (q (q (q (q (w 0x243a433c16b0f32 0x2c043c94bc58b26 0x4ec19e84710ca6 0x4c40748bc50f42) (w 0x219c17c863d0bde 0xc40218bc10eb6 0x2f0c25284a30906 0x1dd43c787970f2a)) (q (w 0x2b6c48384df08be 0xdc3c8816b0f32 0x219c5e287a09603 0x117c5808bb51782) (w 0x1e6456d890709be 0x2c0601b879102d6 0x1e842c98bbd0d45 0x22fc241834b0276))) (q (q (w 0x120e22f80370f22 0x4ec5deca590f41 0x1d6c0a7872108f2 0x117c241804310ce) (w 0x1e6456d890709be 0x120e01b879102d6 0x1e545da88671779 0x137c22f8b010906)) (q (w 0xdc3c88adb120e 0x1e32241c16b0f32 0x1b9453982d10b72 0x1e3c3cb8b810c7a) (w 0x1e4456d89070eea 0x2a1a2dcc799006e 0xa144c482c905a2 0x35406e807700f2)))) (q (q (q (w 0x11943908087002a 0x164c5c887930b72 0xcf40b580370f22 0x90416145b98f2a) (w 0x1e34543c0f710cf 0x29ca3c6c2c905a2 0x218c31e8b018dca 0x1e843c6c78d1703)) (q (w 0x1dd43c787970b72 0xcf426784a10f3e 0x120c25984bb05b2 0x16dc53686a28b73) (w 0x15c4539848b0ab6 0x1af4372860d0aea 0x218c42d820b0c7a 0xd7c3cd806b0a4a))) (q (q (w 0x22fc1e2832f069e 0x241c3ba878f0f2e 0x1e6401b879115b6 0x14619e879f00a2) (w 0x148c24586d70b5d 0x1b5e1e1835d06be 0x1b5c18d86fb0899 0x16243d0859307ea)) (q (w 0x1e414288cd0f26 0x37404880a700f6 0x1c84043801501aa 0x144021875b029e) (w 0x133c16c87950b72 0x120c25084bb0966 0x1e4456d890702d6 0x1132028c799006e)))))))) (q (q (q (q (q (q (q (w 0x13c2241c48b1282 0xc3444483c306e6 0xc6c37d8afe8b73 0x21d22dcc5770b72) (w 0x29c439081590536 0x1a8c37487930b72 0x1e4456d890708be 0x16e62c98799006e)) (q (w 0x1e4c1fa85931369 0x128425d82d91722 0x2b6c48385b909be 0x1c143cc80370f22) (w 0x2c222dcc795139a 0x1a8e23c872102b2 0x1e5c3c646d78276 0xcf43cf87750f1e))) (q (q (w 0x273436b84df0942 0x16e43d0813b0e0a 0x1e6456d890700a2 0x1bda2dcc0370f22) (w 0x1e7c2dc86d79446 0x105c45387928b73 0x1a2c374851708be 0x2d943cd84df0712)) (q (w 0x149429686f70ae6 0x1af43728ab30a46 0x218c42d86d90c7a 0x1e5c2bb859309e2) (w 0x1e4456d89070f1e 0x155c0838799006e 0x137a374c79f0f3a 0x1e8409d86a30dae)))) (q (q (q (w 0x11ec25989d10dd2 0x1c143cf89cd0b72 0x1e4456d890700a2 0xad2028c799006e) (w 0x129c58f45b98c6e 0x1444ac873f0f2a 0x1b9c3cf46378b26 0x1b5e19784ee8d47)) (q (w 0x12c41e184b705b2 0x18dc35189d106ee 0x241c2bb89590b26 0x1e6401b879115b6) (w 0x293c54e42d980a2 0x151e2a38b1d09c2 0x11e43908a23064d 0xb643d0813b00a2))) (q (q (w 0x241c25e86ba864f 0x1e6401b879115b6 0xb643d0813b061a 0x18de19380510f3e) (w 0x2742351c32d1045 0x1e4c1868adb0a8e 0x4ec19386370d46 0xdc3c882d90f42)) (q (w 0x191c0e884de85b3 0xb6458b85c30942 0x1e4456d8907064e 0x25643cf8799006e) (w 0x87c13e403780a2 0x746021814080a3 0x18e216cc1c30a81 0xb2193c59d0b36))))) (q (q (q (q (w 0x13ac4444547872a 0x168c0c085648c6f 0x1b9e05187228d77 0x15542ab85510f65) (w 0x1bde07889288dd3 0x11cc22d415b82b6 0x564373813c8df7 0x18f442e46e7828a)) (q (w 0x242c43187a302ae 0x3c407f80fd0e82 0x1e36207849e8eeb 0x16443c8c5890f6d) (w 0x1dd43738b068f2f 0x1dd2373c7b50426 0x58c3da813d0426 0xa6c39147758146))) (q (q (w 0x10cc37387750f33 0xb843a046e7898a 0x1c1c37388e28eeb 0x4f2373c78b0082) (w 0x21d603c879b82be 0x1eaa453c1d30f65 0x103420587b7158a 0x57c22b87070e82)) (q (w 0x2c409e89fd02ca 0x1e5e3cb898892b3 0x1ea24dac1d3058d 0x1ed410986e712b2) (w 0x25663c580410e0e 0xc6c31e893f076d 0x1e8c22e815710ba 0x3f403f8741144a)))) (q (q (q (w 0xf544ac80f101fe 0x1c1c05887b50426 0x1e2c4718041008e 0x1b9e01886e70f52) (w 0x1702471c4eb0aa5 0x1dc460495985ae 0x1ba2511c7070dce 0x1ba63c58557114e)) (q (w 0x229e296852f0c71 0x1e5a527c9b30f61 0x58c3918ac50536 0xb84454807d00fe) (w 0x1b9c0788741094e 0x1eac51187b50426 0x55c3a0479781fe 0x1e5e511879701e2))) (q (q (w 0x16c42c885930f21 0x1ea4232807b00f2 0xbfc32088490286 0x84c0b187230536) (w 0x5140b287070f6a 0x4fc0af874105c2 0x50c05886e70f2e 0x278217fc6e70f2e)) (q (w 0x39c2e946e78bb6 0xa5416d82f88f23 0xbe412685be8f2f 0x3a42e84a2385b6) (w 0x12ec25c831894db 0x2b161b98842953b 0x2b6e1628257058d 0x1dd2584c7af030d)))))) (q (q (q (q (q (w 0x164c2bc4b178976 0x10a420f8584963f 0x2f060e982c4977b 0x29525e1c4eb1779) (w 0x109c4f44bc78aee 0x81c365820893d3 0x2f260ca85188d97 0x4fa5e5c2ff0eb9)) (q (w 0x2f3e0798bcd82be 0x111a5e8c047078d 0xde24a0c4911282 0x2f4e2a9854f0726) (w 0x19c03481b914d5 0x2f56022820694d7 0x16cc435c86b0a21 0x46c038811e97af))) (q (q (w 0x2d342758b128237 0x1be637c8a689627 0xb25ecc1950405 0x2f6e08b811903ee) (w 0x2f7607184c30261 0x168a5efc32f0631 0x278c2874be182fa 0x2f96113857a97c7)) (q (w 0x15e24c8c9910add 0x1e42c444438886 0xc64213849a97cf 0x115c1a5842793ea) (w 0xa2c4dd4be988ba 0x2fae12b82ec9377 0x50a5f6c2cf1375 0x108457e4bef8cb6)))) (q (q (q (w 0x2bf61a4849f093a 0x67c5f8c17b03b1 0xf1a0cfc6cb115a 0x285650a897592ea) (w 0xbe2447c88f078d 0x244e167828b1226 0x276a49ec0b11279 0x21242d74bf38816)) (q (w 0x2fde204858e97eb 0x2a025fcc1990501 0xb0c3de4a81808e 0x168a5fdc2c905a2) (w 0x6d40cd4bfd8852 0x244a5ffc5170a42 0x55c17d491382aa 0x5644274c01859e))) (q (q (w 0x244e04b89129807 0x7be2a981ef0a99 0x1caa602c3570a3d 0x2bf41e24c078162) (w 0xcc418c4afd8792 0x302e27185789813 0xca2606c2270af9 0x15f2185c3010616)) (q (w 0x89c1354c0f9352 0x13fc5c288089823 0x223c53c4c1389fa 0x2242447c33313ca) (w 0x268a4f2c41f089e 0x159260ac30709ea 0x117c5ae4c1783f2 0x30662c985ae96bb))))) (q (q (q (q (w 0x109a60dc21f0d91 0x109e22e84570662 0x307607f807b0285 0x9f260fc2270879) (w 0x308e1408c2180f2 0x1622612c9990b79 0xb4c1584c2780f6 0xcbc60242d38442)) (q (w 0x30a605788ee980b 0x16f2615c5931009 0xd2c19c4c2d8aae 0x12fc48188a8985f) (w 0x2012618c8ef120a 0x11945e2890f1756 0xa2c5d5c4bf05c2 0x30a403c890b00f6))) (q (q (w 0x28fc0af874b028a 0x12fc4778c3102c6 0x624317863c9217 0xa2c167891305f2) (w 0x18bc07e8a3a8c5f 0x28fc0af874b028a 0x50c06f8c3102c6 0x241425f89031216)) (q (w 0x50a317c8ef147a 0x221c5d5491381fa 0x18bc3d5807d00fe 0x1d2c0a2890b0286) (w 0x30c40b18a3f02be 0x241425f88ef1206 0xbf442589b28c5f 0x15ea443c29b08ca)))) (q (q (q (w 0xe4c2a9490389c6 0x252c01b49058a9e 0x28ee19183b69217 0x112251ec3d50ae9) (w 0xdd44f34bab813a 0x30a6079813c93cf 0x1f243b880e10ea9 0x153c60b82c49863)) (q (w 0x25143324c17920a 0xb444e385c28ccb 0x7242e88614928b 0x1f0c495876a8393) (w 0x40416349c7830e 0x30d607f89289867 0x30de3b58927030d 0x273a61cc76b030d))) (q (q (w 0xb840ab84a71656 0x309661285ae9657 0x233261dc1cd030d 0x244a61ec5870846) (w 0x1fc09e49138146 0x504023819c987f 0x310e5b483349883 0x3116141807d1535)) (q (w 0x30d2623c0a30281 0x13ac2904c4982c6 0x313627585189897 0x1622627c25b0581) (w 0x6c41014c5180fe 0xc6c2904c53836e 0x7344e082c498ab 0x313e12a8c4e98af))))))) (q (q (q (q (q (q (w 0x2a462cc1630281 0x31760cc804c98b7 0x175462fc69b09cd 0x318e1b283b098c3) (w 0x276a632c0f11271 0x3f449c4c67881a 0x31a60d882069273 0x8ec1418201058d)) (q (w 0x102c4c189f298d7 0xc624c1c1d30202 0x25ec2be49f38802 0x31be2c987ea98db) (w 0x1c62638c593103d 0x138c3d84c738b26 0x1ac1cd802e98eb 0xd84537406580ca))) (q (q (w 0x74c5e94c7786ce 0x31e60e9855297a7 0x2b92587c591161d 0x2b9627e831109fe) (w 0x12f263dc9af1301 0xb0a63ec30d061e 0x40c24f8c7f8102 0x314662888669903)) (q (w 0xc62641c5570edd 0x1bca642c3e707d2 0x78c0d3824b0712 0x15c42de85bb0ade) (w 0x321e29285708de7 0x2422644c01501a9 0x1ac42a04c8b88ba 0xd943b34c8d951e)))) (q (q (q (w 0x32461b2848e991f 0x1432649c0fb0935 0x73c3ad44438886 0x325e19b8b44992b) (w 0x14d2556c5571559 0x1dac4344c9986ae 0xdb25e1c4eb1786 0x122c246846108c6)) (q (w 0x1b9448b88f1088e 0x47439d84a70b76 0x103c03f876711de 0xfb43b287690ec2) (w 0x2b8c2c885a304be 0xe741d0886900ea 0xe041b98b4d0aaa 0x13ac29b876b0626))) (q (q (w 0x624463436d874a 0x7e408e873a922f 0x15542b2827903f6 0x9e629a8a12823b) (w 0x81a64dc17b039e 0x7540ca85190376 0x47449d8c9b1872 0x90411f807d0ebe)) (q (w 0x23bc589835f0782 0x220c2cf842f0ece 0x292421184070b0a 0xccc197836d0632) (w 0x47618d84eb0ed6 0x1b4c06c89ad0b5d 0x1d8c26088631786 0x13ac2c28591023a))))) (q (q (q (q (w 0xdb4213876686db 0x148c0df81c1066a 0x7540ca851916d2 0x474275876b1872) (w 0x284c1a68c9a86db 0x1d741b6817b039e 0x8fc03e807300f2 0xd3627580810472)) (q (w 0x22aa1b6cc951871 0x28121a6c34d054e 0x103419a830d081e 0x13ac2a4834d0b1e) (w 0x103c1bc434d823a 0x4743b5830f10d2 0x26b6275834d120a 0x1f403c84270669))) (q (q (w 0xc64211811d0806 0x1dac1a68905135a 0xd34482837909d6 0x2c4a1a6c11d09d6) (w 0x1dac20688690626 0x47419a834d09d6 0x26b62328918869b 0x119448c827f0eb9)) (q (w 0x1ec03a80d90e3a 0x21a446683ed0102 0x1d944848ae30b22 0xc3c1a58331069e) (w 0x474275876b069a 0x14d41868b1281b3 0x13ac29081b50a92 0x46208ec0d910a2)))) (q (q (q (w 0x394250873b02d2 0x16ba1a6c4910916 0xd343418849051a 0x1d9447789ad0e3a) (w 0x103c206807f0ece 0x1ec13f875d1156 0x974130886907da 0x16442cf825904be)) (q (w 0x148c275876b15c6 0x2d341af80d910a2 0x14840da836d023a 0x47606c885109d6) (w 0x204434830f0c6d 0x36627580d90ed6 0x3642c384230d75 0x13ac08e854f120a))) (q (q (w 0x4761bb83c481b3 0x9661f280450789 0x986174818105d5 0xba627188791551) (w 0x1c92175c3f50905 0x1194391434d88ca 0x120e1a9853486db 0x115a43cc0af1889)) (q (w 0x23942de4919987e 0x2f0e276858e91cb 0x5a129c22504a5 0x3643b94c4586aa) (w 0x6ec0da8206992b 0x327607e88c48377 0x327e186837d1059 0x13f42768195030d)))))) (q (q (q (q (w 0x328e04680dc9943 0x18ba4f4c47113d1 0x130c578462f8866 0x2eae2638baa95e3) (w 0x1a425ddc4bf1775 0x130c59746918982 0x234626488d0965f 0x1932581c4c11605)) (q (w 0x130c45b464d86a2 0x2e5e2638b96916f 0x30520aec15d03a1 0x258443441d182ea) (w 0x2b862608ae090d3 0x2fb20e4c1710391 0x3fc63d4bed82aa 0x2b361868acc982b))) (q (q (w 0x250231cc4f90c71 0x13dc4534941897e 0xc9e27c8326914f 0x2bfa34bc4c90d2d) (w 0x9046284aff897e 0x29762608a5c98a3 0x2caa50ac0471429 0x12fc1754b2b8426)) (q (w 0x172c2f1803e85d7 0x178e24b837c807f 0x31ee21185a30b0d 0x1b72652c37704b1) (w 0x143a36ecaff0b26 0xddc57e4ca789c6 0x32ae007818e9953 0xde2656c69b09d1)))) (q (q (w 0x3c454d4caf871e 0x2bc11f82829963 0x327e64f83389967 0xd7c4a04a15942a) (w 0x14d265ac3c50636 0x2a6a65bc51916d2 0x2e5265cc0af16f2 0x2a409e48f991f2)) (w 0x63e304818e9977 0x230265ec0af0281 0x24142b248c18082 0xcbf8a9e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(12,515043509127709532471063355532),(27,1425502),(31,23576488605834182997917702),(40,101167352037427),(50,53199082463666751791022216),(108,1094503917570736158),(132,111838699131638170830815314),(141,990895282853224588),(142,1058466322915647630),(157,16309092526),(164,5756068777307792465944),(173,10671595673),(174,932332544577421457),(176,716156463458951310),(188,14905419600110310195234),(199,1765440743427858438),(200,1324114368224616454),(207,8634112156677162000526),(214,127243279689435022388150280),(215,96218677321870),(221,128104850071694),(228,2435231450700189876230),(229,1342130966025822218),(232,3652689537967054733318),(247,1058470170803519662),(266,277328793864097631546246447120),(276,1378133375436881971),(277,1378164161762459699),(278,1378164162030895155),(297,1072091137112929527678898708500),(300,113813010899089),(304,12685099164),(307,13872474018164653842471),(316,8523413685532976595112),(334,1094477526137757862),(347,423370803921633306),(351,12765845008632473411666),(361,1414162722278776874),(364,1630397080600928354),(366,87971601760271),(372,4243233078744483151910),(373,34760011924705551143452694),(383,12215115830),(389,247614002861602096447494873094),(403,35365249678820507950317602),(404,12027664488512367419398),(405,6775131975356348764950071230414920),(422,837753099548024890),(428,119308287082633),(433,15089887045795744907298),(437,7343049351103972427222576074965068),(438,819738701038542902),(439,6775141880085588885621298107613254),(460,1067478470241165512),(467,423355959239458838),(497,1026937277300465809),(507,916177787583101432530488442964),(508,1522279351986061395),(509,1522279352254496851),(529,133605831123122),(530,4280068013498871275549),(531,69823878784448976383066262),(542,4243179026750311424050),(545,35063091988392191936053318),(577,15638077608),(602,1026942225773822109),(603,129207784677578),(613,14462675245236683915294),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(659,972878685320454280),(661,1612345298024587305),(664,13282160193960348811304),(665,15638249640),(666,15638003880),(675,111611974123661),(687,14610325769466728251436),(688,8671005660219488985293),(689,15906717868),(690,15906472108),(720,16443654324),(721,16443408564),(732,1562782060006162458),(737,3539038),(738,1751936541212622854),(739,1860046026913366058),(740,1769950939722104838),(741,1787965338231586822),(742,14315123789751604543522),(743,282280554242613596177798856738),(744,1823994135250550790),(745,1842008533760032774),(746,15089887040847405711394),(747,828762947891413043),(748,1896113853172211750),(749,3023169),(750,3514655),(751,3547451),(752,19441987909594579362542394847122489378),(753,1053963822531436699),(754,3547409),(757,3514649),(759,3383583),(761,2547999),(762,232756606401022273084432007182),(763,262473513392650549699564290058),(764,3547423),(765,14499591230488700059682),(766,14647165183078376472610),(767,14794739135668052885538),(768,126034796609696959604080660),(769,3187043),(770,12617998506),(771,3186983),(774,3514715),(775,3186987),(776,3219795),(779,3350827),(780,127008090284239),(781,3186995),(784,14647165200672710262850),(785,3285347),(786,3383607),(787,2974007),(788,3187027),(790,1058466323251216591),(791,14630510679),(792,423371354281492506),(795,8966176092744169619654),(796,279807395206457740615961870370),(797,16443482301),(802,232756605736840407239085965329),(803,3547457),(804,3285353),(805,120960977658010),(806,14430118089),(807,3318091),(808,14942313105852063088706),(809,15052993570294320398402),(810,15089945614031377539106),(811,10551929453568162258970),(813,103366643630231),(815,396364600662482975),(817,3023183),(818,1508763056686546982),(819,423388948615282714),(820,3514703),(822,247615211861235712817831149634),(823,14942313108601580388418),(825,229255959773244),(827,3449175),(828,1612350795918622790),(831,279806791112572900514021892156),(832,3416411),(835,11437373169657520209951),(837,247616118703174372530829410332),(839,120960977158295),(840,100949254004974105169363023),(841,127008090284233),(842,114363102478407),(843,27506272499040244306853919),(846,116010826260658),(848,9039926970414610825272),(849,8966104026902922125513),(853,1657386792460812368),(855,202867680837692),(856,3416427),(858,3481963),(860,1666456668710273139),(861,134706080940236),(865,6774859662702258768415708425093199),(866,73752592536779443454320793),(868,203417369329714),(869,1053944579131490446),(870,3449203),(872,1693417238545539121),(875,1089995918286594247),(876,522479686430556254),(878,4243161012903638253624),(880,133605831172309),(881,1441184320109936669),(883,1445717609974202416),(884,7453326878972119457846),(888,1657386792259280973),(889,4237642502641024136902981601790237691821367330),(890,3121246),(891,87971601817753),(892,109416789780668749611425866),(893,118210788794518),(894,126457998663854),(954,100066027610166),(966,133605361270938),(968,123615100291544634567647238),(971,21475270688),(972,100065759141942),(973,87421711761558),(1041,1094495120471548102),(1042,133605160050838),(1043,196819561537603),(1044,196819561537571),(1045,125359158403281),(1046,113813011112078),(1047,1094493471136932041),(1048,175925820325920),(1049,3383655),(1050,2629919),(1051,11843233051280771596310),(1052,118761685926041),(1053,51681073430560),(1054,10551947470165694996502),(1055,103366643826839),(1056,986402131606118542),(1057,932357836364963985),(1058,197370122666040),(1059,102816283074587),(1060,3449209),(1061,3088705),(1062,3088753),(1063,1441214006923886609),(1064,1094503917638443206),(1065,133605092802710),(1066,1026940026482163865),(1067,1693417239149863000),(1068,8486484160886587252763),(1069,3506270),(1070,175925820260384),(1071,2351198),(1072,423355959239426062),(1073,3383390),(1074,57180913598520),(1075,133603280773274),(1076,133605831114962),(1077,1697914241036107814),(1078,4280153588489935061062),(1079,3383611),(1080,2028448957264014187371642338213922),(1081,63777983365176),(1082,98416962281626),(1083,3481959),(1084,100616455323807),(1085,8486326530506415726742),(1086,1040450275608510671),(1087,522479686094930008),(1088,226507180802104),(1089,1058466873409683663),(1090,4280113056093288464422),(1091,4169428079251955122201),(1092,1040456873416392902),(1093,1094495670428688586),(1094,522465937434320921),(1095,8523422700980246069390),(1096,8412692695292820635790),(1097,1058448728581857422),(1098,133603012305049),(1099,8523418188582915293334),(1100,8966158066798841749654),(1101,1035945575932575886),(1102,129758144512043),(1103,1058448728514674830),(1104,1094477526137757846),(1105,1094478076094898346),(1106,85769423659067),(1107,34156176267245487659581474),(1108,10738720910),(1109,1058439931279917086),(1110,1035927981598785678),(1111,101167352135703),(1112,108205613165563492789141574),(1113,932341891634348191),(1114,120960977617055),(1115,10551947470165694996494),(1116,1049439330438029478),(1117,1040440377856114857),(1118,13577312593941759467568),(1119,113812742217870),(1120,96217938968721),(1121,34458075451054643992690728),(1122,968374535870169230),(1123,170427993702438),(1124,1053945129088696474),(1125,175925820325936),(1126,16443408569),(1127,208914457518133),(1128,10551893412126692425745),(1129,4169450606598625361968),(1130,4169446102449242177584),(1131,2629947),(1132,247613398288011824690650169360),(1133,1044962122311065775),(1134,28411970586423007132172302),(1135,5903674260600472125494),(1136,932341340871843994),(1137,1094503917571096746),(1138,203967192465468),(1139,3481935),(1140,3449143),(1141,176478864769084),(1142,517963988148158493),(1143,119861130018911),(1144,3383643),(1145,3416379),(1146,2580767),(1147,86322065391674),(1148,190772985692220),(1149,8486470664938361307336),(1150,1026942225773895887),(1151,1040449725382910154),(1152,3440734),(1153,13651113095330943262770),(1154,129207784546474),(1155,125358554357967),(1156,117661569892447),(1157,13825851550),(1158,963857741834346575),(1159,522465939313590304),(1160,2629943),(1161,102815008759950),(1162,777500098112323837167787278395),(1163,170435509936178),(1164,972895727750733974),(1165,2941022),(1166,117659958689849),(1167,1040432131183337622),(1168,3416445),(1169,963869287847886934),(1170,14315123807345938333762),(1171,103366643802285),(1172,87971601793177),(1173,12550660249),(1174,133606032556210),(1175,16309330098),(1176,120411020517526),(1177,1058448728581857446),(1178,1062978718233223343),(1179,932341340804694166),(1180,118210050654367),(1181,1094504467595583658),(1182,120410952958111),(1183,3383631),(1184,27506309415048039130251290),(1185,1094503917571162290),(1186,51681006338090),(1187,117659422408799),(1188,125908443971679),(1189,113261375897695),(1190,1044962120432017583),(1191,1040432130981970062),(1192,8486484121853924925523),(1193,51680267993117),(1194,1035930179346415677),(1195,1089973374874959933),(1196,1711427238203187229),(1197,1612350795918393382),(1198,8633787858466026315806),(1199,8929278060856559296542),(1200,16309330130),(1201,118761685950614),(1202,14430150809),(1203,8486340030308973068315),(1204,102816686727318),(1205,102816686727321),(1206,3481969),(1207,3383659),(1208,4243260102541874757706),(1209,3039547),(1210,8634058125027915120782),(1211,3023211),(1212,199569145921592),(1213,3383667),(1214,3039553),(1215,12416630957),(1216,1053962723422486682),(1217,8080642281020750913695),(1218,103366643867802),(1219,209460992081952),(1220,522468138336845856),(1221,522468138068213789),(1222,101167351095319),(1223,3984978658963636174908),(1224,1670897591410032720),(1225,3039543),(1226,87971601817623),(1227,102816753819802),(1228,3121529),(1229,522476937382953016),(1230,2213875028714173235226),(1231,2213875032012842336282),(1232,247613398103517356855681695750),(1233,247607957051759260403119505414),(1234,206723823337528),(1235,102816283836477),(1236,3416435),(1237,35063091961344752762634262),(1238,4280068011299847987225),(1239,116009215451290),(1240,3121467),(1241,1693415589211209784),(1242,1058448728716075162),(1243,13651108582383788974135),(1244,120410953302203),(1245,2213857014314589954070),(1246,120960977617083),(1247,32644945174212514352021530),(1248,103915594293390),(1249,11585073225236054728730),(1250,788222854663643278),(1251,6641602578040591171614),(1252,2028463814962558657141726528421898),(1253,1693410640334880793),(1254,11678122033),(1255,1711429987989159996),(1256,129207382008015),(1257,14765744330),(1258,14698496159),(1259,113812742348942),(1260,8412683686994054316182),(1261,1035946125889749142),(1262,118211393167510),(1263,118210788810902),(1264,1657386792460615728),(1265,3449191),(1266,8412692696942356586638),(1267,129207314784410),(1268,1026942225773961431),(1269,8929278100997123145926),(1270,1026942225639637192),(1271,936862535503962271),(1272,990912329042026706),(1273,1026938926702100680),(1274,120410617782426),(1275,99517681959056),(1276,125358889951436),(1277,118761685475478),(1278,119307683184790),(1279,101716906582168),(1280,1026938926232289430),(1281,1026942225236975816),(1282,8707921672962785788108),(1283,125359158419656),(1284,1693417237404647449),(1285,65289927300507802853957782),(1286,121506706440334),(1287,7969961829225159319755),(1288,1914089222441615402),(1289,8560329705972183711912),(1290,579425459663930110099156361358),(1291,247615514129584102423453556770),(1292,1035928531555958934),(1293,125908712800351),(1294,119858445148239),(1295,119860593279071),(1296,16616688732438838669006218255830958086),(1297,1711543786435682336),(1298,981897980679020598),(1299,981897978665754648),(1300,1094477526070509718),(1301,119861130412127),(1302,125908444364895),(1303,117661570023519),(1304,1094477526070542490),(1305,1441214007192518697),(1306,1053959974374162527),(1307,963883579619401744),(1308,117661569515615),(1309,100949106390486919353589774),(1310,13577312602188029493265),(1311,981902376712265752),(1312,247605539200120032794440384522),(1313,87421510361230),(1314,119311374598343),(1315,1094495120471548054),(1316,133605831188693),(1317,1094498968963555482),(1318,1058466322915647686),(1319,113647513365766309310562358),(1320,10551929440923711389721),(1321,1094498968359362743),(1322,133056142303399),(1323,101167352160406),(1324,63228227551288),(1325,522480785271013458),(1326,481935743771099215),(1327,84628054184646193696653329),(1328,247615514018881117783834509318),(1329,8634067138824709456076),(1330,175925618802717),(1331,986391685037965471),(1332,1630365194696540234),(1333,62871485144761566481203340),(1334,122407096840658888262115334),(1335,2028466291749516060052333485178886),(1336,125358889861273),(1337,7708107965168621571774659590324258),(1338,134702725243050),(1339,86441664356061815668711446),(1340,1040449725517127830),(1341,202317723697193),(1342,1099011914909311159),(1343,1526756559844098054),(1344,932345739924988058),(1345,134156727762995),(1346,133604756594739),(1347,133603280773277),(1348,1292563883072307222),(1349,508965588073840688),(1350,3468397745861227175958),(1351,3407966),(1352,63778922938460),(1353,32040297801471359153422342),(1354,226507180834876),(1355,133605160050871),(1356,35063018219430845698736208),(1357,100616052662426),(1358,125359158263965),(1359,16617195862012337906097615701350277143),(1360,118761685926067),(1361,102816619479190),(1362,1382641371768242182),(1363,118210050842790),(1364,3473502),(1365,120960977641626),(1366,508965588745044048),(1367,134156727763099),(1368,87421510402081),(1369,3514711),(1370,508965588073939004),(1371,65288783422205408773849233),(1372,1950089428668399638),(1373,238048025772061),(1374,3547447),(1375,423369154989801494),(1376,423386197420032025),(1377,990910679237206161),(1378,1058459725644292241),(1379,87421510426774),(1380,522465939246284825),(1381,1094498968695120082),(1382,8486488679886492393677),(1383,8486475169637500305608),(1384,118211594469465),(1385,8486466158589753508040),(1386,118209849516210),(1387,8634058125577939419334),(1388,51681073496096),(1389,102816485294234),(1390,4169432579004030124064),(1391,282282369181081207639739269186),(1392,4243215057748501389391),(1393,16376553698),(1394,127008962691278),(1395,8117288055794293751948),(1396,423371354281426970),(1397,129207314825421),(1398,2028456387322359838346025126608906),(1399,208923651702844),(1400,12765561280205473407007),(1401,133605831172274),(1402,8006855317920656318642),(1403,1058466873409659034),(1404,282281160255261593010564563010),(1405,2292172282847133573443739837628450),(1406,8412701699742960402574),(1407,12618090910408166268998),(1408,8357145072485475025340971631476770),(1409,12765628834200219279389),(1410,1914091971287842864),(1411,51680804995104),(1412,819754099772031030),(1413,1094478076094898330),(1414,120960976511003),(1415,133602609111123),(1416,127000640020519),(1417,1094503917571113162),(1418,119311441322141),(1419,995408229805039670),(1420,133603012305055),(1421,100615380738099),(1422,1058470171944542412),(1423,203417369460818),(1424,1914154643182379078),(1425,118761685434451),(1426,238048294404128),(1427,4169432579004097232928),(1428,4169432579003828797472),(1429,4169446095850024706065),(1430,8670987648019868516461),(1431,1558295504352436253),(1432,103366643630131),(1433,103366642786331),(1434,3039579),(1435,113652309221987349571502152),(1436,972895731106177177),(1437,12766097270135124099163),(1438,1094504467595583531),(1439,229255959904348),(1440,13873608931871713525801),(1441,1711431637659377756),(1442,14497276102),(1443,1089999768255258822),(1444,73450951463264433928257740),(1445,8966176092744169717970),(1446,1094504467595583690),(1447,972895730301067417),(1448,12322848430735546228806),(1449,990912325283471514),(1450,282282369181081190045405478946),(1451,120960977617053),(1452,114363101438023),(1453,1022640630961644136171813126228),(1454,118207567044679),(1455,1630361895557636173),(1456,1094495670428696791),(1457,1040450275608510665),(1458,1711431087903563868),(1459,51681006321696),(1460,127008761258150),(1461,16443408573),(1462,73450951463264434129682638),(1463,1396214294534086678),(1464,133603213525146),(1465,226503153811488),(1466,129207382008013),(1467,15772377293),(1468,101167351947414),(1469,932332544577454225),(1470,175929444229161),(1471,13872474023116080087089),(1472,279804675492388564466531794978),(1473,129207784661199),(1474,1044962122311327951),(1475,8486479672687237652682),(1476,1058466323519676623),(1477,120960977592525),(1478,118761685950623),(1479,1026938926232305817),(1480,118761685901513),(1481,1040445877025063113),(1482,208914927550524),(1483,10551929453568162258958),(1484,34458075464566542386429992),(1485,114363101986891),(1486,1026942225639629000),(1487,7969714103204617330824),(1488,133605361270971),(1489,8006855317922267128010),(1490,1058460275534569670),(1491,70730683825120790760251596),(1492,86441553801713007995387935),(1493,12617969311018801094687),(1494,1801471740409708595),(1495,1630427871154364490),(1496,134156727894067),(1497,34758831188952601950683158),(1498,133605428519069),(1499,1040456873416532166),(1500,127008023109787),(1501,12618090910408166268950),(1502,133605831155925),(1503,8117414171977224265882),(1504,1058449279075868826),(1505,1094503367748239538),(1506,517962339686219808),(1507,124807925784691),(1508,1044962122311000233),(1509,12214255646),(1510,87421711761550),(1511,102815008792718),(1512,936862535235526815),(1513,8670987648019868377263),(1514,932341891634348177),(1515,3837386686476415598630),(1516,1040428282691272873),(1517,66498447071048940483936400),(1518,10551947455322220896270),(1519,8523422699330979070151),(1520,16443408553),(1521,1896072624640639014),(1522,13651113095330338922551),(1523,134156727763095),(1524,8412701704141543784598),(1525,103915862720668),(1526,2176963526166969524246),(1527,846779544954421390),(1528,128655344099497),(1529,1035948325248549014),(1530,231454983127096),(1531,1094498968963571890),(1532,1040432681274695830),(1533,963868187127627837),(1534,16443449524),(1535,1040455772025569454),(1536,1441184319573041169),(1537,1441214006923829265),(1538,1040450824827379878),(1539,716155913769762840),(1540,8523422700980582056135),(1541,13651113095330943262802),(1542,13651113095329265180727),(1543,1878064824006098994),(1544,11437499272096421175334),(1545,125908511481958),(1546,1053962723153674399),(1547,1058470169796755610),(1548,206715904393272),(1549,203421664567378),(1550,120410684514446),(1551,4243179026750512758839),(1552,101167352037527),(1553,12349530278),(1554,522476937382690872),(1555,134156727500951),(1556,842261101920100502),(1557,133055537651802),(1558,1711431637659377724),(1559,126458401571015),(1560,837756402579406875),(1561,986391134678106271),(1562,120407261962393),(1563,56826413414915290053197854),(1564,810742502202261534),(1565,8412557569709665771688),(1566,133605830893746),(1567,116009215451286),(1568,69520872336584250657857686),(1569,8523413693231168807078),(1570,114910240571529),(1571,87971601784974),(1572,14698143897),(1573,1094503917571063974),(1574,1094503917638443174),(1575,102816753819818),(1576,134156727582907),(1577,101716571013289),(1578,127008760971335),(1579,842269349196808334),(1580,87421443293326),(1581,100615985504398),(1582,8523323604193573470351),(1583,224308023312483),(1584,282281160255261575416230772770),(1585,100949253964441708053258310),(1586,118208238706845),(1587,1094501167718318230),(1588,833262699832221838),(1589,6899906538516784529551),(1590,1860050425496617010),(1591,133054732345422),(1592,133056611393642),(1593,133050571595792),(1594,8486321992267675230262),(1595,2028466291749516073564784185065478),(1596,1058470170803527855),(1597,133605830852786),(1598,121510666248348),(1599,116011094728858),(1600,120410080772283),(1601,1053929181807484958),(1602,125358554357905),(1603,1657386792527913008),(1604,65289410570967669760229521),(1605,7748560361343505580127),(1606,486447590205538346),(1607,8043492043707663343646),(1608,104576031423286146071388186),(1609,990912328639144093),(1610,1058472916629209118),(1611,1035946675981107400),(1612,15638143144),(1613,71032915316044996990574763),(1614,968376736504078478),(1615,70730646931632093518160014),(1616,8634098642579275219111),(1617,65288783476248604570755208),(1618,1058466322848276625),(1619,13208386729564038815782),(1620,8670996655768945770638),(1621,1324097326733918247),(1622,224308023345251),(1623,119860794867915),(1624,100616052662429),(1625,133602945056927),(1626,4219253764885110406635521900691482),(1627,127008760987814),(1628,101167351988383),(1629,824246703410593945),(1630,100616052662414),(1631,129207784276138)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205a660c5251035 0x310c2904cc38a4a 0x24dc0578b789887 0x6646114b79815e) (w 0x331e2c987f8998b 0x1512664c0af0505 0x16442c54ccb86ca 0x33360e986048b17)) (q (w 0x30f2667c0ad04fd 0xfd42bc4cd1847a 0x335625d89f899a7 0x61c66bc5931029) (w 0x336e27e818699b3 0x1faa117c22f030d 0x208266ec71907aa 0x129c4024cdf8b26))) (q (q (w 0x77c5204ce18eae 0x40c63f89bc83bf 0xdb61b687a898ff 0x1612671c5250b5d) (w 0x3ec24e4ce58812 0x33a62c4877299cf 0x80a675c6550ca5 0xd2c4f64ced839a)) (q (w 0x1cea4f6c45708ba 0x40c3b34cef81f6 0x66403b828299e3 0x33d603b82c699e7) (w 0x80a67bc0ad0e39 0x7d42a74cf983e2 0x66413e4cfb997e 0xa040cb822e99fb)))) (q (q (q (w 0x1bd45ca4cff84fe 0x123458785be9a03 0x218c30686e5161f 0xc8c3b14d0390b6) (w 0x341e06c876e9a0b 0x118c2d64d098ee6 0x15ba685c639114e 0x20cc4b686790756)) (q (w 0x14942de86e50dda 0x89c1364d0d8b26 0x2396472857a9a1f 0x34466278c5319b5) (w 0x2396168822711c9 0x14640df8c2119fd 0x19a41dc4cff832e 0x27bc3904d1390b6))) (q (q (w 0x1c7402387209a2b 0x125c506872b098e 0x345439584c70e3a 0x345e39584c70e3a) (w 0x346622a84930785 0xc6468b832d13f2 0x345e2588731095e 0xe445018c0713d9)) (q (w 0x345438e4d1b8e62 0x345668b872d0986 0x345468d8c0713b9 0x130c38e8a3f0c5e) (w 0x2c9a51fcd170e5a 0x2c9e0ab82e10426 0x289a51fc4d1147d 0x1ca4262872b0816))))) (q (q (q (q (w 0x301c22b4d15947e 0x1cac38e89f91a2a 0x289c26284c90962 0x28fe3988a3f0e52) (w 0xa02603c80d030d 0x61a68ac2a10326 0x3843a54d178fc6 0x347627187fe9a37)) (q (w 0x80a68dc0eb1a35 0x24c3954d1f8386 0xb408f4d21813a 0x394075873a9a47) (w 0x130426187629a4b 0x1c8c04a87a89a4f 0x1ac42a14d299a42 0x34b640481869a57))) (q (q (w 0x2fa2697c35f0a85 0x13242fa4be98812 0x34c604e826e8beb 0x3442699c4291199) (w 0x53c17c4cf999f2 0x15742de4d358516 0x161c34d85910baa 0x72a69bc4e109d2)) (q (w 0x34e615882b30042 0x34ee11f8c2704fd 0x1592613c079184d 0x15742b84d3d8742) (w 0x30361fa8c0c9a7f 0xd561aa805f002d 0xed41918365102d 0x23ac4654d41876e)))) (q (q (q (w 0x19c0dc821a91d7 0x53c3b64d4380d2 0xa345834d458e66 0x351e11e8588960f) (w 0x27fa6a4c0811541 0xf5454549ff8302 0x16e62dc848e9a97 0x35360fd81f500d1)) (q (w 0x155429c854d0fe9 0x50229cc35f09c2 0x2d526a7c0a9008e 0x1ef25aac5930b3a) (w 0x354616482d1199a 0x2e021b1c2db06c5 0xd140a284df0942 0x191c2ba82fb0796))) (q (q (w 0x117c55485c312da 0xd142ad8ade9703 0x15d42b885930b36 0x190c424896d0b5e) (w 0x18e256fc2f70c82 0x16f42ba8419068a 0x190c490896d0b7e 0xf9c5664d538c7e)) (q (w 0x24240a88b1d0e1a 0x1f726aac76511de 0x35546a788df121a 0x354c17d8145121b) (w 0xa6c2d482950e56 0x2b7c1468299123a 0x1df43f787cf1702 0xbda56fc7f509c2)))))) (q (q (q (q (q (w 0x2d52425c5b31096 0x25b442b85710aba 0x149432086431092 0x2d544b68d3e9a9f) (w 0x2434292887f1552 0x1cac6a782fb028a 0xa3414c891d0536 0x1df43f78adf1096)) (q (w 0x14943fa850509c2 0x212e3fa8d510fee 0x3552486c0411151 0x1fbc3e78b811972) (w 0x4f256fc1450efa 0x34fe0798b818cb6 0x2432425c84b0f25 0x218c17c8d55028a))) (q (q (w 0x16bc36f86d30c8e 0x13843be87ef16aa 0x2e0c4844d4f8fea 0xec43ee4d5391de) (w 0x137c31c83e50682 0x117c20c85390ad6 0x21fc36c88e70942 0x32e46a98aa91a02)) (q (w 0x13843e78b5502da 0x1cac48e82850fea 0x195434d84e90536 0x84c3868d4f052a) (w 0x149410682110f26 0x1fdc3f7877d0a0a 0x1e4c3fa8d511096 0x32fc0fc86048a73)))) (q (q (q (w 0x331a425c1d30a9e 0x1e4a6a7c59114fa 0x355e3de8d559096 0x9b40958d3f0ec9) (w 0x1d242c387a9043e 0x1ef42c88d4f028a 0x16bc17e82c905c2 0x1d9269fc2f71196)) (q (w 0xacc06f812711be 0x5142c88587043e 0x237e168885d0b7a 0x22846acc07b14a5) (w 0xa6c39588df0f7a 0x34fc142828d123a 0x177c43189211092 0x1afc3608647157a))) (q (q (w 0x34fe2b886c70d7a 0x356e250845f09bd 0xb44612859115c5 0x35762ab85250f7a) (w 0x16446afc2410b0d 0xd143284d61984a 0x166c2a185b30706 0x240436c86b51092)) (q (w 0x1f726b1c5571552 0x150c1af83a904b2 0x16442d786d312de 0x5e40e18d631abe) (w 0x358416482db0c0a 0x1df43f787cf1aba 0x1d926aec5570a4a 0x70c09382050082))))) (q (q (q (q (w 0xb4417c82b10566 0x357c12087bc9abf 0x16bc2c88587043e 0x1b0432385df1092) (w 0x3574556856f0d8e 0x34ea6aec5570a4a 0x358e36c8d618b22 0x81403481ed03b1)) (q (w 0xf2c6b18909008a 0x150a6b1c16d1972 0x25bc1af82050386 0x1af46b2c259008a) (w 0x155c556856f1212 0x359c4b58d629acf 0xa6c395816d1972 0x1c346ae8285123a))) (q (q (w 0x82c109820d0422 0x155c29285371a7e 0x1fe427087931abb 0x34ba29cc53909c6) (w 0x11410283c50386 0x14e629c87f69ac7 0x32fa6b4c2990b5d 0x34e415881db0386)) (q (w 0x30866108bf89ad7 0x232c1428cc51239 0x33226b6c5390fe6 0x89c6a987a90332) (w 0x87c29c87f309c2 0x34dc2978d689993 0x161c63d85910486 0x87c4318cc90ff2)))) (q (q (q (w 0x21bc49088491ad6 0x35b431e863f0c82 0x1fd4270877d0fde 0x14e4272869b0c2e) (w 0x1e4c3de82d10fee 0x33263fa84e11aaa 0x1caa69bccb10f51 0x2dfc4674d6992d6)) (q (w 0x84432a8b55052a 0x1df43f787f7041a 0x332429c84e50d36 0x1904424863f1242) (w 0x13846aa87f49adb 0x1ea26aacd6d0f7a 0xb4c28c821f1172 0x248c2ef81951ad6))) (q (q (w 0x16bc0e181cf0dbe 0x13842aa85690a9e 0x1a6c30b87f50fe6 0x1fdc3c9853909ca) (w 0x8843d448b98486 0x148c2ef88db1ad6 0x22e44678c250dde 0x83432a8b55052a)) (q (w 0x1df43f787f716fa 0x185c3fa87f309c2 0x1a6c6648d5505a2 0x355c3c9853909ca) (w 0x2be230bc7f509c2 0xd1c1c4841d0b26 0x27844e785bd0ae2 0x164c62f48b98aae))))))) (q (q (q (q (q (q (w 0x22e446785bd0caa 0x1f3c16887f70aae 0x248429c877d0fde 0x185c321896d0c7e) (w 0x1f3c45c87f695f3 0x18fc49085390fde 0x2d5630b864312da 0x317e2c9859d18c1)) (q (w 0x155c10682110b7a 0x1fbc5aa87f71993 0x18fc49085390efa 0x2cc42be4b558c2e) (w 0x194c251841711ee 0x139c5b285930712 0x14b429785d50d36 0x15f62ab89e10ae2))) (q (q (w 0xe1420c852d0ca5 0x164c2a185b10b5e 0x181427381c316ca 0x15f417786550d36) (w 0xb7c3a487f70aae 0x2d5416482db05c2 0x21244b68af90f7a 0x190c4b7897b1242)) (q (w 0x1f3c31e863f0c82 0x185c29c877d0fde 0x177c46f886291ef 0x22e466386c70d7a) (w 0x13843f787cf0b7a 0xa342ab82d10a72 0x232c30b829b0e56 0x236c3c948b991ee)))) (q (q (q (w 0x1bb44b685710a46 0x232c48e88b911bf 0x23dc29c87f309c2 0x80a45cc6170aae) (w 0x1a6a57cccb717e2 0x231c27382210caa 0x6643d4891d1822 0x1bbc55e8af90312)) (q (w 0x22e410587931992 0x13843be87ef0fee 0x185c29b85390fe6 0x16f245cc7bd05a2) (w 0xbdc48e8d4f11be 0x22e429c87f309c2 0x237e30b855711ee 0x66465b817b19fd))) (q (q (w 0x4ac460876495f3 0x14640c4826f0122 0x247417c8c250a46 0x2af44318af90f52) (w 0x1c3462f86ef0dca 0x8441068cc90f26 0x1fdc2ab88df0426 0x13843be87f10fde)) (q (w 0x23dc45c85390fe6 0x14bc69f48df8c2e 0x1df43f78cc718be 0x14e446f82df09c2) (w 0x11aa5aac6170aae 0x1ea433e826f0172 0x146446d85d50312 0x1064291852d0a5e))))) (q (q (q (q (w 0x1fbc17885b10b5e 0x14e43f984e10efa 0x15f42dd86c11092 0xa9c3be87ef0f9e) (w 0xbf43fb8b550aae 0x13843f98af9123a 0xb7c17087490fe2 0x22e446f82c905b6)) (q (w 0x189447b85390c2e 0xcbc51540b992f6 0x12e425d84b30632 0x148c22f851709be) (w 0x27842b885b10796 0x1bb4375896d1092 0x2d542ab88630172 0x247417e81450fee))) (q (q (w 0x1fc427087f315f2 0x22e446f82e10e92 0x2e647b85390c2e 0x16ec2bec3cb1ab5) (w 0x1b4c37289e10b62 0xbf40a280b90d7a 0x1fc45aa8af9123a 0x23dc45c87f309c2)) (q (w 0x185c3fb85570a72 0xa6c6b440b98f26 0x2f3a376c285123a 0x12cc67348f78082) (w 0x218c2a188ef06be 0xf9419a4af992de 0x128428b84df0692 0x16bc5b2845f0a46)))) (q (q (q (w 0x2be436986e50b62 0x5ac27381c311ee 0x1c3462f869b0c0a 0x84c10886550f26) (w 0x1df43f787f70aae 0xb843a487f309c2 0x22e416482db05be 0x2e417785390c2e)) (q (w 0x8d416140b991be 0x308230bc0f70a73 0x236c0cc8cb7037e 0x64246fc4e11173) (w 0x231c13688f78016 0x9b430388f695f3 0x6ec65b48f7918e 0x945204b558a32))) (q (q (w 0xa0c0578d52979f 0xac4287821f0312 0x2e4437883310c6 0x331a5f8c54f0386) (w 0x2b7c42b85911a76 0x1b4c42e82f7050a 0x1fcc2928bf10c7a 0x212c3de8d511172)) (q (w 0x15c466386ae95bf 0x354456f85551a7e 0x1abe45c87f30a4a 0xd7c25084990fd9) (w 0x29a45b283ed090e 0x25bc4bd89211816 0x331c35e86bf0db2 0x155c6ae85710ff2)))))) (q (q (q (q (q (w 0x149405c86af0fea 0x331a243c8b90fe6 0xb4a357c59115c6 0x106431c854f0386) (w 0x16c4296852f0aaa 0x1abc2d785bd0b7e 0x190443789211092 0x1ef417b863d0c7e)) (q (w 0x1df43e7884b1aa2 0x166c57d42d38f52 0x16f44678571038a 0x24844b6854116be) (w 0x18f431f864312de 0x155c16888cb11d6 0xea429689c88d7f 0x9423f83850b36))) (q (q (w 0x273c2de89e10ae2 0x24844b68a690a82 0x18fc321896f10c6 0xea62ab82f70c7a) (w 0xb1407980fb11dd 0x25bc43185410386 0x29a45e7854091d7 0x3dc16149c98aae)) (q (w 0x1adc55e826b043e 0x1fcc28c81891392 0x15c429185250a5e 0xb7c3a488eb0d7a) (w 0xea416482db05c2 0x1fd42ab86bf0f7a 0x1df43f787cf05a6 0x121c48e87a90172)))) (q (q (q (w 0x121e2d385bc85a7 0x57c5c04adf8ae2 0x3ec57b40f381e6 0x2bde47789090966) (w 0x2bee2d785b70ae1 0xb2417088eb0e91 0x155c24383a891d7 0xb4e1698792890f)) (q (w 0x2a8c5c0c0771369 0x105c4534bcf8476 0x2e54610c5bd0b5e 0x18fc32089211092) (w 0x89413e828505ee 0x331c2bc857b043e 0x1f3c27581990ff2 0x332616880b90efa))) (q (q (w 0x1f745e88a4d11dd 0xeae18d83cb0756 0x2a415981270ec9 0x9f4140872b043e) (w 0x191c17b82850536 0xeac56e85750d8e 0x149433c850f0312 0xb444318cc90fe6)) (q (w 0x25ec419886f0172 0x2b760cc8bce90df 0x14942878189179d 0x20cc05c8add0fe6) (w 0x1e4c3fa886f0f7a 0x1fe46638be490df 0x19e41d5857495bb 0x2b7427587f30a4a))))) (q (q (q (q (w 0x2474465864312da 0x20cc16980b910c6 0x1d225e7c7a912f6 0x30842df4be581f6) (w 0x18fc32089211092 0x88c16082c905ee 0x331c2bc857b043e 0x2e43be87cf0ff2)) (q (w 0x1d240798af69843 0xbdc57bc2c905c2 0xeac2ba86c70c8e 0x13ac3f985250cf2) (w 0x20cc05c88631842 0x1ef448e81d312f6 0x21bc3d482d3179e 0x21be3fa82d30f26))) (q (q (w 0x11f623e84170cd9 0x19b614a82990c71 0x2f3e1708be517f5 0xb24142883f1141) (w 0x20fe11e82fb05fa 0x1afc1d488eb0f79 0x2e43be87ef0f9e 0x33143c943a98aae)) (q (w 0x13b41d48285123a 0xea6169886f0a6e 0x1b2a35fc40f1379 0x2e6a437c199008a) (w 0xddc48448eb8062 0x296c69b8b9b93a6 0x128c20b87490fda 0x12843fc80b90952)))) (q (q (q (w 0x15d41a285ac97cb 0x17545f288a70ca6 0x2e542de838d0aba 0x1f3c27587f9198e) (w 0x16fa5f2c77d0fde 0x29c426f84a11ac2 0x158627787f10ac2 0xc9c31c841910ad)) (q (w 0x15843ee83d114e6 0x14942ba85710796 0xa543958be50fe6 0x24741468b7d0536) (w 0xb4c3be87ef0f9e 0xb4437286d30d7a 0x232c142885d028a 0x296a3f8c3a90c7a))) (q (q (w 0xb6c57b88a7082a 0x1df43e782f70b62 0x15cc2ba86ed0172 0xea436986bd0c7a) (w 0x331c3fc87f10f7a 0x2a4242ec2d309d6 0x159c22f84df0942 0x16bc2d88af7028a)) (q (w 0x1bb41e582f705fa 0xb4c2758cc710ba 0x1ef41d486d30c7a 0x143a2b3c7f50fe2) (w 0x158448486ed9236 0xa7439580a90312 0xa1448e829b1142 0x15d41e580b905ee)))))))) (q (q (q (q (q (q (q (w 0x18f437284ef0a4a 0xea435e87f305a6 0x15841788afa8ac3 0x1af429286d3028a) (w 0x24722b0c7f30752 0x13bc2b082fd107e 0xb4c3f887bd0ace 0x15863fa83a90c7a)) (q (w 0x2f3c0e188ef1919 0xb2405c823d1146 0x1fb22b3c2d10f7a 0xb141ed80fb06ca) (w 0x150453481c30706 0x2f3a1edc5570172 0x2a3c477812b16de 0xf6c35b86b1157a))) (q (q (w 0x1ef416482f102a2 0x1d94170874905a2 0xf6c48e82fc87b7 0x3cc33585670f52) (w 0xb7c3de87490bfa 0xb2416d82d105c2 0x15c429784870a5a 0x1fbc3e7855713c2)) (q (w 0x1af431e80b90efa 0x14dc27883a90dca 0x2202169c56105a6 0x2b74472897b0ad2) (w 0x1fe405c87a9123a 0x2fc436943a9998e 0xf6e61285af0aaa 0x105c23583410cf1)))) (q (q (q (w 0x340452d887f10ee 0x19f465c8d531552 0xa54395865502da 0x14941ed82850536) (w 0x331c1d488b90fe6 0x2e43be87ef0ff2 0xb4c109870d0f26 0x1abc2d7446b85a2)) (q (w 0x4fa243c9011092 0x49c3b285618082 0x23da093c14501be 0x16742c385cd043e) (w 0x212447485af0b22 0xad42aa8b3c8acf 0xbe435781270b7a 0x159c32086330dd6))) (q (q (w 0x1e4c3be87ef090e 0x1ea428287bd05a2 0x248435785bc8c67 0x4ac17c466b951e) (w 0x9bc04888c10eca 0x16f43778647157a 0x14640c4866b0d5e 0x247431985230ad2)) (q (w 0x84410688b90f52 0xb4c109870d0f26 0x4ae3de846b05a2 0x18ce33c8cab0a1d) (w 0x181c69c863510ee 0x17f42e6821f0c26 0x14942c8859d0b0e 0x18ce29286328c6b))))) (q (q (q (q (w 0x23bc4848ac51639 0x32e431988771552 0x1cac2e6816d0c0e 0xf6c142829b052a) (w 0x1df43f782650c6a 0x1e4c108820d0172 0xb4416982130e1a 0xf6e29287f508d6)) (q (w 0x70c17c81270569 0x1b7c2a786470bbe 0x1abc61285af0aaa 0x14941ed891d090e) (w 0x1c343c9812b0fe6 0xb443fa82d30426 0x3ac3f6412b8f7a 0x177c25082b513a6))) (q (q (w 0x1d9448485c31a02 0x70c2a580450082 0x13ac10182070ff2 0x16742fd43db8332) (w 0x212431985af0c12 0x1494554890110ee 0x177c4618d5e88d7 0x181c31986a70c8e)) (q (w 0x1c343c9820b0b9a 0x834108846b0426 0x1fbc3be80b905a6 0x62468f82b4890f) (w 0x20cc17c850f024e 0x1b7c36986470bbe 0x11ac243859d0b5e 0x82c05c877d0fde)))) (q (q (q (w 0x1c343c98211041a 0x149416882d30426 0x242465288ee88d7 0x32e431988771552) (w 0x1cac2e6816d0c0e 0x11ac142829b052a 0xf6c3f984ef0aee 0x2e43be87ef04ca)) (q (w 0x1e4c108820d0416 0x1fd416982130e1a 0xf6e09587bd05a2 0x194c235c3890add) (w 0xd0432a832714e6 0x16bc2d9859d0b36 0x191c49088490cf2 0x2a3c480896d10ee))) (q (q (w 0xb441088aa90b86 0xc9c2b744878a4a 0x19e44d983ab0682 0x190c419884912da) (w 0x1df43e7863d0c82 0x1f721d5c5250172 0x143c18f818917aa 0x18ce29280b90cf2)) (q (w 0x7402283b30fb9 0x72c1a08205004a 0x1b4c15a89b30386 0x1a9441985df0cd2) (w 0x15ac19386330d4e 0x16742fe86130416 0xeac17c8127041a 0x121c16882110fea)))))) (q (q (q (q (q (w 0x1f3c3f7877d0172 0xb4c3c982130e1a 0x15ae02089088767 0x6341948207074a) (w 0x19e428786330312 0x26ca194c5250172 0x1b4c2e0856f0afa 0x1a7c41989210d7a)) (q (w 0xbe40a283b30652 0x167432a86590756 0x1c343c982110416 0x14943d482d10426) (w 0xea427587f3090e 0xf6c48e812b0fea 0x1df405c82d30f7a 0x19621d5c7cf0fde))) (q (q (w 0x357c19482210caa 0x1b4c32385df1066 0x121c1d585af0dbe 0xea427587f30a4a) (w 0x4ac1ed87a9123a 0x1df43f787cf0f7a 0x1c343c9820b0172 0x4ae3fa82d30426)) (q (w 0x24844248b7f0b79 0x24746638a8f1202 0x8863c9819909d6 0x8843f985250dd9) (w 0x62402280411212 0x181410182050592 0x2e4095884b03a6 0x84c38687930416)))) (q (q (q (w 0xcd2095c7f505a6 0x81c5b48521008a 0x1b946b287dc8443 0x331c36c85bd1a1a) (w 0x155c1688d5d0ff2 0x1c343c9820b0172 0x4ac29282d30426 0x1e4c45c87f30653)) (q (w 0xa544b789c88757 0x155c2de8c250dca 0xbbc4bc89c88767 0x1fbc6a783b305b6) (w 0x84410680b90efa 0x1fcc29283ab0f7a 0xb4c09587931172 0x14b41c285e08757))) (q (q (w 0x29a42e088cf0b7a 0x240435a89210ace 0xb442ab8aa9151e 0xf6e022856a8767) (w 0x26fc35b81271649 0xf6c10281c30a82 0x155c16883a90766 0x2e43be87ef0f9e)) (q (w 0x1e4c108820d0416 0x1ea416982130e1a 0xca409583ab123a 0xb6c2ce85bc824f) (w 0x2a3c35a89211392 0x16f2194c5571552 0x23042c988ef179e 0x9bc30e8091045a))))) (q (q (q (q (w 0x2af437285ff118e 0x1adc4b78243046a 0x70c0e685411246 0x155c19483db040a) (w 0x83405c877d0fde 0x24743d4812b0422 0x62409387bd0756 0x84c3868221032a)) (q (w 0x88616987930416 0x16bc0e185c70da5 0x35741ed8cc7040a 0x1df43f785570652) (w 0x844106820b0172 0xb4c109870d0f26 0x49c1d5891d0256 0x49e11087f30a4a))) (q (q (w 0x10429683d11acd 0x96410286530fba 0xe140e18655083a 0x233c2e085bd06be) (w 0x1ad44908a690a82 0x1fbc3e78aa9151e 0x1e4c10580b90efa 0x155c16982130e1a)) (q (w 0x290a110c2d10256 0x22fc4df890901be 0x81c10285150386 0x155c168822107b6) (w 0x1c343c9820b0172 0x49c27682d30426 0x22a2110c12b0a6e 0x145445f890902ca)))) (q (q (q (w 0x1fbc19483db040e 0x83410580b90efa 0x84c38687930422 0x14dc09384ed05a6) (w 0x150205cc2210256 0xa1402841278d6a 0x2e43fb40518332 0x6640578aa28173)) (q (w 0x88607385c48257 0x3232169c5fd0abd 0xddc47743298aae 0x84c51e43859212) (w 0x24843408b0e8753 0xece01882068757 0x2e2a1edc3dd1599 0x2642e244878962))) (q (q (w 0x159e00a8a9c8abf 0x17322b5c1890405 0x217c468457d8c0e 0x178642489a48b8f) (w 0x144a2fec5570ae1 0x18f417b461389d2 0x13942cb857a8c67 0x1d9231ac69902f2)) (q (w 0x30f413f466b9a52 0x1a961b28af08cfb 0x7d60f481f50aa1 0x15fa357cb990561) (w 0x1ac42a246ed89c6 0x9f23bec4e3151e 0x2bca3c9c25704b6 0x1b4464347f1847e))))))) (q (q (q (q (q (q (w 0x64c61146d18a4a 0x21764758542907f 0x1d5a42fc29f1945 0xa343a048818b26) (w 0x2396552822c9153 0x23ae17182e51611 0xb0c16381eb05d9 0x172c2f680ee91ef)) (q (w 0xc04182844c81df 0x62410380368b97 0x23922f6c20b0062 0x2a2432b48e582e6) (w 0xb843a3491b813a 0xec01e80ee923b 0x269610b820492f3 0xa343cc49bf839a))) (q (q (w 0x34a404b871c8f33 0x64c10349c98866 0x258440a4a438432 0x2a9640a81869513) (w 0x1d5256ec28d0e0d 0x38c4014af185c2 0xa146674af38eaa 0x2c3e10f863095ef)) (q (w 0x2cf63ae828d15b1 0x2dbe3f6809d0f55 0x1e8a5bfc5dd17b9 0xa408b4b9981d6) (w 0x2ade1508ab6979f 0x18c2050c5e70141 0xc8c28945e7844e 0x2f5600e85d08a27)))) (q (q (q (w 0x2f7617282e31871 0x2f963f385570fd1 0x2c225f8c28d0f4d 0xfd42bf4bfb851a) (w 0x1f444384c21844e 0x21c2646c7fb0efe 0x21c63c3880f0fb2 0x45a655c03100d1)) (q (w 0x2682664c2e703ee 0xda42484cff87e2 0x7a40c3436981d2 0x205c671881c83d3) (w 0x1f1467187c89a1b 0x34de40881869a3f 0x61a69fc3231031 0x1c440c34d4f8ffa))) (q (q (w 0x354e5f285c09aa3 0x20826aac51508b9 0x215c3a84d5794b2 0x1a4c4444d5d9102) (w 0x14141998c13176e 0x358627f85169abf 0x21926b2c33308b5 0x29452b4d678a4a)) (q (w 0x333c03980d694af 0x6746114d69815a 0x35ae2ab8c86833b 0x208440e8cdf1205) (w 0x31c62ab8c709adb 0x61a6b7c5571521 0x273c4014d718e9e 0x35d65dc804c9ae7))))) (q (q (q (q (w 0x5026bbc0ff1535 0x35d605a813d1aea 0x34f22f1c3910bc5 0xb8c30b41fb83f6) (w 0x272613289c89a7b 0x318a51dc4c51475 0x130c1b44c638982 0x29060b88a4086d3)) (q (w 0x317a0efc17103bd 0x13e41694c5f82ea 0x11f6182847c85a7 0x288225fc4bf1a81) (w 0x13046894a2182e6 0x171e26485c69a27 0x32426a0c4eb0b09 0x13ec62f4c918982))) (q (q (w 0x35b66b6881898bf 0x1cdc3fb8cdf1411 0x3416682876c9af3 0x1c021a6c34d0f79) (w 0x52438e414d829a 0x1dc40a387548293 0x5240a3814c9af7 0x53619187fe828f)) (q (w 0x28ea6bec44b1776 0x172c3e74d7f87aa 0x36060fc8cbe8b97 0x360e3fa84650e69) (w 0x2136643884d10ad 0x3302499c1931265 0x45d64d858b26 0x219452c8cc08003)))) (q (q (q (w 0x1fcc2328732975b 0x16f425388809b0f 0x36262de8c2b0b82 0x19425d6cbad1aad) (w 0x35ec39b43d987b2 0x143c007830a9af7 0x16bc05f85ac8617 0x1b042f2884900aa)) (q (w 0x1561ea8a3d0d8e 0x33642d785251a59 0x9452040bf9a6e 0x362e24285428bcb) (w 0x8121ecc3d707b1 0x27e45674d8d839e 0x1bca6c7c40915d6 0x3841594d918c72))) (q (q (w 0x2d8c18c4d9385ae 0x365625387de96c7 0x52439d81530e05 0x2143004147828e) (w 0x365e11d8ad48293 0x2b526ccc0770cb5 0x2cc4984d9b847e 0x8f443d8a289b3b)) (q (w 0x1e143eb863890f7 0x58602081609b3f 0x368617c82d10f95 0xa0a6d1c5a90b26) (w 0x59c0694da58102 0xffc2c44da7810e 0x36ae1428d969b53 0x61a6d6c1670229)))))) (q (q (q (q (q (w 0x1ec2818aa30326 0x22126d7ca5314fa 0x16440c4828509c2 0x1624141827f0b1e) (w 0x35c1ac80d2910b 0x2216292888486b3 0x2f526d8c01500cd 0x226a5eac179000a)) (q (w 0xc8c3f54db386ee 0x5cc0ba857e9b6b 0x1bb61fa86ec9b6f 0x2eec2258db51035) (w 0x36e60e382b49b6b 0x16ea325c4a10c95 0x368e372863d1b46 0x233234ec0810d39))) (q (q (w 0x8fc58c85890856 0x36f60ee88c29b77 0x36fe03e807f0b1d 0x2fa26e0c4e31995) (w 0x117c22b4dc38166 0x371e0af81409b8b 0x37263b784c70fe9 0x349c3b384c90fbd)) (q (w 0x10d421d84429a4f 0x10ee11e88ba886b 0x110e3b584c90fc5 0x22ee3b684c90fc9) (w 0x1fa26e5c14f0e51 0x30ea6e6c7710992 0x373e1038209036e 0x374638e84c90e51)))) (q (q (q (w 0x1cec6e9c2e11789 0x18bc05c4dd58ee6 0x1ffc261876c9baf 0x1dac26187fc9bb3) (w 0x1ffc26087e49bb7 0x200c26087e89bbb 0x3786260870e9bbf 0x30ae63784c11855)) (q (w 0x1fc26f1c98b0e85 0x1dc3c64de589da 0x28623c6cde506ee 0x103c4424de7847e) (w 0x131c3b8876d047e 0x36cc6f380470172 0x126a3c6c78d1bca 0x103c07f8a9b09aa))) (q (q (w 0x26223c6c78d1212 0x2a5a442cde305a2 0x1fc42768aeb13f2 0x1e363c6840912c2) (w 0x378e40184c30ee1 0x1d6e3ca84c30eb5 0x379639684c30e39 0x1b4c57dcafb05ed)) (q (w 0x1a9c41986470d7a 0x149414d8b289bcf 0x1e340598dd69bd3 0x138418d886c9bd7) (w 0x163c22e845f0b22 0x8fc2068a970b12 0x241c1ff89d89bdb 0x37b46ec4def87ba))))) (q (q (q (q (w 0x1e346eb8deb1bc6 0x37b623688cc9bd7 0x103454b8b190b12 0x1e346eb8df1847e) (w 0x25c43b8478d9bd6 0x1db26f5c76d0ee6 0x1dc26f9c7f3098e 0x302a6fac7f7098e)) (q (w 0x21b4369844112f6 0x257c2c9843510ae 0x110626385250ee6 0x37d46f9878d0172) (w 0x1e342778b831b92 0x37226fbc90911de 0x27cc4ec44418882 0xfb456849d993ba))) (q (q (w 0x19e460585ad0636 0x1bac419897b1092 0x27ce29284e30dca 0x2032507ca0f0931) (w 0x2024408881512e2 0x2b461af837113b2 0x117c56884cf13a5 0x2cc2058d9d13b6)) (q (w 0x2012568cdf70f1a 0x37644b88deb0986 0x138c38c4deb9bc6 0x25bc3ad86791ac6) (w 0x1b4c10582131066 0xf0c4d988d50636 0x37ac6f2835f0536 0x349c6ec845f08e6)))) (q (q (q (w 0x31ca6fccde30aae 0xbf42d7820b1ac6 0x191c35886d3109e 0x1444353869f1066) (w 0xc6c0a28189050a 0x137c1418a1904fe 0x155c6fc8d49168a 0x2cc4ec83dd0f1a)) (q (w 0x14946938df71bb6 0x1dba34fcdd91bc6 0x368a6fcc8010986 0x2f5c06a8833028e) (w 0xa1400b8511058e 0x210c0c481930402 0xa0c13f807f00ea 0x352422b831b1432))) (q (q (w 0x135426783c3078a 0x1a7c25084bb0722 0x27746ec878d0a4a 0x376c05989d907ba) (w 0x37e42ab8d271bee 0x276a34fcad11bc6 0x2cc2058aeb163a 0x1a7c6fb878d09de)) (q (w 0x3754261870e9087 0x45c46981470426 0x1cc22f847309b6 0xa0c142845700fa) (w 0x2b1410082811b4a 0xe841ce85250eb6 0x24141e2854d0aaa 0x2cc4ec83dd06e6))))))))) (q (q (q (q (q (q (q (q (w 0x37646938de31bb6 0x1e34277869f1086 0x27cc5b243a19bee 0x20544068cd70d3f) (w 0x16ea421c8091022 0x155c40a8cd713e6 0x2b4626487ea93bb 0x2f5e3b784c90fcd)) (q (w 0x1a7a568cad10ee5 0xa6c442469f8b26 0x368e2388b90910b 0x37de40284c30ee5) (w 0x25c4436cb5910d9 0x20544068cd709c6 0x335c2ab8a9892e3 0x15ba54cc525101a))) (q (q (w 0x302a4bbc53f12ee 0x2aaa4c8c5571322 0xe4c4e94aab81fe 0x302e44387288727) (w 0x2fca6fdc4c50e51 0x1bf424d4dfd816a 0x1bf61d080ff1502 0xe846ffc4d51aed)) (q (w 0x302c3f246fd8dfa 0x331c02a4c0b898a 0x1fcc3ee872b0a4a 0xc451b82131816) (w 0x50c0a2816302ca 0x1e3405780ff1aee 0x37f437e8a390742 0x375c02ac3a10dfa)))) (q (q (q (w 0x27f46a48a188dfb 0x31026fec0b51502 0x286414184db0326 0x37f403f807d08ae) (w 0x1bf637e83a1016a 0x149418d886b0b5d 0x28ac26d845b1856 0xa0c1428a9b0312)) (q (w 0x276c040869d00fe 0x28ac6ee8ddf016a 0x1e341d080550dfa 0xe86170890e80ab) (w 0x1ca43a385931119 0x57c05c84c50fd6 0x1bf6484814502c6 0x37ec37e84650171))) (q (q (w 0x1bf648481630172 0x1eea3c6c0b317e5 0x2f146ea82d10992 0x1efa435cad10536) (w 0x2562446c7bb0982 0x1f7c3a387bb094e 0xa0c0cc89469537 0x15424d807700fa)) (q (w 0x22e44a34bf391de 0x2fcc20784f11883 0x15447789d3070a 0x263c2708c40870b) (w 0x2e4263873b05c2 0xf0c6e4835f0aae 0x12cc18c832f149a 0xe1425084b1095e))))) (q (q (q (q (w 0x24244a488ef1bea 0x35845db438580aa 0x21244e58720976f 0x145c17e85230c82) (w 0x1a741e084f1050a 0x5944e68377081e 0x22d40a1814502c6 0x3fc6bb8a8113a6)) (q (w 0x1541c280b9015e 0x272e6eb83851bfe 0x1a6432e84e706d5 0x278425583d90c42) (w 0x25bc490896d1aa6 0x18fc321852d0b36 0x2f14469890f0c7a 0x11941708213109e))) (q (q (w 0x1ca43a38a370536 0x5140b1815f02ca 0x1f8451c8a2b08f6 0x13145f28a350f9a) (w 0x18866bb8a2a86d7 0x2f143f584eb0fe1 0x1d1c14d846505c2 0x58c0af836b0e52)) (q (w 0x1542828621028a 0xe1405c84c51456 0x2cc42943859396 0x2e9444484f10c43) (w 0xccc30c847113f2 0xe1402a85051826 0x214e20589bc8cbb 0x1024469c44f13d5)))) (q (q (q (w 0x1eec264875e9397 0x13c445c894a93d7 0xe1426d8d9c9297 0x86c00c8146946b) (w 0x27fc0cb819910d6 0x322c13f82831132 0xe54059807d01f2 0x272c429849b0932)) (q (w 0x11cc23889f91ba2 0x15451a84df08be 0x51e32e8443070a 0x28d426f8b7513f1) (w 0x19742218385028e 0x65e4a58054828f 0xb6c39e8745114d 0x16ec2df846705c2))) (q (q (w 0x1b4c37285b10b5e 0x12dc270857912f6 0x37442c9829b032e 0x2b456883ed0926) (w 0xcc422d882308aa 0x12bc25989f90632 0x37340a384a10962 0x19741c280550886)) (q (w 0x2d44fe8d9c828f 0x51e0a3838501fe 0x65e26083d50e1d 0x2a6a435cde10e15) (w 0x3174141494b97ca 0x2d403f8d49118a 0x1540b284db08ae 0x19740a38d27016a)))))) (q (q (q (q (q (w 0x28744a548c5870a 0x66452a81d5120a 0x21e449c892108ba 0x27fc36a807f01e2) (w 0x117c23989f90b62 0x32e426f813d050a 0x2d450d8c2b118a 0x51c1c280551a4e)) (q (w 0x349c1c28df10cba 0x2462462c65d028e 0x2d446284cf09aa 0x19741c281471a4e) (w 0x1d1c260874a828f 0x51c26b8d9c870b 0x231669389090cbb 0x1ef63de84c70ebd))) (q (q (w 0x141460989f90c31 0x154462814707ba 0x22241dd89d29233 0x23bc1f0805509e2) (w 0x2e6c0a388c51292 0x1524a5c91911de 0x13360a384cd0c32 0x1334477894911f9)) (q (w 0x13364a588c5028e 0x25dc291894d128d 0xeec2ab87f109c2 0x18b424c8dc906be) (w 0x37d448388fd0806 0x133448c88ef1292 0x51c1e58055118a 0x35d40cc8878899b)))) (q (q (q (w 0x51c23684d9190a 0x136650d8055099a 0x51a316cc3f0999 0x136422b862d09ba) (w 0x136626680b50cba 0xf7460983331401 0x15428280b509b2 0x35da02ac4cd028e)) (q (w 0x375c0a384cd09ba 0x13243d3405580aa 0x1cea0a3c0550eba 0x3e468782d70126) (w 0x272c4fa885313d6 0x2af422189f908e2 0x1b5449085bd0dbe 0x11cc6e882910b62))) (q (q (w 0x155c22f81471212 0x13262c98dcd17ae 0x133629181890a39 0x242226cc9870b79) (w 0xb44316c9eb10a6 0x137c0a284d90cbb 0x51c14685930992 0x13266e68bd70aae)) (q (w 0x22ec292865d1849 0x37345eb85570992 0x51c1468ad10b26 0x1b4c1f68c6c8993) (w 0x117c4fc85b115d6 0x25ec1f686c88cbb 0xbe4048863d08ae 0x197426f81451766))))) (q (q (q (q (w 0xa342c9822705a2 0x23164be85788cbb 0x2424264865d0c59 0x13260a38ad10886) (w 0x232a316c9731385 0x27c4484465d8c8e 0x242426b840b1233 0xdc44fc44c98992)) (q (w 0x252e1468c1e928f 0x25ce02a84c70eba 0x25de4048a991021 0x251c40489711021) (w 0x261e2788d5f08be 0x261c4e5cba30931 0x113c44149878992 0x261e2648987149a))) (q (q (w 0x261e4c3840b13e1 0x1543ae84c70f51 0x2806263877293eb 0x1ef426389730ee5) (w 0x107c4de49738172 0x2edc3de832f0632 0x11043b9876d183e 0x2e46fa828d098e)) (q (w 0x132424389f509e2 0x261c5cd89871292 0xb8467782c2883f 0x229c5fa44418592) (w 0x243c17c84610c82 0x87c111844109b2 0x1d643b98593087a 0x131c4b9828d0ec2)))) (q (q (q (w 0x137c05c81451bea 0x107e4c389f5083e 0x13f458e8d5f12ed 0x264221ec45f13f2) (w 0x335c40688090a4a 0xff44838811102a 0x13f4483444187da 0xf744418b1d07fa)) (q (w 0x357c2208a0e92e7 0xf2c21e897309e2 0x10f6264841f07ba 0x110666385931401) (w 0x252448384051379 0x107e264843d083e 0x1ef4263894b0ee5 0x10f44fa841f0172))) (q (q (w 0x1c342638702883f 0x1d7426187aa887b 0x21b46f544c980aa 0x138c6f185931a4e) (w 0x3232386cdf71bb2 0x29a45af834108fe 0x20cc4b7850d0a56 0xb6c16f85af0da6)) (q (w 0x27cc20c85bd051a 0x1494271870d0d3e 0x378c6af85571bb2 0x164c2648d2711de) (w 0x13c420f8df91bee 0x143c133890288ff 0x1b04419897b1092 0x1494271856f0d7a))))))) (q (q (q (q (q (q (w 0x378c6af85571bb2 0x37e4278847f0796 0x164c2648d2711de 0x27e2133c41f1bee) (w 0x23fc30c847f86e6 0x2b2442787088e1b 0x240e105820290db 0x21342de82f310d9)) (q (w 0x15342a9855503a6 0x24844fc875b158a 0x1b7c36a82910c8e 0x11cc23f88571bca) (w 0x13246ed88ef08be 0x130c3af45539a4e 0xb44666884d8f7e 0x191c17c875b0592))) (q (q (w 0x51414685af0dbe 0x13bc292855309be 0x23bc6f1870d1bb2 0x164c2648ddb1a4e) (w 0x99e20f82671bee 0x154e6ed89f911dd 0x154c47786191a4d 0xa34264486d883e)) (q (w 0x1c3c26187029297 0x25b42ba82130987 0x149414685af0db6 0xf746f1886d1bb2) (w 0x164c13383cb07ca 0x107c2648df71a4e 0x16c42c88aae84cf 0xa4422f86b31092)))) (q (q (q (w 0x107e0a384731ba2 0xd7c20f8a691b99 0x99c204849b0932 0xc4c43484e113e2) (w 0x99c2048bd714c6 0x107c4a389f0883f 0x99c204849912c2 0x9bc313853e883f)) (q (w 0x301428b818909c2 0x1ada1abc3570696 0x162429f821f1572 0x100c5de842909c2) (w 0x189e20788688933 0xc641ab86db89da 0xdc453889c90932 0x155c14689d306be))) (q (q (w 0x242413380b91bea 0x107c6e489f51292 0x10f40b5873a86af 0x12660a2884f14ca) (w 0x1384313c6e10c4d 0x126431e896f14d2 0x99c26f89d306be 0xa3405c84c71bea)) (q (w 0x324c39d449993ea 0x213c46581570f7a 0x84c4f086c70c8e 0xf94483843d0806) (w 0x131c14684990796 0x37241ab8df50172 0x107c484894913ea 0x2724335435784ce))))) (q (q (q (q (w 0x2bac4fc8918883f 0x99c20489611106 0xd5e1ab8b9b06ae 0x9bc206809114f1) (w 0x16cc291851f0312 0x1adc3598abd1092 0xd7c2708a690666 0x117c47f8333176e)) (q (w 0x12662068868887b 0xa446f1843d09da 0x349c239846d1bca 0x23bc6fc82670992) (w 0x35242c7443d86ae 0x10f430c84ed081a 0xd5c13388ef1a4e 0x16bc10f858a887b))) (q (q (w 0x2af4424828d04da 0x14942b786c70d82 0x21f46ec84ed0aae 0x378c4fc83ff0122) (w 0xf2c1ee89071bde 0x376c6938df9087a 0x99c1ab88ef0992 0x19e42708868887b)) (q (w 0x113c4d986d31066 0xf0c1488dd90636 0x11b423f8de511fe 0x99c264845f08e6) (w 0x349c6ed843d1bc6 0x163a2c5c35711de 0x115c03c8c270d42 0x18646ec85251296)))) (q (q (q (w 0x23bc6f182670b16 0xd5c69383c30636 0xd5c4778267081a 0x152c456875a8cd7) (w 0x352422a858f0782 0x162c30c866b081a 0x10f413388ef00aa 0x252a21ec3571a4e)) (q (w 0xf94261458b86ae 0x130e1ab8d27087a 0x84c6f281591651 0x14942c584c3014e) (w 0x154c1ff887d1bb2 0xf744838def1bc6 0x349c6ed843d0796 0x99e133835711de))) (q (q (w 0x16ba1abc28d028d 0x2af4424826f099a 0x2d9404886ef0dd6 0x12841988dcd08b6) (w 0x164c5eb814704ce 0x10f434f88ba887b 0x13c45eb83571b9a 0xc644fc8ad10942)) (q (w 0x110c13384af0962 0x27ac4d38b94887b 0x25ec10f82270dca 0x12dc27085791356) (w 0xfb424984950122 0x51c250845508b6 0x164c258844313f2 0x26d448544c384ce)))))) (q (q (q (q (q (w 0x2af40488d0f13d6 0x125c36f89ed00f2 0x149425b85af0926 0x130c19888bb09de) (w 0x10f41ab8dcd0b26 0x110c56881470632 0xd5e13384af0962 0x13bc18c8b1d1085)) (q (w 0x133c68c8619065a 0x10f625784b10942 0x203405f899916c9 0x5fc0c18811102a) (w 0x10f41ab4443830a 0x2a142d7435784ce 0x20cc55e86d304da 0x1494270850d0d4e))) (q (q (w 0x22ec4348dcd051a 0xc64411831b0662 0x244257814713f2 0x258413384b113da) (w 0xc620a3c3570812 0x10244b089f90d46 0x12bc2588357028e 0x1344133414784ce)) (q (w 0x131c39d4147828e 0x51c13384b30e92 0x51c14689f486af 0x1b542ab8b3e887b) (w 0x14945c185af1b92 0x24242508df309de 0x51c6fa82670882 0x155c291899a8987)))) (q (q (q (w 0x29342788dc90a2e 0x37d421e84c3065e 0x242447e84a10882 0x12bc25889490632) (w 0x263a220c14704ce 0x124c43484e105c2 0x128419783c306be 0x252418c890911fa)) (q (w 0x11041ab84af0962 0x99c0a38df50aae 0x99c2578dc90db6 0x127a1abc1470882) (w 0x16bc2c8840f155e 0x19e429288330da6 0x2c4c270831b1be6 0xd5c1bb8b1d149a))) (q (q (w 0x252447e84b11bea 0x10f4220890904ce 0x1a7c6ec4147828e 0x37e42788de31abe) (w 0x23bc6938df70942 0x12da1abc14704ce 0x213221ec2670722 0x1d6c55e89b51a1e)) (q (w 0xa3403b85af0dbe 0x10844f6809100f2 0x13bc292843d0632 0x164c264870d1bb2) (w 0xd5c6f182671bb6 0x37dc4778d271b46 0xd5e13384d1028e 0x126221ec4cf04cd))))) (q (q (q (q (w 0x1864220c4ed1492 0xd5c6938267087a 0x12da24cc14711de 0x130e52488691406) (w 0xc6c2c888450cf1 0x10346a484550b12 0x3764292843d051a 0x378c26184e109d6)) (q (w 0x23bc2648ddb04ce 0x99e0a3849906ae 0xd5c1338471105d 0x51e0a38d2711de) (w 0x99e40d8dd30ea1 0x51466f8af1121d 0xe821abc14702be 0x65c6ca43a19856))) (q (q (w 0x367a21ec5730b82 0x166c2ce843d0aae 0x1266435821305c2 0x190c1ea82131609) (w 0x243c17c8c6f18e6 0x13260ab86fe898f 0xe82266cc15028d 0x3c4573455382aa)) (q (w 0x19ae1c2858b8052 0x191c601886b0aa6 0x51c61585b10dbe 0x27e42398a2708be) (w 0x2c541c2469f9436 0x16c4297852d0932 0x2484424896d0b66 0x300c31f86410c86)))) (q (q (q (w 0x289c22f814710d6 0x27f224ccddf08e6 0x1644058840d155e 0x51c1708155121e) (w 0x1a7c2398a2708be 0x126433584db1bbe 0xa342668a1b13f2 0x51c02a82ff09b6)) (q (w 0x51c26d893c8933 0x2d2c2278850899b 0x286c236845f0742 0x28942398a270522) (w 0x26cc2918ddd00aa 0x299432088490b66 0x289c148845f02aa 0x19ae02a8a2508e6))) (q (q (w 0x26cc6ee840d1695 0xa4450d846d08be 0x1545128473144e 0x300c2c5886a8d43) (w 0xe1435086df0c8e 0x136c6ef869f0cd6 0x286c51389f90522 0x15424c84cd144a)) (q (w 0x200224cc473028e 0x2f942ab84cd8982 0x13343f3458b9bbe 0x12662678498899b) (w 0x51c02a828d05fd 0x243c63884c68cd7 0x51c0b2814505c2 0x260c16344c786ae)))))))) (q (q (q (q (q (q (w 0x304407f821f0f92 0x14c40d2879f118e 0x18a435683f709c6 0x13641c689250ca2) (w 0x207466f8b950b5e 0x51c41087d9101e 0x207a0d2c47b0866 0x18a42ab84e507ee)) (q (w 0x149449284d90c06 0x15ba27bc4f70b4a 0x16bc638859319ba 0x156c3eb84f68a63) (w 0x14c42d284d90aae 0x2484424896d034a 0x1904321862512f6 0x2994170863d0c7e))) (q (q (w 0x119c234847b0866 0x51c0b28145098e 0x131e2c984d8834b 0x1ce427bc55705c2) (w 0x5140d287350e6e 0x1b9a0d2c14702c6 0x1d4c1098c0307aa 0x1d543a387010e36)) (q (w 0x4de09b849a8a63 0x14c40d28409148e 0xbfc0af816302ca 0x19ac0a3805509be) (w 0x125409e41a58932 0x55439880ab1672 0xb8466b8989028a 0x13f4281874f19ca)))) (q (q (q (w 0x12c425784b30632 0x19ac0a381a50942 0x4dc22b41a58932 0x137c09bc40b028e) (w 0x24f2298c499092b 0x335c1708989028a 0x18a618c81470e9e 0x10244b08b4b159d)) (q (w 0x12c425784b30c52 0x19ac0d285310942 0x88c0a441a58932 0x1f443bf88050c72) (w 0x119c23484a70a5e 0x30ac1d085bf0b5e 0x212431f892105c2 0x28941468a650c82))) (q (q (w 0x13ac5d8414980aa 0x37742d186010447 0x229c2928243010a 0x16d43e8877f0b5e) (w 0x3772042c4a70952 0x6b42958189189a 0x68400884e90a6a 0x11a41ec86390d32)) (q (w 0x1dec45385b3164e 0x154512828d0f9a 0x155c27c88490426 0x166c2bb858b1bbe) (w 0x1dfc45343a18b3a 0xe8426083a90fa2 0xe866ef859b0b3a 0x14941898b491bb9))))) (q (q (q (q (w 0xe842df85af010a 0x10f42aa858b0292 0x20cc490884912da 0x18f431f86410c86) (w 0x21ac1708a650426 0x5946ef8385144e 0x137c0a2815f02c6 0x154512828d028e)) (q (w 0x582042c1a50932 0x289c435813b0156 0x191c532815502ae 0x51c17089cf0dde) (w 0x2ac0b08a1e8293 0x5540ab8a2710d6 0x377c0a48c2b1312 0x28941468147099a))) (q (q (w 0xe1417084a100aa 0x69450d8085153a 0xe862068ace8293 0x21424c84c309d6) (w 0x5260a481a51436 0xf660558c3f1671 0x26240a28155144e 0xe1417081491856)) (q (w 0xa3404284a1153a 0x12640d28a251436 0x221a042c14700aa 0x1ca451b81498426) (w 0x5140b1816506d6 0x6962628a39028e 0x2e45158147182a 0x88a24cc08506d7)))) (q (q (q (w 0x243c4dd8c0b0b22 0xb8404b84650426 0x5943a38729146e 0x51c0a2815f02c6) (w 0x1ca2111c28d098a 0x2aac18c452b88ca 0x281c24c8b770a63 0x51c0428a2d1456)) (q (w 0x12665958712810b 0x18060aa81590e01 0x5140b1879914c9 0x2012314c14700aa) (w 0x31cc66f881f1656 0x266a34fc8810b26 0x1d4c3a885570a4a 0x1a7c4c482e115e2))) (q (q (w 0x24dc07e819e8d43 0x1540238bd108a6 0x12643a8419f828e 0x2c441244998ffe) (w 0x136c353c1470d47 0x1a8625386a08d5b 0x1c02359c7551006 0x1b7c1708647109e)) (q (w 0x155c34f85af184a 0x126635984990a4a 0x12643a986a11001 0xa3430c86ad0933) (w 0x5140af816509b6 0x1540a382ff010a 0x2c45dc89fc8d3f 0x67c09d46a1828e)))))) (w 0x1ab604286a70d42 0x1262359c3d9028d 0x51c17f828d0c02 0x49980aa))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602537183590800769030),(12,515043509127709532471063355532),(27,1425502),(31,23576488605834182997917702),(40,1040432130981044275),(42,1499231),(50,53199082463666751791022216),(66,114363035353183),(80,14462634693044667080710),(92,1753174),(95,113647956303833699731177528),(108,1094503917570736158),(119,222849156487367541195838406662),(121,103366643671197),(132,111838699131638170830815314),(141,990895282853224588),(142,1058466322915647630),(147,1914089222441812010),(149,1040434330542137503),(155,8117553799512282374239),(157,16309092526),(163,1294431),(164,4169428079250881323025),(166,8486484108109022879815),(173,10671595673),(174,932332544577421457),(176,788217356233130129),(188,14905419600110310195234),(199,1765440743427858438),(200,1324114368224616454),(203,8043428996612488831055),(206,1035929081647317160),(207,579425459627041126103268057183),(210,8634040110076830408791),(214,127243279689435022388150280),(215,96218677321870),(221,128104850071694),(228,2435231450700189876230),(229,1342130966025822218),(232,3652689537967054733318),(239,30225396254380090508771338),(244,1026919682966642856),(247,1058470170803519662),(250,129206173704365),(253,1941645),(266,277328793864097631546246447120),(272,117570471193471488694116358),(273,4929207430190952174831082622607415),(276,1378133375436881971),(277,1378164161762459699),(278,1378164162030895155),(279,8412557571359201657000),(297,1072091137112929527678898708500),(300,113813010899089),(304,12685099164),(307,73148498291576594332319776),(316,8523413685532976595112),(334,1094477526137757862),(347,423370803921633306),(351,12765845008632473411666),(361,277331515939561726010775109666),(364,1630397080600928354),(366,87971601760271),(372,4243233078744483151910),(373,34760011924705551143452694),(383,12215115830),(389,487301631484064890391735115939970007236679),(403,35365249678820507950317602),(404,508965588342390826),(405,6775131975356348764950071230414920),(422,963872585039945786),(426,114910240563337),(427,8928949272794456850488),(428,55616786528941771532173456),(433,1842027227269890082),(436,12765628834200420605963),(437,128657223434335),(438,963870386016690230),(439,6775141880085588885621298107613254),(450,981897978934190108),(457,130306893635789),(460,1067478470241165512),(464,8966153566498823192776),(467,423355959239458838),(468,1657386792259280913),(469,1032515441575013017177448480794),(473,96768768655375),(492,972895727750733977),(493,1035948325181448397),(497,1026937277300465809),(507,916177787583101432530488442964),(508,1522279351986061395),(509,1522279352254496851),(527,7896026205551489114135),(529,133605831123122),(530,4280068013498871275549),(531,69823878784448976383066262),(538,287236849568908836341021352023),(541,8966158060200966676649),(542,517290346629707939012231664243119030140957),(544,1094503367748329687),(545,8929278100447433556024),(565,13577312604388730839117),(574,30226650790621784098570312),(575,8670996654669971448011),(577,15638077608),(579,14698537165),(586,8117553799512282759263),(588,599233709661055653254628368409),(602,1026942225773822109),(603,129207784677578),(607,827014676888993628745944915982),(609,8966176091094768132296),(611,517973334802497568),(612,684626310412345368),(613,14462675245236683915294),(614,1053962173397418079),(620,522476934429868064),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(635,4243260102538720182301),(649,13208332681419566997542),(659,972878685320454280),(661,927825092095434830),(664,8412706209939792134303),(665,15638249640),(666,15638003880),(668,103366643851418),(675,111611974123661),(681,599228873071779499056403030041),(687,117570471175457090184601610),(688,788217906391629969),(689,15906717868),(690,15906472108),(691,8412710679451136041097),(693,96768768688167),(702,10884029392041627942946),(709,1053962173397442655),(720,16443654324),(721,16443408564),(732,232760536037143348928926007322),(737,3539038),(738,1751936541212622854),(739,355801964828901393),(740,1769950939722104838),(741,1540348726613663766),(742,14315123789751604543522),(743,282280554242613596177798856738),(744,1823994135250550790),(745,1842008533760032774),(746,15089887040847405711394),(747,828762947891413043),(748,1896113853172211750),(749,3023169),(750,3514655),(751,3547451),(752,231462834962488),(753,128657693171867),(754,30225912763214154443350056),(755,4243174508307478405146),(757,3514649),(758,51680335159311),(759,3383583),(761,2547999),(762,23879015370781403396653070),(763,262473513392650549699564290058),(764,3547423),(765,14499591230488700059682),(766,1657386792460812336),(767,14794739135668052885538),(768,85771570913305),(769,3187043),(770,12617998506),(771,3186983),(774,3514715),(775,3186987),(776,3219795),(777,108211921663782136048042022),(779,103366643851421),(780,127008090284239),(781,3186995),(784,133605092802743),(785,3285347),(786,3383607),(787,16309305563),(788,175932665749533),(790,13688002049638943612954),(791,14630510679),(792,423371354281492506),(793,226503422312496),(794,67133518563449852033142546417290903586),(795,8966176092744169619654),(796,279807395206457740615961870370),(797,16443482301),(802,232756605736840407239085965329),(803,3547457),(804,3285353),(805,120410952908893),(806,14430118089),(807,3318091),(808,14942313105852063088706),(809,15052993570294320398402),(810,15089945614031377539106),(811,10551929453568162258970),(813,103366643630231),(814,238048227295280),(815,396364600662482975),(817,3023183),(818,1508763056686546982),(819,423388948615282714),(820,3514703),(821,778297),(822,34156176172663298415075362),(823,14942313108601580388418),(825,229255959773244),(827,3449175),(828,1612350795918622790),(830,1094498966547349654),(831,279806791112572900514021892156),(832,3416411),(835,11437373169657520209951),(837,247616118703174372530829410332),(839,120960977158295),(840,100949254004974105169363023),(841,127008090284233),(842,114363102478407),(843,27506272499040244306853919),(846,14161477815),(847,70730204196260226601853023),(848,1040450825364299871),(849,133605160050847),(850,104576031414278396255363103),(851,133605160050783),(853,1657386792460812368),(854,8966171580347107049567),(855,52174511276858908223245567086349860904),(856,3416427),(857,972895727750684767),(858,3481963),(860,1666456668710273139),(861,134706080940236),(863,133605428519099),(865,6774859662702258768415708425093199),(866,73752592536779443454320793),(868,203417369329714),(869,1053944579131490446),(870,3449203),(872,113652604369893079082917949),(875,1089995918286594247),(876,522479686430556254),(877,1094503367748313300),(878,4243161012903638253624),(881,1441184320109936669),(883,1445717609974202416),(884,7453326878972119457846),(886,111829881547431942942285874),(888,1657386792259280973),(889,4237642502641024136902981601790237691821367330),(890,3121246),(891,87971601817753),(892,109416789780668749611425866),(893,118210788794518),(894,1089988771393577055),(954,100066027610166),(958,4243233078744483184682),(966,1035948325248549047),(968,123615100291544634567647238),(969,103916131229862),(971,21475270688),(972,12215058489),(973,87421711761558),(1016,133605831172279),(1041,1094495120471548102),(1042,133605160050838),(1043,196819561537603),(1044,196819561537571),(1045,125359158403281),(1046,113813011112078),(1047,1094493471136932041),(1048,175925820325920),(1049,3383655),(1050,2629919),(1051,11843233051280771596310),(1052,118761685926041),(1053,51681073430560),(1054,10551947470165694996502),(1055,101167352111273),(1056,986402131606118542),(1057,8929278100447434563676),(1059,102816283074587),(1060,3449209),(1061,129207784399023),(1064,1094503917638443206),(1065,120960977658043),(1066,1026940026482163865),(1067,1693417239149863000),(1068,8486484160886587252763),(1069,3506270),(1070,109415461452963107158966287),(1071,65288746582760457151651976),(1072,423355959239426062),(1073,3383390),(1074,57180913598520),(1075,133603280773274),(1076,133605831114962),(1077,981897978128883728),(1079,70730683775565250262589585),(1080,33853022344527157685223464),(1081,63777983365176),(1082,98416962281626),(1083,3481959),(1084,100616455323807),(1085,8966153550553756844182),(1087,522479686094930008),(1088,133051376902172),(1089,1058466873409683663),(1090,6862891420739671687193),(1092,1040456873416392902),(1093,1094495670428688586),(1094,981897980947456058),(1095,8523422700980246069390),(1096,8412692695292820635790),(1097,1058448728581857422),(1098,133603012305049),(1099,8523418188582915293334),(1100,8966158066798841749654),(1101,1035945575932575886),(1102,129758144512043),(1103,1058448728514674830),(1104,1094477526137757846),(1105,1094478076094898346),(1106,85769423659067),(1107,34156176267245487659581474),(1108,100066027577372),(1109,1058439931279917086),(1110,1035927981598785678),(1111,101167352135703),(1112,108205613165563492789141574),(1113,932341891634348191),(1114,120960977617055),(1115,10551947470165694996494),(1116,127008761110703),(1118,13577312593941759467568),(1119,113812742217870),(1120,96217938968721),(1121,34458075451054643992690728),(1122,1445719259778662482),(1123,170427993702438),(1124,1053945129088696474),(1125,175925820325936),(1126,16443408569),(1127,208914457518133),(1128,10551893412126692425745),(1129,599233709697994210938191503560),(1130,4169446102449242177584),(1131,2629947),(1132,247613398288011824690650169360),(1133,1044962122311065775),(1134,28411970586423007132172302),(1135,127005875363939),(1136,932341340871843994),(1137,1094503917571096746),(1138,34456821090472030252384262),(1139,3481935),(1140,3449143),(1141,6973711533059362496566),(1142,517963988148158493),(1144,3383643),(1145,3416379),(1146,2580767),(1147,842272098311438490),(1148,190772985692220),(1149,8486470664938361307336),(1150,1026942225773895887),(1151,1040449725382910154),(1152,3440734),(1153,96218677297201),(1154,129207784546474),(1155,125358554357967),(1158,96218006151313),(1159,522465939313590304),(1160,2629943),(1161,102815008759950),(1162,777500098112323837167787278395),(1163,170435509936178),(1165,26296202859679909463449626),(1166,113260167282749),(1167,1040432131183337622),(1168,3416445),(1169,963869287847886934),(1170,14315123807345938333762),(1171,103366643802285),(1172,87971601793177),(1173,12550660249),(1174,133606032556210),(1175,16309330098),(1176,120411020517526),(1177,8670811988390934077609),(1178,1062978718233223343),(1179,932341340804694166),(1180,118210050654367),(1181,1094504467595583658),(1182,120410952958111),(1183,3383631),(1184,27506309415048039130251290),(1185,1094503917571162290),(1186,51681006338090),(1187,8412701705241391390923),(1190,1044962120432017583),(1191,1040432130981970062),(1192,8486484121853924925523),(1193,51680267993117),(1194,1035930179346415677),(1195,1089973374874959933),(1196,1711427238203187229),(1197,1612350795918393382),(1198,8633787858466026315806),(1199,8929278060856559296542),(1200,16309330130),(1201,118761685950614),(1202,14430150809),(1203,8486340030308973068315),(1204,102816686727318),(1205,102816686727321),(1206,3481969),(1207,3383659),(1208,599233709624117157146401759320),(1210,8634058125027915120782),(1212,1825612478804273427332050008104975),(1213,3383667),(1214,3039553),(1215,12416630957),(1216,1053962723422486682),(1218,103366643867802),(1220,522468138336845856),(1221,522468138068213789),(1222,101167351095319),(1225,3039543),(1226,87971601817623),(1227,102816753819802),(1229,522476937382953016),(1230,2213875028714173235226),(1231,2213875032012842336282),(1232,247613398103517356855681695750),(1233,247607957051759260403119505414),(1234,788225053955334286),(1235,102816283836477),(1236,3416435),(1238,4280068011299847987225),(1239,116009215451290),(1240,3121467),(1241,1693415589211209784),(1242,1058448728716075162),(1243,13651108582383788974135),(1244,120410953302203),(1246,120960977617083),(1247,842269349196734606),(1248,103915594293390),(1249,11585073225236054728730),(1250,788222854663643278),(1251,6641602578040591171614),(1253,66499000730108219992170698),(1254,11678122033),(1255,1711429987989159996),(1256,129207382008015),(1257,14765744330),(1258,14698496159),(1259,113812742348942),(1260,1026938926433665174),(1261,1035946125889749142),(1262,73148461663806873517482076),(1263,118210788810902),(1264,1657386792460615728),(1265,3449191),(1266,8412692696942356586638),(1267,129207314784410),(1268,1026942225773961431),(1270,8412710711340798935190),(1271,936862535503962271),(1275,99517681959056),(1276,125358889951436),(1277,118761685475478),(1279,12416557208),(1281,1026942225236975816),(1282,8707921672962785788108),(1283,125359158419656),(1284,1693417237404647449),(1285,65289927300507802853957782),(1286,121506706440334),(1288,1914089222441615402),(1289,8560329705972183711912),(1290,579425459663930110099156361358),(1291,247615514129584102423453556770),(1292,1035928531555958934),(1293,125908712800351),(1296,2028404386284037923462673126735878),(1297,1711543786435682336),(1298,981897980679020598),(1299,981897978665754648),(1300,1094477526070509718),(1301,119861130412127),(1302,125908444364895),(1303,117661570023519),(1304,1094477526070542490),(1305,1441214007192518697),(1307,963883579619401744),(1308,117661569515615),(1309,12322888959833724805134),(1310,13577312602188029493265),(1311,121506236194840),(1312,30225285546889652440727562),(1313,824254950418817166),(1314,119311374598343),(1315,1094495120471548054),(1316,133605831188693),(1317,1094498968963555482),(1318,1058466322915647686),(1319,113647513365766309310562358),(1320,10551929440923711389721),(1321,1094498968359362743),(1322,133056142303399),(1323,101167352160409),(1324,63228227551288),(1325,522480785271013458),(1326,481935743771099215),(1327,84628054184646193696653329),(1328,247615514018881117783834509318),(1329,8634067138824709456076),(1330,175925618802717),(1331,986391685037965471),(1332,1630365194696540234),(1333,62871485144761566481203340),(1334,122407096840658888262115334),(1335,2028466291749516060052333485178886),(1336,125358889861273),(1337,7708107965168621571774659590324258),(1338,134702725243050),(1339,86441664356061815668711446),(1340,1040449725517127830),(1341,202317723697193),(1342,1099011914909311159),(1343,1526756559844098054),(1344,932345739924988058),(1345,134156727762995),(1347,133603280773277),(1348,15369650290),(1349,508965588073840688),(1350,3468397745861227175958),(1351,3407966),(1352,63778922938460),(1353,32040297801471359153422342),(1354,226507180834876),(1355,133605160050871),(1358,125359158263965),(1359,16617195862012337906097615701350277143),(1360,118761685926067),(1361,102816619479190),(1362,1089970077414260850),(1363,118210050842790),(1364,3473502),(1365,120960977641631),(1366,508965588745044048),(1368,87421510402081),(1369,3514711),(1370,508965588073939004),(1371,65288746528717261354746001),(1373,238048025772061),(1374,3547447),(1375,423369154989801494),(1376,423386197420032025),(1377,990910679237206161),(1378,1058459725644292241),(1379,87421510426774),(1380,522465939246284825),(1381,1094498968695120082),(1382,8486488679886492393677),(1383,8486475169637500305608),(1385,8486466158589753508040),(1386,118209849516210),(1387,8634058125577939419334),(1388,51681073496096),(1389,102816485294234),(1390,100065222270992),(1391,114861530175994157374840880),(1392,4243215057748501389391),(1393,16376553698),(1394,127008962691278),(1395,8117288055794293751948),(1396,423371354281426970),(1397,129207314825421),(1398,2028456387322359838346025126608906),(1399,208923651702844),(1400,10469900349),(1401,981870488190181403),(1402,8006855317920656318642),(1403,968374537145229369),(1404,93702598165047054264844328),(1405,113652605288627402797678640),(1406,8412701699742960402574),(1407,12618090910408166268998),(1408,8357145072485475025340971631476770),(1409,12765628834200219279389),(1411,51680737886240),(1412,819754099772031030),(1413,1094478076094898330),(1414,120960976511003),(1415,806196014372839450),(1416,127000640020519),(1417,1094503917571113162),(1419,995408229805039670),(1420,133603012305055),(1421,100615380738099),(1422,1058470171944542412),(1423,203417369460818),(1424,1914154643182379078),(1425,118761685434451),(1426,238048294404128),(1427,508963937866457105),(1430,8670987648019868516461),(1431,1558295504352436253),(1432,103366643630131),(1433,103366642786331),(1434,3039579),(1435,113652309221987349571502152),(1436,972895731106177177),(1437,12766097270135124099163),(1438,6715326463252474626078),(1440,13873608931871713525801),(1441,1711431637659377756),(1442,14497276102),(1443,1089999768255258822),(1445,8966176092744169717970),(1446,1094504467595583690),(1447,972895730301067417),(1448,12322848430735546228806),(1449,990912325283471514),(1450,1040455770481934478),(1451,120960977617053),(1452,114363101438023),(1453,1022640630961644136171813126228),(1454,118207567044679),(1455,1630361895557636173),(1456,1094495670428696791),(1457,69823878770938177635631308),(1458,1711431087903563868),(1459,51681006321696),(1460,127008761258150),(1461,16443408573),(1462,73450951463264434129682638),(1463,8043744286519219970071),(1464,133603213525146),(1465,226503153811488),(1467,15772377293),(1468,932346290217803935),(1469,932332544577454225),(1470,175929444229161),(1471,15827716260403152658446),(1472,1058448728716075159),(1473,129207784661199),(1474,1044962122311327951),(1475,8486479672687237652682),(1476,1058466323519676623),(1477,120960977592525),(1478,118761685950623),(1479,1026938926232305817),(1480,118761685901513),(1481,1040445877025063113),(1482,208914927550524),(1483,10551929453568162258958),(1484,6863008500583537827867),(1486,1026942225639629000),(1487,7969714103204617330824),(1488,133605361270971),(1490,1058460275534569670),(1491,70730683825120790760251596),(1492,86441553801713007995387935),(1493,12617969311018801094687),(1494,1089997559969808440),(1495,1630427871154364490),(1498,133605428519069),(1499,127008761389254),(1500,127008023109787),(1501,12618090910408166268950),(1503,8117414171977224265882),(1504,1058449279075868826),(1505,1094503367748239538),(1506,517962339686219808),(1507,124807925784691),(1508,1044962122311000233),(1509,12214255646),(1510,87421711761550),(1511,66498483964537087903039633),(1512,936862535235526815),(1513,8670987648019868377263),(1514,2028404384168011874736454016098319),(1516,1040428282691272873),(1517,66498447071048940483936400),(1518,6973711525362110013470),(1519,8523422699330979070151),(1520,16443408553),(1521,1896072624640639014),(1522,128656685768782),(1523,134156727763095),(1524,8966144560948835467414),(1525,103915862720668),(1526,2176963526166969524246),(1527,846779544954421390),(1528,113261912113209),(1531,1094498968963571890),(1532,1040432681274695830),(1533,819754099772031033),(1534,16443449524),(1535,1040455772025569454),(1536,1441184319573041169),(1537,1441214006923829265),(1539,1053941280395296874),(1540,8523422700980582056135),(1541,569514683359304237254332252192),(1542,111829918476942290041921591),(1543,1878064824006098994),(1544,11437499272096421175334),(1545,125908511481958),(1547,1058470169796755610),(1548,206715904393272),(1549,203421664567378),(1550,120410684514446),(1551,4243179026750512758839),(1552,111829881506892948957519927),(1553,12349530278),(1555,16376553623),(1556,842261101920100502),(1557,1089990970416472159),(1558,1711431637659377724),(1559,126458401571015),(1560,837756402579406875),(1561,986391134678106271),(1562,120407261962393),(1563,56826413414915290053197854),(1564,810742502202261534),(1565,8412557569709665771688),(1566,133605830893746),(1569,1040455773099507878),(1570,114910240571529),(1571,87971601784974),(1572,14698143897),(1573,1094503917571063974),(1574,1094503917638443174),(1575,102816753819818),(1576,134156727582907),(1577,101716571013289),(1578,127008760971335),(1579,842269349196808334),(1580,87421443293326),(1581,100615985504398),(1583,526977238139502632),(1584,282281160255261575416230772770),(1585,12322906976431257542726),(1586,118208238706845),(1587,1094501167718318230),(1588,833262699832221838),(1589,6899906538516784529551),(1592,1089999760536772717),(1593,133050571595792),(1594,8486321992267675230262),(1595,2028466291749516073564784185065478),(1596,1058470170803527855),(1597,133605830852786),(1598,121510666248348),(1599,120960977436859),(1600,120410080772283),(1601,1053929181807484958),(1602,125358554357905),(1603,1657386792527913008),(1604,65289410570967669760229521),(1607,8043492043707663343646),(1608,12765628834750780792858),(1609,990912328639144093),(1610,1058472916629209118),(1611,1035946675981107400),(1612,15638143144),(1613,71032915316044996990574763),(1614,968376736504078478),(1615,70730646931632093518160014),(1616,8634098642579275219111),(1617,65288783476248604570755208),(1618,1058466322848276625),(1619,13208386729564038815782),(1620,8670996655768945770638),(1621,7674638256168252833807),(1622,224308023345251),(1623,119860794867915),(1624,100616052662429),(1625,133602945056927),(1626,4219253764885110406635521900691482),(1627,127008760987814),(1628,101167351988383),(1629,824246703410593945),(1630,100616052662414),(1631,129207784276138),(1632,1089997561312190569),(1633,1053968764226060393),(1634,127005942538415),(1636,544750745893543643508466991252),(1637,13355924648408021327914),(1638,129205234262191),(1639,968375087236792473),(1640,1094498966815842487),(1641,13651113095330339184727),(1642,1026942225639727261),(1643,16242221173),(1644,1089970077414260853),(1645,124806650757288),(1646,8929151952371149840465),(1647,16241303664),(1648,1089990967061004381),(1649,1693417239149862968),(1650,1099011914909573335),(1651,990912328102273181),(1652,9002956961759147999262),(1653,2292159898610742275262896285294626),(1654,842269899086995622),(1656,842260002139488286),(1657,1040432131183337627),(1658,102816283967639),(1659,7932924197298468274200),(1660,68613513974664914764382374),(1661,129207784317098),(1662,1040432681274720431),(1663,19109680895795185690677187267669344262),(1664,63228227584060),(1665,73448811005867911578877978),(1666,8486430102296889712670),(1667,1094501713648107550),(1668,1040418382992457758),(1669,62476068841212464937440357968072998946),(1670,13873005512194010202168),(1671,11437499272096421175318),(1672,8375664084311025746090),(1673,409871001766641678),(1674,824254950418882710),(1675,927840490828922958),(1677,981870484633411611),(1678,8486484121854260568154),(1679,13872987473606244515896),(1680,963853886832238615),(1681,544755279439118145865691332752),(1682,711654509138894875),(1684,963870386016215063),(1685,1878060425422651434),(1686,1035926881885814886),(1687,1630414672786972714),(1688,11437373169657520111647),(1689,16443449529),(1690,1441184869798633497),(1691,98967590600816),(1692,94911671576630870917136428),(1693,134156727550135),(1694,12550840477),(1695,1035889492785487943),(1696,1099011915513651410),(1697,62870562861605474578579596),(1698,1035914785915191329),(1699,1099011913835569335),(1700,14497276083),(1701,4169446097500835807249),(1702,8744693534779314937998),(1703,981883686357368922),(1704,810742502202146832),(1705,14020579451587936239676),(1706,8523418197380820164758),(1707,1089932688783769656),(1708,1094498966815826071),(1709,114359947468889),(1710,113647956303820501631565852),(1711,127008761372879),(1713,896331460222980056011221336171),(1714,1040450275608486038),(1715,508963389050650680),(1716,7969961814929762943129),(1717,1657386792460804144),(1718,13651680614313188261938),(1719,522479686363365468),(1720,810742502202245148),(1721,14020507339568072835132),(1723,120408805474463),(1724,13873041532197352112184),(1725,711654513232969761),(1726,6937153602757642903437406078885910),(1727,100949475365900790123339790),(1728,1067482319471222954),(1729,1053959970750283865),(1730,1089997561513517161),(1731,1035945572240769113),(1732,14020615486986320183356),(1733,109411771653780155100643355),(1734,1058442681200779406),(1735,601709891971126388097375912136),(1736,284383374390356128959444418741978210379772631227629602),(1737,1414162721943052317),(1739,118210050850999),(1740,12617998487),(1741,133605092688055),(1744,11807006180546168946720),(1746,116010759012502),(1747,6789108968389319205000),(1748,1099011914171326642),(1749,118210050842681),(1750,56825306493165181198278796),(1751,73450582312183786793984172),(1752,62871558931738411075223692),(1753,8671005662968670707854),(1754,6937183316948720518830955654995990),(1755,203417369329699),(1756,11585037196439035527179),(1757,1094496219580260511),(1758,282280554095039643588458012712),(1759,16309305499),(1760,109412029908202684592807978),(1761,8966144560948835704986),(1762,118211594076249),(1763,87421711728782),(1765,927825091356794911),(1767,68915671633582329186009230),(1774,1035947774887903327),(1775,119860592771167),(1779,1616854395612758064),(1780,4169428075403664424985),(1782,134704738787513),(1783,8966144558749409992854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c09f85e30789 0x1adc02184988d6f 0x137c54e86b3147e 0x2146af869f028e) (w 0x1c6a24cc6ad09e2 0x361466f44c98992 0x1cda359c5b10b66 0x1cca360c71702b2)) (q (w 0x1c12363c73511aa 0xbf436086c71806 0x114c44846c7939a 0x1b8623681470282) (w 0x1acc36f86470d8d 0xbfc14684f11abe 0x1b840218055028e 0x126422f8473033e))) (q (q (w 0x21435684f11abe 0x25820cfc69f028e 0x25c224cc6a7089e 0x2b5c24c88431ab6) (w 0xc546098811174e 0x67e042869f033e 0x1266639898b0e01 0x114c535815d005d)) (q (w 0x51c0b28043078e 0x2c44ec415d88e6 0x51c4f7837308a7 0xb2426387a08d3f) (w 0x352407e81450586 0x7bc25b855509be 0x13bc0a383730a9a 0x114c0a344c78c32)))) (q (q (q (w 0x114c14684c688a7 0x1a9c02a82ff0d3e 0x273447644c7828e 0x5943a787fd102a) (w 0x5140af84c7126e 0x2c422b807f027a 0x7ba34fc1470d4e 0x27bc09d84ef1272)) (q (w 0x1a7c35084db08fe 0x11fe0a38085033e 0x1c4436f86471805 0x304c408815d1366) (w 0x11fc0c183150e62 0x1a7c22f8473051a 0x51c02a819f05fe 0x281c24a415d810a))) (q (q (w 0x138c5ad419f82ba 0x205466b86d30832 0x2e1405f89dd12e2 0x2c745fd8ce5180e) (w 0xc5427f8c131022 0x13f40bf85030306 0x132c3088055030a 0x48421983a508f6)) (q (w 0x251c4e540bf828e 0x57405f8a07033e 0x62c0d640bf810a 0x4e41e240118022) (w 0x22d209cc147093a 0x121c298415d881e 0x18bc0428147140e 0x1a3a0cfc0bf0172))))) (q (q (q (q (w 0x3fc0238937141a 0x2140a380551426 0x13f405f80b90c5e 0x6b60cf84ff02fe) (w 0x128424989610885 0x11fe0ae81468887 0x335c4b884e30869 0x1494221847f102a)) (q (w 0x20340d6880915a6 0xc544088b1d17f6 0x61427e817f0306 0x2fc05c862f033e) (w 0x2012042c055010a 0x1a4a05fc7eb0982 0x67e0428a2b08e2 0x16bc21e8011064d))) (q (q (w 0x21244b687cd0ef6 0x190432181971242 0xb8459382130c7e 0xe14513886b14ca) (w 0x5140af816302ca 0x149402a8a25028e 0x65e23886a68023 0x13bc4cd84b70b15)) (q (w 0x12841bc81971856 0x3774292801109be 0xcf41868ddf033e 0x21451584710cd6) (w 0xcb42638ad68023 0xc4418680b908e2 0x46008862f010a 0x65e5788cdf0b7d)))) (q (q (q (w 0x67e17085931311 0x4da0d6c2131bd1 0x214238801109aa 0x4de0088147127a) (w 0x10d616381d3145d 0x28e20d2c1a50171 0x15405c82ff0446 0x13143a34223828e)) (q (w 0x88c0d2443d8e92 0x69609b86fd026e 0x19c03581f3005d 0x170445385b283e7) (w 0x18fc32089211092 0x243c532859b0b3a 0x28fa111c46502aa 0x1dec1118443986a))) (q (q (w 0x28e4262828d0f9a 0x10f417080b905fe 0x51c02a84a10966 0x5740088137034a) (w 0x1faa111c011028e 0x110a23fc7f9098a 0xb84335898902aa 0x51c25084b3087a)) (q (w 0x4dc2c981a50022 0x1eec0808b528887 0xbfc262828d183e 0x88c23f84430172) (w 0x694008814700aa 0x302c3f941a5826e 0x1d240a487508447 0x57c0a282e115e2)))))) (q (q (q (q (q (w 0x57c1708701028e 0x273a221c14702ca 0x13540ae449585c2 0x2ffa260c1470022) (w 0x51c02a832f17a2 0x31ca263c1a5010a 0x243c13383570292 0x57c0a284650886)) (q (w 0x13620a4c14702ca 0x13dc38d426785c2 0x52439a87390e6e 0x51c0b1815f028a) (w 0xddc26084f1098e 0x4405c84d50272 0x58c3cc8137034a 0x1e7209cc055028e))) (q (q (w 0xd7c270879f14d2 0x180417e863d12de 0x126c4e684b3147e 0x131c1e180ff081e) (w 0xf1c0218bd1149a 0x1e640d28085065e 0x5260a3801100aa 0x4e40088c35028d)) (q (w 0x1b6a0a4c14906af 0x5240088085061e 0x5241bb89d48293 0x5260d28011028e) (w 0xcbc2638a4d09e1 0x5240d28011010a 0x180460184988887 0x191c4908043032e)))) (q (q (q (w 0x2c7436f86d50d6e 0x119422184ef0d66 0x21418681470172 0x52409c8137034a) (w 0x1e6400884b30942 0x2d4a021ca3f00aa 0x440a3804301fe 0x208a008c3570272)) (q (w 0x13143d340439812 0x1caa042c0550f52 0x1f2209bc729098a 0x4e63a187c7092a) (w 0x52600883cb0359 0x300a0cbc4d10021 0xa340d2c2130dce 0x58c0b28a2710d6))) (q (q (w 0x289400883cb028e 0xf2c0d241ad80aa 0x55413341a58022 0x21ac5c68c8484cf) (w 0x28ac0088147034a 0x4414884d71436 0xf621abc055144a 0xd5c51383d988e6)) (q (w 0x377c5158147035a 0x2c40a341ad899a 0x137400843579456 0x441ee84528887) (w 0x69224cc1ad08a7 0x203440887110522 0xf9402a84990f5e 0x36a0d2c011035a))))) (q (q (q (q (w 0x11cc0558163002e 0x6140bf87310546 0xf940a3805508a6 0x6b40d2801107c2) (w 0x5c05580da834b 0x18bc0d280b8835b 0x114e1be83c8834b 0x110c0d2893d028d)) (q (w 0x126640883188887 0xdaa260cc1f0f75 0x2aac0a3436b8886 0xf8424c8197034a) (w 0x110e008836b07ba 0x51c0088aab120d 0x27842ed82f68933 0xf2c146821305a2))) (q (q (w 0x1c443e187af0022 0x69402a8499101a 0x441b583e5032e 0x275c09f44438886) (w 0x40424e83bd0776 0x65c0d281470886 0x13020d2c01106d6 0x2e423f84c50522)) (q (w 0x135c353436b810a 0x1b221ddca2b0022 0x13e4255897b08fa 0x99c442863d08d2) (w 0xe140aa8a650aa6 0x89c61582910c5e 0x223402a8a25017e 0x32140ac886a84cf)))) (q (q (q (w 0x4422f846d178a 0x28941488a1b1456 0x37c573438580aa 0x564109839b133a) (w 0x289c008886b07d6 0xef60a3815f1bbe 0x3c46a4808b0105 0xef464283570802)) (q (w 0xb4413383850c9a 0x286c5158011028e 0x289c1dd80bf044e 0x223402a8a25032e) (w 0x25844fc86a680ab 0x694445840906ea 0x13ac4d987e4817f 0x164442485871472))) (q (q (w 0x2fb45648641043e 0x13140d2815514ca 0x11940428291012e 0x13143dd8bb5087a) (w 0x65c02a80bf0172 0x1540cb80bf026e 0x51c26e893c810b 0x1541b582678022)) (q (w 0x99c09b4085810a 0x88a02ac055010a 0x56410988510292 0x28e451b83530692) (w 0x4dc2018c850632 0x65c05f849b145a 0x51c1dd810113ce 0x2160d280550022))))))) (q (q (q (q (q (q (w 0x4451584dd1271 0x13205fc055028e 0x28b41638c8503a6 0x4f409f80b100f2) (w 0x40400884d3095e 0x10d209bc1a5028e 0x18f44bd86c9043e 0x51c0af843d0c52)) (q (w 0x99c23f89af034a 0x40409b849b07da 0x1540a38085017e 0x13740588a0a80ab) (w 0x216008814709ae 0x2fe02a862f0172 0x2c7427e8a0713a5 0xf740d280bf06ee))) (q (q (w 0x156008805507c2 0x51c0b183d91455 0x31240a340bf80aa 0x21402ac0bf00aa) (w 0x23f44e940858172 0x18bc1bb8b1d09fa 0x4402a83dd010a 0xc1c5494011834a)) (q (w 0x82c102803680ab 0x180426440858022 0x1c940aa8742817f 0x51e6b98800826f) (w 0x444908681091a 0x65e0088b3c8293 0x6960a8814b0e01 0x88e3d780930e61)))) (q (q (q (w 0x1d9c3b18a5d0edd 0x44075848c84cf 0x24c145864486af 0x5ac39287090426) (w 0xdae008814502d2 0x5260488b230291 0xe163b3814b0e95 0x273a1ddc14f0e35)) (q (w 0x1b942a18c91055a 0x216c43186b50c1a 0xab600885571552 0x1dc21dec2d1028d) (w 0x340a21ac8030d4a 0x12f221ec011161e 0x2db4275839d1492 0x34d404988368887))) (q (q (w 0xb446a9447d8022 0x1266168843c88ff 0x1dbc156c3650559 0x248423f86a30ee2) (w 0x11fe00884a1151e 0x19fa260c96116c5 0x3ac24c44c58022 0x29ca23fc4a108fe)) (q (w 0x20c224cca9d067a 0x1bd41de44c78536 0x11fe00884a108fe 0x132616b80e50879) (w 0x191c49084990e8d 0x12842e18a8f0992 0x1f8c3bd87cd0fc2 0x12663f4801105a2))))) (q (q (q (q (w 0x10f407586a30ee1 0xe82265c4a105a2 0xe8623f8c7d0886 0x1e0c54e833d0c71) (w 0x19e2266c8090faa 0x175418f869b09d2 0x1494414882714e6 0x13e42508b7d099a)) (q (w 0x2cec58944cd8aba 0x1332269c0111696 0x3ac2ce859b01b2 0x128421e85c10b7e) (w 0x170c32385370aee 0x24044f18a8f1242 0xe8435182d10022 0xe8623f84990996))) (q (q (w 0x10f6147818b04dd 0x1ffc327831f06dd 0x15742ce8b6d02f2 0x16fc18483d10aaa) (w 0x19a45be8a730b82 0x2a3c42d86471242 0x1f4429b84a10b86 0xb443ef877f0ff6)) (q (w 0xe8423f88030022 0xc7e64187708613 0xc221d0c14b0775 0x10d440e4309899e) (w 0x10d61b28a688777 0x3521d4c5250751 0x1c3a23fc087014e 0x19e43b6449982ae)))) (q (q (q (w 0x133669282b28997 0x10d226cc011006d 0x25bc43484f789c2 0x131437283ed0a63) (w 0x1d0c3e482e10272 0x2b6209cc7bb0f8e 0x1cea2a9c0110f32 0x162e1d0871d02aa)) (q (w 0x38c3a38a5d0ea5 0x99c5478681091a 0x34ac54742678022 0xb843a983650aae) (w 0xb2430281c3123a 0x2a5c008855315e2 0x133c25083090272 0x176c49c858a8bb7))) (q (q (w 0x1284184813909aa 0x4437a8d528bb7 0x2a3c0a483a68c53 0x2ad43a941498022) (w 0x65c0a48af301c6 0x317c53441498022 0x2a3c6b782110d62 0x1d4c16f8b0706ca)) (q (w 0x2c5c578891d05c2 0x52600884a10292 0xa0c22d85150cf9 0x14140a4823d015a) (w 0x99a0a4c92b08e6 0x31f40a48acf07da 0x176c4958473097a 0x52625083090272)))))) (q (q (q (q (q (w 0x1dbc3b886f50929 0x1be2133c0110296 0x35bc52e86b10b22 0x1d4c3aa8365151e) (w 0x99e00882670e8e 0x522317c515066d 0x4e42ed892b04ce 0x27b209cc3090942)) (q (w 0xc4c210842b17ce 0x2aea09cc139062e 0x443d185c3051a 0x99e05a8c668293) (w 0x82c3848cab0261 0x170c41d85c70bf2 0x524133875f01c6 0x443a182e10f76))) (q (q (w 0x2ac19b86fa8293 0x52409b814b0ebe 0x31f425e8397073e 0x23ea055c3090e86) (w 0x135405541378842 0x31f409c8443026e 0x4ee49a813a8157 0x12f41ce83910156)) (q (w 0x31f409c8443026e 0x128437a81468157 0x44055874b05c2 0xe741c8813a8273) (w 0x4e42218137097a 0x31f418480ab0f7e 0xb0c11b8c3a8157 0x2cc1414137858a)))) (q (q (q (w 0x4ee11e81990273 0x10d42dd8a7b18bd 0x23c44b686b50dca 0x131424582df0d0a) (w 0x51e008855706ca 0x12e425d8cd50981 0x1f1c3e4814707da 0x141425087c30f76)) (q (w 0xb0c34082be8293 0x4431482c9151e 0x12344238a7284cf 0x218c34089210c7a) (w 0x1e14405881d151e 0xcf41338a5d0fae 0x128427e8583153a 0x245a15fc01107da))) (q (q (w 0x240410f8b6911d2 0x1f8c3d38267153a 0x2a72133c0110942 0x204218bc4cf0d26) (w 0x99c18b880d028e 0x133c26083ed057e 0x12e428284a10276 0x2ac0a484d90976)) (q (w 0x1ff418b413b8612 0x4ee22080ab0276 0x321c32a86f10ca5 0x9442cd85b70a4a) (w 0x134c5398d1f0f8a 0x248431e86bd0da6 0xa3454788630d02 0x1f043bc87c30f46))))) (q (q (q (q (w 0x2a5c00887c90f72 0x12ec66a8a9d067a 0x1f0c05584a10972 0x51e18487bb0276) (w 0x18120a4c4e103dd 0x2dc20f7c2f90592 0x74c0558a87021e 0xe4449a40ab8276)) (q (w 0x2ac0a3410f873a 0x351a01bc011006e 0x234209dc4210856 0x2ac3ca414782a2) (w 0xde01b83090f7e 0x2ae39d81570e05 0x1dba128c0110ccd 0x6940554267991e))) (q (q (w 0xacc4d88b948157 0xa1410f899e834b 0xafe0cc8bf90506 0x4ca097c011025d) (w 0x4422341338022 0x4c600881308613 0x123a09ac0110269 0x4424643378022)) (q (w 0x1106008848a873b 0x1132221c0110895 0x4422444478022 0x112e00884908893) (w 0xeda1dac0110769 0x441d843b78022 0xee600883b88763 0x2182226c01111b9)))) (q (q (q (w 0x444a9448b8022 0x123e0088a58891b 0x2afa248c01114ed 0x4456044c18022) (w 0x1356008886289a7 0x21ca212c0110849 0x4436c45c78022 0x170e00885c28bb7)) (q (w 0x2a3a314c0111201 0x4442d46418022 0x19360088aa88c8b 0xcaa1b7c01106dd) (w 0x444d6432b8022 0xade00882b68c9f 0x2d421d3c011074d 0x4436146678022))) (q (q (w 0x19fe0088b668cd7 0x2ab2342c0111289 0x44174469f8022 0x1a860088a5a85d3) (w 0x2a42352c01110fd 0x4468046a78022 0x18c600886308d5b 0x340a2dcc0110b71)) (q (w 0x4458346b38022 0x1b0e0088d4a8d6f 0x2a2a194c0110651 0x4441d46c78022) (w 0xeae00883aa8dab 0x17b236cc0110ef9 0x4457445ed8022 0x179e00885e68db7)))))))) (q (q (q (q (q (q (q (w 0x359a370c0111759 0x446ab46e78022 0x1bbe0088d6e8dd7 0x219237ac0111af9) (w 0x442e546f98022 0x1bf60088db48b97 0x1912008c0111519 0x1834322470596fe)) (q (w 0x1cae55984428e1b 0x107e694841f0eb9 0x13623adc3ed088d 0x12fc3fa477d840e) (w 0xe409944bf86ca 0x1e760b084d88f2b 0x13623d4c0b10281 0x1fce14287bd998a))) (q (q (w 0x73c27847f585f2 0x209e10b82031886 0x2b5241bcbf90f41 0x2cc4b142318462) (w 0x210e25089ce9077 0x352422c0e10261 0x20ac06e484780be 0x21362ee86449057)) (q (w 0x5843d0484f826a 0x2186089806c90b7 0x2c02431c35501a9 0xb442e184d50c8e) (w 0x1dcc0ad875690cb 0x21ae38c815102ae 0x21ac42dc0a310b5 0x21ce03b814090db)))) (q (q (q (w 0x35243ec08701a9 0x3dc04382c300f2 0x1b943e58a730592 0x170c26a88650c8e) (w 0x2a74267833d002a 0x21b43b9814b0eae 0x1e243ed8813102a 0x208443584a1028a)) (q (w 0x21fe26a863c90db 0xb24170811b0ead 0x369a43fc87f05ee 0x7c46a14885814a) (w 0x33402e8bf9023e 0x1dca442c8850192 0x22143ab814b1972 0x1edc142814509be))) (q (q (w 0x1faa442c86d051a 0x31c4193837307a2 0x135435e85750ae2 0xa643c487db0d4a) (w 0x2054538845f10fe 0x206a443c8210a4a 0xe8c43f8887110a 0x21b40a284df14e2)) (q (w 0x311c3b94885902a 0xa402c87570296 0x21b426f8a71110a 0x1dca02cc815028a) (w 0xa43ab814b10b6 0x1eda42dc81514e2 0x221c146881b106e 0x1b406480d110fe))))) (q (q (q (q (w 0x29c402c885b0746 0x2054436814509be 0x4d441a88ca80b3 0x9fc3db809d051a) (w 0x1f43e582e704b6 0x45c0fc80df01ee 0x45a41bc0870236 0x21c41b885b80ee)) (q (w 0xbda41bc1fb0062 0x191c3db887f851a 0x47c2e182c914ae 0x4c06880cd154a) (w 0x1d5c41b80671a9a 0x11cc3fc87730296 0x21b426f805903f6 0x248432041fb828a))) (q (q (w 0x1d5c1708d89106f 0xe4c2aa81fb0dee 0x137c40a8a7100b2 0x211a02cc14510da) (w 0x28c0a0813d00e2 0xe4e03b80d483f7 0xb4436d484780be 0x10c412d85a0910b)) (q (w 0x47c03b807f01ae 0xe4e047839300c2 0xb9c0d8889f0f41 0x18406e825b154a) (w 0x46408b81f700b6 0x1d5c40f8393011e 0x7ec3b9814b0d8e 0x1641e584d7190a)))) (q (q (q (w 0x20544368821028a 0x1b6c07b87ca80b3 0x23c42382050386 0x7ec3b9814b0eae) (w 0xbcc0a284d7190a 0x16410584d901be 0x2af469841fb902a 0x1edc2e181890727)) (q (w 0x291429a8bf90a3e 0x1b4022801301a2 0x52c3ab802900d2 0x206c03b81610ee6) (w 0x29c423c87f90dce 0x7ec26f845f08e6 0x136417a820b028a 0x16440a886d1042))) (q (q (w 0x45c066806c82c3 0x29c4423c02903f7 0x16c634488789be 0x9c06e825b154a) (w 0x23c08b811900c2 0x1d5c44384d7190a 0x5842b087730296 0x205402c820b09b2)) (q (w 0x18ca02cc86d028a 0x164435416189aa 0x51448684d880b3 0x53c3b981590e32) (w 0x6ba02cc0590e72 0x82c36a463383a6 0x21ae08f80690592 0x8242a78a55078d)))))) (q (q (q (q (q (w 0x2932446c1d3008a 0x30a21a8c3510696 0x8ec67a48b582be 0x23564ba83c89177) (w 0x40c46ec07b1301 0x210e164884291df 0x13b2478c1d31159 0x139c66548fb936a)) (q (w 0x24262c98a089203 0x112a485c3f504a1 0x7dc036490d87ea 0x18b4606491783e2) (w 0x246602384d88c5b 0x136248ec39106f1 0x78415a4945926e 0x236c26c41e183ce))) (q (q (w 0x252e59a839c9293 0x2dca16cc6b105b1 0xbac3df495389aa 0x22b426c49618f96) (w 0x25be1fa844692c7 0x1df24b8c9c109b1 0x1b3431449738062 0x25de10f868692eb)) (q (w 0x7ba23ec14f08f9 0xb6c45341ef83a6 0x119404a844892f7 0x261e10985729307) (w 0x19344a9896d1179 0x132625384c8917b 0xeaa4c7c2130d6d 0x73c4d24991894e)))) (q (q (q (w 0x266e0a78a509333 0xed24cec09d074d 0x303c32044bf897e 0x128c1b489a0933f) (w 0xc9418e8681094a 0xd9434b864114ba 0x13ec27a86a086d3 0x5c40ba8544934b)) (q (w 0x269418083689357 0x1ac44d583f50d2e 0x170a1b4c3650c82 0x7bc26c4697964a) (w 0x26ae1bb849e934b 0x2f3a4d6ca110c99 0x20d409749b18976 0x272635a864c9377))) (q (q (w 0x272e2ab84d51529 0x179653485e50a81 0x2f7a4e6c5ed04dd 0xf8c1e283c706e2) (w 0x275e16d85ce93ab 0x191c55e82f904d6 0x254c2e18211041a 0x2776334864493b3)) (q (w 0x61a4f5c3651359 0x4d24f6c2e505c6 0x112a4f7c76716de 0x27ce1fa89f186ca) (w 0x27d63d587a70f66 0x1d9c3b789f30ee5 0x16a460649f38ec6 0x2af404e8bab1a1e))))) (q (q (q (q (w 0x1a0c36686770d12 0x20dc2e0468387ea 0x140e289a28d13 0xe9c09882b5003a) (w 0x190447986450bba 0x1a464ee8690856b 0xf361e883cd0ca5 0x1b524fec0791369)) (q (w 0x1092500c157059e 0x1cac32244258b26 0x45a505c3230e57 0x93c4d1439b8736) (w 0x3040d4800303c6 0xe09980c305fa 0x1a9a060c2d10d11 0xd2c5ce40c38b26))) (q (q (w 0x1b8a0d4c3c5078e 0x96c13f41e38296 0x64c408822f1a6e 0x4c401889c0849f) (w 0xa14532863d0bde 0x3f43b8814b04fe 0xb943aa80df0576 0x87c6b642bb849e)) (q (w 0x191c17c828504fe 0xb2431485c30d9a 0x1dc446087168d13 0x1a243aa814b02ae) (w 0xaec51884ef0a9e 0x93c0fc81eb05ca 0xaee4c2824f8332 0x93c0e682c100fa)))) (q (q (q (w 0x314466f898a8d13 0xa1414f825d1af6 0x200c25389690eaa 0x64c3448d370206) (w 0x3dc3aa80fd049e 0x7c469b424f8576 0xaee12d820318a6 0x1a2614f82a11a6d)) (q (w 0xbe2127c24f1545 0x17ac2ee863d0006 0x191426a83a70036 0x1f643b8814f0916) (w 0x1194001c80f0f0e 0x24409c80af0fee 0x93c13a8277050a 0xbe22f5c6890e6e))) (q (q (w 0xaec16049699376 0x9dc13a85eb039a 0x13b45294275849e 0x74c14e819900f6) (w 0x119414d80028577 0x2946cb87370fee 0x93c13a80af0122 0x93e0a5848c8007)) (q (w 0x9d6443856700d5 0x70c3e482d10b71 0x200c42f88ad1a7a 0x2a742598015065e) (w 0x26c453884df0942 0x86410b8d37011a 0x1141e3835f04ea 0x1cdc3aa83e504b2))))))) (q (q (q (q (q (q (w 0x5440a7814b0e2e 0x1f2213ac811028a 0x200c65180eb132e 0x137c54e84b3002a) (w 0x1d5404689b114e2 0x1dc469b814b04ea 0x219213ac8e107ca 0xbac3fd877f0fa2)) (q (w 0x974613886d12c2 0x328c05c8091132e 0xcf400a832d01aa 0x137c2508a9d0966) (w 0x61c04689b114e2 0xf1c18d825906be 0x19a175c3e5008a 0x159e1c88015005e))) (q (q (w 0x16e606b82550105 0x16e4063807904c5 0xce46a0888d04c2 0x1141e3837d12ca) (w 0x61c01780c780ce 0x280c18c842b085a 0x6a42b38565140e 0xf9402282590722)) (q (w 0x1912130c27505d6 0x16e618482639566 0xfd4041823900b1 0x33406485b907da) (w 0xe540c3838500ce 0x11cc53880b91082 0xbac13084df08be 0xc6c12c88e104ea)))) (q (q (q (w 0x3261f28045078e 0x1512130c4a70ea5 0x313c06b42759392 0xbae56281d314e2) (w 0x16242c78baf14e9 0xfd419b805904c2 0x19344a0860d0d6a 0x117c23980b90c8a)) (q (w 0x1fc17585e309be 0x1dc0c3807d00e2 0x9641af8385020a 0x37c02283c70636) (w 0x29c426f426187ca 0x17ae24b83710a8b 0x2bfc2218b6f0ecd 0x162402c82631083))) (q (q (w 0x95c12f8a5700fe 0xa4033811f01a2 0x133c2398a710172 0x1141e3831b08be) (w 0x2341f282590bd6 0x4346d88a9c811b 0x61c04684df021b 0x32462385eb04c2)) (q (w 0x236022825907ca 0x41403b807105d5 0x137c2f18187021a 0x3261f2804504b2) (w 0x1adc36a886b0ee9 0x344066818714ae 0x29c40d4839500ce 0xf9402282590192))))) (q (q (q (q (w 0x12343a040c9811a 0x61c52b89b10d6e 0xe5403380d1019a 0xf94022825914e2) (w 0x31a033c0c9011a 0xbc501842b085a 0xe440228567097a 0x4361428952818f)) (q (w 0x31c54e80151946 0x137c1c881870aca 0xf9412c80c900ce 0x82c10c8217011a) (w 0x12cc2b38a0680cf 0xf941b88a7109be 0x2346238066811b 0x136412c8045042e))) (q (q (w 0x1dcc02c8b9680cf 0x3ac3e4408d8f6e 0x26d426c40c79006 0x6a611382b68193) (w 0x20c2130c8f51b25 0xfea15bcd0f1222 0xbae2218447082a 0x72a0cdc19b0a3d)) (q (w 0x24c00841cb8c2a 0x12f60b38c88891b 0x353a08ac0f70229 0x1df228fc2a1053e) (w 0x2f8c31445678416 0x1dc418f85708bc7 0x1856191896e8bd7 0x1e7a3bac395005d)))) (q (q (q (w 0x2bc417d479f8006 0x21ae0e9854e90bf 0xeda436c84d116d 0x265c0c3488787aa) (w 0xaec26c488d8362 0x22b61af8a688577 0x136247ac91f09b1 0x25064f089039206)) (q (w 0x110a4b0c1991885 0x21cc47049a3812e 0x30b43b74873808e 0x26ee26a848b0dca) (w 0xe3e1e4838f078d 0x18c2130c2610921 0x18821e4c3a7131a 0x223414146218666))) (q (q (w 0x7ac11e8c271a76 0x351c03f8b0b1462 0x334427085e29407 0x6243f287e90a4a) (w 0x178e11e827711ea 0x23d645d81eb1b31 0x22ea506cdcb0ec5 0x178c13f82bb8576)) (q (w 0x119448745e3847a 0x1d8c2c887dd029e 0x1f8c0578a030166 0xa843948d990592) (w 0x96c45d81eb1a2e 0x28a414e82851b32 0x336c49645e38bc6 0x8f451881eb111a)))))) (q (q (q (q (q (w 0x114a3eec25b0362 0x270443d89430a2a 0x6c412e8cdb0b02 0xc4c14187dd0206) (w 0x9fc27e8a03119a 0x264439d4453847a 0x18fc2f781310ece 0x137a2c0c2f90c7a)) (q (w 0xc42c0814510c6 0x1c4466842908a6 0xb9406f810301fa 0xa1416487dd0c76) (w 0x280c12e8cdb054a 0xa0c13f81b109fa 0x249c26c42a5847a 0x97466d82a508a7))) (q (q (w 0x9fc0d884fd1406 0x9fc668823d0506 0xaee15d82a5847a 0x226c56983e50091) (w 0x1260eb84eb0a96 0xc45ed81451375 0xc6e781d3008a 0x168c18783130092)) (q (w 0x23dc15d82770c76 0x1bc47a859104be 0x280c45d8077015e 0xb246ac84fd0166) (w 0x178c15280911b32 0x1f745854049847a 0x75e11e827f0506 0x32141f283fd14c5)))) (q (q (q (w 0x10246aa84ec847b 0xf2c1db42a597ee 0xff614f8a568577 0x19a2c0c16b1361) (w 0x7346d7406782da 0x178e0a2893882db 0x28522fbc1710bed 0x59c42347dd808e)) (q (w 0x21062198840908f 0x305a431c30519fd 0xa343ae487b83a6 0x23d648888c69177) (w 0xeca488c5ed1a61 0xe641e243b38416 0x363426c4399905a 0x5343f6482d8062))) (q (q (w 0x256a0a6c4bf076e 0x1d943b8876d1a0a 0x24b63568772897f 0x1d9c4a1c3f50d91) (w 0xc8c3328a3a9363 0x51408c858a8ccb 0x270666481189377 0x1eea501c29b0e49)) (q (w 0x283e3b187df01d6 0x163a4f8c0eb13e1 0x2392508c40d0482 0x84c45e4a13848a) (w 0x285614687a2917b 0x1db250dc28d0f69 0x349436d4a1d99c6 0x28961468830943f))))) (q (q (q (q (w 0x1c0a513c2d108f9 0x11fa514c7710426 0x84c36a485590aa 0x28b605380829457) (w 0x28be16882e10e85 0x2fe2518c3230611 0x24742a64a35814a 0x34fc3f44a3789be)) (q (w 0x28fe01883b89473 0x1732522c56109b1 0x69c2e08a2303ca 0x17da511c2fb05f2) (w 0xac40108a4983ba 0xa6c38e4a518566 0x9fc66780b514af 0x2d467b4a59850a))) (q (q (w 0x85c10c8c3894b7 0xae462980d294c7 0x46253bc07900e6 0x3dc04381b11056) (w 0x4c035876b040e 0x4c0bd806514c6 0x164c674406594c6 0x35403d89cb0b22)) (q (w 0x26d42c0876f14e2 0xbb453b80f7010e 0x4c0bd876b0592 0x1ac46978c809057) (w 0x1d8c4f586410ece 0x1dbc18f80450386 0x20ac66680650c0a 0x26ea032c1450ee2)))) (q (q (q (w 0x1dcc03980c30942 0x162c07b8a870586 0x1764314482b863e 0x3dc0c4828b136a) (w 0x22ac49982030eba 0xc7c2a045d9854e 0xb1c0e18a1112be 0xb94650876f01ee)) (q (w 0x6543b686410d62 0x87c20f82e317ba 0x18a4474826b04de 0x6240c9875d0516) (w 0x2f741718a630bb2 0x317c2a049338e3a 0x1dc418f89cb041a 0x684282829b05ee))) (q (q (w 0x1ac410181c30ede 0x26ee26a863d0c82 0x119c53bc38d0d15 0x2e542a08ccb08d2) (w 0x1d843b9895f091e 0x282a4afc76f0ed2 0x1d9420f8a8588ca 0xa6c4af8a1102da)) (q (w 0x1db427681c30e3a 0x190435889211376 0x80c10380450ec6 0x2f7453185d91266) (w 0xb242c5815505c6 0x1766415816d8e3a 0x2f02415cabd0b85 0x162c0b685d901ee))))))))) (q (q (q (q (q (q (q (q (w 0x276c43b84be82db 0x66447b807f0c9a 0x6244bf827304ee 0x129c4c8892c84e7) (w 0x23dc06f81030ece 0x18a4474826b043e 0x25ac3ae88bb0c82 0x80c022818904e6)) (q (w 0x30e40e6873b137e 0x33a2135c2c902da 0x129c26286ad07da 0x9de41b89ce84e7) (w 0x128424e835f1359 0x40c16381c304ee 0x1dbc18f82730ece 0x17663b187710592))) (q (q (w 0x1fc25385891259 0x24b64da81030ece 0x1a22ecc2c90bb2 0x96402289338eea) (w 0x95c12f85d907ca 0x51439d826b0302 0x1144df893284d7 0xdea2ecc3e504b2)) (q (w 0x31fa3bac7750056 0x1b400a837f140e 0xdea499cccd0ed6 0x17643ba893307ce) (w 0x9dc3b84775999a 0x1d9c3b782e1094e 0x9ac3ba8c81199a 0x9ae0a2816d0e76)))) (q (q (q (w 0x1960b6817d00c9 0xb0427082d90c81 0x164c3b982370b0e 0xc7c41b85bd0b22) (w 0x15ea16cc2e10ede 0x1dcc32089a90b26 0xb04270821f046e 0xa9c16c88ab197e)) (q (w 0x58216cca63042e 0x82c0fe87931176 0x9cc67841fd8592 0x1dc40fe82c70ede) (w 0xb243b580670ec6 0x24b4531825f04ae 0xb64164825704be 0x5b439d826b14c6))) (q (q (w 0x2f7430b416d80ca 0x2f7461b816d00ca 0x2f0a032c16d00ca 0x7f611f840d0c42) (w 0x2ac135ca290da9 0x1cec26c804505c2 0x1252139c76b153a 0x1cec2508771106e)) (q (w 0x1ab216cc76b153a 0x188639d861785c2 0x18843b982d91a0d 0x1886250876b153a) (w 0x1dca0b6c16d09b1 0x2a7439d84a10c2e 0x21ac26c46178ed6 0xc6c13983c68eeb))))) (q (q (q (q (w 0xdc26184e10cf2 0x21dc310876d140e 0x185c3b587710c9a 0x130e12089b484e7) (w 0x37c692875f09b2 0x1284569835f066e 0x183454e8a070ece 0x185c3b586210c8a)) (q (w 0x4ec18c479384e6 0x1dac264875f021e 0xf341b385d28277 0xc420983b70772) (w 0x1dac087889f0632 0x43e3b487590ec2 0x78419b80251441 0x349450f84cd12b2))) (q (q (w 0x634087875f05ae 0x1d744ad81890316 0x1d8c68284d90276 0x1d8413987650f26) (w 0x281c3b384a10ed2 0x18343348a9d0e76 0x1b94310876d0c8a 0x21dc2e185df09aa)) (q (w 0x185c3b587710c9a 0x43c16c876e821f 0xdb4527410f89a2 0x9ce29285748277) (w 0xed216cc70d1921 0x138c33c44cd86ca 0x52c17e46178646 0x38c69287428c43)))) (q (q (q (w 0xd72386cd1b0f7e 0x27740a6433b8676 0x1e4e10f8630829b 0x1c3a455c1510e0d) (w 0x1ec218492d82a2 0x1eaa499c08f01aa 0x34144b749599732 0x1d424afc7670ee6)) (q (w 0x1db24b7c7550d4a 0x25bc0a5877110ae 0xbaa4d6c6291092 0x341426542eb864a) (w 0x52c3aa44cb8ee2 0x52c45d49bb8ee2 0xf544c34a1f9152 0x1fb430b87fe930f))) (q (q (w 0x2ccc4cf47ed9002 0x1c72527c3f51216 0xc2c2864a6388ca 0x2a2e14d871a8617) (w 0xe0e1c1838b0a7d 0x1c440a78a710dfd 0x8fc679438b8e06 0x2a3e2758dbe951b)) (q (w 0x11be1ff846f08ad 0x1eca548c3ff1595 0xd4418c4a9398ea 0x19a41dc43519712) (w 0x2a661318446952b 0x9c254dc84d0261 0x1dc2415c1891056 0x1d72552c71702a2)))))) (q (q (q (q (q (w 0xf8426f48ab9156 0x1a0c1ab4aa988f2 0x12d45ab435787ea 0x3c44d744b5880a) (w 0x2aae075844a8d07 0x1fec4098cd30fdd 0x1c3a3f7c4fb09ea 0x24b43b349439286)) (q (w 0x2ab62c98a1c925b 0x2abe40d8d6b103d 0x1db43b386ed0edd 0xa0c0df822e8ddb) (w 0x1cda117c4ff0502 0x2ad63b880c71336 0x2ae641888351079 0x294c03f807b03ad))) (q (q (w 0x1ec03b89aa94a7 0x1dac0a5874e9577 0xfa41f38b8e957f 0x2b0655f858b0156) (w 0x20447b870d04a1 0xa7c1f684a100fe 0x281c1c284571ad2 0x2b0455f84df015a)) (q (w 0x2b160a2858b08e6 0xcb463e83310f19 0x1bec23984df158a 0x162c0a28ac1015a) (w 0x664299833a958b 0x1784314433b809e 0x164c19d83c106ba 0x127c0f9858900b2)))) (q (q (q (w 0xa1446680750506 0x36c63e807300e2 0x5455b84df01aa 0x514186830f08f2) (w 0x1c656280ab0b16 0x22fc0f9c04509b1 0x1c344a5433b8156 0xd7610f823b0d92)) (q (w 0x127e04180df1215 0x226402c83f506ba 0x128405c8421085a 0x51426f8a07070a) (w 0x1c419d8339157e 0x32c24f4533958a 0x10441fa835d04fe 0x162c56280b900b2))) (q (q (w 0x2b8a065c3850942 0x1b4065823f112e 0x14cc18c85a3073e 0x281c1fe833b0672) (w 0x1c4562814509be 0x2afc2c580ab00ce 0x1b4068827e8197 0x8fc0658a71073e)) (q (w 0x19c05283e5028a 0xcee55f858b0156 0xd74041896b0209 0x1b41fa80cd01a2) (w 0x281c1cf8411070a 0x32c0388a7108ee 0xf9456280b9028a 0x162c55f8067014a))))) (q (q (q (q (w 0xcec02c84a10156 0x26a460d827e8677 0x2bfc36e8675050a 0x1645c5838507ea) (w 0x225c33e435d8172 0xc6c19c835d047e 0x6721aec58b014a 0x34429a8895168e)) (q (w 0xe54022806d0026 0xd741e188bf174a 0x1c419d845f14e2 0x51405280670196) (w 0xf945628abf0b16 0x1e4c04140cb8156 0x414517870d0e86 0x137c2578421085a))) (q (q (w 0x7b453883190c0a 0xff46b8802b03ee 0x4c00a80a50296 0x2afc0a2806900d6) (w 0x1d4a082c0ab0b16 0x19e41b284e1096e 0x193433488770772 0xe143a883230c8a)) (q (w 0x14d4503891d129a 0x2afc0a28ab709be 0x1d5401880ab0b16 0x22044d6419d8e8e) (w 0xac03680d1112a 0x51429a8187129a 0x162c1fe8abf0156 0x6745388d1508be)))) (q (q (q (w 0x2b1405c8071066a 0x13c2c580a5157e 0xf2c0a580cb020a 0x149410b882d0cca) (w 0x1d442768189030e 0x225448f82830542 0x2ac55f8c7b014a 0x32c3a38ac50172)) (q (w 0x8fc2c583fd0eaa 0x624191895a8057 0x1c667e827d0ea2 0x4162de8b7d1a15) (w 0x338c231866d0de5 0x22e43a88d5d0a4a 0x1b242bd83f109c2 0x1d543a2873d0e9a))) (q (q (w 0x247c3a8419d9102 0x1c414280a519c6 0x21dc424819d043e 0x18a44d4892112da) (w 0x16444086410c9a 0x32c05c87470056 0xae3aa858b158a 0x2d0c21a8b5f0d15)) (q (w 0x313428c875309c2 0x118c23085230ea2 0x1d342e385af19c6 0x1c631488490e8a) (w 0x1bc4329865515f5 0xfb45d584630b4a 0x16442ce859b0b12 0x19dc137818900e2))))))) (q (q (q (q (q (q (w 0x24843238abd1092 0x1d3432085c30c52 0x87c04e87450e7a 0x25b432086b10d0e) (w 0x1c62e18abd0c9a 0x1d04015c02b09b1 0x1c6090875500e2 0x484038802b143d)) (q (w 0x162410f84c08057 0x1362038c42b0842 0x1d1c1ab87430bb2 0x2e0c36b8a4c833b) (w 0x1d4c0ce8385140e 0x51402c88810dde 0x2ac03383e50942 0x32c3a083a10e9e))) (q (q (w 0x149a0cec7470e76 0x54036802f12fe 0xf942678a070962 0x29c2017c74f00ce) (w 0xf9401784df1716 0x32640cd402f8e9e 0x1a400980450782 0x13620cdc39500da)) (q (w 0x1d440cd81ed84b2 0xf9422f8a710dce 0x66e3a7874700ce 0x1c418c839103d9) (w 0xbc0cd84df18fa 0x2ac1f28145143e 0x1d0404e83a10e9e 0xbe3a3873b0196)))) (q (q (q (w 0x67426f8a1f0335 0xe841f280cb005e 0x1d1c39d81450156 0xb242298a2e805f) (w 0x2fac5e0407185f2 0x28bc34b419b936a 0xcee11d88f6833b 0x1a5a1abcc271049)) (q (w 0x5f44fb435d850a 0xe560568bf88723 0xe7e142869d1151 0x4f439d802b005d) (w 0x2ea439d402b828a 0x18f406b85ef02c6 0xac487883108be 0x193c3a18a2f0e36))) (q (q (w 0x2dac3aa87410586 0x1d2c6df8c3d0cfa 0x1d403d83ed0c4e 0x16442068749080e) (w 0xe7e1cf80810b0e 0xac51788a90d2d 0x8fc03c8dbf0eaa 0x168c54887490482)) (q (w 0xe7c2c782390b0a 0x14640df8cb68057 0xd6c0e08534837f 0xbf44888b968383) (w 0xd6e32385f9157a 0x1d1a1cfcce30ea9 0x225445443a1808a 0x722208c2851516))))) (q (q (q (q (w 0x9bc39d80991442 0x1d044548041118e 0x84c04281990e02 0x1b1c0c4873f041a) (w 0x70c3a2874d1282 0x171c20c85ba8393 0xbdc1b186530b36 0x14b426a86e50c7a)) (q (w 0x108626a86bd0ae2 0x166c2ce834519d5 0x10842b685db0df2 0x1cf43a681c90706) (w 0x23a426a86bd0e8a 0x150453480250c52 0x29ec2ab864d0d6a 0x13b426a86bd0822))) (q (q (w 0xac27085370aae 0x1c041e683a08393 0x84c2b386550e7e 0x1cf43a685710ade) (w 0x28ca1a2c5250e8a 0x16741a286390b6e 0x1b9c671841b0682 0x1af431e87450e7a)) (q (w 0x62420884d50da6 0x18a44f186790a1e 0x1d4c27587510a4a 0xae01584e10392) (w 0x72634b89a70339 0x28ba015c02b0ea9 0x7221a2c2c90586 0x2cc142845700fe)))) (q (q (q (w 0x27ea0e4cd4915aa 0x1a5c16483451b32 0x35240e488a9033a 0xd6c495873a8393) (w 0x22a43a085c3033a 0x7243a484650e36 0x18e42de434588be 0x1cf43a18a2f16fa)) (q (w 0xe0e01588810e8a 0x6c414280711ae1 0x1e5c1c18aa312d6 0x29426a863d0dca) (w 0x118c3aa834507fa 0x1d24232871b08c2 0x22f2038c45f0392 0x2bdc2d741c987aa))) (q (q (w 0x89420c88a70e82 0x1ab42de821f044e 0xfb44408a2f0d92 0x1d1439e80a708ae) (w 0x135437286d308be 0x1d5c3a186290d9a 0x18d21a2c7550056 0x8942ad839f0ca2)) (q (w 0x272c2de8177052a 0x2204517838316fa 0xd143a4846308c2 0x1b4c37286cd0eaa) (w 0x1d3426a86290c7a 0x1d5c3a187450e7a 0x94c1c141778056 0x13542e1863d0dca)))))) (q (q (q (q (q (w 0xac44087570e86 0x2ec2348755145e 0x5dc545871b08ce 0x178c2c540bb80e2) (w 0x1c438d84650172 0x35c0f5888c82ef 0x1fc03a82c70586 0x16bc3a885230a32)) (q (w 0x1cec56288a919c6 0x1a8410f84e11256 0x29c22b83ed0d92 0x1c40a2845f0e9e) (w 0x135436987551102 0xac3ab86290d9a 0x35a05dc0bb02ee 0x1fc03a88f7132e))) (q (q (w 0x20c04488f682ef 0x15a42de408982ee 0x16ac6c8417785ee 0x15ca129c2950532) (w 0x18e432980c30712 0x5dc16d82f306c6 0x118412985af0a5e 0x1b9405d874908c6)) (q (w 0x135431e86bd0da6 0x1cf43a688810eaa 0x1c401587570e8a 0xac247875680e3) (w 0x22044b740bb80e2 0x2a2c45480a517f2 0x1c401580bb050a 0x91431a402b8e7e)))) (q (q (q (w 0x2ee146868680e3 0x256a1a2cd810a9d 0x10f40c586f9087e 0x170c55e8525051e) (w 0x1eb43d282b4851f 0x83c122817104d2 0x1a5c36d8631074e 0x2ac2107c2d10cfe)) (q (w 0x84c38a438381be 0x166427286a0873f 0xd942e88a610d32 0x57c65843a186ce) (w 0x5960b285608823 0x1c2220dc1631975 0x198c51e43a98752 0x5d46658784885b))) (q (q (w 0x2441c1443f82e2 0xa3441889d88707 0x236c28c87b70312 0x1a7c2918cc10f42) (w 0x14dc27888130f12 0x1faa229c5c30c8e 0x176c6b1859b079a 0x15b432a87a10e32)) (q (w 0x1f6c3c4820b0426 0x119e1e585571026 0x2abc35b88b90f6d 0x14dc27887a108ce) (w 0x1e5c32686b512da 0x20842e1864700b2 0x128c1f78a5c88d3 0x122c35a885c893f))))) (q (q (q (q (w 0x59c0fd44b78c9a 0x149e03c8cf483f7 0x14ce3d080791701 0x1edc2ccc28b0d2d) (w 0x169605180af0e72 0x20842ab8d8b139d 0x1ad426a86e50592 0x273c41045ab8c9a)) (q (w 0x16ac402849b0942 0x1b942d28773025e 0x16432284d50bba 0x1ec299881f0122) (w 0x196c16485270386 0x1dc46e452780ee 0x1696105867e8a67 0x13322d5c28d04dd))) (q (q (w 0x33842348bcd0062 0x201400882ad0ee6 0x1dc299864d11ce 0x1f2c04880590fd6) (w 0x31822dbc81f0a4e 0x82c2b88c870a5e 0x29a40e181c5040a 0x1e241e2835f0a86)) (q (w 0x193435a896d1026 0x13543728557119e 0x122c3b945bb8f42 0x17663d08031008e) (w 0x7642a081db18c1 0x14bc29282050386 0xf2c4f086ab0416 0x233c2db85d90b76)))) (q (q (q (w 0x204c3c4881f0aae 0x25b404880590f42 0x1354372864d0d6a 0x9ba0ecc5270f96) (w 0x1ce43db85b78522 0x443b980a3015e 0x81c0c48abb100a 0x17642d287a10122)) (q (w 0x170c55e809100b2 0x7660ec85270f96 0x149c3e580590cfd 0x16ae04885aa8b4b) (w 0x1edc05284c70e71 0x82c10381890b56 0x135431e80590b4a 0x149c3e585c3157a))) (q (q (w 0x184430444c78f42 0x166c0c88c7707f6 0xc941378a5f0892 0x11946bf8a09063a) (w 0x221c1da87b70522 0x337405787390ff2 0x10405180b10e32 0x131c018848b0ee6)) (q (w 0x2acc55e81d90fd6 0x170c47385e90da6 0x1e2432684d50c8a 0x24402c87a11026) (w 0xa3466287b683b3 0xb443d08697050a 0x11944d144c78f96 0x16ae4618a508b4b)))))))) (q (q (q (q (q (q (w 0x274a2ddc255123d 0x93434b45d986be 0x178632a83631396 0x1643d081ef1b41) (w 0xa3434b41ef851a 0x17a60cc8aa28bc7 0xa6c3db83950e71 0xe5614287a1051a)) (q (w 0x254a308c3dd1749 0x1b5231ac059072a 0x82c31a465b8592 0xe5434b46358ff2) (w 0x1fe402c875705c2 0x198e02c84c6872b 0x3ec64989e711a5 0x11a4229466588e2))) (q (q (w 0x11a64108059103e 0x74c6668bd913d9 0x205431a87a108d2 0xe5602c84c7072a) (w 0x1edc14680590d2d 0x7c468844698592 0x66467c8bf8898f 0x212c0e9852708d2)) (q (w 0x198c66687a10cc6 0x18f451244698f42 0x1643db863589aa 0x198c1ae8cc48cc7) (w 0x198e3d0805905a2 0xe9c34b82ab0981 0xa344e686b68cdb 0x1643db808d013a)))) (q (q (q (w 0x2af42fc8121072a 0x33b4117408d8b86 0x149c046819911b6 0x13c43d086630f96) (w 0x56c4ab422f88d2 0x1a5c04b87391256 0x6242e18abd04de 0x1dcc146839500b2)) (q (w 0x11c6214663845e 0x10cc3d08663040e 0x1dcc23484f1072a 0x22cc4b04663845e) (w 0x1dcc33187b70332 0xe5421987a1045e 0x1eda117c46909e2 0x254c142828d1972))) (q (q (w 0xe56117820b00b2 0xa342938bf90f6d 0x1b544a98957050a 0x1643d0839502be) (w 0x17f21cac22f0416 0x2084293c4d50d7a 0x148c117820b103e 0x1e8423484f111b6)) (q (w 0x2361ca8773011a 0x8be02c84531041 0x1adc671859d08cd 0x1b4c35a8453051a) (w 0x16441084d50c9a 0xe5640f808d1036 0xe5426a863d03dd 0x8be233822e83df))))) (q (q (q (q (w 0x9fc307821f1a72 0x2df410682850b9a 0x1e24168867f1062 0x1ad42e185df1026) (w 0x1643cb81d90c9a 0x1edc41084d50c7a 0x8bc55741d983de 0x7643e5884b103e)) (q (w 0x13bc02c87a10f2e 0x1ad426a86bd0c7a 0x16604688210c9a 0xb02046c5a70d2d) (w 0x6641018cfd098e 0x7be216888683b3 0x70c24e88430589 0x155c534854106be))) (q (q (w 0xe562c986a4845f 0x1644348b210c99 0x113c3998525072a 0xdcc5d288ff0636) (w 0x11b439889f908be 0x7f43cc442d8e52 0x1cdc394845f0dce 0x1a5433c41fd8e66)) (q (w 0x1ca4483864d10ee 0x9ca229c46d0e62 0x70c0c4833f1206 0xc2c13a850f0cf2) (w 0x16541af86bd10ee 0x1a9422984d50c9a 0x16427187370a4a 0x10cc397873303fa)))) (q (q (q (w 0x1cc44fc838108be 0x138453441fd8e6a 0x193435a8737176e 0x23fc1af83330e6a) (w 0x1ca4236890703fa 0x10b439b41fd8e62 0x1cc4394890703fa 0xe5402c41fd88da)) (q (w 0x22842288d4684e7 0x87c57a8588867f 0x1c9407582d10566 0x1e6465c871d067e) (w 0x1b9c2ef8591050a 0x1cb426d85c30d4a 0x11c422f82731b1e 0x1ccc0fe83a50e62))) (q (q (w 0x180c08442738e6e 0x79c45385cd07e6 0xd8c32941098b26 0x92c08480c30946) (w 0x1b3439787270e3e 0x42629681ab0c52 0x1574453865100e1 0x4242df85bd0946)) (q (w 0x164c39787270e3e 0x18a436684d50dca 0x2eda038c52d0356 0xfb4227857909c2) (w 0x16b4038872d15d6 0x135431486d30d9a 0x117c02c8593091e 0x14dc39889f90702)))))) (q (q (q (q (w 0x42639b82730a0a 0x42431b844f1695 0x9cc23684710e62 0x79e20489148213) (w 0x193418d88e718c5 0x1ab2125c3d51112 0x1ad427b427385ae 0x29aa125c64d0496)) (q (w 0x13845db831b147e 0xd9447386b5086a 0xcfe39b80290c9a 0x1b941f6853100b1) (w 0xb8424a84c50186 0x1bfa1cac557094e 0xe5438d833f0496 0x11b439889f908e2))) (q (q (w 0x1cdc26d84d703fa 0x1992125c1090e6a 0x272a19fcc930812 0x2ed402c83958b26) (w 0x27e419f872505a2 0x1cd439b84cf0e62 0xcfe125872d0212 0x21a427089c90a7d)) (q (w 0x164445840906be 0xcfc01582e1072a 0x1cdc2ab824b0e5a 0x42439a846d099e) (w 0x194c32a8c868497 0xf4435e824d0b36 0x1a7c26a86f90d4a 0x1cbc393871f0aae)))) (q (q (q (w 0x1cc44fc838108be 0x149408481fd0e6a 0x42639b824b0e66 0x318a0fec21f19f9) (w 0x7bc394424b93ba 0x32742928031008e 0x1bfc10985e90e66 0x2d422d88c10636)) (q (w 0x7be39b81090e46 0x155c36383d70841 0x62c270884b0e6a 0xc6c37f85110cf2) (w 0x1c9c38f845b1182 0xa346f381090e5e 0x7be39b852503de 0x3f436189b50e69))) (q (q (w 0x1ccc6b287290102 0x230437f821303de 0x1cdc08480b108ae 0x24fc33541ef8e42) (w 0xf5438d8c010c7a 0x4f437f872902be 0x42426c8165126e 0x2c40f787250e6e)) (w 0xf7c7370426 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425616602537183590800769030),(1,102816619552880),(8,409860003831472150),(12,515043509127709532471063355532),(21,1277980),(23,47758325767883441664434204),(27,1094496220117393614),(31,23576488605834182997917702),(33,601708682971479263127449272524),(36,133603213631566),(40,1040432130981044275),(42,3911169165216524091398),(44,1982578),(50,6899870500373311791134),(51,1026934526373470353),(56,25257664676824310814262490553433661464),(66,11409670193),(68,534846620821112814623561818262),(70,64328477147168),(80,14462634693044667080710),(85,86871888756769),(92,1753174),(93,1396163716932059167),(95,85772108693537),(96,7248511035),(97,7718404188),(99,981886980864598043),(100,129205167079578),(101,7637776292119451017247),(108,1094503917570736158),(119,222849156487367541195838406662),(121,103366643671197),(130,4237653425572140359052240011557061617561010210),(132,119311441264664),(134,12415533088),(135,121509457936414),(138,6936818032816577216652),(141,990895282853224588),(142,1058466322915647630),(147,1914089222441812010),(149,1040434330542137503),(151,1288047087694594070),(152,1288047087694594062),(153,1288047087694561294),(154,1288046537603203086),(155,73450656103665879947215002),(156,118209782366374),(157,931000430673260010152024014902),(163,1288072926217846801),(164,1058456975590146147),(166,70730646931632084994351118),(173,10671595673),(174,133605428519071),(176,4026990640),(178,96217939001489),(182,6899793938080134864926),(187,114859759302076631938990136),(188,14905419600110310195234),(199,1765440743427858438),(200,1324114368224616454),(203,819741997626818590),(205,8670811983992618975386),(206,102265050824736),(207,517964538440843293),(210,4243165501108223623194),(212,517946396431958042),(214,4381532849058733664334105751527568),(215,96218677321870),(221,128104850071694),(223,127008761127078),(224,1908873),(228,508955691462164497),(229,1819512526527094794),(232,3652689537967054733318),(235,1094477526070411414),(236,69823841746828046554751146),(239,30225396254380090508771338),(240,1414190210337841178),(241,1441184320109928477),(243,777500098112323837168122822715),(244,1026919682966642856),(246,13893189777),(247,7932816108708455186449),(249,13892722831),(250,129206173704365),(253,4462667441651053929332178511077516),(254,1040432681274695731),(263,55010072661427373574668305),(266,277328793864097631546246447120),(272,117570471193471488694116358),(273,1031424380426772503),(276,1378133375436881971),(277,1378164161762459699),(278,1378164162030895155),(279,940943845724080294948726726754),(280,118209849516213),(286,579424855274829801477872648337),(293,481935193277063238),(295,3221479453),(296,50583642456090),(297,517290344560671889293384632693874143731746),(300,113813010899089),(304,2176940998273362272278),(305,343),(307,8634058098081557733406),(309,711647909988532254),(313,63228093095965),(314,58830449360938),(315,62129588371516),(316,8523413685532976595112),(327,13208377720164619575337),(334,1094477526137757862),(338,73450877604221746274427030),(342,4169446096402129739835),(346,145657469730896578290034604044681839108122),(347,4243016880121228558358),(349,1504317179809021966),(351,571983612963129055019895357466),(361,277331515939561726010775109666),(364,481935743771074586),(366,87971601760271),(372,517972787932479526),(373,846853145309220564802562342919),(383,12215115830),(388,1540279456911474758),(389,59485062437019639940397353020015870024),(395,1040456873080971421),(399,128653464543262),(403,35365249678820507950317602),(404,62129588420650),(405,827042477460455760500823244872),(411,1558296054712582170),(413,842273747713097882),(418,129207784415402),(422,963872585039945786),(424,8670996655769617293516),(426,114910240563337),(427,134156727812311),(428,55616786528941771532173456),(429,15975272211790069760031),(430,12415631392),(433,1842027227269890082),(436,4243233072146943696927),(437,460562359671187540424050270239),(438,963870386016690230),(439,827043686533867342118183862342),(449,87413389221911),(450,981871590655082529),(453,8006805749185011523600),(455,113813212414094),(456,12148154512),(457,15975272211790069809183),(458,63229502775356),(460,8744783628215493673102),(461,66498631741153310279942292),(462,1558296054712647706),(463,1053921485226065969),(464,156546838469044241108743050036491812356102),(467,17594266632214),(468,111228038241921779687350330),(469,126039482614136231619428378),(472,1504246261309063238),(473,96218407903247),(474,1504246261309063182),(475,1504246261309030414),(476,1504245711217672206),(477,856725237389422652494229135419),(478,14020579458185006104635),(484,55617339480852335115362330),(486,123314603015258981840576578),(492,118208238706841),(493,1035948325181448397),(497,1026937277300465809),(507,916177787583101432530488442964),(508,1522279351986061395),(509,1522279352254496851),(510,12282405017),(520,12282224797),(525,100615985512601),(527,963870386419859479),(529,133605831123122),(530,517963990430081053),(531,69823878784448976383066262),(538,13355951674954057736271),(541,8966158060200966676649),(542,1396172513025007638),(543,1630431714076123171),(544,1558296054712647754),(545,1540279456911376406),(547,1540278906820018198),(548,1540279456911474710),(549,1558295504352788506),(550,2213825479221526577166),(565,13577312604388730839117),(567,1094492921246458006),(574,270246216292581401),(575,7969961801733878521992),(577,15638077608),(579,14698537165),(581,17594266599438),(582,3357573164031870754841),(583,7718240312),(584,10551803340134145040406),(588,981863889644036125),(591,481935193746874447),(602,1026941125859541149),(603,515045622238861879591110434838),(606,65289410557456870878118033),(607,108207347321666798088405022),(608,30790016974870),(609,1094503914618085530),(612,133596770164765),(613,108207347285611608764243998),(614,12322906976431257542670),(617,47832447205401),(618,413),(620,174),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(649,13208332681419566997542),(655,8043613682685285965914),(659,62129588469808),(661,927825092095434830),(665,128657558978711),(666,15638003880),(668,103366643851418),(674,8412706203892477853849),(675,111611974123661),(681,100065759166496),(687,117570471175457090184601610),(688,788217906391629969),(689,15906717868),(690,15906472108),(691,11141234737),(693,96768768688167),(702,10884029392041627942946),(704,923324245609709713),(709,86871888822305),(716,32989040082969),(720,16443654324),(721,16443408564),(722,1540278906014588953),(725,427413596501821669292185780421404146368552),(731,1396146123604959254),(732,48384350765126),(733,8523229028602338467990),(737,432),(738,1751936541212622854),(739,7785349176),(740,1769950939722104838),(741,188030850195478),(742,14315123789751604543522),(743,282280554242613596177798856738),(744,1823994135250550790),(745,1842008533760032774),(746,15089887040847405711394),(747,828762947891413043),(748,14765744203),(749,63779258597480),(750,3514655),(751,3547451),(752,1012669108237898796818969673760),(753,4026982432),(754,60149858988980046828762205620434993192),(755,517946946456313882),(757,13577857567431432994846),(758,3288653839),(759,3383583),(761,2547999),(762,23879015370781403396653070),(763,32040223802813787805122570),(764,3547423),(765,14499591230488700059682),(767,14794739135668052885538),(768,85771570913305),(769,3187043),(770,12617998506),(771,3186983),(774,3514715),(776,129206509478086),(777,108211921663782136048042022),(778,103367400792108542871592982),(779,108203104115611853010952271),(780,127008090284239),(781,3186995),(784,1441182670305615901),(785,3285347),(786,3383607),(787,16309305563),(788,420),(790,287236849089221411937397956634),(791,1022430378534166695),(792,32989308665882),(793,1058448728514699406),(794,3959873568),(796,279807395206457740615961870370),(797,16443482301),(800,416),(802,428),(803,3547457),(804,3285353),(805,120410952908893),(806,424),(807,522465391034163225),(808,14942313105852063088706),(809,15052993570294320398402),(810,15089945614031377539106),(811,10551929453568162258970),(813,12683968544),(814,238048227295280),(815,396364600662482975),(819,1504253408134668358),(820,3514703),(822,2176968032515577339926),(823,14942313108601580388418),(825,229255959773244),(827,3449175),(828,1612350795918622790),(830,1094498966547349654),(831,3959816224),(832,3416411),(833,116009215451293),(834,3959832618),(835,11437373169657520209951),(836,833266547921461360),(837,247616118703174372530829410332),(839,120960977158295),(840,3948067152569081397327),(841,127008090284233),(843,4026990624),(846,14161477815),(847,62129588469840),(848,63779392733266),(849,133605160050847),(850,63779258556504),(851,7785513052),(853,1657386792460812368),(854,7718273084),(855,52174511276858908223245567086349860904),(856,3416427),(857,8965919311140156309530),(858,3481963),(859,3691380768),(860,1666456668710273139),(861,134706080940236),(863,133605428519099),(864,83572548304929),(866,73752592536779443454320793),(867,62129588273200),(868,203417369329714),(869,1053944579131490446),(870,3449203),(872,113652604369893079082917949),(874,4026925088),(876,517972787932512298),(877,32989308600346),(880,133056342720568),(881,1441184320109936669),(883,62129319903288),(884,7453326878972119457846),(885,133048423874616),(886,7505070978810781734718419558088734),(888,1657386792259280973),(890,846820508149126327687409426454),(891,87971601817753),(892,6980042808),(893,118210788794518),(894,846824135369716858559388114966),(898,409845160357371918),(902,8043618172539943247899),(917,48384350666774),(941,1540347076876484630),(954,129758144512187),(958,11812520078),(966,1035948325248549047),(968,123615100291544634567647238),(970,10551893412126692392977),(971,21475270688),(972,12215058489),(973,87421711761558),(974,87421443293329),(975,12550856816),(980,118208238706830),(990,15503655095),(1006,70730646931632093517963423),(1014,7261682063566961941832633420562511),(1015,1666464917665529957),(1016,133605831172279),(1017,15503646777),(1018,1441278886632980512),(1041,1094495120471548102),(1043,599232802376341099175820443793),(1044,196819561537571),(1045,91812912316438),(1047,1094493471136932041),(1048,175925820325920),(1049,3383655),(1050,2629919),(1051,381),(1052,118761685926041),(1053,118761685950647),(1054,10551947470165694996502),(1055,101167352111273),(1056,846816880043695580120248672326),(1058,10551803340134145040398),(1059,4462667441652123926058495919726737),(1060,3449209),(1061,129207784399023),(1062,287),(1063,17044175241230),(1064,1094503917638443206),(1065,120960977658043),(1066,68916704736807853516595336),(1067,1693417239149863000),(1068,8486484160886587252763),(1069,8117288054694379421836),(1071,1441237650182111264),(1072,547232368480420023590592848008),(1073,2332724718724998253256490438705158),(1074,34155844167298768662126626),(1075,133603280773274),(1076,133605831114962),(1077,1062978719843836079),(1078,409860003831472142),(1079,70730683775565250262589585),(1080,33853022344527157685223464),(1081,113811198836895),(1082,98416962281626),(1083,3481959),(1084,100616455323807),(1085,1058470169796796570),(1086,7969714102104837243016),(1087,175925887426608),(1089,1058466873409683663),(1090,3959767066),(1091,12322933991431280402446),(1093,1094495670428688586),(1094,8412557572458243481754),(1095,8523422700980246069390),(1096,8412692695292820635790),(1097,1058448728581857422),(1098,133603012305049),(1101,1035945575932575886),(1102,129758144512043),(1103,1058448728514674830),(1105,1094478076094898346),(1106,85769423659067),(1108,100066027577372),(1109,819742003264143393),(1110,1630414673122517090),(1111,101167352135703),(1112,108205613165563492789141574),(1113,932341891634348191),(1114,102815008792726),(1115,10551947470165694996494),(1116,127008761110703),(1117,100066161795102),(1119,113812742217870),(1120,96217938968721),(1121,34458075451054643992690728),(1122,1445719259778662482),(1123,170427993702438),(1124,1053945129088696474),(1125,175925820325936),(1126,16443408569),(1127,208914457518133),(1128,10551893412126692425745),(1130,1053962173465280654),(1131,2629947),(1132,247613398288011824690650169360),(1133,1044962122311065775),(1135,127005875363939),(1136,932341340871843994),(1137,1094503917571096746),(1138,34456821090472030252384262),(1139,3481935),(1140,3449143),(1141,6973711533059362496566),(1142,517963988148158493),(1143,1053962723153895575),(1144,8671005645374336917646),(1145,3416379),(1146,176475307655206),(1147,842272098311438490),(1148,190772985692220),(1149,8486524693838090854554),(1150,1026942225773895887),(1152,896375582583990803756034416682),(1154,129207784546474),(1155,125358554357967),(1156,1693416687648833561),(1157,517964540790104090),(1158,12765664862997775466522),(1161,102815008759950),(1163,7674696810111240904840),(1164,13892837519),(1165,26296202859679909463449626),(1167,1040432131183337622),(1168,3416445),(1169,963869287847886934),(1170,14315123807345938333762),(1171,103366643802285),(1172,87971601793177),(1173,12550660249),(1174,981871589849776161),(1175,16309330098),(1176,120411020517526),(1177,604181238061297173290005241992),(1178,1062978718233223343),(1179,932341340804694166),(1180,118210050654367),(1181,1094504467595583658),(1182,120410952958111),(1185,111833681743350910123655184),(1186,113810125045910),(1187,8412701705241391390923),(1188,127558852821175),(1190,1044962120432017583),(1191,1040432130981970062),(1192,8486484121853924925523),(1193,3758489632),(1194,1035930179346415677),(1196,8043618185727237677083),(1197,1612350795918393382),(1198,8633787858466026315806),(1199,6937183316949163745128716521685014),(1200,8523413693231168676015),(1201,126456052400270),(1202,14430150809),(1203,8486340030308973068315),(1204,2213861508018545573910),(1206,3481969),(1208,12684992654),(1209,11812519951),(1210,371),(1211,11437787517865735675935),(1212,1825612478804273427332050008104975),(1213,34156176267245487659655202),(1214,3039553),(1215,12416630957),(1216,1053962723422486682),(1217,1540278906819698713),(1218,103366643867802),(1219,1657386792527716369),(1220,522468138336845856),(1221,522468138068213789),(1222,101167351095319),(1223,62126098219025),(1224,126039482614135679782985754),(1225,3039543),(1226,87971601817623),(1227,102816753819802),(1228,1058442131310518414),(1229,1288077324264357913),(1230,391843406298734618),(1231,63779392602162),(1232,247613398103517356855681695750),(1234,1441281085924638752),(1236,3416435),(1237,1058466323049865370),(1239,116009215451290),(1240,111833681806401304906842142),(1241,1693415589211209784),(1242,1058448728716075162),(1243,13651108582383788974135),(1244,120410953302203),(1245,86871888494625),(1246,120960977617083),(1247,842269349196734606),(1248,66497783078335928956305556),(1249,11585073225236054728730),(1250,788222854663643278),(1251,6641602578040591171614),(1253,63779258589244),(1255,1711429987989159996),(1256,129207382008015),(1257,14765744330),(1258,69823878784447326914224270),(1259,282280554353321082217820389410),(1260,2312474499490454489182211777249312),(1261,1035946125889749142),(1263,118210788810902),(1264,1657386792460615728),(1265,3449191),(1266,8412692696942356586638),(1268,1026942225773961431),(1269,486447589735653418),(1270,1026924631440031901),(1271,708167596824432720079648669710),(1272,104576031409769848825667615),(1273,7018312956572696246439134701535258),(1274,7018293144695921571928420030791706),(1276,125358889951436),(1277,118761685475478),(1278,1058448728514576535),(1279,12416557208),(1280,32438814482449),(1281,102264782405689),(1282,8707921672962785788108),(1283,125359158419656),(1284,1693417237404647449),(1285,463919145969901590),(1286,927828394858102817),(1287,8043708259925788049435),(1288,133605831139515),(1289,34456821090474779031453702),(1290,102266795671609),(1291,247615514129584102423453556770),(1292,1035928531555958934),(1293,12214730809),(1294,113647513257681569198833694),(1297,960756330244685100811729256480),(1298,175925820317728),(1299,265742616665210905),(1300,86871082672158),(1301,62126433763345),(1302,7933045805483725889684),(1303,12483526717),(1304,12618036865563303231567),(1306,1040432681274695833),(1307,584378731273512074013100851360),(1308,1035941171509780551),(1309,12322888959833724805134),(1312,30225285546889652440727562),(1313,824254950418817166),(1314,87971601793169),(1315,1094495120471548054),(1316,32040223802816536584192010),(1317,1094498968963555482),(1319,56826413126651923451830359),(1320,6368939089060312379133258705018920),(1321,133605830910135),(1322,133056142303399),(1323,86871619608606),(1324,968374537144442910),(1325,968374535332282392),(1326,481935743771099215),(1328,247615514018881117783834509318),(1329,711652309981650974),(1330,175925618802717),(1331,986391685037965471),(1332,1630365194696540234),(1333,62871485144761566481203340),(1334,122407096840658888262115334),(1335,2028466291749516060052333485178886),(1336,125358889861273),(1337,7708107965168621571774659590324258),(1338,134702725243050),(1339,269901155141203033518137425948),(1340,1040449725517127830),(1342,1099011914909311159),(1343,1526756559844098054),(1344,932345739924988058),(1345,134156727762995),(1346,463918595676774422),(1347,133603280773277),(1348,15369650290),(1350,1094501715326394523),(1351,133606435250331),(1353,8634112154473641828406),(1354,1932087675817869326),(1355,133605160050871),(1356,47834259308566),(1357,17594266632206),(1358,125359158263965),(1359,16617195862012337906097615701350277143),(1360,118761685926067),(1361,102816619479190),(1362,86871083188257),(1363,118210050842790),(1364,990905730965176473),(1365,12765556771658043711519),(1366,113647513257681019443019806),(1368,87421510402081),(1369,3514711),(1370,86446239720618525666967639),(1372,3357573164581626568726),(1373,129207314800791),(1374,3547447),(1375,125904685858849),(1376,968388829454237729),(1377,990910679237206161),(1379,87421510426774),(1382,8486488679886492393677),(1385,8486466158589753508040),(1386,118209849516210),(1389,102816485294234),(1390,100065222270992),(1391,114861530175994157374840880),(1392,4243215057748501389391),(1393,16376553698),(1394,127008962691278),(1397,129207314825421),(1398,2028456387322359838346025126608906),(1399,208923651702844),(1400,10469900349),(1401,981870488190181403),(1404,93702598165047054264844328),(1406,8412701699742960402574),(1407,12618090910408166268998),(1409,12765628834200219279389),(1412,819754099772031030),(1413,1094478076094898330),(1414,120960976511003),(1416,127000640020519),(1417,1094503917571113162),(1420,133603012305055),(1421,100615380738099),(1423,203417369460818),(1430,8670987648019868516461),(1431,1558295504352436253),(1432,103366643630131),(1435,113652309221987349571502152),(1436,972895731106177177),(1440,13873608931871713525801),(1442,14497276102),(1445,8966176092744169717970),(1446,1094504467595583690),(1447,972895730301067417),(1449,990912325283471514),(1450,1040455770481934478),(1451,120960977617053),(1452,114363101438023),(1454,118207567044679),(1455,1630361895557636173),(1456,1094495670428696791),(1458,1711431087903563868),(1460,127008761258150),(1461,16443408573),(1463,8043744286519219970071),(1464,133603213525146),(1467,15772377293),(1468,932346290217803935),(1469,932332544577454225),(1470,175929444229161),(1473,129207784661199),(1475,8486479672687237652682),(1477,120960977592525),(1480,118761685901513),(1481,1040445877025063113),(1482,208914927550524),(1483,10551929453568162258958),(1487,7969714103204617330824),(1488,133605361270971),(1492,86441553801713007995387935),(1493,12617969311018801094687),(1498,133605428519069),(1499,127008761389254),(1500,127008023109787),(1501,12618090910408166268950),(1503,8117414171977224265882),(1504,1058449279075868826),(1506,517962339686219808),(1507,124807925784691),(1508,1044962122311000233),(1509,12214255646),(1510,87421711761550),(1511,66498483964537087903039633),(1513,8670987648019868377263),(1514,2028404384168011874736454016098319),(1516,1040428282691272873),(1517,66498447071048940483936400),(1520,16443408553),(1522,128656685768782),(1524,8966144560948835467414),(1527,846779544954421390),(1528,113261912113209),(1531,1094498968963571890),(1532,1040432681274695830),(1533,819754099772031033),(1534,16443449524),(1535,1040455772025569454),(1539,1053941280395296874),(1542,111829918476942290041921591),(1544,11437499272096421175334),(1545,125908511481958),(1548,206715904393272),(1550,120410684514446),(1552,111829881506892948957519927),(1553,12349530278),(1555,16376553623),(1559,126458401571015),(1560,837756402579406875),(1561,986391134678106271),(1562,120407261962393),(1564,810742502202261534),(1569,1040455773099507878),(1570,114910240571529),(1572,14698143897),(1573,1094503917571063974),(1577,101716571013289),(1578,127008760971335),(1579,842269349196808334),(1580,87421443293326),(1581,100615985504398),(1583,526977238139502632),(1586,118208238706845),(1587,1094501167718318230),(1589,6899906538516784529551),(1593,133050571595792),(1595,2028466291749516073564784185065478),(1596,1058470170803527855),(1597,133605830852786),(1598,121510666248348),(1602,125358554357905),(1603,1657386792527913008),(1608,12765628834750780792858),(1609,990912328639144093),(1610,1058472916629209118),(1611,1035946675981107400),(1613,71032915316044996990574763),(1615,70730646931632093518160014),(1618,1058466322848276625),(1619,13208386729564038815782),(1620,8670996655768945770638),(1622,224308023345251),(1623,119860794867915),(1624,100616052662429),(1625,133602945056927),(1626,4219253764885110406635521900691482),(1627,127008760987814),(1630,100616052662414),(1633,1053968764226060393),(1638,129205234262191),(1639,968375087236792473),(1642,1026942225639727261),(1644,1089970077414260853),(1645,124806650757288),(1647,16241303664),(1649,1693417239149862968),(1650,1099011914909573335),(1651,990912328102273181),(1661,129207784317098),(1662,1040432681274720431),(1666,8486430102296889712670),(1668,1040418382992457758),(1669,62476068841212464937440357968072998946),(1670,13873005512194010202168),(1671,11437499272096421175318),(1673,409871001766641678),(1675,927840490828922958),(1678,8486484121854260568154),(1679,13872987473606244515896),(1680,963853886832238615),(1681,544755279439118145865691332752),(1686,1035926881885814886),(1688,11437373169657520111647),(1689,16443449529),(1690,1441184869798633497),(1691,98967590600816),(1694,12550840477),(1698,1035914785915191329),(1700,14497276083),(1703,981883686357368922),(1704,810742502202146832),(1711,127008761372879),(1713,896331460222980056011221336171),(1714,1040450275608486038),(1723,120408805474463),(1724,13873041532197352112184),(1729,1053959970750283865),(1731,1035945572240769113),(1736,284383374390356128959444418741978210379772631227629602),(1737,1414162721943052317),(1739,118210050850999),(1740,12617998487),(1741,133605092688055),(1746,116010759012502),(1748,1099011914171326642),(1749,118210050842681),(1750,56825306493165181198278796),(1753,8671005662968670707854),(1755,203417369329699),(1756,11585037196439035527179),(1757,1094496219580260511),(1758,282280554095039643588458012712),(1759,16309305499),(1760,109412029908202684592807978),(1761,8966144560948835704986),(1762,118211594076249),(1763,87421711728782),(1782,134704738787513),(1783,8966144558749409992854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc37f88c10e41 0x42405889fb0162 0x84c0a8867e83df 0x1e6410f8ad4849b) (w 0x1b5434b8a51050a 0x2df4168872f0f2e 0x16bc17a8574867f 0x5dc038868a87af)) (q (w 0x104c1eb85250a5a 0x52c26f83cb190a 0x16f42ad833f028a 0x1b4c37288f30942) (w 0x1ab44b686ff0c7a 0x193412684d50c82 0x16416883950b26 0x424398872f0e4e))) (q (q (w 0x1c940f7871d0e6e 0x6242c1827c80e3 0x149418d850f08aa 0x153c27487330cf2) (w 0x17540e1869b1276 0x15dc397871f0d5e 0x15542ae82850e6a 0x1e64146829515be)) (q (w 0x21dc4b682d105ea 0x16441ab433f8c9a 0x32121f9c5690b5e 0x294426f821f1b52) (w 0x16f446784a10b22 0xcfc46583f30182 0x23cc16880710e5e 0x135436986411242)))) (q (q (q (w 0x1c942e1864716fa 0x54437f8731028a 0x1cdc0f781090e3a 0xffc54186308183) (w 0x137c3968c8501d6 0x273c2c884a103ce 0x23cc49080c11396 0x51403887370c82)) (q (w 0x54437f82d10e62 0x1c940f781090e3a 0x79e10986fe8183 0x3041688a970aa5) (w 0x1c6084872500e2 0x1cd426c81030985 0x4bc2f88921139e 0x291c25980910b16))) (q (q (w 0x7bc38e87370212 0x2a82060c4a100e2 0x1cb412886b307da 0x30625081090182) (w 0x16419fc4a10d59 0xda060c0c107e7 0x1cc42598a9d105e 0x26d447744218212)) (q (w 0x281c19684d91542 0x1cb44118409148e 0x1c74398871b01c6 0x42406f807103de) (w 0x30606083f30842 0x30417084210e35 0x1086271843487e7 0x108439a884b0e41))))) (q (q (q (q (w 0x13bc39486410d62 0x16418b8b910e66 0x12cc54e872d07e6 0x1cc406082e10e36) (w 0x30603887370212 0x1cb4125831b1689 0xf941f38729047a 0x14dc08480c10e62)) (q (w 0x92e54b8058847b 0xb842a983f3872a 0x137c0a2816b0e36 0x4240608737047a) (w 0x116c54b8a54847b 0x212c0e980b30406 0x10b636a820b09b2 0x5ac38d82e10aa6))) (q (q (w 0x1cd40848071028a 0x25ec2ba444f847a 0x191c35e82f70ae6 0x20ec3cc85c309aa) (w 0x104c39b87270e3e 0x80c3178b4488a3 0x82c26c884b03a6 0xf9464283e908a2)) (q (w 0x8f439a844f09be 0x30403881090e62 0x10b6170842c847b 0x16f44b6808d0ae1) (w 0x23617d88370c86 0x154c21683f30e69 0x5140b5871b05c2 0x1c411e83cb09be)))) (q (q (q (w 0x30608480c10e6e 0x1adc3918dab12a5 0x1bfc0a887370426 0x7bc38e80710182) (w 0x306625805880e3 0xf7c1c7802914d5 0x8f65fb80588213 0xe638380390f4d)) (q (w 0xe3e39b80970f69 0x111c1fa84650e59 0x24c03843df8886 0x10b62c7805887e7) (w 0x2e2227c32503a1 0xfcc690445188b6 0x114e32d860487e7 0x1a82233c1510da9))) (q (q (w 0x1ad429f8a5d0b6a 0x50a234c3650c9a 0x2dc402c44718082 0x13166338058892b) (w 0x161c2118b6b10cd 0x254a263c2411b7e 0x1b5227bc8bb1452 0x143e3e488a51376)) (q (w 0x1be2288c14b0055 0x148e1e8857505ea 0xe14264816d0ebd 0x1af4296852282db) (w 0x18e456f452389aa 0x14c617b82950532 0x16e22a9c4731071 0xdd45c383ed1a0a)))))) (q (q (q (q (q (w 0x117c28880d915d6 0x2e455f8a7109ae 0x14c22b9c58b08e6 0x17aa2bac6530caa) (w 0x15d429686f905ea 0x167431e86bd0dca 0x1dbc4e584d50b36 0x117c53883810ae6)) (q (w 0x1d843b4858b157e 0x144417087710eb2 0x14b42b745738056 0x12ac26f85750796) (w 0x1af437289cf0942 0x13542cd859d0c7a 0x1da43b7831f1396 0xb843b887590ec2))) (q (q (w 0x148e23185228b1f 0x2d841f280b90ec6 0x51419e8a0709be 0xf2c2ce83d68b2b) (w 0x12ac25484df0aea 0x1b942ca8a730942 0x1354424863d0d7a 0x1d843b481450c52)) (q (w 0x1db429282e10eb2 0x5142b9858f01b2 0x14443b880ab157e 0xac288816d0056) (w 0x54438940d98156 0x12a6465875e82db 0x1dc440e83691005 0x1c0c0a786fe8ae7)))) (q (q (q (w 0x5640a8871c8b1f 0x330c40e458f8b1e 0x16e62c986a08b2b 0xb4415945d587ea) (w 0xe1c35345e981d6 0x174c330836f0cce 0xec41db801f007a 0x1a9a00fc6450cd2)) (q (w 0x112a1b7c4a50ab6 0x1f121c3c0e906ce 0xed22fec7c90cf2 0xb8c66d460f942e) (w 0x89c1438a508c5f 0x24ec02c4287834e 0x102620480588c6f 0x162119c23300b1))) (q (q (w 0x8e402c4237846e 0x167e2cf80588473 0x1622c3c58700b1 0x162402c45858b0a) (w 0x16362c680588b13 0x162275c4eb00b1 0x15dc27842418482 0x160e2c1805889e3)) (q (w 0x1621ffc3ff00b1 0x101c02c44038806 0x103e2078058880f 0x1682206c40d00b1) (w 0x8fc02c45a18aee 0x13be2bb84ee847f 0x162321ca4b00b1 0x2d2c02c466190d2))))) (q (q (q (q (w 0x199642880588cc7 0x162335cb1900b1 0x2d3402c44238846 0x1a9e41180588d2b) (w 0x162357cae300b1 0x2ed402c46c39742 0x1b7658980588daf 0x31ca377c86700b1)) (q (w 0x31ec02c46f38aee 0x1c6667280588e07 0x336238dc57719bd 0x29f402c47218aee) (w 0x1cf645180588e73 0x16214ec29d00b1 0x291c02c46b38d66 0x1d265f480588e7f))) (q (q (w 0x1623a6cc2700b1 0x238c02c43ab8756 0x19f633e80588ea3 0x16235fc6bf00b1) (w 0x15dc6bc4753912a 0x1b862bb86e08eaf 0x162375c5770dd5 0x15dc37e47739b76)) (q (w 0x1e263f880588dfb 0x1623c9cd9b00b1 0x370c02c47a19bde 0x1f2e6df80588f6f) (w 0x16201bc03700b1 0x222c02c47db950e 0x4de09b80588fd7 0x162021c04300b1)))) (q (q (q (w 0x132402c46a38d46 0x5760ae80588993 0x1623f8c577104d 0x15dc4f947f99616) (w 0x1260248058900b 0x162409c99100b1 0xa9402c41d783ae 0x20564978058854b)) (q (w 0x16221dc43b00b1 0x15dc4af481b9422 0x20865478058903f 0x1622bbc5770fdd) (w 0x130c02c435786ae 0x11be23780588987 0x1623f7ca8d00b1 0x189c02c482394a6))) (q (q (w 0x209665980588c4f 0x162263c4c700b1 0x25cc226405981b2 0x6cc0dc8d230592) (w 0x374048801702f6 0x3660a8808f01ae 0xb62226c8a50f91 0x136c22b42d9894e)) (q (w 0x178a413c0b11272 0x209c04082c30592 0x209e07e8939028a 0xbfa0cfc28d033d) (w 0x209c058814318d6 0x514632482781fa 0x20be23989fa905b 0x104416860103de))))))) (q (q (q (q (q (q (w 0x514058813d0282 0x18063cc895283df 0x49a41cc2270981 0x1f9c093c64d09c6) (w 0x34742a047e78fca 0x210e32686b513d6 0x21463d989eb0f4d 0x20e242ec525194d)) (q (w 0x219e39b87b50516 0x242a434c03d0269 0x15a43da488181ca 0x1d74170824f0b7a) (w 0x1b942c985ad05fe 0x117c3a084d50da6 0x8846dc84e4849f 0x2cda444c6030b8a))) (q (q (w 0x222435485cd0aba 0xe52354c2d10b7a 0x17fc2728b3705be 0x8a430e86230c92) (w 0x1b2435085070d52 0x1ddc3d684450686 0x18a436686e50f4a 0x16b40d585c30bbe)) (q (w 0xa542c984d50da6 0x8a604d845f091e 0x1e8c222c2d11395 0xfb464987b30f6a) (w 0x2e4420830916ee 0x1a2c1b186ac8613 0x2eec22483f10ca6 0xe0418483430452)))) (q (q (q (w 0x11e453880b9153a 0x1e943bb87ad08e6 0x1d7412781070f5e 0x16b40d586451566) (w 0x123c2c984d50da6 0x29dc2de41ab88be 0x1e62114c593172a 0x6ae22f848f0356)) (q (w 0x6aa127c2631775 0x52c5e541ab85fe 0x160453842638e82 0x98c3d780770613) (w 0x21c0a280d301ba 0x1f42c4434384c6 0x6ac466838180fe 0xd0c06782630b02))) (q (q (w 0x96c58440cf8626 0x33c5384479836e 0x5145cf40cf8f5e 0x137a283c263019e) (w 0x23c08885ff990a 0x3ac47c839c8223 0x2e43d183f505a2 0x1eac0538d990e9a)) (q (w 0x137c25081130966 0x44406a8c85119a 0xe760a287af04c6 0x6c431e856705ed) (w 0x97c1648b0909aa 0x1ec03b86c50232 0x51406a828504c6 0xe7425c84df00b6))))) (q (q (q (q (w 0x9c283875d0222 0xd0c13181450f5e 0x12e442d4027819e 0x3140138263028a) (w 0x11e4036405b8686 0x1dc6428dad12fe 0x31413181450f5e 0x21f41a1802700b6)) (q (w 0x9e13180cf028a 0x11dc08f8b6b0701 0x137c06681ab03f6 0x17c02e8057153a) (w 0x5413181450f5e 0x96c1514057804e 0x135c03b80d680b7 0x162202ec14500d2))) (q (q (w 0x97c12b805f80fe 0x7c426f8b090356 0x42c02d805d00c6 0x2a740a280570026) (w 0x1ebc1318027002a 0x23c06685fe80af 0x151202dc015153a 0x5454e802900c2)) (q (w 0x47c02b811680bb 0x1ebc54e805b00ba 0x9c00a8263028a 0x9c17f88aa804f) (w 0x29c408880d4804f 0x53c3ae40578052 0x9e013872305fe 0x2f02030c3ed0b09)))) (q (q (q (w 0x1a5a031c63311d6 0x1e8c013806d85a2 0x2446b2841e811f 0x155c43587b2818b) (w 0x176c3c587a30aaa 0xbfc292875d049a 0x16c06d40cd8f6a 0x19bc05c80a701ae)) (q (w 0xa642ad855d02f2 0x1c1c3cc87970bb6 0x215c6718285019a 0x1ddc3d685930a4a) (w 0x6ac01387af0f4a 0x1354369863d09de 0x179202dc7b10f6a 0x212c3d98a930aae))) (q (q (w 0x1e2c17d87a305be 0x93417e82970526 0x5ac39187070426 0x18f435a805b02d2) (w 0x9c3d684d50c9a 0x1ed427782ff0eba 0x15fc124800080b7 0x29b434c84e50af2)) (q (w 0xed4074800d0912 0x2344443886d099a 0x1ddc38380390f2a 0x17743d380270f4a) (w 0x18a436686450cd2 0x122400086c8819b 0xedc1da80e9001a 0x1ddc245886d0262)))))) (q (q (q (q (q (w 0x17743d580270f4a 0x18a436686450cd2 0x70c44287a2801b 0x26642b28551126a) (w 0x33e1af83650f66 0xec4486831b08a1 0xc4048812d019e 0x1ecc10686c6819f)) (q (w 0x37c536806302f2 0x33c00883a70f46 0x34018803d0f16 0xf9c2c98b410f2e) (w 0x1ddc3d683cb019a 0x6ac3ae80270f4a 0x1eac3d3805b0a0a 0x135436986bd0c7a))) (q (q (w 0xbfc322860d0cd2 0x293c3d1400d8f6a 0x2e416482d100c7 0x128418b85930d5a) (w 0x6ac3d7816b09be 0x332067c7ab00b6 0x3363d3870707aa 0x1ed4066800d019d)) (q (w 0x141417f875d0f56 0x724247400d80b6 0x5ac3cc87070f6a 0x6ac01384df02d2) (w 0x33600684b30f4e 0xe44688b0d0769 0xbfc3ae80270e0e 0x19a42ee84b30f4e)))) (q (q (q (w 0x32141f484b48073 0x343d786450072 0x362006c0cd0796 0x13741098601021a) (w 0x6ac17f875d004e 0xf9438383dd120e 0x341f08a9d0f6a 0xb2403140398f5e)) (q (w 0x12cc35688650f56 0x3140b48aa90942 0xcbc1e380310916 0x1e943bb87ad067a) (w 0x2e417f875d004e 0x1ed402d81ab0c32 0x18e00680390b26 0x5a439187991211))) (q (q (w 0x1b4c0318a9d09be 0xe430c80b909aa 0x16c0d587af001a 0xe610688c2801b) (w 0x19fc36d81c30109 0x3ac45b803105a2 0x1e8c17f875d004e 0x18e25986d680b7)) (q (w 0x213402d87ab001a 0x316275884a80b7 0x3143d985570119 0x16c01387db0592) (w 0x3363da8213001a 0x114a067c5270f65 0x33c3c581d3004e 0x3663da82130a4a))))) (q (q (q (q (w 0x3643d880cd0f15 0x6542b340cd80b6 0x9c16488eb011a 0x15ba06cc05b0f6a) (w 0x166c2d387a7079a 0x272c0d080450bc2 0x23ac06c86d50d2e 0x1ecc2ab87db0592)) (q (w 0x1e943bb87ad018a 0x33438387b5004e 0x16c26a86bd0f62 0x336a06cc78b001a) (w 0x212c31982c1046e 0xbec06782c903a6 0x131a067c7b5004e 0x33c105889309da))) (q (q (w 0x23ec26340cf937e 0xc4098824101be 0x177431e878b019e 0x1414292864509aa) (w 0xbfc3ae802701b2 0x1c1c006805b0f6a 0x30443af405b819a 0x5543a740cd9a62)) (q (w 0x1e43a440cf8e62 0x1ebc06cc23d0f96 0xc4365878a81b7 0xdd43d382a50bea) (w 0xd2c214831906e2 0x117439f85890636 0x3fc03b807d0eba 0x126c1af80df0d7e)))) (q (q (q (w 0x10243d780270fd6 0x42c3d789e88217 0x43403b873e821b 0xb5c33985f08223) (w 0x1e2c26187a30922 0x1d742c8805b0e82 0x44403c80b10b12 0x42c2508409004e)) (q (w 0x446086873f0122 0x36c2768331140d 0x42c3d7810d0d4e 0x107435040db8222) (w 0xc84286410b87e2 0x6ec0c3410d868e 0x47e04b8d0e8223 0x2fba0b5c89f09e1))) (q (q (w 0x6ee07e86050402 0x2b6a0e4c28d05f1 0x11c5aa41fb81fa 0x18f40e4423789e2) (w 0x2fbc13782c90c4a 0x1e6411b818905fe 0x24443981451226 0x11c07e814313fa)) (q (w 0xfd44cf412b8256 0x26d443a819a846f 0x4ac62184f101fa 0x2b940fd81868493) (w 0x4ac12481950402 0x926489879883f7 0xaf409f81450d2e 0x58212bc2c9040a)))))))) (q (q (q (q (q (q (q (w 0xb2412b820b0492 0x95e0dd889e8493 0xf7a131cc550e55 0x130410f8a6718aa) (w 0x19dc3cc826306da 0x13c448980b90c52 0x1adc4fa426384ae 0x50406f8101028a)) (q (w 0xa4e32086810286 0x2e4149809104c5 0x6ec103820b04ae 0x6ee0fd812b0492) (w 0x6ec0cc816b12c1 0x4ae26c812b03f6 0x5140b48a650e9d 0x118c1448d9082d7))) (q (q (w 0x13cc3528ce308c2 0x212429287d30f02 0x19344b686411242 0x92631489e3051e) (w 0x49a12bc82709b1 0x138c2ea41278aae 0x20344918d2d04c7 0x614435882711b6)) (q (w 0x140427f818302fe 0x13f428187390ffa 0x13f4357428989b2 0x894082428f8a06) (w 0x2124490863d0946 0x190426a86ad133e 0xfd43e987810c52 0x248c14787211022)))) (q (q (q (w 0xa243e182d10ffa 0x4160c1818502fe 0x1b543a781451961 0x230438882131402) (w 0x204405a82d109b2 0xa2408282938f86 0x98e131880c820b 0x140c39c850110d6)) (q (w 0x34b43fe84d909fa 0x5fc0c281831246 0xd7c2a882628513 0x1b6c34081c3121a) (w 0xb4469685010c82 0x60c49187c301d6 0x2702131c17f030a 0x1fc3a784a102d2))) (q (q (w 0xfb403a8b2f04a2 0x87c4cd858d0e62 0x18c413186810bba 0xb4407586410c8a) (w 0x13f449182890f86 0x41461c87fd0a06 0x98e0c2817f0306 0x13f4318821f0b0d)) (q (w 0x2032144c0eb0a06 0x153c4088297872a 0x3ac14486db0386 0x140427e87c305a2) (w 0x60c0828c390ffa 0x1dd2082c18502fe 0xa2627e81050a02 0x11cc2d9829b0e61))))) (q (q (q (q (w 0x19e418d8b4508be 0x1494144880d09c6 0x18a44f1884904c6 0x13f428181050e72) (w 0x6140bf81831a5a 0x13fc27e89491022 0x5fc0c28bfa820b 0x2eec35742638306)) (q (w 0x274698862b1566 0x61422f84731246 0x60c281817f09fa 0x1d406b42898ffa) (w 0x88c144816b08ae 0x191c55e826f0122 0x1ebc15182630b86 0x5ae0c2817f020a))) (q (q (w 0x5ac49183930b85 0x5fc08282630f5e 0x30620b5c183030a 0xc6c28e8d2d0a16) (w 0x13f40c283f5088e 0x62427f818302fe 0x13f435786771092 0x248c04e87fd0a06)) (q (w 0x18a40bf81850306 0x5ac08287af04c6 0x117c2c983568447 0x146469686e719c6) (w 0x140c0bf84fd030a 0x21240c484ff0306 0x17b442742898c52 0xa2440842a59196)))) (q (q (q (w 0x88c0b5810504c6 0x88e0488ab082d7 0x179c68783830d2d 0x5ac3b5826305a2) (w 0x4143d785c3157a 0x24244e387308513 0xa9c0c1817f030a 0xcc60b284d885ef)) (q (w 0x21240b5826305ed 0x248c14781050c52 0xbde0bf81850306 0x27c2cb81dd03a1) (w 0x58407681a30562 0x89c6878c0d1842 0x1f0c16885e71822 0x1ff4491828f05ee))) (q (q (w 0x60c0c2817f04c6 0x1b342e185df157a 0x3b608287af0c52 0x2ce20e8c2890f85) (w 0x95c0e8428988e6 0x746076816b0ed6 0xa3e26c80f102c9 0x6b217bc16b0ed6)) (q (w 0x6b60bf831108e6 0x5644a982131021 0xbdc38881ad0e62 0x5fc151826302be) (w 0x5ac3b58105030a 0x98c532415981da 0x1d3c08285c30c8e 0x11cc351410582b2)))))) (q (q (q (q (q (w 0x7440ac8105019e 0x33e0b5876b01da 0x3b6146806d0f85 0x22d419d410584ae) (w 0x2d406781850202 0x40608287af0526 0x140c38c864b0d59 0x33c3e182d109fa)) (q (w 0x56614283c8820b 0x30e4082869701be 0x5fc3e182d10202 0xa5a080c183030a) (w 0x140426c881110d6 0x33c28187190202 0x87c4cf410589fa 0x3ec64982c307da))) (q (q (w 0xb24170874f0966 0x5fc0808721020a 0x140c38c8183030a 0x339a080c4fd019e) (w 0x21ac60984b306f6 0x212426c8ce30e9e 0x1a5c314881105c2 0x1c841318501062a)) (q (w 0x1c6408087af01da 0x61427e80cf0a06 0x1302080c18302fe 0x3cc61c809d1662) (w 0xb24170874f01f6 0x99413180ed0d2e 0x60c0808923019e 0x8ba076c17f030a)))) (q (q (q (w 0x1ac43a7881101f6 0x1a5c32086e505c2 0x34b440684e309aa 0x140427f88db10d6) (w 0x13f42818739019e 0x5fc0c280ed0f5e 0x324a079c4d90306 0x1a744de41058966)) (q (w 0x203413b881082d7 0x5ac25084d910d6 0x1a74082874f05c2 0x140427e80f3050a) (w 0x3ce07687af019e 0x20341918ca50fc5 0x84c6a8885d12b6 0x278c61188110312))) (q (q (w 0x1a5c31486d5050a 0x13fc27e88db1a5a 0xb4407687af019e 0x60c08089230f86) (w 0x1364079817f030a 0x3cc33f87c28203 0xe242cd84ac82d7 0x1aac13b89cb0d1a)) (q (w 0x14944068d930caa 0x5942a78c39052a 0x37c479896d0386 0x1a5c320864d0d0a) (w 0x84c6968d510c62 0x5ac26c881111b6 0xb440808815043e 0x3b43d780f30f86))))) (q (q (q (q (w 0x140427f84f309fa 0x60c0c2817f0f02 0x1e22076c0cf08f6 0x342a079c0cf09fa) (w 0x176c14c829508c2 0x1f4c3c085af0d4a 0x40629286291092 0x2044080859301e5)) (q (w 0x5fc0c281831246 0x4062078a8881e7 0x40439082491021 0x248c06780f30f5e) (w 0x3ce0bf81850306 0x30443b581bb0f85 0x146408081891a62 0x202446d87af04c6))) (q (q (w 0x13fc27e892301e6 0x33c0c1818502fe 0xaea079c62911d2 0x12cc13784df0252) (w 0x30e455f81890636 0x7bc3f185190a2e 0x51427f88091826 0x123c22f87af01da)) (q (w 0x13f4281871904c6 0x6140c1817f019e 0x40467188108203 0x18a4474884904c6) (w 0x1c64390864d11ce 0x60c0c284fd0a06 0x406079817f019e 0x137a0b2c8270525)))) (q (q (q (w 0x11cc1eb816b8796 0x12cc40887310a4a 0x59461c8abf029e 0x1c8408088db1a5a) (w 0x21244b680f30e32 0x140c27e86290c9a 0x60c0c2817f09fe 0x136406780ed028a)) (q (w 0x3b61428c22819f 0x9f2079c3e51585 0x89c3644101850a 0x5fe5b5858882cb) (w 0x241a0c1c0cf0631 0x33c4fc4185819e 0x7460678890835b 0x198a0f7c0cf14e1))) (q (q (w 0x33c0c34249819e 0x98e067888e830f 0x109a149c0cf15f9 0x33c4f24297819e) (w 0xaee0678c848547 0x1d2217bc0cf11f9 0x33c3d04311819e 0xc6606787b6862b)) (q (w 0x4da19dc0cf128d 0x33c0214137819e 0xd0e0678a068087 0x2a721a3c0cf19a9) (w 0x33c4f6434b819e 0x19e067806686af 0xf8a0f4c0cf03d1 0x33c446436d819e))))))) (q (q (q (q (q (q (w 0xdee067839886eb 0x32a21c1c0cf13a9 0x33c25a4389819e 0xd4606783508727) (w 0xc2218bc0cf062d 0x33c02e4309819e 0x15e067805680bb 0x3621ccc0cf10a9)) (q (w 0x33c4f440d9819e 0x33e0678110873b 0x2602088c0970b6d 0x29fc1fd43b1881e) (w 0xc8c5058a99082a 0x122c1d3801b007a 0xf262c88588876b 0xb2417889770585))) (q (q (w 0xede30783b687ab 0x2aa1eeca2905f5 0x2742e543e180ca 0x18ec2c443e38f9e) (w 0x3fc3e843fb8dde 0x26da20ac0df0896 0x2aaa20fc305060e 0x16e2213c3050606)) (q (w 0x582214c305060e 0x25d420f4451851a 0x18a44f18678883f 0x1f543ec83070602) (w 0x11de20789aa88a7 0x24da23cc9750afd 0x172c3b08091082a 0x1e3c182830307c6)))) (q (q (q (w 0x1056322860d1566 0x186419986110359 0x12d62298415095b 0xccc25a84f1176d) (w 0x105622984150c32 0x1ad41838a690fad 0x133618187d90c9a 0xb0410582c908a1)) (q (w 0x87c26681d31126 0xc436687b90afe 0x1f341dc8629083e 0xc1c1818301082a) (w 0x1914334878f060a 0x3945e68744882b 0x109c225876101be 0x1c9a182c3050606))) (q (q (w 0x1d84048809718b2 0x3643e783e30b96 0x183455983050fa2 0x3143dc84eb0c8a) (w 0xc43c78453082a 0xc0425a87cd0772 0x31632286690606 0x1f5c32686b514d1)) (q (w 0xc1c18180c50603 0x13ac18040c58fb2 0xc0c3c787d91172 0x114c06287a5060e) (w 0xc0627588b8818b 0x17e417e83b30265 0x11b40e843038c8e 0x3120e8c3330c32))))) (q (q (q (q (w 0x8041e340c58852 0x1abc1bc86bb0a9e 0x120c186830f0dba 0x30433281b50a6a) (w 0x1c0a0dac4eb17fe 0x208c0ea823f0302 0x3040da819909d6 0xc1611f84228183)) (q (w 0x18dc48286bb0d5d 0x13ac0da83050182 0x60c19783788183 0x30427589050ea2) (w 0x8140bd8278836b 0xde41e0856519f6 0x24143a88637047e 0x6d4211830f0182))) (q (q (w 0xdcc0c141b589d6 0x103419a4279865e 0x281418683058492 0x1a5406084eb04f2) (w 0x61c0678bc884f3 0x8fc11c8c9b03aa 0x108c50283c10482 0x1a5413c830f0626)) (q (w 0x33e0da80c109d6 0x33c2a483130db9 0xc1406041d5836a 0xc3436e40c183aa) (w 0x9e60da80cf0a92 0xdec100c20109b1 0x33c2a482790182 0x32da060c1d5036a)))) (q (q (q (w 0x75406086af17c2 0x3a409840c189d6 0xb8c29c40cf8076 0x7563178136836b) (w 0x6600c81f10435 0x86e109815112a5 0x15fc18d83ed08b1 0xc3e442798a1a)) (q (w 0xc1e25984de860b 0x61a199c2bb09bd 0x74c3198c5715b6 0x137c1f28bda86f3) (w 0x2ff4217863b0626 0x6c50943138b46 0x195c5cb82711a62 0xdee06285f9157a))) (q (q (w 0x9d627185d904e9 0x1f221d9c1550dc5 0x16b21dcc7b5144a 0xf06294850d0682) (w 0x26821f1c3ed0b11 0x1104225801b0cce 0x118c2308a611a26 0x1e0a20ac0c507ea)) (q (w 0x107e0b781750a26 0x2bb20acc1590d2d 0x58c1c74427818a 0x9b42f9812e8853) (w 0x11fc0de80d6825f 0x35e043847302d2 0x11f20dec44d0d2d 0x51c3f4442f889a)))))) (q (q (q (q (q (w 0x26640fa871706ee 0x17bc4228031040a 0x61c0f181cf0c7a 0xa0c142825d0362) (w 0x13b42c484d904fe 0x1f403b80df0f12 0x40c3e4877100fe 0x3e407f89bb0eaa)) (q (w 0x69c5ea8844828f 0x143c2ee822503ba 0xe9c31886db037a 0x1dc440787870c8a) (w 0x26ec22687550f92 0x37c0a381f5818a 0x51e07c810301fe 0x37c11382d70c61))) (q (q (w 0x3e43aa81030f92 0x472228c1470f6a 0x13b41a88883072e 0x1dc11e873f098a) (w 0x1fda08ec07f00fa 0x37c018811d133a 0x51c3da80ff0ee2 0x1dc406f8a9b08a2)) (q (w 0x3fc228805901fe 0x9a4318414781f2 0x11343e483a7037a 0x37c26c891f0f6a) (w 0x1dc4081807d00ee 0x3fc07c89bb028e 0x51e00188c881f3 0x1dc42598c31085d)))) (q (q (q (w 0xc4405880a70e6e 0x8f620780f90936 0x87c4908aef0b11 0x27424882610be2) (w 0x12cc3aa89bb05ae 0x126c3b887c90942 0x8f43fb840f01f2 0x55461a8736847b)) (q (w 0x1c5a16bc1450eaa 0x12cc16b43518f3a 0x1a5c07c840f0936 0x9943e48a1b05a2) (w 0x20dc2df423d847a 0x8fc2c482d10b22 0x8f43da42d7881e 0x128416b87c8847b))) (q (q (w 0x103c11e80f90936 0x8f412083fa847b 0x8f620780f90936 0x9863aa89bb04c1) (w 0x128425982730ea9 0x20407c87c90936 0xa5c3c64273847a 0x2fe40cc81be852f)) (q (w 0x986130877085af 0x8f40cf81050ea9 0x26ea1cbc9bd0942 0xe5c3da43fb820a) (w 0x3e449b83fb0476 0xe5e040827300f2 0x10be0a2813d07f5 0x1d521cbc39709b1))))) (q (q (q (q (w 0x4143da84a1033e 0x8ec4de823d085e 0x3e403c808104e6 0x51e11d8146820b) (w 0x12cc0cfcc3103e9 0x8f407c84d91502 0x3e44d5849b028e 0x10be28d881883eb)) (q (w 0x10ba228c4930525 0xf1c271818906a6 0x23a418d857f04e2 0x19043148a991352) (w 0x102c3fb83ed013a 0x207403d89370ee2 0x8f407c838909e2 0x2064271847884e3))) (q (q (w 0xfb413887b505ae 0xe24278881d00f6 0xdc40c1823d01f2 0x119c01f4271880a) (w 0xba410280090416 0x6240e181c70552 0xc1440c86cb0db2 0xe943c3814705ae)) (q (w 0x207403d89370ee2 0x8f407c838909e2 0x314018827106be 0xcbc0c283c68013) (w 0x6160e186d91032 0x1ed411387c9058e 0xdc40c182710012 0x2074040840506be)))) (q (q (q (w 0x8f407c80310712 0x3e40188451093a 0x1144138849c8013 0x6140c1427181f2) (w 0x12745c582c706be 0x20420282270f92 0x3e41c4881d08a2 0xf1a0c2c271047a)) (q (w 0x4c418d8aa506da 0x62415785dd05d2 0x206436582750c8a 0x1ed448f8003060a) (w 0x114440e8271030a 0x204202823d0712 0x1ec07c89370ee2 0x1c6c35041858012))) (q (q (w 0x2072138c81909c6 0x247c27782711706 0x1ec04083ed047a 0x24552848a84e3) (w 0x1ed404e8185008a 0x3e449b877104e2 0x136420587f700f6 0x24441586ca8013)) (q (w 0x244d58937008e 0x1f2411384d901f2 0x99450d4047847a 0x8f404887c91072) (w 0x24c0a782b6830b 0x21c39b828b04e3 0x1f2411e81850106 0x2413980470ee2))))))))) (q (q (q (q (q (q (q (q (w 0x8f4023819f01f2 0x11c0fa87b4808f 0x21cc1fd40478012 0x1a5c0238009028a) (w 0x51c16182c91436 0x11c07c80091356 0x2602004c4d9072e 0x2404084d91782)) (q (w 0x11e07c82c301f2 0x2426c89b51301 0xc2406a418581f2 0x5f407c82ed02ce) (w 0x3220b3c01302f6 0xb9447b41f581f2 0x7742a142738302 0x69c10a83af0ab2))) (q (q (w 0x217c532848b0f2a 0x90c17187551376 0x203c3c382731a6e 0x177426a863d008e) (w 0x111c40e864d0d6a 0x7d40a387b5013a 0x102c3fb83ed0ee2 0x1fa43228ab3030a)) (q (w 0x271210ac0f90012 0x13640188717032a 0x17743f4848b0f2a 0x9ce3b8809d0c8a) (w 0x2a940b38d350e6d 0x111c51c821504e6 0x7d40a387b5013a 0xfb402382c90ee2)))) (q (q (q (w 0x102c3fb807500f6 0x2acc26a863d030a 0x51e07c80090c8a 0x7ec51c84291531) (w 0xfb411e804d0006 0x4f4004840b0fee 0x61460e807b01f2 0x11c0a38c3303d6)) (q (w 0xc23884d88007 0x3e40c2807b028e 0x2a1440c4003820a 0x1b7c3ab40478fd2) (w 0x66467e82850606 0x1cdc0a787f7012a 0x2540048046809b 0x1343b887370fee))) (q (q (w 0x4143b8823d09b2 0x270412d869c808f 0x5a425980830232 0x8f407c819f010e) (w 0x13605281050006 0x11a02bc05d00ad 0x151c24e4047809a 0x46408b81f700ae)) (q (w 0x1a3c04381690966 0x1f2407c82610966 0x286c138404d8006 0x27402687370f6a) (w 0x1f2402387b5044e 0x1fdc3b8823d0006 0x3e40598296808f 0x26023840b0012))))) (q (q (q (q (w 0x1dc439b809310cd 0x21c0cf404d8f6a 0x3e4004804d145a 0x41411e80030f92) (w 0x1f22004c0470816 0x2ac450d800300da 0x3e400480a304ca 0x11c20d87b4808f)) (q (w 0x6f2023c00901f2 0x11c39b80030536 0x246bb8145009b 0x20e0048d7702be) (w 0x57c09e809110cd 0x1f24041804701f2 0xe004823d0006 0x158438b404d809a))) (q (q (w 0x1d54026814502a6 0x1cdc00480f90006 0x2b1a001c4d9008e 0x3c40de40098146) (w 0x1f413f828501fa 0x11c0ab8350808f 0x28c00480f10eaa 0x191433483b6808f)) (q (w 0xc2538802809b 0x20e00480f10eaa 0x31dc301818d0c25 0xb7451d83d3124a) (w 0x208440c879d0e2e 0xd9c1b0881d084e 0x183443b83371922 0x191432683ef0cd2)))) (q (q (q (w 0xa243fb888104a2 0x200c40787870fd2 0x1f2403f80df0146 0x3c43aa800301fa) (w 0x20c02387b50012 0x1362004c0c502c6 0x58c004804790e6 0x20e0cc88248013)) (q (w 0xfd43da871b0c9d 0x34cc2c440f984ca 0x1034351866b047e 0xecc58d8630820b) (w 0xa9c3aa844d01ca 0x2512072c4d50c7a 0x1cdc072811981e2 0x51e00188030012))) (q (q (w 0xeca0a9c3ab0c7d 0x18f43aa81638516 0x1cdc0a387b509aa 0x22ca08cc1190012) (w 0x1b0417e84d90416 0x9bc3aa818916f6 0x2439b828b02c6 0x135431e80770122)) (q (w 0x2bc3da85c3157a 0x3c452241198232 0x71c3018900828f 0x20741e78427124a) (w 0x28e41f780c1009a 0x110c2248a0b063a 0x1fa440787871776 0x193435a86451566)))))) (q (q (q (q (q (w 0xc423280c51006 0xe3c0a38717179a 0x2439b8c650fee 0x99407881190006) (w 0x3c43cd404d82be 0x13420887b481e3 0x4660af8c64809b 0x2bc40180e50e6d)) (q (w 0x3960018009009a 0x1cdc26a863d02c5 0x1ed402687550012 0xa6c34b404d81ca) (w 0xb0c16480090e6e 0x39602687c901fa 0x13641c788270fed 0x8ec3da828b0982))) (q (q (w 0x2439b80e5043e 0x1cdc0aa804d0f92 0x200a072c7550012 0x2439b814781f2) (w 0x2c43fb80af0f6a 0x1343e480e5116a 0xcc436040b18006 0x2c437782c90b32)) (q (w 0x39445a80af0f6a 0x1cdc02687c901fa 0xb242cc40098012 0x1dc43ed804d829e) (w 0x53c24640b18012 0x2c640180b10f92 0x39600487710006 0x29c206847308ad)))) (q (q (q (w 0xd6c2e141558fee 0x1dc45528a1b02c7 0x39439b815504ca 0x1fc1e441678012) (w 0x21c22f83090b62 0x1f242f688ca830b 0x18f406f80f7109e 0x31c15241bd89aa)) (q (w 0x71e26a863d0f92 0x104c3f483cb076d 0x18ec466831309be 0x17b406e80d50e9a) (w 0xf540c381610026 0x71c69e86ef05ca 0x34c410f8185037a 0x2af41ad86690982))) (q (q (w 0x170c3228a1b0da6 0x55404e816709aa 0x1e1c0728737010e 0x1dc40018803101e) (w 0x2e5a072c2650012 0x1a20b3c1c9106a 0xf94033806b00ba 0x34dc12e858880cf)) (q (w 0x1fdc0d889ff081a 0x24404a827f0506 0x1cdc11f80090ee2 0x1e4c6f6858880d3) (w 0x1ae11f840d0496 0x75c33d85f91569 0x16241f6807f1306 0x11942e385910e9a))))) (q (q (q (q (w 0x1cdc14d806b0fee 0x8fc00487710006 0x54a0c2c0e50f6a 0x270416888310942) (w 0x1fc0eb87c9018e 0xc401858907fa 0x21c11f80090ee2 0x61407287b5014a)) (q (w 0xc2425e818282a7 0x162403f84070b02 0x54c0438009154a 0x1d4c14280a5047e) (w 0x54e0c280e50f6a 0x1741aa89710235 0x10ac06a84df002e 0x21c4668bfd061e))) (q (q (w 0x54c150829f014a 0x3943da87530d12 0x31c513405d830a 0x1ac3fb40e58f92) (w 0x1dc41688969012a 0x1f2439b829b0012 0xc0048771018e 0x1e7c02e8169028a)) (q (w 0x25405887b4812b 0xc02e81690e6e 0x56202ec0090ee2 0xc0048771018e) (w 0x1e7c3e482d10f92 0x1bac6e287f6812b 0x245a058c7e90ae6 0x3461f280f301a2)))) (q (q (q (w 0x154422f8caf09bd 0xa1406880b10dd6 0xb9c0fc81eb04fe 0x46c03e807f01ee) (w 0x21c02e8003022e 0xff40a280a500ae 0x2a943b8814f0e6e 0x12f2058c009012a)) (q (w 0x2a94058834b099e 0x53c39b80a5010e 0x2560048771012a 0x1c6c3e489a91819) (w 0xc245d580f70cea 0x1ed4004877108be 0x1741fa8087012a 0x2182058c0031006))) (q (q (w 0x24cc15d40d189a2 0x3740db80d109be 0x5a41728d370026 0x366402b81148027) (w 0x16840098169010e 0x21c02e80f7036a 0x12844b283328027 0x89c31681a50fee)) (q (w 0x4c3e480c705a2 0x243b880031006 0x5a438d80950f6a 0x2c43fb401380ba) (w 0x93a009c01308e6 0x117c23987f7013a 0x243b880031006 0x15e02e80950f6a))))))) (q (q (q (q (q (q (w 0x2c625d839b09bd 0xb24493802d0229 0x2a9438d898909b2 0x25402e80091436) (w 0x15c0588bdb0942 0x5a407b8013010e 0x286c55282b6805b 0x1dc404e802d0f92)) (q (w 0x2543da805d0012 0xd3c37d402d8026 0x5e23f80d7002e 0xb43fb80b1814e) (w 0x4e0b4801300ae 0x1dc46a4804d0585 0xb245df402d8012 0xb422f8347178a))) (q (q (w 0x1fda026c0e501ee 0xc0a3405781f2 0x1cdc04a87b500ba 0x53c02640dd8026) (w 0x1dc406e87f71436 0x2543da80030012 0x136009873700ba 0x136c07280f70059)) (q (w 0x1ed400987370006 0x243b8804d012a 0x31c113812e805b 0xb402b404d8f92) (w 0x2543da80130e6e 0x4e001880300ba 0x286c4dd871b1315 0x4c3aa8803094e)))) (q (q (q (w 0xb600482650006 0x1ed43cf8009033d 0x25a202bc013005a 0x1a43da405d813a) (w 0x2dc14d847d12d2 0x164001877115e6 0x4c578800900ae 0x25611f86b280d3)) (q (w 0x1763da8a1b00b9 0x1a439b8155012a 0x15c02c8af1094e 0x200c009875515e6) (w 0x4e00487710006 0x174202bc0c50cdd 0x3142e94069818a 0x3760628650812b))) (q (q (w 0x1712072c0c50ca5 0x3142e440f9818a 0x45e0628a72822b 0x18e2097c0c50d15) (w 0x3145364147818a 0x556062832682a7 0x342a0c2c0c50f21 0x3142af419f818a)) (q (w 0x6d60628220834b 0x2392077c0c501dd 0x3144bc41bd818a 0x75e0628864838f) (w 0x23620f5c0c50569 0x3141e641f5818a 0xfe062803e83ef 0xe820fdc0c504a5))))) (q (q (q (q (w 0x3140004215818a 0x88606285748003 0x7a11ec0c50a61 0x314114401f818a) (w 0x31606283b48453 0x32a125c1210e19 0x209c0dd40cb8242 0x93e07086da8377)) (q (w 0x1b5417c821315b9 0x96e2e1864704a7 0x9863d98a250f8d 0x256a138c4090935) (w 0x1362139c6e716ba 0x74c26c42758d96 0xa2644984d883a7 0x136214bca290951))) (q (q (w 0xa642e6429f8412 0x1e5c36a895305be 0x1d92154c4d50c7a 0x82c4a942af903e) (w 0x19f427088b0856b 0x164403042d7847e 0x1822030c8571462 0x8415942dd822a)) (q (w 0x9a41d340218562 0x98c05c42b38c62 0x89c026891b0122 0x1702026c0c70f92) (w 0x1ca20f0c2d503c2 0x87c1d542d58522 0xbf6250890a85d3 0x1912182c55713d5)))) (q (q (q (w 0x1692184c323152a 0x15ea189c7371472 0x16ec5fc431d8a12 0x270c46b81c8864f) (w 0x4401e80008667 0x19142ee80cf0916 0x464a684d88003 0xf4050c1150141)) (q (w 0xd4606788b7107a 0x1622020c04109b1 0x1b9a12ac25d04aa 0x129c015425d8522) (w 0x80c26c43558d5a 0xdb6556877086c3 0x81c10481b703d1 0x7a610c84d8836f))) (q (q (w 0x81e20585530b15 0x81c104c4b316ad 0x81e0a2893d0816 0x2fa10cca2f0bcd) (w 0xdc6416814507b2 0x1ea21cbc8c109b1 0xdc61b88041028a 0x2594038439b9582)) (q (w 0xe863af814f0576 0x15ac60843ab85a2 0x21fc26c820b05ea 0x177c1d582b10386) (w 0x13542e1863d157a 0xac61b883a1044e 0xf9c15d81ad1075 0x1dc2cf89c08743)))))) (q (q (q (q (q (w 0x115c03c85890116 0xdc15d81ad07fe 0xe6c1f38207028a 0xe8415880268117) (w 0x35c622408b8116 0x11cc0a280a708fe 0x179c178883881af 0x34240a887148563)) (q (w 0x163c06b80aa85e3 0x22e1b8808b01af 0xdc404583e501ad 0x137c5c8834a8117) (w 0x163c055847301af 0xd2c288439b828a 0x51426f8b91021e 0xe8623983710116))) (q (q (w 0x640be817b05cd 0xa4084811b008a 0x35a00cc30d0976 0xe842c58019035a) (w 0x22c1b881450736 0xe6e14d848e85cf 0x12841de82ad0775 0x2f426f8d1f1a1a)) (q (w 0x2484369839b08be 0x191432084d50c1a 0x198205ec1450b26 0xdc26f846d081a) (w 0x283410384ed017a 0xb9c0a2808b00e2 0x2dac3a640bd86e2 0xa4262811b055b)))) (q (q (q (w 0xdc26f846d035a 0x51404582e7040e 0xde1b8858f0b16 0x28dc25085550185) (w 0x13bc1cd845f09be 0x51403880bd006e 0xde173808b040e 0x31f45a2834f0731)) (q (w 0x11cc26f8c97061a 0xb9c0458207028a 0x1fc5e74037806e 0x21c4b284570306) (w 0x11d425e40bd814e 0xd2c23980bc85cf 0x21c053814505ce 0x2f42398016817b))) (q (q (w 0x43a00bc0a7028a 0x1a4c01584df0296 0xdc40a2801708e6 0x43a00bc0370116) (w 0x137c34983170a22 0xdc0458371028a 0xe8c0fc8562817b 0xa6c24780c106fe)) (q (w 0xd1c01480190236 0x1c405e81ad08be 0xdc00b858b0b1e 0x51410383710116) (w 0x22400a834a802f 0x20403a84df01aa 0x259422b82bb00fe 0x11cc00b8145014e))))) (q (q (q (q (w 0x5405880aa802b 0x137a00ac14508e6 0x103420082bb067e 0x7fc027401988ae) (w 0x2e441a78a6b01a2 0xb1c26f834b0226 0xb2400c807b08aa 0x5c07b8d490586)) (q (w 0x542c5858f028a 0xde0bb85ae8053 0x1354490863d0da6 0xaec21885910c82) (w 0x1ec3cc802909a2 0xb2400c806f0166 0x3dc0098d490586 0x162c2c78145002e))) (q (q (w 0xa6c2e34019802a 0x1d42c4859308be 0x16040398d3d17fa 0x5c07b8019035a) (w 0x542c7858b00e2 0x2b740a888ba802b 0xa603284d88033 0x5600b82570029)) (q (w 0x5e22d82a308b9 0x612027c0690395 0x315c26c4065807a 0x2260e684d880df) (w 0x1362045c13709b1 0x66426c40b19782 0x3461bc84d8817b 0x3560ea82e5026d)))) (q (q (q (w 0x1362087c83f09b1 0x32b408641138326 0x1302086cc77012a 0x81426c411b8f32) (w 0x5de0ca84d8826f 0x13620c2c18904dd 0x2b843b34195864e 0x6b63b2876d0ec6)) (q (w 0xad20e5cc7909b1 0xbbc14341cd850a 0x1dbc1fa846883ab 0x7e63b2895d0ece) (w 0x18f433f81d51061 0x75632088f309aa 0x117c09182fd09bd 0x2acc0a28aff1532))) (q (q (w 0x137a0ffc3f50c8a 0x16c3a042058696 0xb442128333040f 0xa8e32b89f4850f) (w 0x2fe215ac20b05f5 0x8fc48f41b7836e 0xbf62be8af885cf 0x13a403080570d31)) (q (w 0x6da030c6f109c2 0xeca0dbc199064e 0xc40db430d8536 0x17741d381310122) (w 0x1eb452443178c8a 0xafe04882be864f 0x17a21a3c04b036d 0x17c44798ab900a2)))))))) (q (q (q (q (q (q (w 0x3ac16882bf107a 0xafe18b84d880a3 0x28943d3434b941e 0x2854247434f8f76) (w 0xde665a83c686e3 0x6f20dbc1b709b1 0x13040198035048e 0xb9a019c6970916)) (q (w 0xd60cc83030122 0x15ea028c05109b1 0x99400084d911be 0x22e435c891e8003) (w 0x1e5c000809109b2 0x190432389a90b26 0x1443bc87bb0b86 0x30c24283a68003))) (q (q (w 0x15a402b81a50656 0x173432c852d0ada 0xd8c1b785af02f2 0x33c1b8859305b6) (w 0x19a410682110da6 0x1adc26a86970bba 0x1e8c50a87c90c8a 0x30e3e087790f76)) (q (w 0xb442f3800d06a9 0x141400080c301d6 0x30e16887f48003 0x91e2e186470f7e) (w 0x91c173ca250f55 0x43df85c30c8e 0x1c243f9821a8003 0x152c4a7432b8f92)))) (q (q (q (w 0x96445c804509e2 0x4195836389b2 0x170c32380c28657 0x21b2195c32b0187) (w 0x1f2450d804d0062 0x13619580010f6a 0x274223835b0cf5 0x74418d80b907ea)) (q (w 0x1c241f28045078e 0x1e8c50a84d90436 0xd6e000832b009a 0x2e45d4800d0e81) (w 0x17e401882cf03a2 0xe662e1886d04b6 0x74405c83f5050d 0x3ac1cc84d9008a))) (q (q (w 0xcac000804d06b6 0xa1e10d8802809b 0x1140e88b6f056d 0xa3426c82870e1e) (w 0xcac02687bf0f56 0x241459640018002 0x1b9427081c30b7a 0x13626a85d50db6)) (q (w 0x200c38d857305a2 0x4843f487c9018e 0xa1e00080150172 0x15c034832515fd) (w 0xdbc1c384e50d32 0x18342c983690baa 0x1de43dd86451566 0x1752192c3f50f82))))) (q (q (q (q (w 0x2e426c88b909c2 0x15ea195c001002a 0x1fc4270851f03fa 0x164c26c81991172) (w 0x24b439686411352 0x540a781210656 0x3ac15841fd8002 0x5405c809d064a)) (q (w 0xd6e1468838864b 0x9c04e83250f7e 0x2e4282828703fa 0x19a0fec001002a) (w 0x1c24392828783e6 0x343c4c98942864b 0x89c00a80b90032 0xcbc1024387804e))) (q (q (w 0x1141bc83c708be 0x3ac26c838707ca 0x274016802f064a 0x4841fa832b004e) (w 0x52c0a880b9028a 0xe940008015029e 0xa1c396420583fa 0x7f41028385125a)) (q (w 0x4840008145029e 0x170c32383b88003 0x187a0fec0c7057e 0x1362102c22b00d2) (w 0x1954154422b8602 0x1e5c273869b0c06 0x1f043e3836514d2 0x141415f843f01d6)))) (q (q (q (w 0xd2c06085c30c8e 0x7f409086410d62 0xb72180c2470002 0x275c2608af90132) (w 0x1adc0e4820d0422 0x191c3e087a3142a 0x170c2fc80cf157a 0xb7632086b1087e)) (q (w 0x25434d84e70869 0xb74436803d04c2 0x17e432380cf087e 0xb7632086b10b86) (w 0x170c32382e70f7d 0xb741a742e78602 0xc042e1864705ce 0x428281fd0182))) (q (q (w 0xb76000822a83fb 0x12da173c0510f91 0x155c4f080910796 0xa641778bf903be) (w 0xd40748285052a 0x1af43e387c1062e 0x170c32387f509aa 0x7f417380c109b2)) (q (w 0xd612380510002 0x1a1a028c0010181 0x1140e880b913ae 0x2af410682110e12) (w 0x1adc34b821b09b2 0x1e8c50a87c90b86 0x7f400087c10ef2 0xb3c0f541d1806a)))))) (q (q (q (q (w 0x1ddc02d87b30e82 0xa3414a82990f5a 0x1440e8806d01d6 0x11413141d1806a) (w 0x13640488b6f0e1e 0x1eac146866d0436 0xd40e887bf1006 0x22e426c403583fa)) (q (w 0x14fc0efc4e103a3 0x19041b285570d62 0x1eec3e480c10f8e 0x29448f41fd8002) (w 0x98e0cc86ca848f 0x244173c23f0505 0x6641318031026a 0x3ac11585c30bf2))) (q (q (w 0x7f626c800103fa 0x1cb426c823f048d 0xd40a7800103fa 0x29a42708c4283fb) (w 0x1f1c69883650312 0x9c3dd8a150f92 0x1ac42e18abd0172 0x7f402880150c82)) (q (w 0x159c4654247806a 0x2e41468d310312 0x3ac4278031002a 0x2e4013809d048e) (w 0x542e18abd0c8e 0xca2123c03503fa 0x8341018c5f0386 0x2df44e584d90416)))) (q (w 0x34c40c482d11196 0x20043df8803051a 0x170c3238abd048e 0x14140fe802700a2) (w 0x7f601a80150172 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040451373173202975),(1,1794160),(4,1302640),(6,100066095161398),(8,127558852591799),(9,112),(10,1761313),(11,968387732626915470),(12,819742003264167969),(15,287234128969202276123042660383),(16,1414163272303001611),(19,12214255649),(20,842260001467932702),(21,1277980),(22,7718436919),(23,47758325767883441664434204),(25,282267860447734166629275320337),(26,1040451373172523039),(27,114861826256148861196664888),(28,282284484801062853663699378216),(31,2877845206683120386054),(32,10671497359),(33,69823546729544850863652978),(35,13892845727),(36,102816619053134),(38,39050494451541859108208262753091543066),(39,3910907925651811024902),(40,1058472920656330783),(42,3911169165216524091398),(43,1824012830639841356),(44,86871888511009),(45,12215099446),(46,55010257254984293466497050),(47,134152365236338),(48,4193041049794674066333392229848536215326482511),(49,14698127474),(50,123615579906890551015989263),(51,7637672708778065272974),(52,222653386407942),(53,14429905010),(54,3959881760),(55,102815948292238),(56,14429650968),(65,1040432130981879922),(66,11409670193),(68,12550774955),(69,846779545558401138),(70,508966135547691040),(71,102266795655222),(74,224852409663494),(80,25993897523210070901473286),(85,86871888756769),(88,129205234262170),(92,1753174),(93,1396163716932059167),(94,15503646887),(95,85772108693537),(96,129208120197234),(97,127005874413600),(98,2312449737668424247267662166745110),(99,981886980864598043),(100,129205167079578),(101,932345738648887327),(102,767579045237236939775961128998),(103,10551947481160811274251),(104,129205166882958),(106,68613440133636077340803186),(107,7969961828125513089181),(108,124259512541298),(109,986406528108871734),(110,1824012830304206920),(114,1837523629186318408),(118,12282282041),(119,27202970916779489044283398),(120,10671595670),(121,990910679170097297),(124,213857293385734),(128,100617260679225),(130,118209782210674),(132,62569475050789542951002254),(133,517967839459205205),(134,267897818497450872452845131512372643123698294908338182),(135,12349530281),(136,1396163716931960857),(137,12282306727),(138,216056316641286),(139,940931148091872750460773826594),(140,14429708445),(141,819738698756538390),(142,8486488680432690905202),(143,93695994163116321169399833),(147,517976086736068650),(149,8523359635189951357043),(151,30226576990133590396829724),(152,1288047087694594062),(153,1288047087694561294),(154,1288046537603203086),(155,11812552846),(156,118209782366374),(157,931000430673260010152024014902),(163,34156176172663297475412002),(164,1058456975590146147),(166,70730646931632084994351118),(169,14942272545964605792262),(170,4317047079934143823906),(172,6751778579393078878234),(173,10671595673),(174,120960977199218),(176,4026990640),(177,391843957598060575),(178,1666395089549090871),(179,3210003715041821712398),(181,120960775880785),(182,1035907085977788447),(187,15503532199),(188,14905419600110310195234),(191,954878582408495218),(193,14228750536),(194,1396207697464320022),(195,12081004712),(199,1765440743427858438),(200,1324114368224616454),(202,127005875413142),(203,819741997626818590),(205,8670811983992618975386),(206,102265050824736),(207,7626473247218318473808636507652130),(210,14351814606019314769930),(212,517946396431958042),(213,119309226369078),(214,569518312424578215683681878046),(215,96218677321870),(218,14351832620417824284678),(219,127005875159182),(221,69822365984779753204473971),(222,4206118886174890213382),(223,127008761127078),(224,1908873),(227,222853085496281290389990891535),(228,175925887426592),(229,129207784521915),(230,12416589856),(232,15503999159),(233,15772115115),(234,4243228573493239406624),(235,4169414571203462914082),(236,69823841746828046554751146),(239,15503646819),(240,14020939676883748233242),(241,1441184320109928477),(243,684626315781218328),(244,11879653521),(245,17780452833154253255857309269333631002),(246,13893189777),(247,14564294809),(249,13892722831),(250,30226244908204568443682832),(251,15053052125886106181711),(252,579421832738645061460455710750),(253,63145794013753892736008866295638859810),(254,1040451374515961887),(255,62868385780973069826007071),(256,11476983951),(258,34456378341592112562257926),(259,12214255644),(260,14698561693),(263,55010072661427373574668305),(266,19109721492803252088469610600157429766),(268,6862891420187701469210),(269,62126165319697),(272,517290348698283448438140895709578888904738),(273,87421509443607),(276,940869190163957114404801576988),(277,129208119910514),(278,1378164162030895155),(279,940943845724080294948726726754),(280,118209849516213),(281,100617462112370),(283,522480784801194034),(284,12148170866),(286,7708226869974783712655228723920930),(287,12282388594),(288,12550824050),(292,1058472920253874290),(293,981886983817388059),(294,62126366646289),(295,270248416054075421),(296,50583642456090),(297,11806735941478715457568),(298,115461137539186),(299,14429937823),(300,113813010899089),(301,819734304602423328),(302,508963388647727129),(304,11806970151753713795104),(307,8634058098081557733406),(309,711647909988532254),(312,990912328974418034),(313,108206793631063079668613158),(314,128655344058510),(315,62129588371516),(316,61484056442545548688442607980019204146),(323,932333094333259921),(324,129205167063182),(327,10671595665),(329,986402131404865678),(331,11806753963575886675998),(334,842274297670320242),(335,11409866894),(337,470998320466051795553780915749505871372314),(338,96716242537194053393661974),(340,1747451634222645280),(342,116560917356658),(343,6937153602761295863205643621220374),(344,4243016879569996300310),(345,18136064266755552825303066),(346,175933739204640),(347,4243016880121228558358),(349,14228791441),(351,1040432121384263706),(361,277331515939561726010775109666),(362,927825091356991543),(363,13208692997978871095366),(364,481935193209544730),(366,8671010166016663019551),(371,100616455241842),(372,126034722966855094764986394),(373,846853145309220564802562342919),(376,70730683554865774146175009),(379,121510733422799),(382,51509653890049997393332488773183012898),(383,12215115830),(385,130872677081337733121826838),(386,508965587872505898),(387,986407079609893021),(388,463918595677175822),(389,59485062437019639940397353020015870024),(390,175925820104729),(392,986406526230118514),(393,103371644007149794470060087),(394,968388832742522994),(395,8523220016995036815386),(396,986406528176308338),(398,111829918476949987696984103),(399,128653464543262),(402,62568774074514735678816272),(403,450642212826580781818586660874),(404,62129588420650),(408,10671571089),(409,4243021385370123370522),(411,1558296054712582170),(413,986407629835854027),(415,14832001084),(417,14832853192),(418,129207784415402),(419,69823066965558152855208080),(422,963872585039945786),(423,11806844050964147191840),(424,47521746761534239977301491585189666840),(426,85769625231420),(427,103916399558813),(428,55616786528941771532173456),(429,63225878470678),(430,12415631392),(432,11812552870),(433,1040445325658169459),(436,4243233072146943696927),(437,460562359671187540424050270239),(438,13872987458213014601758),(439,63779258458189),(440,837769593967280186),(442,842274846687944858),(445,71946777681972486200700469567958466566),(448,16375832690),(449,8523382166934332252302),(450,981871590655082529),(452,1058466322848104590),(453,8006805749185011523600),(455,819738702582046743),(456,12148154512),(457,120410819068061),(458,63229502775356),(459,10671538321),(462,121510733488343),(463,1053921485226065969),(467,17594266632214),(468,111228038241921779687350330),(472,1053962723153625202),(473,1441184320109912089),(476,1441254147554672672),(480,13873563895874768879689),(490,767579347320991775760293568543),(491,113652604369893078814294049),(493,1035948325181448397),(494,11806627855084101566494),(495,103371201042077302919839766),(496,6899870500374049988638),(497,134152364900435),(505,83566574952471),(507,916177787583101432530488442964),(508,1522279351986061395),(510,12282405017),(513,120410819158130),(518,14430134386),(519,14698569842),(520,12282224797),(522,471006293420127573605149673973784644960262),(525,100615985512601),(527,1612415116274950179),(528,109412029935226482185691215),(529,124259109585010),(534,124258908258418),(541,8523287577596651708530),(542,1396172513025007638),(543,1630431714076123171),(544,1558296054712647754),(546,63779258589243),(547,1540278906820018198),(548,1540279456911474710),(549,1558295504352788506),(551,245138424829987260424484356106),(565,13577312604388730839117),(567,968391028141899890),(571,1058466322848104562),(579,14698537165),(581,17594266599438),(583,7718240312),(584,10551803340134145040406),(586,102815746965618),(588,981863889644036125),(591,481935193746874447),(596,11806753963569981030430),(598,129208120172751),(607,108207347321666798088405022),(608,30790016974870),(609,1058448728514576498),(610,1035946125620854898),(611,15168135282),(612,62678270173213),(613,108207347285611608764243998),(617,47832447205401),(618,413),(620,174),(626,194620672491619),(627,194621209362531),(629,129208120270962),(630,15705358563),(631,15436898419),(632,15705333875),(635,819742003263963166),(648,10469253151),(657,508954591950872609),(661,927825092095434830),(665,128657558978711),(690,15906472108),(691,11141234737),(699,1666451723256750181),(705,124808731189362),(707,134155586650226),(708,134154512908402),(709,86871888822305),(711,86871620321313),(714,128658296356969),(725,427413596501821669292185780421404146368552),(737,432),(739,7785349176),(742,14315123789751604543522),(743,282280554242613596177798856738),(746,63228496011351),(747,828762947891413043),(749,63779258597480),(750,3514655),(751,3547451),(753,4026982432),(756,1414180314733232159),(757,13577857567431432994846),(758,3288653839),(763,32040223802813787805122570),(764,3547423),(765,14499591230488700059682),(766,13208904686951492796474),(770,12617998506),(771,3186983),(774,3514715),(778,103367400792108542871592982),(779,108203104115611853010952271),(780,127008090284239),(781,3186995),(784,1441182670305615901),(787,15168397426),(788,420),(792,32989308665882),(794,3959873568),(800,416),(801,1017933926604423282),(802,428),(803,3547457),(806,424),(810,15089945614031377539106),(811,10551929453568162258970),(813,12683968544),(814,238048227295280),(815,396364600662482975),(816,124259042738290),(819,1504253408134668358),(820,3514703),(821,101167351980146),(822,2176968032515577339926),(828,1612350795918622790),(831,3959816224),(832,3416411),(833,116009215451293),(835,11437373169657520209951),(840,3948067152569081397327),(843,4026990624),(846,14161477815),(847,62129588469840),(848,63779392733266),(850,63779258556504),(851,986407080079966322),(854,7718273084),(856,3416427),(857,6567554351181762887706),(858,3481963),(859,3691380768),(865,120410080764018),(867,62129588273200),(868,203417369329714),(869,1053944579131490446),(870,3449203),(872,113652604369893079082917949),(874,4026925088),(875,120960977182834),(877,32989308600346),(880,126451555434552),(883,62129319903288),(884,7453326878972119457846),(886,7505070978810781734718419558088734),(887,103366643630194),(888,1657386792259280973),(889,79172689879056),(890,846820508149126327687409426454),(891,87971601817753),(892,6980042808),(894,846820507706404471567714803734),(897,124256894992498),(898,409845160357371918),(926,846779546565165170),(927,986407080079573106),(934,16375799922),(937,101167351930994),(941,1540347076876484630),(953,995410978652020850),(958,11812520078),(964,124259512279154),(966,1035948325248549047),(971,21475270688),(972,12215058489),(974,87421443293329),(975,12550856816),(990,15503655095),(997,15167873138),(1005,103366643654770),(1006,70730646931632093517963423),(1011,70730646877534465519370282),(1013,990912328974811250),(1014,7261682063566961941832633420562511),(1015,1040432130981847154),(1016,571992983282041853086264336499),(1017,15503646777),(1018,1441278886632980512),(1020,846779546565034098),(1026,7018293144695921463842028973703194),(1033,126037084249175721389563930),(1037,124259243876466),(1040,129208119681138),(1041,124257364795506),(1042,100616455315570),(1044,196819561537571),(1047,118207903113366),(1048,175925820325920),(1049,3383655),(1052,517946396499173398),(1057,69521277926230652866912298),(1058,10551803340134145040398),(1059,4462667441652123926058495919726737),(1061,129207784399023),(1062,287),(1063,17044175241230),(1064,70729761325728686972256298),(1065,120960977658043),(1067,1693417239149863000),(1068,8486484160886587252763),(1070,13208386732862775025702),(1073,2332724718724998253256490438705158),(1076,10551893411576601034759),(1079,70730683775565250262589585),(1080,33853022344527157685223464),(1083,3481959),(1084,100616455323807),(1085,1058470169796796570),(1101,1035945575932575886),(1102,129758144512043),(1108,100066027577372),(1110,1630414673122517090),(1111,101167352135703),(1116,127008761110703),(1117,100066161795102),(1119,113812742217870),(1121,34458075451054643992690728),(1122,1445719259778662482),(1123,170427993702438),(1125,175925820325936),(1130,1053962173465280654),(1136,932341340871843994),(1139,3481935),(1140,3449143),(1142,517963988148158493),(1144,8671005645374336917646),(1145,3416379),(1146,176475307655206),(1147,842272098311438490),(1156,1693416687648833561),(1157,517964540790104090),(1158,12765664862997775466522),(1164,13892837519),(1167,1040432131183337622),(1168,3416445),(1172,87971601793177),(1173,12550660249),(1174,981871589849776161),(1176,120411020517526),(1186,113810125045910),(1192,8486484121853924925523),(1193,3758489632),(1194,1035930179346415677),(1196,8043618185727237677083),(1197,1612350795918393382),(1198,8633787858466026315806),(1201,126456052400270),(1203,8486340030308973068315),(1206,3481969),(1208,12684992654),(1214,3039553),(1216,1053962723422486682),(1218,103366643867802),(1219,1657386792527716369),(1220,522468138336845856),(1221,522468138068213789),(1222,101167351095319),(1223,62126098219025),(1226,87971601817623),(1227,102816753819802),(1228,1058442131310518414),(1230,391843406298734618),(1234,1441281085924638752),(1236,3416435),(1237,1058466323049865370),(1239,116009215451290),(1240,111833681806401304906842142),(1241,1693415589211209784),(1244,120410953302203),(1247,842269349196734606),(1253,63779258589244),(1255,1711429987989159996),(1256,129207382008015),(1257,14765744330),(1259,282280554353321082217820389410),(1260,2312474499490454489182211777249312),(1261,1035946125889749142),(1263,118210788810902),(1265,3449191),(1269,486447589735653418),(1271,708167596824432720079648669710),(1272,104576031409769848825667615),(1277,118761685475478),(1279,12416557208),(1281,102264782405689),(1284,1693417237404647449),(1285,463919145969901590),(1287,8043708259925788049435),(1290,102266795671609),(1292,1035928531555958934),(1294,113647513257681569198833694),(1297,960756330244685100811729256480),(1298,175925820317728),(1300,86871082672158),(1301,62126433763345),(1303,12483526717),(1304,12618036865563303231567),(1306,1040432681274695833),(1308,1035941171509780551),(1309,12322888959833724805134),(1312,30225285546889652440727562),(1313,824254950418817166),(1314,87971601793169),(1320,6368939089060312379133258705018920),(1323,86871619608606),(1324,968374537144442910),(1325,968374535332282392),(1329,711652309981650974),(1335,2028466291749516060052333485178886),(1338,134702725243050),(1340,1040449725517127830),(1353,8634112154473641828406),(1356,47834259308566),(1359,16617195862012337906097615701350277143),(1361,102816619479190),(1362,86871083188257),(1363,118210050842790),(1364,990905730965176473),(1366,113647513257681019443019806),(1369,3514711),(1373,129207314800791),(1374,3547447),(1382,8486488679886492393677),(1385,8486466158589753508040),(1389,102816485294234),(1391,114861530175994157374840880),(1392,4243215057748501389391),(1404,93702598165047054264844328),(1409,12765628834200219279389),(1416,127000640020519),(1423,203417369460818),(1447,972895730301067417),(1449,990912325283471514),(1450,1040455770481934478),(1452,114363101438023),(1455,1630361895557636173),(1458,1711431087903563868),(1460,127008761258150),(1461,16443408573),(1463,8043744286519219970071),(1467,15772377293),(1468,932346290217803935),(1470,175929444229161),(1473,129207784661199),(1475,8486479672687237652682),(1480,118761685901513),(1481,1040445877025063113),(1483,10551929453568162258958),(1500,127008023109787),(1501,12618090910408166268950),(1507,124807925784691),(1508,1044962122311000233),(1509,12214255646),(1513,8670987648019868377263),(1516,1040428282691272873),(1517,66498447071048940483936400),(1522,128656685768782),(1528,113261912113209),(1539,1053941280395296874),(1544,11437499272096421175334),(1548,206715904393272),(1552,111829881506892948957519927),(1553,12349530278),(1559,126458401571015),(1562,120407261962393),(1569,1040455773099507878),(1572,14698143897),(1577,101716571013289),(1580,87421443293326),(1581,100615985504398),(1583,526977238139502632),(1603,1657386792527913008),(1608,12765628834750780792858),(1610,1058472916629209118),(1615,70730646931632093518160014),(1618,1058466322848276625),(1619,13208386729564038815782),(1630,100616052662414),(1638,129205234262191),(1639,968375087236792473),(1649,1693417239149862968),(1671,11437499272096421175318),(1675,927840490828922958),(1679,13872987473606244515896),(1686,1035926881885814886),(1688,11437373169657520111647),(1691,98967590600816),(1694,12550840477),(1698,1035914785915191329),(1700,14497276083),(1703,981883686357368922),(1711,127008761372879),(1713,896331460222980056011221336171),(1729,1053959970750283865),(1731,1035945572240769113),(1737,1414162721943052317),(1739,118210050850999),(1746,116010759012502),(1753,8671005662968670707854),(1755,203417369329699),(1758,282280554095039643588458012712),(1760,109412029908202684592807978),(1763,87421711728782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91e231846103e9 0x1c24131c86f09b1 0x162403d891e85df 0x18c42c884d9043e) (w 0x1c5407582d11396 0x98c0a88121125a 0x416e801305de 0xb760fe803502a2)) (q (w 0x1c24392804500cd 0x3ac1528d3085df 0x274090892d0032 0x2af432380b9004e) (w 0xdf2152c0150b86 0x96402280670212 0x1640a282ef054a 0x1440a781510242))) (q (q (w 0x401a81fd05ba 0xc446a400189b2 0x1f840ea87a6806b 0x369403e89aa80a3) (w 0x136455d8199123e 0x42604e82b680fb 0x12842598a2f0d59 0x127406f82be83fb)) (q (w 0x308a152c00103fa 0x6642a58203039a 0x73615284d91172 0x13941fb84130575) (w 0xdac34d867109be 0xb6c51786550e12 0x86c2c9845f0d9a 0xdc4314869712a6)))) (q (q (q (w 0x1f243d18a1503fa 0x11ec3e087790f76 0x141429b81cd0002 0xec42241fd8866) (w 0x84414a85dd0bee 0x23c32286db041a 0xccc3d687b50cfe 0x23e0158a2f01c2)) (q (w 0xfcc101c4731261 0x3414688390122 0x1440008537011e 0x14629b81cd03fa) (w 0xe9c2458107038d 0x1e8c50a809d033a 0x7f623d87790f76 0x23c006809d06b5))) (q (q (w 0x1e9c5f88108811f 0x14405c81fd011e 0x1460008537039a 0x23e27588210c85) (w 0x922084c28d0cd9 0x4028808f081e 0xd0c17b8b9280a3 0x144047c37713a6)) (q (w 0xd2400840518002 0xe2c26f83eb06a6 0xac2598151028a 0x1445bb81210296) (w 0xe4c15d40118002 0x7360f784df07d2 0x67a0fec4b30e4a 0x15ec085821b844a))))) (q (q (q (q (w 0x1b3426a86d30b26 0x2df42de81df0c52 0x1ab426a863d0dca 0x1cdc38f82d10b26) (w 0x14400a814f0172 0x73625981cc8217 0x51400881fd0216 0x2ddc0a5802b029e)) (q (w 0x1c22008c00100a2 0x42e01380191072 0x3341eb8b11003d 0x1b4c47485930796) (w 0x135431484df0d7a 0x1f2450a872503de 0x14dc23d87790f76 0x9c5bb814f028a))) (q (q (w 0x12cc00880150172 0x144000814b0056 0x1e6441c401f8242 0x274085801f039a) (w 0x2e40a28011004e 0x4840a5802b02a2 0x4028801516ee 0x52c01584b313a2)) (q (w 0xaa008c00100a2 0x4028814b00c6 0x1fcc34b40118022 0x13c40e8401f945e) (w 0xb3c15981e280a3 0x42e26a863d01c2 0x4220e6c0990265 0xbac0c841df813a)))) (q (q (q (w 0x19542e686710c0e 0x2acc0b0820d0422 0x1941d341e38c8a 0xd1c26c40658916) (w 0x896008805083fb 0x12bc258839d0085 0x12cc51787f48087 0x122a124c4d50c7a)) (q (w 0x160c018891f0122 0x22e406f849b0d96 0x92426c8199062e 0x66600082250022) (w 0x894031c06300b1 0x66609080010332 0xe9c3bc81c70f75 0x71e08388390916))) (q (q (w 0x2e2112ca2f0729 0x24404e83f30406 0x894006828d038e 0x135431e83b904c2) (w 0x664008800108f6 0x186c1168af8801b 0xb7c10885cd0c0e 0x285435b81c90f2e)) (q (w 0x14143e087790f46 0xee431488e9001a 0x71e0cc84d50c7a 0x1eb43bb824503d5) (w 0x69c070810b1b26 0x28bc34b86d51152 0x1cfa085c5c30bbe 0x2e404883f308e6)))))) (q (q (q (q (q (w 0x16c14681df0cda 0x18f413081c70216 0x44000800d09aa 0x139c456400d8332) (w 0x19406f869b093a 0x1141c14065874e 0x77e19d87ea838f 0x1e8c02d810b0f65)) (q (w 0x1f220f5c1990022 0x58a101c7c7072a 0x346af80b9142a 0x440cc81eb09e2) (w 0x2e40f5809d0212 0x4400684f11abe 0x186402181de8213 0x1c00d803e8087))) (q (q (w 0x276424583a70066 0xe943e087790f92 0x274146866d013a 0x4240f580430172) (w 0x310a006c00d0002 0x23a4066801b8312 0xa3427880b90c52 0x3ca019c015004e)) (q (w 0x1c24392837108be 0xac25980331072 0x5440a5814f051a 0x5405c809d0242) (w 0x440068199004e 0x400680630002 0x210c3f340018242 0xce167824e801b)))) (q (q (q (w 0x1a740c4828504e5 0x1052021c9db1b4a 0x138c13c40638646 0x58e3c680b88213) (w 0x15020cccccf0171 0x13a0e2c1c503ca 0x5c40ee801d000a 0x17740198491108a)) (q (w 0x3c0c740338c8a 0x21740e285fb0cf2 0x1cbc38f873309c6 0x175a007c7350e6e) (w 0xfb44ad86c90312 0x2b45a784570636 0x15740bc80570172 0x285450182990ab6))) (q (q (w 0x16bc2ed8797050a 0x18f436989e30d9a 0x1354314852508be 0x1de43e287c90d4a) (w 0x2e2027c5930f82 0x1c442b817900ae 0x63e39b871f0e66 0x16b410f80570331)) (q (w 0x1e0c2b4817914a2 0x79427c82d11032 0x77e3c382d2838b 0x106410f819f0331) (w 0x149442b8a511052 0xac02d81c503be 0x18a44f186d30066 0xa140d385c30bbe))))) (q (q (q (q (w 0x13e434b8295051a 0x16f40f286ad071a 0x164c16884d50dca 0x105c43840338cfe) (w 0x206427186a10782 0x7940c780330aae 0xa6c2de84f9071a 0x1b944f181a7052a)) (q (w 0x19fc34b86ad0da6 0xb442c984d50c52 0x126a019c001009e 0xfb4155818f867e) (w 0x1b342c986a10af6 0x231a0ccc0df0c52 0x274336418b8316 0xc420cfc8a90e82))) (q (q (w 0x4b406240a7814e 0x290c0c3412d8612 0xd20e2c4d91332 0x4c401ac031193e) (w 0xfe404a867083bf 0x47608e831083cb 0x5620f5c4ed0f11 0xcc035422585a2)) (q (w 0x5e40c6815280d7 0xb7c063821113b2 0x1f043bc87c50f7e 0x1adc512828d0392) (w 0x135431e879712b2 0x173410887c8845b 0x1adc0e481a505be 0x1e5c3e087790f46)))) (q (q (q (w 0xc9a124c4d50c7a 0x20c451286db0532 0xec12482d10cfe 0x135431e87970a6e) (w 0xcc1168131074e 0x403586450bba 0xdcc18a83c48493 0x24c392846f0306)) (q (w 0x24400b832d0f46 0x1ddc00e80a0802f 0x20c451286db0536 0x9241a7801705a2) (w 0xe9c0988031000a 0x191431e85dd045a 0x4219806b09aa 0x149403040178066))) (q (q (w 0x1f1419180c70bfa 0x135436986bd0f82 0x18a44f186451566 0x81452840618172) (w 0x1fec06282990136 0x39c33f88310ffe 0x107c03082d101d6 0x278c05c80330a6e)) (q (w 0x1e5c2e185df0c52 0x400b84d50c7a 0x1d4c501406184ca 0x152c2c340a1850a) (w 0x254c68f80850b22 0x1b4c44d823f0142 0xaa2042c03109aa 0x54c07c81790422))))))) (q (q (q (q (q (q (w 0x2e404281330136 0x18f43cb86450bba 0x3a426a87790f82 0x83416f86d48143) (w 0x2863df80c70142 0xa1414d87530e59 0x284099c0eb1062 0x18f40908061141e)) (q (w 0xcc000801709aa 0x278c19182d680c3 0x2861d380910c52 0x1f1405080850f75) (w 0x2e432285dd0262 0x5c0198061044a 0x6340de40618002 0x195c698868701d2))) (q (q (w 0x1f143df87a3142a 0x1b6a042c0330002 0x25643d686311b7a 0x19fc4188a250532) (w 0x1e5c030808505a2 0x18a431e85dd11d2 0x5c05c84d50c8a 0x128c0f240178066)) (q (w 0xec1b28c910896 0x177409880050c1a 0x1f22030c3a70c8a 0xf404ac09503ee) (w 0x1a441b2849f0612 0x60e07487790f82 0x1c242a1835f04b1 0x83410882131482)))) (q (q (q (w 0x31c2ab8c8709b2 0x4840748183141e 0x1e5c3df87c10d7a 0x252063c4d50c7a) (w 0x1f0434880cf093e 0xd43dd40958ef2 0xe9c098809b012a 0x1f143df87c7018e)) (q (w 0xd632285dd0172 0x56426a863d0265 0x1904358803505a2 0x5c019800100d6) (w 0x10f44eb826c806b 0x6f40c585cc80d7 0x3a40358099034a 0x5a418a80d680d7))) (q (q (w 0x24c1a7872508e6 0x1ac1d380610122 0x1e5c0e48a2f05be 0x1f143df87a3142a) (w 0x18a447487c10ef2 0x426a863d04c2 0xcc2198035002e 0x1ae512895880c3)) (q (w 0x1401f83510f55 0x4c41598173003a 0x83c1d386310db6 0x20c43cc80b700d6) (w 0x1774219806105a2 0x135431e82610c8a 0x212002c035002e 0x195c02d401d8f2e))))) (q (q (q (q (w 0x2e400e810b00d6 0x17744748261000a 0x135432286290c7a 0x672002c017006a) (w 0xc440568a030966 0xb84511401784e2 0x127407c80ef0942 0x3141af80230136)) (q (w 0x1b9431e847b025a 0x7aa00ec0df09aa 0x2e400e87bb08ee 0xcc00280df002e) (w 0x43e287790f82 0x76018811c802f 0x1f140508db30f75 0x24400e80b90062))) (q (q (w 0xe9c32285dd0262 0x1c246b187ba803b 0x195402983cb03ee 0x321c34f859b0416) (w 0x1f242ab85250bb6 0x4c400e87c709b2 0x17743588797002e 0x1914320863d0d7a)) (q (w 0x1f04002803309aa 0x5e00087c50ef2 0x206200ec0df0631 0x3144038a510072) (w 0x170c2ef8697034e 0x8e31489e3083e 0xd627d84f90b79 0x994011898d14a1)))) (q (q (q (w 0xa142e185df034e 0x12cc03240238d2e 0x48406289671032 0x18a44f1841f08f6) (w 0x17340ed81868073 0x9fc0da81930466 0xe4048809b0502 0x11ec20f84d90046)) (q (w 0x18a44f1867f034e 0xa5414286410d62 0x135437280350d2e 0x211c0f7402385a2) (w 0x93438582bb09be 0x5a424d87e90806 0xe63a387290966 0x16f42df838d025d))) (q (q (w 0x11241a084610b52 0x190c33083ed1532 0x122c018838909da 0xd43228ab308f6) (w 0x9fa01fc4d50dca 0xe401f8091047e 0x82c142829b0046 0x7405c867f0d2e)) (q (w 0xcc00080df01c2 0x7600b82d1000a 0x9140ee80351185 0x18c436d81a70dca) (w 0x7433f84d50d2e 0xcc132801705a2 0x18f441985fc802f 0x28bc35381c90636)))))) (q (q (q (q (q (w 0x9c427084b3073a 0xcc002800101b2 0x7606f80170f46 0x23a416f843d13ad) (w 0x27431486970982 0x1f04019801d0172 0x1e8c00087c50ef2 0xe9c00ec017142a)) (q (w 0x1cfc23987248047 0xcc01180910126 0x8e00b87a3000a 0x74011899d0171) (w 0x29a00ec0170f46 0x1a5c06d82b301be 0x289402d402385a2 0x135431e80e1033e))) (q (q (w 0x1a5c3cc80230172 0x1400b801d05a2 0xa546de40058066 0x1415986310db6) (w 0x1a5c0d386e5006a 0x74168867f09aa 0x9540c340058066 0x760188130802f)) (q (w 0xc8c30a809b0829 0x1834559866915c2 0xb4411440238c8a 0x118442c86150f7e) (w 0x48c50786f508c6 0x1b940a580b90242 0x15dc3228ab309aa 0xce00a86290d9a)))) (q (q (q (w 0x205c16885930099 0x1f143ff895113e2 0x54322860d0172 0xe600080050066) (w 0x118c01fc46103f5 0x200c2c986a519c6 0x2e420f80390046 0x135437286d30d7a)) (q (w 0x18a4366857713c6 0xe60008005002a 0x14942ed8b7d0435 0x1fa42c986c90946) (w 0x1f943bd83f51216 0xcc01c87bb0fbe 0x1354369863d0172 0x1400a86290d9a))) (q (q (w 0x51419240338002 0xe6125814f02a2 0x1a941eb855b048d 0x149416885930b7a) (w 0xe4075804d9006 0x1af40a880b910b2 0x15dc26a86e50da6 0x5400086290d9a)) (q (w 0xe601983a5000a 0xf944868b5903fd 0x5405c816d0ffe 0xf945c380f280a7) (w 0x137a030c7090e4a 0x4842c783e5170e 0xf5a032c015028a 0xf9455286f30a4a))))) (q (q (q (q (w 0x1945548ad30796 0x54400a81450242 0x242c48684a106be 0x1b4c35e80150172) (w 0x196322860d09aa 0x14c032804d0f7d 0x15dc01983a50072 0x1b4c372860d0d9a)) (q (w 0x135432286290d7a 0x54400080150172 0x118c5374033800a 0x4a401e803b1416) (w 0x5405c844b0612 0x2a642318a9e8073 0x128c01c84811462 0x19143068ab3094a))) (q (q (w 0x13600a80b90646 0x32441b286670071 0xe600a80b90646 0xc6c33c80450291) (w 0x256a029c3c3078a 0x10dc09a8a6f000e 0x321a003c43908c6 0x215c37385b505ea)) (q (w 0x5429180b880cb 0xa542ce803680d7 0xbd42da8570806f 0x118c29686f90b5a) (w 0x129425180370442 0xb442f4821f0d66 0x1af436986e50bbe 0x13542e188190c7a)))) (q (q (q (w 0x201c3c187ff10b2 0x400a80b90f8a 0x111a042c0050066 0x25619183090912) (w 0x3ac04a8325141d 0x2e40a28123024a 0xcc02c814f02a2 0x191455980850242)) (q (w 0x28ea04ac005002a 0xd9c094809b021a 0x19a420f80391416 0x18a44f186450c1a) (w 0x17a201cc0150172 0x134053c2d105d2 0x1fa43e48787101e 0x2542e185df0c82))) (q (q (w 0x2b60028033010a 0x1bc41b380070071 0x135435e80150172 0x278c29288290bba) (w 0x183419b82510c52 0x29c3dd40078c8a 0x170c2ef8641000e 0x140198085012a)) (q (w 0x882003c0ad0002 0x1eec23182d1006e 0x1294251804d00ca 0x1af431e80b9000e) (w 0x25426a86e50da6 0x21405685251052 0x1400a862913c6 0x13e43688034800f)))))))) (q (q (q (q (q (q (q (w 0x2b4003803989f6 0x135437286d30d7a 0x14c2764007810a 0x1841f284b90cc2) (w 0x197c461404d8e12 0x78401b832108c6 0xb445be85e903ae 0xcdc1f6835f009a)) (q (w 0x1b94369863d04a2 0x177c322860d09aa 0x278c29288290b86 0x16d41eb404d8c52) (w 0x19423181f50ade 0x2e402684a50946 0x1b4c35e814f02a2 0x14941d2801509aa))) (q (q (w 0x25400380130072 0x214090803300b2 0x135437286d30d7a 0x4ba003c001000a) (w 0x1bc450581d708c2 0x1af400a80b900d6 0x283a01cc52509aa 0x4840918039050e)) (q (w 0x1fec3bf814b028a 0xe60a7872d0f7e 0x75c097841900c9 0x1b4c35e806b0de2) (w 0x2862026c52509aa 0x11409a89ef0122 0x1343ef80670062 0xb4401c8631043e)))) (q (q (q (w 0x1fec496872d1006 0x177400387bf0efe 0x400a81450c8a 0xcc02c814f0296) (w 0x1e04280050242 0x111c01d846310c5 0xc8c09a8a0b10d2 0x48c3ad849a8067)) (q (w 0xe600a80b901be 0xe40cc855d089d 0x12cc5be80370b7a 0x1f9440c82d101ce) (w 0x2e409087c512ce 0x1b94369863d000e 0x543228ab309aa 0xe62c98001000a))) (q (q (w 0x28ec22f83cb060d 0x5405c81451416 0x118c23082288077 0x1fa43dd86a505a2) (w 0x49401c803b0fc2 0x1b9423d80b90246 0x54322866909aa 0x1c002814b0056)) (q (w 0x227440b40398b26 0x16f41ca86db0aaa 0x1b943e2881905a2 0x164c00084ef09aa) (w 0xfc352403b8072 0x1f043e48d1f00d6 0x135437286d30d7a 0x2e431489e3083e))))) (q (q (q (q (w 0x14ec40e403f802a 0xcc094854f0612 0x1341c685550386 0xd435685bd0db6) (w 0x2e420f803f05a2 0x177426a86e508f6 0x18a44f186451566 0x1c002814b002a)) (q (w 0xe42c9800109de 0x11840a340338076 0x1a942ed829508c6 0x1dec5be852519c6) (w 0xec01987e90f76 0x1b4c31e80b90b26 0x1b5c002801509aa 0x140a5802b0966))) (q (q (w 0x2b340f74033800e 0x5b46a283e501e6 0x52c01584b3002a 0x111438a40398242) (w 0x1cda01dcaa50e12 0x2b3422f81ef10ae 0x164c01d83e5060e 0x1b4c0a284ef1706)) (q (w 0x1b5c015801509aa 0xac25980330072 0x52c0a880010242 0x160038005029e) (w 0x1312003c03d0399 0xca43c240338166 0xfca01cc17102ea 0x14ac4d9403b88e6)))) (q (q (q (w 0xfe3f487e505aa 0x1f143df86150f75 0x1f2412e8724808b 0x15461040538f8a) (w 0xa4408f4055813e 0xc742d740618e5a 0x19611385931822 0x1052029c34d00a5)) (q (w 0x1145708323013e 0x2acc33487bf0f76 0x592022c6450c1a 0xc4a033c7c512a2) (w 0x9a45dd40858a4a 0x139434c8057091e 0x164c2ea836f046e 0x191455987c90f7e))) (q (q (w 0x29e0e784d8812b 0x1362056c21709b1 0x2f6426c40b3835e 0x31662984d8816f) (w 0x1362063cbd309b1 0x1f7426c40d796f2 0x36e6b184d881b3 0x1362070cca509b1)) (q (w 0x333426c40e7937e 0x3ae43d84d881d3 0x1362077c7f109b1 0x2f2426c40f991c2) (w 0x43651a84d88217 0x136208ec4c309b1 0x212c26c411f8fde 0x4960cd84d88243)))))) (q (q (q (q (q (w 0x1362096c1d909b1 0x6ec26c412f96aa 0x4d61f084d88267 0x13620a3c30309b1) (w 0x23c426c40d581aa 0x20e04184d88293 0x2e20a7c1c709b1 0x3d45a94151802a)) (q (w 0x16441f1844882b3 0x134c5048097043e 0x135436980b91b06 0x59639a86451566) (w 0x8820b4c145008d 0x3d41c441718b3a 0x1b43af41759232 0x1b613280051176))) (q (q (w 0xdc0aa846b0441 0x1b4c10881d7143a 0x118c4b689210c7a 0x190426a816108c2) (w 0x1d6429286e70c9a 0x556168876d0ed2 0x54413288bb0ee2 0x1b6002875f00da)) (q (w 0x20c40c1c28f0e11 0x1adc34b8213145e 0x18f413283b9051a 0x361a0c5c06d09aa) (w 0x1b4c55e86cd00ca 0x13542e186290dc2 0x99461a879900a6 0x1b40c58015028a)))) (q (q (q (w 0x1b40b4818a831b 0x1943bc80448327 0x170c55e84d50da6 0x15dc03386290d9a) (w 0x6340c986290d9a 0xa340c58151002a 0x5d407080be808b 0xb44378817080cb)) (q (w 0x1b9c671846109f6 0x1af431e828d010a 0xc4c26a86e50da6 0x278c20f86451566) (w 0xdc0f140678c52 0x1ccc16880970222 0x1ac20f8067100e 0x2acc4f1803f0626))) (q (q (w 0x18f436986e5157a 0x13542e186450c52 0x11ec61a805300ca 0x62c0a88015028a) (w 0x196022828d00da 0x338c09e85910701 0x19a042c0090146 0x14c01f831300d6)) (q (w 0x54400a8145010a 0x114146806d0316 0x191455984d50da6 0x129406e403f8326) (w 0x83408b81790946 0x2df4465803700d6 0x20643ff87e505a2 0xfc3e28783100e))))) (q (q (q (q (w 0x135431e86d30dca 0xa340c580650326 0x14e0518396807f 0x24404b879d0e49) (w 0x1df4384818904de 0x2af44a9820b0426 0x13d42bd40658b86 0x104384406789f6)) (q (w 0x1964a980650426 0x1b61458093028d 0x752042c21312a5 0x4429b875f0ed2) (w 0x60c5174093807e 0x1adc34b80a38426 0x3761328a150f92 0x24c08c8a2f0bc5))) (q (q (w 0x38403280b881c3 0x1f241328a150126 0x57c259815880cb 0x68c0b782fc8127) (w 0x254c60882cd0596 0x19c2e18abd0d2e 0xa3411386290d9a 0xfc282806500cf)) (q (w 0x17ec166802080cb 0x3340c88609022a 0x2af404f852f0b2e 0x130437c85c711e6) (w 0x8611386410b86 0x844d484390d91 0x22ec0a886410982 0x89c3b4875904ca)))) (q (q (q (w 0x1414010c7710ebe 0x46032803f0022 0x141429b80930129 0x19400887c102a2) (w 0x3fc04a409f807e 0x1d0c0ab87090662 0x141429b87c1013e 0xfc032801102a2)) (q (w 0x37c1688630812b 0x89c14684c10446 0x4604a801100ca 0x302032c4990e95) (w 0xfc04ac4eb0c4e 0x143af40118022 0x27e07f8944807f 0x30606f80f50431))) (q (q (w 0x4fc04880df0561 0xf72066c1450282 0x30411140e185a2 0x141403340c19a1e) (w 0x18437b806480cf 0x24a2030c151028a 0x14f402a40f5828a 0x6a4158890d004a)) (q (w 0x36dc61086450c1a 0x18a4366815107ea 0x88c07a811a804b 0x994030802501be) (w 0x9611385c3157a 0x3740228067007d 0x154033804480ab 0x1414000802080ab))))))) (q (q (q (q (q (q (w 0x1b1a000c055008a 0xbcc22f84a102d6 0x994101837116ca 0x15426a86e5028a) (w 0x863e480110f8e 0x141414680c10049 0x1042e18abd008a 0x8402a8001019a)) (q (w 0x1adc05181c88003 0x135431e80050ebe 0x61413a40218f92 0xe5c02080258122) (w 0x1eec4c387090083 0x155c1328a15008e 0x1af455e80110f8e 0x1f2401f84d50b86))) (q (q (w 0x1dc2010c021028a 0x1b5c13340458012 0x18631a802080ab 0x3162023c15f008d) (w 0x9648c8011004a 0x15c072852d0df1 0x5e420e8c5f16be 0x141410689cb0caa)) (q (w 0x2df41688037139e 0x1d643b481550952 0x1445d87710ede 0x2484358802104ca) (w 0x1354369863d0c82 0x15e008806102a2 0x18f44658053073d 0x10402b405389aa)))) (q (q (q (w 0x10600885c3157a 0x882012c02500ad 0x1c2c380806b0956 0x58401a841d0426) (w 0x28bc13b89cb006e 0x14c020802502b6 0x8401c828d00ae 0x1b9436986bd0c7a)) (q (w 0x1842e18abd09aa 0x12840eb40258022 0x16443418588806b 0x130410f82d11396) (w 0x59402080bf132a 0x540a28001004a 0x184010828d00ae 0x602b80090022))) (q (q (w 0x10b2008c91904e9 0xbfa010c145135e 0x2bc0db40258002 0x106057809e8073) (w 0x2352029c10501b1 0x145e54057993e 0xff452b40618002 0x1dc40708aad038a)) (q (w 0x135436985c30c8e 0x19e03080050ebe 0x19c04fc1f301c1 0x143af85c30c8e) (w 0x83410885aa80cf 0x177c36986e5006e 0x1354168867f0c8e 0x1d7c3b887690b86))))) (q (q (q (q (w 0x14dc0008067000a 0x1c24501808480cf 0xc3401540858f92 0xc343a540a380e2) (w 0x226c1af890d0e5a 0x191c30680a30172 0x371c02085c30c8a 0xe5c042894501be)) (q (w 0x19c48c80af18b2 0x6c400b40a380c2 0x35c412807f13fe 0x2bc4a28c590146) (w 0x5e03080671232 0x215c251846303f5 0xfd42208593155a 0x5441af83770ece))) (q (q (w 0x1b4c35e87690eb2 0x143b684d50dca 0xd62033c6450c1a 0x2940438285021e) (w 0x2ac514858f0952 0x135431e806703da 0x9c0a280050ee2 0x32f2033c001002e)) (q (w 0x1d4c52b40879232 0x143b88155050a 0x9c043803f00ce 0x400b814502a2) (w 0x62404f8274802f 0x149432389e3194e 0x1db43b885c30c52 0x5c002875f0ede)))) (q (q (q (w 0xa6c62d800e80cf 0x1a5c36a81a7052a 0x278c3588a2f0406 0x246402386290c82) (w 0x5c030800100ce 0x82c1e580da801f 0xc7c34f86b104d6 0x190429282d10cfe)) (q (w 0x1d7c3b7876d0ee2 0x14a023c017000a 0x18400780470082 0x28a42f5400f802e) (w 0x137a020c7710a4a 0xce4617833d006a 0x1041f281f3117e 0x1d643b484d50d7a))) (q (q (w 0xfc002876d0ee2 0x3c0a2801502d2 0x143ae400f802e 0x3841fa88c4802f) (w 0x1d7c1b184e10ece 0x8ac0e8807d0b26 0x18425680b9000a 0x246401c4035801e)) (q (w 0xd6030800f006a 0x82c51481f30ef9 0x1dc418f82d1011a 0x18405e80050ebe) (w 0xd40088035001e 0xd60078061017a 0x15e4142865d0d9d 0x163c51484e1021a)))))) (q (q (q (q (q (w 0xd8c0e8859307ea 0x14115808f0ece 0x5440a28087007e 0x3c0008035004e) (w 0xb445148ade8073 0x1b941318297063e 0x13543b886470d7a 0x9c01f80050b86)) (q (w 0xe40078001006a 0x9c05e80390022 0x3e000800f006a 0x572008c001002d) (w 0x61a00bc40f0ee6 0x3c0fe819501de 0x15942a64035817a 0xd8418480a706be))) (q (q (w 0x19fc0c4820b0bda 0x1e3405c84bf16ee 0x1d7c3b6876309de 0x1843268877000a) (w 0x185c0b14039801e 0x1db43b180390ede 0x193443b80050ee2 0x18a01cc00f00c2)) (q (w 0x2e425f81ad0016 0xe43b38043055e 0x190434087690eb2 0x2acc326887711ce) (w 0x1db43b180610c8a 0xfe0028771001e 0xabc52d829b06d9 0x2acc01f80910072)))) (q (q (q (w 0x3c26a86450da6 0x79a01cc061000a 0x28bc01586d5061a 0x24c26a863d1892) (w 0x176a01fc039009e 0x149430b859317ca 0xe5a021c64d10ee 0x18401f8047815e)) (q (w 0x84c380403f8072 0x1c404289530766 0x1fc20882850836 0x2d44ed83970d3a) (w 0x170c323803900c2 0xea43e2404f801e 0x1052029c00f0f76 0x1854570895b0016))) (q (q (w 0x84c385870f0646 0x183455988e70cfe 0x21dc29288290c8a 0x2e1cb800f0c9a) (w 0xa6c4aa815b0e65 0x1c4c10989530daa 0x25b41cb80530016 0x14ac37e400b8c9a)) (q (w 0x361c37a40638fbe 0x18e1ef80630646 0x15dc00580910152 0x2acc366804f0172) (w 0x3c01f86450c52 0xe4004803900c2 0xe6002876c8017 0x1b9a019c00f0065))))) (q (q (q (q (w 0x1d4a01fca5714c6 0x2e401f8155050a 0x143af87710066 0x4601c80110016) (w 0xa143354033804a 0x2c2088a2f0d2e 0x1d7a005c0110066 0x14000875d0186)) (q (w 0x104400f40118016 0x2e00880250016 0x12fc1b6818901d9 0x135432686d310ee) (w 0x9c002800f002a 0x8f2008c0010016 0x248431e82f50946 0x55416881d712da))) (q (q (w 0x193432084d500d6 0x54402c8107009a 0x1d8c3b487590ebe 0x44002876d001e) (w 0xa8401a40118016 0x9c00a80a50f7a 0x242438e401f8002 0x140a882f5003e)) (q (w 0xb441f8823c803f 0x138400f85930af2 0x9c3ac815103a2 0x18f43b1806b0002) (w 0x135437286d30d7a 0x325431486cd0ebe 0x2c002800f0022 0x14fc2508054803f)))) (q (q (q (w 0xc7c16889cf09c2 0x14402c87bd037e 0x9c3b1875f017a 0x193435a876f0002) (w 0x3c00586411242 0x3e008801f000a 0x40058027008e 0x10441aa80648023)) (q (w 0x2fa00fc2d11892 0x25b4029801f0822 0x9c00780110c9a 0x1c2200fc0010016) (w 0xac03281570992 0x3c00f80170822 0x440058001004e 0x51405e88788023))) (q (q (w 0x2c013800f0022 0x600280450002 0xddc3614005854e 0xddc0e584ef0002) (w 0x474000400b8002 0x16541468c18801f 0x4626a86d30f66 0x416380811301)) (q (w 0x150c1af8292802f 0x1ec45cb85570062 0x1ad42e185f9024e 0x200fc0b90c9a) (w 0xb8c0004025846a 0xd60e980008067 0x201cc2410001 0x3ec000403f8206))))))))) (q (q (q (q (q (q (q (q (w 0x11e07e8000808b 0x2026c0f70001 0xb14000404f8582 0x14e161800080a3) (w 0x202ac2c70001 0x8ec00040618112 0x19e15c800080cb 0x2035c2e50001)) (q (w 0x24ac000407d857a 0x21e53a8000810b 0x2044c4950001 0x2a8c000408d8c0a) (w 0x24e0638000811f 0x2037c06f0001 0x1ba4000409f932e 0x29639e80008147))) (q (q (w 0x2053c29d0001 0x39c00040a99a7a 0x3066cb8000816b 0x2061c9850001) (w 0x22c00040c78fb6 0x33647b80008117 0x206bcaa70001 0x2c400040d981d2)) (q (w 0x32606480008163 0x206dc0eb0001 0x1e7c00040dd86ae 0x3963fc800081c3) (w 0x2073c9a50001 0x12400040e990a6 0x3ae14480008093 0x173a076c3750001)))) (q (q (q (w 0xa400040ef800a 0x3d621d80008053 0x207bc81b0001 0x49400040fb8242) (w 0x3fe411800081fb 0x2081c22f0001 0x4b40004105898e 0x43656d8000820f)) (q (w 0x2088c6ef0001 0x4cc000411584ae 0x4660958000822f 0x208dc3d50001) (w 0x354000411d826a 0x4864dc800081ab 0x2092c1490001 0x141bd400181a2))) (q (q (w 0x2ce0598186800b 0x3463da8a2b0e0d 0x1be086806f0165 0x2c7a095c4ed0c4d) (w 0x3b4060412d9526 0xb2402740c181ae 0x4ce0e487b481af 0x231c3d84135872a)) (q (w 0x49c3d8413f90ba 0x51e16480508283 0x1fa20a4c039009d 0x55640c88031b82) (w 0x200a0abc6b70eb9 0xfd404987df0fda 0x274068415989de 0x7409240d18916))))) (q (q (q (q (w 0x496026873a803b 0x24a0aecbe50fcd 0x191c073415f89de 0x4c2073c5c3051a) (w 0x182c04c85ed02a6 0xa3457c826d118e 0x2d204ccabd0bf2 0x2e441a140b583e6)) (q (w 0x3a609080e90676 0x1b4c090c8bb06d9 0x4400184d5003e 0x2e00581c301d2) (w 0xc16481f304b5 0x2e005808d12c6 0x14c16481c90259 0xfb4040863d0d9a))) (q (q (w 0xd44c084d50c52 0x36c00b401f8016 0x2e00584ef003e 0x7e25784030935) (w 0x4aa068c0d109ed 0x161a005c00b001e 0x13bc07d40db96d6 0x1db4093876e81d3)) (q (w 0xb2409a80108257 0x3a426a863d00a6 0x1ffc093880082a7 0xc45cb812c82c7) (w 0x177405c805707ea 0x4b631486cd0c8a 0x4220b4c0310e09 0x1b8404c845f0a4a)))) (q (q (q (w 0x4fc35b828d02de 0x61c0d080110282 0x54c10f802500f2 0x4c0958163025a) (w 0x170c55e80610386 0x18a4366864d10ee 0x200a04cc00b01d2 0x155c0aa410982c6)) (q (w 0x1ad40e18011001a 0x1d9a006c0e90c9a 0x1db43b787631b82 0x2c04c800c825b) (w 0x440a38134801b 0x3a400684d50c7a 0x2660518850801b 0x28e01881f301a1))) (q (q (w 0xb2407b80b900ae 0xd4276800d0222 0xb8417d41358016 0x2fc209fc05b0e82) (w 0x2af46988005000e 0x6243be4005813a 0x165cb80050062 0x2e400280990f55)) (q (w 0xdfc0e180f70026 0x19142ee8135006a 0x3401a84ed0b86 0xc7c4f540058016) (w 0x1e3b787630ece 0x14105865b0221 0x340058135000e 0x81a002c0350386)))))) (q (q (q (q (q (w 0x4c45cb8b6f01c6 0x19142ee80b90916 0x3400280888017 0x1d0458187a6800b) (w 0x363d5805b0f66 0x2663d981410f69 0x12095c12b0ee1 0x20bc05c4135807e)) (q (w 0xe9c32b809107e6 0x26432285dd01be 0x1409581c3006a 0x1ed204cc0350386) (w 0xc2a0a0c7b3072a 0xdbc1e085d50946 0x1d9c4ae852516ca 0x1db43b785930ee2))) (q (q (w 0x177443b81310ed2 0x191432686d30dca 0x258c01883a509aa 0x26400280df01d2) (w 0x27ec05c4099826a 0x191430685dd0546 0x37c0af83a70122 0xe9c05c83f308e6)) (q (w 0x1406f82a3001a 0x57c322860d0bba 0x1b4c09081350132 0x6cc1b0409989aa) (w 0x37c00e41218372 0x1d7200ec84d000a 0x77a00ec01d01ce 0x177427680f701be)))) (q (q (q (w 0x7b427b40e78c8a 0x1dbc18f854306be 0x193435a813501ce 0x7400281c30132) (w 0x177409884f681cf 0x258c322803103e6 0x39e073800501be 0x1407bc0770989)) (q (w 0x4fa04cc0e70132 0x170c1d38647013a 0x195c006413f8416 0x2e4322860d0bba) (w 0x13e06d804e828f 0x12fc0c4856702ad 0x1d8c13383090062 0x26405c81470eda))) (q (q (w 0x7409a864d10ee 0x1600280df01ce 0x162007c0e9001d 0x3a4002801d809a) (w 0x46c1ca4099801e 0xe0a880030256 0x164c00982c91395 0x2af400181c300a2)) (q (w 0x36e01380110b86 0x7cc016812702d9 0x2acc223831b11aa 0x424322809d07ea) (w 0x9c0a880110256 0x26406d802d8386 0x2ec37640e7800a 0x87c55e86cd0237))))) (q (q (q (q (w 0x39c02a85c30c52 0x14013815101b6 0x125c07940db8132 0x162c05581ef03da) (w 0x39e00a83db008a 0x258c0f9804d0155 0x26406d80e7005a 0x13b4082402d800a)) (q (w 0xb601680db8132 0x5c0e180030021 0x170c55e8005004e 0x422001c099005a) (w 0x4b4008815d06d2 0x193435a800502a2 0x5e0018099005a 0x70c02a821f0235))) (q (q (w 0x9c0a88003002e 0x1b342e18abd000a 0xa2001c0990c52 0x11401580ab0296) (w 0x1b1c1d687e4802f 0x62400885670086 0xa3451c80311a62 0x56404e8a99109e)) (q (w 0xc06f8017100a 0x19343068abd10ee 0x54400a86450b86 0x2640168005004e) (w 0x1db401480408007 0xe00180da800b 0x463b681f90ec5 0x57430a8369102d)))) (q (q (q (w 0x263c37f40178212 0xe3c09d838f012e 0xb626a86d30172 0xbe2020c13b0f69) (w 0x9b410f80530592 0x2143cc802d0082 0x13543238abd0da6 0xc19881150b86)) (q (w 0xb40238002805b 0x1060428002805b 0x10429980630041 0x32427686451566) (w 0x3e409e809100f2 0x51400181150172 0xe0018047005a 0x301c69b84211a2d))) (q (q (w 0x122010cd4f1a5a 0xb600183a501d2 0x1ffa020c03f001d 0x21dc40984cb0142) (w 0x8fc024864d0c82 0x3dc05282c90172 0x13bc02680590056 0xc020809309c2)) (q (w 0x3c06f802d006a 0x1ec1ae827a801f 0xb2406e82090226 0xb600180650186) (w 0x33404f869d031d 0x12403280c30592 0xb60168003074a 0x824089807b011d))))))) (q (q (q (q (q (q (w 0xb409580cb01ba 0x30c03280550386 0xc1d28049001e 0xa140878186805b) (w 0xb24019806b0d2e 0x15a020c0030186 0x8c4084812b02d2 0x19402a80cd0386)) (q (w 0xb240158697050a 0x124016800f0186 0x1060208003074a 0x7cc13e82a10b1d) (w 0x19c0c380570226 0x19402a4043802a 0xcc0358043008b 0x1af400280cb0186))) (q (q (w 0x3c016804109aa 0x3b4141402d8006 0xc03285330d3a 0xb4007898100c2) (w 0x1a5a020c003008a 0x18406040438202 0xf403440578006 0x90c01581790e0a)) (q (w 0x69c106802101ba 0x10c34b86d50226 0x177403080e1019e 0x193435a843f0c8a) (w 0xb240e1810902ba 0xf4401182148043 0x48c04d814d0896 0x54400b83f50252)))) (q (q (q (w 0x10fc322860d1566 0x4240ae864d0d6a 0x8431486cd0aee 0x1b342bb81c301c2) (w 0x14c27680ff0c52 0x13b407f80110006 0xc016804100ae 0x1140018065001e)) (q (w 0x8601f80178006 0x13401582e106a9 0x5c0e180210212 0x3c27687cb001e) (w 0x4c41354023802e 0x82c09b803103e6 0x35c32285dd0daa 0xb6011801701be))) (q (q (w 0xb4002804d0195 0xc26a86bd002e 0x2964008402d801e 0x4445783a68023) (w 0x170c32382f9050a 0x8c00b80df01ae 0xc0078021005a 0xac02680168023)) (q (w 0x1af400880050296 0xc032800f09aa 0x4c4018829e800b 0x13a008c6450bba) (w 0xc002823f0846 0x16011800f09da 0x2bc0a18201011d 0x19402a80050006))))) (q (q (q (q (w 0xe00280470006 0x502002c2b50ef9 0x170c323800f8392 0x5e02982c90192) (w 0x3a010c3950edd 0x53c5ed400f8592 0x12cc104840500ea 0x52c01740238006)) (q (w 0x121c011802d823a 0x8e0a28013074a 0xefc49681ff0041 0x4bc29081f30636) (w 0xc054818702ee 0xb400984f100c2 0x4c1d280530592 0x2e400b80c90046))) (q (q (w 0x32427880031abe 0x28c32380048047 0x103c0bf40058b86 0x11b40bf401f803e) (w 0x2352016c619081a 0x1605180050a2a 0x2e408282c90192 0x582016c053005a)) (q (w 0x1df42b381e90032 0xbe2ab85408033 0x1ad400c81f305e2 0x16406a81770c9a) (w 0x1384009801f005a 0x8c02982c9020a 0x660e180c90006 0xe7c38583050e1d)))) (q (q (q (w 0xa3400d8d30803f 0x5427880030042 0x2af416480c902a2 0x9c00980530b86) (w 0x3200ac019002e 0x183432383b10392 0xb2406486450b86 0x14c164819700a6)) (q (w 0x7a00bc019002a 0x3ba00dc7150206 0xbc0b9880b006e 0x84c00d80290d0e) (w 0x70c1468161041a 0x191c01381510592 0x1b9436985c3157a 0x32432686b509aa))) (q (q (w 0x61c0d0870309c2 0x18402980590066 0x6400a80170026 0xd0c24d401580aa) (w 0x5c00584f6802f 0x4bc5b4803103e6 0x20401a84f11abe 0x184012818702ee)) (q (w 0x352200bc003002a 0x1a1c1f980b908e6 0x1c006828d0982 0x183455e80811302) (w 0x87c00b86450b86 0x3601a80150386 0x7cc00bc0d30b1d 0x42c09781bf0382)))))) (q (q (q (q (q (w 0x9403c818702ee 0x13c4030800300e6 0x1a00cc145006a 0x2af404089810176) (w 0x54401380190b86 0xd40e1821f001a 0x3600a8039002a 0x1eac383821311d9)) (q (w 0x164c253898a8033 0x640b388bb0ece 0x6e16480dd0056 0x59c0e4897d1361) (w 0x6c0bd80fd00b6 0x26ac53c80b90026 0x4018821f03e6 0x1e404080b10592))) (q (q (w 0x63c00581968027 0x7c41b0851508ba 0xb240008031030e 0x1e408680810162) (w 0xc00a800d01f6 0x6c0f480b68037 0xc00080130096 0x142000c00d002a)) (q (w 0x191c006800f801e 0x2aa000c0010b86 0x1bc0c381f300d6 0x340008051021a) (w 0x1ac28880288027 0x43403781870096 0x4006801300a2 0x1cc03c80168027)))) (q (q (q (w 0x2dc062812103d2 0xc00081450026 0x2e2000c00d002a 0x4044401381a2) (w 0x38c16c4001801a 0x1ecc3d387ab0e82 0x129c4c4400d8eba 0x22ec3b385930e76)) (q (w 0x5e47a81c8802b 0x1d9c00dc4a71215 0x26741708140803f 0xfc00fc02b003e) (w 0xc6af80b9009a 0x406f803509e2 0x8e01f80008043 0x6ac003803b074d))) (q (q (w 0x37c03b807f08ae 0xd401080010386 0xa8c40240258046 0x183401180250172) (w 0x37c01086450bba 0xe12010c0350002 0xfc026802b0036 0x8400dc15101be)) (q (w 0xb8400240218002 0x1f2c01580b9006a 0x1f4063803f1772 0x1600180210002) (w 0x1c2e1806d0019 0x117428a847300e2 0x1f2c03b807f08ae 0x1f40e1803f018e))))) (q (q (q (q (w 0x1400180350002 0x51c00340258042 0x70c06f80250046 0x1600280350002) (w 0x8400280c700b1 0xa002c00100fa 0xe4417640079772 0xa7c1b081f303e2)) (q (w 0x25c445f821c8043 0x59c00c402581d6 0x2f1c012803103e6 0x5402e802102ee) (w 0xd1401580070172 0xfc02680d90592 0x1400080df0006 0x6603b89de800f))) (q (q (w 0x5406f8011178e 0x1402680070126 0x1e01182c90002 0x3aa005c0310015) (w 0x1c05c800b027e 0x8c06f82c9002a 0x1e06c8001009a 0x357c05c804d003d)) (q (w 0x13c400080df0006 0x1882005c023000e 0x134006802b051a 0x4c401881370416) (w 0x8c002800101be 0x170c32386450bba 0x492006c0070016 0x1dbc3b3876305b2)))) (q (q (q (w 0x1c011800b001a 0x2003c00101be 0x22fa003c0070036 0x8e404385870a2a) (w 0x2d40f9829f0166 0x2ee416480128017 0x409b808d0062 0xc00280070016)) (q (w 0x5240f882ec801b 0x134005800d0722 0xc00380050002 0x65c00c81468017) (w 0x2343e582c90a2a 0x254005800506c2 0x406f8003000e 0x8e4043805e801b))) (q (q (w 0x340f480ad030e 0x1c000803f000a 0x61c4b8808c8023 0x341c8829f02ee) (w 0xfc00580110096 0x7400280010006 0x41a000c0070002 0x744278803500ca)) (q (w 0x1e0018001000b 0x3d419a830f0559 0xb9c072809f030e 0x18402483a5014e) (w 0x47c05e823f0272 0x744003823f020e 0x142000c0030002 0x16444e5400780d6)))))))) (q (q (q (w 0x1e64078874d02ca 0x2417f811502b6 0x45c08882c9006a 0xbb4001800100c2) (w 0xc03081170222 0x62400b40098002 0xb240f8821f06c2 0x46404680c905fe)) (q (w 0xc0008009022a 0x135431e800e8017 0x2fa005c0090016 0x2c0a28a45010a) (w 0x2408a8119000e 0x2404480010006 0x261298132800f 0x240a2874d0279))) (q (w 0x97c19884d50c7a 0x60408b808b0592 0x4001800702fa 0x14003c001008e) (w 0x400380830006 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h23 h31 h32 h55 h59 h60 h61 h62 h67 h73 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4128,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1167,(R u73 Z2094 73),Z3493⟩,⟨(R u73 (R u65 Z452 65) 73),(R (R Z1392 u95 95) u123 123),Z2281,Z3735⟩,⟨Z660,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨(R u82 Z910 82),Z1905,Z2946,Z4002⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4162 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,(R u98 Z2148 98),Z3564⟩,⟨(R Z536 u9 9),Z1428,Z2329,Z3787⟩,⟨Z724,Z1754,(R (R Z2646 u119 119) u123 123),(R Z3922 u23 23)⟩,⟨Z970,(R u98 Z1950 98),(R (R Z3013 u124 124) u126 126),(R Z4031 u23 23)⟩⟩,⟨⟨Z334,(R u73 Z1280 73),Z2181,Z3616⟩,⟨Z588,(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3828⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨(R u82 Z1012 82),Z1997,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4057⟩⟩,⟨⟨Z392,(R u82 Z1334 82),(R u60 Z2226 60),Z3670⟩,⟨Z621,(R u62 (R u32 Z1516 32) 62),Z2488,Z3866⟩,⟨Z808,Z1854,Z2789,Z3967⟩,⟨(R u18 Z1083 18),(R u112 Z2042 112),Z3341,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4142,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1181 u95 95) u119 119),Z2102,Z3500⟩,⟨(R u73 Z488 73),(R u60 Z1398 60),Z2294,Z3741⟩,⟨Z675,(R u34 Z1719 34),Z2598,Z3902⟩,⟨Z917,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),Z4011⟩⟩,⟨⟨Z288,(R Z1256 u9 9),(R u98 Z2157 98),Z3575⟩,⟨Z544,Z1452,(R u62 Z2348 62),Z3793⟩,⟨Z729,Z1768,(R u60 Z2655 60),Z3928⟩,⟨(R u18 Z982 18),Z1960,(R u60 Z3087 60),Z4039⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u18 Z1297 18),(R Z2193 u59 59),Z3620⟩,⟨Z600,Z1500,(R u63 Z2402 63),Z3833⟩,⟨Z779,(R u98 Z1826 98),Z2736,Z3950⟩,⟨(R Z1044 u23 23),(R (R Z2010 u111 111) u119 119),Z3319,(R Z4061 u120 120)⟩⟩,⟨⟨Z403,Z1344,(R u60 Z2243 60),Z3686⟩,⟨Z633,(R (R Z1549 u96 96) u126 126),Z2513,Z3875⟩,⟨(R u112 Z816 112),Z1872,Z2872,Z3973⟩,⟨(R u82 Z1103 82),(R u112 Z2055 112),Z3432,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4146 u120 120),Z158,Z158⟩,(R u32 Z1200 32),(R Z2111 u97 97),Z3517⟩,⟨Z512,(R u60 Z1404 60),(R Z2302 u61 61),Z3756⟩,⟨Z715,(R u98 Z1737 98),(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨(R Z940 u23 23),(R u98 Z1936 98),Z2965,(R Z4022 u23 23)⟩⟩,⟨⟨Z300,(R u73 Z1264 73),Z2166,Z3591⟩,⟨(R u73 Z551 73),(R (R Z1469 u31 31) u61 61),(R u112 Z2357 112),Z3803⟩,⟨(R Z748 u31 31),Z1780,Z2670,Z3933⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4044⟩⟩,⟨⟨Z353,(R u18 Z1306 18),Z2200,Z3639⟩,⟨Z611,(R u62 (R u32 Z1504 32) 62),(R u128 (R u112 Z2475 112) 128),Z3854⟩,⟨(R u32 Z785 32),(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z1058,Z2017,Z3325,Z4083⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1367 u31 31) u59 59),(R u112 Z2254 112),Z3706⟩,⟨(R u73 Z645 73),(R u32 Z1618 32),(R (R Z2539 u81 81) u97 97),Z3880⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,(R (R Z2881 u55 55) u64 64),(R Z3977 u120 120)⟩,⟨(R u82 Z1113 82),Z2067,Z3462,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4154 u120 120),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1214,(R u34 Z2128 34),Z3546⟩,⟨Z529,(R u60 (R u32 Z1412 32) 60),(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨Z961,(R u98 Z1943 98),(R u62 Z2971 62),(R Z4027 u23 23)⟩⟩,⟨⟨Z309,(R u73 Z1271 73),Z2174,Z3596⟩,⟨Z572,Z1478,(R u112 Z2368 112),Z3813⟩,⟨Z752,(R (R Z1796 u67 67) u97 97),Z2706,Z3937⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),(R u62 Z3196 62),Z4051⟩⟩,⟨⟨Z382,(R u82 Z1323 82),(R Z2220 u123 123),Z3651⟩,⟨Z615,(R u32 Z1512 32),(R u112 Z2479 112),Z3861⟩,⟨(R u32 Z794 32),(R u98 Z1840 98),(R u62 Z2762 62),Z3961⟩,⟨(R (R Z1074 u69 69) u81 81),Z2030,Z3333,(R Z4095 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1381,(R u112 Z2267 112),Z3722⟩,⟨(R u73 Z651 73),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z3985⟩,⟨(R u82 Z1120 82),(R Z2088 u9 9),Z3467,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4129 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1177 u95 95) u119 119),Z2096,Z3495⟩,⟨(R u73 Z455 73),(R (R Z1393 u95 95) u123 123),Z2283,Z3737⟩,⟨(R u73 Z663 73),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3897⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z2958,Z4005⟩⟩,⟨⟨(R u1 Z212 1),Z1239,(R u98 Z2151 98),Z3570⟩,⟨(R u73 Z539 73),(R (R Z1442 u96 96) u124 124),(R u62 Z2335 62),Z3789⟩,⟨Z725,Z1763,Z2647,Z3923⟩,⟨(R u18 Z971 18),Z1955,(R (R Z3017 u124 124) u126 126),Z4034⟩⟩,⟨⟨Z335,Z1288,Z2183,Z3617⟩,⟨Z590,(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3829⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4058⟩⟩,⟨⟨Z398,Z1337,(R u60 Z2231 60),Z3680⟩,⟨Z622,Z1532,Z2499,Z3868⟩,⟨(R u112 Z810 112),Z1860,(R (R Z2801 u120 120) u126 126),Z3969⟩,⟨(R u18 Z1087 18),Z2044,Z3385,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u73 Z2103 73),Z3505⟩,⟨(R u73 Z492 73),(R u32 Z1400 32),(R Z2297 u61 61),Z3745⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),Z2604,Z3906⟩,⟨Z926,(R u34 Z1917 34),(R Z2962 u123 123),(R Z4017 u23 23)⟩⟩,⟨⟨Z289,(R Z1259 u9 9),(R u98 Z2160 98),Z3578⟩,⟨Z545,Z1453,(R u62 Z2349 62),Z3797⟩,⟨Z731,Z1770,(R u60 Z2656 60),Z3929⟩,⟨(R u18 Z985 18),Z1963,(R u60 Z3091 60),Z4040⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u18 Z1299 18),(R Z2195 u59 59),Z3632⟩,⟨Z605,(R u32 Z1501 32),(R Z2404 u48 48),Z3835⟩,⟨(R u32 Z780 32),(R u98 Z1827 98),Z2745,Z3951⟩,⟨(R Z1046 u23 23),Z2011,Z3321,Z4062⟩⟩,⟨⟨Z404,(R (R Z1363 u31 31) u59 59),(R Z2245 u48 48),Z3691⟩,⟨Z634,(R (R Z1550 u96 96) u126 126),Z2525,Z3876⟩,⟨(R u112 Z818 112),Z1874,Z2875,Z3974⟩,⟨(R u82 Z1107 82),(R Z2060 u120 120),Z3437,Z4111⟩⟩⟩,⟨⟨⟨⟨Z184,Z4147,Z184,Z184⟩,(R u32 Z1202 32),Z2117,Z3521⟩,⟨Z518,(R u32 Z1406 32),Z2307,Z3763⟩,⟨Z717,(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨Z948,(R u98 Z1937 98),(R u62 (R u60 Z2966 60) 62),(R Z4023 u23 23)⟩⟩,⟨⟨Z302,Z1265,Z2170,Z3593⟩,⟨(R u73 Z554 73),(R (R Z1470 u31 31) u61 61),(R u112 Z2359 112),Z3805⟩,⟨(R Z749 u31 31),Z1789,(R (R Z2695 u120 120) u124 124),Z3934⟩,⟨(R u82 Z999 82),(R Z1981 u55 55),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4045⟩⟩,⟨⟨Z363,Z1311,Z2205,Z3641⟩,⟨Z612,(R u62 Z1507 62),(R u112 Z2476 112),Z3858⟩,⟨Z788,(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨Z1064,Z2018,Z3327,Z4088⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1369,(R u112 Z2256 112),Z3716⟩,⟨Z647,(R u32 Z1620 32),Z2541,Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,(R (R Z2883 u55 55) u64 64),Z3978⟩,⟨(R u82 Z1114 82),Z2070,Z3463,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4155,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1230 u96 96) u120 120),(R u34 Z2131 34),Z3553⟩,⟨Z530,(R u60 (R u32 Z1413 32) 60),(R (R Z2325 u111 111) u125 125),Z3774⟩,⟨Z721,Z1746,(R Z2643 u119 119),Z3918⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1944 98),(R u62 (R u60 Z2977 60) 62),(R Z4028 u23 23)⟩⟩,⟨⟨Z315,(R u73 Z1273 73),Z2175,Z3613⟩,⟨Z578,Z1479,(R u112 Z2370 112),Z3823⟩,⟨Z755,(R (R Z1798 u67 67) u97 97),Z2710,Z3940⟩,⟨(R u82 Z1009 82),Z1985,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4053⟩⟩,⟨⟨Z383,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3661⟩,⟨Z616,(R u62 (R u32 Z1513 32) 62),(R u128 (R u112 Z2480 112) 128),Z3862⟩,⟨Z804,(R u98 Z1841 98),(R u62 Z2767 62),(R Z3963 u23 23)⟩,⟨Z1076,(R Z2033 u48 48),Z3335,Z4097⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1388 u95 95),Z2276,Z3724⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨(R u82 Z906 82),(R (R Z1901 u69 69) u97 97),(R (R Z2934 u59 59) u61 61),Z3993⟩,⟨(R u82 Z1121 82),(R Z2089 u9 9),Z3488,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4130,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1179 u95 95) u119 119),(R u73 Z2097 73),Z3496⟩,⟨Z471,Z1394,Z2285,Z3738⟩,⟨(R Z668 u69 69),(R u34 (R u1 Z1668 1) 34),Z2594,(R Z3900 u23 23)⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),Z4007⟩⟩,⟨⟨(R u1 Z213 1),Z1242,(R u98 Z2152 98),Z3572⟩,⟨(R u73 Z541 73),(R (R Z1446 u96 96) u124 124),(R u62 Z2337 62),Z3791⟩,⟨Z726,Z1764,(R u60 Z2652 60),Z3924⟩,⟨(R u18 Z974 18),Z1958,(R u60 Z3085 60),Z4036⟩⟩,⟨⟨Z336,(R u18 Z1290 18),Z2185,Z3618⟩,⟨Z594,(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3830⟩,⟨Z777,(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨Z1032,(R (R Z2008 u111 111) u119 119),Z3317,Z4059⟩⟩,⟨⟨Z400,Z1341,(R u60 Z2233 60),Z3683⟩,⟨Z628,Z1534,Z2511,Z3873⟩,⟨(R u112 Z812 112),Z1866,(R (R Z2805 u120 120) u126 126),Z3970⟩,⟨(R u18 Z1089 18),(R u112 Z2046 112),Z3399,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4144,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1197 32),(R u73 Z2106 73),Z3506⟩,⟨Z497,(R u60 (R u32 Z1401 32) 60),(R Z2299 u61 61),Z3749⟩,⟨Z706,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z937,(R u34 Z1922 34),(R Z2963 u125 125),(R Z4018 u23 23)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1260 u9 9),(R u98 Z2161 98),Z3579⟩,⟨Z548,Z1455,(R Z2351 u48 48),Z3799⟩,⟨Z735,Z1777,(R u60 Z2664 60),Z3930⟩,⟨Z995,Z1965,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4042⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u18 Z1303 18),(R Z2196 u59 59),Z3633⟩,⟨Z606,(R u32 Z1502 32),(R u112 Z2472 112),Z3837⟩,⟨Z782,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨Z1051,Z2014,Z3323,Z4079⟩⟩,⟨⟨Z405,(R (R Z1364 u31 31) u59 59),(R u112 Z2250 112),Z3697⟩,⟨Z638,(R (R Z1552 u96 96) u126 126),(R (R Z2537 u81 81) u97 97),Z3877⟩,⟨(R u112 Z821 112),Z1875,Z2878,Z3975⟩,⟨(R u82 Z1108 82),Z2064,Z3445,Z4114⟩⟩⟩,⟨⟨⟨⟨Z185,Z4148,Z185,Z185⟩,(R Z1205 u23 23),(R u34 Z2119 34),Z3524⟩,⟨Z519,(R u60 (R u32 Z1407 32) 60),Z2309,Z3765⟩,⟨Z718,(R u98 Z1740 98),Z2636,Z3913⟩,⟨Z950,(R u98 Z1938 98),(R u60 Z2968 60),(R Z4024 u23 23)⟩⟩,⟨⟨Z305,(R u73 Z1267 73),Z2171,Z3594⟩,⟨Z557,(R (R Z1471 u31 31) u61 61),Z2362,Z3806⟩,⟨(R Z750 u31 31),(R (R Z1794 u67 67) u97 97),(R (R Z2699 u120 120) u124 124),Z3935⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),(R u62 Z3194 62),(R Z4046 u120 120)⟩⟩,⟨⟨Z378,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3644⟩,⟨Z613,(R u62 Z1509 62),(R u128 (R u112 Z2477 112) 128),Z3859⟩,⟨(R u32 Z789 32),(R u98 Z1838 98),Z2753,(R Z3957 u120 120)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2021,Z3328,Z4091⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1370,Z2258,Z3718⟩,⟨Z648,(R u32 Z1623 32),(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,(R (R Z2884 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨(R u82 Z1115 82),Z2076,Z3464,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z4158 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2134 34),Z3559⟩,⟨Z531,(R u60 Z1414 60),(R (R Z2326 u111 111) u125 125),Z3784⟩,⟨Z722,Z1751,(R Z2644 u123 123),Z3919⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1948 98),(R u62 (R u60 Z2978 60) 62),(R Z4029 u23 23)⟩⟩,⟨⟨Z318,Z1274,Z2177,Z3614⟩,⟨Z584,Z1481,(R Z2380 u126 126),Z3826⟩,⟨(R (R Z773 u95 95) u111 111),Z1799,Z2719,Z3941⟩,⟨(R u82 Z1010 82),Z1988,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4054⟩⟩,⟨⟨Z385,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨Z617,(R u32 Z1514 32),(R u128 (R u112 Z2481 112) 128),Z3863⟩,⟨Z805,Z1850,(R u62 Z2768 62),Z3964⟩,⟨(R u18 Z1077 18),(R u112 Z2039 112),Z3337,Z4103⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1389 u95 95) u123 123),Z2277,Z3732⟩,⟨(R u73 Z656 73),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3886⟩,⟨(R u82 Z907 82),(R (R Z1903 u69 69) u97 97),(R (R Z2935 u59 59) u61 61),Z3995⟩,⟨Z1156,Z2091,Z3489,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4141,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1180 u95 95) u119 119),(R u73 Z2100 73),Z3498⟩,⟨(R u73 Z486 73),(R u32 Z1395 32),Z2287,Z3739⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2597,Z3901⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1911 34),(R (R Z2960 u123 123) u125 125),(R Z4009 u120 120)⟩⟩,⟨⟨Z287,Z1248,(R u98 Z2154 98),Z3574⟩,⟨(R u73 Z542 73),Z1447,(R u62 Z2339 62),Z3792⟩,⟨Z728,Z1765,Z2654,Z3926⟩,⟨(R u18 Z981 18),Z1959,(R u60 Z3086 60),Z4038⟩⟩,⟨⟨Z346,(R u18 Z1293 18),(R Z2191 u59 59),Z3619⟩,⟨Z599,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3832⟩,⟨Z778,(R u34 Z1811 34),Z2732,Z3949⟩,⟨Z1043,(R (R Z2009 u111 111) u119 119),Z3318,Z4060⟩⟩,⟨⟨Z401,Z1343,(R u60 Z2239 60),Z3684⟩,⟨Z632,(R (R Z1548 u96 96) u126 126),Z2512,Z3874⟩,⟨Z814,Z1867,Z2871,Z3971⟩,⟨(R u18 Z1094 18),(R u112 Z2052 112),Z3424,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4145 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1199 32),(R u73 Z2109 73),Z3510⟩,⟨Z498,(R u60 Z1403 60),(R Z2300 u61 61),Z3752⟩,⟨Z707,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R Z938 u23 23),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),(R Z4020 u23 23)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1262,(R u98 Z2163 98),Z3589⟩,⟨(R u73 Z550 73),Z1464,(R u112 Z2356 112),Z3801⟩,⟨(R Z747 u31 31),Z1778,(R u60 Z2665 60),Z3932⟩,⟨(R u82 Z997 82),Z1971,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4043⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u18 Z1305 18),Z2198,Z3635⟩,⟨Z607,(R u32 Z1503 32),(R u128 (R u112 Z2473 112) 128),Z3841⟩,⟨(R u32 Z783 32),(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨Z1053,Z2015,Z3324,Z4081⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1366 u31 31) u59 59),Z2253,Z3699⟩,⟨(R Z643 u9 9),(R u32 Z1617 32),(R (R Z2538 u81 81) u97 97),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),Z1877,(R (R Z2880 u55 55) u64 64),Z3976⟩,⟨(R u82 Z1109 82),Z2065,Z3460,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4153,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1211,(R u34 Z2122 34),Z3525⟩,⟨Z522,(R u32 Z1411 32),Z2311,Z3771⟩,⟨Z719,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),(R Z3914 u120 120)⟩,⟨Z952,(R u98 Z1942 98),(R u60 Z2969 60),(R Z4026 u23 23)⟩⟩,⟨⟨Z307,Z1268,Z2172,Z3595⟩,⟨Z565,(R (R Z1473 u31 31) u61 61),Z2364,Z3809⟩,⟨Z751,(R (R Z1795 u67 67) u97 97),Z2700,(R Z3936 u120 120)⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),(R u62 Z3195 62),Z4047⟩⟩,⟨⟨Z380,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3649⟩,⟨Z614,(R u62 Z1510 62),(R u128 (R u112 Z2478 112) 128),Z3860⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),(R u62 Z2755 62),Z3958⟩,⟨(R (R Z1072 u69 69) u81 81),Z2027,Z3331,Z4093⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1375,(R u112 Z2262 112),Z3719⟩,⟨(R u73 Z650 73),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨(R u18 Z894 18),Z1892,Z2912,Z3983⟩,⟨(R u82 Z1119 82),(R Z2086 u9 9),Z3465,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4159,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R u98 Z2145 98),Z3560⟩,⟨Z532,Z1423,(R (R Z2328 u111 111) u125 125),Z3786⟩,⟨Z723,Z1752,(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1949 98),Z3001,(R (R Z4030 u23 23) u120 120)⟩⟩,⟨⟨(R Z323 u23 23),(R u73 Z1277 73),Z2179,Z3615⟩,⟨Z585,Z1490,(R u63 Z2394 63),Z3827⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),(R Z3943 u23 23)⟩,⟨(R u82 Z1011 82),Z1991,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4055⟩⟩,⟨⟨Z386,(R u82 Z1332 82),Z2223,Z3668⟩,⟨Z618,(R u62 (R u32 Z1515 32) 62),(R u112 (R Z2483 u111 111) 112),Z3864⟩,⟨(R u112 Z807 112),Z1852,Z2776,Z3965⟩,⟨(R u18 Z1081 18),Z2041,Z3339,Z4104⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1390 u95 95) u123 123),Z2278,Z3733⟩,⟨(R u73 Z657 73),(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨(R u82 Z909 82),(R (R Z1904 u69 69) u97 97),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨Z1158,Z2093,Z3491,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
